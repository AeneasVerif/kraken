/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Heap-Indexed Polymorphic-Frame Lower Layer & CPS Combinators
(`UnivTcDefEqStructCastBWpLower`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) lower-layer contract and reusable
heap+frame CPS combinators for Wave-D Worker `SF-D5a`:

1. **`TcDefEqStructCastBLowerH`**: polymorphic-`Frame` (`TcFrameOps Frame`), heap-indexed,
   19-rule `IsDefEqCastB` lower-layer contract with full `BorrowStepH` / `FreshOwnedH` /
   `LkDecStep` / `ConsumingStepListH` / `LkLctxScopeExtH` accounting (ZERO static `den_2c` freeze!).
2. **`mkTcDefEqStructCastBLowerH_of_concreteHeapCore`**: directly reuses `SF-2c`'s
   `LkLiveHeapInvCoreFramed` + ALL `8` compiled C0 specs (`lkObjTagSpec`, `lkCtorGetSpec`,
   `lkTcVecNextCapSpec`, `lkTcU64VecAllocSpec` fresh + grow, `lkTcU64VecFillFwdSpec`,
   `lkTcU64VecFreeSpec`, `lkTcObjVecFreeSpec`, `lkTcMkAppSliceSpec`)!
3. **14 Reusable Heap+Frame CPS Combinators**: `fFailCastB`, `fErrCodeCastB`, `fAdoptExprCastB`,
   `fAdoptTcResCastB`, `fAdoptTcOptResCastB`, `fDec1NCastB`, `fTcFindCinfoCastB`,
   `fTcGetCinfoCastB`, `fTcHasEtaCastB`, `fCollectAppArgsCastB`, `fRd64FromU64VecCastB`,
   `fRd64FromU64VecCastB_inner`, `fRd64FromObjVecCastB`, and `fObjVecPushCastB`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructCastBWpLower leaked arch imports: {arch.toList}"

local macro "ecallL" hext:ident h:term : tactic =>
  `(tactic| (refine cExt $hext ($h) (by decide)))

private theorem liveNameIn_liveObjAtH_l {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at h; subst h; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveExprIn_ne_zero_l {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := by
  have hc : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → p ≠ 0#64 :=
    fun ⟨h0, _, _⟩ => h0
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, h, _⟩; exact hc h
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, h, _⟩; exact hc h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact hc h
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h, _⟩; exact hc h

public section

/-! ## 1. Heap-Indexed Polymorphic-Frame `TcDefEqStructCastBLowerH` & 8-Spec C0 Builder -/

/-- **Wave-D Heap-Indexed, Frame-Polymorphic, 19-Rule Lower-Layer Contract
(`TcDefEqStructCastBLowerH`):**
Replaces `SF-2c`'s 13-rule `TcDefEqStructLowerH` with full `SF-C2` compatibility:
- Polymorphic `(Frame : Type)` via lawful lens `fops : TcFrameOps Frame`,
- Full `BorrowStepH` / `FreshOwnedH` / `LkDecStep` / `ConsumingStepListH` / `LkLctxScopeExtH`
  accounting (matching `TcLowerCicInvH` & `LkRcAcc`, ZERO static `den_2c` freeze!),
- Reuses all `8` real compiled C0 specs from `UnivTcDefEqStructWpInst`! -/
structure TcDefEqStructCastBLowerH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (tc rt st pool envP : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (fops : TcFrameOps Frame) (Γext : Env) : Prop where
  inv_wf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapWf H
  inv_noDangling : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_mono : ∀ {H Fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H Fr Δ lps k1 m → invH H Fr Δ lps k2 m
  inv_frame_sep : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    ∃ Core, (Core ⋆ (fops.getTc Fr).mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', (Core ⋆ F') m' →
        invH H (fops.setTc Fr ⟨(fops.getTc Fr).allocs, F'⟩) Δ lps k m'
  inv_ptrs : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧ (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m)
  inv_err : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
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
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'')
  /-- Same-`Δ` lctx head determinism across `LkHeapLeOn`: if `invH` holds at `(H1, Fr1, Δ)` with
  `tc + 8 ↦ h1` and at `(H2, Fr2, Δ)` with `tc + 8 ↦ h2` where `S h1` and `LkHeapLeOn S H1 H2`,
  then `h2 = h1` (replaces `inv_lctx_ext_of_push`; discharged directly from `LctxUnique`, `0`
  `→ False`!). -/
  inv_lctx_head_det : ∀ {H1 H2 S Fr1 Fr2 Δ lps k1 k2 h1 h2 R1 R2 m1 m2},
    invH H1 Fr1 Δ lps k1 m1 → invH H2 Fr2 Δ lps k2 m2 →
    LiveFootprint H1 S → S h1 → LkHeapLeOn S H1 H2 →
    (cell64 (tc + 8#64) h1 ⋆ R1) m1 → (cell64 (tc + 8#64) h2 ⋆ R2) m2 → h2 = h1
  /-- Candid `SF-D3`/`SF-E0` RC-layer note: compiled multi-object instantiation of `inc_ok` and
  `dec_drop_ok` requires `SF-D3`'s generalized `LkDecStep` (for `rc ≥ 3`) and `R`-indexed
  `invH` / internal-root protection (inherited verbatim from `SF-C2`'s `TcLowerCicInvH`). -/
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ H Fr Δ lps k m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  /-- See candid `SF-D3`/`SF-E0` RC-layer note on `inc_ok` (`LkDecStep` + internal-root
  protection inherited from `TcLowerCicInvH`). -/
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H S Fr Δ lps k c e1 e2 nm m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  tag_expr_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE → (∀ m', invH H Fr Δ lps k m' → Q (lkExprCtorTag eE, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H Fr Δ lps k o eE idx m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H o eE → CtorGetValid eE idx →
    (∀ v m', invH H Fr Δ lps k m' →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S o → S v) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H v f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H v a) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H v b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H v b) →
      (idx = 0#32 → ∀ nm us, eE = .const nm us → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm us, eE = .const nm us →
        LiveLevelListIn H v us ∧ ∀ u ∈ us, u.DepthBounded) →
      Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE → IsBinderExpr eE →
    (∀ bi m', invH H Fr Δ lps k m' →
      (∀ nm d b biE, eE = .forallE nm d b biE → bi = biE.toU8.setWidth 32) →
      (∀ nm d b biE, eE = .lam nm d b biE → bi = biE.toU8.setWidth 32) → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' → (r = 0#32 → lkExprLC eE) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H S Fr Δ lps k a b aE bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H Fr Δ lps k n m (Q : Post t1), invH H Fr Δ lps k m → n.toNat < 2 ^ 63 →
    (∀ bx m', invH H Fr Δ lps k m' → LiveNatIn H bx n.toNat → isTaggedScalar bx = true →
      Q (bx, ()) m') →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  mkBvar_ok : ∀ H S Fr Δ lps k bx n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H bx n → isTaggedScalar bx = true →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    Γext "lk_expr_mk_bvar" t2 t1 (rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', ConsumingStepListH S H H' [f, a] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  mkLam_ok : ∀ H S Fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H bn nm → LiveExprIn H bd dE → LiveExprIn H body bE →
    bi = biE.toU8.setWidth 32 → LkHandlesSafe H S [bn, bd, body] →
    (∀ r H' m', ConsumingStepListH S H H' [bn, bd, body] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 (rt, bn, bd, body, bi, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ H S Fr Δ lps k sn bx e snN idx eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H sn snN → LiveNatIn H bx idx → isTaggedScalar bx = true →
    LiveExprIn H e eE → LkHandlesSafe H S [sn, e] →
    (∀ r H' m', ConsumingStepListH S H H' [sn, e] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, sn, bx, e, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H S Fr Δ lps k m (Q : Post t1), invH H Fr Δ lps k m → LiveFootprint H S →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ dcE, LiveExprIn H' r dcE ∧ lkExprLC dcE) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_dont_care" t1 t1 (rt, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ sf m', invH H Fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H sf fnE) → Q (sf, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ n m', invH H Fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ n.toNat = args.length ∧ 8 * args.length < 2 ^ 64) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  vecNextCap_ok : ∀ H Fr Δ lps k cap want m (Q : Post t1), invH H Fr Δ lps k m →
    (∀ ncap m', invH H Fr Δ lps k m' →
      (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ 8 * ncap.toNat < 2 ^ 64) → Q (ncap, ()) m') →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ H Fr Δ lps k n m (Q : Post t1), invH H Fr Δ lps k m →
    8 * n.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ invH H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ (fops.getTc Fr).allocs raw = none ∧
         ∃ capB old, 8 * n.toNat ≤ capB ∧ capB < 2 ^ 64 ∧ old.length = n.toNat ∧
         invH H (fops.pushAlloc Fr raw capB (u64VecMem raw capB old)) Δ lps k m')) →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H FrBase Fr Δ lps k data cap ncap xs m (Q : Post t1),
    objVecFrameF fops FrBase data cap xs Fr → invH H Fr Δ lps k m →
    ncap ≠ 0#64 → xs.length ≤ ncap.toNat → 8 * ncap.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ invH H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ Fr', objVecFrameF fops FrBase raw ncap xs Fr' ∧ invH H Fr' Δ lps k m')) →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ H (FrBase : Frame) Δ lps k e eE fnE (args : List LkExpr) raw capB
      (old : List (BitVec 64)) n m (Q : Post t1),
    (fops.getTc FrBase).allocs raw = none →
    invH H (fops.pushAlloc FrBase raw capB (u64VecMem raw capB old)) Δ lps k m →
    LiveExprIn H e eE → eE = args.foldl .app fnE → (∀ f a, fnE ≠ .app f a) →
    n.toNat = args.length → old.length = n.toNat → 8 * n.toNat ≤ capB → capB < 2 ^ 64 →
    raw ≠ 0#64 →
    (∀ hd (argPtrs : List (BitVec 64)) m',
      hd ≠ 0#64 → LiveExprIn H hd fnE → ∀ (hlen : argPtrs.length = args.length),
      (∀ (i : Nat) (hi : i < args.length), LiveExprIn H (argPtrs[i]'(by omega)) args[i]) →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
        S hd ∧ ∀ (i : Nat) (hi : i < args.length), S (argPtrs[i]'(by omega))) →
      invH H (fops.pushAlloc FrBase raw capB (u64VecMem raw capB argPtrs)) Δ lps k m' →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ H FrBase Fr Δ lps k data xs m (Q : Post []),
    u64VecFrameF fops FrBase data xs Fr → invH H Fr Δ lps k m →
    (∀ m', invH H FrBase Δ lps k m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H (S : BitVec 64 → Prop) FrBase Fr Δ lps k data cap sz (xs : List (BitVec 64))
      m (Q : Post []),
    objVecFrameF fops FrBase data cap xs Fr → sz.toNat = xs.length →
    LiveFootprint H S →
    (∀ (j : Nat) (hj : j < xs.length), LkLiveObjAtH H xs[j]) →
    LkHandlesSafe H S xs →
    invH H Fr Δ lps k m →
    (∀ H' m', ConsumingStepListH S H H' xs 0#64 → invH H' FrBase Δ lps k m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H S Fr Δ lps k cur bn nmN bd bi dE d' u m (Q : Post t1),
    invH H Fr Δ lps k m → (∃ Rcur, (cell64 (tc + 8#64) cur ⋆ Rcur) m) →
    LiveFootprint H S → S cur → LiveNameIn H bn nmN → LiveExprIn H bd dE → lkExprLC dE →
    TrExprS env lkenv lps Δ dE d' → InBound (u.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ invH H' Fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur' ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           invH H' Fr (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k e a eE aE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → LiveExprIn H a aE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, e, a, ()) m Q (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    objVecFrameF fops FrBase data cap ptrs Fr → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → sz.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    u64VecFrameF fops FrBase data ptrs Fr → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → sz.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr Δ lps k fn fnE data cap sz (ptrs : List (BitVec 64))
      (argEs : List LkExpr) m (Q : Post t1),
    objVecFrameF fops FrBase data cap ptrs Fr → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H fn fnE → sz.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = argEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(by omega))) →
    LkHandlesSafe H S [fn] →
    (∀ r H' m', ConsumingStepListH S H H' [fn] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (argEs.foldl .app fnE)) → Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ H S FrBase Fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post t1),
    objVecFrameF fops FrBase fvars cap ptrs Fr → invH H Fr Δn lps k m →
    LiveFootprint H S → num.toNat = ptrs.length → ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn →
    LiveExprIn H r rE → lkExprLC rE →
    TrExprCohSub InBound bud env oc lkenv lps v Δn rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', BorrowStepH S H H' → invH H' Fr Δn lps k m' →
      (lam ≠ 0#64 → FreshOwnedH H H' S lam ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r')) → Q (lam, ()) m') →
    Γext "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ H FrBase Fr Δ lps k num fvars cap (ptrs : List (BitVec 64)) m
      (Q : Post [i32]),
    objVecFrameF fops FrBase fvars cap ptrs Fr → num.toNat = ptrs.length →
    (∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H ptrs[i] (.fvar fid)) →
    invH H Fr Δ lps k m →
    (∀ ok m', invH H Fr Δ lps k m' → Q (ok, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  envFind_ok : ∀ H S Fr Δ lps k nm nmN m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H nm nmN →
    (∀ ci H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ LiveCInfoIn H' ci cval) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H Fr Δ lps k ci cval m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ iv, cval = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ H Fr Δ lps k ci cval m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ cv, cval = .ctorInfo cv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ H Fr Δ lps k ci cval m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ rv, cval = .recInfo rv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H Fr Δ lps k ci cval m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ v m', invH H Fr Δ lps k m' →
      (∀ iv, cval = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ cv, cval = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ rv, cval = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ H Fr Δ lps k ci cval m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ ty m', invH H Fr Δ lps k m' → LiveExprIn H ty cval.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H Fr Δ lps k ci cval m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ lp m', invH H Fr Δ lps k m' → LiveLpsIn H lp cval.toConstantVal.levelParams →
      Q (lp, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  inductHasEta_ok : ∀ H Fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post [i32]),
    invH H Fr Δ lps k m → LiveInductValIn H iv ivV →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ivV.hasEta = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_eta" t1 [i32] (iv, ()) m Q (fun _ _ _ _ => False)
  inductCtors_ok : ∀ H Fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveInductValIn H iv ivV →
    (∀ ctors m', invH H Fr Δ lps k m' → LiveLpsIn H ctors ivV.ctors →
      (ctors ≠ 0#64 → (ctors &&& 1#64) = 0#64 → ivV.ctors ≠ []) → Q (ctors, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (iv, ()) m Q (fun _ _ _ _ => False)
  listHead_ctor_ok : ∀ H Fr Δ lps k ctors (nms : List LkName) m (Q : Post t1),
    invH H Fr Δ lps k m → LiveLpsIn H ctors nms → nms ≠ [] →
    (∀ nm m', invH H Fr Δ lps k m' →
      (∃ c0, nms = c0 :: nms.tail ∧ LiveNameIn H nm c0) → Q (nm, ()) m') →
    Γext "lk_list_head" t1 t1 (ctors, ()) m Q (fun _ _ _ _ => False)
  ctorInduct_ok : ∀ H Fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCtorValIn H cv cvV →
    (∀ indNm m', invH H Fr Δ lps k m' → LiveNameIn H indNm cvV.induct → Q (indNm, ()) m') →
    Γext "lk_ctor_val_induct" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNparams_ok : ∀ H Fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H Fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ npRaw m', invH H Fr Δ lps k m' → LiveNatIn H npRaw cvV.numParams → Q (npRaw, ()) m') →
    Γext "lk_ctor_val_nparams" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNfields_ok : ∀ H Fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H Fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ nfRaw m', invH H Fr Δ lps k m' → LiveNatIn H nfRaw cvV.numFields → Q (nfRaw, ()) m') →
    Γext "lk_ctor_val_nfields" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H Fr Δ lps k nRaw n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H nRaw n →
    (∀ v m', invH H Fr Δ lps k m' → v.toNat = min n (2 ^ 64 - 1) → Q (v, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (nRaw, ()) m Q (fun _ _ _ _ => False)
  recMajIdx_ok : ∀ H Fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H Fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  recIsK_ok : ∀ H Fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H Fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_k" t1 [i32] (rv, ()) m Q (fun _ _ _ _ => False)
  recMajInd_ok : ∀ H Fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveRecValIn H rv rvV →
    (∀ indNm m', invH H Fr Δ lps k m' → (∃ nmN, LiveNameIn H indNm nmN) → Q (indNm, ()) m') →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ H S Fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post t1),
    invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H cTy0 cTyE → lkExprLevelsReduced cTyE →
    LiveLpsIn H cLps lpsN → LiveLevelListIn H hLvls ls →
    (∀ u ∈ ls, u.DepthBounded) → lpsN.length < 2 ^ 64 → ls.length < 2 ^ 64 →
    (∀ ct H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ct ≠ 0#64 → FreshOwnedH H H' S ct ∧
        LiveExprIn H' ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cTy0, cLps, hLvls, ()) m Q
      (fun _ _ _ _ => False)

/-- Remaining non-vector/non-tag/non-ctorGet externs paired with `LkLiveHeapInvCoreFramed` +
the 8 compiled C0 specs (`lkObjTagSpec`, `lkCtorGetSpec`, `lkTcVecNextCapSpec`,
`lkTcU64VecAllocSpec` fresh + grow, `lkTcU64VecFillFwdSpec`, `lkTcU64VecFreeSpec`,
`lkTcObjVecFreeSpec`, `lkTcMkAppSliceSpec`) to build `TcDefEqStructCastBLowerH` directly! -/
structure UnivHeapTcExtraCastBExternsH (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (tc rt st pool envP : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (fops : TcFrameOps Frame) (Γext : Env) : Prop where
  inv_noDangling : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m → LkHeapNoDanglingH H
  inv_mono : ∀ {H Fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H Fr Δ lps k1 m → invH H Fr Δ lps k2 m
  inv_frame_sep : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
    ∃ Core, (Core ⋆ (fops.getTc Fr).mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', (Core ⋆ F') m' →
        invH H (fops.setTc Fr ⟨(fops.getTc Fr).allocs, F'⟩) Δ lps k m'
  inv_ptrs : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧ (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m)
  inv_err : ∀ H Fr Δ lps k m, invH H Fr Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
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
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' Fr Δ lps k' m'')
  /-- Same-`Δ` lctx head determinism across `LkHeapLeOn`: if `invH` holds at `(H1, Fr1, Δ)` with
  `tc + 8 ↦ h1` and at `(H2, Fr2, Δ)` with `tc + 8 ↦ h2` where `S h1` and `LkHeapLeOn S H1 H2`,
  then `h2 = h1` (replaces `inv_lctx_ext_of_push`; discharged directly from `LctxUnique`, `0`
  `→ False`!). -/
  inv_lctx_head_det : ∀ {H1 H2 S Fr1 Fr2 Δ lps k1 k2 h1 h2 R1 R2 m1 m2},
    invH H1 Fr1 Δ lps k1 m1 → invH H2 Fr2 Δ lps k2 m2 →
    LiveFootprint H1 S → S h1 → LkHeapLeOn S H1 H2 →
    (cell64 (tc + 8#64) h1 ⋆ R1) m1 → (cell64 (tc + 8#64) h2 ⋆ R2) m2 → h2 = h1
  /-- Candid `SF-D3`/`SF-E0` RC-layer note: compiled multi-object instantiation of `inc_ok` and
  `dec_drop_ok` requires `SF-D3`'s generalized `LkDecStep` (for `rc ≥ 3`) and `R`-indexed
  `invH` / internal-root protection (inherited verbatim from `SF-C2`'s `TcLowerCicInvH`). -/
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ H Fr Δ lps k m (Q : Post [i32]), invH H Fr Δ lps k m →
    (∀ r m', invH H Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  /-- See candid `SF-D3`/`SF-E0` RC-layer note on `inc_ok` (`LkDecStep` + internal-root
  protection inherited from `TcLowerCicInvH`). -/
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H S Fr Δ lps k c e1 e2 nm m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  binderInfo_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE → IsBinderExpr eE →
    (∀ bi m', invH H Fr Δ lps k m' →
      (∀ nm d b biE, eE = .forallE nm d b biE → bi = biE.toU8.setWidth 32) →
      (∀ nm d b biE, eE = .lam nm d b biE → bi = biE.toU8.setWidth 32) → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H Fr Δ lps k e eE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H Fr Δ lps k m' → (r = 0#32 → lkExprLC eE) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H S Fr Δ lps k a b aE bE m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H Fr Δ lps k n m (Q : Post t1), invH H Fr Δ lps k m → n.toNat < 2 ^ 63 →
    (∀ bx m', invH H Fr Δ lps k m' → LiveNatIn H bx n.toNat → isTaggedScalar bx = true →
      Q (bx, ()) m') →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  mkBvar_ok : ∀ H S Fr Δ lps k bx n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H bx n → isTaggedScalar bx = true →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    Γext "lk_expr_mk_bvar" t2 t1 (rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', ConsumingStepListH S H H' [f, a] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  mkLam_ok : ∀ H S Fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H bn nm → LiveExprIn H bd dE → LiveExprIn H body bE →
    bi = biE.toU8.setWidth 32 → LkHandlesSafe H S [bn, bd, body] →
    (∀ r H' m', ConsumingStepListH S H H' [bn, bd, body] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 (rt, bn, bd, body, bi, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ H S Fr Δ lps k sn bx e snN idx eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H sn snN → LiveNatIn H bx idx → isTaggedScalar bx = true →
    LiveExprIn H e eE → LkHandlesSafe H S [sn, e] →
    (∀ r H' m', ConsumingStepListH S H H' [sn, e] r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, sn, bx, e, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H S Fr Δ lps k m (Q : Post t1), invH H Fr Δ lps k m → LiveFootprint H S →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ dcE, LiveExprIn H' r dcE ∧ lkExprLC dcE) →
      Q (r, ()) m') →
    Γext "lk_tc_mk_dont_care" t1 t1 (rt, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ sf m', invH H Fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H sf fnE) → Q (sf, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ n m', invH H Fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ n.toNat = args.length ∧ 8 * args.length < 2 ^ 64) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H S Fr Δ lps k cur bn nmN bd bi dE d' u m (Q : Post t1),
    invH H Fr Δ lps k m → (∃ Rcur, (cell64 (tc + 8#64) cur ⋆ Rcur) m) →
    LiveFootprint H S → S cur → LiveNameIn H bn nmN → LiveExprIn H bd dE → lkExprLC dE →
    TrExprS env lkenv lps Δ dE d' → InBound (u.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ invH H' Fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxScopeExtPosH H' (HeapReach H' (fun p => S p ∨ p = fv)) cur cur' ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           invH H' Fr (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k e a eE aE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → LiveExprIn H a aE →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, e, a, ()) m Q (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    objVecFrameF fops FrBase data cap ptrs Fr → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → sz.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    u64VecFrameF fops FrBase data ptrs Fr → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → sz.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ H S FrBase Fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post t1),
    objVecFrameF fops FrBase fvars cap ptrs Fr → invH H Fr Δn lps k m →
    LiveFootprint H S → num.toNat = ptrs.length → ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn →
    LiveExprIn H r rE → lkExprLC rE →
    TrExprCohSub InBound bud env oc lkenv lps v Δn rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', BorrowStepH S H H' → invH H' Fr Δn lps k m' →
      (lam ≠ 0#64 → FreshOwnedH H H' S lam ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r')) → Q (lam, ()) m') →
    Γext "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ H FrBase Fr Δ lps k num fvars cap (ptrs : List (BitVec 64)) m
      (Q : Post [i32]),
    objVecFrameF fops FrBase fvars cap ptrs Fr → num.toNat = ptrs.length →
    (∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H ptrs[i] (.fvar fid)) →
    invH H Fr Δ lps k m →
    (∀ ok m', invH H Fr Δ lps k m' → Q (ok, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  envFind_ok : ∀ H S Fr Δ lps k nm nmN m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveNameIn H nm nmN →
    (∀ ci H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ LiveCInfoIn H' ci cval) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H Fr Δ lps k ci cval m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ iv, cval = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ H Fr Δ lps k ci cval m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ cv, cval = .ctorInfo cv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ H Fr Δ lps k ci cval m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ rv, cval = .recInfo rv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H Fr Δ lps k ci cval m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ v m', invH H Fr Δ lps k m' →
      (∀ iv, cval = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ cv, cval = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ rv, cval = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ H Fr Δ lps k ci cval m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ ty m', invH H Fr Δ lps k m' → LiveExprIn H ty cval.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H Fr Δ lps k ci cval m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ lp m', invH H Fr Δ lps k m' → LiveLpsIn H lp cval.toConstantVal.levelParams →
      Q (lp, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  inductHasEta_ok : ∀ H Fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post [i32]),
    invH H Fr Δ lps k m → LiveInductValIn H iv ivV →
    (∀ r m', invH H Fr Δ lps k m' → (r ≠ 0#32 ↔ ivV.hasEta = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_eta" t1 [i32] (iv, ()) m Q (fun _ _ _ _ => False)
  inductCtors_ok : ∀ H Fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveInductValIn H iv ivV →
    (∀ ctors m', invH H Fr Δ lps k m' → LiveLpsIn H ctors ivV.ctors →
      (ctors ≠ 0#64 → (ctors &&& 1#64) = 0#64 → ivV.ctors ≠ []) → Q (ctors, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (iv, ()) m Q (fun _ _ _ _ => False)
  listHead_ctor_ok : ∀ H Fr Δ lps k ctors (nms : List LkName) m (Q : Post t1),
    invH H Fr Δ lps k m → LiveLpsIn H ctors nms → nms ≠ [] →
    (∀ nm m', invH H Fr Δ lps k m' →
      (∃ c0, nms = c0 :: nms.tail ∧ LiveNameIn H nm c0) → Q (nm, ()) m') →
    Γext "lk_list_head" t1 t1 (ctors, ()) m Q (fun _ _ _ _ => False)
  ctorInduct_ok : ∀ H Fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveCtorValIn H cv cvV →
    (∀ indNm m', invH H Fr Δ lps k m' → LiveNameIn H indNm cvV.induct → Q (indNm, ()) m') →
    Γext "lk_ctor_val_induct" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNparams_ok : ∀ H Fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H Fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ npRaw m', invH H Fr Δ lps k m' → LiveNatIn H npRaw cvV.numParams → Q (npRaw, ()) m') →
    Γext "lk_ctor_val_nparams" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNfields_ok : ∀ H Fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H Fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ nfRaw m', invH H Fr Δ lps k m' → LiveNatIn H nfRaw cvV.numFields → Q (nfRaw, ()) m') →
    Γext "lk_ctor_val_nfields" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H Fr Δ lps k nRaw n m (Q : Post t1), invH H Fr Δ lps k m →
    LiveNatIn H nRaw n →
    (∀ v m', invH H Fr Δ lps k m' → v.toNat = min n (2 ^ 64 - 1) → Q (v, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (nRaw, ()) m Q (fun _ _ _ _ => False)
  recMajIdx_ok : ∀ H Fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H Fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  recIsK_ok : ∀ H Fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H Fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_k" t1 [i32] (rv, ()) m Q (fun _ _ _ _ => False)
  recMajInd_ok : ∀ H Fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H Fr Δ lps k m →
    LiveRecValIn H rv rvV →
    (∀ indNm m', invH H Fr Δ lps k m' → (∃ nmN, LiveNameIn H indNm nmN) → Q (indNm, ()) m') →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ H S Fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post t1),
    invH H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H cTy0 cTyE → lkExprLevelsReduced cTyE →
    LiveLpsIn H cLps lpsN → LiveLevelListIn H hLvls ls →
    (∀ u ∈ ls, u.DepthBounded) → lpsN.length < 2 ^ 64 → ls.length < 2 ^ 64 →
    (∀ ct H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ct ≠ 0#64 → FreshOwnedH H H' S ct ∧
        LiveExprIn H' ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cTy0, cLps, hLvls, ()) m Q
      (fun _ _ _ _ => False)

/-- **Direct 8-Compiled-C0-Spec Instantiation (`mkTcDefEqStructCastBLowerH_of_concreteHeapCore`):**
Directly reuses `SF-2c`'s `LkLiveHeapInvCoreFramed` + ALL `8` compiled C0 spec bridges
(`framed_lkObjTagSpec_of_liveExpr`, `framed_lkCtorGetSpec_of_liveExpr`,
`framed_lkTcVecNextCapSpec`, `framed_lkTcU64VecAllocSpec_{fresh,grow}`,
`framed_lkTcU64VecFillFwdSpec`, `framed_lkTcU64VecFreeSpec`, `lkTcObjVecFreeSpec`,
`lkTcMkAppSliceSpec`) with polymorphic `Frame : Type` (`TcFrameOps Frame`) and ZERO static
`den_2c` freeze! -/
theorem mkTcDefEqStructCastBLowerH_of_concreteHeapCore {Frame : Type} {InBound bud env oc lkenv v
    tc rt st pool envP invH Γext} (fops : TcFrameOps Frame)
    (hInvHeap : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
      LkHeapWf H ∧ ∃ Core,
        (LkLiveHeapInvCoreFramed rt H (fops.getTc Fr).allocs ⋆ ((fops.getTc Fr).mem ⋆ Core)) m ∧
        ∀ tcFr' H' m', LkHeapWf H' →
          (LkLiveHeapInvCoreFramed rt H' tcFr'.allocs ⋆ (tcFr'.mem ⋆ Core)) m' →
          invH H' (fops.setTc Fr tcFr') Δ lps k m')
    (hTagC0 : ∀ xs m Q X, lkObjTagSpec xs m Q X → Γext "lk_obj_tag" t1 [i32] xs m Q X)
    (hGetC0 : ∀ xs m Q X, lkCtorGetSpec xs m Q X → Γext "lk_ctor_get" [i64, i32] t1 xs m Q X)
    (hNextCapC0 : ∀ xs m Q X, lkTcVecNextCapSpec xs m Q X →
      Γext "lk_tc_vec_next_cap" t2 t1 xs m Q X)
    (hAllocC0 : ∀ xs m Q X, lkTcU64VecAllocSpec xs m Q X →
      Γext "lk_tc_u64_vec_alloc" t3 t1 xs m Q X)
    (hFillC0 : ∀ xs m Q X, lkTcU64VecFillFwdSpec xs m Q X →
      Γext "lk_tc_u64_vec_fill_fwd" t3 t1 xs m Q X)
    (hFreeU64C0 : ∀ xs m Q X, lkTcU64VecFreeSpec xs m Q X →
      Γext "lk_tc_u64_vec_free" t2 [] xs m Q X)
    (hFreeObjC0 : ∀ xs m Q X, lkTcObjVecFreeSpec xs m Q X →
      Γext "lk_tc_obj_vec_free" t3 [] xs m Q X)
    (hMkAppSliceC0 : ∀ xs m Q X, lkTcMkAppSliceSpec xs m Q X →
      Γext "lk_tc_mk_app_slice" t5 t1 xs m Q X)
    (hObjVecDec : ∀ {H FrBase Fr S xs data cap sz Core m Q},
      objVecFrameF fops FrBase data cap xs Fr → sz.toNat = xs.length →
      LkHeapWf H → LiveFootprint H S →
      (∀ (j : Nat) (hj : j < xs.length), LkLiveObjAtH H xs[j]) →
      LkHandlesSafe H S xs →
      (LkLiveHeapInvCoreFramed rt H (fops.getTc Fr).allocs ⋆ ((fops.getTc Fr).mem ⋆ Core)) m →
      (∀ H' m', LkHeapWf H' → ConsumingStepListH S H H' xs 0#64 →
        (LkLiveHeapInvCoreFramed rt H' (fops.getTc FrBase).allocs ⋆
          ((fops.getTc FrBase).mem ⋆ Core)) m' → Q () m') →
      lkTcObjVecFreeSpec (rt, data, sz, ()) m Q (fun _ _ _ _ => False))
    (hMkAppSlice : ∀ {H FrBase Fr S fn fnE data cap sz} {ptrs : List (BitVec 64)}
      {argEs : List LkExpr} {Core m Q},
      objVecFrameF fops FrBase data cap ptrs Fr → sz.toNat = ptrs.length →
      ∀ (hlen : ptrs.length = argEs.length), LkHeapWf H → LiveFootprint H S →
      LiveExprIn H fn fnE →
      (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(by omega))) →
      LkHandlesSafe H S [fn] →
      (LkLiveHeapInvCoreFramed rt H (fops.getTc Fr).allocs ⋆ ((fops.getTc Fr).mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → ConsumingStepListH S H H' [fn] r →
        (r ≠ 0#64 → LiveExprIn H' r (argEs.foldl .app fnE)) →
        (LkLiveHeapInvCoreFramed rt H' (fops.getTc Fr).allocs ⋆ ((fops.getTc Fr).mem ⋆ Core)) m' →
        Q (r, ()) m') →
      lkTcMkAppSliceSpec (rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False))
    (hex : UnivHeapTcExtraCastBExternsH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext) :
    TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext
    where
  inv_wf := fun hm => (hInvHeap hm).1
  inv_noDangling := hex.inv_noDangling
  inv_mono := hex.inv_mono
  inv_frame_sep := hex.inv_frame_sep
  inv_ptrs := hex.inv_ptrs
  inv_err := hex.inv_err
  inv_lctx_save := hex.inv_lctx_save
  inv_lctx_head_det := hex.inv_lctx_head_det
  inc_ok := hex.inc_ok
  dec_scalar_ok := hex.dec_scalar_ok
  dec_drop_ok := hex.dec_drop_ok
  setErr_ok := hex.setErr_ok
  tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => by
    obtain ⟨_, Core, hMem, _⟩ := hInvHeap hm
    exact hTagC0 _ _ _ _ (framed_lkObjTagSpec_of_liveExpr hMem he (hQ _ hm))
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ hm ho hval hQ => by
    obtain ⟨_, Core, hMem, _⟩ := hInvHeap hm
    exact hGetC0 _ _ _ _ (framed_lkCtorGetSpec_of_liveExpr hMem ho hval
      fun v hcl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        hQ v _ hm hcl h0 h1 h2 h3 h4 h5 h6 h7 h8 fun hidx nm us heq =>
          ⟨h9 hidx nm us heq, by
            rw [heq] at ho; rcases ho with ⟨_, _, _, _, _, hdb⟩; exact hdb⟩)
  binderInfo_ok := hex.binderInfo_ok
  hasLooseBvars_ok := hex.hasLooseBvars_ok
  exprEqv_ok := hex.exprEqv_ok
  box_ok := hex.box_ok
  mkBvar_ok := hex.mkBvar_ok
  mkApp_ok := hex.mkApp_ok
  mkLam_ok := hex.mkLam_ok
  mkProj_ok := hex.mkProj_ok
  mkDontCare_ok := hex.mkDontCare_ok
  getAppFn_ok := hex.getAppFn_ok
  getAppNumArgs_ok := hex.getAppNumArgs_ok
  vecNextCap_ok := fun _ _ _ _ _ _ _ _ _ hm hQ =>
    hNextCapC0 _ _ _ _ (framed_lkTcVecNextCapSpec fun ncap hn => hQ ncap _ hm hn)
  u64VecAlloc_fresh_ok := fun H Fr _ _ _ _ _ _ hm hfit hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hAllocC0 _ _ _ _ (framed_lkTcU64VecAllocSpec_fresh hfit hMem
      (fun m' hm' => hQ 0#64 m' (Or.inl ⟨rfl, fops.set_get Fr ▸ hRe (fops.getTc Fr) H m' hwf hm'⟩))
      fun raw capB old m' hraw0 hfresh hcapLe hcapLt holdLen hm' =>
        hQ raw m' (Or.inr ⟨hraw0, hfresh, capB, old, hcapLe, hcapLt, holdLen,
          hRe ((fops.getTc Fr).pushAlloc raw capB (u64VecMem raw capB old)) H m' hwf
            (by dsimp only [TcFrame.pushAlloc]; fperm hm')⟩))
  u64VecAlloc_grow_ok := fun H FrBase Fr _ _ _ _ _ _ _ _ _ hof hm hnc0 hle hfit hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hAllocC0 _ _ _ _ (framed_lkTcU64VecAllocSpec_grow hof.1 hMem hnc0 hle hfit
      (fun m' hm' => hQ 0#64 m' (Or.inl ⟨rfl, fops.set_get Fr ▸ hRe (fops.getTc Fr) H m' hwf hm'⟩))
      fun raw tcFr' m' hraw0 hof' hm' =>
        hQ raw m' (Or.inr ⟨hraw0, fops.setTc FrBase tcFr',
          ⟨by rw [fops.get_set]; exact hof', by rw [fops.get_set]⟩,
          by have hFrEq : fops.setTc Fr tcFr' = fops.setTc FrBase tcFr' := by
               rw [hof.2, fops.set_set]
             rw [← hFrEq]; exact hRe tcFr' H m' hwf hm'⟩))
  u64VecFillFwd_ok := fun H FrBase _ _ _ e eE fnE args raw capB old n m Q _ hm he heEq hnoApp hnLen
      holdLen hcapLe hcapLt _ hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    rw [TcFrameOps.pushAlloc, fops.get_set] at hMem
    have hm1 : (LkLiveHeapInvCoreFramed rt H ((fops.getTc FrBase).allocs.insert raw capB) ⋆
        (u64VecMem raw capB old ⋆ ((fops.getTc FrBase).mem ⋆ Core))) m := by
      dsimp only [TcFrame.pushAlloc] at hMem; fperm hMem
    refine hFillC0 _ _ _ _ (framed_lkTcU64VecFillFwdSpec hm1 (heEq ▸ he) hnoApp hnLen
      holdLen hcapLe hcapLt fun hd argPtrs m' hhd hlen hargDen hcl hm' => ?_)
    have hhd0 : hd ≠ 0#64 := liveExprIn_ne_zero_l hhd
    have hRe' := hRe ((fops.getTc FrBase).pushAlloc raw capB (u64VecMem raw capB argPtrs)) H m' hwf
      (by dsimp only [TcFrame.pushAlloc]; fperm hm')
    rw [TcFrameOps.pushAlloc, fops.set_set] at hRe'
    exact hQ hd argPtrs m' hhd0 hhd hlen hargDen hcl hRe'
  u64VecFree_ok := fun H FrBase Fr _ _ _ _ _ _ _ huf hm hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hFreeU64C0 _ _ _ _ (framed_lkTcU64VecFreeSpec huf.1 hMem fun m' hm' => ?_)
    have hRe' := hRe (fops.getTc FrBase) H m' hwf hm'
    rw [huf.2, fops.set_set, fops.set_get] at hRe'
    exact hQ m' hRe'
  objVecFree_ok := fun H S FrBase Fr _ _ _ _ _ _ xs _ _ hof hsz hfp hLive hSafe hm hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hFreeObjC0 _ _ _ _
      (hObjVecDec hof hsz hwf hfp hLive hSafe hMem fun H' m' hwf' hc hm' => ?_)
    have hRe' := hRe (fops.getTc FrBase) H' m' hwf' hm'
    rw [hof.2, fops.set_set, fops.set_get] at hRe'
    exact hQ H' m' hc hRe'
  mkCdeclFresh_ok := hex.mkCdeclFresh_ok
  inst1_ok := hex.inst1_ok
  instRev_objVec_ok := hex.instRev_objVec_ok
  instRev_u64Vec_ok := hex.instRev_u64Vec_ok
  mkAppSlice_ok := fun H S FrBase Fr _ _ _ fn fnE _ _ _ ptrs argEs _ _ hof hm hfp hfn hsz hlen
      hargs hSafe hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hMkAppSliceC0 _ _ _ _ (hMkAppSlice hof hsz hlen hwf hfp hfn hargs hSafe hMem
      fun r H' m' hwf' hc hr hm' => ?_)
    have hRe' := hRe (fops.getTc Fr) H' m' hwf' hm'
    rw [fops.set_get] at hRe'
    exact hQ r H' m' hc hRe' hr
  lctxMkLambda_ok := hex.lctxMkLambda_ok
  lctxValidateFvars_ok := hex.lctxValidateFvars_ok
  envFind_ok := hex.envFind_ok
  cinfoIsInduct_ok := hex.cinfoIsInduct_ok
  cinfoIsCtor_ok := hex.cinfoIsCtor_ok
  cinfoIsRec_ok := hex.cinfoIsRec_ok
  cinfoVal_ok := hex.cinfoVal_ok
  cinfoType_ok := hex.cinfoType_ok
  cinfoLparams_ok := hex.cinfoLparams_ok
  inductHasEta_ok := hex.inductHasEta_ok
  inductCtors_ok := hex.inductCtors_ok
  listHead_ctor_ok := hex.listHead_ctor_ok
  ctorInduct_ok := hex.ctorInduct_ok
  ctorNparams_ok := hex.ctorNparams_ok
  ctorNfields_ok := hex.ctorNfields_ok
  natToU64Sat_ok := hex.natToU64Sat_ok
  recMajIdx_ok := hex.recMajIdx_ok
  recIsK_ok := hex.recIsK_ok
  recMajInd_ok := hex.recMajInd_ok
  instLparams_ok := hex.instLparams_ok

/-! ## 2. Reusable Heap+Frame CPS Combinators over `TcDefEqStructCastBLowerH` -/

theorem fFailCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H S Fr Δ lps k c e1 e2 nm m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hcont : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallL hext hl.setErr_ok H S Fr Δ lps k c e1 e2 nm m _ hm hfp he1 he2 hnm fun H1 m1 hbr1 hm1 =>
    let ⟨err, R, hme⟩ := hl.inv_err H1 Fr Δ lps k m1 hm1
    ⟨err, R, hme, hcont _ H1 m1 hbr1 hm1⟩

theorem fErrCodeCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H S Fr Δ lps k fb m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hcont : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  obtain ⟨err, R, hme⟩ := hl.inv_err H Fr Δ lps k m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hcont err H m (borrowStepH_refl S H) hm
  · rw [ite_eq_right he]
    exact fFailCastB hext hl hm hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hcont

theorem fAdoptExprCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H S Fr Δ lps k raw m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases h0 : raw = 0#64
  · rw [ite_eq_left h0]
    exact fFailCastB hext hl hm hfp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
  · rw [ite_eq_right h0]; exact hok h0

theorem fAdoptTcResCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H0 H1 S Fr Δ lps k raw m onErr onOk}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1) (hm : invH H1 Fr Δ lps k m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) :
    mAdoptTcRes Γc rt tc raw onErr onOk m := by
  dsimp only [mAdoptTcRes]
  have hfp1 := liveFootprint_mono_on hfp0 hbr.1
  obtain ⟨err, R, hme⟩ := hl.inv_err H1 Fr Δ lps k m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      have hfr1 := hfr hr
      ecallL hext hl.dec_drop_ok H1 S Fr Δ lps k raw m _ hm hfp1 hfr1.2.1
        fun _ H2 m2 hst2 hm2 =>
          let ⟨err', R', hme'⟩ := hl.inv_err H2 Fr Δ lps k m2 hm2
          ⟨err', R', hme', herr err' H2 m2
            (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm) (hl.inv_noDangling hm)
              (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1 hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr err H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases h0 : raw = 0#64
    · rw [ite_eq_left h0]
      exact fFailCastB hext hl hm hfp1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m2 hbr2 hm2 => herr ec H2 m2 (borrowStepH_trans hbr hbr2) hm2
    · rw [ite_eq_right h0]; exact hok h0

theorem fAdoptTcOptResCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H0 H1 S Fr Δ lps k raw m onErr onNone onSome}
    (hfp0 : LiveFootprint H0 S) (hbr : BorrowStepH S H0 H1) (hm : invH H1 Fr Δ lps k m)
    (hfr : raw ≠ 0#64 → FreshOwnedH H0 H1 S raw)
    (herr : ∀ ec H' m', BorrowStepH S H0 H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hnone : onNone m) (hsome : raw ≠ 0#64 → onSome raw m) :
    mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m := by
  dsimp only [mAdoptTcOptRes]
  have hfp1 := liveFootprint_mono_on hfp0 hbr.1
  obtain ⟨err, R, hme⟩ := hl.inv_err H1 Fr Δ lps k m hm
  refine ⟨err, R, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      have hfr1 := hfr hr
      ecallL hext hl.dec_drop_ok H1 S Fr Δ lps k raw m _ hm hfp1 hfr1.2.1
        fun _ H2 m2 hst2 hm2 =>
          let ⟨err', R', hme'⟩ := hl.inv_err H2 Fr Δ lps k m2 hm2
          ⟨err', R', hme', herr err' H2 m2
            (freshOwnedH_drop_to_borrow hfp0 (hl.inv_wf hm) (hl.inv_noDangling hm)
              (hl.inv_wf hm2) (hl.inv_noDangling hm2) hfr1 hst2) hm2⟩
    · rw [ite_eq_right hr]; exact herr err H1 m hbr hm
  · rw [ite_eq_right he]
    by_cases h0 : raw = 0#64
    · rw [ite_eq_left h0]; exact hnone
    · rw [ite_eq_right h0]; exact hsome h0

theorem fDec1NCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    (n : Nat) {H Fr Δ lps k m cont} (hm : invH H Fr Δ lps k m)
    (hcont : ∀ m', invH H Fr Δ lps k m' → cont m') :
    cDec1N Γc rt n cont m := by
  induction n generalizing m with
  | zero => exact hcont m hm
  | succ n' ih =>
    ecallL hext hl.dec_scalar_ok H Fr Δ lps k m _ hm fun _ m1 hm1 => ih hm1

theorem fTcFindCinfoCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H S Fr Δ lps k nm nmN m cont} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hnm : LiveNameIn H nm nmN) (henv0 : envP ≠ 0#64)
    (hcont : ∀ ci H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ LiveCInfoIn H' ci cval) → cont ci m') :
    mTcFindCinfo Γc tc nm cont m := by
  dsimp only [mTcFindCinfo]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := hl.inv_ptrs H Fr Δ lps k m hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  rw [ite_eq_right henv0]
  refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
  ecallL hext hl.envFind_ok H S Fr Δ lps k nm nmN m _ hm hfp hnm hcont

theorem fTcGetCinfoCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H S Fr Δ lps k nm nmN m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSnm : S nm) (hnm : LiveNameIn H nm nmN) (henv0 : envP ≠ 0#64)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ ci cval H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      lkenv.find? nmN = some cval → LiveCInfoIn H' ci cval → onOk ci m') :
    mTcGetCinfo Γc tc nm onErr onOk m := by
  dsimp only [mTcGetCinfo]
  refine fTcFindCinfoCastB hext hl hm hfp hnm henv0 fun ci H1 m1 hbr1 hm1 hci => ?_
  by_cases h0 : ci = 0#64
  · rw [ite_eq_left h0]
    exact fFailCastB hext hl hm1 (liveFootprint_mono_on hfp hbr1.1)
      (Or.inl rfl) (Or.inl rfl) (liveNameIn_liveObjAtH_l (liveNameIn_mono_on hbr1.1 hfp.1 hSnm hnm))
      fun ec H2 m2 hbr2 hm2 => herr ec H2 m2 (borrowStepH_trans hbr1 hbr2) hm2
  · rw [ite_eq_right h0]
    obtain ⟨cval, hfind, hsd⟩ := hci h0
    exact hok ci cval H1 m1 hbr1 hm1 hfind hsd

theorem fTcHasEtaCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H S Fr Δ lps k nm nmN m onErr onOk} (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hSnm : S nm) (hnm : LiveNameIn H nm nmN) (henv0 : envP ≠ 0#64)
    (herr : ∀ ec H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' → onErr ec m')
    (hok : ∀ b H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (b = true → ∃ iv, lkenv.find? nmN = some (.inductInfo iv) ∧ iv.hasEta = true) → onOk b m') :
    mTcHasEta Γc tc nm onErr onOk m := by
  dsimp only [mTcHasEta]
  refine fTcGetCinfoCastB hext hl hm hfp hSnm hnm henv0 herr
    fun ci cval H1 m1 hbr1 hm1 hfind hsd => ?_
  ecallL hext hl.cinfoIsInduct_ok H1 Fr Δ lps k ci cval m1 _ hm1 hsd fun isI m2 hm2 hisI => ?_
  dsimp only
  by_cases hi : isI ≠ 0#32
  · rw [ite_eq_left hi]
    obtain ⟨ivV, rfl⟩ := hisI.mp hi
    ecallL hext hl.cinfoVal_ok H1 Fr Δ lps k ci (.inductInfo ivV) m2 _ hm2 hsd
      fun iv m3 hm3 hiv _ _ => ?_
    ecallL hext hl.inductHasEta_ok H1 Fr Δ lps k iv ivV m3 _ hm3 (hiv ivV rfl)
      fun heta m4 hm4 hhe => ?_
    exact hok (decide (heta ≠ 0#32)) H1 m4 hbr1 hm4 fun hdec =>
      ⟨ivV, hfind, hhe.mp (of_decide_eq_true hdec)⟩
  · rw [ite_eq_right hi]
    exact hok false H1 m2 hbr1 hm2 fun hc => by cases hc

theorem fCollectAppArgsCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H FrBase Δ lps k e eE m cont} (hm : invH H FrBase Δ lps k m) (he : LiveExprIn H e eE)
    (hOom : ∀ m', invH H FrBase Δ lps k m' → cont 0#64 0#64 0#64 m')
    (hOk : ∀ data sz hd fnE (argEs : List LkExpr) (argPtrs : List (BitVec 64)) Fr' m',
      hd ≠ 0#64 → eE = argEs.foldl .app fnE → (∀ f a, fnE ≠ .app f a) →
      LiveExprIn H hd fnE → sz.toNat = argEs.length → ∀ (hptrs : argPtrs.length = argEs.length),
      8 * argEs.length < 2 ^ 64 →
      (∀ (i : Nat) (hi : i < argEs.length), LiveExprIn H (argPtrs[i]'(by omega)) argEs[i]) →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
        S hd ∧ ∀ (i : Nat) (hi : i < argEs.length), S (argPtrs[i]'(by omega))) →
      u64VecFrameF fops FrBase data argPtrs Fr' → invH H Fr' Δ lps k m' →
      cont data sz hd m') :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  ecallL hext hl.getAppNumArgs_ok H FrBase Δ lps k e eE m _ hm he fun n m1 hm1 hn => ?_; dsimp only
  obtain ⟨fnE, argEs, heEq, hnoApp, hnLen, hnFit⟩ := hn
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : argEs = [] := List.eq_nil_of_length_eq_zero (by rw [← hnLen, hn0]; rfl)
    subst hnil; simp only [List.foldl_nil] at heEq
    exact hOk 0#64 0#64 e fnE [] [] FrBase m1 (liveExprIn_ne_zero_l he) heEq hnoApp (heEq ▸ he)
      rfl rfl (by decide) (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ _ hSe => ⟨hSe, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (u64VecFrameF_nil fops FrBase) hm1
  · rw [ite_eq_right hn0]
    ecallL hext hl.u64VecAlloc_fresh_ok H FrBase Δ lps k n m1 _ hm1 (by omega) fun raw m2 h2 => ?_
    dsimp only
    rcases h2 with ⟨rfl, hm2⟩ | ⟨hraw0, hfreshR, capB, old, hcapLe, hcapLt, holdLen, hm2⟩
    · rw [ite_eq_left rfl]; exact hOom m2 hm2
    · rw [ite_eq_right hraw0]
      ecallL hext hl.u64VecFillFwd_ok H FrBase Δ lps k e eE fnE argEs raw capB old n m2 _ hfreshR
        hm2 he heEq hnoApp hnLen holdLen hcapLe hcapLt hraw0
        fun hd argPtrs m3 hhd hfnE hptrsLen hptrsDen hcl hm3 => ?_
      have huf : u64VecFrameF fops FrBase raw argPtrs
          (fops.pushAlloc FrBase raw capB (u64VecMem raw capB argPtrs)) := by
        refine ⟨?_, by rw [TcFrameOps.pushAlloc, fops.get_set]⟩
        rw [TcFrameOps.pushAlloc, fops.get_set]
        dsimp only [u64VecFrame]; rw [ite_eq_right hraw0]
        exact ⟨hfreshR, capB, by omega, hcapLt, rfl⟩
      exact hOk raw n hd fnE argEs argPtrs _ m3 hhd heEq hnoApp hfnE hnLen hptrsLen hnFit
        hptrsDen hcl huf hm3

theorem fRd64FromU64VecCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H FrBase Fr Δ lps k data xs i m cont}
    (huf : u64VecFrameF fops FrBase data xs Fr) (hm : invH H Fr Δ lps k m)
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hcont : cont xs[i.toNat] m) :
    mRd64 (data + i * 8#64) cont m := by
  have h := huf.1; dsimp only [u64VecFrame] at h
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at h; rcases h with ⟨rfl, _⟩; cases hi
  · rw [ite_eq_right hd0] at h; rcases h with ⟨_, capB, _, _, hfrEq⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    rw [hfrEq] at hCore
    have hsep : (u64VecMem data capB xs ⋆ ((fops.getTc FrBase).mem ⋆ Core)) m := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    exact u64VecMem_mRd64 hi hfit hsep hcont

theorem fRd64FromU64VecCastB_inner {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops
    Γext}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H FrBase Fr1 Fr2 Δ lps k d1 xs1 d2 xs2 i m cont}
    (h1 : u64VecFrameF fops FrBase d1 xs1 Fr1) (h2 : u64VecFrameF fops Fr1 d2 xs2 Fr2)
    (hm : invH H Fr2 Δ lps k m) (hi : i.toNat < xs1.length) (hfit : 8 * xs1.length < 2 ^ 64)
    (hcont : cont xs1[i.toNat] m) :
    mRd64 (d1 + i * 8#64) cont m := by
  have ha := h1.1; have hb := h2.1; dsimp only [u64VecFrame] at ha hb
  by_cases hd1 : d1 = 0#64
  · rw [ite_eq_left hd1] at ha; rcases ha with ⟨rfl, _⟩; cases hi
  · rw [ite_eq_right hd1] at ha; rcases ha with ⟨_, cap1, _, _, hfr1⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    by_cases hd2 : d2 = 0#64
    · rw [ite_eq_left hd2] at hb; rcases hb with ⟨_, hfr2⟩
      rw [hfr2, hfr1] at hCore
      have hsep : (u64VecMem d1 cap1 xs1 ⋆ ((fops.getTc FrBase).mem ⋆ Core)) m := by
        dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
      exact u64VecMem_mRd64 hi hfit hsep hcont
    · rw [ite_eq_right hd2] at hb; rcases hb with ⟨_, cap2, _, _, hfr2⟩
      rw [hfr2] at hCore; dsimp only [TcFrame.pushAlloc] at hCore; rw [hfr1] at hCore
      dsimp only [TcFrame.pushAlloc] at hCore
      have hsep : (u64VecMem d1 cap1 xs1 ⋆
          (u64VecMem d2 cap2 xs2 ⋆ (fops.getTc FrBase).mem ⋆ Core)) m := by fperm hCore
      exact u64VecMem_mRd64 hi hfit hsep hcont

theorem fRd64FromObjVecCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext}
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H FrBase Fr Δ lps k data cap xs i m cont}
    (hof : objVecFrameF fops FrBase data cap xs Fr) (hm : invH H Fr Δ lps k m)
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hcont : cont xs[i.toNat] m) :
    mRd64 (data + i * 8#64) cont m := by
  have h := hof.1; dsimp only [objVecFrame] at h
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at h; rcases h with ⟨rfl, _, _⟩; cases hi
  · rw [ite_eq_right hd0] at h; rcases h with ⟨_, capB, _, _, _, hfrEq⟩
    obtain ⟨Core, hCore, _⟩ := hl.inv_frame_sep hm
    rw [hfrEq] at hCore
    have hsep : (u64VecMem data capB xs ⋆ ((fops.getTc FrBase).mem ⋆ Core)) m := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    exact u64VecMem_mRd64 hi hfit hsep hcont

/-- Framed growable `mObjVecPushExpr` combinator with full `FreshOwnedBagH` accounting:
if push fails (OOM), drops `o` cleanly via `dec_drop_ok` (leaving `ownRest`); if push succeeds,
stores `o` into `xs ++ [o]` with `o :: ownRest` preserved! -/
theorem fObjVecPushCastB {Frame InBound bud env oc lkenv v tc rt st pool envP invH fops Γext Γc}
    (hext : ExtSub Γext Γc)
    (hl : TcDefEqStructCastBLowerH Frame InBound bud env oc lkenv v tc rt st pool envP invH
      fops Γext)
    {H0 H S FrBase Fr Δ lps k data sz cap xs o ownRest m cont}
    (hfp0 : LiveFootprint H0 S)
    (hof : objVecFrameF fops FrBase data cap xs Fr) (hsz : sz.toNat = xs.length)
    (hbag : FreshOwnedBagH H0 H S (o :: ownRest))
    (hRestLive : ∀ x ∈ ownRest, LkLiveObjAtH H x)
    (hm : invH H Fr Δ lps k m)
    (hFail : ∀ d' s' c' Fr' H' m', objVecFrameF fops FrBase d' c' xs Fr' → s'.toNat = xs.length →
      LkHeapLeOn (HeapReach H (fun p => S p ∨ ∃ x ∈ ownRest, p = x)) H H' →
      FreshOwnedBagH H0 H' S ownRest → invH H' Fr' Δ lps k m' → cont d' s' c' 0#32 m')
    (hOk : ∀ d' s' c' Fr' m', objVecFrameF fops FrBase d' c' (xs ++ [o]) Fr' →
      s'.toNat = xs.length + 1 → invH H Fr' Δ lps k m' → cont d' s' c' 1#32 m') :
    mObjVecPushExpr Γc rt data sz cap o cont m := by
  have hdoFail : ∀ d' c' Fr' m', objVecFrameF fops FrBase d' c' xs Fr' → invH H Fr' Δ lps k m' →
      cDec Γc rt o (cDec Γc rt 1#64 (cont d' sz c' 0#32)) m' := fun d' c' Fr' m' hof' hm' => by
    let S' := HeapReach H (fun p => S p ∨ ∃ x ∈ ownRest, p = x)
    have hfpS := liveFootprint_mono_on hfp0 hbag.1
    have hfp' : LiveFootprint H S' :=
      liveFootprint_reach (hl.inv_noDangling hm') fun p hp =>
        hp.elim (hfpS.2 p) fun ⟨x, hx, hpx⟩ => hpx ▸ hRestLive x hx
    have hdropO : LkDecDropSafe H S' o :=
      freshOwnedBagH_drop_safe_head hfp0 (hl.inv_wf hm') (hl.inv_noDangling hm') hbag
    ecallL hext hl.dec_drop_ok H S' Fr' Δ lps k o m' _ hm' hfp' hdropO fun _ H1 m1 hst1 hm1 => ?_
    have hbag1 : FreshOwnedBagH H0 H1 S ownRest :=
      freshOwnedBagH_drop_head (hl.inv_wf hm') (hl.inv_noDangling hm')
        (hl.inv_wf hm1) (hl.inv_noDangling hm1) hfp'.1 (fun _ hp => TwoZoneReach.root (Or.inl hp))
        (fun x hx => TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩)) hbag hst1
    ecallL hext hl.dec_scalar_ok H1 Fr' Δ lps k m1 _ hm1 fun _ m2 hm2 =>
      hFail d' sz c' Fr' H1 m2 hof' hsz hst1.1 hbag1 hm2
  have hdoStore : ∀ d' c' Fr' m', objVecFrameF fops FrBase d' c' xs Fr' → d' ≠ 0#64 →
      xs.length + 1 ≤ c'.toNat → invH H Fr' Δ lps k m' →
      mWr64 (d' + sz * 8#64) o (cDec Γc rt 1#64 (cont d' (sz + 1#64) c' 1#32)) m' := by
    intro d' c' Fr' m' hof' hd0 hltC hm'
    have h1 := hof'.1; dsimp only [objVecFrame] at h1; rw [ite_eq_right hd0] at h1
    rcases h1 with ⟨hfreshD, capB, hcapLe, hcapLt, _, htcEq⟩
    obtain ⟨Core, hCore, hRe⟩ := hl.inv_frame_sep hm'
    rw [htcEq] at hCore
    have hsep : (u64VecMem d' capB xs ⋆ ((fops.getTc FrBase).mem ⋆ Core)) m' := by
      dsimp only [TcFrame.pushAlloc] at hCore; fperm hCore
    have hszEq : sz = BitVec.ofNat 64 xs.length :=
      BitVec.eq_of_toNat_eq (by rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hszEq]
    refine u64VecMem_push_mWr64 (by omega) hcapLt hsep fun m1 hm1 => ?_
    have hm1' : invH H (fops.setTc Fr' ⟨(fops.getTc Fr').allocs,
        u64VecMem d' capB (xs ++ [o]) ⋆ (fops.getTc FrBase).mem⟩) Δ lps k m1 :=
      hRe (u64VecMem d' capB (xs ++ [o]) ⋆ (fops.getTc FrBase).mem) m1 (by fperm hm1)
    have hFrEq : fops.setTc Fr' ⟨(fops.getTc Fr').allocs,
        u64VecMem d' capB (xs ++ [o]) ⋆ (fops.getTc FrBase).mem⟩ =
        fops.pushAlloc FrBase d' capB (u64VecMem d' capB (xs ++ [o])) := by
      rw [htcEq]; dsimp only [TcFrame.pushAlloc, TcFrameOps.pushAlloc]
      rw [hof'.2, fops.set_set]
    rw [hFrEq] at hm1'
    have hof2 : objVecFrameF fops FrBase d' c' (xs ++ [o])
        (fops.pushAlloc FrBase d' capB (u64VecMem d' capB (xs ++ [o]))) := by
      refine ⟨?_, by rw [TcFrameOps.pushAlloc, fops.get_set]⟩
      rw [TcFrameOps.pushAlloc, fops.get_set]; dsimp only [objVecFrame]; rw [ite_eq_right hd0]
      exact ⟨hfreshD, capB, hcapLe, hcapLt, by simp [hltC], rfl⟩
    have hsz1 : (sz + 1#64).toNat = xs.length + 1 := by
      rw [BitVec.toNat_add, hsz, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    ecallL hext hl.dec_scalar_ok H _ Δ lps k m1 _ hm1' fun _ m2 hm2 => by
      rw [← hszEq]; exact hOk d' (sz + 1#64) c' _ m2 hof2 hsz1 hm2
  dsimp only [mObjVecPushExpr]
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc]
    have hcapBound : 8 * cap.toNat < 2 ^ 64 := by
      have h1 := hof.1; dsimp only [objVecFrame] at h1
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0] at h1; rcases h1 with ⟨_, rfl, _⟩; decide
      · rw [ite_eq_right hd0] at h1; rcases h1 with ⟨_, capB, hle, hlt, _, _⟩; omega
    have hwantNat : (sz + 1#64).toNat = cap.toNat + 1 := by
      rw [hsc, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hult : cap.ult (sz + 1#64) = true := by
      simp only [BitVec.ult, hwantNat, decide_eq_true_eq]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    ecallL hext hl.vecNextCap_ok H Fr Δ lps k cap (sz + 1#64) m _ hm fun ncap m1 hm1 hnc => ?_
    dsimp only
    by_cases hn0 : ncap = 0#64
    · rw [ite_eq_left hn0]; exact hdoFail data cap Fr m1 hof hm1
    · rw [ite_eq_right hn0]
      obtain ⟨hncLe, hncFit⟩ := hnc hn0
      have hxsCap : xs.length = cap.toNat := by rw [← hsz, hsc]
      have hxsNcap : xs.length + 1 ≤ ncap.toNat := by omega
      ecallL hext hl.u64VecAlloc_grow_ok H FrBase Fr Δ lps k data cap ncap xs m1 _ hof hm1
        hn0 (by omega) hncFit fun raw m2 h2 => ?_; dsimp only
      rcases h2 with ⟨rfl, hm2⟩ | ⟨hraw0, Fr2, hof2, hm2⟩
      · rw [ite_eq_left rfl]; exact hdoFail data cap Fr m2 hof hm2
      · rw [ite_eq_right hraw0]; exact hdoStore raw ncap Fr2 m2 hof2 hraw0 hxsNcap hm2
  · rw [ite_eq_right hsc]
    have hd0 : data ≠ 0#64 := fun h0 => by
      have h1 := hof.1; dsimp only [objVecFrame] at h1; rw [ite_eq_left h0] at h1
      rcases h1 with ⟨rfl, rfl, _⟩
      exact hsc (BitVec.eq_of_toNat_eq (by simpa using hsz))
    have hltC : xs.length + 1 ≤ cap.toNat := by
      have h1 := hof.1; dsimp only [objVecFrame] at h1; rw [ite_eq_right hd0] at h1
      rcases h1 with ⟨_, _, _, _, hle, _⟩
      have hne : sz.toNat ≠ cap.toNat := fun heq => hsc (BitVec.eq_of_toNat_eq heq)
      omega
    exact hdoStore data cap Fr m hof hd0 hltC hm

end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 TcDefEqStructCastBLowerH
#assert_std3 UnivHeapTcExtraCastBExternsH
#assert_std3 mkTcDefEqStructCastBLowerH_of_concreteHeapCore
#assert_std3 fFailCastB
#assert_std3 fErrCodeCastB
#assert_std3 fAdoptExprCastB
#assert_std3 fAdoptTcResCastB
#assert_std3 fAdoptTcOptResCastB
#assert_std3 fDec1NCastB
#assert_std3 fTcFindCinfoCastB
#assert_std3 fTcGetCinfoCastB
#assert_std3 fTcHasEtaCastB
#assert_std3 fCollectAppArgsCastB
#assert_std3 fRd64FromU64VecCastB
#assert_std3 fRd64FromU64VecCastB_inner
#assert_std3 fRd64FromObjVecCastB
#assert_std3 fObjVecPushCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
