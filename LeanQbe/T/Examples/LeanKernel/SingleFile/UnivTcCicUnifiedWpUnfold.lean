/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Unified Exact-`LkRcAcc` AccelHook & Delta-Unfold Externs
(`SingleFile/UnivTcCicUnifiedWpUnfold`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of the `AccelHook` and
`Delta-Unfold` externs over `SfUnifiedTcInvAt` with exact `LkRcAcc` ST refcount accounting and
19-rule `IsDefEqCastB` — **ZERO `SfMapEvictSafe`**, **ZERO `LkDecOomSafeOnExt`**, **ZERO mocks**:

1. **`sfu_accel_sound`**: real compiled `lk_tc_accel_dispatch` (Plain `hooks = 0` AND Live Mode-V
   `hooks ≠ 0`, including `SF-4a` `NativeBinCb` via `sfUnifiedModeVAccelSound_of_nativeBinCb8`),
   returning `(if ar = 0 then R else rcAdd1 R ar, A, F)` with 19-rule `IsDefEqCastB`!
2. **`SfUnifiedPolyInstBridge`**: exact-`LkRcAcc` polymorphic instantiation bridge invoked ONLY
   when `dvVal.structHasLevelParam = true ∧ cvLps ≠ [] ∧ us ≠ []` (for all monomorphic /
   level-param-free definitions, `lkExprInstantiateLParamsFastExtSpec` runs directly!).
3. **`sfu_unfoldDef_sound`**: discharges BOTH `lk_tc_unfold_definition` AND
   `lk_sf_tc_unfold_definition` over `SfUnifiedTcInvAt` using `sfu_mapFind_spec`,
   `sfu_mapInsert_spec` (ZERO `SfMapEvictSafe`!), `lkRcAcc_alloc_steal2`, `sfu_lk_dec_spec`, and
   `lkUnfoldConst_isDefEqCastB` / `lkUnfoldAppSpine_isDefEqCastB`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpUnfold leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact-RC Unfold Callee Specs & `SfUnifiedPolyInstBridge` -/

/-- Exact-RC compiled unfold-core spec using `lkExprMapInsertRcLiveSpec lkDecExtCoreSpec`
(backed by the exact same 801-fn `sfLowerCompiledMod` — ZERO mocks!). -/
abbrev SfUnifiedUnfoldCoreSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldCoreLiveSpec (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) lkExprMapFindLiveSpec
    lkExprInstantiateLParamsExtSpec (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) lkDecExtCoreSpec

/-- Exact-RC compiled plain unfold-definition spec (`lk_tc_unfold_definition`, ZERO mocks). -/
abbrev SfUnifiedUnfoldDefPlainSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldDefinitionLiveSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)

/-- Exact-RC compiled Mode-V unfold-definition spec (`lk_sf_tc_unfold_definition`, ZERO mocks). -/
abbrev SfUnifiedUnfoldDefSpec (Ψ : CodeSpecEnv) : Spec [i64, i64] [i64] :=
  lkSfTcUnfoldDefinitionSpec (lkTcAccelDispatchSpec Ψ)
    (lkSfTcUnfoldAppSpineSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
      (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec))
    SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec

/-- Exact-`LkRcAcc` scoped polymorphic instantiation bridge: invoked ONLY when
`dvVal.structHasLevelParam = true ∧ cvLps ≠ [] ∧ us ≠ []` (for all monomorphic / level-param-free
definitions, `lkExprInstantiateLParamsFastExtSpec` runs directly and this bridge is never called!).
-/
@[expose] def SfUnifiedPolyInstBridge {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
    (F : Mem 64 → Prop) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (valp clp usp : BitVec 64) (dvVal : LkExpr) (cvLps : List LkName) (us : List LkLevel)
    (m : Mem 64) (Q : Post [i64]),
    dvVal.structHasLevelParam = true → cvLps ≠ [] → us ≠ [] →
    LiveExprIn H valp dvVal → LiveLpsIn H clp cvLps →
    LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp →
    SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m →
    (∀ res H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res (dvVal.instantiateLParamsPure cvLps us)) →
      Q (res, ()) m') →
    lkExprInstantiateLParamsSpec (cfg.base.rt, cfg.base.pool, valp, clp, usp, ()) m Q
      (fun _ _ _ _ => False)

end

/-! ## 2. Private Pure & Separation Helpers for AccelHook & Delta-Unfold -/

private theorem allocMapUnion_insert_right {B A : AllocMap} {p : BitVec 64} {c : Nat}
    (hNone : allocMapUnion B A p = none) :
    (∀ q, B q = none ∨ A q = none) →
    (∀ q, B q = none ∨ (A.insert p c) q = none) ∧
    allocMapUnion B (A.insert p c) = (allocMapUnion B A).insert p c := by
  have hBp : B p = none := by
    cases h : B p with
    | none => rfl
    | some c0 => unfold allocMapUnion at hNone; rw [h] at hNone; cases hNone
  intro hdisj; constructor
  · intro q; by_cases hqp : q = p
    · subst hqp; exact Or.inl hBp
    · rw [AllocMap.insert_ne _ hqp]; exact hdisj q
  · funext q; unfold allocMapUnion
    by_cases hqp : q = p
    · subst hqp; rw [hBp, AllocMap.insert_self, AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]

private theorem liveList_to_chainAt_u {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} {α : Type}
    {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      lkListChainAt xs.length p m
  | [], _, h => by rw [h]; rfl
  | _ :: tl, _, ⟨_, tp, hc, _, htl⟩ => by
    obtain ⟨F, hcell⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨hc.2.1, tp, F, hcell, liveList_to_chainAt_u hinv htl⟩

private theorem lkMkAppSpine_inj_u : ∀ (a b : LkExpr) (xs ys : List LkExpr),
    (∀ x y, a ≠ .app x y) → (∀ x y, b ≠ .app x y) →
    lkMkAppSpine a xs.reverse = lkMkAppSpine b ys.reverse → a = b ∧ xs = ys := by
  intro a b xs; induction xs with
  | nil =>
    intro ys ha hb heq
    cases ys with
    | nil => exact ⟨by simpa [lkMkAppSpine] using heq, rfl⟩
    | cons y yr =>
      simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.reverse_nil] at heq
      exact absurd heq (ha _ _)
  | cons x xr ih =>
    intro ys ha hb heq
    cases ys with
    | nil =>
      simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.reverse_nil] at heq
      exact absurd heq.symm (hb _ _)
    | cons y yr =>
      simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at heq
      injection heq with h1 h2; subst h2
      obtain ⟨hab, hxy⟩ := ih yr ha hb h1; exact ⟨hab, congrArg (x :: ·) hxy⟩

private theorem denVOfHC_appSpine_parts {InBound bud env oc lkenv lps v Δ} :
    ∀ {fnE : LkExpr} (revE : List LkExpr),
      lkExprLC (lkMkAppSpine fnE revE.reverse) →
      TrExprCohSub InBound bud env oc lkenv lps v Δ (lkMkAppSpine fnE revE.reverse) →
      lkExprLC fnE ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ fnE ∧
      (∀ a ∈ revE, lkExprLC a ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ a) := by
  intro fnE revE; induction revE with
  | nil => intro hlc hcoh; exact ⟨by simpa [lkMkAppSpine] using hlc,
      by simpa [lkMkAppSpine] using hcoh, fun _ h => by cases h⟩
  | cons a rest ih =>
    intro hlc hcoh
    have hsp : lkMkAppSpine fnE (a :: rest).reverse = .app (lkMkAppSpine fnE rest.reverse) a := by
      simp [lkMkAppSpine, List.reverse_cons, List.foldl_append]
    rw [hsp] at hlc hcoh
    obtain ⟨hlcF, hlcA⟩ := (lkExprLC_app_iff _ _).mp hlc
    obtain ⟨h1, h2, h3⟩ := ih hlcF hcoh.2.1
    exact ⟨h1, h2, fun x hx =>
      (List.mem_cons.mp hx).elim (fun heq => heq ▸ ⟨hlcA, hcoh.2.2⟩) (h3 x)⟩

private theorem liveExpr_appSpine_reach_u {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {S : BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) (hcl : HeapClosed H S) :
    ∀ {e : BitVec 64} {eE : LkExpr}, S e → LiveExprIn H e eE →
      ∃ (hd : BitVec 64) (fnE : LkExpr) (revP : List (BitVec 64)) (revE : List LkExpr),
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H hd fnE ∧
        revP.length = revE.length ∧
        (∀ i (hi : i < revP.length) (hi' : i < revE.length),
          LiveExprIn H (revP[i]'hi) (revE[i]'hi') ∧ S (revP[i]'hi)) ∧
        eE = lkMkAppSpine fnE revE.reverse ∧
        lkAppSpineMem m e hd revP.length ∧ lkAppRevArgsMem m e hd revP := by
  intro e eE; induction eE generalizing e with
  | app f a ihf _ =>
    intro hSe he; rcases he with ⟨fp, ap, hc, hf, ha⟩
    have hSfp : S fp := hcl _ _ hSe (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩)
    have hSap : S ap := hcl _ _ hSe (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩)
    obtain ⟨hd, fnE, revP, revE, hna, hhd, hlen, hargs, hsp, hsm, hrm⟩ := ihf hSfp hf
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
    refine ⟨hd, fnE, ap :: revP, a :: revE, hna, hhd, by simp [hlen], fun i hi hi' => ?_,
      ?_, ?_, ?_⟩
    · cases i with
      | zero => exact ⟨ha, hSap⟩
      | succ j =>
        exact hargs j (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hi'; omega)
    · simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil]; exact congrArg (LkExpr.app · a) hsp
    · exact ⟨hc.2.1, hdr, fp, _, BitVec.eq_of_toNat_eq (by simpa using htag), by fperm hm, hsm⟩
    · exact ⟨fp, _, _, by fperm hm, by fperm hm, hrm⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro _ he
    obtain ⟨hd, fnE, revP, revE, hna', hhd, hlen, _, hsp, hsm, hrm⟩ :=
      liveExpr_appSpine_nonApp hinv he fun _ _ h => by cases h
    have hrevENil : revE = [] := by
      cases revE with
      | nil => rfl
      | cons y yr =>
        simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at hsp
        cases hsp
    have hnil : revP = [] := by
      cases revP with
      | nil => rfl
      | cons _ _ => rw [hrevENil] at hlen; simp at hlen
    subst hnil
    exact ⟨hd, fnE, [], revE, hna', hhd, hlen, (fun _ hi _ => by cases hi), hsp, hsm, hrm⟩

private theorem vLCtxLookupBVar_lt :
    ∀ (es : List (Option LkName × VLocalDecl)) (i : Nat) (e' : VExpr),
      vLCtxLookupBVar es i = some e' → i < es.length := by
  intro es; induction es with
  | nil => intro i e' h; simp [vLCtxLookupBVar] at h
  | cons hd tl ih =>
    rcases hd with ⟨_, d⟩
    intro i e' h; cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j =>
      cases d with
      | vlam _ =>
        simp only [vLCtxLookupBVar] at h
        cases h0 : vLCtxLookupBVar tl j with
        | none => simp [h0] at h
        | some v => exact Nat.succ_lt_succ (ih j v h0)
      | vlet _ _ =>
        simp only [vLCtxLookupBVar] at h
        cases h0 : vLCtxLookupBVar tl j with
        | none => simp [h0] at h
        | some v => exact Nat.succ_lt_succ (ih j v h0)

private theorem trExprS_bvar_le {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' → e.structLooseBVarRange ≤ Δ.entries.length := by
  intro Δ e e' h; induction h with
  | bvar hl =>
    have hlt := vLCtxLookupBVar_lt _ _ _ hl
    simp [LkExpr.structLooseBVarRange]; omega
  | fvar _ | sort _ | const _ | lit => simp [LkExpr.structLooseBVarRange]
  | app _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange]; exact Nat.max_le.mpr ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [LkExpr.structLooseBVarRange]
    simp only [VLCtx.pushLam, List.length_cons] at ih2
    exact Nat.max_le.mpr ⟨ih1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [LkExpr.structLooseBVarRange]
    simp only [VLCtx.pushLet, List.length_cons] at ih3
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ih1, ih2⟩, by omega⟩
  | mdata _ ih | proj _ _ _ ih => simpa [LkExpr.structLooseBVarRange] using ih

private theorem structLooseBVarRange_instL_u (ps : List LkName) (us : List LkLevel) :
    ∀ e : LkExpr,
      (e.instantiateLParamsPure ps us).structLooseBVarRange = e.structLooseBVarRange := by
  intro e; by_cases hE : ps.isEmpty ∨ us.isEmpty
  · unfold LkExpr.instantiateLParamsPure; rw [ite_eq_left hE]
  · induction e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]; try rfl
    | app f a ihf iha =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, ihf, iha]
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, iht, ihb]
    | letE _ t v b _ iht ihv ihb =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, iht, ihv, ihb]
    | mdata _ e ihe | proj _ _ e ihe =>
      rw [LkExpr.instantiateLParamsPure, ite_eq_right hE]
      simp only [LkExpr.structLooseBVarRange, ihe]

private theorem sfu_dec_scalar1_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k m}
    {Q : Post [i32]}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) m Q (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  have hEq : H.decSharedAt 1#64 = H := by
    unfold LkHeapMap.decSharedAt; cases h : H 1#64 with
    | none => rfl
    | some o => have hns := (hwfH 1#64 o h).2; simp [isTaggedScalar] at hns
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, _, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ (cs.mem cfg.base.st ⋆ F)
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest :=
    lkExtFramed_sep_right (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs) hFr)
  refine lkTwoZoneExt_dec_nonfree_step (F := Frest) hExtFr
    (by dsimp only [Frest]; fperm hmem) (Or.inr (Or.inl (by decide))) fun m' hm' => ?_
  rw [hEq] at hm'
  exact hQ 0#32 m' ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Frest] at hm'; fperm hm'⟩

private theorem sfu_accel_sound_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k}
    {e e' Aty m} {Q : Post [i64]} (hv : okV lps)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar, A, F) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    lkTcAccelDispatchSpec Ψ (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  obtain ⟨eE, he, hlcE, hcohE, htrE⟩ := hd
  have hdOrig : denVOfHC InBound bud env oc lkenv lps v H Δ e e' := ⟨eE, he, hlcE, hcohE, htrE⟩
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  have hm0 : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m :=
    ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl,
     hcompat, hndV, hch, hlp, hrlp, hmem⟩
  dsimp only [lkTcAccelDispatchSpec]
  refine ⟨cfg.base.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hh0 : cfg.base.hooks = 0#64
  · rw [ite_eq_left hh0]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
      fun h => absurd rfl h
  · rw [ite_eq_right hh0]
    have hHsep : (SfUnifiedHooksMem cfg Ψ ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ F)) m := by
      fperm hmem
    obtain ⟨mH, mR, huH, hdH, hH, hmR⟩ := sep_iff.mp hHsep
    rcases hH with ⟨h0, _⟩ | ⟨_, cb, cbCtx, inHook, wpMode, hits, misses, rej, hHmem, hSound⟩
    · exact absurd h0 hh0
    have hmHook : (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ F)) m :=
      sep_iff.mpr ⟨mH, mR, huH, hdH, hHmem, hmR⟩
    have mkRej : ∀ m',
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ F)) m' →
        Q (0#64, ()) m' := fun m' hm' =>
      hQ 0#64 H m' (LkHeapLeOn.refl _ H)
        (by rw [ite_eq_left rfl]
            refine ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
              hcs, hfl, hcompat, hndV, hch, hlp, hrlp, ?_⟩
            have h1 := sep_mono (P' := SfUnifiedHooksMem cfg Ψ) (fun _ hx =>
              Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej + 1#64, hx, hSound⟩) hm'
            fperm h1)
        fun h => absurd rfl h
    refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, _, hmHook, ?_⟩
    by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hdis]
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
        fun h => absurd rfl h
    · rw [ite_eq_right hdis]
      have hcb0 : cb ≠ 0#64 := fun h => hdis (Or.inl h)
      have hwp0 : wpMode ≠ 0#32 := fun h => hdis (Or.inr (Or.inl h))
      have hin0 : inHook = 0#32 := Decidable.of_not_not fun h => hdis (Or.inr (Or.inr h))
      have heP := liveExpr_ptr_props he
      rw [ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2.1] at hs; cases hs)]
      obtain ⟨eHdr, eData, Re, hmED, _⟩ :=
        liveExprIn_to_exprHash hinv he (Q := fun _ _ => True) (X := fun _ _ _ _ => False) trivial
      refine ⟨eHdr, _, by fperm hmED, ?_⟩
      by_cases htag5 : eHdr.tag ≠ 5#8
      · rw [ite_eq_left htag5]; exact mkRej
      · rw [ite_eq_right htag5]
        refine ⟨eData, ⟨Re, hmED⟩, ?_⟩
        by_cases hgr : lkDataIsGround eData = false
        · rw [ite_eq_left hgr]; exact mkRej
        · rw [ite_eq_right hgr]
          refine ⟨cfg.base.st, cfg.base.rt, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          let Fmal : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
              cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
              dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
            cs.mem cfg.base.st ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ F
          refine lkTwoZoneExt_malloc_buf (by dsimp only [Fmal]; fperm hmHook :
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
             Fmal) m) fun raw m1 hres => ?_
          dsimp only
          rcases hres with ⟨rfl, hm1⟩ |
            ⟨capRaw, hrawNe, _, h96le, _, _, _, hfitRaw, hrawExtNone, _, hm1⟩
          · rw [ite_eq_left rfl]
            have hm1Inv : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m1 := by
              have hH' := sep_mono (P' := SfUnifiedHooksMem cfg Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb, cbCtx, inHook, wpMode, hits, misses, rej, hx, hSound⟩)
                (by dsimp only [Fmal] at hm1; fperm hm1 :
                  (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ _) m1)
              exact ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
                hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by fperm hH'⟩
            exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm1Inv (Or.inl rfl)
              (Or.inl rfl) (Or.inl rfl) fun H' m2 hle hm2 =>
                hQ 0#64 H' m2 hle.to_on (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
          · rw [ite_eq_right hrawNe]
            have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
            have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
              (by omega) (by omega)
              (by fperm hm1 :
                (region raw capRaw ⋆
                 (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                   ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆ Fmal)) m1)
            let FrEnv : Mem 64 → Prop :=
              region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
              lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
                dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
              cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ F
            have hEsep :
                (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                 FrEnv) m1 := by
              dsimp only [Fmal] at hspRaw; dsimp only [FrEnv]; fperm hspRaw
            obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
              hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer, hPowE⟩, hmRE⟩ := sep_iff.mp hEsep
            have hveq : ver = cfg.base.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
            have hE' : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
                (lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
                 cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
                 (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) mE := by fperm hmE
            have hComb := sep_iff.mpr ⟨mE, mRE, huE, hdE, hE', hmRE⟩
            let R1 : Mem 64 → Prop :=
              lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
              cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
              cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
              cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
              cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
              lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
              cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
              cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              region (cfg.base.st + 24#64) 16 ⋆ cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
              cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
              (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl) ⋆
              region (raw + 96#64) (capRaw - 96) ⋆
              LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
              lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆ F
            refine ⟨cfg.base.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
            refine ⟨cfg.base.envVer, by
              dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
              fun m2 hm2 => ?_⟩
            have hm2Core : SfUnifiedCoreInv cfg fvSt H R A Δ lps k raw capRaw
                (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                   0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
                 region (raw + 96#64) (capRaw - 96) ⋆ F) m2 := by
              have h2 : ((cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
                  (lkEnvStructMem cfg.base.envP eE' cE lE tE qi tl ⋆
                   cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) uE ⋆
                   (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) ⋆
                  (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64
                     0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
                   region (raw + 96#64) (capRaw - 96) ⋆
                   LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
                     ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                   lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                     cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
                     dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
                   cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                   cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
                   cs.mem cfg.base.st ⋆
                   cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                   lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
                   F)) m2 := by
                dsimp only [R1] at hm2; unfold lkTypeCheckerMem; fperm hm2
              have hEnvBack := sep_mono
                (P' := lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv)
                (fun mx hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.base.envVer, uE, qi, tl, sl,
                  hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩,
                  fun cap0 Rc0 hcap0 hc0 => by
                    have hcapE : cap0 = cE := by
                      unfold lkEnvStructMem at hx
                      exact Option.some.inj ((loadVal_cell64 hcap0).symm.trans
                        (loadVal_cell64 (by fperm hx)))
                    subst hcapE
                    exact hPowE cap0 _ (by unfold lkEnvStructMem at hmE; fperm hmE) hc0⟩) h2
              exact ⟨dyn, cs, R_pin, hrawExtNone, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc,
                hRlive, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by fperm hEnvBack⟩
            refine hSound fvSt H R A Δ lps k raw e e' Aty cb cbCtx inHook wpMode hits misses rej
              dyn.fl capRaw F m2 _ hv hFr hdOrig heT hcb0 hwp0 hin0 hrawNe h96le hfl hm2Core
              fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
                fuelN cenv' cver' m3 hle' hflN hErrR hOkR
                ⟨dyn', cs', R_pin', hrawNone', hdisj', hwf', hnd', htc', hmpz', hmpzB', hcs0',
                 hrc', hRlive', hcs', _, hcompat', hndV', hch', hlp', hrlp', hm3⟩ => ?_
            let R3 : Mem 64 → Prop :=
              LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                ((allocMapUnion cs'.bufLive A).insert raw capRaw) ⋆
              cell64 cfg.base.tc cfg.base.st ⋆
              lkLocalCtxMem (cfg.base.tc + 8#64) dyn'.head dyn'.numIdx cfg.base.pool ⋆
              cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
              cell (t := i32) (cfg.base.tc + 36#64) dyn'.er ⋆
              cell64 (cfg.base.tc + 40#64) dyn'.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn'.recD ⋆
              cell64 (cfg.base.tc + 56#64) dyn'.maxRecD ⋆
              lkKernelDiagMem (cfg.base.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
              cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
              cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
              cs'.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
              region (raw + 96#64) (capRaw - 96) ⋆ F
            refine ⟨dyn'.fl, fuelN, werr, ew', wcE, wcC, wcL, dcE, dcC, dcL, cenv', cver', uc',
              pi', cpi', R3, by unfold lkTypeCheckerMem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
            let FrM4 : Mem 64 → Prop :=
              lkTypeCheckerMem cfg.base.tc cfg.base.st dyn'.head dyn'.numIdx cfg.base.pool
                cfg.base.defSafety dyn'.er dyn'.lpP dyn'.recD dyn'.maxRecD fuelN dyn'.err dyn'.pad
                dyn'.d1 dyn'.d2 dyn'.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
              lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
              (cs'.mem cfg.base.st ⋆ F)
            have hm4Mrg :
                (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                   ((allocMapUnion cs'.bufLive A).insert raw capRaw) ⋆
                 region raw capRaw ⋆ FrM4) m4 := by
              have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                  (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
                    ((allocMapUnion cs'.bufLive A).insert raw capRaw) ⋆ FrM4)) m4 := by
                dsimp only [FrM4, R3] at hm4 ⊢; unfold lkTypeCheckerMem; fperm hm4
              rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)] at hsp4; fperm hsp4
            have hEraseEq : ((allocMapUnion cs'.bufLive A).insert raw capRaw).erase raw =
                allocMapUnion cs'.bufLive A := by
              funext q; by_cases hq : q = raw
              · subst hq; simp [AllocMap.erase, hrawNone']
              · simp [AllocMap.erase, AllocMap.insert, hq]
            refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
              (by rw [hEraseEq]
                  exact lkExtFramed_sep_right (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs')
                    hFr))
              hm4Mrg fun m5 hm5 => ?_
            rw [hEraseEq] at hm5
            have hm5Inv : SfUnifiedTcInvAt cfg Ψ fvSt H'
                (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R, A, F) Δ lps k m5 := by
              have hH5 := sep_mono (P' := SfUnifiedHooksMem cfg Ψ) (fun _ hx =>
                Or.inr ⟨hh0, cb', cbCtx', ih', wm', hi', mi', rj', hx, hSound⟩)
                (by dsimp only [FrM4] at hm5; fperm hm5 :
                  (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆ _) m5)
              exact ⟨hFr, { dyn' with fl := fuelN }, cs', R_pin', hdisj', hwf', hnd', htc', hmpz',
                hmpzB', hcs0', hrc', hRlive', hcs', hflN, hcompat', hndV', hch', hlp', hrlp',
                by fperm hH5⟩
            dsimp only; by_cases hw0 : werr ≠ 0#32
            · rw [ite_eq_left hw0, ite_eq_right (by rw [hErrR hw0]; decide)]
              have hcondF : ¬ (werr = 0#32 ∧ r ≠ 0#64) := fun hc => hw0 hc.1
              rw [ite_eq_right hcondF] at hm5Inv
              have hfpRc : LiveFootprint H (sfRcReach cfg H R) :=
                liveFootprint_reach hndH fun q hq =>
                  hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
              exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm5Inv (Or.inl rfl)
                (Or.inl rfl) (Or.inl rfl) fun H6 m6 hle6 hm6 =>
                  hQ 0#64 H6 m6 (hle'.trans (hle6.to_on.anti (heapReach_of_heapLeOn hfpRc hle'
                    fun _ hp => TwoZoneReach.root hp)))
                    (by rw [ite_eq_left rfl]; exact hm6) fun h => absurd rfl h
            · rw [ite_eq_right hw0]
              have hwEq : werr = 0#32 := Decidable.of_not_not hw0
              have hRmatch : (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) =
                  (if r = 0#64 then R else rcAdd1 R r) := by
                by_cases hr0 : r = 0#64
                · rw [ite_eq_left hr0, ite_eq_right (by simp [hr0])]
                · rw [ite_eq_right hr0, ite_eq_left ⟨hwEq, hr0⟩]
              rw [hRmatch] at hm5Inv
              exact hQ r H' m5 hle' hm5Inv fun hr0 => hOkR hwEq hr0

private theorem sfu_unfoldCore_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k}
    {e eE m} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : ∀ H' R' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m' →
      LkNoNonMissingSyntaxMData (LiveNatIn H') m')
    (he : LiveExprIn H e eE)
    (hSmall : (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
        dv.toConstantVal.levelParams.length < 2 ^ 64) ∧
      (∀ nm us, eE = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfUnifiedPolyInstBridge cfg Ψ)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → ∃ rE, LiveExprIn H' res rE ∧ lkExprLC rE ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', TrExprCohSub InBound bud env oc lkenv lps v Δ rE ∧
            TrExprS env lkenv lps Δ rE r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (res, ()) m') :
    SfUnifiedUnfoldCoreSpec (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := hm.to_heapWf
  dsimp only [SfUnifiedUnfoldCoreSpec, lkTcUnfoldCoreLiveSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
      fun h => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    have husSmall : us.length < 2 ^ 64 := hSmall.2 nm us rfl
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    have heOrig : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hc, hnm, hus, hdb⟩
    rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, _, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
    have hm0 : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m :=
      ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl,
       hcompat, hndV, hch, hlp, hrlp, hmem⟩
    have hfpRc : LiveFootprint H (sfRcReach cfg H R) :=
      liveFootprint_reach hndH fun q hq =>
        hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
    dsimp only [lkCps, lkTcIsDeltaSpec]
    refine ⟨e, 0, by
      obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
      exact ⟨rfl, hc.2.1, hdr, _, fun h => by have h5 : hdr.tag.toNat = 5 := by rw [h]; rfl
                                              omega, by fperm hmE⟩, ?_⟩
    refine liveCtor_objTag hinv hc (by decide) ?_; dsimp only
    rw [ite_eq_right (by decide)]
    have hEL : ∃ Fenv, (lkEnvLiveMemVer H cfg.base.envP cfg.base.envVer lkenv ⋆ Fenv) m :=
      ⟨_, sep_mono (fun _ h => lkEnvLiveMemVerCov_to_ver h)
        (by fperm hmem :
          (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m)⟩
    obtain ⟨Fenv, hFenvVer⟩ := hEL
    have hFenv : (lkEnvLiveMem H cfg.base.envP lkenv ⋆ Fenv) m := sep_mono (fun _ h => h.1) hFenvVer
    have hEnvPow : ∀ cap Rc, (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
        (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
      intro cap Rc hcap hne0
      obtain ⟨mE, mF, huE, hdE, ⟨hE0, _, hPowE⟩, hFm⟩ := sep_iff.mp hFenvVer
      obtain ⟨_, _, cE, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩ := hE0
      have hcapEq : cap = cE := by
        unfold lkEnvStructMem at hmE
        obtain ⟨Fe1, hE1⟩ : ∃ Fe1, (cell64 (cfg.base.envP + 8#64) cE ⋆ Fe1) mE := ⟨_, by fperm hmE⟩
        have h1 : (cell64 (cfg.base.envP + 8#64) cE ⋆ (Fe1 ⋆ Eq mF)) m := by
          have h0 := sep_iff.mpr ⟨mE, mF, huE, hdE, hE1, rfl⟩; fperm h0
        exact Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h1))
      subst hcapEq; exact hPowE cap _ (by unfold lkEnvStructMem at hmE; fperm hmE) hne0
    refine ⟨cfg.base.st, cfg.base.envP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    rw [ite_eq_right cfg.envPNe]
    refine ⟨cfg.base.rt, cfg.base.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine lkEnvLiveMem_to_sfEnvFindLocal hinv htc.1 hnm hFenv hEnvPow fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
        fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciLive, hfind⟩ := hci hci0
      cases ciV with
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        have hct : ∃ tag vp, tag ≠ 1 ∧ tag < 256 ∧
            LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [] := by
          first | (rcases hciLive with ⟨vp, hcc, _⟩; exact ⟨_, vp, by decide, by decide, hcc⟩)
        obtain ⟨tag, vp, ht1, htlt, hcc⟩ := hct
        dsimp only [lkCps, lkCinfoHasValueSpec]
        refine liveCtor_objTag hinv hcc htlt ?_; dsimp only
        have h0 : (if BitVec.ofNat 32 tag = 1#32 then 1#32
            else if BitVec.ofNat 32 tag = 2#32 ∨ BitVec.ofNat 32 tag = 3#32 then
              if (0#32 : BitVec 32) ≠ 0#32 then 1#32 else 0#32 else 0#32) = 0#32 := by
          have hne1 : BitVec.ofNat 32 tag ≠ 1#32 := fun h =>
            ht1 (by have := congrArg BitVec.toNat h
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
          rw [ite_eq_right hne1]; split <;> rfl
        rw [h0, ite_eq_left rfl]
        exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
          fun h => absurd rfl h
      | defnInfo dv =>
        have hcvSmall : dv.toConstantVal.levelParams.length < 2 ^ 64 := hSmall.1 nm dv hfind
        have hdvBvr : dv.value.BVarRangeBounded := hBvr nm dv hfind
        rcases hciLive with ⟨dvp, hcic, cvp, valp, hp, ap, hdvc, hcv, hval, _, _⟩
        rcases dv with ⟨⟨cvNm, cvLps, cvTy⟩, dvVal, dvHints, dvSafe, dvAll⟩
        rcases hcv with ⟨cnp, clp, ctp, hcvc, _, hcvLps, _⟩
        dsimp only [lkCps, lkCinfoHasValueSpec]
        refine liveCtor_objTag hinv hcic (by decide) ?_; dsimp only
        rw [ite_eq_left rfl, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := usp) (by simp) (by decide) rfl ?_
        refine ⟨us.length, liveList_to_chainAt_u hinv hus, ?_⟩
        obtain ⟨Fc1, hFc1⟩ := liveCtor_field_cell64 hinv hcic (i := 0) (by simp)
        obtain ⟨Fc2, hFc2⟩ := liveCtor_field_cell64 hinv hdvc (i := 0) (by simp)
        obtain ⟨Fc3, hFc3⟩ := liveCtor_field_cell64 hinv hcvc (i := 1) (by simp)
        refine ⟨dvp, cvp, clp, cvLps.length, Fc1, Fc2, Fc3, hFc1, hFc2, hFc3,
          liveList_to_chainAt_u hinv hcvLps, ?_⟩; dsimp only
        by_cases hlenNe : BitVec.ofNat 64 us.length ≠ BitVec.ofNat 64 cvLps.length
        · rw [ite_eq_left hlenNe, ite_eq_left rfl]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm0)
            fun h => absurd rfl h
        · rw [ite_eq_right hlenNe, ite_eq_right hci0]
          have hlenEq : us.length = cvLps.length := by
            have htn := congrArg BitVec.toNat (Decidable.of_not_not hlenNe)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt husSmall,
              Nat.mod_eq_of_lt hcvSmall] at htn; exact htn
          refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, _,
            by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
          refine liveCtor_ctorGet hinv hc (i := 1) (v := usp)
            (by simp) (by decide) rfl ?_; dsimp only
          have hValSpec : ∀ {mV : Mem 64} {H' : LkHeapMap} {QV : Post [i64]},
              H ⊆_heap H' → LkLiveHeapInv cfg.base.rt H' mV → QV (valp, ()) mV →
              lkCps lkCinfoValueOrNullSpec (ci, 0#32, ()) QV mV := fun hleV hinvV hQV => by
            have hcic' := lkTwoZoneCtor_mono hleV.to_lkHeapMono hcic
            have hdvc' := lkTwoZoneCtor_mono hleV.to_lkHeapMono hdvc
            obtain ⟨hdrC, FC, htagC, _, _, hmC⟩ := liveCtor_sep hinvV hcic'
            have ht1 : hdrC.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htagC)
            obtain ⟨F1, hF1⟩ := liveCtor_field_cell64 hinvV hcic' (i := 0) (by simp)
            obtain ⟨F2, hF2⟩ := liveCtor_field_cell64 hinvV hdvc' (i := 1) (by simp)
            exact ⟨hcic'.2.1, hdrC, _, by fperm hmC,
              by rw [ite_eq_left (Or.inl ht1)]; exact ⟨dvp, valp, F1, F2, hF1, hF2, hQV⟩⟩
          by_cases hsc : (usp &&& 1#64) = 0#64
          · rw [ite_eq_left hsc]
            refine sfu_syncEnv_spec hm0 ?_
            refine sfu_mapFind_spec (slot := .unfold) hm0
              (hNoSyn H R m (LkHeapLeOn.refl _ H) hm0) heOrig fun hit m1 hm1 hhit => ?_; dsimp only
            by_cases h2 : hit = 2#64
            · rw [ite_eq_left h2]
              exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm1 (Or.inl rfl)
                (Or.inl rfl) (Or.inl rfl) fun H2 m2 hle2 hm2 =>
                  hQ 0#64 H2 m2 hle2.to_on (by rw [ite_eq_left rfl]; exact hm2)
                    fun h => absurd rfl h
            · rw [ite_eq_right h2]
              by_cases hne0 : hit ≠ 0#64
              · rw [ite_eq_left hne0]
                obtain ⟨kP, kE, hkLive, heqv, kE', vE, hk', hvLive, hlcV, hpost⟩ := hhit h2 hne0
                have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
                refine sfu_lk_inc_spec hm1 (liveExprIn_liveObjAtH hvLive) fun m2 hleI hm2 => ?_
                exact hQ hit (H.incAtN hit 1) m2 hleI.to_on
                  (by rw [ite_eq_right hne0]; exact hm2) fun _ =>
                  ⟨vE, liveExprIn_mono hleI hvLive, hlcV, fun e' Aty htr heT =>
                    hpost Δ e' Aty hcompat (trExprCohSub_of_noProj (by
                      have hsym := lkExpr_eqv_symm _ _ heqv
                      cases kE <;> try cases hsym
                      trivial))
                      (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr) heT⟩
              · rw [ite_eq_right hne0]
                refine hValSpec (LkHeapLe.refl H) hm1.to_liveHeapInv ?_
                obtain ⟨Fc1', hFc1'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hcic (i := 0) (by simp)
                obtain ⟨Fc2', hFc2'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hdvc (i := 0) (by simp)
                obtain ⟨Fc3', hFc3'⟩ :=
                  liveCtor_field_cell64 hm1.to_liveHeapInv hcvc (i := 1) (by simp)
                refine ⟨dvp, cvp, clp, Fc1', Fc2', Fc3', hFc1', hFc2', hFc3', ?_⟩
                have hAfterInst : ∀ (res : BitVec 64) (H2 : LkHeapMap) (m2 : Mem 64),
                    H ⊆_heap H2 →
                    SfUnifiedTcInvAt cfg Ψ fvSt H2
                      (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m2 →
                    (res ≠ 0#64 → LiveExprIn H2 res (dvVal.instantiateLParamsPure cvLps us)) →
                    (if res = 0#64 then
                      lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m3 => Q (0#64, ()) m3) m2
                     else
                      lkCps (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec)
                        (cfg.base.rt, cfg.base.pool, cfg.base.st + 136#64, e, res, ())
                        (fun (ins, ()) m3 =>
                          if ins = 2#32 then
                            lkCps lkDecExtCoreSpec (cfg.base.rt, res, ()) (fun _ =>
                              lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
                                (fun () m4 => Q (0#64, ()) m4)) m3
                          else Q (res, ()) m3) m2) := by
                  intro res H2 m2 hle2 hm2 hres
                  by_cases hr0 : res = 0#64
                  · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm2
                    exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm2 (Or.inl rfl)
                      (Or.inl rfl) (Or.inl rfl) fun H3 m3 hle3 hm3 =>
                        hQ 0#64 H3 m3 (hle2.trans hle3).to_on
                          (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
                  · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm2
                    have hresLive := hres hr0
                    have hlcInst : lkExprLC (dvVal.instantiateLParamsPure cvLps us) := by
                      have hfd : lkenv.findDefn? nm = some ⟨⟨cvNm, cvLps, cvTy⟩, dvVal, dvHints,
                          dvSafe, dvAll⟩ := by unfold LkEnv.findDefn?; rw [hfind]
                      obtain ⟨_, _, _, htr0, _⟩ :=
                        hMeta.trEnv.defns_tr nm _ hfd (hMeta.safe_defns nm _ hfd)
                      have h0 : dvVal.structLooseBVarRange ≤ 0 := trExprS_bvar_le htr0
                      unfold lkExprLC; rw [structLooseBVarRange_instL_u]; omega
                    have hEntryOk : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v
                        fvSt H2 .unfold e res :=
                      ⟨.const nm us, dvVal.instantiateLParamsPure cvLps us,
                        liveExprIn_mono hle2 heOrig, hresLive, hlcInst,
                        fun Δ' e'' A' _ _ htr' heT' =>
                          let ⟨r', _, hcohR, hrTr, hdef⟩ :=
                            lkUnfoldConst_isDefEqCastB hMeta hfind hlenEq htr' heT'
                          ⟨r', hcohR, hrTr, hdef⟩⟩
                    refine sfu_mapInsert_spec (slot := .unfold) hm2
                      (hNoSyn H2 (rcAdd1 R res) m2 hle2.to_on hm2) hEntryOk
                      fun ins H3 m3 hle23 _ hm3 => ?_
                    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
                      hle2.to_on.trans (hle23.anti fun p hp =>
                        heapReach_mono_root (fun q hq => by
                          unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) p
                          (heapReach_of_heapLeOn hfpRc hle2.to_on
                            (fun _ h => TwoZoneReach.root h) p hp))
                    dsimp only; by_cases hi2 : ins = 2#32
                    · rw [ite_eq_left hi2]
                      refine sfu_lk_dec_spec hm3 fun _ H4 m4 hle34 hm4 => ?_
                      have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
                        hle03.trans (hle34.anti (heapReach_of_heapLeOn hfpRc hle03
                          fun _ hp => TwoZoneReach.root hp))
                      exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm4 (Or.inl rfl)
                        (Or.inl rfl) (Or.inl rfl) fun H5 m5 hle45 hm5 =>
                          hQ 0#64 H5 m5 (hle04.trans (hle45.to_on.anti
                            (heapReach_of_heapLeOn hfpRc hle04 fun _ hp => TwoZoneReach.root hp)))
                            (by rw [ite_eq_left rfl]; exact hm5) fun h => absurd rfl h
                    · rw [ite_eq_right hi2]
                      have hresReach : sfRcReach cfg H2 (rcAdd1 R res) res :=
                        TwoZoneReach.root (by
                          unfold rcSupp rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
                      have hresLive3 : LiveExprIn H3 res (dvVal.instantiateLParamsPure cvLps us) :=
                        liveExprIn_mono_on hle23 (heapClosed_reach H2 _) hresReach hresLive
                      exact hQ res H3 m3 hle03 (by rw [ite_eq_right hr0]; exact hm3) fun _ =>
                        ⟨dvVal.instantiateLParamsPure cvLps us, hresLive3, hlcInst,
                         fun e' Aty htr heT =>
                           let ⟨r', _, hcohR, hrTr, hdef⟩ :=
                             lkUnfoldConst_isDefEqCastB hMeta hfind hlenEq htr heT
                           ⟨r', hcohR, hrTr, hdef⟩⟩
                by_cases hFast : dvVal.structHasLevelParam = false ∨ cvLps = [] ∨ us = []
                · rcases hm1 with ⟨hFr1, dyn1, cs1, R_pin1, hdisj1, hwf1, hnd1, htc1, hmpz1,
                    hmpzB1, hcs01, hrc1, hRlive1, hcs1, hfl1, hcompat1, hndV1, hch1, hlp1,
                    hrlp1, hmem1⟩
                  let F1 : Mem 64 → Prop :=
                    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn1.head dyn1.numIdx cfg.base.pool
                      cfg.base.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err
                      dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn cfg.base.hooks cfg.base.natMax ⋆
                    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
                    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
                    cs1.mem cfg.base.st ⋆
                    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
                    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                    SfUnifiedHooksMem cfg Ψ ⋆ F
                  refine Or.inr ⟨H, allocMapUnion cs1.bufLive A, dvVal, cvLps, us, F1, hFast,
                    hdvBvr, hcs01, hval, hcvLps, hus, by dsimp only [F1]; fperm hmem1,
                    fun m2 hm2 => ?_⟩
                  have hle2 := lkHeapLe_of_incAtN H valp 1
                  have hinstId : dvVal.instantiateLParamsPure cvLps us = dvVal :=
                    instantiateLParamsPure_shortCircuit dvVal cvLps us hFast
                  have hvalNe : valp ≠ 0#64 := (liveExpr_ptr_props hval).1
                  have hvalLiveAt := liveExprIn_liveObjAtH hval
                  have hsum :
                      (fun p => (rcUnit dyn1.head p + sfTcCachesMapRc cs1 p + R_pin1 p) +
                        rcFull cfg.R_env (rcAdd1 R valp) p) =
                      rcAdd1 (fun p => (rcUnit dyn1.head p + sfTcCachesMapRc cs1 p + R_pin1 p) +
                        rcFull cfg.R_env R p) valp := by
                    funext p; simp only [rcFull, rcAdd1]; omega
                  have hup2 : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN valp 1) q :=
                    fun q hq => hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
                      let ⟨oq', hoq', _⟩ := hle2 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
                  have hRlive2 : ∀ p, rcSupp (fun q => (rcUnit dyn1.head q +
                      sfTcCachesMapRc cs1 q + R_pin1 q) + rcFull cfg.R_env (rcAdd1 R valp) q) p →
                      LkLiveObjAtH (H.incAtN valp 1) p := fun p hp => by
                    rw [hsum] at hp; unfold rcSupp rcAdd1 at hp
                    by_cases hpv : p = valp
                    · subst hpv; exact hup2 p hvalLiveAt
                    · rw [ite_eq_right hpv, Nat.add_zero] at hp; exact hup2 p (hRlive1 p hp)
                  have hwfI : LkHeapWf (H.incAtN valp 1) := fun q o hq => by
                    unfold LkHeapMap.incAtN at hq; cases hv' : H valp with
                    | none => rw [hv'] at hq; exact hwf1 q o hq
                    | some ov =>
                      rw [hv'] at hq; by_cases hqv : q = valp
                      · subst hqv; exact hwf1 q ov hv'
                      · simp only [LkHeapMap.insert, hqv, ↓reduceIte] at hq; exact hwf1 q o hq
                  have hndI : LkHeapNoDanglingH (H.incAtN valp 1) := fun q o hq c hc => by
                    unfold LkHeapMap.incAtN at hq; cases hv' : H valp with
                    | none => rw [hv'] at hq; exact hup2 c (hnd1 q o hq c hc)
                    | some ov =>
                      rw [hv'] at hq; by_cases hqv : q = valp
                      · subst hqv; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                        subst hq; exact hup2 c (hnd1 q ov hv' c hc)
                      · simp only [LkHeapMap.insert, hqv, ↓reduceIte] at hq
                        exact hup2 c (hnd1 q o hq c hc)
                  have hmpzI : LkHeapMpzWf (H.incAtN valp 1) := fun q o a s d ls c hq hpay => by
                    unfold LkHeapMap.incAtN at hq; cases hv' : H valp with
                    | none => rw [hv'] at hq; exact hmpz1 q o a s d ls c hq hpay
                    | some ov =>
                      rw [hv'] at hq; by_cases hqv : q = valp
                      · subst hqv; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                        subst hq; exact hmpz1 q ov a s d ls c hv' hpay
                      · simp only [LkHeapMap.insert, hqv, ↓reduceIte] at hq
                        exact hmpz1 q o a s d ls c hq hpay
                  have hmpzBI : LkHeapMpzBoundWf (H.incAtN valp 1) :=
                    fun q o a s d ls c hq hpay => by
                      unfold LkHeapMap.incAtN at hq; cases hv' : H valp with
                      | none => rw [hv'] at hq; exact hmpzB1 q o a s d ls c hq hpay
                      | some ov =>
                        rw [hv'] at hq; by_cases hqv : q = valp
                        · subst hqv
                          simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
                          subst hq; exact hmpzB1 q ov a s d ls c hv' hpay
                        · simp only [LkHeapMap.insert, hqv, ↓reduceIte] at hq
                          exact hmpzB1 q o a s d ls c hq hpay
                  have hm2Inv : SfUnifiedTcInvAt cfg Ψ fvSt (H.incAtN valp 1)
                      (rcAdd1 R valp, A, F) Δ lps k m2 :=
                    sfu_repack_mono hFr1 hdisj1 hle2 hwfI hndI (lkHeapTcWf_incAtN htc1 valp 1)
                      hmpzI hmpzBI (lkObjCsSzWf_incAtN hcs01 valp 1) hnd1 hRlive2
                      (fun q hq => hRlive1 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢
                                                 unfold rcFull; omega))
                      (hsum ▸ lkRcInv_inc hrc1 valp) hcs1 hfl1 hcompat1 hndV1 hch1 hlp1 hrlp1
                      (by dsimp only [F1] at hm2; fperm hm2)
                  exact hAfterInst valp (H.incAtN valp 1) m2 hle2
                    (by rw [ite_eq_right hvalNe]; exact hm2Inv)
                    fun _ => by rw [hinstId]; exact liveExprIn_mono hle2 hval
                · have hHasLP : dvVal.structHasLevelParam = true := by
                    cases hlp0 : dvVal.structHasLevelParam with
                    | true => rfl | false => exact absurd (Or.inl hlp0) hFast
                  have hcvNe : cvLps ≠ [] := fun h => hFast (Or.inr (Or.inl h))
                  have husNe : us ≠ [] := fun h => hFast (Or.inr (Or.inr h))
                  exact Or.inl (hPoly fvSt H R A F Δ lps k valp clp usp dvVal cvLps us m1 _
                    hHasLP hcvNe husNe hval hcvLps hus hm1 hAfterInst)
          · rw [ite_eq_right hsc]
            have husNil : us = [] := by
              cases us with
              | nil => rfl
              | cons _ _ =>
                rcases hus with ⟨_, _, huc, _, _⟩
                exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
            refine hValSpec (LkHeapLe.refl H) hinv ?_
            have hvalNe : valp ≠ 0#64 := (liveExpr_ptr_props hval).1
            refine sfu_lk_inc_spec hm0 (liveExprIn_liveObjAtH hval) fun m1 hle1 hm1Inv => ?_
            have hcvNil : cvLps = [] := by
              cases cvLps with | nil => rfl | cons _ _ => subst husNil; simp at hlenEq
            have hinstId : dvVal.instantiateLParamsPure [] [] = dvVal := by
              unfold LkExpr.instantiateLParamsPure; simp
            subst husNil; subst hcvNil
            have hlcVal : lkExprLC dvVal := by
              have hfd : lkenv.findDefn? nm = some ⟨⟨cvNm, [], cvTy⟩, dvVal, dvHints,
                  dvSafe, dvAll⟩ := by unfold LkEnv.findDefn?; rw [hfind]
              obtain ⟨_, _, _, htr0, _⟩ :=
                hMeta.trEnv.defns_tr nm _ hfd (hMeta.safe_defns nm _ hfd)
              have h0 : dvVal.structLooseBVarRange ≤ 0 := trExprS_bvar_le htr0
              unfold lkExprLC; omega
            exact hQ valp (H.incAtN valp 1) m1 hle1.to_on
              (by rw [ite_eq_right hvalNe]; exact hm1Inv) fun _ =>
              ⟨dvVal, liveExprIn_mono hle1 hval, hlcVal, fun e' Aty htr heT => by
                have ⟨r', _, hcohR, hrTr, hdef⟩ :=
                  lkUnfoldConst_isDefEqCastB hMeta hfind hlenEq htr heT
                rw [hinstId] at hcohR hrTr
                exact ⟨r', hcohR, hrTr, hdef⟩⟩

private theorem sfu_applyRevArgs_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt Δ lps k}
    {raw : BitVec 64} {A' : AllocMap} {F' : Mem 64 → Prop} {R : BitVec 64 → Nat}
    (revP : List (BitVec 64)) (revE : List LkExpr) (hlen : revP.length = revE.length)
    (hArrInF : ∀ m, F' m → ∃ Fr, (array64 raw revP ⋆ Fr) m) :
    ∀ (rem : Nat) (_hrem : rem ≤ revP.length) (H : LkHeapMap) (cur : BitVec 64) (curE : LkExpr)
      (m : Mem 64) (Q : Post [i64]),
      SfUnifiedTcInvAt cfg Ψ fvSt H (rcAdd1 R cur, A', F') Δ lps k m →
      LiveExprIn H cur curE →
      (∀ i (hi : i < revP.length) (hi' : i < revE.length),
        LiveExprIn H (revP[i]'hi) (revE[i]'hi') ∧ sfRcReach cfg H R (revP[i]'hi)) →
      (∀ out H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfUnifiedTcInvAt cfg Ψ fvSt H'
          (if out = 0#64 then R else rcAdd1 R out, A', F') Δ lps k m' →
        (out ≠ 0#64 → LiveExprIn H' out (lkMkAppSpine curE (revE.take rem).reverse)) →
        Q (out, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.base.rt raw rem cur Q m := by
  intro rem; induction rem with
  | zero =>
    intro _ H cur curE m Q hm hcur _ hQ
    have hcurNe : cur ≠ 0#64 := (liveExpr_ptr_props hcur).1
    exact hQ cur H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hcurNe]; exact hm)
      fun _ => by simpa [lkMkAppSpine] using hcur
  | succ r ih =>
    intro hrem H cur curE m Q hm hcur hArgs hQ
    have hrLt : r < revP.length := by omega
    have hrLtE : r < revE.length := by omega
    let arg := revP[r]'hrLt; let argE := revE[r]'hrLtE
    have hargLive : LiveExprIn H arg argE := (hArgs r hrLt hrLtE).1
    have hspArr : ∃ Fsp, (array64 raw revP ⋆ Fsp) m := by
      rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      obtain ⟨mF, mR, hu, hd, hF, hR⟩ := sep_iff.mp (by fperm hmem : (F' ⋆ _) m)
      obtain ⟨Fr, hA⟩ := hArrInF mF hF
      exact ⟨Fr ⋆ Eq mR, by have h := sep_iff.mpr ⟨mF, mR, hu, hd, hA, rfl⟩; fperm h⟩
    obtain ⟨Fsp, hsp⟩ := hspArr
    rw [array64_focus raw revP hrLt, Nat.mul_comm 8 r] at hsp
    refine ⟨arg, _, by fperm hsp, ?_⟩
    refine sfu_lk_inc_spec hm (liveExprIn_liveObjAtH hargLive) fun m1 hle1 hm1 => ?_
    let H1 := H.incAtN arg 1
    have hinv1 := hm1.to_liveHeapInv
    obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hcur)
    obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinv1 (liveExprIn_mono hle1 hargLive)
    rcases hm1 with ⟨hFr1, dyn1, cs1, R_pin1, hdisj1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01,
      hrc1, hRlive1, hcs1, hfl1, hcompat1, hndV1, hch1, hlp1, hrlp1, hmem1⟩
    let Frest1 : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn1.head dyn1.numIdx cfg.base.pool
        cfg.base.defSafety dyn1.er dyn1.lpP dyn1.recD dyn1.maxRecD dyn1.fl dyn1.err dyn1.pad dyn1.d1
        dyn1.d2 dyn1.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs1.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F'
    obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ :=
      lkTwoZoneExt_unpack_mh (by dsimp only [Frest1]; fperm hmem1 :
        (LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty (allocMapUnion cs1.bufLive A') ⋆
         Frest1) m1)
    have hfpRc0 : LiveFootprint H (sfRcReach cfg H R) := by
      rcases hm with ⟨_, _, _, _, _, _, hndH0, _, _, _, _, _, hRlive0, _⟩
      exact liveFootprint_reach hndH0 fun q hq =>
        hRlive0 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢; unfold rcAdd1; omega)
    refine ⟨fHdr, aHdr, curE.data, argE.data, regs1, live1, rm1, R1, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU1,
      fun m1' _ hm1' => ?_,
      fun nxt m2 ⟨regs2, cap2, hgeom2, hnx0, hnxAl, hnxNs, h32le, hcapAc2, hnone2, hm2⟩ => ?_⟩
    · -- OOM in `lk_expr_mk_app`: drop `cur` then `arg` unconditionally via `sfu_lk_dec_spec`!
      have hm1Ext := hKeep1 regs1 m1' (sameRegionsGeom_refl regs1) hm1'
      have hswap : rcAdd1 (rcAdd1 R cur) arg = rcAdd1 (rcAdd1 R arg) cur := by
        funext q; unfold rcAdd1; omega
      have hInv1' : SfUnifiedTcInvAt cfg Ψ fvSt H1
          (rcAdd1 (rcAdd1 R arg) cur, A', F') Δ lps k m1' :=
        hswap ▸ ⟨hFr1, dyn1, cs1, R_pin1, hdisj1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01, hrc1,
          hRlive1, hcs1, hfl1, hcompat1, hndV1, hch1, hlp1, hrlp1,
          by dsimp only [Frest1] at hm1Ext; fperm hm1Ext⟩
      refine sfu_lk_dec_spec hInv1' fun _ H2 m2 hle12 hm2 => ?_
      have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
        hle1.to_on.trans (hle12.anti fun p hp =>
          heapReach_mono_root (fun q hq => by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega) p
            (heapReach_of_heapLeOn hfpRc0 hle1.to_on (fun _ h => TwoZoneReach.root h) p hp))
      refine sfu_lk_dec_spec hm2 fun _ H3 m3 hle23 hm3 => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
        hle02.trans (hle23.anti (heapReach_of_heapLeOn hfpRc0 hle02
          fun _ hp => TwoZoneReach.root hp))
      exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
    · -- Success: allocate `nxt = app(cur, arg)` via `lkRcAcc_alloc_steal2`, recurse!
      dsimp only; rw [ite_eq_right hnx0]
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 5 2 8, cap := cap2
          pay := .ctor [cur, arg] (scalarToBytes i64 (LkExpr.app curE argE).data) }
      have hcapLe2 : cap2 ≤ 2 ^ 64 := by rw [hcapAc2]; decide
      have hwfP : eo.pay.Wf eo.hdr cap2 := by
        dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
        exact ⟨by decide, by simp, by simp,
          by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe2⟩
      have hm2' : (MultiHeapInv cfg.base.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt eo.hdr ⋆ eo.pay.atPtr nxt cap2 ⋆ R1) m2 := by
        dsimp only [eo, LkObjPayload.atPtr]
        rw [array64_cons, array64_cons, array64_nil, sep_emp,
          show nxt + 8#64 + 8 = nxt + 16#64 by rw [BitVec.add_assoc]; rfl]
        simp only [List.length_cons, List.length_nil, scalarToBytes_length]
        rw [← lkExprMkAppData_eq_app_data curE argE]
        change (MultiHeapInv cfg.base.rt regs2 (live1.insert nxt cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr nxt (lkMkCtorHdr 5 2 8) ⋆
          ((cell64 (nxt + 8#64) cur ⋆ cell64 (nxt + 16#64) arg) ⋆
           cell64 (nxt + 24#64) (lkExprMkAppData curE.data argE.data) ⋆
           region (nxt + 32#64) (cap2 - 32)) ⋆ R1) m2
        fperm hm2
      obtain ⟨hH1nxNone, hm2Ext⟩ := hIns1 nxt cap2 regs2 m2 eo.hdr eo.pay hgeom2 hnx0 hnxAl hnxNs
        (by dsimp only [eo, lkMkCtorHdr]; decide) hnone2 hwfP rfl hm2'
      let H2 := H1.insert nxt eo
      have hle12 : H1 ⊆_heap H2 := lkHeapLe_of_alloc (obj := eo) hH1nxNone
      have hle02 : H ⊆_heap H2 := hle1.trans hle12
      have hup2 : ∀ q, LkLiveObjAtH H1 q → LkLiveObjAtH H2 q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle12 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hcurLive1 := liveExprIn_mono hle1 hcur
      have hargLive1 := liveExprIn_mono hle1 hargLive
      have hwf2 : LkHeapWf H2 := fun q o hq => by
        by_cases hqn : q = nxt
        · subst hqn; exact ⟨hnx0, hnxNs⟩
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hwf1 q o hq
      have hnd2 : LkHeapNoDanglingH H2 := fun q o hq c hc => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl
          · exact hup2 _ (liveExprIn_liveObjAtH hcurLive1)
          · exact hup2 _ (liveExprIn_liveObjAtH hargLive1)
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hup2 c (hnd1 q o hq c hc)
      have htc2 : LkHeapTcWf cfg.base.M H2 := by
        refine lkHeapTcWf_of_fresh_insert htc1 hH1nxNone hnx0 hnxNs
          (fun _ _ _ _ _ h => by cases h) (fun c hc => ?_) (fun ex hex => ?_)
        · simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact liveExprIn_liveObjAtH hcurLive1
          · exact liveExprIn_liveObjAtH hargLive1
        · have htag5 : ∀ t objs sc, LkTwoZoneCtor H2 LkPersistMap.empty nxt t objs sc → t = 5 :=
            fun _ _ _ ⟨_, _, h⟩ => by
              rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩
              · simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
                rw [← htg]; rfl
              · cases hp
          cases ex with
          | app f a =>
            rcases hex with ⟨fp, ap, hcApp, hf, ha⟩
            rcases hcApp with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hp, _⟩⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              dsimp only [eo] at hp; injection hp with hOb _; injection hOb with h1 htl
              injection htl with h2; subst h1; subst h2
              have hfEq := liveExprIn_func hwf2 hf (liveExprIn_mono hle02 hcur)
              have haEq := liveExprIn_func hwf2 ha (liveExprIn_mono hle02 hargLive)
              rw [hfEq, haEq]
              exact ⟨Nat.zero_le _, ⟨(htc1.2.2 cur curE hcurLive1).2,
                (htc1.2.2 arg argE hargLive1).2⟩⟩
            · cases hp
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
          | mdata _ _ =>
            rcases hex with ⟨_, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases hex with ⟨_, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
          | letE _ _ _ _ _ =>
            rcases hex with ⟨_, _, _, _, hc', _⟩; exact absurd (htag5 _ _ _ hc') (by decide)
      have hmpz2 : LkHeapMpzWf H2 := fun q o a s d ls c hq hpay => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; cases hpay
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact hmpz1 q o a s d ls c hq hpay
      have hmpzB2 : LkHeapMpzBoundWf H2 := fun q o a s d ls c hq hpay => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; cases hpay
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact hmpzB1 q o a s d ls c hq hpay
      have hcs02 : ∀ q o, H2 q = some o → LkObjCsSzWf o := fun q o hq => by
        by_cases hqn : q = nxt
        · subst hqn; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; intro objs sc hpay; cases hpay; dsimp only [eo, lkMkCtorHdr]
          simp only [List.length_cons, List.length_nil, scalarToBytes_length]
          exact ⟨by decide, by rw [hcapAc2]; decide⟩
        · simp only [H2, LkHeapMap.insert, hqn, ↓reduceIte] at hq; exact hcs01 q o hq
      let R_tot : BitVec 64 → Nat :=
        fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q) + rcFull cfg.R_env R q
      have hsum1 :
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q) +
            rcFull cfg.R_env (rcAdd1 (rcAdd1 R cur) arg) q) = rcAdd1 (rcAdd1 R_tot cur) arg := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      have hsum2 :
          (fun q => (rcUnit dyn1.head q + sfTcCachesMapRc cs1 q + R_pin1 q) +
            rcFull cfg.R_env (rcAdd1 R nxt) q) = rcAdd1 R_tot nxt := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs1, hacc1⟩ := hrc1
      have hRtotLive1 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H1 q := fun q hq =>
        hRlive1 q (hsum1.symm ▸ rcSupp_sub_add1 (rcAdd1 R_tot cur) arg q
          (rcSupp_sub_add1 R_tot cur q hq))
      have hcurNeNx : cur ≠ nxt :=
        lkLiveObjAt_ne_of_fresh hH1nxNone hnx0 hnxNs (liveExprIn_liveObjAtH hcurLive1)
      have hargNeNx : arg ≠ nxt :=
        lkLiveObjAt_ne_of_fresh hH1nxNone hnx0 hnxNs (liveExprIn_liveObjAtH hargLive1)
      have hrc2 : LkRcInv H2 (rcAdd1 R_tot nxt) :=
        ⟨nxt :: addrs1, lkRcAcc_alloc_steal2 (hsum1 ▸ hacc1) hnd1 hRtotLive1 hnx0 hnxNs
          hH1nxNone rfl rfl hcurNeNx hargNeNx⟩
      have hRlive2 : ∀ q, rcSupp (rcAdd1 R_tot nxt) q → LkLiveObjAtH H2 q := fun q hq => by
        unfold rcSupp rcAdd1 at hq; by_cases hqn : q = nxt
        · subst hqn; exact Or.inr (Or.inr ⟨eo, by simp [H2, LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqn, Nat.add_zero] at hq; exact hup2 q (hRtotLive1 q hq)
      have hR01 : ∀ q, rcSupp (fun r => (rcUnit dyn1.head r + sfTcCachesMapRc cs1 r + R_pin1 r) +
          cfg.R_env r) q → LkLiveObjAtH H1 q :=
        fun q hq => hRtotLive1 q (by
          unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega)
      have hm2Inv : SfUnifiedTcInvAt cfg Ψ fvSt H2 (rcAdd1 R nxt, A', F') Δ lps k m2 :=
        sfu_repack_mono hFr1 hdisj1 hle12 hwf2 hnd2 htc2 hmpz2 hmpzB2 hcs02 hnd1
          (hsum2.symm ▸ hRlive2) hR01 (hsum2.symm ▸ hrc2) hcs1 hfl1 hcompat1 hndV1 hch1 hlp1
          hrlp1 (by dsimp only [Frest1] at hm2Ext; fperm hm2Ext)
      have hnxtLive : LiveExprIn H2 nxt (.app curE argE) :=
        ⟨cur, arg,
         ⟨hnx0, hnxNs, Or.inl ⟨eo, by simp [H2, LkHeapMap.insert],
            by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩,
         liveExprIn_mono hle02 hcur, liveExprIn_mono hle02 hargLive⟩
      have hArgs2 : ∀ i (hi : i < revP.length) (hi' : i < revE.length),
          LiveExprIn H2 (revP[i]'hi) (revE[i]'hi') ∧ sfRcReach cfg H2 R (revP[i]'hi) :=
        fun i hi hi' =>
          ⟨liveExprIn_mono hle02 (hArgs i hi hi').1,
           heapReach_of_heapLeOn hfpRc0 hle02.to_on (fun _ h => TwoZoneReach.root h) _
             (hArgs i hi hi').2⟩
      refine ih (by omega) H2 nxt (.app curE argE) m2 Q hm2Inv hnxtLive hArgs2
        fun out H3 m3 hle23 hm3 hout => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
        hle02.to_on.trans (hle23.anti (heapReach_of_heapLeOn hfpRc0 hle02.to_on
          fun _ hp => TwoZoneReach.root hp))
      exact hQ out H3 m3 hle03 hm3 fun ho0 => by
        have htk : (revE.take (r + 1)).reverse = argE :: (revE.take r).reverse := by
          rw [List.take_succ_eq_append_getElem hrLtE, List.reverse_append]; simp [argE]
        rw [htk]; simpa [lkMkAppSpine] using hout ho0

private theorem sfu_unfoldAppSpine_afterCore_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt}
    {H0 H2 : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {lps : List LkName} {k : Nat} {e f : BitVec 64} {eE fnE fE : LkExpr}
    {e' Aty : VExpr} {revE : List LkExpr} {m2 : Mem 64} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hnd0 : LkHeapNoDanglingH H0)
    (hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H0 p)
    (hm2 : SfUnifiedTcInvAt cfg Ψ fvSt H2 (rcAdd1 R f, A, F) Δ lps k m2)
    (hle02 : LkHeapLeOn (sfRcReach cfg H0 R) H0 H2)
    (he2 : LiveExprIn H2 e eE) (heReach2 : sfRcReach cfg H2 R e)
    (hfLive : LiveExprIn H2 f fE) (hlcF : lkExprLC fE)
    (hna : ∀ x y, fnE ≠ .app x y) (hspEq : eE = lkMkAppSpine fnE revE.reverse)
    (hrevSmall : revE.length < 2 ^ 64)
    (hargsOk : ∀ a ∈ revE, lkExprLC a ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ a)
    (htr : TrExprS env lkenv lps Δ eE e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hfSem : ∀ fn0' B, TrExprS env lkenv lps Δ fnE fn0' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx fn0' B →
      ∃ fn1', TrExprCohSub InBound bud env oc lkenv lps v Δ fE ∧
        TrExprS env lkenv lps Δ fE fn1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx fn0' fn1' B)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H0 R) H0 H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt, A, F) Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
        lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
        lkCps lkDecExtCoreSpec (cfg.base.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        lkCps (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec) (cfg.base.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
              lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              lkCps lkTcU64VecFreeSpec (cfg.base.rt, data, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m7 => Q (out, ()) m7)) m5) m4
    lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m3 =>
      if n = 0#64 then cont 0#64 0#64 e m3
      else lkCps lkTcU64VecAllocSpec (cfg.base.rt, 0#64, n, ()) (fun (raw, ()) m4 =>
        if raw = 0#64 then cont 0#64 0#64 0#64 m4
        else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m5 =>
          cont raw n hd m5) m4) m3) m2 := by
  intro cont
  have hfpRc0 : LiveFootprint H0 (sfRcReach cfg H0 R) := liveFootprint_reach hnd0 hRlive0
  have lift02 : ∀ {H3}, LkHeapLeOn (sfRcReach cfg H2 R) H2 H3 →
      LkHeapLeOn (sfRcReach cfg H0 R) H0 H3 := fun hle23 =>
    hle02.trans (hle23.anti (heapReach_of_heapLeOn hfpRc0 hle02 fun _ hp => TwoZoneReach.root hp))
  have hOomCont : ∀ m3, SfUnifiedTcInvAt cfg Ψ fvSt H2 (rcAdd1 R f, A, F) Δ lps k m3 →
      cont 0#64 0#64 0#64 m3 := by
    intro m3 hm3; dsimp only [cont]; rw [ite_eq_left rfl]
    refine sfu_setErr_spec hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m4 hle23 hm4 => ?_
    dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sfu_lk_dec_spec hm4 fun _ H4 m5 hle34 hm5 => ?_
    exact hQ 0#64 H4 m5 (lift02 (hle23.to_on.trans (hle34.anti fun p hp => by
      have hfp2 : LiveFootprint H2 (sfRcReach cfg H2 R) := by
        rcases hm2 with ⟨_, _, _, _, _, _, hnd2, _, _, _, _, _, hRlive2, _⟩
        exact liveFootprint_reach hnd2 fun q hq =>
          hRlive2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢; unfold rcAdd1; omega)
      exact heapReach_of_heapLeOn hfp2 hle23.to_on (fun _ h => TwoZoneReach.root h) p hp)))
      (by rw [ite_eq_left rfl]; exact hm5) fun h => absurd rfl h
  obtain ⟨_, fn2, revP2, revE2, hna2, _, hlen2, _, hspEq2, hspMem2, _⟩ :=
    liveExpr_appSpine hm2.to_liveHeapInv he2
  have hfnEq := lkMkAppSpine_inj_u fn2 fnE revE2 revE hna2 hna (hspEq2.symm.trans hspEq)
  have hnLt64 : revP2.length < 2 ^ 64 := by rw [hlen2, hfnEq.2]; exact hrevSmall
  refine ⟨_, revP2.length, hspMem2, ?_⟩; dsimp only
  by_cases hn0 : BitVec.ofNat 64 revP2.length = 0#64
  · rw [ite_eq_left hn0]; dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props he2).1]
    have hlen0 : revP2.length = 0 := by
      have h := congrArg BitVec.toNat hn0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h; exact h
    have hrevNil : revE = [] := by
      rw [← hfnEq.2]; cases revE2 with | nil => rfl | cons _ _ => simp [hlen2] at hlen0
    dsimp only [lkCps, lkApplyRevArgsLiveSpec]
    refine ⟨by decide, ?_⟩
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; dsimp only [lkApplyRevArgsLiveLoop]
    have hfNe : f ≠ 0#64 := (liveExpr_ptr_props hfLive).1
    rw [ite_eq_right hfNe]
    dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]
    refine sfu_dec_scalar1_spec hm2 fun _ m3 hm3 =>
      hQ f H2 m3 hle02 (by rw [ite_eq_right hfNe]; exact hm3) fun _ => ?_
    have htrFn : TrExprS env lkenv lps Δ fnE e' := by
      have heq : eE = fnE := by simpa [hrevNil, lkMkAppSpine] using hspEq
      rw [← heq]; exact htr
    obtain ⟨r', hcohR, hrTr, hdef⟩ := hfSem e' Aty htrFn heT
    exact ⟨r', ⟨fE, hfLive, hlcF, hcohR, hrTr⟩, hdef⟩
  · rw [ite_eq_right hn0]; dsimp only [lkCps, lkTcU64VecAllocSpec]
    by_cases hBig : (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 revP2.length) = true
    · rw [ite_eq_left hBig, ite_eq_left rfl]; exact hOomCont m2 hm2
    · rw [ite_eq_right hBig, ite_eq_left rfl]
      have hnLe : revP2.length ≤ 0x01000000 := by
        have hlt : ¬ ((0x01000000#64 : BitVec 64).toNat <
            (BitVec.ofNat 64 revP2.length).toNat) := fun h => by
          apply hBig; unfold BitVec.ult; exact decide_eq_true h
        rw [show (BitVec.ofNat 64 revP2.length).toNat = revP2.length from by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]] at hlt
        have : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := rfl; omega
      have hnPos : 0 < revP2.length := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [h0])
      rcases hm2 with ⟨hFr2, dyn2, cs2, R_pin2, hdisj2, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02,
        hrc2, hRlive2, hcs2, hfl2, hcompat2, hndV2, hch2, hlp2, hrlp2, hmem2⟩
      let Fr2 : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn2.head dyn2.numIdx cfg.base.pool
          cfg.base.defSafety dyn2.er dyn2.lpP dyn2.recD dyn2.maxRecD dyn2.fl dyn2.err dyn2.pad
          dyn2.d1 dyn2.d2 dyn2.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
        cs2.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ F
      refine lkTwoZoneExt_malloc_buf (F := Fr2) (by dsimp only [Fr2]; fperm hmem2)
        fun raw m3 hres => ?_
      rcases hres with ⟨rfl, hm3⟩ |
        ⟨capRaw, hrawNe, _, hszLe, _, h16, _, hfitRaw, hrawNone, _, hm3⟩
      · dsimp only; rw [ite_eq_left rfl]
        exact hOomCont m3 ⟨hFr2, dyn2, cs2, R_pin2, hdisj2, hwf2, hnd2, htc2, hmpz2, hmpzB2,
          hcs02, hrc2, hRlive2, hcs2, hfl2, hcompat2, hndV2, hch2, hlp2, hrlp2,
          by dsimp only [Fr2] at hm3; fperm hm3⟩
      · dsimp only; rw [ite_eq_right hrawNe]
        have h8n : ((BitVec.ofNat 64 revP2.length) <<< (3 : Nat)).toNat = 8 * revP2.length := by
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
            Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        rw [h8n] at hszLe
        have hspRaw := region_split_r (p := raw) (n1 := 8 * revP2.length)
          (n2 := capRaw - 8 * revP2.length) (n := capRaw) (by omega) (by omega)
          (by fperm hm3 : (region raw capRaw ⋆ _) m3)
        obtain ⟨mArr, mSp, hu3, hd3, hmReg, hmSp⟩ := sep_iff.mp hspRaw
        obtain ⟨old, holdLen, hmArr⟩ := region_to_array64 revP2.length (by omega) hmReg
        have hinvSp : LkLiveHeapInv cfg.base.rt H2 mSp :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hmSp) hcs02
        obtain ⟨hdS, fnS, revPS, revES, hnaS, hhdS, hlenS, hargsS, hspEqS, _, hrevSp⟩ :=
          liveExpr_appSpine_reach_u hinvSp (heapClosed_reach H2 _) heReach2 he2
        have hfnEqS := lkMkAppSpine_inj_u fnS fnE revES revE hnaS hna (hspEqS.symm.trans hspEq)
        have hlenPS : revPS.length = revP2.length := by
          rw [hlenS, hfnEqS.2, ← hfnEq.2, hlen2]
        refine ⟨hdS, revPS, old, mSp, fun _ => True,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, hlenPS],
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; exact holdLen,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega,
          hrevSp, trivial, sep_iff.mpr ⟨mArr, mSp, hu3, hd3, hmArr, rfl⟩, fun m4 hm4 => ?_⟩
        dsimp only [cont]; rw [ite_eq_right (liveExpr_ptr_props hhdS).1]
        let A' : AllocMap := A.insert raw capRaw
        let F' : Mem 64 → Prop :=
          array64 raw revPS ⋆
          region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆ F
        have hArrMem : ∀ mA, array64 raw revPS mA → raw ∈ mA := by
          cases hrv : revPS with
          | nil => rw [hrv] at hlenPS; simp at hlenPS; omega
          | cons x xs =>
            intro mA hmA; rw [array64_cons] at hmA
            exact sep_mem_of_left hmA fun _ => cell64_mem_base
        have hFr' : LkExtFramed A' F' :=
          lkExtFramed_insert (fun _ h => sep_mem_of_left h hArrMem) hFr2
        obtain ⟨hdisj', hUnionEq⟩ := allocMapUnion_insert_right (c := capRaw) hrawNone hdisj2
        have hm4Inv : SfUnifiedTcInvAt cfg Ψ fvSt H2 (rcAdd1 R f, A', F') Δ lps k m4 := by
          have h1 := sep_mono (fun _ hx => by subst hx; exact hmSp)
            (by fperm hm4 : (Eq mSp ⋆ array64 raw revPS) m4)
          refine ⟨hFr', dyn2, cs2, R_pin2, hdisj', hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hrc2,
            hRlive2, hcs2, hfl2, hcompat2, hndV2, hch2, hlp2, hrlp2, ?_⟩
          rw [hUnionEq]; dsimp only [Fr2] at h1; dsimp only [F']; rw [hlenPS]; fperm h1
        dsimp only [lkCps, lkApplyRevArgsLiveSpec]
        refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; omega, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64, ← hlenPS]
        refine sfu_applyRevArgs_spec (A' := A') (F' := F') (R := R) revPS revES hlenS
          (fun _ hF => ⟨region (raw + BitVec.ofNat 64 (8 * revPS.length))
              (capRaw - 8 * revPS.length) ⋆ F,
            by dsimp only [F'] at hF; fperm hF⟩)
          revPS.length (Nat.le_refl _) H2 f fE m4 _ hm4Inv hfLive hargsS
          fun out H3 m5 hle23 hm5 hout => ?_
        have finishFree : ∀ (retV : BitVec 64) (H4 : LkHeapMap) (mF : Mem 64),
            LkHeapLeOn (sfRcReach cfg H0 R) H0 H4 →
            SfUnifiedTcInvAt cfg Ψ fvSt H4
              (if retV = 0#64 then R else rcAdd1 R retV, A', F') Δ lps k mF →
            (retV ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H4 Δ retV r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            lkCps lkTcU64VecFreeSpec (cfg.base.rt, raw, ()) (fun () =>
              lkCps lkDecExtCoreSpec (cfg.base.rt, 1#64, ()) (fun _ m8 => Q (retV, ()) m8)) mF := by
          intro retV H4 mF hle04 hmF hRetSem
          dsimp only [lkCps, lkTcU64VecFreeSpec]; rw [ite_eq_right hrawNe]
          rcases hmF with ⟨_, dyn4, cs4, R_pin4, hdisj4, hwf4, hnd4, htc4, hmpz4, hmpzB4, hcs04,
            hrc4, hRlive4, hcs4, hfl4, hcompat4, hndV4, hch4, hlp4, hrlp4, hmem4⟩
          have hcs4Raw : cs4.bufLive raw = none :=
            (hdisj4 raw).elim id fun hA' => by simp [A'] at hA'
          have hRawNoneA : A raw = none := by
            unfold allocMapUnion at hrawNone
            cases hcb : cs2.bufLive raw with
            | none => rw [hcb] at hrawNone; exact hrawNone
            | some c => rw [hcb] at hrawNone; cases hrawNone
          have hU4None : allocMapUnion cs4.bufLive A raw = none := by
            unfold allocMapUnion; rw [hcs4Raw]; exact hRawNoneA
          have hdisj4A : ∀ q, cs4.bufLive q = none ∨ A q = none := fun q => by
            by_cases hqr : q = raw
            · subst hqr; exact Or.inl hcs4Raw
            · have hq4 := hdisj4 q; dsimp only [A'] at hq4; rwa [AllocMap.insert_ne _ hqr] at hq4
          have hU4Eq : allocMapUnion cs4.bufLive A' =
              (allocMapUnion cs4.bufLive A).insert raw capRaw :=
            (allocMapUnion_insert_right (c := capRaw) hU4None hdisj4A).2
          have hErase4 : ((allocMapUnion cs4.bufLive A).insert raw capRaw).erase raw =
              allocMapUnion cs4.bufLive A := by
            funext q; by_cases hq : q = raw
            · subst hq; simp [AllocMap.erase, hU4None]
            · simp [AllocMap.erase, AllocMap.insert, hq]
          let FrF : Mem 64 → Prop :=
            lkTypeCheckerMem cfg.base.tc cfg.base.st dyn4.head dyn4.numIdx cfg.base.pool
              cfg.base.defSafety dyn4.er dyn4.lpP dyn4.recD dyn4.maxRecD dyn4.fl dyn4.err dyn4.pad
              dyn4.d1 dyn4.d2 dyn4.dn cfg.base.hooks cfg.base.natMax ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
            cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
            cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
            lkEnvLiveMemVerCov H4 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
            SfUnifiedHooksMem cfg Ψ ⋆ (cs4.mem cfg.base.st ⋆ F)
          have hmFReg : (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
              ((allocMapUnion cs4.bufLive A).insert raw capRaw) ⋆ region raw capRaw ⋆ FrF) mF := by
            rw [hU4Eq] at hmem4
            have hA := sep_mono (fun _ ha => array64_to_region (by rw [hlenPS]; omega) ha)
              (by dsimp only [F', FrF] at hmem4 ⊢; fperm hmem4 : (array64 raw revPS ⋆
                (region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length) ⋆
                 (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
                    ((allocMapUnion cs4.bufLive A).insert raw capRaw) ⋆ FrF))) mF)
            have hMrg : ((region raw (8 * revPS.length) ⋆
                region (raw + BitVec.ofNat 64 (8 * revPS.length)) (capRaw - 8 * revPS.length)) ⋆
                (LkTwoZoneExtInv cfg.base.rt H4 LkPersistMap.empty
                  ((allocMapUnion cs4.bufLive A).insert raw capRaw) ⋆ FrF)) mF := by fperm hA
            rw [region_merge_eq (a := raw) (n1 := 8 * revPS.length)
              (n2 := capRaw - 8 * revPS.length) (n := capRaw)
              (by rw [hlenPS]; omega) (by omega)] at hMrg
            fperm hMrg
          refine lkTwoZoneExt_free_buf hrawNe (by omega) (AllocMap.insert_self _ _ _)
            (by rw [hErase4]
                exact lkExtFramed_sep_right
                  (lkExtFramed_union (sfUnifiedCachesWf_extFramed hcs4) hFr2))
            hmFReg fun m6 hm6 => ?_
          rw [hErase4] at hm6
          have hm6Inv : SfUnifiedTcInvAt cfg Ψ fvSt H4
              (if retV = 0#64 then R else rcAdd1 R retV, A, F) Δ lps k m6 :=
            ⟨hFr2, dyn4, cs4, R_pin4, hdisj4A, hwf4, hnd4, htc4, hmpz4, hmpzB4, hcs04, hrc4,
             hRlive4, hcs4, hfl4, hcompat4, hndV4, hch4, hlp4, hrlp4,
             by dsimp only [FrF] at hm6; fperm hm6⟩
          exact sfu_dec_scalar1_spec hm6Inv fun _ m7 hm7 => hQ retV H4 m7 hle04 hm7 hRetSem
        dsimp only; by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hm5
          refine sfu_setErr_spec hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H4 m5' hle34 hm5' =>
            finishFree 0#64 H4 m5'
              (lift02 (hle23.trans (hle34.to_on.anti (heapReach_of_heapLeOn
                (liveFootprint_reach hnd2 fun q hq =>
                  hRlive2 q (by unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
                                unfold rcAdd1; omega))
                hle23 fun _ h => TwoZoneReach.root h))))
              (by rw [ite_eq_left rfl]; exact hm5') fun h => absurd rfl h
        · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hm5
          refine finishFree out H3 m5 (lift02 hle23) (by rw [ite_eq_right ho0]; exact hm5)
            fun _ => ?_
          have houtL : LiveExprIn H3 out (lkMkAppSpine fE revE.reverse) := by
            have h1 := hout ho0
            rw [List.take_of_length_le (by rw [hlenS]; exact Nat.le_refl _), hfnEqS.2] at h1
            exact h1
          obtain ⟨r', hlcSp, hcohSp, hrTr, hdef⟩ := lkUnfoldAppSpine_isDefEqCastB hMeta
            (fun fn0' B htrF hFT =>
              let ⟨fn1', hcoh1, htr1, hdef1⟩ := hfSem fn0' B htrF hFT
              ⟨fn1', hlcF, hcoh1, htr1, hdef1⟩)
            revE hargsOk (by rw [← hspEq]; exact htr) heT
          exact ⟨r', ⟨lkMkAppSpine fE revE.reverse, houtL, hlcSp, hcohSp, hrTr⟩, hdef⟩

public section

/-! ## 3. Public Externs (`sfu_accel_sound` & `sfu_unfoldDef_sound`) -/

/-- Extern 22 (`accel_sound`): real compiled `lk_tc_accel_dispatch` (Plain `hooks = 0` AND Live
Mode-V `hooks ≠ 0`, wired to `SF-4a` `NativeBinCb` via `sfUnifiedModeVAccelSound_of_nativeBinCb8`),
returning `(if ar = 0 then R else rcAdd1 R ar, A, F)` with 19-rule `denVOfHC` + `IsDefEqCastB`! -/
theorem sfu_accel_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar, A, F) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    Γ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hAccel _ _ _ _ (sfu_accel_sound_spec hv hm hd heT hQ)

/-- Extern 23 (`unfoldDef_sound`, ZERO `SfMapEvictSafe`!, ZERO `LkDecOomSafeOnExt`!):
discharges BOTH `lk_tc_unfold_definition` AND `lk_sf_tc_unfold_definition` (Mode-V accel +
delta-unfold + app-spine rebuild) over `SfUnifiedTcInvAt` with exact `LkRcAcc` and 19-rule
`denVOfHC` + `IsDefEqCastB`! -/
theorem sfu_unfoldDef_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e e' Aty m} {Q : Post [i64]}
    (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hUnf : Γ.Has "lk_tc_unfold_definition" SfUnifiedUnfoldDefPlainSpec)
    (hSfUnf : Γ.Has "lk_sf_tc_unfold_definition" (SfUnifiedUnfoldDefSpec Ψ))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : ∀ H' R' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m' →
      LkNoNonMissingSyntaxMData (LiveNatIn H') m')
    (heReach : sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfUnifiedPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt, A, F) Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    Γ "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_tc_unfold_definition" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let eE := hd.choose
  obtain ⟨he, hlcE, hcohE, htr⟩ := hd.choose_spec
  change LiveExprIn H e eE at he
  change lkExprLC eE at hlcE
  change TrExprCohSub InBound bud env oc lkenv lps v Δ eE at hcohE
  change TrExprS env lkenv lps Δ eE e' at htr
  have hnd0 : LkHeapNoDanglingH H := by
    rcases hm with ⟨_, _, _, _, _, _, hnd, _⟩; exact hnd
  have hRlive0 : ∀ p, rcSupp (rcFull cfg.R_env R) p → LkLiveObjAtH H p := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRl, _⟩
    exact fun p hp => hRl p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
  have hfpRc0 : LiveFootprint H (sfRcReach cfg H R) := liveFootprint_reach hnd0 hRlive0
  have hAfterPlain : ∀ (H1 : LkHeapMap) (m1 : Mem 64), LkHeapLeOn (sfRcReach cfg H R) H H1 →
      SfUnifiedTcInvAt cfg Ψ fvSt H1 (R, A, F) Δ lps k m1 →
      SfUnifiedUnfoldDefPlainSpec (cfg.base.tc, e, ()) m1 Q (fun _ _ _ _ => False) := by
    intro H1 m1 hle01 hm1
    have hinv1 := hm1.to_liveHeapInv
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heReach he
    have heReach1 : sfRcReach cfg H1 R e :=
      heapReach_of_heapLeOn hfpRc0 hle01 (fun _ hp => TwoZoneReach.root hp) e heReach
    have lift01 : ∀ {H2}, LkHeapLeOn (sfRcReach cfg H1 R) H1 H2 →
        LkHeapLeOn (sfRcReach cfg H R) H H2 := fun hle12 =>
      hle01.trans (hle12.anti (heapReach_of_heapLeOn hfpRc0 hle01 fun _ hp => TwoZoneReach.root hp))
    have hNoSyn1 : ∀ H' R' m', LkHeapLeOn (sfRcReach cfg H1 R) H1 H' →
        SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m' →
        LkNoNonMissingSyntaxMData (LiveNatIn H') m' :=
      fun H' R' m' hle' hm' => hNoSyn H' R' m' (lift01 hle') hm'
    dsimp only [SfUnifiedUnfoldDefPlainSpec, lkTcUnfoldDefinitionLiveSpec]
    refine liveExpr_objTag_ctor hinv1 he1 fun t _ _ _ _ _ => ?_; dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
        liveExpr_appSpine hinv1 he1
      have hspB := hSpineSmall fnE revE.reverse hspEq
      have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
      have hargsOk := (denVOfHC_appSpine_parts revE (hspEq ▸ hlcE) (hspEq ▸ hcohE)).2.2
      refine ⟨hd1, _, hspMem1, ?_⟩
      dsimp only [lkCps]
      refine sfu_unfoldCore_spec hMeta hm1 hNoSyn1 hhd1 ⟨hSmall, hspB.2⟩ hBvr hPoly
        fun f H2 m2 hle12 hm2 hf => ?_
      dsimp only; by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm2
        exact hQ 0#64 H2 m2 (lift01 hle12) (by rw [ite_eq_left rfl]; exact hm2)
          fun h => absurd rfl h
      · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm2
        obtain ⟨fE, hfLive, hlcF, hfSem⟩ := hf hf0
        have he2 : LiveExprIn H2 e eE :=
          liveExprIn_mono_on hle12 (heapClosed_reach H1 _) heReach1 he1
        have heReach2 : sfRcReach cfg H2 R e :=
          heapReach_of_heapLeOn hfpRc0 (lift01 hle12) (fun _ hp => TwoZoneReach.root hp) e heReach
        have ⟨R2p, hR2p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
            cell64 cfg.base.st cfg.base.rt ⋆ R0) m2 := by
          rcases hm2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem2⟩
          exact ⟨_, by unfold lkTypeCheckerMem at hmem2; fperm hmem2⟩
        exact ⟨cfg.base.st, cfg.base.rt, R2p, hR2p,
          sfu_unfoldAppSpine_afterCore_spec hMeta hnd0 hRlive0 hm2 (lift01 hle12) he2 heReach2
            hfLive hlcF hna1 hspEq hrevSmall hargsOk htr heT hfSem hQ⟩
    · rw [ite_eq_right ht5]
      have hsp0 := hSpineSmall eE [] (by rfl)
      exact sfu_unfoldCore_spec hMeta hm1 hNoSyn1 he1 ⟨hSmall, hsp0.2⟩ hBvr hPoly
        fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 (lift01 hle12) hm2 fun hr0 => by
          obtain ⟨rE, hrL, hlcR, hdef⟩ := hres hr0
          obtain ⟨r', hcohR, hrTr, hEq⟩ := hdef e' Aty htr heT
          exact ⟨r', ⟨rE, hrL, hlcR, hcohR, hrTr⟩, hEq⟩
  have hAfterSf : ∀ (H1 : LkHeapMap) (m1 : Mem 64), LkHeapLeOn (sfRcReach cfg H R) H H1 →
      SfUnifiedTcInvAt cfg Ψ fvSt H1 (R, A, F) Δ lps k m1 →
      lkCps lkObjTagSpec (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          lkCps (lkSfTcUnfoldAppSpineSpec SfUnifiedUnfoldCoreSpec lkDecExtCoreSpec
            (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)) (cfg.base.tc, e, ()) Q m2
        else lkCps SfUnifiedUnfoldCoreSpec (cfg.base.tc, e, ()) Q m2) m1 := by
    intro H1 m1 hle01 hm1
    have hinv1 := hm1.to_liveHeapInv
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heReach he
    have heReach1 : sfRcReach cfg H1 R e :=
      heapReach_of_heapLeOn hfpRc0 hle01 (fun _ hp => TwoZoneReach.root hp) e heReach
    have lift01 : ∀ {H2}, LkHeapLeOn (sfRcReach cfg H1 R) H1 H2 →
        LkHeapLeOn (sfRcReach cfg H R) H H2 := fun hle12 =>
      hle01.trans (hle12.anti (heapReach_of_heapLeOn hfpRc0 hle01 fun _ hp => TwoZoneReach.root hp))
    have hNoSyn1 : ∀ H' R' m', LkHeapLeOn (sfRcReach cfg H1 R) H1 H' →
        SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m' →
        LkNoNonMissingSyntaxMData (LiveNatIn H') m' :=
      fun H' R' m' hle' hm' => hNoSyn H' R' m' (lift01 hle') hm'
    refine liveExpr_objTag_ctor hinv1 he1 fun t _ _ _ _ _ => ?_; dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      obtain ⟨hd1, fnE, revP1, revE, hna1, hhd1, _, _, hspEq, hspMem1, _⟩ :=
        liveExpr_appSpine hinv1 he1
      have hspB := hSpineSmall fnE revE.reverse hspEq
      have hrevSmall : revE.length < 2 ^ 64 := by simpa [List.length_reverse] using hspB.1
      have hargsOk := (denVOfHC_appSpine_parts revE (hspEq ▸ hlcE) (hspEq ▸ hcohE)).2.2
      have ⟨R1p, hR1p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ R0) m1 := by
        rcases hm1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩
        exact ⟨_, by unfold lkTypeCheckerMem at hmem1; fperm hmem1⟩
      refine ⟨cfg.base.st, cfg.base.rt, R1p, hR1p, hd1, _, hspMem1, ?_⟩
      dsimp only [lkCps]
      refine sfu_unfoldCore_spec hMeta hm1 hNoSyn1 hhd1 ⟨hSmall, hspB.2⟩ hBvr hPoly
        fun f H2 m2 hle12 hm2 hf => ?_
      dsimp only; by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm2
        exact hQ 0#64 H2 m2 (lift01 hle12) (by rw [ite_eq_left rfl]; exact hm2)
          fun h => absurd rfl h
      · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm2
        obtain ⟨fE, hfLive, hlcF, hfSem⟩ := hf hf0
        have he2 : LiveExprIn H2 e eE :=
          liveExprIn_mono_on hle12 (heapClosed_reach H1 _) heReach1 he1
        have heReach2 : sfRcReach cfg H2 R e :=
          heapReach_of_heapLeOn hfpRc0 (lift01 hle12) (fun _ hp => TwoZoneReach.root hp) e heReach
        exact sfu_unfoldAppSpine_afterCore_spec hMeta hnd0 hRlive0 hm2 (lift01 hle12) he2 heReach2
          hfLive hlcF hna1 hspEq hrevSmall hargsOk htr heT hfSem hQ
    · rw [ite_eq_right ht5]
      have hsp0 := hSpineSmall eE [] (by rfl)
      exact sfu_unfoldCore_spec hMeta hm1 hNoSyn1 he1 ⟨hSmall, hsp0.2⟩ hBvr hPoly
        fun res H2 m2 hle12 hm2 hres => hQ res H2 m2 (lift01 hle12) hm2 fun hr0 => by
          obtain ⟨rE, hrL, hlcR, hdef⟩ := hres hr0
          obtain ⟨r', hcohR, hrTr, hEq⟩ := hdef e' Aty htr heT
          exact ⟨r', ⟨rE, hrL, hlcR, hcohR, hrTr⟩, hEq⟩
  refine ⟨hUnf _ _ _ _ (hAfterPlain H m (LkHeapLeOn.refl _ H) hm), hSfUnf _ _ _ _ ?_⟩
  have ⟨R0p, hR0p⟩ : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
    exact ⟨_, by unfold lkTypeCheckerMem at hmem0; fperm hmem0⟩
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.hooks, R0p, hR0p, ?_⟩
  by_cases hh0 : cfg.base.hooks = 0#64
  · rw [ite_eq_left hh0]; exact hAfterSf H m (LkHeapLeOn.refl _ H) hm
  · rw [ite_eq_right hh0]
    refine sfu_accel_sound_spec hv hm hd heT fun ar H1 m1 hle1 hm1 har => ?_
    have ⟨err1, Re1, hRe1⟩ : ∃ err Re, (cell (t := i32) (cfg.base.tc + 72#64) err ⋆ Re) m1 := by
      rcases hm1 with ⟨_, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩
      exact ⟨dyn1.err, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmem1; fperm hmem1⟩
    refine ⟨err1, Re1, hRe1, ?_⟩
    by_cases herr : err1 ≠ 0#32
    · rw [ite_eq_left herr]
      by_cases ha0 : ar ≠ 0#64
      · rw [ite_eq_left ha0]; rw [ite_eq_right ha0] at hm1
        refine sfu_lk_dec_spec hm1 fun _ H2 m2 hle12 hm2 => ?_
        have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
          hle1.trans (hle12.anti (heapReach_of_heapLeOn hfpRc0 hle1
            fun _ hp => TwoZoneReach.root hp))
        exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
      · rw [ite_eq_right ha0]
        have haEq : ar = 0#64 := Decidable.of_not_not ha0
        rw [ite_eq_left haEq] at hm1
        exact hQ 0#64 H1 m1 hle1 (by rw [ite_eq_left rfl]; exact hm1) fun h => absurd rfl h
    · rw [ite_eq_right herr]
      by_cases ha0 : ar ≠ 0#64
      · rw [ite_eq_left ha0]
        exact hQ ar H1 m1 hle1 hm1 har
      · rw [ite_eq_right ha0]
        have haEq : ar = 0#64 := Decidable.of_not_not ha0
        rw [ite_eq_left haEq] at hm1
        exact hAfterSf H1 m1 hle1 hm1

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfUnifiedUnfoldCoreSpec
#assert_std3 SfUnifiedUnfoldDefPlainSpec
#assert_std3 SfUnifiedUnfoldDefSpec
#assert_std3 SfUnifiedPolyInstBridge
#assert_std3 sfu_accel_sound
#assert_std3 sfu_unfoldDef_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
