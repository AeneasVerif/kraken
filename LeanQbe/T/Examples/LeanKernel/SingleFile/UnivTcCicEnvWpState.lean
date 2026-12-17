/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `UnivHeapDen`-Backed `TcLowerCicInv` Extern Discharges (`SingleFile/UnivTcCicEnvWpState`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
direct `#assert_std3` on 100% of public declarations) discharge of ALL `23`
`Env` / `State` / `HashMap` / `PSet` / `LocalCtx` / `AccelHook` / `LitType` extern fields of
`TypeChecker.EngineWpFullCic.TcLowerCicInv` (paired with the `11` structural invariants in
`UnivTcCicEnvWpMaps`), backed by `SingleFile/UnivHeapDen` (`LkLiveHeapInvCore`, `LkHeapLeOn S`,
`lkEnvLiveMem`, `LiveVLCtxIn`) and compiled C0/C++0 FrameCalc WP proofs.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpState leaked arch imports: {arch.toList}"

public section

/-! ## 1. Tracked-Heap Live Callee Specs & `SfLowerCalleeEnv` -/

/-- Tracked-heap live spec for `lk_level_check_structural(rt, pool, l, lps)`. -/
@[expose] def SfLevelCheckStructuralSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, l, lpsP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (uE : LkLevel) (lps : List LkName) (regs : List RegionEntry)
      (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveLevelIn H l uE ∧ LiveLpsIn H lpsP lps ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ (undef : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (SfHeapCore rt regs' live rm H addrs ⋆ F) m' →
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          LiveObjPtrOrNull H undef) → Q (undef, ()) m'

/-- Monotonic tracked-heap transition preserving extra non-`H` cache buffers. -/
@[expose] def SfMonoStep (rt : BitVec 64) (regs : List RegionEntry) (extraLive : AllocMap)
    (H : LkHeapMap) (F : Mem 64 → Prop) (H' : LkHeapMap) (m' : Mem 64) : Prop :=
  ∃ regs' live' rm' addrs', SameRegionsGeom regs regs' ∧ H ⊆_heap H' ∧
    (∀ b c, extraLive b = some c → live' b = some c ∧ SfBufNotInH H' b) ∧
    (SfHeapCore rt regs' live' rm' H' addrs' ⋆ F) m'

/-- Tracked-heap live spec for `lk_str_lit_to_ctor(rt, e)`. -/
@[expose] def SfStrLitToCtorSpec : Spec [i64, i64] [i64] :=
  fun (rt, e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (eE : LkExpr) (regs : List RegionEntry) (live extraLive : AllocMap)
      (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveExprIn H e eE ∧ (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → ∃ bs, eE = .lit (.strVal bs) ∧ LiveExprIn H' r (lkStrLitToCtorPure bs)) →
        Q (r, ()) m'

/-- Tracked-heap live spec for `lk_expr_instantiate_lparams(rt, pool, val, lps, us)`. -/
@[expose] def SfInstLParamsLiveSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, val, lpsP, usP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (valE : LkExpr) (lps : List LkName) (us : List LkLevel)
      (regs : List RegionEntry) (live extraLive : AllocMap) (rm : LkRtMeta)
      (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveExprIn H val valE ∧ LiveLpsIn H lpsP lps ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usP ∧
      (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ res H' m', SfMonoStep rt regs extraLive H F H' m' →
        (res ≠ 0#64 → LiveExprIn H' res (valE.instantiateLParamsPure lps us)) → Q (res, ()) m'

/-- Tracked-heap live spec for `lk_nat_sub(rt, pool, a, b)`. -/
@[expose] def SfNatSubLiveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (na nb : Nat) (regs : List RegionEntry) (live extraLive : AllocMap)
      (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveNatIn H a na ∧ LiveNatIn H b nb ∧
      (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → LiveNatIn H' r (na - nb)) → Q (r, ()) m'

/-- Tracked-heap live spec for `lk_lit_mk_nat(rt, n)`. -/
@[expose] def SfLitMkNatLiveSpec : Spec [i64, i64] [i64] :=
  fun (rt, nP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (n : Nat) (regs : List RegionEntry) (live extraLive : AllocMap)
      (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveNatIn H nP n ∧ (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → LiveLitIn H' r (.natVal n)) → Q (r, ()) m'

/-- Tracked-heap live spec for `lk_expr_mk_lit(rt, lit)`. -/
@[expose] def SfExprMkLitLiveSpec : Spec [i64, i64] [i64] :=
  fun (rt, litP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (l : LkLiteral) (regs : List RegionEntry) (live extraLive : AllocMap)
      (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveLitIn H litP l ∧ (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → LiveExprIn H' r (.lit l)) → Q (r, ()) m'

/-- Tracked-heap live spec for `lk_name_mk_str(rt, pre, str)`. -/
@[expose] def SfNameMkStrLiveSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, preP, strP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (pre : LkName) (bs : List UInt8) (regs : List RegionEntry)
      (live extraLive : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveNameIn H preP pre ∧ LiveStrIn H strP bs ∧
      (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → LiveNameIn H' r (.str pre bs)) → Q (r, ()) m'

/-- Tracked-heap live spec for `lk_expr_mk_const(rt, nm, us)`. -/
@[expose] def SfExprMkConstLiveSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmP, usP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (nm : LkName) (us : List LkLevel) (regs : List RegionEntry)
      (live extraLive : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveNameIn H nmP nm ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usP ∧
      (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → LiveExprIn H' r (.const nm us)) → Q (r, ()) m'

/-- Tracked-heap live spec for `lk_expr_mk_app(rt, fn, arg)`. -/
@[expose] def SfExprMkAppLiveSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, fnP, argP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (fnE argE : LkExpr) (regs : List RegionEntry) (live extraLive : AllocMap)
      (rm : LkRtMeta) (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LiveExprIn H fnP fnE ∧ LiveExprIn H argP argE ∧
      (∀ b c, extraLive b = some c → live b = some c ∧ SfBufNotInH H b) ∧
      (SfHeapCore rt regs live rm H addrs ⋆ F) m ∧
      ∀ r H' m', SfMonoStep rt regs extraLive H F H' m' →
        (r ≠ 0#64 → LiveExprIn H' r (.app fnE argE)) → Q (r, ()) m'

/-- Compiled unfold-core spec instantiated with live-heap callees. -/
abbrev SfUnfoldCoreSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldCoreLiveSpec (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) lkExprMapFindLiveSpec
    SfInstLParamsLiveSpec (lkExprMapInsertLiveSpec SfDecLiveSpec) SfDecLiveSpec

/-- Compiled unfold-definition spec instantiated with live-heap callees & `Ψ`. -/
abbrev SfUnfoldDefSpec (Ψ : CodeSpecEnv) : Spec [i64, i64] [i64] :=
  lkSfTcUnfoldDefinitionSpec (lkTcAccelDispatchSpec Ψ)
    (lkSfTcUnfoldAppSpineSpec SfUnfoldCoreSpec SfDecLiveSpec
      (lkApplyRevArgsLiveSpec SfExprMkAppLiveSpec))
    SfUnfoldCoreSpec SfDecLiveSpec

/-- Witness bundle of compiled FrameCalc WP specifications for all `23` lower-layer externs. -/
structure SfLowerCalleeEnv (Γ : Env) (Ψ : CodeSpecEnv) : Prop where
  hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec
  hSyncEnv : Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec
  hIsEager : Γ.Has "lk_tc_is_eager_reduce" lkTcIsEagerReduceSpec
  hToProj : Γ.Has "lk_tc_to_proj_idx" lkTcToProjIdxSpec
  hChkNat : Γ.Has "lk_tc_check_nat_size" lkTcCheckNatSizeSpec
  hChkLvl : Γ.Has "lk_tc_check_level" (lkTcCheckLevelSpec SfLevelCheckStructuralSpec)
  hBoolT : Γ.Has "lk_tc_is_bool_true" lkTcIsBoolTrueSpec
  hNatZ : Γ.Has "lk_tc_is_nat_zero" lkTcIsNatZeroSpec
  hNatS : Γ.Has "lk_tc_is_nat_succ"
    (lkTcIsNatSuccLiveSpec SfNatSubLiveSpec SfLitMkNatLiveSpec SfExprMkLitLiveSpec)
  hUnfold : Γ.Has "lk_tc_unfold_definition" (SfUnfoldDefSpec Ψ)
  hSfUnfold : Γ.Has "lk_sf_tc_unfold_definition" (SfUnfoldDefSpec Ψ)
  hQuot : Γ.Has "lk_env_is_quot_init" lkEnvIsQuotInitSpec
  hSfQuot : Γ.Has "lk_sf_env_is_quot_init" lkSfEnvIsQuotInitSpec
  hStrOfList : Γ.Has "lk_is_str_oflist_app" lkIsStrOfListAppSpec
  hStrToCtor : Γ.Has "lk_str_lit_to_ctor" SfStrLitToCtorSpec
  hLitTy : Γ.Has "lk_lit_type" (lkLitTypeLiveSpec SfNameMkStrLiveSpec SfExprMkConstLiveSpec)
  hMapIns : Γ.Has "lk_expr_map_insert" (lkExprMapInsertLiveSpec SfDecLiveSpec)
  hMapFind : Γ.Has "lk_expr_map_find" lkExprMapFindLiveSpec
  hPsetIns : Γ.Has "lk_expr_pset_insert" lkExprPsetInsertLiveSpec
  hPsetCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsLiveSpec
  hIsLet : Γ.Has "lk_lctx_is_let_fvar" lkLctxIsLetFvarSpec
  hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec
  hCtorGet : Γ.Has "lk_ctor_get" lkCtorGetSpec
  hWhnfFvar : Γ.Has "lk_lctx_whnf_fvar" lkLctxWhnfFvarSpec
  hAccel : Γ.Has "lk_tc_accel_dispatch" (lkTcAccelDispatchSpec Ψ)

/-! ## 2. Shared Tracked-Heap CPS & State-Transition Helpers -/

theorem isTaggedScalar_false_and1 {p : BitVec 64} (h : isTaggedScalar p = false) :
    (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h; simpa using h

private theorem bytes_u8_cons' (p : BitVec 64) (b : UInt8) (rest : List UInt8)
    (h : rest.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: rest) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) rest) := by
  have hc : cell (t := i8) p b.toBitVec = bytes p [b] := by
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]; simp
  rw [show b :: rest = [b] ++ rest from rfl,
    bytes_append_split p [b] rest 1 rfl (by simpa using h), ← hc]

theorem liveObjPtrOrNull_mono {H H' : LkHeapMap} {p : BitVec 64}
    (hle : H ⊆_heap H') (h : LiveObjPtrOrNull H p) : LiveObjPtrOrNull H' p := by
  rcases h with rfl | hs | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hs)
  · obtain ⟨o', ho', _⟩ := hle p o trivial ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

theorem liveExpr_ptr_props {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ o, H p = some o := by
  have go : ∀ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ o, H p = some o := fun _ _ _ hc =>
    ⟨hc.1, hc.2.1, by rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact ⟨o, ho⟩; cases hp⟩
  cases e <;>
    first
    | (rcases he with ⟨_, hc, _⟩; exact go _ _ _ hc)
    | (rcases he with ⟨_, _, hc, _⟩; exact go _ _ _ hc)
    | (rcases he with ⟨_, _, _, hc, _⟩; exact go _ _ _ hc)
    | (rcases he with ⟨_, _, _, _, hc, _⟩; exact go _ _ _ hc)

theorem sfTcCaches_bufLive_ok {env lkenv live H} {cs : SfTcCaches}
    (hcs : cs.Wf env lkenv live H) :
    ∀ b c, cs.bufLive b = some c → live b = some c ∧ SfBufNotInH H b := by
  rcases hcs with ⟨w1, _, w2, _, w3, _, w4, _, w5, _, w6, _, w7, _⟩
  have step : ∀ {m : AllocMap} {p : BitVec 64} {cap : Nat},
      (∀ b c, m b = some c → live b = some c ∧ SfBufNotInH H b) →
      (p ≠ 0#64 → live p = some cap ∧ SfBufNotInH H p) →
      ∀ b c, (if p = 0#64 then m else AllocMap.insert m p cap) b = some c →
        live b = some c ∧ SfBufNotInH H b := by
    intro m p cap hm hp b c hbc
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0] at hbc; exact hm b c hbc
    · rw [ite_eq_right hp0] at hbc; by_cases hbp : b = p
      · subst hbp; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hbc; subst hbc
        exact hp hp0
      · simp only [AllocMap.insert, hbp, ↓reduceIte] at hbc; exact hm b c hbc
  unfold SfTcCaches.bufLive
  refine step (step (step (step (step (step (step (fun _ _ h => by cases h)
    (fun h => ⟨(w1.2.2 h).2.2.2.2.2.1, (w1.2.2 h).2.2.2.2.2.2⟩))
    (fun h => ⟨(w2.2.2 h).2.2.2.2.2.1, (w2.2.2 h).2.2.2.2.2.2⟩))
    (fun h => ⟨(w3.2.2 h).2.2.2.2.2.1, (w3.2.2 h).2.2.2.2.2.2⟩))
    (fun h => ⟨(w4.2.2 h).2.2.2.2.2.1, (w4.2.2 h).2.2.2.2.2.2⟩))
    (fun h => ⟨(w5.2.2 h).2.2.2.2.2.1, (w5.2.2 h).2.2.2.2.2.2⟩))
    (fun h => ⟨(w6.2.2 h).2.2.2.2.2.1, (w6.2.2 h).2.2.2.2.2.2⟩))
    (fun h => ⟨(w7.2.2 h).2.2.2.2.2.1, (w7.2.2 h).2.2.2.2.2.2⟩)

theorem sfTcCaches_wf_of_bufLive {S : BitVec 64 → Prop} {env lkenv live live' H H'}
    {cs : SfTcCaches} (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hS : ∀ p, cs.roots p → S p) (hcs : cs.Wf env lkenv live H)
    (hbl : ∀ b c, cs.bufLive b = some c → live' b = some c ∧ SfBufNotInH H' b) :
    cs.Wf env lkenv live' H' := by
  have hstep : ∀ {m : AllocMap} {p b : BitVec 64} {cap c : Nat},
      (p ≠ 0#64 → live p = some cap) → live b = some c →
      ((b = p ∧ b ≠ 0#64) ∨ m b = some c) →
      (if p = 0#64 then m else AllocMap.insert m p cap) b = some c := by
    intro m p b cap c hp hlb hcase
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0]; rcases hcase with ⟨rfl, hne⟩ | hm; exact absurd hp0 hne; exact hm
    · rw [ite_eq_right hp0]; by_cases hbp : b = p
      · subst hbp; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq]
        exact Option.some.inj ((hp hp0).symm.trans hlb)
      · simp only [AllocMap.insert, hbp, ↓reduceIte]
        rcases hcase with ⟨heq, _⟩ | hm; exact absurd heq hbp; exact hm
  rcases hcs with ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
  have hget : ∀ b c, b ≠ 0#64 → live b = some c → SfBufNotInH H b →
      (b = cs.mInfer.entries ∨ b = cs.mInferOnly.entries ∨ b = cs.mWhnf.entries ∨
       b = cs.mWhnfCore.entries ∨ b = cs.mUnfold.entries ∨ b = cs.pDefEq.entries ∨
       b = cs.pFail.entries) → live' b = some c ∧ SfBufNotInH H' b := by
    intro b c hb0 hlb _ hmem
    refine hbl b c ?_; unfold SfTcCaches.bufLive
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w6.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w5.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w4.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w3.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w2.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w1.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩)))))))
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w6.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w5.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w4.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w3.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w2.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩))))))
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w6.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w5.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w4.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w3.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩)))))
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w6.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w5.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w4.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩))))
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w6.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w5.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩)))
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inr <|
        hstep (fun h => (w6.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩))
    · exact hstep (fun h => (w7.2.2 h).2.2.2.2.2.1) hlb (Or.inl ⟨rfl, hb0⟩)
  exact sfTcCaches_wf_mono_on hm hcl hS ⟨w1, s1, w2, s2, w3, s3, w4, s4, w5, s5, w6, s6, w7, s7⟩
    hget

theorem sfTcInv_mono_step {cfg env lkenv Ψ H H' Δ lps k}
    {regs : List RegionEntry} {live : AllocMap}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R F : Mem 64 → Prop} {m' : Mem 64}
    (hcs : cs.Wf env lkenv live H) (hfl : dyn.fl.toNat ≤ k)
    (hwf : VLCtx.WF env lps.length Δ.entries) (hnd : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWf env lkenv lps H dyn.head Δ.entries) (hlp : LiveLpsIn H dyn.lpP lps)
    (hF : ∀ m0, F m0 →
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) m0)
    (hstep : SfMonoStep cfg.rt regs cs.bufLive H F H' m') :
    H ⊆_heap H' ∧ SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' := by
  rcases hstep with ⟨regs', live', rm', addrs', _, hle, hbl, hm'⟩
  refine ⟨hle, R, regs', live', rm', addrs', dyn, cs,
    sfTcCaches_wf_of_bufLive hle (heapClosed_true H) (fun _ _ => trivial) hcs hbl,
    hfl, hwf, hnd, liveVLCtxChainWf_mono_on hle (heapClosed_true H) trivial hch,
    liveLpsIn_mono hle hlp, ?_⟩
  have hm'' : ((lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
      dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks
      cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R) ⋆
      SfHeapCore cfg.rt regs' live' rm' H' addrs') m' :=
    sep_mono hF (by fperm hm')
  have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
      (SfHeapCore cfg.rt regs' live' rm' H' addrs' ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfHooksMem cfg env lkenv Ψ ⋆ R)) m' := by fperm hm''
  have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle (heapClosed_true H)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1
  fperm h2

theorem liveCtor_objTag {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hlt : tag < 256) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkCps lkObjTagSpec (p, ()) Q m := by
  obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
  dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
  refine ⟨hdr, _, by fperm hm, ?_⟩
  have hbw : hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rwa [hbw]

theorem liveCtor_ctorGet {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {i : Nat} {v : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hi : i < objs.length)
    (hlt : i < 2 ^ 29) (hv : objs[i]'hi = v) (hQ : Q (v, ()) m) :
    lkCps lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) Q m := by
  obtain ⟨F, hm⟩ := liveCtor_field_cell64 hinv hc hi
  rw [hv] at hm
  have hoff : p + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3) =
      p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + i * 8 < 2 ^ 64)]
    simp [Nat.mod_eq_of_lt (by omega : 8 + i * 8 < 2 ^ 64)]
  exact ⟨v, F, by rw [hoff]; exact hm, hQ⟩

theorem liveExpr_objTag_ctor {rt : BitVec 64} {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hQ : ∀ t : BitVec 32,
      (t = 0#32 → ∃ i, eE = .bvar i) → (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) → (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 9#32 → ∃ l, eE = .lit l) → Q (t, ()) m) :
    lkCps lkObjTagSpec (e, ()) Q m := by
  cases eE with
  | bvar i =>
    rcases he with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 0#32 (fun _ => ⟨i, rfl⟩)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | fvar id =>
    rcases he with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 1#32 (fun h => by cases h)
      (fun _ => ⟨id, rfl⟩) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 2#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | sort _ =>
    rcases he with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 3#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | const nm us =>
    rcases he with ⟨_, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 4#32 (fun h => by cases h)
      (fun h => by cases h) (fun _ => ⟨nm, us, rfl⟩) (fun h => by cases h) (fun h => by cases h))
  | app f a =>
    rcases he with ⟨_, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 5#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨f, a, rfl⟩) (fun h => by cases h))
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 6#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 7#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 8#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | lit l =>
    rcases he with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 9#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ => ⟨l, rfl⟩))
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 10#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (hQ 11#32 (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))

private theorem liveStr_eqU64Le {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → lkBytesMatchU64Le bs len.toNat w0 w1) → Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m := by
  obtain ⟨hlt, F, hm⟩ := liveStrIn_to_lkStringMemAt hinv hs
  dsimp only [lkCps, lkStrEqU64LeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hm, ?_⟩; dsimp only
  by_cases hsz : BitVec.ofNat 64 (bs.length + 1) ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32 fun h => absurd rfl h
  · rw [ite_eq_right hsz]
    have hblen : bs.length = len.toNat := by
      have heq := Decidable.of_not_not hsz; have htn := congrArg BitVec.toNat heq
      have h1 : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have h2 : (len + 1#64).toNat = len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlen]
      omega
    suffices ∀ (i rem : Nat), i + rem = len.toNat →
        (∀ j (hj : j < i) (hjb : j < bs.length), (bs[j]'hjb).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) w0 w1) →
        lkStrEqU64LeLoop s len w0 w1 i rem Q m from
      this 0 len.toNat (Nat.zero_add _) fun j hj _ => by omega
    intro i rem; induction rem generalizing i with
    | zero =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      exact hQ 1#32 fun _ => ⟨hblen, fun j hj => hprev j (by omega) (by omega)⟩
    | succ r ih =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      have hiB : i < bs.length := by omega
      have hsp : bs = bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1)) := by
        rw [← List.drop_eq_getElem_cons hiB, List.take_append_drop]
      have hbi : (cell (t := i8) (s + 32#64 + BitVec.ofNat 64 i) (bs[i]'hiB).toBitVec ⋆
          (bytes (s + 32#64) (bs.take i) ⋆
           bytes (s + 32#64 + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1)) ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
        have hm' : (bytes (s + 32#64) (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))) ⋆
            (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
          rw [← hsp]; fperm hm
        have hlenSum : (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))).length ≤ 2 ^ 64 := by
          rw [← hsp]; omega
        rw [bytes_append_split (s + 32#64) (bs.take i) (bs[i]'hiB :: bs.drop (i + 1)) i
            (List.length_take_of_le (by omega)) hlenSum,
          bytes_u8_cons' _ _ _ (by simp; omega)] at hm'; fperm hm'
      refine ⟨(bs[i]'hiB).toBitVec, _, hbi, ?_⟩; dsimp only
      by_cases hb : (bs[i]'hiB).toBitVec.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hb]; exact hQ 0#32 fun h => absurd rfl h
      · rw [ite_eq_right hb]
        refine ih (i + 1) (by omega) fun j hj hjb => ?_
        by_cases hji : j = i
        · subst hji; exact Decidable.of_not_not hb
        · exact hprev j (by omega) hjb

private theorem liveName_isStr1 {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ bs, n = .str .anonymous bs ∧ lkBytesMatchU64Le bs len.toNat w0 0#64) →
      Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m := by
  dsimp only [lkCps, lkNameIsStr1Spec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h)
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_; dsimp only
      cases pre with
      | anonymous =>
        rw [hpre, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        exact liveStr_eqU64Le hinv hs hlen fun r hr => hQ r fun hne => ⟨bs, rfl, hr hne⟩
      | str _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 fun h => absurd rfl h
      | num _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 fun h => absurd rfl h)

private theorem liveName_isNatOp {rt : BitVec 64} {H : LkHeapMap} {nm : BitVec 64} {n : LkName}
    {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H nm n)
    (hQ : ∀ op : BitVec 32,
      (op = 16#32 → n = lkStrName2 "Nat" "zero") → (op = 1#32 → n = lkStrName2 "Nat" "succ") →
      Q (op, ()) m) :
    lkCps lkNameIsNatOpSpec (nm, ()) Q m := by
  dsimp only [lkCps, lkNameIsNatOpSpec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]
    exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_left (by decide)]
      exact hQ 0#32 (fun h => by cases h) (fun h => by cases h))
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine liveName_isStr1 hinv hpre (by decide) fun isN hN => ?_; dsimp only
      by_cases h0 : isN = 0#32
      · rw [ite_eq_left h0]; exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
      · rw [ite_eq_right h0]
        obtain ⟨pbs, rfl, hpm⟩ := hN h0
        have hpNat : pbs = "Nat".toUTF8.toList := lkBytesMatchU64Le_nat hpm
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        suffices ∀ tbl : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32),
            (∀ l w0 w1 c, (l, w0, w1, c) ∈ tbl → l.toNat + 1 < 2 ^ 64 ∧
              (c = 16#32 → l = 4#64 ∧ w0 = 0x000000006F72657A#64 ∧ w1 = 0#64) ∧
              (c = 1#32 → l = 4#64 ∧ w0 = 0x0000000063637573#64 ∧ w1 = 0#64)) →
            lkStrMatchChain sp tbl Q m from
          this lkNatOpTable (by intro l w0 w1 c hm; simp [lkNatOpTable] at hm; rcases hm with
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ <;> refine ⟨by decide, fun h => ?_, fun h => ?_⟩ <;>
              first | exact ⟨rfl, rfl, rfl⟩ | cases h)
        intro tbl; induction tbl with
        | nil => intro _; exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
        | cons hd tl ih =>
          rcases hd with ⟨l, w0, w1, c⟩; intro hall
          obtain ⟨hll, hc16, hc1⟩ := hall l w0 w1 c (List.mem_cons_self ..)
          refine liveStr_eqU64Le hinv hs hll fun r hr => ?_; dsimp only
          by_cases hr0 : r ≠ 0#32
          · rw [ite_eq_left hr0]
            exact hQ c
              (fun h => by
                obtain ⟨rfl, rfl, rfl⟩ := hc16 h
                have hz := lkBytesMatchU64Le_zero (hr hr0)
                simp [lkStrName2, lkStrName1, hpNat, hz])
              (fun h => by
                obtain ⟨rfl, rfl, rfl⟩ := hc1 h
                have hs' := lkBytesMatchU64Le_succ (hr hr0)
                simp [lkStrName2, lkStrName1, hpNat, hs'])
          · rw [ite_eq_right hr0]
            exact ih fun l' w0' w1' c' hm => hall l' w0' w1' c' (List.mem_cons_of_mem _ hm))

private theorem liveExpr_nonApp_ctor {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) (hna : ∀ f a, eE ≠ .app f a) :
    ∃ tag objs sc, tag ≠ 5 ∧ LkTwoZoneCtor H LkPersistMap.empty e tag objs sc := by
  cases eE with
  | bvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | sort _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | app f a => exact absurd rfl (hna f a)
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | lit _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩

theorem liveExpr_appSpine_nonApp {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {e : BitVec 64} {eE : LkExpr} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hna : ∀ f a, eE ≠ .app f a) :
    ∃ (hd : BitVec 64) (fnE : LkExpr) (revP : List (BitVec 64)) (revE : List LkExpr),
      (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H hd fnE ∧
      revP.length = revE.length ∧ (∀ i (hi : i < revP.length) (hi' : i < revE.length),
        LiveExprIn H (revP[i]'hi) (revE[i]'hi')) ∧
      eE = lkMkAppSpine fnE revE.reverse ∧
      lkAppSpineMem m e hd revP.length ∧ lkAppRevArgsMem m e hd revP := by
  obtain ⟨tag, objs, sc, ht5, hc⟩ := liveExpr_nonApp_ctor he hna
  obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
  have hne5 : hdr.tag ≠ 5#8 := fun h => ht5 (by rw [← htag, h]; rfl)
  have hsp0 : lkAppSpineMem m e e 0 := ⟨rfl, hc.2.1, hdr, _, hne5, by fperm hm⟩
  exact ⟨e, eE, [], [], hna, he, rfl, (fun _ h _ => by cases h), rfl, hsp0, rfl⟩

theorem liveExpr_appSpine {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {e : BitVec 64} {eE : LkExpr}, LiveExprIn H e eE →
      ∃ (hd : BitVec 64) (fnE : LkExpr) (revP : List (BitVec 64)) (revE : List LkExpr),
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H hd fnE ∧
        revP.length = revE.length ∧ (∀ i (hi : i < revP.length) (hi' : i < revE.length),
          LiveExprIn H (revP[i]'hi) (revE[i]'hi')) ∧
        eE = lkMkAppSpine fnE revE.reverse ∧
        lkAppSpineMem m e hd revP.length ∧ lkAppRevArgsMem m e hd revP := by
  intro e eE; induction eE generalizing e with
  | app f a ihf _ =>
    intro he; rcases he with ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨hd, fnE, revP, revE, hna, hhd, hlen, hargs, hsp, hsm, hrm⟩ := ihf hf
    obtain ⟨hdr, F, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil,
      show e + 8#64 + 8 = e + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
    refine ⟨hd, fnE, ap :: revP, a :: revE, hna, hhd, by simp [hlen], fun i hi hi' => ?_,
      ?_, ?_, ?_⟩
    · cases i with
      | zero => exact ha
      | succ j =>
        exact hargs j (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hi'; omega)
    · simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
        List.foldl_nil]; exact congrArg (LkExpr.app · a) hsp
    · exact ⟨hc.2.1, hdr, fp, _, BitVec.eq_of_toNat_eq (by simpa using htag), by fperm hm, hsm⟩
    · exact ⟨fp, _, _, by fperm hm, by fperm hm, hrm⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro he; exact liveExpr_appSpine_nonApp hinv he fun _ _ h => by cases h

/-! ## 3. State & Env/WhnfLit/Lit Extern Discharges (13 Externs) -/

theorem sf_setErr_spec {cfg env lkenv Ψ H Δ lps k c e1 e2 nm m} {Q : Post []}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he1 : LiveObjPtrOrNull H e1) (he2 : LiveObjPtrOrNull H e2) (hnm : LiveObjPtrOrNull H nm)
    (hQ : ∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, c, e1, e2, nm, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  unfold lkTypeCheckerMem at hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, by fperm hmem, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    exact hQ H m (LkHeapLe.refl H)
      ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp,
        by unfold lkTypeCheckerMem; exact hmem⟩
  · rw [ite_eq_right herr]; intro m1 hm1
    let Rest : Mem 64 → Prop :=
      cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
      cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
      cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
      cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
    have mkInv : ∀ (H1 : LkHeapMap) (d1 d2 dn : BitVec 64) (mF : Mem 64), H ⊆_heap H1 →
        (SfHeapCore cfg.rt regs live rm H1 addrs ⋆
         lkKernelDiagMem (cfg.tc + 72#64) c dyn.pad d1 d2 dn ⋆ Rest) mF →
        (∀ b, SfBufNotInH H b → SfBufNotInH H1 b) → Q () mF := by
      intro H1 d1 d2 dn mF hle hmF hbuf
      refine hQ H1 mF hle ⟨R, regs, live, rm, addrs,
        { dyn with err := c, d1 := d1, d2 := d2, dn := dn }, cs,
        sfTcCaches_wf_mono_on hle (heapClosed_true H) (fun _ _ => trivial) hcs
          (fun b c' _ hlb hnb _ => ⟨hlb, hbuf b hnb⟩),
        hfl, hwf, hnd, liveVLCtxChainWf_mono_on hle (heapClosed_true H) trivial hch,
        liveLpsIn_mono hle hlp, ?_⟩
      dsimp only [Rest] at hmF
      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
          (SfHeapCore cfg.rt regs live rm H1 addrs ⋆
           lkKernelDiagMem (cfg.tc + 72#64) c dyn.pad d1 d2 dn ⋆
           cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
           cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
           cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
           cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
           cell64 (cfg.tc + 64#64) dyn.fl ⋆ cell64 (cfg.tc + 104#64) cfg.hooks ⋆
           cell64 (cfg.tc + 112#64) cfg.natMax ⋆ cell64 cfg.st cfg.rt ⋆
           cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
           region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           SfHooksMem cfg env lkenv Ψ ⋆ R)) mF := by fperm hmF
      have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle (heapClosed_true H)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1
      unfold lkTypeCheckerMem; fperm h2
    have doNm : ∀ (H2 : LkHeapMap) (d1 d2 : BitVec 64) (m2 : Mem 64), H ⊆_heap H2 →
        (∀ b, SfBufNotInH H b → SfBufNotInH H2 b) →
        (SfHeapCore cfg.rt regs live rm H2 addrs ⋆
         lkKernelDiagMem (cfg.tc + 72#64) c dyn.pad d1 d2 dyn.dn ⋆ Rest) m2 →
        (if nm ≠ 0#64 then lkIncSpec (nm, ()) m2 (fun () m6 =>
          ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
            ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7) (fun _ _ _ _ => False)
         else Q () m2) := by
      intro H2 d1 d2 m2 hle2 hnb2 hm2
      by_cases hn0 : nm ≠ 0#64
      · rw [ite_eq_left hn0]
        refine sfHeapCore_inc (by fperm hm2) (liveObjPtrOrNull_mono hle2 hnm) fun m3 hm3 => ?_
        unfold lkKernelDiagMem at hm3; rw [bv_add_assoc_eq cfg.tc 72#64 24#64 96#64 rfl] at hm3
        refine ⟨dyn.dn, _, by fperm hm3, fun m4 hm4 =>
          mkInv (H2.incAtN nm 1) d1 d2 nm m4 (hle2.trans (lkHeapLe_of_incAtN H2 nm 1))
            (by unfold lkKernelDiagMem; rw [bv_add_assoc_eq cfg.tc 72#64 24#64 96#64 rfl]
                fperm hm4)
            (fun b h => sfBufNotInH_inc (hnb2 b h))⟩
      · rw [ite_eq_right hn0]; exact mkInv H2 d1 d2 dyn.dn m2 hle2 hm2 hnb2
    have doE2 : ∀ (H1 : LkHeapMap) (d1 : BitVec 64) (m1' : Mem 64), H ⊆_heap H1 →
        (∀ b, SfBufNotInH H b → SfBufNotInH H1 b) →
        (SfHeapCore cfg.rt regs live rm H1 addrs ⋆
         lkKernelDiagMem (cfg.tc + 72#64) c dyn.pad d1 dyn.d2 dyn.dn ⋆ Rest) m1' →
        (if e2 ≠ 0#64 then lkIncSpec (e2, ()) m1' (fun () m4 =>
          ∃ old2 R4, (cell64 (cfg.tc + 88#64) old2 ⋆ R4) m4 ∧
            ∀ m5, (cell64 (cfg.tc + 88#64) e2 ⋆ R4) m5 →
              if nm ≠ 0#64 then lkIncSpec (nm, ()) m5 (fun () m6 =>
                ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
                  ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7) (fun _ _ _ _ => False)
              else Q () m5) (fun _ _ _ _ => False)
         else if nm ≠ 0#64 then lkIncSpec (nm, ()) m1' (fun () m4 =>
          ∃ oldN R4, (cell64 (cfg.tc + 96#64) oldN ⋆ R4) m4 ∧
            ∀ m5, (cell64 (cfg.tc + 96#64) nm ⋆ R4) m5 → Q () m5) (fun _ _ _ _ => False)
         else Q () m1') := by
      intro H1 d1 m1' hle1 hnb1 hm1'
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine sfHeapCore_inc (by fperm hm1') (liveObjPtrOrNull_mono hle1 he2) fun m2 hm2 => ?_
        unfold lkKernelDiagMem at hm2; rw [bv_add_assoc_eq cfg.tc 72#64 16#64 88#64 rfl] at hm2
        refine ⟨dyn.d2, _, by fperm hm2, fun m3 hm3 =>
          doNm (H1.incAtN e2 1) d1 e2 m3 (hle1.trans (lkHeapLe_of_incAtN H1 e2 1))
            (fun b h => sfBufNotInH_inc (hnb1 b h))
            (by unfold lkKernelDiagMem; rw [bv_add_assoc_eq cfg.tc 72#64 16#64 88#64 rfl]
                fperm hm3)⟩
      · rw [ite_eq_right he20]; exact doNm H1 d1 dyn.d2 m1' hle1 hnb1 hm1'
    have hm1' : (SfHeapCore cfg.rt regs live rm H addrs ⋆
        (lkKernelDiagMem (cfg.tc + 72#64) c dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆ Rest)) m1 := by
      dsimp only [Rest]; fperm hm1
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine sfHeapCore_inc hm1' he1 fun m2 hm2 => ?_
      unfold lkKernelDiagMem at hm2; rw [bv_add_assoc_eq cfg.tc 72#64 8#64 80#64 rfl] at hm2
      refine ⟨dyn.d1, _, by fperm hm2, fun m3 hm3 =>
        doE2 (H.incAtN e1 1) e1 m3 (lkHeapLe_of_incAtN H e1 1) (fun _ => sfBufNotInH_inc)
          (by unfold lkKernelDiagMem; rw [bv_add_assoc_eq cfg.tc 72#64 8#64 80#64 rfl]; fperm hm3)⟩
    · rw [ite_eq_right he10]
      exact doE2 H dyn.d1 m1 (LkHeapLe.refl H) (fun _ h => h) (by fperm hm1')

/-- Extern 1 (`setErr_ok`): compiled `lk_tc_set_err` preserves `SfTcCicInvAt` monotonically. -/
theorem sf_setErr_ok {Γ cfg env lkenv Ψ H Δ lps k c e1 e2 nm m} {Q : Post []}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he1 : LiveObjPtrOrNull H e1) (he2 : LiveObjPtrOrNull H e2) (hnm : LiveObjPtrOrNull H nm)
    (hQ : ∀ H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q () m') :
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (cfg.tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False) :=
  hEnv.hSetErr _ _ _ _ (sf_setErr_spec hm he1 he2 hnm hQ)

theorem sf_syncEnv_spec {cfg env lkenv Ψ H Δ lps k m} {Q : Post []}
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (hQ : Q () m) :
    lkTcSyncEnvSpec (cfg.tc, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, _, _, _, _, hmem⟩
  have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
      (SfHeapCore cfg.rt regs live rm H addrs ⋆
       lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by fperm hmem
  obtain ⟨mE, mR, hu, hd, ⟨⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, _, _, _, _, hmE⟩, hUpVer⟩, hmR⟩ := sep_iff.mp h1
  have hveq : ver = cfg.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
  have hE' : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆
      (lkEnvStructMem cfg.envP entries cap len tomb qi tl ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
       cell64 (cfg.envP + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots))) mE := by fperm hmE
  have hComb := sep_iff.mpr ⟨mE, mR, hu, hd, hE', hmR⟩
  unfold lkTypeCheckerMem at hComb
  let Rsync : Mem 64 → Prop :=
    (lkEnvStructMem cfg.envP entries cap len tomb qi tl ⋆ cell64 (cfg.envP + 48#64) 0#64 ⋆
     cell64 (cfg.envP + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆
    SfHeapCore cfg.rt regs live rm H addrs ⋆
    lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
    cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
    cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
    cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ region (cfg.st + 24#64) 16 ⋆
    cs.mem cfg.st ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  refine ⟨cfg.st, cfg.envP, cfg.envVer, lkTcEnvVerTag cfg.envP cfg.envVer, Rsync, ?_, ?_⟩
  · rw [ite_eq_right hne]; dsimp only [Rsync]; fperm hComb
  · dsimp only; rw [ite_eq_left rfl]; exact hQ

/-- Extern 2 (`syncEnv_ok`): compiled `lk_tc_sync_env` takes the fast no-op path. -/
theorem sf_syncEnv_ok {Γ cfg env lkenv Ψ H Δ lps k m} {Q : Post []}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hQ : ∀ m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (∀ st, (∃ R, (cell64 cfg.tc st ⋆ R) m) → ∃ R', (cell64 cfg.tc st ⋆ R') m') → Q () m') :
    Γ "lk_tc_sync_env" [i64] [] (cfg.tc, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hSyncEnv _ _ _ _ (sf_syncEnv_spec hm (hQ m hm fun _ h => h))

/-- Extern 3 (`isEagerReduce_ok`): compiled `lk_tc_is_eager_reduce` preserves `SfTcCicInvAt`. -/
theorem sf_isEagerReduce_ok {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' → Q r m') :
    Γ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  obtain ⟨hd, fnE, revP, _, _, hhd, _, _, _, hsp, _⟩ := liveExpr_appSpine hinv he
  apply hEnv.hIsEager; dsimp only [lkTcIsEagerReduceSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩; dsimp only
  by_cases hn2 : BitVec.ofNat 64 revP.length ≠ 2#64
  · rw [ite_eq_left hn2]; exact hQ (0#32, ()) m hm
  · rw [ite_eq_right hn2]; refine ⟨hd, revP.length, hsp, ?_⟩
    refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
    by_cases ht4 : t ≠ 4#32
    · rw [ite_eq_left ht4]; exact hQ (0#32, ()) m hm
    · rw [ite_eq_right ht4]
      obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
      rcases hhd with ⟨nmp, _, hc, hnm, _, _⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
      cases nm with
      | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm
      | num _ _ =>
        rcases hnm with ⟨_, _, hnc, _, _⟩
        rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
        exact liveCtor_objTag hinv hnc (by decide)
          (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm)
      | str pre bs =>
        rcases hnm with ⟨pp, sp, hnc, _, hs⟩
        rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
        refine liveCtor_objTag hinv hnc (by decide) (by
          dsimp only; rw [ite_eq_right (by decide)]
          refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
          dsimp only
          by_cases hp0 : (pp &&& 1#64) = 0#64
          · rw [ite_eq_left hp0]; exact hQ (0#32, ()) m hm
          · rw [ite_eq_right hp0]
            refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
            dsimp only
            exact liveStr_eqU64Le hinv hs (by decide) fun r _ => hQ (r, ()) m hm)

/-- Extern 4 (`toProjIdx_ok`): compiled `lk_tc_to_proj_idx` linked via `LiveNatIn`. -/
theorem sf_toProjIdx_ok {Γ cfg env lkenv Ψ H Δ lps k idxNat n m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hn : LiveNatIn H idxNat n)
    (hQ : ∀ idx m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') :
    Γ "lk_tc_to_proj_idx" [i64] [i64] (idxNat, ()) m Q (fun _ _ _ _ => False) := by
  apply hEnv.hToProj; dsimp only [lkTcToProjIdxSpec]
  exact hQ _ m hm (liveNatIn_toProjIdx (lkLiveHeapInv_wf hm.to_liveHeapInv) hn)

/-- Extern 5 (`checkNatSize_ok`): compiled `lk_tc_check_nat_size` preserves `SfTcCicInvAt`. -/
theorem sf_checkNatSize_ok {Γ cfg env lkenv Ψ H Δ lps k nb m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' → Q r m') :
    Γ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.tc, nb, ()) m Q (fun _ _ _ _ => False) := by
  have hcell : ∃ R, (cell64 (cfg.tc + 112#64) cfg.natMax ⋆ R) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R, hR⟩ := hcell
  apply hEnv.hChkNat; refine ⟨cfg.natMax, R, hR, ?_⟩
  by_cases hlt : cfg.natMax.ult nb = true
  · rw [ite_eq_left hlt]
    exact sf_setErr_spec hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H' m' hle hm' =>
      hQ (0#32, ()) H' m' hle hm'
  · rw [ite_eq_right hlt]; exact hQ (1#32, ()) H m (LkHeapLe.refl H) hm

/-- Extern 6 (`checkLevel_ok`): compiled `lk_tc_check_level` verifies `lkLevelToVLevel`. -/
theorem sf_checkLevel_ok {Γ cfg env lkenv Ψ H Δ lps k u uE m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') :
    Γ "lk_tc_check_level" [i64, i64] [i32] (cfg.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hlpNe : dyn.lpP ≠ 0#64 := by
    cases lps with
    | nil => rw [hlp]; decide
    | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; exact hc.1
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
      dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
    cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R
  apply hEnv.hChkLvl
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  rw [ite_eq_right hlpNe]
  refine ⟨cfg.st, cfg.rt, cfg.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  refine ⟨H, uE, lps, regs, live, rm, addrs, Frest, hu, hlp, by dsimp only [Frest]; fperm hmem,
    fun undef regs' m1 _ hm1 h0 hne => ?_⟩
  have hm1Inv : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m1 :=
    ⟨R, regs', live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp,
      by dsimp only [Frest] at hm1; fperm hm1⟩
  dsimp only
  by_cases hu0 : undef = 0#64
  · rw [ite_eq_left hu0]
    exact hQ 1#32 H m1 (LkHeapLe.refl H) hm1Inv fun _ => lkLevelToVLevel_of_paramsIn (h0 hu0)
  · rw [ite_eq_right hu0]
    have hfail : ∀ c e1 e2 nm, LiveObjPtrOrNull H e1 → LiveObjPtrOrNull H e2 →
        LiveObjPtrOrNull H nm →
        lkCps lkTcSetErrSpec (cfg.tc, c, e1, e2, nm, ()) (fun () m2 => Q (0#32, ()) m2) m1 :=
      fun c e1 e2 nm h1 h2 h3 =>
        sf_setErr_spec (c := c) hm1Inv h1 h2 h3 fun H' m' hle hm' =>
          hQ 0#32 H' m' hle hm' fun h => absurd rfl h
    rcases hne hu0 with rfl | rfl | rfl | hlive
    · rw [ite_eq_left rfl]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · by_cases h2 : undef = 2#64
      · rw [ite_eq_left h2]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      · rw [ite_eq_right h2]; by_cases h4 : undef = 4#64
        · rw [ite_eq_left h4]
          exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        · rw [ite_eq_right h4]; by_cases h6 : undef = 6#64
          · rw [ite_eq_left h6]
            exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          · rw [ite_eq_right h6]
            exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) hlive

/-- Extern 7 (`isBoolTrue_sound`): compiled `lk_tc_is_bool_true` → `e' = vBoolCtor true`. -/
theorem sf_isBoolTrue_sound {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i32]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (r ≠ 0#32 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H) Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A → e' = vBoolCtor true) → Q (r, ()) m') :
    Γ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := lkLiveHeapInv_wf hinv
  apply hEnv.hBoolT; dsimp only [lkTcIsBoolTrueSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#32 m hm fun h => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
    cases nm with
    | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h => absurd rfl h
    | num _ _ =>
      rcases hnm with ⟨_, _, hnc, _, _⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      exact liveCtor_objTag hinv hnc (by decide)
        (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h => absurd rfl h)
    | str pre bs =>
      rcases hnm with ⟨pp, sp, hnc, hpre, hs⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      refine liveCtor_objTag hinv hnc (by decide) (by
        dsimp only; rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
        refine liveName_isStr1 hinv hpre (by decide) fun isB hB => ?_; dsimp only
        by_cases hb0 : isB = 0#32
        · rw [ite_eq_left hb0]; exact hQ 0#32 m hm fun h => absurd rfl h
        · rw [ite_eq_right hb0]; obtain ⟨pbs, rfl, hpm⟩ := hB hb0
          refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
          dsimp only
          refine liveStr_eqU64Le hinv hs (by decide) fun r hr =>
            hQ r m hm fun hr0 e' A ⟨eE', he', htr⟩ heT => ?_
          have heOrig : LiveExprIn H e (.const (.str (.str .anonymous pbs) bs) us) :=
            ⟨nmp, usp, hc, ⟨pp, sp, hnc, hpre, hs⟩, hus, hdb⟩
          have heq := liveExprIn_func hwfH he' heOrig
          subst heq; cases htr with
          | const _ =>
            have h1 := lkBytesMatchU64Le_bool hpm; have h2 := lkBytesMatchU64Le_true (hr hr0)
            have hnmEq : lkNameToVName (.str (.str .anonymous pbs) bs) = vNameBoolTrue := by
              rw [h1, h2]; rfl
            rw [hnmEq] at heT ⊢; rw [hMeta.bool_true_no_us heT]; rfl)

/-- Extern 8 (`isNatZero_sound`): compiled `lk_tc_is_nat_zero` → `e' = trNatLit 0`. -/
theorem sf_isNatZero_sound {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (r ≠ 0#32 → ∀ e', denVOf env lkenv lps (LiveExprIn H) Δ e e' → e' = trNatLit 0) →
      Q (r, ()) m') :
    Γ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := lkLiveHeapInv_wf hinv
  apply hEnv.hNatZ; dsimp only [lkTcIsNatZeroSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ h9 => ?_; dsimp only
  by_cases ht9 : t = 9#32
  · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9; rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := lp) (by simp) (by decide) rfl ?_
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      exact liveCtor_objTag hinv hlc (by decide)
        (by dsimp only; rw [ite_eq_right (by decide)]; exact hQ 0#32 m hm fun h => absurd rfl h)
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) (by
        dsimp only; rw [ite_eq_left rfl]
        refine liveCtor_ctorGet hinv hlc (i := 0) (v := np) (by simp) (by decide) rfl ?_; dsimp only
        refine hQ _ m hm fun hr0 e' ⟨eE', he', htr⟩ => ?_
        have hnp1 : np = 1#64 :=
          Classical.byContradiction fun h => by rw [ite_eq_right h] at hr0; exact hr0 rfl
        have hn0 : n = 0 := by
          have := liveNatIn_toProjIdx hwfH hn; rw [hnp1] at this; exact (this (by decide)).symm
        have heOrig : LiveExprIn H e (.lit (.natVal n)) := ⟨lp, hc, np, hlc, hn⟩
        have heq := liveExprIn_func hwfH he' heOrig; subst heq; subst hn0
        cases htr; rfl)
  · rw [ite_eq_right ht9]
    by_cases ht4 : t = 4#32
    · rw [ite_eq_left ht4]; obtain ⟨nm, us, rfl⟩ := h4 ht4
      rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
      refine liveName_isNatOp hinv hnm fun op h16 _ => ?_; dsimp only
      by_cases hop : op = 16#32
      · rw [ite_eq_left hop]; have hnmEq := h16 hop
        refine liveCtor_ctorGet hinv hc (i := 1) (v := usp) (by simp) (by decide) rfl ?_; dsimp only
        refine hQ _ m hm fun hr0 e' ⟨eE', he', htr⟩ => ?_
        have hsc : (usp &&& 1#64) ≠ 0#64 :=
          Classical.byContradiction fun h => by rw [ite_eq_right h] at hr0; exact hr0 rfl
        have husNil : us = [] := by
          cases us with
          | nil => rfl
          | cons _ _ =>
            rcases hus with ⟨_, _, huc, _, _⟩
            exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
        have heOrig : LiveExprIn H e (.const nm us) := ⟨nmp, usp, hc, hnm, hus, hdb⟩
        have heq := liveExprIn_func hwfH he' heOrig
        subst heq; subst hnmEq; subst husNil; cases htr with
        | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
      · rw [ite_eq_right hop]; exact hQ 0#32 m hm fun h => absurd rfl h
    · rw [ite_eq_right ht4]; exact hQ 0#32 m hm fun h => absurd rfl h

/-- Extern 9 (`isNatSucc_sound`): compiled live `lk_tc_is_nat_succ` → predecessor + `IsDefEq`. -/
theorem sf_isNatSucc_sound {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i64]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ p', denVOf env lkenv lps (LiveExprIn H') Δ r p' ∧
          env.HasType lps.length Δ.toVCtx p' (.const vNameNat []) ∧
          env.IsDefEq lps.length Δ.toVCtx e' (.app vNatSucc p') (.const vNameNat []) ∧
          env.HasType lps.length Δ.toVCtx vNatSucc
            (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') :
    Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfC := sf_inv_ctx_wf hm
  have hcl := hMeta.trEnv.env_wf.closed
  have hSuccTy : env.HasType lps.length Δ.toVCtx vNatSucc
      (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    hasType_lift_closed0 hcl hMeta.nat_succ_ty (by simp [VExpr.ClosedN])
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hm0 : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m :=
    ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  apply hEnv.hNatS
  refine ⟨cfg.st, cfg.rt, cfg.pool, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  refine liveExpr_objTag_ctor hinv he fun t _ _ _ h5 h9 => ?_; dsimp only
  by_cases ht9 : t = 9#32
  · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9; rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := lp) (by simp) (by decide) rfl ?_
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      exact liveCtor_objTag hinv hlc (by decide)
        (by dsimp only; rw [ite_eq_right (by decide)]
            exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h)
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) (by
        dsimp only; rw [ite_eq_left rfl]
        refine liveCtor_ctorGet hinv hlc (i := 0) (v := np) (by simp) (by decide) rfl ?_; dsimp only
        by_cases hv1 : np = 1#64
        · rw [ite_eq_left hv1]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
        · rw [ite_eq_right hv1]
          have hnPos : 0 < n := Classical.byContradiction fun h0 => by
            have hn0 : n = 0 := by omega
            subst hn0
            rcases hn with (hsc | ⟨_, _, _, _, _, _, _, _, hgt, _⟩) | ⟨_, _, _, _, hp, _⟩
            · exact hv1 hsc.2
            · omega
            · cases hp
          have h1Live : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
          refine ⟨H, n, 1, regs, live, cs.bufLive, rm, addrs, _, hn, h1Live,
            sfTcCaches_bufLive_ok hcs, by fperm hmem, fun pred H1 m1 hst1 hpred => ?_⟩
          obtain ⟨hle1, hm1⟩ := sfTcInv_mono_step hcs hfl hwf hnd hch hlp
            (fun _ hx => by fperm hx) hst1; dsimp only
          by_cases hp0 : pred = 0#64
          · rw [ite_eq_left hp0]
            exact sf_setErr_spec hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hle2 hm2 =>
              hQ 0#64 H2 m2 (hle1.trans hle2) hm2 fun h => absurd rfl h
          · rw [ite_eq_right hp0]
            rcases hm1 with ⟨R1, regs1, live1, rm1, addrs1, dyn1, cs1, hcs1, hfl1, hwf1, hnd1,
              hch1, hlp1, hmem1⟩
            refine ⟨H1, n - 1, regs1, live1, cs1.bufLive, rm1, addrs1, _, hpred hp0,
              sfTcCaches_bufLive_ok hcs1, by fperm hmem1, fun plit H2 m2 hst2 hplit => ?_⟩
            obtain ⟨hle2, hm2⟩ := sfTcInv_mono_step hcs1 hfl1 hwf1 hnd1 hch1 hlp1
              (fun _ hx => by fperm hx) hst2; dsimp only
            by_cases hpl0 : plit = 0#64
            · rw [ite_eq_left hpl0]
              exact sf_setErr_spec hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 hle3 hm3 =>
                hQ 0#64 H3 m3 ((hle1.trans hle2).trans hle3) hm3 fun h => absurd rfl h
            · rw [ite_eq_right hpl0]
              rcases hm2 with ⟨R2, regs2, live2, rm2, addrs2, dyn2, cs2, hcs2, hfl2, hwf2, hnd2,
                hch2, hlp2, hmem2⟩
              refine ⟨H2, .natVal (n - 1), regs2, live2, cs2.bufLive, rm2, addrs2, _, hplit hpl0,
                sfTcCaches_bufLive_ok hcs2, by fperm hmem2, fun pe H3 m3 hst3 hpe => ?_⟩
              obtain ⟨hle3, hm3⟩ := sfTcInv_mono_step hcs2 hfl2 hwf2 hnd2 hch2 hlp2
                (fun _ hx => by fperm hx) hst3; dsimp only
              by_cases hpe0 : pe = 0#64
              · rw [ite_eq_left hpe0]
                exact sf_setErr_spec hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun H4 m4 hle4 hm4 =>
                    hQ 0#64 H4 m4 (((hle1.trans hle2).trans hle3).trans hle4) hm4
                      fun h => absurd rfl h
              · rw [ite_eq_right hpe0]
                have hle03 := (hle1.trans hle2).trans hle3
                refine hQ pe H3 m3 hle03 hm3 fun _ e' A ⟨eE', he', htr⟩ _ => ?_
                have heOrig : LiveExprIn H e (.lit (.natVal n)) := ⟨lp, hc, np, hlc, hn⟩
                have heq := liveExprIn_func (lkLiveHeapInv_wf hm3.to_liveHeapInv) he'
                  (liveExprIn_mono hle03 heOrig); subst heq
                cases htr
                have hpT : env.HasType lps.length Δ.toVCtx (trNatLit (n - 1))
                    (.const vNameNat []) :=
                  hasType_lift_closed0 hcl (hMeta.nat_lit_ty (n - 1)) (by simp [VExpr.ClosedN])
                have heqN : trNatLit n = .app vNatSucc (trNatLit (n - 1)) := by
                  cases n with | zero => omega | succ k => rfl
                exact ⟨trNatLit (n - 1), ⟨.lit (.natVal (n - 1)), hpe hpe0, .lit⟩, hpT,
                  by dsimp only [trLit]; rw [heqN]; exact .appDF hSuccTy hpT, hSuccTy⟩)
  · rw [ite_eq_right ht9]
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]; obtain ⟨f, a, rfl⟩ := h5 ht5; rcases he with ⟨fp, ap, hc, hf, ha⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := fp) (by simp) (by decide) rfl ?_
      refine liveExpr_objTag_ctor hinv hf fun ft _ _ hf4 _ _ => ?_; dsimp only
      by_cases hft : ft = 4#32
      · rw [ite_eq_left hft]; obtain ⟨nm, us, rfl⟩ := hf4 hft
        rcases hf with ⟨nmp, usp, hfc, hnm, hus, hdb⟩
        refine liveCtor_ctorGet hinv hfc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
        refine liveName_isNatOp hinv hnm fun op _ h1 => ?_; dsimp only
        by_cases hop : op = 1#32
        · rw [ite_eq_left hop]; have hnmEq := h1 hop
          refine liveCtor_ctorGet hinv hfc (i := 1) (v := usp) (by simp) (by decide) rfl ?_
          dsimp only
          by_cases hsc : (usp &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hsc]
            have husNil : us = [] := by
              cases us with
              | nil => rfl
              | cons _ _ =>
                rcases hus with ⟨_, _, huc, _, _⟩
                exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
            refine liveCtor_ctorGet hinv hc (i := 1) (v := ap) (by simp) (by decide) rfl ?_
            dsimp only
            have haPtr : LiveObjPtrOrNull H ap := Or.inr (Or.inr (liveExpr_ptr_props ha).2.2)
            refine sfHeapCore_inc (by fperm hmem) haPtr fun m1 hm1 => ?_
            have hle1 := lkHeapLe_of_incAtN H ap 1
            have hm1Inv : SfTcCicInvAt cfg env lkenv Ψ (H.incAtN ap 1) Δ lps k m1 := by
              refine ⟨R, regs, live, rm, addrs, dyn, cs, sfTcCaches_wf_inc hcs, hfl, hwf, hnd,
                liveVLCtxChainWf_mono_on hle1 (heapClosed_true H) trivial hch,
                liveLpsIn_mono hle1 hlp, ?_⟩
              have h1' : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
                  (SfHeapCore cfg.rt regs live rm (H.incAtN ap 1) addrs ⋆
                   lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                     dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                     cfg.hooks cfg.natMax ⋆
                   cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                   cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
                   cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                   SfHooksMem cfg env lkenv Ψ ⋆ R)) m1 := by fperm hm1
              have h2' := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle1 (heapClosed_true H)
                (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1'
              fperm h2'
            refine hQ ap (H.incAtN ap 1) m1 hle1 hm1Inv fun _ e' A ⟨eE', he', htr⟩ heT => ?_
            have heOrig : LiveExprIn H e (.app (.const nm us) a) :=
              ⟨fp, ap, hc, ⟨nmp, usp, hfc, hnm, hus, hdb⟩, ha⟩
            have heq := liveExprIn_func (lkLiveHeapInv_wf hm1Inv.to_liveHeapInv) he'
              (liveExprIn_mono hle1 heOrig)
            subst heq; subst hnmEq; subst husNil
            cases htr with
            | app htrF htrA =>
              cases htrF with
              | const hl =>
                simp [lkLevelsToVLevels] at hl; subst hl
                obtain ⟨Dom, Cod, hfT, haT⟩ := hMeta.app_inv hwfC heT
                obtain ⟨_, hPiEq⟩ := hMeta.type_uniq hwfC hfT hSuccTy
                obtain ⟨_, hDomEq⟩ := hMeta.pi_dom_eq hwfC hPiEq
                have haNat : env.HasType lps.length Δ.toVCtx _ (.const vNameNat []) :=
                  .defeq hDomEq haT
                exact ⟨_, ⟨a, liveExprIn_mono hle1 ha, htrA⟩, haNat, .appDF hSuccTy haNat, hSuccTy⟩
          · rw [ite_eq_right hsc]
            exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
        · rw [ite_eq_right hop]
          exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
      · rw [ite_eq_right hft]
        exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
    · rw [ite_eq_right ht5]
      exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h

/-- Extern 10 (`isQuotInit_ok`): discharges `lk_env_is_quot_init` and `lk_sf_env_is_quot_init`. -/
theorem sf_isQuotInit_ok {Γ cfg env lkenv Ψ H Δ lps k m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hQ : ∀ qi m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') :
    Γ "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False) := by
  have hEL : ∃ F, (lkEnvLiveMem H cfg.envP lkenv ⋆ F) m := by
    rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, _, _, _, _, _, _, hmem⟩
    have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
        (SfHeapCore cfg.rt regs live rm H addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by fperm hmem
    exact ⟨_, sep_mono (fun _ h => h.1) h1⟩
  obtain ⟨F, hF⟩ := hEL
  exact ⟨hEnv.hQuot _ _ _ _ (lkEnvLiveMem_to_isQuotInit hF fun qi hqi => hQ qi m hm hqi),
         hEnv.hSfQuot _ _ _ _ (lkEnvLiveMem_to_sfIsQuotInit hF fun qi hqi => hQ qi m hm hqi)⟩

/-- Extern 11 (`isStrOfList_ok`): compiled `lk_is_str_oflist_app` preserves `SfTcCicInvAt`. -/
theorem sf_isStrOfList_ok {Γ cfg env lkenv Ψ H Δ lps k s sE m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (hs : LiveExprIn H s sE)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' → Q r m') :
    Γ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  apply hEnv.hStrOfList; dsimp only [lkIsStrOfListAppSpec]
  have hsP := liveExpr_ptr_props hs
  rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hsP.1 h0;
                        exact h1 (isTaggedScalar_false_and1 hsP.2.1))]
  refine liveExpr_objTag_ctor hinv hs fun t _ _ _ h5 _ => ?_; dsimp only
  by_cases ht5 : t ≠ 5#32
  · rw [ite_eq_left ht5]; exact hQ (0#32, ()) m hm
  · rw [ite_eq_right ht5]; obtain ⟨f, a, rfl⟩ := h5 (Decidable.of_not_not ht5)
    rcases hs with ⟨fp, _, hc, hf, _⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := fp) (by simp) (by decide) rfl ?_; dsimp only
    have hfP := liveExpr_ptr_props hf
    rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hfP.1 h0;
                          exact h1 (isTaggedScalar_false_and1 hfP.2.1))]
    refine liveExpr_objTag_ctor hinv hf fun ft _ _ hf4 _ _ => ?_; dsimp only
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]; exact hQ (0#32, ()) m hm
    · rw [ite_eq_right hft]; obtain ⟨nm, us, rfl⟩ := hf4 (Decidable.of_not_not hft)
      rcases hf with ⟨nmp, usp, hfc, hnm, _, _⟩
      refine liveCtor_ctorGet hinv hfc (i := 1) (v := usp) (by simp) (by decide) rfl ?_; dsimp only
      by_cases hus : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left hus]; exact hQ (0#32, ()) m hm
      · rw [ite_eq_right hus]
        refine liveCtor_ctorGet hinv hfc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
        dsimp only
        cases nm with
        | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm
        | num _ _ =>
          rcases hnm with ⟨_, _, hnc, _, _⟩
          rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
          exact liveCtor_objTag hinv hnc (by decide)
            (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm)
        | str pre bs =>
          rcases hnm with ⟨pp, sp, hnc, hpre, hstr⟩
          rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
          refine liveCtor_objTag hinv hnc (by decide) (by
            dsimp only; rw [ite_eq_right (by decide)]
            refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
            refine liveName_isStr1 hinv hpre (by decide) fun isS _ => ?_; dsimp only
            by_cases hs0' : isS = 0#32
            · rw [ite_eq_left hs0']; exact hQ (0#32, ()) m hm
            · rw [ite_eq_right hs0']
              refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
              dsimp only
              exact liveStr_eqU64Le hinv hstr (by decide) fun r _ => hQ (r, ()) m hm)

/-- Extern 12 (`strLitToCtor_sound`): `lk_str_lit_to_ctor` returns `IsDefEq` `String.ofList`. -/
theorem sf_strLitToCtor_sound {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (r ≠ 0#64 → ∀ e' A, denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        env.HasType lps.length Δ.toVCtx e' A →
        ∃ r', denVOf env lkenv lps (LiveExprIn H') Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (r, ()) m') :
    Γ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.rt, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  apply hEnv.hStrToCtor
  refine ⟨H, eE, regs, live, cs.bufLive, rm, addrs, _, he, sfTcCaches_bufLive_ok hcs, by fperm hmem,
    fun r H' m' hst hr => ?_⟩
  obtain ⟨hle, hm'⟩ := sfTcInv_mono_step hcs hfl hwf hnd hch hlp (fun _ hx => by fperm hx) hst
  refine hQ r H' m' hle hm' fun hr0 e' A ⟨eE', he', htr⟩ heT => ?_
  obtain ⟨bs, rfl, hliveR⟩ := hr hr0
  have heq := liveExprIn_func (lkLiveHeapInv_wf hm'.to_liveHeapInv) he' (liveExprIn_mono hle he)
  subst heq; cases htr
  exact ⟨trStrLit bs, ⟨lkStrLitToCtorPure bs, hliveR, trExprS_lkStrLitToCtorPure bs⟩, heT⟩

/-- Extern 13 (`litType_ok`): compiled live `lk_lit_type` proves `TcInferPost` (`Nat`/`String`). -/
theorem sf_litType_ok {Γ cfg env lkenv Ψ H Δ lps k lit l m} {Q : Post [i64]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (hl : LiveLitIn H lit l)
    (hQ : ∀ ty H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (ty ≠ 0#64 → TcInferPost env lkenv lps (LiveExprIn H') Δ (.lit l) ty) → Q (ty, ()) m') :
    Γ "lk_lit_type" [i64, i64] [i64] (cfg.rt, lit, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hcl := hMeta.trEnv.env_wf.closed
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hmemC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
      (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
         dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
       region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
       cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
    fperm hmem
  have hwf0 : SfHeapWf live H addrs := by
    obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hmemC; exact hC.1
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, l = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, l = .strVal sbs ∧ tag = 1#32)) →
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs0 : List RegionEntry) (live0 : AllocMap) (rm0 : LkRtMeta) (R0 : Mem 64 → Prop),
        (MultiHeapInv cfg.rt regs0 live0 ⋆ lkRtMetaMem cfg.rt rm0 ⋆ R0) m ∧
        (∀ m1, MultiMayOom regs0 total →
          (MultiHeapInv cfg.rt regs0 live0 ⋆ lkRtMetaMem cfg.rt rm0 ⋆ R0) m1 → Q (0#64, ()) m1) ∧
        (∀ s regs1 capS m2, SameRegionsGeom regs0 regs1 → s ≠ 0#64 → s.toNat % 16 = 0 →
          isTaggedScalar s = false → total ≤ capS → capS = allocCap total → 16 ≤ capS →
          capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live0 s = none →
          (MultiHeapInv cfg.rt regs1 (live0.insert s capS) ⋆
           lkRtMetaMem cfg.rt { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R0) m2 →
          lkCps SfNameMkStrLiveSpec (cfg.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps SfExprMkConstLiveSpec (cfg.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    have hmUnp : (MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
        (lkHeapObjsMem H addrs ⋆
         lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
         cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
      have hC := sep_mono (fun _ hc => hc.2) hmemC; fperm hC
    refine ⟨regs, live, rm, _, hmUnp, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 _ hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · have hm1C : (SfHeapCore cfg.rt regs live rm H addrs ⋆
          (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m1 :=
        sep_mono (fun _ hc => ⟨hwf0, hc⟩) (by fperm hm1)
      exact hQ 0#64 H m1 (LkHeapLe.refl H)
        ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, by fperm hm1C⟩
        fun h => absurd rfl h
    let bs := lkLitTypeBytes tag
    let strObj := lkFreshAsciiStrObj bs capS
    have hpayWf : strObj.pay.Wf strObj.hdr capS := by
      dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
      exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
    have hrcStr : strObj.hdr.rc ≠ 0#32 := by
      dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide
    obtain ⟨hHs, hleS, hm2Core⟩ := sfHeapCore_insert_fresh (_regs := regs) (_rm := rm)
      (o := strObj) hwf0 hsNe hsNs hsAl
      hrcStr hnone hpayWf (fun _ _ h => by cases h) rfl (fun _ _ _ _ _ h => by cases h)
      (by dsimp only [strObj, lkFreshAsciiStrObj]; fperm hm2)
    have hcsS := sfTcCaches_wf_insert_fresh (obj := strObj) hnone hHs rfl hcs
    have hm2Env : (SfHeapCore cfg.rt regs1 (live.insert s capS)
        { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        (H.insert s strObj) (s :: addrs) ⋆
        lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
          dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
        cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
        cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
        lkEnvLiveMemVer (H.insert s strObj) cfg.envP cfg.envVer lkenv ⋆
        SfHooksMem cfg env lkenv Ψ ⋆ R) m2 := by
      have h1 : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
          (SfHeapCore cfg.rt regs1 (live.insert s capS)
             { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
             (H.insert s strObj) (s :: addrs) ⋆
           lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
             dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
           cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           SfHooksMem cfg env lkenv Ψ ⋆ R)) m2 := by fperm hm2Core
      have h2 := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hleS (heapClosed_true H)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1
      fperm h2
    have hStrLive : LiveStrIn (H.insert s strObj) s bs :=
      ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
        Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
          by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
    have hchS := liveVLCtxChainWf_mono_on hleS (heapClosed_true H) trivial hch
    have hlpS := liveLpsIn_mono hleS hlp
    refine ⟨H.insert s strObj, .anonymous, bs, regs1, live.insert s capS,
      cs.bufLive, _, s :: addrs, _, rfl, hStrLive, sfTcCaches_bufLive_ok hcsS, by fperm hm2Env,
      fun nm H1 m3 hst1 hnm => ?_⟩
    obtain ⟨hle1, hm3⟩ := sfTcInv_mono_step hcsS hfl hwf hnd hchS hlpS
      (fun _ hx => by fperm hx) hst1; dsimp only
    by_cases hnm0 : nm = 0#64
    · rw [ite_eq_left hnm0]; exact hQ 0#64 H1 m3 (hleS.trans hle1) hm3 fun h => absurd rfl h
    · rw [ite_eq_right hnm0]
      rcases hm3 with ⟨R3, regs3, live3, rm3, addrs3, dyn3, cs3, hcs3, hfl3, hwf3, hnd3,
        hch3, hlp3, hmem3⟩
      refine ⟨H1, .str .anonymous bs, [], regs3, live3, cs3.bufLive, rm3, addrs3, _, hnm hnm0, rfl,
        sfTcCaches_bufLive_ok hcs3, by fperm hmem3, fun ty H2 m4 hst2 hty => ?_⟩
      obtain ⟨hle2, hm4⟩ := sfTcInv_mono_step hcs3 hfl3 hwf3 hnd3 hch3 hlp3
        (fun _ hx => by fperm hx) hst2
      refine hQ ty H2 m4 ((hleS.trans hle1).trans hle2) hm4 fun hty0 => ?_
      rcases hlt with ⟨n0, hlEq, rfl⟩ | ⟨bs0, hlEq, rfl⟩
      · obtain ⟨u, huT⟩ := hMeta.nat_type
        have hTy : env.HasType lps.length Δ.toVCtx (trNatLit n0) (.const vNameNat []) :=
          hasType_lift_closed0 hcl (hMeta.nat_lit_ty n0) (by simp [VExpr.ClosedN])
        have hSort : env.HasType lps.length Δ.toVCtx (.const vNameNat []) (.sort u) :=
          hasType_lift_closed0 hcl huT (by simp [VExpr.ClosedN])
        have hBsNat : lkLitTypeBytes 0#32 = "Nat".toUTF8.toList := by
          rw [byteArray_toList_eq_data_toList]; decide
        have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 0#32)) = vNameNat := by
          rw [hBsNat]; rfl
        have hTrC : TrExprS env lkenv lps Δ
            (.const (.str .anonymous (lkLitTypeBytes 0#32)) []) (.const vNameNat []) := by
          rw [← hNmEq]; exact .const rfl
        rw [hlEq]
        refine ⟨.const (.str .anonymous (lkLitTypeBytes 0#32)) [], trNatLit n0, .const vNameNat [],
          u, hty hty0, .lit hTrC hTy, .lit, hTrC, hTy, hSort⟩
      · obtain ⟨u, huT⟩ := hMeta.str_type
        have hTy : env.HasType lps.length Δ.toVCtx (trStrLit bs0) (.const vNameString []) :=
          hasType_lift_closed0 hcl (hMeta.str_lit_ty bs0) (by simp [VExpr.ClosedN])
        have hSort : env.HasType lps.length Δ.toVCtx (.const vNameString []) (.sort u) :=
          hasType_lift_closed0 hcl huT (by simp [VExpr.ClosedN])
        have hBsStr : lkLitTypeBytes 1#32 = "String".toUTF8.toList := by
          rw [byteArray_toList_eq_data_toList]; decide
        have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 1#32)) = vNameString := by
          rw [hBsStr]; rfl
        have hTrC : TrExprS env lkenv lps Δ
            (.const (.str .anonymous (lkLitTypeBytes 1#32)) []) (.const vNameString []) := by
          rw [← hNmEq]; exact .const rfl
        rw [hlEq]
        refine ⟨.const (.str .anonymous (lkLitTypeBytes 1#32)) [], trStrLit bs0,
          .const vNameString [], u, hty hty0, .lit hTrC hTy, .lit, hTrC, hTy, hSort⟩
  apply hEnv.hLitTy; dsimp only [lkLitTypeLiveSpec]
  cases l with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 0#32 (Or.inl ⟨n, rfl, rfl⟩))
  | strVal sbs =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 1#32 (Or.inr ⟨sbs, rfl, rfl⟩))

/-! ## 4. LocalCtx Extern Discharges (Externs 19–21) -/

private theorem liveVLCtxChainWf_decl_type_ctor {rt : BitVec 64} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {head : BitVec 64} {es : List (Option LkName × VLocalDecl)} {nodes : List LkLctxNode},
      LiveVLCtxChainWf env lkenv lps H head es → lkLctxChainAt (LiveNatIn H) m nodes head →
      ∀ id d, lkLctxChainLookup id.hash id nodes = d → d ≠ 0#64 →
        ∃ (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8) (hi : 3 < objs.length),
          LkTwoZoneCtor H LkPersistMap.empty d tag objs sc ∧
          (∃ R, (cell64 (d + 32#64) (objs[3]'hi) ⋆ R) m) := by
  intro head es nodes hch hAt
  induction es generalizing head nodes with
  | nil =>
    intro id d hlu hne
    cases nodes with
    | nil => simp [lkLctxChainLookup] at hlu; exact absurd hlu.symm hne
    | cons _ _ =>
      dsimp only [lkLctxChainAt] at hAt; rw [hch] at hAt
      exact absurd hAt.2.1 (by decide)
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
        hc, hdc, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl] at hmNode
      cases nodes with
      | nil =>
        dsimp only [lkLctxChainAt] at hAt
        rcases hAt with h0 | hsc
        · exact absurd h0 hc.1
        · rw [hc.2.1] at hsc; cases hsc
      | cons nd tl =>
        rcases hAt with ⟨_, _, _, ⟨R2, hR2⟩, _, _, nxt, R4, hR4, htl⟩
        have hdpEq : nd.declPtr = dp :=
          Option.some.inj ((loadVal_cell64 hR2).symm.trans (loadVal_cell64 (by fperm hmNode)))
        have hnpEq : nxt = np :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmNode)))
        intro id d hlu hne; dsimp only [lkLctxChainLookup] at hlu
        by_cases hhit : nd.hashVal = id.hash
        · rw [ite_eq_left hhit] at hlu
          by_cases hnm : (nd.fvarName == id) = true
          · rw [ite_eq_left hnm] at hlu; subst hlu; subst hdpEq
            obtain ⟨R, hcell⟩ := liveCtor_field_cell64 hinv hdc (i := 3) (by simp)
            exact ⟨0, [idxp, fidp, unp, typ], [bi.toU8.toNat.toUInt8], by simp, hdc, ⟨R, hcell⟩⟩
          · rw [ite_eq_right hnm] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
        · rw [ite_eq_right hhit] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
        hc, hdc, _, _, _, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl] at hmNode
      cases nodes with
      | nil =>
        dsimp only [lkLctxChainAt] at hAt
        rcases hAt with h0 | hsc
        · exact absurd h0 hc.1
        · rw [hc.2.1] at hsc; cases hsc
      | cons nd tl =>
        rcases hAt with ⟨_, _, _, ⟨R2, hR2⟩, _, _, nxt, R4, hR4, htl⟩
        have hdpEq : nd.declPtr = dp :=
          Option.some.inj ((loadVal_cell64 hR2).symm.trans (loadVal_cell64 (by fperm hmNode)))
        have hnpEq : nxt = np :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmNode)))
        intro id d hlu hne; dsimp only [lkLctxChainLookup] at hlu
        by_cases hhit : nd.hashVal = id.hash
        · rw [ite_eq_left hhit] at hlu
          by_cases hnm : (nd.fvarName == id) = true
          · rw [ite_eq_left hnm] at hlu; subst hlu; subst hdpEq
            obtain ⟨R, hcell⟩ := liveCtor_field_cell64 hinv hdc (i := 3) (by simp)
            exact ⟨1, [idxp, fidp, unp, typ, valp], [], by simp, hdc, ⟨R, hcell⟩⟩
          · rw [ite_eq_right hnm] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
        · rw [ite_eq_right hhit] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne

private theorem sf_lctxFindDeclFvar_spec {cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i64]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ d,
      (d ≠ 0#64 → ∃ (id : LkName) (hdr : LeanObjHdr) (typ : BitVec 64) (tyE : LkExpr)
        (e' ty' : VExpr) (u : VLevel),
        eE = .fvar id ∧ isTaggedScalar d = false ∧ (∃ R, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m) ∧
        (∃ R, (cell64 (d + 32#64) typ ⋆ R) m) ∧
        (∃ tag objs sc, ∃ hi : 3 < objs.length, LkTwoZoneCtor H LkPersistMap.empty d tag objs sc ∧
          objs[3]'hi = typ) ∧
        LiveExprIn H typ tyE ∧ tyE.structLooseBVarRange = 0 ∧
        vLCtxLookupFVar Δ.entries id = some e' ∧
        TrExprS env lkenv lps Δ tyE ty' ∧ env.HasType lps.length Δ.toVCtx e' ty' ∧
        env.HasType lps.length Δ.toVCtx ty' (.sort u) ∧
        (hdr.tag = 1#8 → ∃ (valp : BitVec 64) (valE : LkExpr),
          (∃ R, (cell64 (d + 40#64) valp ⋆ R) m) ∧ LiveExprIn H valp valE ∧
          valE.structLooseBVarRange = 0 ∧ TrExprS env lkenv lps Δ valE e')) →
      Q (d, ()) m) :
    lkLctxFindDeclFvarSpec (cfg.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := lkLiveHeapInv_wf hinv
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hmpz : LkHeapMpzBounded H := by
    have hmemC : (SfHeapCore cfg.rt regs live rm H addrs ⋆
        (lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
           dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
         cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
         region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
         cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
         lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆ SfHooksMem cfg env lkenv Ψ ⋆ R)) m := by
      fperm hmem
    obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hmemC; exact hC.1.2.2.1
  have heP := liveExpr_ptr_props he
  dsimp only [lkLctxFindDeclFvarSpec]
  by_cases hlc0 : cfg.tc + 8#64 = 0#64
  · rw [ite_eq_left (Or.inl hlc0)]; exact hQ 0#64 fun h => absurd rfl h
  · have hnotBad : ¬ (cfg.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := by
      intro h; rcases h with h0 | h1 | h2
      · exact hlc0 h0
      · exact heP.1 h1
      · rw [heP.2.1] at h2; cases h2
    rw [ite_eq_right hnotBad]
    cases eE with
    | fvar id =>
      rcases he with ⟨fidp, hc, hfid⟩
      obtain ⟨hdr, F, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
      have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
      refine ⟨hdr, _, by fperm hmE, ?_⟩
      rw [ite_eq_right (by rw [htag1]; decide)]
      obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
      refine ⟨fidp, F1, hfidCell, ?_⟩
      have hfidNe : fidp ≠ 0#64 := by
        cases id with
        | anonymous => rw [hfid]; decide
        | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
        | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
      dsimp only [lkLctxFindDeclSpec]
      rw [ite_eq_right (fun h => h.elim hlc0 hfidNe)]
      obtain ⟨nodes, hchainAt, _, hsem⟩ :=
        liveVLCtxChainWf_to_chainAt hinv hMeta.trEnv.env_wf.closed hwf hnd hch
      have hlcMem : ∃ Rctx,
          (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rctx, hRctx⟩ := hlcMem
      refine ⟨LiveNatIn H, id, dyn.head, dyn.numIdx, cfg.pool, nodes, Rctx,
        lkNatPairCompat_of_liveHeapInv hinv hmpz, lkNameMemAt_det_of_wf hwfH,
        liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
      refine hQ (lkLctxChainLookup id.hash id nodes) fun hne => ?_
      obtain ⟨dhdr, typ, tyE, e', ty', u, hdNs, hdHdr, ⟨Rt0, hdTyp⟩, htyLive, htyBvr, hlu, htyTr,
        heT, htySort, hlet⟩ := hsem id _ rfl hne
      obtain ⟨dtag, dobjs, dsc, dhi, hdc, ⟨Rt1, hdTyp1⟩⟩ :=
        liveVLCtxChainWf_decl_type_ctor hinv hch hchainAt id _ rfl hne
      have htypEq : dobjs[3]'dhi = typ :=
        Option.some.inj ((loadVal_cell64 hdTyp1).symm.trans (loadVal_cell64 hdTyp))
      exact ⟨id, dhdr, typ, tyE, e', ty', u, rfl, hdNs, hdHdr, ⟨Rt0, hdTyp⟩,
        ⟨dtag, dobjs, dsc, dhi, hdc, htypEq⟩, htyLive, htyBvr, hlu, htyTr, heT, htySort, hlet⟩
    | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      have hct : ∃ tag objs sc, tag ≠ 1 ∧ LkTwoZoneCtor H LkPersistMap.empty e tag objs sc := by
        first
        | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
        | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
        | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
        | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      obtain ⟨tag, objs, sc, ht1, hc⟩ := hct
      obtain ⟨hdr, F, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
      have hne1 : hdr.tag ≠ 1#8 := fun h => ht1 (by rw [← htag, h]; rfl)
      exact ⟨hdr, _, by fperm hmE, by rw [ite_eq_left hne1]; exact hQ 0#64 fun h => absurd rfl h⟩

/-- Extern 19 (`isLetFvar_ok`): compiled `lk_lctx_is_let_fvar` preserves `SfTcCicInvAt`. -/
theorem sf_isLetFvar_ok {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i32]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' → Q r m') :
    Γ "lk_lctx_is_let_fvar" [i64, i64] [i32] (cfg.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hEnv.hIsLet; dsimp only [lkLctxIsLetFvarSpec]
  refine sf_lctxFindDeclFvar_spec hMeta hm he fun d hd => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]; exact hQ (0#32, ()) m hm
  · rw [ite_eq_right hd0]
    obtain ⟨_, hdr, _, _, _, _, _, _, hdNs, ⟨Rh, hmH⟩, _⟩ := hd hd0
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
    exact ⟨hdr, Rh, hmH, hQ _ m hm⟩

/-- Extern 20 (`lctxFindDeclFvar_ok`): compiled `lk_lctx_find_decl_fvar` + `lk_ctor_get(d, 3)`
proves `TcInferPost` via `TcCheckRule.fvar`. -/
theorem sf_lctxFindDeclFvar_ok {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i64]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ d m', SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m' →
      (d ≠ 0#64 → ∀ id, LiveExprIn H e (.fvar id) →
        ∀ H1 k1 m1 (Q1 : Post [i64]), H ⊆_heap H1 → SfTcCicInvAt cfg env lkenv Ψ H1 Δ lps k1 m1 →
          (∀ ty m2, SfTcCicInvAt cfg env lkenv Ψ H1 Δ lps k1 m2 →
            TcInferPost env lkenv lps (LiveExprIn H1) Δ (.fvar id) ty → Q1 (ty, ()) m2) →
          Γ "lk_ctor_get" [i64, i32] [i64] (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') :
    Γ "lk_lctx_find_decl_fvar" [i64, i64] [i64] (cfg.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH := lkLiveHeapInv_wf hm.to_liveHeapInv
  apply hEnv.hFindFvar
  refine sf_lctxFindDeclFvar_spec hMeta hm he fun d hd => hQ d m hm fun hd0 id hfv H1 k1 m1 Q1
      hle1 hm1 hQ1 => ?_
  obtain ⟨id', _, typ, tyE, e', ty', u, rfl, _, _, _, ⟨dtag, dobjs, dsc, dhi, hdc, htypEq⟩,
    htyLive, _, hlu, htyTr, heT, htySort, _⟩ := hd hd0
  have hidEq : id' = id := by have := liveExprIn_func hwfH he hfv; injection this
  subst hidEq
  have hdc1 := lkTwoZoneCtor_mono hle1.to_lkHeapMono hdc
  exact hEnv.hCtorGet _ _ _ _ (liveCtor_ctorGet hm1.to_liveHeapInv hdc1 (i := 3) (v := typ)
    dhi (by decide) htypEq (hQ1 typ m1 hm1
      ⟨tyE, e', ty', u, liveExprIn_mono hle1 htyLive, .fvar hlu htyTr heT, .fvar hlu, htyTr,
        heT, htySort⟩))

/-- Extern 21 (`lctxWhnfFvar_ok`): compiled `lk_lctx_whnf_fvar` unfolds let-bound fvars. -/
theorem sf_lctxWhnfFvar_ok {Γ cfg env lkenv Ψ H Δ lps k e eE m} {Q : Post [i64]}
    (hMeta : SfTcCicEnvMeta env lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ v H' m', H ⊆_heap H' → SfTcCicInvAt cfg env lkenv Ψ H' Δ lps k m' →
      (v ≠ 0#64 → ∀ e', denVOf env lkenv lps (LiveExprIn H') Δ e e' →
        denVOf env lkenv lps (LiveExprIn H') Δ v e') → Q (v, ()) m') :
    Γ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  have hm0 : SfTcCicInvAt cfg env lkenv Ψ H Δ lps k m :=
    ⟨R, regs, live, rm, addrs, dyn, cs, hcs, hfl, hwf, hnd, hch, hlp, hmem⟩
  apply hEnv.hWhnfFvar; dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec]
  refine sf_lctxFindDeclFvar_spec hMeta hm0 he fun d hd => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
  · rw [ite_eq_right hd0]
    obtain ⟨id, hdr, _, _, e', _, _, rfl, hdNs, ⟨Rh, hmH⟩, _, _, _, _, hlu, _, _, _, hlet⟩ := hd hd0
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
    refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht1 : hdr.tag.setWidth 32 ≠ 1#32
    · rw [ite_eq_left ht1]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
    · rw [ite_eq_right ht1]
      have htag1 : hdr.tag = 1#8 := by
        have h := Decidable.of_not_not ht1
        have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32)] at htn
        exact BitVec.eq_of_toNat_eq htn
      obtain ⟨valp, valE, ⟨Rv, hmV⟩, hvalLive, _, hvalTr⟩ := hlet htag1
      have hoff : d + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) = d + 40#64 := by
        rw [BitVec.add_assoc]; rfl
      refine ⟨valp, Rv, by rw [hoff]; exact hmV, ?_⟩; dsimp only
      by_cases hv0 : valp = 0#64
      · rw [ite_eq_left hv0]; exact hQ 0#64 H m (LkHeapLe.refl H) hm0 fun h => absurd rfl h
      · rw [ite_eq_right hv0]
        have hvPtr : LiveObjPtrOrNull H valp := Or.inr (Or.inr (liveExpr_ptr_props hvalLive).2.2)
        refine sfHeapCore_inc (by fperm hmem) hvPtr fun m1 hm1 => ?_
        have hle1 := lkHeapLe_of_incAtN H valp 1
        have hm1Inv : SfTcCicInvAt cfg env lkenv Ψ (H.incAtN valp 1) Δ lps k m1 := by
          refine ⟨R, regs, live, rm, addrs, dyn, cs, sfTcCaches_wf_inc hcs, hfl, hwf, hnd,
            liveVLCtxChainWf_mono_on hle1 (heapClosed_true H) trivial hch,
            liveLpsIn_mono hle1 hlp, ?_⟩
          have h1' : (lkEnvLiveMemVer H cfg.envP cfg.envVer lkenv ⋆
              (SfHeapCore cfg.rt regs live rm (H.incAtN valp 1) addrs ⋆
               lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                 dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                 cfg.hooks cfg.natMax ⋆
               cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
               cell64 (cfg.st + 16#64) cfg.envP ⋆ region (cfg.st + 24#64) 16 ⋆ cs.mem cfg.st ⋆
               cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
               SfHooksMem cfg env lkenv Ψ ⋆ R)) m1 := by fperm hm1
          have h2' := sep_mono (fun _ hx => lkEnvLiveMemVer_mono_on hle1 (heapClosed_true H)
            (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hx) h1'
          fperm h2'
        refine hQ valp (H.incAtN valp 1) m1 hle1 hm1Inv fun _ e'' ⟨eE', he', htr'⟩ => ?_
        have heq := liveExprIn_func (lkLiveHeapInv_wf hm1Inv.to_liveHeapInv) he'
          (liveExprIn_mono hle1 he); subst heq
        cases htr' with
        | fvar hlu' =>
          dsimp only [VLCtx.lookupFVar] at hlu'; rw [hlu] at hlu'; cases hlu'
          exact ⟨valE, liveExprIn_mono hle1 hvalLive, hvalTr⟩


end

/-! ## 5.  Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfLevelCheckStructuralSpec
#assert_std3 SfMonoStep
#assert_std3 SfStrLitToCtorSpec
#assert_std3 SfInstLParamsLiveSpec
#assert_std3 SfNatSubLiveSpec
#assert_std3 SfLitMkNatLiveSpec
#assert_std3 SfExprMkLitLiveSpec
#assert_std3 SfNameMkStrLiveSpec
#assert_std3 SfExprMkConstLiveSpec
#assert_std3 SfExprMkAppLiveSpec
#assert_std3 SfUnfoldCoreSpec
#assert_std3 SfUnfoldDefSpec
#assert_std3 SfLowerCalleeEnv
#assert_std3 isTaggedScalar_false_and1
#assert_std3 liveObjPtrOrNull_mono
#assert_std3 liveExpr_ptr_props
#assert_std3 sfTcCaches_bufLive_ok
#assert_std3 sfTcCaches_wf_of_bufLive
#assert_std3 sfTcInv_mono_step
#assert_std3 liveCtor_objTag
#assert_std3 liveCtor_ctorGet
#assert_std3 liveExpr_objTag_ctor
#assert_std3 liveExpr_appSpine_nonApp
#assert_std3 liveExpr_appSpine
#assert_std3 sf_setErr_spec
#assert_std3 sf_setErr_ok
#assert_std3 sf_syncEnv_spec
#assert_std3 sf_syncEnv_ok
#assert_std3 sf_isEagerReduce_ok
#assert_std3 sf_toProjIdx_ok
#assert_std3 sf_checkNatSize_ok
#assert_std3 sf_checkLevel_ok
#assert_std3 sf_isBoolTrue_sound
#assert_std3 sf_isNatZero_sound
#assert_std3 sf_isNatSucc_sound
#assert_std3 sf_isQuotInit_ok
#assert_std3 sf_isStrOfList_ok
#assert_std3 sf_strLitToCtor_sound
#assert_std3 sf_litType_ok
#assert_std3 sf_isLetFvar_ok
#assert_std3 sf_lctxFindDeclFvar_ok
#assert_std3 sf_lctxWhnfFvar_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
