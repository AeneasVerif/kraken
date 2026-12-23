/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Bound Base & Unconditional `#153` Closure (`SingleFile/UnivMpzBoundLeBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) foundation closing the final
`1/153` edge case (`limbLenNat = lkMaxMpzLimbs` in `TcMsExprOps.reduceNatBinop_checked_ok`) with
**ZERO** edits to any C0 source file or existing `.lean` module:

1. **Reachable-Strict / Global-Inclusive Heap Split (`LkHeapMpzBoundWfOnReach`, `LkHeapStrictSub`,
   `SfTcMemSafeInvAtMemReach`):**
   Exposes a `TwoZoneEdge`-closed exact subheap `H ⊆ H_real` covering every live/reachable node
   from `rcSupp R_tot` with strict `LkHeapMpzBoundWf H` (`limbs.length < lkMaxMpzLimbs`), while
   the physical `LkTwoZoneExtInv` heap `H_real` carries inductive `LkHeapMpzBoundLe H_real`
   (`limbs.length ≤ lkMaxMpzLimbs`). Unreachable sticky-frozen `lkMaxMpzLimbs`-limb MPZs from
   `del_stack` OOM stay harmlessly inside `H_real \ H`!
2. **Core Combinators (`lkNatPairCompat_of_liveHeapInv_sub`, `sfTcMemSafeInvAtMem_to_reach`,
   `msReach_repack_le`, `msReach_algLe_sameR`, `msReach_algLe_add1`, `msReach_algLe_consume`):**
   - `sfTcMemSafeInvAtMem_to_reach`: 0-cost entry from `#80` / `#91` strict `SfTcMemSafeInvAtMem`.
   - `lkNatPairCompat_of_liveHeapInv_sub`: direct `LkNatPairCompat (LiveNatIn H) m` for every
     read-only `Name`/`Lit`/`Expr`/`LocalCtx`/`Env` comparator in `sfTcMemSafeCompiledEnv`.
3. **100% Unconditional `#153` (`msReach_reduceNatBinop_checked_all_ok`):**
   Discharges `TcMsExprOps.reduceNatBinop_checked_ok` over `SfTcMemSafeInvAtMemReach` for **ALL**
   `n1, n2 : Nat` — BOTH `limbLenNat ≠ lkMaxMpzLimbs` AND `limbLenNat = lkMaxMpzLimbs` (handling
   BOTH Path A `lk_expr_mk_lit` OOM AND Path B post-check `cDec rt r` `del_stack` OOM)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv)
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
  (limbLenNat_eq_of_nonzero_last lkNatSizeInBytes)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
  (EnvSub cGet cCall cCall1 mRd32 cDec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf LkHeapExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc (LkHeapExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1 (LkNatMemLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3c
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeBase leaked arch imports: {arch.toList}"

private theorem lkHeapObjsMem_split_sub {H H_real : LkHeapMap}
    (hsub : ∀ p o, H p = some o → H_real p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (lkHeapObjsMem H_real addrs ⋆ F) m →
      (lkHeapObjsMem H (addrs.filter fun p => (H p).isSome) ⋆
        (lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F)) m
  | [], F, m, hm => by
    simp only [List.filter_nil, lkHeapObjsMem] at hm ⊢
    rw [emp_sep] at hm ⊢; rw [emp_sep]; exact hm
  | p :: ps, F, m, hm => by
    cases hRp : H_real p with
    | none =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h1
      exact False.elim hF
    | some oR =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      have hm1 : (lkHeapObjsMem H_real ps ⋆ (oR.atPtr p ⋆ F)) m := by fperm hm
      have ih := lkHeapObjsMem_split_sub hsub ps (oR.atPtr p ⋆ F) m hm1
      cases hHp : H p with
      | none =>
        simp only [List.filter_cons, hHp, Option.isSome_none, Option.isNone_none,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        rw [hRp]; fperm ih
      | some o =>
        have hEq : o = oR := by
          have h1 := hsub p o hHp; rw [hRp] at h1; exact (Option.some.inj h1).symm
        subst hEq
        simp only [List.filter_cons, hHp, Option.isSome_some, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        fperm ih

public section

/-! ## 1. Reachable-Strict / Global-Inclusive MPZ Invariant (`SfTcMemSafeInvAtMemReach`) -/

/-- Reachable-only strict MPZ limb bound `< lkMaxMpzLimbs` combined with global inclusive
`LkHeapMpzBoundLe H` (`≤ lkMaxMpzLimbs`). Unreachable stuck-frozen MPZs from `del_stack` OOM are
allowed to carry `limbs.length = lkMaxMpzLimbs` without breaking any live/reachable object! -/
@[expose] def LkHeapMpzBoundWfOnReach (H : LkHeapMap) (roots : BitVec 64 → Prop) : Prop :=
  LkHeapMpzBoundLe H ∧
  ∀ p o mpA mpS mpD limbs lcap,
    HeapReach H roots p → H p = some o → o.pay = .mpz mpA mpS mpD limbs lcap →
    limbs.length < lkMaxMpzLimbs

/-- Exact `TwoZoneEdge`-closed strict-MPZ subheap `H` of physical heap `H_real` covering every node
reachable from `roots`: every object in `H` agrees identically with `H_real` and satisfies
`LkHeapMpzBoundWf H` (`< lkMaxMpzLimbs`). -/
@[expose] def LkHeapStrictSub (H H_real : LkHeapMap) (roots : BitVec 64 → Prop) : Prop :=
  (∀ p o, H p = some o → H_real p = some o) ∧
  LkHeapMpzBoundWf H ∧
  (∀ q o, H q = some o → ∀ c, TwoZoneEdge H_real LkPersistMap.empty q c →
    ∀ oc, H_real c = some oc → H c = some oc) ∧
  (∀ p o, HeapReach H_real roots p → H_real p = some o → H p = some o)

/-- Inclusive-MPZ level heap invariant (mirroring `LkAlgLevelHeapInv` with `LkHeapMpzBoundLe`). -/
@[expose] def LkAlgLevelHeapInvLe (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapMpzWf H ∧ LkHeapMpzBoundLe H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  LkRcInv H R ∧ (∀ p, rcSupp R p → LkLiveObjAtH H p)

/-- Canonical restriction of `H_real` to `HeapReach H_real roots`. -/
@[expose] noncomputable def lkHeapReachPart (H_real : LkHeapMap) (roots : BitVec 64 → Prop) :
    LkHeapMap := by
  classical
  exact fun p => if HeapReach H_real roots p then H_real p else none

/-- Monotone extension preserving all prior strict-subheap entries `H` alongside newly reachable
nodes in `H_real'`. -/
@[expose] noncomputable def lkHeapUnionReach (H H_real' : LkHeapMap) (roots' : BitVec 64 → Prop) :
    LkHeapMap := by
  classical
  exact fun p => if (H p).isSome ∨ HeapReach H_real' roots' p then H_real' p else none

/-- Fixed-footprint TC + State header cells (independent of cache buffers and env memory). -/
@[expose] def msTcFixedMem (cfg : SfTcMemSafeCfg) (dyn : SfTcDyn)
    (ngPfx ngIdx : BitVec 64) : Mem 64 → Prop :=
  lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool
    cfg.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
    dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
  cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
  cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
  cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer)

/-- Non-heap TC + State + Caches + Env memory footprint (without hooks or outer frame `F`). -/
@[expose] def msTcEnvMem (cfg : SfTcMemSafeCfg) (H : LkHeapMap)
    (dyn : SfTcDyn) (cs : SfTcCaches) (ngPfx ngIdx : BitVec 64) : Mem 64 → Prop :=
  msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
  lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv

/-- Raw-allocation framing inside fixed TC/State headers or pinned env memory `mEnv`
(`tcRaw`, `stRaw`, `envRaw`, `envData.es`). -/
@[expose] def RawBaseFramedIn (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (mEnv : Mem 64) : Prop :=
  ∀ q c, rawBase q = some c →
    (∀ dyn ngPfx ngIdx m0, msTcFixedMem cfg dyn ngPfx ngIdx m0 → q ∈ m0) ∨ q ∈ mEnv

/-- Default hooks external-resource invariant recovering the legacy `SfMemSafeHooksMem` model
(`R_ext = 0`, `A_ext = ∅`, `SfMemSafeHooksMem cfg Ψ m`). -/
@[expose] def sfDefaultHooksExtInv (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
  fun _ R A m => R = (fun _ => 0) ∧ A = AllocMap.empty ∧ SfMemSafeHooksMem cfg Ψ m

/-- `lkEnvLiveMemVerCov` paired with caller's `cfg.envMemPin` & `cfg.heapEnvPin` predicates. -/
@[expose] def SfEnvCovPinned (cfg : SfTcMemSafeCfg) (H_real : LkHeapMap) (mEnv : Mem 64) : Prop :=
  lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv mEnv ∧
  cfg.envMemPin mEnv ∧ cfg.heapEnvPin H_real

theorem sfEnvCovPinned_mono_on {cfg : SfTcMemSafeCfg} {H H' : LkHeapMap} {mEnv : Mem 64}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ p, rcSupp cfg.R_env p → LkLiveObjAtH H p)
    (hle : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H')
    (h : SfEnvCovPinned cfg H mEnv) : SfEnvCovPinned cfg H' mEnv :=
  ⟨lkEnvLiveMemVerCov_mono_on hnd hR hle h.1, h.2.1, cfg.heapEnvPin_mono hle h.2.2⟩

/-- **Parametric Reachable-Strict / Global-Inclusive Memory-Safety Invariant
(`SfTcMemSafeInvAtMemReachEx`):**
extends `SfTcMemSafeInvAtMemReach` with:
- `(rawBase : AllocMap)`: fixed caller raw allocations living inside `msTcFixedMem`/`mEnv`
  (`tcRaw`, `stRaw`, `envRaw`, `envData.es`), and
- `(extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)`: caller's framed
  external resource owning `R_ext` (extra live roots), `A_ext` (extra raw buffers), and `mExt`
  (e.g. pinned `lkAccelHooksMem ⋆ SfV2AccelCtxInv ⋆ F_outer` or `LkV2IndState`)! -/
@[expose] def SfTcMemSafeInvAtMemReachEx (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
    let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
    extInv H_real R_ext A_ext mExt ∧
    SfEnvCovPinned cfg H_real mEnv ∧
    RawBaseFramedIn cfg rawBase mEnv ∧
    LkHeapStrictSub H H_real (rcSupp R_tot) ∧
    (∀ p, rawBase p = none ∨ A_ext p = none) ∧
    (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_base p = none ∨ A p = none) ∧
    LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
    (∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e) ∧
    LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
    (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
    LkRcInv H_real R_tot ∧
    (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
    SfMemSafeCachesWf H_real R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
    LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
    lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
    (dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP))) ∧
    LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
     (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m

/-- **Reachable-Strict / Global-Inclusive Memory-Safety Invariant (`SfTcMemSafeInvAtMemReach`):**
100% backwards-compatible instantiation of `SfTcMemSafeInvAtMemReachEx` at `rawBase = ∅` and
`extInv = sfDefaultHooksExtInv cfg Ψ`! -/
@[expose] def SfTcMemSafeInvAtMemReach (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  SfTcMemSafeInvAtMemReachEx cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ) H R A F d k m

/-! ## 2. Exact Subheap Algebra, `LkNatPairCompat`, & Entry Bridge -/

theorem lkHeapStrictSub_refl {H : LkHeapMap} {roots : BitVec 64 → Prop}
    (hmpzB : LkHeapMpzBoundWf H) : LkHeapStrictSub H H roots :=
  ⟨fun _ _ h => h, hmpzB, fun _ _ _ _ _ _ h => h, fun _ _ _ h => h⟩

theorem lkHeapStrictSub_le {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (h : LkHeapStrictSub H H_real roots) : H ⊆_heap H_real :=
  fun p o _ hp => ⟨o, h.1 p o hp, rfl, rfl, rfl, rfl⟩

theorem lkHeapStrictSub_wf {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (h : LkHeapStrictSub H H_real roots) (hwf : LkHeapWf H_real) : LkHeapWf H :=
  fun p o hp => hwf p o (h.1 p o hp)

theorem lkHeapStrictSub_to_mpzOnReach {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (h : LkHeapStrictSub H H_real roots) (hle : LkHeapMpzBoundLe H_real) :
    LkHeapMpzBoundWfOnReach H_real roots :=
  ⟨hle, fun p o a s d ls c hr hp hpay => h.2.1 p o a s d ls c (h.2.2.2 p o hr hp) hpay⟩

theorem heapReach_mono_le_sub {H1 H2 : LkHeapMap} {roots : BitVec 64 → Prop}
    (hle : H1 ⊆_heap H2) : ∀ p, HeapReach H1 roots p → HeapReach H2 roots p := by
  intro p hp
  induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step _ hedge ih =>
    refine TwoZoneReach.step ih ?_
    rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨hx0, hns, ⟨o, ac, ho, ht, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · obtain ⟨o', ho', hpay', ht', hot', _⟩ := hle _ o trivial ho
      exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨o', ho',
        (congrArg BitVec.toNat ht').trans ht, (congrArg BitVec.toNat hot').trans hot,
        hpay'.trans hpay⟩⟩, hmem⟩
    · cases hpe
    · obtain ⟨o', ho', hpay', ht', _, _⟩ := hle _ o trivial ho
      exact Or.inr ⟨elems, ⟨hx0, hns, Or.inl ⟨o', ac, ho',
        (congrArg BitVec.toNat ht').trans ht, hpay'.trans hpay⟩⟩, hmem⟩
    · cases hpe

theorem heapReach_mono_leOn_sub {H1 H2 : LkHeapMap} {S R : BitVec 64 → Prop}
    (hcl : HeapClosed H1 S) (hle : LkHeapLeOn S H1 H2) (hRS : ∀ q, R q → S q) :
    ∀ p, HeapReach H1 R p → HeapReach H2 R p := by
  intro p hp
  induction hp with
  | root hr => exact TwoZoneReach.root hr
  | @step x y hx hedge ih =>
    have hSx : S x := heapReach_sub_of_closed hcl hRS x hx
    refine TwoZoneReach.step ih ?_
    rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨hx0, hns, ⟨o, ac, ho, ht, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · obtain ⟨o', ho', hpay', ht', hot', _⟩ := hle x o hSx ho
      exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨o', ho',
        (congrArg BitVec.toNat ht').trans ht, (congrArg BitVec.toNat hot').trans hot,
        hpay'.trans hpay⟩⟩, hmem⟩
    · cases hpe
    · obtain ⟨o', ho', hpay', ht', _, _⟩ := hle x o hSx ho
      exact Or.inr ⟨elems, ⟨hx0, hns, Or.inl ⟨o', ac, ho',
        (congrArg BitVec.toNat ht').trans ht, hpay'.trans hpay⟩⟩, hmem⟩
    · cases hpe

theorem lkHeapStrictSub_reach_iff {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (h : LkHeapStrictSub H H_real roots) :
    ∀ p, HeapReach H roots p ↔ HeapReach H_real roots p := by
  intro p; constructor
  · exact heapReach_mono_le_sub (lkHeapStrictSub_le h) p
  · intro hr; induction hr with
    | root hrt => exact TwoZoneReach.root hrt
    | @step x c hx hedge ih =>
      refine TwoZoneReach.step ih ?_
      rcases hedge with ⟨t, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
      · rcases hc with ⟨hx0, hns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp, _⟩⟩
        · exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨o, h.2.2.2 x o hx ho, ht, hot, hpay⟩⟩, hmem⟩
        · cases hp
      · rcases ha with ⟨hx0, hns, ⟨o, ac, ho, ht, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
        · exact Or.inr ⟨elems, ⟨hx0, hns, Or.inl ⟨o, ac, h.2.2.2 x o hx ho, ht, hpay⟩⟩, hmem⟩
        · cases hp

theorem lkHeapReachPart_strictSub {H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    (hB : LkHeapMpzBoundWfOnReach H_real roots) :
    LkHeapStrictSub (lkHeapReachPart H_real roots) H_real roots := by
  classical
  refine ⟨fun p o hp => ?_, fun p o a s d ls c hp hpay => ?_,
    fun q o hq c hedge oc hoc => ?_, fun p o hr hp => ?_⟩
  · unfold lkHeapReachPart at hp
    split at hp
    · exact hp
    · cases hp
  · unfold lkHeapReachPart at hp
    split at hp
    · rename_i hr; exact hB.2 p o a s d ls c hr hp hpay
    · cases hp
  · unfold lkHeapReachPart at hq
    split at hq
    · rename_i hrq
      have hrc : HeapReach H_real roots c := TwoZoneReach.step hrq hedge
      unfold lkHeapReachPart; rw [ite_eq_left hrc]; exact hoc
    · cases hq
  · unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hp

theorem heapReach_live_of_nd {H : LkHeapMap} {roots : BitVec 64 → Prop}
    (hnd : LkHeapNoDanglingH H) (hLive : ∀ q, roots q → LkLiveObjAtH H q) :
    ∀ p, HeapReach H roots p → LkLiveObjAtH H p := by
  intro p hp
  induction hp with
  | root hr => exact hLive _ hr
  | @step x c _ hedge _ =>
    rcases hedge with ⟨_, objs, sc, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
      ⟨elems, ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
    · exact hnd x o ho c (by rw [hpay]; exact hmem)
    · cases hpe
    · exact hnd x o ho c (by rw [hpay]; exact hmem)
    · cases hpe

/-- Exact `LkHeapMpzBoundWfOnReach` preservation across any `LkHeapLeOn` step on `HeapReach`! -/
theorem lkHeapMpzBoundWfOnReach_of_leOn {H1 H2 : LkHeapMap} {roots1 roots2 : BitVec 64 → Prop}
    (hwf2 : LkHeapWf H2) (hnd1 : LkHeapNoDanglingH H1)
    (hLive1 : ∀ q, roots1 q → LkLiveObjAtH H1 q)
    (hB1 : LkHeapMpzBoundWfOnReach H1 roots1)
    (hsubR : ∀ q, roots2 q → roots1 q)
    (hle : LkHeapLeOn (HeapReach H1 roots1) H1 H2) (hle2 : LkHeapMpzBoundLe H2) :
    LkHeapMpzBoundWfOnReach H2 roots2 := by
  have hReachBack : ∀ p, HeapReach H2 roots2 p → HeapReach H1 roots1 p := by
    intro p hr2
    induction hr2 with
    | root hr => exact TwoZoneReach.root (hsubR _ hr)
    | @step x y _ hedge ih =>
      refine TwoZoneReach.step ih ?_
      have hxLive : LkLiveObjAtH H1 x := heapReach_live_of_nd hnd1 hLive1 x ih
      rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox2, hox2, ht2, hot2, hpay2⟩ | ⟨_, hpe, _⟩⟩,
          hmem⟩ |
        ⟨elems, ⟨hx0, hns, ⟨ox2, ac, hox2, ht2, hpay2⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
      · rcases hxLive with rfl | hsc | ⟨ox1, hox1⟩
        · exact absurd rfl hx0
        · rw [hns] at hsc; cases hsc
        · obtain ⟨ox2', hox2', hpayEq, htEq, hotEq, _⟩ := hle x ox1 ih hox1
          rw [hox2] at hox2'; injection hox2' with hEq; subst hEq
          exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox1, hox1,
            by rw [← congrArg BitVec.toNat htEq]; exact ht2,
            by rw [← congrArg BitVec.toNat hotEq]; exact hot2,
            hpayEq.symm.trans hpay2⟩⟩, hmem⟩
      · cases hpe
      · rcases hxLive with rfl | hsc | ⟨ox1, hox1⟩
        · exact absurd rfl hx0
        · rw [hns] at hsc; cases hsc
        · obtain ⟨ox2', hox2', hpayEq, htEq, _, _⟩ := hle x ox1 ih hox1
          rw [hox2] at hox2'; injection hox2' with hEq; subst hEq
          exact Or.inr ⟨elems, ⟨hx0, hns, Or.inl ⟨ox1, ac, hox1,
            by rw [← congrArg BitVec.toNat htEq]; exact ht2,
            hpayEq.symm.trans hpay2⟩⟩, hmem⟩
      · cases hpe
  refine ⟨hle2, fun p o2 a s d ls c hr2 hp2 hpay2 => ?_⟩
  have hr1 : HeapReach H1 roots1 p := hReachBack p hr2
  have hpLive := heapReach_live_of_nd hnd1 hLive1 p hr1
  have ⟨hp0, hpNs⟩ := hwf2 p o2 hp2
  rcases hpLive with rfl | hsc | ⟨o1, ho1⟩
  · exact absurd rfl hp0
  · rw [hpNs] at hsc; cases hsc
  · obtain ⟨o2', ho2', hpayEq, _⟩ := hle p o1 hr1 ho1
    rw [hp2] at ho2'; injection ho2' with hEq; subst hEq
    exact hB1.2 p o1 a s d ls c hr1 ho1 (hpayEq.symm.trans hpay2)

theorem lkHeapStrictSub_msStep {cfg : SfTcMemSafeCfg} {R R_loc : BitVec 64 → Nat}
    {H H_real H_real' : LkHeapMap} {R_tot' : BitVec 64 → Nat}
    (hSub : LkHeapStrictSub H H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)))
    (hle : LkHeapLeOn (HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)))
      H_real H_real')
    (hRsub : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp R_tot' q) :
    MsStep cfg.R_env R H (lkHeapReachPart H_real' (rcSupp R_tot')) := by
  classical
  intro p o hr hp
  have hSubR : ∀ q, rcSupp (rcFull cfg.R_env R) q →
      rcSupp (fun x => R_loc x + rcFull cfg.R_env R x) q := fun q hq => by
    unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega
  have hrReal : HeapReach H_real (rcSupp (fun x => R_loc x + rcFull cfg.R_env R x)) p :=
    heapReach_mono_root hSubR p (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hr)
  have hrReal' : HeapReach H_real' (rcSupp R_tot') p :=
    heapReach_mono_root hRsub p
      (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hle
        (fun q hq => TwoZoneReach.root (hSubR q hq)) p
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hr))
  obtain ⟨o', ho', hpay, ht, hot, hcs⟩ := hle p o hrReal (hSub.1 p o hp)
  refine ⟨o', ?_, hpay, ht, hot, hcs⟩
  unfold lkHeapReachPart; rw [ite_eq_left hrReal']; exact ho'

theorem lkHeapUnionReach_strictSub {H H_real H_real' : LkHeapMap}
    {roots roots' : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H H_real roots)
    (hnd : LkHeapNoDanglingH H_real) (hwf' : LkHeapWf H_real')
    (hle : H_real ⊆_heap H_real')
    (hB' : LkHeapMpzBoundWfOnReach H_real' roots') :
    LkHeapStrictSub (lkHeapUnionReach H H_real' roots') H_real' roots' := by
  classical
  refine ⟨fun p o hp => ?_, fun p o a s d ls c hp hpay => ?_,
    fun q o hq c hedge oc hoc => ?_, fun p o hr hp => ?_⟩
  · unfold lkHeapUnionReach at hp
    split at hp
    · exact hp
    · cases hp
  · unfold lkHeapUnionReach at hp
    split at hp
    · rename_i hor
      rcases hor with hH | hr'
      · obtain ⟨o0, ho0⟩ := Option.isSome_iff_exists.mp hH
        obtain ⟨o', ho', hpayEq, _⟩ := hle p o0 trivial (hSub.1 p o0 ho0)
        rw [hp] at ho'; injection ho' with hEq; subst hEq
        exact hSub.2.1 p o0 a s d ls c ho0 (hpayEq.symm.trans hpay)
      · exact hB'.2 p o a s d ls c hr' hp hpay
    · cases hp
  · unfold lkHeapUnionReach at hq
    split at hq
    · rename_i hor
      unfold lkHeapUnionReach
      rcases hor with hH | hr'
      · obtain ⟨oq0, hoq0⟩ := Option.isSome_iff_exists.mp hH
        obtain ⟨oq', hoq', hpayEq, htEq, hotEq, _⟩ := hle q oq0 trivial (hSub.1 q oq0 hoq0)
        rw [hq] at hoq'; injection hoq' with hEq; subst hEq
        have hedge0 : TwoZoneEdge H_real LkPersistMap.empty q c := by
          rcases hedge with ⟨t, objs, sc, ⟨hq0, hns, ⟨ox, hox, ht, hot, hpay⟩ | ⟨_, hpe, _⟩⟩,
              hmem⟩ |
            ⟨elems, ⟨hq0, hns, ⟨ox, ac, hox, ht, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · rw [hq] at hox; injection hox with hEq; subst hEq
            exact Or.inl ⟨t, objs, sc, ⟨hq0, hns, Or.inl ⟨oq0, hSub.1 q oq0 hoq0,
              by rw [← congrArg BitVec.toNat htEq]; exact ht,
              by rw [← congrArg BitVec.toNat hotEq]; exact hot,
              hpayEq.symm.trans hpay⟩⟩, hmem⟩
          · cases hpe
          · rw [hq] at hox; injection hox with hEq; subst hEq
            exact Or.inr ⟨elems, ⟨hq0, hns, Or.inl ⟨oq0, ac, hSub.1 q oq0 hoq0,
              by rw [← congrArg BitVec.toNat htEq]; exact ht,
              hpayEq.symm.trans hpay⟩⟩, hmem⟩
          · cases hpe
        have hcLive : LkLiveObjAtH H_real c := by
          rcases hedge0 with ⟨_, objs, sc, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨elems, ⟨_, _, ⟨ox, _, hox, _, hpayx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · exact hnd q ox hox c (by rw [hpayx]; exact hmem)
          · cases hpe
          · exact hnd q ox hox c (by rw [hpayx]; exact hmem)
          · cases hpe
        have ⟨hc0, hcNs⟩ := hwf' c oc hoc
        rcases hcLive with rfl | hsc | ⟨oc0, hoc0⟩
        · exact absurd rfl hc0
        · rw [hcNs] at hsc; cases hsc
        · have hHc : H c = some oc0 := hSub.2.2.1 q oq0 hoq0 c hedge0 oc0 hoc0
          rw [ite_eq_left (Or.inl (by simp [hHc]))]; exact hoc
      · rw [ite_eq_left (Or.inr (TwoZoneReach.step hr' hedge))]; exact hoc
    · cases hq
  · unfold lkHeapUnionReach; rw [ite_eq_left (Or.inr hr)]; exact hp

theorem lkHeapUnionReach_ext {H H_real H_real' : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H H_real roots) (hext : LkHeapExt H_real H_real') :
    LkHeapExt H (lkHeapUnionReach H H_real' roots') := by
  classical
  refine ⟨fun p o _ hp => ?_, fun p o o' n hp hp' hrc => ?_⟩
  · obtain ⟨o', ho', hpay, ht, hot, hcs⟩ := hext.1 p o trivial (hSub.1 p o hp)
    refine ⟨o', ?_, hpay, ht, hot, hcs⟩
    unfold lkHeapUnionReach; rw [ite_eq_left (Or.inl (by simp [hp]))]; exact ho'
  · unfold lkHeapUnionReach at hp'; rw [ite_eq_left (Or.inl (by simp [hp]))] at hp'
    exact hext.2 p o o' n (hSub.1 p o hp) hp' hrc

/-- Exact `LkNatPairCompat (LiveNatIn H) m` for any exact strict-MPZ subheap `H ⊆ H_real` under
`LkLiveHeapInv rt H_real m`! Discharges EVERY read-only `Name`/`Lit`/`Expr`/`LocalCtx`/`Env`
comparator in `sfTcMemSafeCompiledEnv` with ZERO new C0 proofs! -/
theorem lkNatPairCompat_of_liveHeapInv_sub {rt : BitVec 64} {H H_real : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H_real m)
    (hsub : ∀ p o, H p = some o → H_real p = some o)
    (hmpzB : LkHeapMpzBoundWf H) :
    LkNatPairCompat (LiveNatIn H) m := by
  have hwfR : LkHeapWf H_real := lkLiveHeapInv_wf hinv
  have hwfH : LkHeapWf H := fun p o hp => hwfR p o (hsub p o hp)
  refine ⟨fun p1 p2 k1 k2 h1 h2 => ?_, fun _ _ _ h1 h2 => liveNatIn_func hwfH h1 h2⟩
  rcases h1 with h1' | ⟨_, _, _, _, hp, _⟩
  · rcases h2 with h2' | ⟨_, _, _, _, hp, _⟩
    · rcases hinv with ⟨F0, hsep⟩
      obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm1⟩, hF0⟩ := sep_iff.mp hsep
      have hmAll : (lkHeapObjsMem H_real addrs ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F0)) m := by
        have hcomb : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H_real addrs) ⋆
            F0) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF0⟩
        fperm hcomb
      have hmSub := lkHeapObjsMem_split_sub hsub addrs _ m hmAll
      have hndF : (addrs.filter fun p => (H p).isSome).Nodup := hnd.filter _
      have hdomF : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs.filter (fun p => (H p).isSome) := by
        intro p; rw [List.mem_filter]; constructor
        · rintro ⟨o, ho⟩; exact ⟨(hdom p).mp ⟨o, hsub p o ho⟩, by simp [ho]⟩
        · rintro ⟨_, his⟩; exact Option.isSome_iff_exists.mp his
      exact lkHeapObjsMem_to_lkNatPairMem hndF hdomF
        (fun p o ho => ⟨(hwf p o (hsub p o ho)).2.1, (hwf p o (hsub p o ho)).2.2.2.2.2.1,
          fun ma ms md ls lc hp => hmpzB p o ma ms md ls lc ho hp⟩)
        h1' h2' hmSub
    · cases hp
  · cases hp

/-! ## 2b. `RawBaseFramedIn`, `sfDefaultHooksExtInv`, & `allocMapUnion` Helpers -/

theorem sfDefaultHooksExtInv_mono {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    {H H' : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {m : Mem 64}
    (_hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (h : sfDefaultHooksExtInv cfg Ψ H R A m) :
    sfDefaultHooksExtInv cfg Ψ H' R A m := h

theorem sfDefaultHooksExtInv_framed {cfg : SfTcMemSafeCfg} {Ψ : CodeSpecEnv}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {m : Mem 64}
    (h : sfDefaultHooksExtInv cfg Ψ H R A m) :
    LkExtFramed A (Eq m) := by
  rw [h.2.1]; exact lkExtFramed_empty _

theorem rawBaseFramedIn_empty (cfg : SfTcMemSafeCfg) (mEnv : Mem 64) :
    RawBaseFramedIn cfg AllocMap.empty mEnv :=
  fun _ _ h => nomatch h

theorem rawBaseFramedIn_insert_tc {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {cap : Nat} {mEnv : Mem 64} (h : RawBaseFramedIn cfg rawBase mEnv) :
    RawBaseFramedIn cfg (rawBase.insert cfg.tc cap) mEnv := by
  intro q c hq
  by_cases hqt : q = cfg.tc
  · subst hqt; left
    intro dyn ngPfx ngIdx m0 hm0
    exact sep_mem_of_left
      (by unfold msTcFixedMem lkTypeCheckerMem at hm0; fperm hm0 : (cell64 cfg.tc cfg.st ⋆ _) m0)
      (fun _ => cell64_mem_base)
  · rw [AllocMap.insert_ne _ hqt] at hq; exact h q c hq

theorem rawBaseFramedIn_insert_st {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {cap : Nat} {mEnv : Mem 64} (h : RawBaseFramedIn cfg rawBase mEnv) :
    RawBaseFramedIn cfg (rawBase.insert cfg.st cap) mEnv := by
  intro q c hq
  by_cases hqs : q = cfg.st
  · subst hqs; left
    intro dyn ngPfx ngIdx m0 hm0
    exact sep_mem_of_left
      (by unfold msTcFixedMem at hm0; fperm hm0 : (cell64 cfg.st cfg.rt ⋆ _) m0)
      (fun _ => cell64_mem_base)
  · rw [AllocMap.insert_ne _ hqs] at hq; exact h q c hq

theorem rawBaseFramedIn_insert_mem {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {p : BitVec 64} {cap : Nat} {mEnv : Mem 64}
    (hp : p ∈ mEnv) (h : RawBaseFramedIn cfg rawBase mEnv) :
    RawBaseFramedIn cfg (rawBase.insert p cap) mEnv := by
  intro q c hq
  by_cases hqp : q = p
  · subst hqp; exact Or.inr hp
  · rw [AllocMap.insert_ne _ hqp] at hq; exact h q c hq

theorem rawBaseFramedIn_insert_envP {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {H : LkHeapMap} {cap : Nat} {mEnv : Mem 64}
    (hmEnv : lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv mEnv)
    (h : RawBaseFramedIn cfg rawBase mEnv) :
    RawBaseFramedIn cfg (rawBase.insert cfg.envP cap) mEnv := by
  obtain ⟨⟨_, es, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩, _, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hp : cfg.envP ∈ mEnv :=
    sep_mem_of_left
      (by unfold LeanQbe.T.Examples.LeanKernel.Env.Spec.lkEnvStructMem at hmE; fperm hmE :
        (cell64 cfg.envP es ⋆ _) mEnv)
      (fun _ => cell64_mem_base)
  exact rawBaseFramedIn_insert_mem hp h

theorem rawBaseFramedIn_union {cfg : SfTcMemSafeCfg} {a b : AllocMap} {mEnv : Mem 64}
    (ha : RawBaseFramedIn cfg a mEnv) (hb : RawBaseFramedIn cfg b mEnv) :
    RawBaseFramedIn cfg (allocMapUnion a b) mEnv := by
  intro q c hq
  unfold allocMapUnion at hq
  cases haq : a q with
  | some c1 => rw [haq] at hq; cases hq; exact ha q c haq
  | none => rw [haq] at hq; exact hb q c hq

theorem allocMapUnion_empty_left (a : AllocMap) : allocMapUnion AllocMap.empty a = a := by
  funext q; rfl

theorem allocMapUnion_empty_right (a : AllocMap) : allocMapUnion a AllocMap.empty = a := by
  funext q; unfold allocMapUnion; cases a q <;> rfl

theorem allocMapUnion_assoc (a b c : AllocMap) :
    allocMapUnion (allocMapUnion a b) c = allocMapUnion a (allocMapUnion b c) := by
  funext q; unfold allocMapUnion; cases a q <;> rfl

theorem allocMapUnion_none_iff {a b : AllocMap} {p : BitVec 64} :
    allocMapUnion a b p = none ↔ a p = none ∧ b p = none := by
  unfold allocMapUnion; cases a p <;> simp

theorem allocMapUnion_disj_at_right {a b : AllocMap} {p : BitVec 64}
    (ha : a p = none) : allocMapUnion a b p = b p := by
  unfold allocMapUnion; rw [ha]

theorem allocMapUnion_disj_insert_right {a b : AllocMap} {p : BitVec 64} {c : Nat}
    (ha : a p = none) :
    (allocMapUnion a b).insert p c = allocMapUnion a (b.insert p c) := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.insert, allocMapUnion, ha]
  · simp [AllocMap.insert, allocMapUnion, hq]

theorem allocMapUnion_disj_erase_right {a b : AllocMap} {p : BitVec 64}
    (ha : a p = none) :
    (allocMapUnion a b).erase p = allocMapUnion a (b.erase p) := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, allocMapUnion, ha]
  · simp [AllocMap.erase, allocMapUnion, hq]

theorem allocMapUnion_disj_insert_mid {a b d : AllocMap} {p : BitVec 64} {c : Nat}
    (ha : a p = none) (hd : d p = none) :
    (allocMapUnion (allocMapUnion a b) d).insert p c =
      allocMapUnion (allocMapUnion a (b.insert p c)) d := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.insert, allocMapUnion, ha]
  · simp [AllocMap.insert, allocMapUnion, hq]

theorem allocMapUnion_disj_erase_mid {a b d : AllocMap} {p : BitVec 64}
    (ha : a p = none) (hd : d p = none) :
    (allocMapUnion (allocMapUnion a b) d).erase p =
      allocMapUnion (allocMapUnion a (b.erase p)) d := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, allocMapUnion, ha, hd]
  · simp [AllocMap.erase, allocMapUnion, hq]

theorem msReachEx_extFramed {cfg : SfTcMemSafeCfg} {rawBase A_ext A : AllocMap}
    {H_real : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {mEnv mExt mF : Mem 64}
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hExtFr : LkExtFramed A_ext (Eq mExt))
    (hcs : SfMemSafeCachesWf H_real R_pin cs)
    (hFr : LkExtFramed A (Eq mF)) :
    LkExtFramed (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A)
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) := by
  intro q c hq m hm
  unfold allocMapUnion at hq
  cases hr : rawBase q with
  | some c1 =>
    rw [hr] at hq; cases hq
    rcases hRaw q c hr with hfix | henv
    · exact sep_mem_of_left (by fperm hm : (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ _) m) (hfix _ _ _)
    · exact sep_mem_of_left (by fperm hm : (Eq mEnv ⋆ _) m) (fun _ h => h ▸ henv)
  | none =>
    rw [hr] at hq
    cases he : A_ext q with
    | some c2 =>
      rw [he] at hq; cases hq
      exact sep_mem_of_left (by fperm hm : (Eq mExt ⋆ _) m) (hExtFr q c he)
    | none =>
      rw [he] at hq
      cases hcb : cs.bufLive q with
      | some c3 =>
        rw [hcb] at hq; cases hq
        exact sep_mem_of_left (by fperm hm : (cs.mem cfg.st ⋆ _) m)
          (sfMemSafeCachesWf_extFramed hcs q c hcb)
      | none =>
        rw [hcb] at hq
        exact sep_mem_of_left (by fperm hm : (Eq mF ⋆ _) m) (hFr q c hq)

/-- Unconditional 0-cost entry from `#80` / `#91` strict `SfTcMemSafeInvAtMem` into
`SfTcMemSafeInvAtMemReach` (with `H_real := H`, `rawBase := ∅`, `R_ext := 0`, `A_ext := ∅`). -/
theorem sfTcMemSafeInvAtMem_to_reach {cfg : SfTcMemSafeCfg} {Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  obtain ⟨mEnv, mRest1, hu1, hd1', hmEnv, hmRest1⟩ := sep_iff.mp
    (by fperm hmem : (lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ _) m)
  obtain ⟨mExt, mRest2, hu2, hd2', hmExt, hmRest2⟩ := sep_iff.mp
    (by fperm hmRest1 : (SfMemSafeHooksMem cfg Ψ ⋆ _) mRest1)
  have hmemEq : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion (allocMapUnion AllocMap.empty (allocMapUnion AllocMap.empty cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    rw [allocMapUnion_empty_left, allocMapUnion_empty_left]
    have h2 : (Eq mExt ⋆
        (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF)) mRest1 :=
      sep_iff.mpr ⟨mExt, mRest2, hu2, hd2', rfl, by unfold msTcFixedMem; fperm hmRest2⟩
    have h1 : (Eq mEnv ⋆
        (Eq mExt ⋆
         (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF))) m :=
      sep_iff.mpr ⟨mEnv, mRest1, hu1, hd1', rfl, h2⟩
    fperm h1
  have hR0 : (fun p => (msLocRc dyn cs R_pin ngPfx p + 0) + rcFull cfg.R_env R p) =
      (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) := by
    funext p; omega
  refine ⟨mF, mExt, mEnv, H, dyn, cs, R_pin, (fun _ => 0), AllocMap.empty, ngPfx, ngIdx, pfxNm,
    nodes, hmF, hAF, hFr, ⟨rfl, rfl, hmExt⟩, ⟨hmEnv, hEP mEnv, hHP H⟩,
    rawBaseFramedIn_empty cfg mEnv,
    lkHeapStrictSub_refl hmpzB, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
    by simpa [allocMapUnion_empty_left] using hdisj,
    hwf, hnd, hmd, hmpz,
    fun p o a s d ls c hp hpay => Nat.le_of_lt (hmpzB p o a s d ls c hp hpay),
    hcsSz, by rw [hR0]; exact hrc, by rw [hR0]; exact hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmemEq⟩

/-! ## 3. Core `SfTcMemSafeInvAtMemReachEx` Repack & Exact-RC Combinators -/

/-- Exact `LkTwoZoneExtInv` + `LkAlgHeapInvLe` repack back into `SfTcMemSafeInvAtMemReachEx`! -/
theorem msReachEx_repack_le {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H H_real H_real' R R' A F d k mF mExt mEnv m'}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin R_ext : BitVec 64 → Nat} {A_ext : AllocMap}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {lctxNodes : List (BitVec 64)}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt)
    (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none)
    (hdisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H_real)
    (hLive0 : ∀ p,
      rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H_real p)
    (hcs0 : SfMemSafeCachesWf H_real R_pin cs) (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = d) (hch0 : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng0 : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn
      (HeapReach H_real
        (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real')
    (hLe' : LkAlgHeapInvLe cfg.M H_real'
      (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R' p))
    (hSub' : LkHeapStrictSub H H_real'
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R' p)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m') :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R' A F d k m' := by
  let R_loc := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
  let S := HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))
  have hcl : HeapClosed H_real S := heapClosed_reach H_real _
  have hleCS : LkHeapLeOn (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p)))
      H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc, msLocRc] at hq ⊢; omega)
  have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; unfold rcFull; dsimp only at hq ⊢; omega)
  have hleExt : LkHeapLeOn (HeapReach H_real (rcSupp R_ext)) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega)
  have hLiveEnv : ∀ p, rcSupp cfg.R_env p → LkLiveObjAtH H_real p := fun p hp =>
    hLive0 p (by unfold rcSupp at hp ⊢; unfold rcFull; dsimp only at hp ⊢; omega)
  have hcs' : SfMemSafeCachesWf H_real' R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd0 (fun p hp => hLive0 p (by
      unfold rcSupp at hp ⊢; dsimp only [R_loc, msLocRc] at hp ⊢; omega)) hleCS hcs0
  have hch' : LiveLctxChainMemSafe H_real' lctxNodes dyn.head :=
    liveLctxChainMemSafe_mono_on hle hcl
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_loc, msLocRc]; unfold rcUnit
        rw [ite_eq_left rfl]; omega)) hch0
  have hlp' : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real' (rcSupp cfg.R_env) dyn.lpP)) := by
    rcases hlp0 with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      rw [h1] at hlps ⊢
      cases lps with
      | nil => exact rfl
      | cons _ _ =>
        rcases hlps with ⟨_, _, hc, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv (heapClosed_reach H_real _) hR hlps,
        Or.inr (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hng' : LiveNameIn H_real' ngPfx pfxNm :=
    liveNameIn_mono_on hle hcl
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_loc, msLocRc]; unfold rcUnit
        rw [ite_eq_left rfl]; omega)) hng0
  have hd1' : LkLiveObjAtH H_real' dyn.d1 := by
    by_cases h0 : dyn.d1 = 0#64
    · exact Or.inl h0
    · exact hLe'.2.2.2.2.2.2.2 dyn.d1 (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, rcUnitOpt]
        rw [ite_eq_right h0]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hd2' : LkLiveObjAtH H_real' dyn.d2 := by
    by_cases h0 : dyn.d2 = 0#64
    · exact Or.inl h0
    · exact hLe'.2.2.2.2.2.2.2 dyn.d2 (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, rcUnitOpt]
        rw [ite_eq_right h0]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hd3' : LkLiveObjAtH H_real' dyn.dn := by
    by_cases h0 : dyn.dn = 0#64
    · exact Or.inl h0
    · exact hLe'.2.2.2.2.2.2.2 dyn.dn (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, rcUnitOpt]
        rw [ite_eq_right h0]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hmExt' : extInv H_real' R_ext A_ext mExt := extMono hleExt hmExt
  have hmEnv' : SfEnvCovPinned cfg H_real' mEnv :=
    sfEnvCovPinned_mono_on hnd0 hLiveEnv hleEnv hmEnv
  exact ⟨mF, mExt, mEnv, H_real', dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
    hmF, hAF, hFr, hmExt', hmEnv', hRaw, hSub', hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hLe'.1, hLe'.2.1, hLe'.2.2.1, hLe'.2.2.2.1, hLe'.2.2.2.2.1, hLe'.2.2.2.2.2.1,
    hLe'.2.2.2.2.2.2.1, hLe'.2.2.2.2.2.2.2, hcs', hfl, herr0, hd1', hd2', hd3', hlen, hch', hlp',
    hng', hngIdx, hm'⟩

/-- Backwards-compatible `LkTwoZoneExtInv` + `LkAlgHeapInvLe` repack into
`SfTcMemSafeInvAtMemReach`. -/
theorem msReach_repack_le {cfg : SfTcMemSafeCfg} {Ψ H H_real H_real' R R' A F d k mF m'}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {lctxNodes : List (BitVec 64)}
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H_real)
    (hLive0 : ∀ p, rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H_real p)
    (hcs0 : SfMemSafeCachesWf H_real R_pin cs) (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = d) (hch0 : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng0 : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn
      (HeapReach H_real (rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q)))
      H_real H_real')
    (hLe' : LkAlgHeapInvLe cfg.M H_real'
      (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R' p))
    (hSub' : LkHeapStrictSub H H_real'
      (rcSupp (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R' p)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H_real dyn cs ngPfx ngIdx (Eq mF)) m')
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    SfTcMemSafeInvAtMemReach cfg Ψ H R' A F d k m' := by
  obtain ⟨mEnv, mRest1, hu1, hd1', hmEnv, hmRest1⟩ := sep_iff.mp
    (by unfold msRestMem at hm'; fperm hm' :
      (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ _) m')
  obtain ⟨mExt, mRest2, hu2, hd2', hmExt, hmRest2⟩ := sep_iff.mp
    (by fperm hmRest1 : (SfMemSafeHooksMem cfg Ψ ⋆ _) mRest1)
  have hmEq : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (allocMapUnion (allocMapUnion AllocMap.empty (allocMapUnion AllocMap.empty cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
    rw [allocMapUnion_empty_left, allocMapUnion_empty_left]
    have h2 : (Eq mExt ⋆
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF)) mRest1 :=
      sep_iff.mpr ⟨mExt, mRest2, hu2, hd2', rfl, by unfold msTcFixedMem; fperm hmRest2⟩
    have h1 : (Eq mEnv ⋆
        (Eq mExt ⋆
         (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mF))) m' :=
      sep_iff.mpr ⟨mEnv, mRest1, hu1, hd1', rfl, h2⟩
    fperm h1
  have hR0 : ∀ R0, (fun p => (msLocRc dyn cs R_pin ngPfx p + 0) + rcFull cfg.R_env R0 p) =
      (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R0 p) := fun _ => by
    funext p; omega
  exact msReachEx_repack_le sfDefaultHooksExtInv_mono hmF hAF hFr ⟨rfl, rfl, hmExt⟩
    ⟨hmEnv, hEP mEnv, hHP H_real⟩
    (rawBaseFramedIn_empty cfg mEnv) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
    (fun _ => Or.inl rfl) (by simpa [allocMapUnion_empty_left] using hdisj) hnd0
    (by rw [hR0 R]; exact hLive0) hcs0 hfl herr0 hlen hch0 hlp0 hng0 hngIdx
    (by rw [hR0 R]; exact hle) (by rw [hR0 R']; exact hLe') (by rw [hR0 R']; exact hSub') hmEq

theorem lkTcFullRec_ext_mem_by_any (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

theorem liveNatIn_to_lkNatMemLe_reach {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hmpzLe : LkHeapMpzBoundLe H)
    (hn : LiveNatIn H p n) :
    ∃ R : Mem 64 → Prop, (LkNatMemLe p n ⋆ R) m := by
  by_cases hsm : n ≤ lkMaxSmallNat
  · have hpEq : p = lkBox (BitVec.ofNat 64 n) := by
      rcases hn with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
      · rfl
      · omega
      · omega
    refine ⟨Eq m, sep_mono (fun _ h => by
      unfold LkNatMemLe; rw [ite_eq_left hsm]; exact ⟨hpEq, h⟩) (by rw [emp_sep])⟩
  · rcases hn with (⟨hle, _⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, hmd, hms, hpos, htop,
        hval⟩) | ⟨_, _, _, _, hp', _⟩
    · exact absurd hle hsm
    · have hlenLe := hmpzLe p e mpA mpS mpD ls lc hHp hpay
      obtain ⟨hpayWf, hns⟩ : e.pay.Wf e.hdr e.cap ∧ isTaggedScalar p = false := by
        rcases hinv with ⟨F0, hsep⟩
        obtain ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp hsep
        rcases hcore with ⟨_, _, _, _, _, _, hobj, _⟩
        have ho := hobj p e hHp
        exact ⟨ho.2.2.2.2.2.1, ho.2.1⟩
      obtain ⟨R, hmE⟩ := lkLiveHeapInv_obj_sep hinv hHp
      refine ⟨R, sep_mono (fun _ h => ?_) hmE⟩
      unfold LkNatMemLe; rw [ite_eq_right hsm]
      exact ⟨e, mpA, mpS, mpD, ls, lc, hns, hpay, hpayWf, hmd, hms, hlenLe, hpos, htop, hval, h⟩
    · cases hp'

theorem nat_sizeInBytes_gt_of_maxLimbs_reach {n : Nat} (heq : limbLenNat n = lkMaxMpzLimbs) :
    (lkMaxMpzLimbs - 1) * 8 < (lkNatSizeInBytes n).toNat := by
  have hgt : lkMaxSmallNat < n := Nat.lt_of_not_le fun hle => by
    have hlt64 : n < 2 ^ 64 := by unfold lkMaxSmallNat at hle; omega
    have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlg : Nat.log2 n < 64 := (Nat.log2_lt hn0).mpr hlt64
        omega
    unfold lkMaxMpzLimbs at heq; omega
  unfold lkNatSizeInBytes; rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat), heq]
  have hmod : (BitVec.ofNat 64 (lkMaxMpzLimbs * 8)).toNat = lkMaxMpzLimbs * 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs; decide)]
  rw [hmod]; unfold lkMaxMpzLimbs; omega

/-! ## 4. 100% Unconditional `#153` (`msReach_reduceNatBinop_checked_all_ok`)! -/

/-- **100% Unconditional Discharge of `#153/153` (`TcMsExprOps.reduceNatBinop_checked_ok`)** over
`SfTcMemSafeInvAtMemReach` inside closed zero-mock `sfTcMemSafeCompiledEnv Ψ`!
Covers **BOTH** `limbLenNat ≠ lkMaxMpzLimbs` AND the exact `limbLenNat = lkMaxMpzLimbs` boundary —
including BOTH Path A (`lk_expr_mk_lit` OOM calling `lk_dec(rt, lit)`) AND Path B (post-check
`cDec rt r` `del_stack` OOM)! ZERO residual hypotheses! -/
theorem msReachEx_reduceNatBinop_checked_all_ok
    {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {Ψ H R A F d k op v1 n1 v2 n2 m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hv1 : LiveNatIn H v1 n1) (_hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (_hRv2 : RcReachMs cfg.R_env R H v2)
    (h24 : op = 2#32 ∨ op = 4#32)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'
          (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           sfTcMemSafeCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'' R A F d k m'' → cont ec m'') →
         cGet Γ' r 0#32 (fun lit =>
           cGet Γ' lit 0#32 (fun rnat =>
             cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m4 =>
                 if okS = 0#32 then
                   mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m4
                 else onOk okS m4)))) m')) → Q (r, ()) m') :
    sfTcMemSafeCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  apply Or.inl
  apply sfMs_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.1
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
  let R_tot := fun p => R_loc p + rcFull cfg.R_env R p
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hv1R : LiveNatIn H_real v1 n1 := liveNatIn_mono (lkHeapStrictSub_le hSub) hv1
  have hv2R : LiveNatIn H_real v2 n2 := liveNatIn_mono (lkHeapStrictSub_le hSub) hv2
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot) :=
    lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  refine ⟨cfg.M, H_real, R_tot, n1, n2, allocMapUnion A_base A,
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF,
    hExtFr, hLe0, hv1R, hv2R, hmem,
    fun res H1 m1 hle1 hLe1 _ hm1 _ hres => ?_⟩
  by_cases hr0 : res = 0#64
  · subst hr0
    simp only [↓reduceIte] at hLe1
    have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_tot) :=
      lkHeapMpzBoundWfOnReach_of_leOn hLe1.1 hnd hLive hB0 (fun _ h => h) hle1 hLe1.2.2.2.2.1
    let H1_exp := lkHeapReachPart H1 (rcSupp R_tot)
    have hSub1 : LkHeapStrictSub H1_exp H1 (rcSupp R_tot) := lkHeapReachPart_strictSub hB1
    have hst1 : MsStep cfg.R_env R H H1_exp :=
      lkHeapStrictSub_msStep hSub hle1 (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega)
    have hmRep1 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H1_exp R A F d k m1 :=
      msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
        hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle1 hLe1 hSub1 hm1
    exact hQ 0#64 H1_exp m1 hst1 (Or.inl ⟨by simpa using hmRep1, fun h => absurd rfl h⟩)
  · rw [ite_eq_right hr0] at hLe1
    obtain ⟨_, _, hArith1, _⟩ := hres hr0
    have hResE : LiveExprIn H1 res (.lit (.natVal (lkNatBinOpEval op n1 n2))) :=
      hArith1 (h24.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h))))
    by_cases hEqMax : limbLenNat (lkNatBinOpEval op n1 n2) = lkMaxMpzLimbs
    · -- **EXACT BOUNDARY CASE `limbLenNat = lkMaxMpzLimbs` (Path B)!**
      let H1_exp := lkHeapReachPart H1 (rcSupp R_tot)
      have hB1_base : LkHeapMpzBoundWfOnReach H1 (rcSupp R_tot) :=
        lkHeapMpzBoundWfOnReach_of_leOn hLe1.1 hnd hLive hB0 (fun _ h => h) hle1 hLe1.2.2.2.2.1
      have hst01 : MsStep cfg.R_env R H H1_exp :=
        lkHeapStrictSub_msStep hSub hle1 (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega)
      refine hQ res H1_exp m1 hst01 (Or.inr ⟨hr0, fun {Γ' cont onOk} hΓ' hCont => ?_⟩)
      let nVal := lkNatBinOpEval op n1 n2
      have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hLe1.2.2.2.2.2.1
      obtain ⟨lit, hLitCtor, hLitIn⟩ : ∃ lit,
          LkTwoZoneCtor H1 LkPersistMap.empty res 9 [lit]
            (scalarToBytes i64 (LkExpr.lit (.natVal nVal)).data) ∧
          LiveLitIn H1 lit (.natVal nVal) := by
        rcases hResE with ⟨lp, hc, hl⟩; exact ⟨lp, hc, hl⟩
      obtain ⟨rnat, hNatCtor, hNatIn⟩ : ∃ rnat,
          LkTwoZoneCtor H1 LkPersistMap.empty lit 0 [rnat] [] ∧ LiveNatIn H1 rnat nVal := by
        rcases hLitIn with ⟨np, hc, hn⟩; exact ⟨np, hc, hn⟩
      have hCtorGetMem : Extern.mk "lk_ctor_get" [i64, i32] [i64] ∈ lkTcFullRecMod.externs :=
        lkTcFullRec_ext_mem_by_any _ (by decide)
      -- Step 1: `cGet Γ' res 0#32` → `lit`
      dsimp only [cGet, cCall1, cCall]
      refine ⟨_, hΓ' hCtorGetMem _ _ _ ?_, fun _ _ h => h⟩
      apply Or.inl; apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.ctorGet_has
      dsimp only [lkCtorGetSpec]
      obtain ⟨_, _, _, hf1⟩ := lkLiveHeapInv_ctor_hdr_field hinv1 hLitCtor
      obtain ⟨Rget1, hget1⟩ := hf1 0 (by simp)
      refine ⟨lit, Rget1, by
        rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) by decide]
        exact hget1, ?_⟩
      -- Step 2: `cGet Γ' lit 0#32` → `rnat`
      refine ⟨_, hΓ' hCtorGetMem _ _ _ ?_, fun _ _ h => h⟩
      apply Or.inl; apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.ctorGet_has
      dsimp only [lkCtorGetSpec]
      obtain ⟨_, _, _, hf2⟩ := lkLiveHeapInv_ctor_hdr_field hinv1 hNatCtor
      obtain ⟨Rget2, hget2⟩ := hf2 0 (by simp)
      refine ⟨rnat, Rget2, by
        rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) by decide]
        exact hget2, ?_⟩
      -- Step 3: `lk_nat_size_in_bytes(rnat)` → `lkNatSizeInBytes nVal`
      refine ⟨_, hΓ' (ex := ⟨"lk_nat_size_in_bytes", [i64], [i64]⟩)
        (lkTcFullRec_ext_mem_by_any _ (by decide)) _ _ _ ?_, fun _ _ h => h⟩
      apply Or.inl; apply (sfMs_has_algExt Ψ).1
      obtain ⟨Rsz, hRsz⟩ := liveNatIn_to_lkNatMemLe_reach hinv1 hLe1.2.2.2.2.1 hNatIn
      refine ⟨nVal, Rsz, hRsz, ?_⟩
      -- Step 4: `lk_tc_check_nat_size(cfg.tc, nb)` → `okS = 0#32`!
      refine ⟨_, hΓ' (ex := ⟨"lk_tc_check_nat_size", [i64, i64], [i32]⟩)
        (lkTcFullRec_ext_mem_by_any _ (by decide)) _ _ _ ?_, fun _ _ h => h⟩
      apply Or.inl; apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkNat
      dsimp only [lkTcCheckNatSizeSpec]
      have hMaxCell : ∃ Rmax, (cell64 (cfg.tc + 112#64) cfg.natMax ⋆ Rmax) m1 := by
        unfold msTcFixedMem lkTypeCheckerMem at hm1; exact ⟨_, by fperm hm1⟩
      obtain ⟨Rmax, hRmax⟩ := hMaxCell
      have hult : cfg.natMax.ult (lkNatSizeInBytes nVal) = true := by
        apply BitVec.ult_iff_toNat_lt.mpr
        exact Nat.lt_trans cfg.natMaxLt (nat_sizeInBytes_gt_of_maxLimbs_reach hEqMax)
      refine ⟨cfg.natMax, Rmax, hRmax, ?_⟩
      rw [ite_eq_left hult]
      let DiagRest : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (allocMapUnion A_base A) ⋆
        cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
        cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
        cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
        cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
        cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
        cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF
      have hmDiag : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
          DiagRest) m1 := by
        dsimp only [DiagRest]; unfold msTcFixedMem lkTypeCheckerMem at hm1; fperm hm1
      have hAfterErr : ∀ (dyn2 : SfTcDyn) (m2 : Mem 64),
          dyn2.head = dyn.head → dyn2.numIdx = dyn.numIdx → dyn2.er = dyn.er →
          dyn2.lpP = dyn.lpP → dyn2.recD = dyn.recD → dyn2.maxRecD = dyn.maxRecD →
          dyn2.fl = dyn.fl → dyn2.pad = dyn.pad →
          dyn2.d1 = dyn.d1 → dyn2.d2 = dyn.d2 → dyn2.dn = dyn.dn →
          (dyn2.err = 0#32 → dyn2.d1 = 0#64 ∧ dyn2.d2 = 0#64 ∧ dyn2.dn = 0#64) →
          (lkKernelDiagMem (cfg.tc + 72#64) dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn ⋆
            DiagRest) m2 →
          (if (0#32 : BitVec 32) = 0#32 then
            mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt res (cont ec)) m2
          else onOk 0#32 m2) := by
        intro dyn2 m2 hh hni her hlp2 hrd hmrd hfl2 hpad hd1_2 hd2_2 hdn_2 herr2 hm2
        rw [ite_eq_left rfl]
        have hRd : ∃ Rrd, (cell (t := i32) (cfg.tc + 72#64) dyn2.err ⋆ Rrd) m2 := by
          unfold lkKernelDiagMem at hm2; exact ⟨_, by fperm hm2⟩
        obtain ⟨Rrd, hRrd⟩ := hRd
        refine ⟨dyn2.err, Rrd, hRrd, ?_⟩
        -- Step 5: `cDec Γ' rt res` via OOM-safe `lkAlg_dec_step_le`!
        dsimp only [cDec, cCall1, cCall]
        refine ⟨_, hΓ' (ex := ⟨"lk_dec", [i64, i64], [i32]⟩)
          (lkTcFullRec_ext_mem_by_any _ (by decide)) _ _ _ ?_, fun _ _ h => h⟩
        apply Or.inl; apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
        have hm2U : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (allocMapUnion A_base A) ⋆
            (msTcFixedMem cfg dyn2 ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
            m2 := by
          dsimp only [DiagRest] at hm2; unfold msTcFixedMem lkTypeCheckerMem
          rw [hh, hni, her, hlp2, hrd, hmrd, hfl2]; fperm hm2
        have hExtFr2 := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn2)
          (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
        refine lkAlg_dec_step_le hExtFr2 hLe1 hm2U fun _ H2 m3 hle12 hLe2 _ hm3 => ?_
        have hLocEq : (fun q => msLocRc dyn2 cs R_pin ngPfx q + R_ext q) = R_loc := by
          funext q; dsimp only [R_loc, msLocRc, diagRc]; rw [hh, hd1_2, hd2_2, hdn_2]
        have hTotEq : (fun p => (msLocRc dyn2 cs R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) = R_tot :=
          congrArg (fun f p => f p + rcFull cfg.R_env R p) hLocEq
        have hLive1_base : ∀ q, rcSupp R_tot q → LkLiveObjAtH H1 q := fun q hq =>
          hLe1.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_tot res q hq)
        have hB2 : LkHeapMpzBoundWfOnReach H2 (rcSupp R_tot) :=
          lkHeapMpzBoundWfOnReach_of_leOn hLe2.1 hLe1.2.1 hLive1_base hB1_base (fun _ h => h)
            hle12 hLe2.2.2.2.2.1
        let H2_exp := lkHeapReachPart H2 (rcSupp R_tot)
        have hSub2 : LkHeapStrictSub H2_exp H2
            (rcSupp (fun p => (msLocRc dyn2 cs R_pin ngPfx p + R_ext p) +
              rcFull cfg.R_env R p)) := by
          rw [hTotEq]; exact lkHeapReachPart_strictSub hB2
        have hle02 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H2 := by
          intro p o hp hHo
          obtain ⟨o1, hH1p, hpay1, ht1, hot1, hcs1⟩ := hle1 p o hp hHo
          have hp1 : HeapReach H1 (rcSupp R_tot) p :=
            heapReach_mono_leOn_sub (heapClosed_reach H_real _) hle1
              (fun _ h => TwoZoneReach.root h) p hp
          obtain ⟨o2, hH2p, hpay2, ht2, hot2, hcs2⟩ := hle12 p o1 hp1 hH1p
          exact ⟨o2, hH2p, hpay2.trans hpay1, ht2.trans ht1, hot2.trans hot1, hcs2.trans hcs1⟩
        have hSub1_base : LkHeapStrictSub H1_exp H1 (rcSupp R_tot) :=
          lkHeapReachPart_strictSub hB1_base
        have hst12 : MsStep cfg.R_env R H1_exp H2_exp :=
          lkHeapStrictSub_msStep hSub1_base hle12 (fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega)
        have hmRep3 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H2_exp R A F d k m3 :=
          msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
            hnd (by rw [hTotEq]; exact hLive) hcsWf (by rw [hfl2]; exact hfl) herr2 hlen
            (by rw [hh]; exact hch) (by rw [hlp2]; exact hlp) hng hngIdx
            (by rw [hTotEq]; exact hle02) (by rw [hTotEq]; exact hLe2) hSub2 hm3
        exact hCont dyn2.err H2_exp m3 hst12 hmRep3
      dsimp only [lkTcSetErrSpec]
      refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, DiagRest, hmDiag, ?_⟩
      by_cases herr : dyn.err ≠ 0#32
      · rw [ite_eq_left herr]
        exact hAfterErr dyn m1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl herr0 hmDiag
      · rw [ite_eq_right herr]
        have herrZ : dyn.err = 0#32 := Classical.not_not.mp herr
        obtain ⟨h1z, h2z, h3z⟩ := herr0 herrZ
        rw [h1z, h2z, h3z]
        simp only [lkIncSpec, isTaggedScalar_zero, ↓reduceIte]
        intro m2 hm2
        exact hAfterErr { dyn with err := 16#32, d1 := 0#64, d2 := 0#64, dn := 0#64 } m2
          rfl rfl rfl rfl rfl rfl rfl rfl h1z.symm h2z.symm h3z.symm (fun _ => ⟨rfl, rfl, rfl⟩) hm2
    · -- **STRICT CASE `limbLenNat ≠ lkMaxMpzLimbs` (`< lkMaxMpzLimbs`)!**
      have hB1_add : LkHeapMpzBoundWfOnReach H1 (rcSupp (rcAdd1 R_tot res)) := by
        refine ⟨hLe1.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
        by_cases hInBase : HeapReach H1 (rcSupp R_tot) p
        · exact (lkHeapMpzBoundWfOnReach_of_leOn hLe1.1 hnd hLive hB0 (fun _ h => h) hle1
            hLe1.2.2.2.2.1).2 p o a s d ls c hInBase hp hpay
        · have hFromRes : ∀ q, HeapReach H1 (rcSupp (rcAdd1 R_tot res)) q →
              ¬ HeapReach H1 (rcSupp R_tot) q → HeapReach H1 (fun x => x = res) q := by
            intro q hq
            induction hq with
            | @root x hx =>
              intro hnot
              by_cases hxr : x = res
              · exact TwoZoneReach.root hxr
              · exfalso; apply hnot; apply TwoZoneReach.root
                unfold rcSupp at hx ⊢; unfold rcAdd1 at hx; rw [ite_eq_right hxr] at hx; exact hx
            | @step x y _ hedge ih =>
              intro hnot
              by_cases hxB : HeapReach H1 (rcSupp R_tot) x
              · exact False.elim (hnot (TwoZoneReach.step hxB hedge))
              · exact TwoZoneReach.step (ih hxB) hedge
          obtain ⟨lit, hLitCtor, hLitIn⟩ : ∃ lit,
              LkTwoZoneCtor H1 LkPersistMap.empty res 9 [lit]
                (scalarToBytes i64 (LkExpr.lit (.natVal (lkNatBinOpEval op n1 n2))).data) ∧
              LiveLitIn H1 lit (.natVal (lkNatBinOpEval op n1 n2)) := by
            rcases hResE with ⟨lp, hc, hl⟩; exact ⟨lp, hc, hl⟩
          obtain ⟨rnat, hNatCtor, hNatIn⟩ : ∃ rnat,
              LkTwoZoneCtor H1 LkPersistMap.empty lit 0 [rnat] [] ∧
              LiveNatIn H1 rnat (lkNatBinOpEval op n1 n2) := by
            rcases hLitIn with ⟨np, hc, hn⟩; exact ⟨np, hc, hn⟩
          have hStep3 : ∀ q, HeapReach H1 (fun x => x = res) q →
              q = res ∨ q = lit ∨ q = rnat := by
            intro q hq
            induction hq with
            | root h => exact Or.inl h
            | @step x y _ hedge ih =>
              rcases ih with rfl | rfl | rfl
              · rcases hLitCtor with ⟨_, _, ⟨oRes, hoRes, _, _, hpayRes⟩ | ⟨_, hpe, _⟩⟩
                · rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩,
                      hmem⟩ |
                    ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpayx⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
                  · rw [hoRes] at hox; injection hox with hEq; subst hEq
                    rw [hpayRes] at hpayx; injection hpayx with hObjs _
                    subst hObjs; simp at hmem; exact Or.inr (Or.inl hmem)
                  · cases hpe
                  · rw [hoRes] at hox; injection hox with hEq; subst hEq
                    rw [hpayRes] at hpayx; cases hpayx
                  · cases hpe
                · cases hpe
              · rcases hNatCtor with ⟨_, _, ⟨oLit, hoLit, _, _, hpayLit⟩ | ⟨_, hpe, _⟩⟩
                · rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩,
                      hmem⟩ |
                    ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpayx⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
                  · rw [hoLit] at hox; injection hox with hEq; subst hEq
                    rw [hpayLit] at hpayx; injection hpayx with hObjs _
                    subst hObjs; simp at hmem; exact Or.inr (Or.inr hmem)
                  · cases hpe
                  · rw [hoLit] at hox; injection hox with hEq; subst hEq
                    rw [hpayLit] at hpayx; cases hpayx
                  · cases hpe
                · cases hpe
              · rcases hNatIn with (⟨_, rfl⟩ | ⟨_, eN, _, _, _, _, _, hHn, _, hpayN, _⟩) |
                    ⟨_, _, _, _, hpe, _⟩
                · rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
                    exact absurd (isTaggedScalar_lkBox _) (by rw [hns]; decide)
                · rcases hedge with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
                    ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpayx⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
                  · rw [hHn] at hox; injection hox with hEq; subst hEq
                    rw [hpayN] at hpayx; cases hpayx
                  · cases hpe
                  · rw [hHn] at hox; injection hox with hEq; subst hEq
                    rw [hpayN] at hpayx; cases hpayx
                  · cases hpe
                · cases hpe
          rcases hStep3 p (hFromRes p hr hInBase) with hEq | hEq | hEq
          · subst hEq
            rcases hLitCtor with ⟨_, _, ⟨oRes, hoRes, _, _, hpayRes⟩ | ⟨_, hpe, _⟩⟩
            · rw [hp] at hoRes; injection hoRes with hEq; subst hEq
              rw [hpayRes] at hpay; cases hpay
            · cases hpe
          · subst hEq
            rcases hNatCtor with ⟨_, _, ⟨oLit, hoLit, _, _, hpayLit⟩ | ⟨_, hpe, _⟩⟩
            · rw [hp] at hoLit; injection hoLit with hEq; subst hEq
              rw [hpayLit] at hpay; cases hpay
            · cases hpe
          · subst hEq
            have hleMax := hLe1.2.2.2.2.1 p o a s d ls c hp hpay
            rcases hNatIn with (⟨_, hbox⟩ | ⟨_, eN, maN, msN, mdN, lsN, lcN, hHn, _, hpayN, _, _,
                hposN, htopN, hvalN⟩) | ⟨_, _, _, _, hpe, _⟩
            · have ⟨_, hns⟩ := hLe1.1 p o hp
              rw [hbox, isTaggedScalar_lkBox] at hns; cases hns
            · rw [hp] at hHn; injection hHn with hEq; subst hEq
              rw [hpay] at hpayN; injection hpayN with _ _ _ hlsEq _
              subst hlsEq
              have hlenEq : ls.length = limbLenNat (lkNatBinOpEval op n1 n2) := by
                rw [← hvalN]; exact limbLenNat_eq_of_nonzero_last hposN htopN
              omega
            · cases hpe
      let H1_exp := lkHeapReachPart H1 (rcSupp (rcAdd1 R_tot res))
      have hSub1 : LkHeapStrictSub H1_exp H1 (rcSupp (rcAdd1 R_tot res)) :=
        lkHeapReachPart_strictSub hB1_add
      have hst1 : MsStep cfg.R_env R H H1_exp :=
        lkHeapStrictSub_msStep hSub hle1 (fun q hq => by
          unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only [R_tot] at hq ⊢
          split <;> omega)
      have hAddEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R res) p) = rcAdd1 R_tot res :=
        ms_rcAdd1_eq R_loc cfg.R_env R res
      have hmRep1 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H1_exp (rcAdd1 R res)
          A F d k m1 :=
        msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
          hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
          hle1 (hAddEq.symm ▸ hLe1) (hAddEq.symm ▸ hSub1) hm1
      have hResExp : LiveExprIn H1_exp res (.lit (.natVal (lkNatBinOpEval op n1 n2))) := by
        have hleBack : LkHeapLeOn (HeapReach H1 (rcSupp (rcAdd1 R_tot res))) H1 H1_exp :=
          fun p o hr hp => ⟨o, hSub1.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
        exact liveExprIn_mono_on hleBack (heapClosed_reach H1 _)
          (TwoZoneReach.root (rcAdd1_self_pos R_tot res)) hResE
      exact hQ res H1_exp m1 hst1
        (Or.inl ⟨by rw [ite_eq_right hr0]; exact hmRep1, fun _ => ⟨_, hResExp⟩⟩)

/-- Backwards-compatible `reduceNatBinop_checked_all_ok` over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_reduceNatBinop_checked_all_ok {cfg Ψ H R A F d k op v1 n1 v2 n2 m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (hv1 : LiveNatIn H v1 n1) (hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (hRv2 : RcReachMs cfg.R_env R H v2)
    (h24 : op = 2#32 ∨ op = 4#32)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           sfTcMemSafeCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMemReach cfg Ψ H'' R A F d k m'' → cont ec m'') →
         cGet Γ' r 0#32 (fun lit =>
           cGet Γ' lit 0#32 (fun rnat =>
             cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m4 =>
                 if okS = 0#32 then
                   mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m4
                 else onOk okS m4)))) m')) → Q (r, ()) m') :
    sfTcMemSafeCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) :=
  msReachEx_reduceNatBinop_checked_all_ok (extInv := sfDefaultHooksExtInv cfg Ψ)
    (fun hle h => sfDefaultHooksExtInv_mono hle h)
    (fun h => sfDefaultHooksExtInv_framed h)
    hm hv1 hRv1 hv2 hRv2 h24 hQ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 LkHeapMpzBoundWfOnReach
#assert_std3 LkHeapStrictSub
#assert_std3 LkAlgLevelHeapInvLe
#assert_std3 lkHeapReachPart
#assert_std3 lkHeapUnionReach
#assert_std3 msTcFixedMem
#assert_std3 msTcEnvMem
#assert_std3 RawBaseFramedIn
#assert_std3 sfDefaultHooksExtInv
#assert_std3 SfEnvCovPinned
#assert_std3 sfEnvCovPinned_mono_on
#assert_std3 SfTcMemSafeInvAtMemReachEx
#assert_std3 SfTcMemSafeInvAtMemReach
#assert_std3 lkHeapStrictSub_refl
#assert_std3 lkHeapStrictSub_le
#assert_std3 lkHeapStrictSub_wf
#assert_std3 lkHeapStrictSub_to_mpzOnReach
#assert_std3 heapReach_mono_le_sub
#assert_std3 heapReach_mono_leOn_sub
#assert_std3 lkHeapStrictSub_reach_iff
#assert_std3 lkHeapReachPart_strictSub
#assert_std3 heapReach_live_of_nd
#assert_std3 lkHeapMpzBoundWfOnReach_of_leOn
#assert_std3 lkHeapStrictSub_msStep
#assert_std3 lkHeapUnionReach_strictSub
#assert_std3 lkHeapUnionReach_ext
#assert_std3 lkNatPairCompat_of_liveHeapInv_sub
#assert_std3 sfDefaultHooksExtInv_mono
#assert_std3 sfDefaultHooksExtInv_framed
#assert_std3 rawBaseFramedIn_empty
#assert_std3 rawBaseFramedIn_insert_tc
#assert_std3 rawBaseFramedIn_insert_st
#assert_std3 rawBaseFramedIn_insert_mem
#assert_std3 rawBaseFramedIn_insert_envP
#assert_std3 rawBaseFramedIn_union
#assert_std3 allocMapUnion_empty_left
#assert_std3 allocMapUnion_empty_right
#assert_std3 allocMapUnion_assoc
#assert_std3 allocMapUnion_none_iff
#assert_std3 allocMapUnion_disj_at_right
#assert_std3 allocMapUnion_disj_insert_right
#assert_std3 allocMapUnion_disj_erase_right
#assert_std3 allocMapUnion_disj_insert_mid
#assert_std3 allocMapUnion_disj_erase_mid
#assert_std3 msReachEx_extFramed
#assert_std3 sfTcMemSafeInvAtMem_to_reach
#assert_std3 msReachEx_repack_le
#assert_std3 msReach_repack_le
#assert_std3 lkTcFullRec_ext_mem_by_any
#assert_std3 liveNatIn_to_lkNatMemLe_reach
#assert_std3 nat_sizeInBytes_gt_of_maxLimbs_reach
#assert_std3 msReachEx_reduceNatBinop_checked_all_ok
#assert_std3 msReach_reduceNatBinop_checked_all_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
