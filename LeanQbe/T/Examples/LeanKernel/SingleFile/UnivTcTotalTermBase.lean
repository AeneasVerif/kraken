/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total Memory-Safe Termination Foundation for the `102`-Fn Cyclic TypeChecker
(`SingleFile/UnivTcTotalTermBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Track `hSafe-A1` foundation:

1. **Pure Memory-Safety-Only TypeChecker Invariant (`SfTcMemSafeCfg`, `SfTcMemSafeBody`,
   `SfTcMemSafeInv`):**
   - ZERO semantic CIC typing (`0` `IsDefEqCastB`, `0` `HasTypeCastB`, `0` `WFStd3CastB`,
     `0` `TrExprS`, `0` `BetaOneSoundCastB`)!
   - Tracks `LkTwoZoneExtInv`, exact `LkRcInv` (with `rcUnit dyn.head`, `sfTcCachesMapRc cs`,
     `R_pin`, `rcUnit ngPfx`, `diagRc dyn`, `cfg.R_env`, and caller RC bag `R`), `LkHeapWf`,
     `LkHeapNoDanglingH`, `LkHeapMpzWf`, `LkHeapMpzBoundLe`, `LkObjCsSzWf`, `LkExtFramed`,
     live `lkNameGenMem`, `fl.toNat ≤ k`, `recD.toNat ≤ maxRecD.toNat`, structural
     `LiveLctxMemSafe`, structural `SfMemSafeCachesWf`, and optional `SfMemSafeHooksMem`!
   - Supports BOTH `dyn.lpP = 0#64` (as initialized by `lk_sf_alloc_tc`) and live `LiveLpsIn`
     natively, plus arbitrary ill-typed/error diagnostic payloads `dyn.{d1,d2,dn}`!
2. **Exact-RC Reachability & Lexicographic Size Helpers (`RcReachMs`, `MsStep`, `lkExprSize`):**
   - `lkExprSize_instPure_fvar`: substituting a fresh `.fvar` preserves `lkExprSize`, giving
     unconditional lexicographic `(k, lkExprSize)` termination for `leanTcUnitPiLoop` on
     arbitrary (even ill-typed / non-normalizing!) expressions!
3. **Pure Memory-Safety Lower-Layer Contract (`TcMemSafeLower`) & CPS Combinators (`ms*`):**
   - Factored cleanly into `TcMsInvOps`, `TcMsExprOps`, `TcMsVecLctxOps`, and `TcMsEnvOps`
     covering ALL externs of `102`-fn `lkTcFullRecMod` with pure memory safety and exact
     `rcAdd1` / `rcAddList` accounting!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (lkNatSizeInBytes)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
  (whnfTcFindCinfo whnfNameEq whnfCollectAppRevArgs)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2 (mNameEq)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (kBudget kBudget_pos lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfMapState SfPsetState SfMapSemOk SfPsetSemOk lkEnvLiveMemVer)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (rcUnit sfTcCachesMapRc sfPsetSlotRc SfMapState01 SfPsetState01 SfMapSlabWf SfPsetSlabWf
   SfCachesSlabRcWf sfCachesSlabRcWf_empty sfCachesSlabRcWf_of_bufLive_empty
   sfCachesSlabRcWf_pin_mono lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rc_le_add1 rcSupp_sub_add1 rcAdd1_self_pos
   LkHeapMpzWf heapReach_mono_root heapReach_of_heapLeOn u64VecMem bufA bufF BufTok
   LiveInductValIn LiveCtorValIn LiveRecValIn LiveRecRuleIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkHeapExt LkHeapNoDanglingH LkLiveObjAtH LiveLevelsIn LiveRhIn LiveFootprint liveFootprint_reach
   lkLiveObjAtH_mono_on liveExprIn_liveObjAtH liveLevelsIn_mono_on liveRhIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat (lkNatBinOpStrictOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermBase leaked arch imports: {arch.toList}"

private theorem ext_mem_by_any_ms (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

private theorem cCall_ext_ms {Γext : Env} {n : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall (lkTcFullStepPrev Γext n) nm as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk nm as bs) (ext_mem_by_any_ms _ hex) h

local macro "ecallM" h:term : tactic =>
  `(tactic| (refine cCall_ext_ms ($h) (by decide)))

public section

/-! ## 1. Pure Structural Live Realizations, `lkExprSize`, & Exact-RC Helpers -/

theorem liveExprIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.1

/-- Live `LkDefinitionVal` realization on tracked heap `H`. -/
@[expose] def LiveDefnValIn (H : LkHeapMap) (p : BitVec 64) (dv : LkDefinitionVal) : Prop :=
  dv.Realizes H LkPersistMap.empty p

/-- Live list of `LkRecursorRule` realization on tracked heap `H`. -/
@[expose] def LiveRecRulesIn (H : LkHeapMap) (p : BitVec 64) (rs : List LkRecursorRule) : Prop :=
  LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rs p

/-- Pure structural `LocalDecl` entry (`cdecl` tag `0` or `ldecl` tag `1`, ZERO CIC typing!). -/
@[expose] def LiveLctxEntryMemSafe (H : LkHeapMap) (dp : BitVec 64) (fid : LkName) : Prop :=
  (∃ (idxp fidp unp typ : BitVec 64) (idx : Nat) (un : LkName) (tyE : LkExpr) (bi : LkBinderInfo),
    LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
    LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧ LiveExprIn H typ tyE) ∨
  (∃ (idxp fidp unp typ valp : BitVec 64) (idx : Nat) (un : LkName) (tyE valE : LkExpr),
    LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
    LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
    LiveExprIn H typ tyE ∧ LiveExprIn H valp valE)

/-- Pure structural `LocalCtx` linked-list chain tracking exact `Nodup` node addresses `nodes`
(`head` → `1#64`, ZERO CIC typing!). -/
inductive LiveLctxChainMemSafe (H : LkHeapMap) : List (BitVec 64) → BitVec 64 → Prop
  | nil : LiveLctxChainMemSafe H [] 1#64
  | cons {p dp np : BitVec 64} {rest : List (BitVec 64)} {fid : LkName} :
      p ∉ rest →
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) →
      LiveLctxEntryMemSafe H dp fid →
      LiveLctxChainMemSafe H rest np →
      LiveLctxChainMemSafe H (p :: rest) p

/-- Existential pure structural `LocalCtx` validity (`∃ nodes, LiveLctxChainMemSafe H nodes p`). -/
@[expose] def LiveLctxMemSafe (H : LkHeapMap) (p : BitVec 64) : Prop :=
  ∃ nodes, LiveLctxChainMemSafe H nodes p

private theorem filter_ne_len_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ {xs : List α}, xs.Nodup → xs.length ≤ (xs.filter (fun x => decide (x ≠ a))).length + 1
  | [], _ => by simp
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := filter_ne_len_of_nodup a hnd.2
    simp only [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : rest.filter (fun y => decide (y ≠ x)) = rest :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true (fun heq => hnd.1 (heq ▸ hy))
      rw [hfilt]; simp
    · simp only [decide_eq_true hxa, ↓reduceIte, List.length_cons]
      omega

private theorem nodup_nat_lt_len_le :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    let ys := xs.filter (fun x => decide (x ≠ N))
    have hndY : ys.Nodup := hnd.filter _
    have hltY : ∀ y ∈ ys, y < N := fun y hy => by
      have ⟨hmem, hne⟩ := List.mem_filter.mp hy
      have hltN := hlt y hmem
      have hneN : y ≠ N := of_decide_eq_true hne
      omega
    have hle := nodup_nat_lt_len_le N ys hndY hltY
    have hlen := filter_ne_len_of_nodup N hnd
    dsimp only [ys] at hle; omega

theorem bv64_nodup_len_le {xs : List (BitVec 64)} (hnd : xs.Nodup) : xs.length ≤ 2 ^ 64 := by
  have hndN : (xs.map BitVec.toNat).Nodup :=
    List.Pairwise.map BitVec.toNat (fun _ _ h hEq => h (BitVec.eq_of_toNat_eq hEq)) hnd
  have hlt : ∀ n ∈ xs.map BitVec.toNat, n < 2 ^ 64 := fun n hn => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn; exact x.isLt
  simpa using nodup_nat_lt_len_le (2 ^ 64) (xs.map BitVec.toNat) hndN hlt

theorem liveLctxChainMemSafe_nodup {H : LkHeapMap} :
    ∀ {nodes : List (BitVec 64)} {p : BitVec 64},
      LiveLctxChainMemSafe H nodes p → nodes.Nodup
  | _, _, .nil => List.nodup_nil
  | _, _, .cons hnot _ _ hrest => List.nodup_cons.mpr ⟨hnot, liveLctxChainMemSafe_nodup hrest⟩

theorem liveLctxChainMemSafe_len_le {H : LkHeapMap} {nodes : List (BitVec 64)} {p : BitVec 64}
    (h : LiveLctxChainMemSafe H nodes p) : nodes.length ≤ 2 ^ 64 :=
  bv64_nodup_len_le (liveLctxChainMemSafe_nodup h)

theorem liveLctxChainMemSafe_mem_heap {H : LkHeapMap} :
    ∀ {nodes : List (BitVec 64)} {p : BitVec 64},
      LiveLctxChainMemSafe H nodes p → ∀ q ∈ nodes, ∃ o, H q = some o
  | _, _, .nil, _, hq => nomatch hq
  | _, _, .cons _ hc _ hrest, q, hq => by
    rcases List.mem_cons.mp hq with rfl | htl
    · rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
      · exact ⟨o, ho⟩
      · cases hp
    · exact liveLctxChainMemSafe_mem_heap hrest q htl

theorem liveLctxEntryMemSafe_mono_on {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {dp : BitVec 64} {fid : LkName}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) (hS : S dp)
    (he : LiveLctxEntryMemSafe H dp fid) : LiveLctxEntryMemSafe H' dp fid := by
  rcases he with ⟨idxp, fidp, unp, typ, idx, un, tyE, bi, hc, hi, hf, hu, ht⟩ |
      ⟨idxp, fidp, unp, typ, valp, idx, un, tyE, valE, hc, hi, hf, hu, ht, hv⟩
  · have hc' := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc
    have h0 : S idxp := hcl dp idxp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h1 : S fidp := hcl dp fidp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h2 : S unp := hcl dp unp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h3 : S typ := hcl dp typ hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    exact Or.inl ⟨idxp, fidp, unp, typ, idx, un, tyE, bi, hc',
      liveNatIn_mono_on hle h0 hi, liveNameIn_mono_on hle hcl h1 hf,
      liveNameIn_mono_on hle hcl h2 hu, liveExprIn_mono_on hle hcl h3 ht⟩
  · have hc' := lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc
    have h0 : S idxp := hcl dp idxp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h1 : S fidp := hcl dp fidp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h2 : S unp := hcl dp unp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h3 : S typ := hcl dp typ hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have h4 : S valp := hcl dp valp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    exact Or.inr ⟨idxp, fidp, unp, typ, valp, idx, un, tyE, valE, hc',
      liveNatIn_mono_on hle h0 hi, liveNameIn_mono_on hle hcl h1 hf,
      liveNameIn_mono_on hle hcl h2 hu, liveExprIn_mono_on hle hcl h3 ht,
      liveExprIn_mono_on hle hcl h4 hv⟩

theorem liveLctxChainMemSafe_mono_on {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {nodes : List (BitVec 64)} {p : BitVec 64},
      S p → LiveLctxChainMemSafe H nodes p → LiveLctxChainMemSafe H' nodes p
  | _, _, _, .nil => .nil
  | _, p, hS, @LiveLctxChainMemSafe.cons _ _ dp np _ _ hnot hc he hrest => by
    have hdp : S dp := hcl p dp hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    have hnp : S np := hcl p np hS (Or.inl ⟨_, _, _, hc, by simp⟩)
    exact .cons hnot (lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc)
      (liveLctxEntryMemSafe_mono_on hle hcl hdp he)
      (liveLctxChainMemSafe_mono_on hle hcl hnp hrest)

theorem liveLctxMemSafe_mono_on {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) {p : BitVec 64}
    (hS : S p) (h : LiveLctxMemSafe H p) : LiveLctxMemSafe H' p :=
  let ⟨nodes, hn⟩ := h; ⟨nodes, liveLctxChainMemSafe_mono_on hle hcl hS hn⟩

theorem liveLctxChainMemSafe_liveObjAtH {H : LkHeapMap} {nodes : List (BitVec 64)} {p : BitVec 64}
    (h : LiveLctxChainMemSafe H nodes p) : LkLiveObjAtH H p := by
  cases h with
  | nil => exact Or.inr (Or.inl (by decide))
  | cons _ hc _ _ =>
    rcases hc with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem liveLctxMemSafe_liveObjAtH {H : LkHeapMap} {p : BitVec 64}
    (h : LiveLctxMemSafe H p) : LkLiveObjAtH H p :=
  let ⟨_, hn⟩ := h; liveLctxChainMemSafe_liveObjAtH hn

/-- Pure structural cache entry predicate (`LiveExprIn H k kE ∧ LiveExprIn H v vE`, ZERO CIC!). -/
@[expose] def SfMemSafePairOk (H : LkHeapMap) (k v : BitVec 64) : Prop :=
  ∃ kE vE, LiveExprIn H k kE ∧ LiveExprIn H v vE

/-- Pure structural cache well-formedness of all `7` `SfTcCaches` tables (`5` `LkExprMap`s +
`2` `LkExprPairSet`s) with power-of-two capacity, exact slab `allocCap`, and exact `pDefEq`/
`pFail` per-slot RC ownership (`SfCachesSlabRcWf`), ZERO semantic CIC typing! -/
@[expose] def SfMemSafeCachesWf (H : LkHeapMap) (R_pin : BitVec 64 → Nat)
    (cs : SfTcCaches) : Prop :=
  cs.mInfer.Wf ∧ SfMapState01 cs.mInfer.es ∧ SfMapSemOk (SfMemSafePairOk H) cs.mInfer.es ∧
  cs.mInferOnly.Wf ∧ SfMapState01 cs.mInferOnly.es ∧
    SfMapSemOk (SfMemSafePairOk H) cs.mInferOnly.es ∧
  cs.mWhnf.Wf ∧ SfMapState01 cs.mWhnf.es ∧ SfMapSemOk (SfMemSafePairOk H) cs.mWhnf.es ∧
  cs.mWhnfCore.Wf ∧ SfMapState01 cs.mWhnfCore.es ∧ SfMapSemOk (SfMemSafePairOk H) cs.mWhnfCore.es ∧
  cs.mUnfold.Wf ∧ SfMapState01 cs.mUnfold.es ∧ SfMapSemOk (SfMemSafePairOk H) cs.mUnfold.es ∧
  cs.pDefEq.Wf ∧ SfPsetState01 cs.pDefEq.es ∧ SfPsetSemOk (SfMemSafePairOk H) cs.pDefEq.es ∧
    (∀ e ∈ cs.pDefEq.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) ∧
  cs.pFail.Wf ∧ SfPsetState01 cs.pFail.es ∧ SfPsetSemOk (SfMemSafePairOk H) cs.pFail.es ∧
    (∀ e ∈ cs.pFail.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) ∧
  SfCachesSlabRcWf R_pin cs

theorem sfMemSafeCachesWf_empty (H : LkHeapMap) (R_pin : BitVec 64 → Nat) :
    let em : SfMapState := ⟨0#64, 0#64, 0#64, [], 0⟩
    let ep : SfPsetState := ⟨0#64, 0#64, 0#64, [], 0⟩
    SfMemSafeCachesWf H R_pin ⟨em, em, em, em, em, ep, ep⟩ := by
  have hm : (⟨0#64, 0#64, 0#64, [], 0⟩ : SfMapState).Wf :=
    ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩
  have hp : (⟨0#64, 0#64, 0#64, [], 0⟩ : SfPsetState).Wf :=
    ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩
  exact ⟨hm, (fun _ h => nomatch h), (fun _ h _ => nomatch h),
    hm, (fun _ h => nomatch h), (fun _ h _ => nomatch h),
    hm, (fun _ h => nomatch h), (fun _ h _ => nomatch h),
    hm, (fun _ h => nomatch h), (fun _ h _ => nomatch h),
    hm, (fun _ h => nomatch h), (fun _ h _ => nomatch h),
    hp, (fun _ h => nomatch h), (fun _ h _ => nomatch h), (fun _ h _ => nomatch h),
    hp, (fun _ h => nomatch h), (fun _ h _ => nomatch h), (fun _ h _ => nomatch h),
    sfCachesSlabRcWf_empty rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

private theorem cell64_mem_base_ms {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) : a ∈ m := by
  have h1 : m = (scalarToBytes i64 v).At a := hc.symm
  rw [h1, mem_At_iff, scalarToBytes_length i64 v]
  exact ⟨0, by decide, by simp⟩

private theorem sep_mem_of_left_ms {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hp : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hm
  exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hp m1 h1))

private theorem sfMapSlotRc_mem_pos {es : List LkExprMapEntryVal} {e : LkExprMapEntryVal}
    (he : e ∈ es) (hst : e.state ≠ 0#32) :
    0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.key ∧
    0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.val := by
  induction es with
  | nil => cases he
  | cons hd tl ih =>
    simp only [UnivTcCicUnifiedWpBase.sfMapSlotRc]
    rcases List.mem_cons.mp he with rfl | htl
    · simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte, rcUnit]
      refine ⟨?_, ?_⟩ <;> (split <;> omega)
    · have ⟨hk, hv⟩ := ih htl; exact ⟨by omega, by omega⟩

theorem sfMemSafeCachesWf_mono_on {H H' : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {cs : SfTcCaches} (hnd : LkHeapNoDanglingH H)
    (hLive : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q → LkLiveObjAtH H q)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H H')
    (hwf : SfMemSafeCachesWf H R_pin cs) :
    SfMemSafeCachesWf H' R_pin cs := by
  let S := HeapReach H (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))
  have hfp : LiveFootprint H S := liveFootprint_reach hnd hLive
  have hcl : HeapClosed H S := hfp.1
  have hPinFp : LiveFootprint H (HeapReach H (rcSupp R_pin)) :=
    liveFootprint_reach hnd fun q hq => hLive q (by unfold rcSupp at hq ⊢; dsimp only; omega)
  have hlePin : LkHeapLeOn (HeapReach H (rcSupp R_pin)) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only; omega)
  have hMap : ∀ {es : List LkExprMapEntryVal},
      (∀ q, UnivTcCicUnifiedWpBase.sfMapSlotRc es q ≤ sfTcCachesMapRc cs q) →
      SfMapSemOk (SfMemSafePairOk H) es → SfMapSemOk (SfMemSafePairOk H') es := by
    intro es hleM hsem e he hst
    obtain ⟨kE, vE, hk, hv⟩ := hsem e he hst
    have ⟨hpK, hpV⟩ := sfMapSlotRc_mem_pos he hst
    have hSK : S e.key := TwoZoneReach.root (by
      unfold rcSupp; dsimp only; have := hleM e.key; omega)
    have hSV : S e.val := TwoZoneReach.root (by
      unfold rcSupp; dsimp only; have := hleM e.val; omega)
    exact ⟨kE, vE, liveExprIn_mono_on hle hcl hSK hk, liveExprIn_mono_on hle hcl hSV hv⟩
  have hPset : ∀ {es : List LkExprPairEntryVal},
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) →
      SfPsetSemOk (SfMemSafePairOk H) es →
      SfPsetSemOk (SfMemSafePairOk H') es ∧
        (∀ e ∈ es, e.state ≠ 0#64 →
          HeapReach H' (rcSupp R_pin) e.a ∧ HeapReach H' (rcSupp R_pin) e.b) := by
    intro es hcov hsem
    refine ⟨fun e he hst => ?_, fun e he hst => ?_⟩
    · obtain ⟨aE, bE, ha, hb⟩ := hsem e he hst
      obtain ⟨hRa, hRb⟩ := hcov e he hst
      exact ⟨aE, bE, liveExprIn_mono_on hlePin hPinFp.1 hRa ha,
        liveExprIn_mono_on hlePin hPinFp.1 hRb hb⟩
    · obtain ⟨hRa, hRb⟩ := hcov e he hst
      exact ⟨heapReach_of_heapLeOn ⟨hPinFp.2, hPinFp.1⟩ hlePin
               (fun _ h => TwoZoneReach.root h) _ hRa,
             heapReach_of_heapLeOn ⟨hPinFp.2, hPinFp.1⟩ hlePin
               (fun _ h => TwoZoneReach.root h) _ hRb⟩
  rcases hwf with ⟨w1, s1, m1, w2, s2, m2, w3, s3, m3, w4, s4, m4, w5, s5, m5,
    w6, s6, m6, c6, w7, s7, m7, c7, hSlab⟩
  obtain ⟨m6', c6'⟩ := hPset c6 m6
  obtain ⟨m7', c7'⟩ := hPset c7 m7
  exact ⟨w1, s1, hMap (fun q => by unfold sfTcCachesMapRc; omega) m1,
    w2, s2, hMap (fun q => by unfold sfTcCachesMapRc; omega) m2,
    w3, s3, hMap (fun q => by unfold sfTcCachesMapRc; omega) m3,
    w4, s4, hMap (fun q => by unfold sfTcCachesMapRc; omega) m4,
    w5, s5, hMap (fun q => by unfold sfTcCachesMapRc; omega) m5,
    w6, s6, m6', c6', w7, s7, m7', c7', hSlab⟩

theorem sfMemSafeCachesWf_extFramed {H : LkHeapMap} {R_pin : BitVec 64 → Nat}
    {st : BitVec 64} {cs : SfTcCaches} (hwf : SfMemSafeCachesWf H R_pin cs) :
    LkExtFramed cs.bufLive (cs.mem st) := by
  rcases hwf with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, _, w7, _, _, _, _⟩
  have hM : ∀ (ms : SfMapState) (a : BitVec 64), ms.Wf → ms.entries ≠ 0#64 →
      ∀ m, ms.mem a m → ms.entries ∈ m := fun ms a hw hne _ hm => by
    unfold SfMapState.mem lkExprMapBufFoot at hm; rw [ite_eq_right hne] at hm
    have hcap0 : ms.cap ≠ 0#64 := fun h => hne (hw.2.1.mpr h)
    have hpos : 0 < ms.es.length := by
      rw [(hw.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
    cases hes : ms.es with
    | nil => rw [hes] at hpos; simp at hpos
    | cons hd tl =>
      rw [hes] at hm; unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm
      exact sep_mem_of_left_ms
        (by fperm hm : (cell64 ms.entries hd.key ⋆ _) _) (fun _ => cell64_mem_base_ms)
  have hP : ∀ (ps : SfPsetState) (a : BitVec 64), ps.Wf → ps.entries ≠ 0#64 →
      ∀ m, ps.mem a m → ps.entries ∈ m := fun ps a hw hne _ hm => by
    unfold SfPsetState.mem lkExprPsetBufFoot at hm; rw [ite_eq_right hne] at hm
    have hcap0 : ps.cap ≠ 0#64 := fun h => hne (hw.2.1.mpr h)
    have hpos : 0 < ps.es.length := by
      rw [(hw.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
    cases hes : ps.es with
    | nil => rw [hes] at hpos; simp at hpos
    | cons hd tl =>
      rw [hes] at hm; unfold lkExprPsetEntriesMem LkExprPairEntryVal.atPtr at hm
      exact sep_mem_of_left_ms
        (by fperm hm : (cell64 ps.entries hd.a ⋆ _) _) (fun _ => cell64_mem_base_ms)
  have hins : ∀ {ext : AllocMap} {b : BitVec 64} {c : Nat} {P F : Mem 64 → Prop},
      (b ≠ 0#64 → ∀ mP, P mP → b ∈ mP) → LkExtFramed ext F →
      LkExtFramed (if b = 0#64 then ext else AllocMap.insert ext b c) (P ⋆ F) := by
    intro ext b c P F hPb hF; by_cases hb : b = 0#64
    · rw [ite_eq_left hb]; exact lkExtFramed_sep_right hF
    · rw [ite_eq_right hb]; exact lkExtFramed_insert (hPb hb) hF
  have h7 := hins (c := cs.pFail.allocCap) (hP _ (st + 184#64) w7)
    (hins (c := cs.pDefEq.allocCap) (hP _ (st + 160#64) w6)
    (hins (c := cs.mUnfold.allocCap) (hM _ (st + 136#64) w5)
    (hins (c := cs.mWhnfCore.allocCap) (hM _ (st + 112#64) w4)
    (hins (c := cs.mWhnf.allocCap) (hM _ (st + 88#64) w3)
    (hins (c := cs.mInferOnly.allocCap) (hM _ (st + 64#64) w2)
    (hins (c := cs.mInfer.allocCap) (hM _ (st + 40#64) w1) (lkExtFramed_empty emp)))))))
  intro q c hqc m hm
  exact h7 q c hqc m (by unfold SfTcCaches.mem at hm; rw [sep_emp]; fperm hm)

/-- Optional single-reference count (`0` on null `0#64`, `rcUnit x` otherwise). -/
@[expose] def rcUnitOpt (x : BitVec 64) : BitVec 64 → Nat :=
  fun p => if x = 0#64 then 0 else rcUnit x p

/-- Exact reference-count multiset held by `LkKernelDiag` payload handles `(d1, d2, dn)`. -/
@[expose] def diagRc (dyn : SfTcDyn) : BitVec 64 → Nat :=
  fun p => rcUnitOpt dyn.d1 p + rcUnitOpt dyn.d2 p + rcUnitOpt dyn.dn p

theorem diagRc_zero (dyn : SfTcDyn) (h1 : dyn.d1 = 0#64) (h2 : dyn.d2 = 0#64) (h3 : dyn.dn = 0#64) :
    diagRc dyn = fun _ => 0 := by
  funext p; simp [diagRc, rcUnitOpt, h1, h2, h3]

/-- Reachability from combined environment + caller reference-count bag `rcFull R_env R`. -/
abbrev RcReachMs (R_env R : BitVec 64 → Nat) (H : LkHeapMap) (p : BitVec 64) : Prop :=
  HeapReach H (rcSupp (rcFull R_env R)) p

/-- Footprint-scoped heap preservation over all objects reachable from `rcFull R_env R`. -/
@[expose] def MsStep (R_env R : BitVec 64 → Nat) (H H' : LkHeapMap) : Prop :=
  LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R))) H H'

theorem msStep_refl (R_env R : BitVec 64 → Nat) (H : LkHeapMap) : MsStep R_env R H H :=
  LkHeapLeOn.refl _ H

theorem msStep_of_heapExt {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap}
    (hext : LkHeapExt H H') : MsStep R_env R H H' :=
  hext.1.to_on

theorem msStep_of_heapLe {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap}
    (hle : H ⊆_heap H') : MsStep R_env R H H' :=
  hle.to_on

theorem msStep_weaken {R_env R1 R2 : BitVec 64 → Nat} {H H' : LkHeapMap}
    (hle : ∀ p, R1 p ≤ R2 p) (h : MsStep R_env R2 H H') : MsStep R_env R1 H H' :=
  LkHeapLeOn.anti (heapReach_mono_root fun p hp => by
    unfold rcSupp rcFull at hp ⊢; have := hle p; omega) h

theorem msStep_weaken_add1 {R_env R : BitVec 64 → Nat} {x : BitVec 64} {H H' : LkHeapMap}
    (h : MsStep R_env (rcAdd1 R x) H H') : MsStep R_env R H H' :=
  msStep_weaken (rc_le_add1 R x) h

theorem msStep_trans {R_env R : BitVec 64 → Nat} {H1 H2 H3 : LkHeapMap}
    (hnd1 : LkHeapNoDanglingH H1)
    (hLive1 : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H1 q)
    (h12 : MsStep R_env R H1 H2) (h23 : MsStep R_env R H2 H3) :
    MsStep R_env R H1 H3 := by
  have hfp1 := liveFootprint_reach hnd1 hLive1
  have hsub : ∀ q, HeapReach H1 (rcSupp (rcFull R_env R)) q →
      HeapReach H2 (rcSupp (rcFull R_env R)) q :=
    heapReach_of_heapLeOn ⟨hfp1.2, hfp1.1⟩ h12 fun _ hq => TwoZoneReach.root hq
  exact h12.trans (h23.anti hsub)

theorem rcReachMs_mono_le {R_env R1 R2 : BitVec 64 → Nat} {H : LkHeapMap} {p : BitVec 64}
    (hle : ∀ q, R1 q ≤ R2 q) (hp : RcReachMs R_env R1 H p) : RcReachMs R_env R2 H p :=
  heapReach_mono_root (fun q hq => by unfold rcSupp rcFull at hq ⊢; have := hle q; omega) p hp

theorem rcReachMs_add1 {R_env R : BitVec 64 → Nat} {x p : BitVec 64} {H : LkHeapMap}
    (hp : RcReachMs R_env R H p) : RcReachMs R_env (rcAdd1 R x) H p :=
  rcReachMs_mono_le (rc_le_add1 R x) hp

theorem rcReachMs_self_add1 (R_env R : BitVec 64 → Nat) (H : LkHeapMap) (x : BitVec 64) :
    RcReachMs R_env (rcAdd1 R x) H x :=
  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)

theorem rcReachMs_step {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    (hnd : LkHeapNoDanglingH H)
    (hLive : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q)
    (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p) :
    RcReachMs R_env R H' p :=
  let hfp := liveFootprint_reach hnd hLive
  heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hst (fun _ hq => TwoZoneReach.root hq) p hp

theorem rcReachMs_child_ctor {R_env R : BitVec 64 → Nat} {H : LkHeapMap}
    {p c : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hp : RcReachMs R_env R H p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hmem : c ∈ objs) : RcReachMs R_env R H c :=
  TwoZoneReach.step hp (Or.inl ⟨tag, objs, sc, hc, hmem⟩)

theorem liveExprIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {e : LkExpr} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (he : LiveExprIn H p e) : LiveExprIn H' p e :=
  liveExprIn_mono_on hst (heapClosed_reach H _) hp he

theorem liveNameIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {nm : LkName} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hn : LiveNameIn H p nm) : LiveNameIn H' p nm :=
  liveNameIn_mono_on hst (heapClosed_reach H _) hp hn

theorem liveLevelIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {u : LkLevel} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hu : LiveLevelIn H p u) : LiveLevelIn H' p u :=
  liveLevelIn_mono_on hst (heapClosed_reach H _) hp hu

theorem liveExprIn_sort_db {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (he : LiveExprIn H p (.sort u)) : u.DepthBounded := by
  rcases he with ⟨_, _, _, hdb⟩; exact hdb

theorem liveExprIn_const_db {H : LkHeapMap} {p : BitVec 64} {nm : LkName} {us : List LkLevel}
    (he : LiveExprIn H p (.const nm us)) : ∀ u ∈ us, u.DepthBounded := by
  rcases he with ⟨_, _, _, _, _, hdb⟩; exact hdb

theorem liveLpsIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {lps : List LkName} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hl : LiveLpsIn H p lps) : LiveLpsIn H' p lps :=
  liveLpsIn_mono_on hst (heapClosed_reach H _) hp hl

theorem liveLevelsIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {ls : List LkLevel} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hl : LiveLevelsIn H p ls) : LiveLevelsIn H' p ls :=
  liveLevelsIn_mono_on hst (heapClosed_reach H _) hp hl

theorem liveNatIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {n : Nat} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hn : LiveNatIn H p n) : LiveNatIn H' p n :=
  liveNatIn_mono_on hst hp hn

theorem liveCInfoIn_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    {ci : LkConstInfo} (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hc : LiveCInfoIn H p ci) : LiveCInfoIn H' p ci :=
  liveCInfoIn_mono_on hst (heapClosed_reach H _) hp hc

theorem liveLctxMemSafe_msStep {R_env R : BitVec 64 → Nat} {H H' : LkHeapMap} {p : BitVec 64}
    (hst : MsStep R_env R H H') (hp : RcReachMs R_env R H p)
    (hl : LiveLctxMemSafe H p) : LiveLctxMemSafe H' p :=
  liveLctxMemSafe_mono_on hst (heapClosed_reach H _) hp hl

/-- Structural AST node count of `LkExpr` (with `bvar` and `fvar` both size `1` so substituting
a fresh `fvar` preserves `lkExprSize` identically!). -/
@[expose] def lkExprSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + lkExprSize f + lkExprSize a
  | .lam _ d b _ | .forallE _ d b _ => 1 + lkExprSize d + lkExprSize b
  | .letE _ t v b _ => 1 + lkExprSize t + lkExprSize v + lkExprSize b
  | .mdata _ c | .proj _ _ c => 1 + lkExprSize c

theorem lkExprSize_pos (e : LkExpr) : 0 < lkExprSize e := by
  cases e <;> simp [lkExprSize] <;> omega

theorem lkExprSize_instPure_fvar (fid : LkName) (rev : Bool) :
    ∀ (e : LkExpr) (off : Nat), lkExprSize (e.instantiatePure off [.fvar fid] rev) = lkExprSize e
  | .bvar i, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rename_i hlt
        simp only [List.length_singleton, List.getD_eq_getElem?_getD] at hlt ⊢
        have hidx : (if rev = true then 1 - 1 - (i - off) else i - off) = 0 := by
          cases rev <;> simp <;> omega
        rw [hidx]; simp only [List.getElem?_cons_zero, Option.getD_some]
        split <;> simp [LkExpr.liftLooseBVarsPure, lkExprSize]
      · rfl
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprSize, lkExprSize_instPure_fvar fid rev f off, lkExprSize_instPure_fvar fid rev a off]
  | .lam nm d b bi, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprSize, lkExprSize_instPure_fvar fid rev d off,
      lkExprSize_instPure_fvar fid rev b (off + 1)]
  | .forallE nm d b bi, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprSize, lkExprSize_instPure_fvar fid rev d off,
      lkExprSize_instPure_fvar fid rev b (off + 1)]
  | .letE nm t v b nd, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprSize, lkExprSize_instPure_fvar fid rev t off, lkExprSize_instPure_fvar fid rev v off,
      lkExprSize_instPure_fvar fid rev b (off + 1)]
  | .mdata md c, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprSize, lkExprSize_instPure_fvar fid rev c off]
  | .proj sn idx c, off => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      lkExprSize, lkExprSize_instPure_fvar fid rev c off]

/-! ## 2. Pure Memory-Safety-Only TypeChecker Invariant (`SfTcMemSafeInv`) -/

/-- Pure memory-safety configuration of a `SingleFile` `LkTypeChecker` (ZERO CIC typing!). -/
structure SfTcMemSafeCfg where
  tc : BitVec 64
  st : BitVec 64
  rt : BitVec 64
  pool : BitVec 64
  envP : BitVec 64
  envVer : BitVec 64
  hooks : BitVec 64
  defSafety : BitVec 32
  natMax : BitVec 64
  M : Nat
  R_env : BitVec 64 → Nat
  lkenv : LkEnv
  tc8Ne : tc + 8#64 ≠ 0#64
  rtNe : rt ≠ 0#64
  envPNe : envP ≠ 0#64
  natMaxLt : natMax.toNat < (lkMaxMpzLimbs - 1) * 8
  mGe : M = 0 ∨ 2 ^ 64 ≤ M
  recArityLt : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64
  envMemPin : Mem 64 → Prop := fun _ => True
  heapEnvPin : LkHeapMap → Prop := fun _ => True
  heapEnvPin_mono : ∀ {H0 H1}, LkHeapLeOn (HeapReach H0 (rcSupp R_env)) H0 H1 →
    heapEnvPin H0 → heapEnvPin H1 := by intro _ _ _ h; exact h

/-- Pure AST head of an application spine (`lk_expr_get_app_fn` denotation). -/
@[expose] def lkExprGetAppFn : LkExpr → LkExpr
  | .app f _ => lkExprGetAppFn f
  | e => e

/-- Pure memory-safety accelerator callback obligation (ZERO CIC soundness!): if `hooks ≠ 0#64`,
invoking `cb` via `lkCpp0TryReduceAccelGatedSpec Ψ` preserves `LkTwoZoneExtInv` + exact `LkRcInv`
+ all heap/cache/env invariants, does not increase `fuel`, and returns `0#64` or a fresh live
`LiveExprIn H' r rE` owned in `rcAdd1 R r`! -/
@[expose] def SfMemSafeAccelOk (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (H : LkHeapMap) (R_loc R : BitVec 64 → Nat) (A : AllocMap) (raw e : BitVec 64)
    (eE : LkExpr) (fuel0 : BitVec 64) (F_rest : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    LkExtFramed A (region raw 96 ⋆ F_rest) →
    LkHeapWf H → LkHeapNoDanglingH H →
    (∀ p e0, LiveExprIn H p e0 → lkMDataDepth e0 ≤ cfg.M ∧ LkExprEmptyMData e0) →
    LkHeapMpzWf H → LkHeapMpzBoundWf H →
    (∀ p o, H p = some o → LkObjCsSzWf o) →
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) →
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) →
    LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty A ⋆
     lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32 1#32 1#32
       cfg.envP cfg.envVer ⋆
     (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
       lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
     F_rest) m →
    (∀ r H' m' fuelNew werr e' wcE wcC wcL dcE dcC dcL cenv' cver' uc' pi' cpi',
      LkHeapLeOn (HeapReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H H' →
      fuelNew.toNat ≤ fuel0.toNat →
      LkHeapWf H' → LkHeapNoDanglingH H' →
      (∀ p e0, LiveExprIn H' p e0 → lkMDataDepth e0 ≤ cfg.M ∧ LkExprEmptyMData e0) →
      LkHeapMpzWf H' → LkHeapMpzBoundWf H' →
      (∀ p o, H' p = some o → LkObjCsSzWf o) →
      LkRcInv H' (fun p => R_loc p + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) →
      (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env
        (if r = 0#64 then R else rcAdd1 R r) q) p → LkLiveObjAtH H' p) →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty A ⋆
       lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr uc' pi' cpi' cenv' cver' ⋆
       (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
         lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
       F_rest) m' →
      Q (r, ()) m') →
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.rt, raw, cfg.hooks, e, 1#32, ()) m Q
      (fun _ _ _ _ => False)

/-- Pure memory-safety Mode-V hooks memory predicate (`hooks = 0#64` OR live `lkAccelHooksMem`
backed by `SfMemSafeAccelOk`, ZERO CIC soundness!). -/
@[expose] def SfMemSafeHooksMem (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) (m : Mem 64) : Prop :=
  (cfg.hooks = 0#64 ∧ emp m) ∨
  (cfg.hooks ≠ 0#64 ∧
    (∃ cb cbCtx inHook wpMode hits misses rej,
      lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m) ∧
    SfMemSafeAccelOk cfg Ψ)

/-- Core body of **`SfTcMemSafeInvAt`** indexed by `LocalCtx` chain depth `d ≤ 2 ^ 64` (pure
memory safety + exact `LkRcInv` + fuel/depth bounds, ZERO CIC typing!). -/
@[expose] def SfTcMemSafeBodyAt (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p +
               rcUnit ngPfx p + diagRc dyn p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧
    (∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e) ∧
    LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfMemSafeCachesWf H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
    LkLiveObjAtH H dyn.d1 ∧ LkLiveObjAtH H dyn.d2 ∧ LkLiveObjAtH H dyn.dn ∧
    lctxNodes.length = d ∧ LiveLctxChainMemSafe H lctxNodes dyn.head ∧
    (dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) dyn.lpP))) ∧
    LiveNameIn H ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool
       cfg.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
     cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
     cell64 (cfg.st + 16#64) cfg.envP ⋆
     lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
     cs.mem cfg.st ⋆
     cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
     SfMemSafeHooksMem cfg Ψ ⋆ F) m

/-- `LocalCtx`-depth-indexed **`SfTcMemSafeInvAt`** (`LkExtFramed A F ∧ SfTcMemSafeBodyAt`). -/
@[expose] def SfTcMemSafeInvAt (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  LkExtFramed A F ∧ SfTcMemSafeBodyAt cfg Ψ H R A F d k m

/-- **Pure Memory-Safety-Only TypeChecker Invariant (`SfTcMemSafeInv`):**
existentially abstracts `LocalCtx` chain depth `d` over `SfTcMemSafeInvAt` — ZERO CIC typing! -/
@[expose] def SfTcMemSafeInv (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ d, SfTcMemSafeInvAt cfg Ψ H R A F d k m

theorem sfTcMemSafeInvAt_depth_le {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k m) : d ≤ 2 ^ 64 := by
  rcases hm with ⟨_, _, _, _, _, _, _, nodes, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl, hch, _, _, _, _⟩
  exact liveLctxChainMemSafe_len_le hch

theorem sfTcMemSafeInvAt_mono {cfg Ψ H R A F d k1 k2 m} (hle : k1 ≤ k2)
    (hm : SfTcMemSafeInvAt cfg Ψ H R A F d k1 m) : SfTcMemSafeInvAt cfg Ψ H R A F d k2 m := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, hfl, h12, h13, h14, h15, h16, h17, h18, h19, h20, hmem⟩
  exact ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    Nat.le_trans hfl hle, h12, h13, h14, h15, h16, h17, h18, h19, h20, hmem⟩

theorem sfTcMemSafeInv_mono {cfg Ψ H R A F k1 k2 m} (hle : k1 ≤ k2)
    (hm : SfTcMemSafeInv cfg Ψ H R A F k1 m) : SfTcMemSafeInv cfg Ψ H R A F k2 m :=
  let ⟨d, hd⟩ := hm; ⟨d, sfTcMemSafeInvAt_mono hle hd⟩

theorem sfTcMemSafeInvAt_sep {cfg Ψ H R A F P d k m}
    (hm : (SfTcMemSafeInvAt cfg Ψ H R A F d k ⋆ P) m) :
    SfTcMemSafeInvAt cfg Ψ H R A (F ⋆ P) d k m := by
  obtain ⟨m1, m2, hu, hd, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, hfl, h12, h13, h14, h15, h16, h17, h18, h19, h20, hmem⟩, hP⟩ :=
    sep_iff.mp hm
  have hFr' : LkExtFramed A (F ⋆ P) := fun q c hq _ hmFP => sep_mem_of_left_ms hmFP (hFr q c hq)
  have hmem' : ((LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool
        cfg.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      SfMemSafeHooksMem cfg Ψ ⋆ F) ⋆ P) m := sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hP⟩
  exact ⟨hFr', dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hfl, h12, h13, h14, h15, h16, h17, h18, h19, h20, by fperm hmem'⟩

theorem sfTcMemSafeInv_sep {cfg Ψ H R A F P k m}
    (hm : (SfTcMemSafeInv cfg Ψ H R A F k ⋆ P) m) :
    SfTcMemSafeInv cfg Ψ H R A (F ⋆ P) k m := by
  obtain ⟨m1, m2, hu, hd, ⟨d, h1⟩, hP⟩ := sep_iff.mp hm
  exact ⟨d, sfTcMemSafeInvAt_sep (sep_iff.mpr ⟨m1, m2, hu, hd, h1, hP⟩)⟩

/-! ## 3. Owned `ScopedObjVec` Frame Helper (`ObjVecTok`) -/

/-- Exact memory & `AllocMap` frame for a growable `ScopedObjVec` holding `ptrs : List (BitVec 64)`
with `(data, sz, cap, capB)` layered over base frame `(A_base, F_base)`. -/
@[expose] def ObjVecTok (A_base : AllocMap) (F_base : Mem 64 → Prop)
    (data sz cap : BitVec 64) (capB : Nat) (ptrs : List (BitVec 64))
    (A : AllocMap) (F : Mem 64 → Prop) : Prop :=
  sz.toNat = ptrs.length ∧ sz.toNat ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
  (data = 0#64 → sz = 0#64 ∧ cap = 0#64 ∧ capB = 0 ∧ ptrs = [] ∧ A = A_base ∧ F = F_base) ∧
  (data ≠ 0#64 → cap ≠ 0#64 ∧ A_base data = none ∧
    cap.toNat * 8 ≤ capB ∧ capB ≤ 2 ^ 64 ∧ 16 ≤ capB ∧
    A = A_base.insert data capB ∧
    F = (u64VecMem data capB ptrs ⋆ F_base))

theorem objVecTok_empty (A_base : AllocMap) (F_base : Mem 64 → Prop) :
    ObjVecTok A_base F_base 0#64 0#64 0#64 0 [] A_base F_base :=
  ⟨rfl, Nat.le_refl 0, by decide, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => absurd rfl h⟩

theorem bufTok_of_imp {A : AllocMap} {data : BitVec 64} {capB : Nat} {ptrs : List (BitVec 64)}
    (h : data ≠ 0#64 → BufTok A data capB ptrs) : BufTok A data capB ptrs :=
  fun hd => h hd hd

theorem bufTok_zero (A : AllocMap) : BufTok A 0#64 0 [] :=
  fun h => absurd rfl h

theorem bufTok_swap {A : AllocMap} {d1 d2 : BitVec 64} {c1 c2 : Nat} {p1 p2 : List (BitVec 64)}
    (h1 : BufTok A d1 c1 p1) (h2 : BufTok (bufA A d1 c1) d2 c2 p2) :
    BufTok A d2 c2 p2 ∧ BufTok (bufA A d2 c2) d1 c1 p1 := by
  refine ⟨fun hd2 => ?_, fun hd1 => ?_⟩
  · have ⟨h2a, h2b, h2c, h2d⟩ := h2 hd2
    by_cases hd1 : d1 = 0#64
    · rw [bufA, ite_eq_left hd1] at h2a; exact ⟨h2a, h2b, h2c, h2d⟩
    · rw [bufA, ite_eq_right hd1] at h2a
      have hne : d2 ≠ d1 := fun heq => by subst heq; simp [AllocMap.insert] at h2a
      rw [AllocMap.insert_ne _ hne] at h2a; exact ⟨h2a, h2b, h2c, h2d⟩
  · have ⟨h1a, h1b, h1c, h1d⟩ := h1 hd1
    by_cases hd2 : d2 = 0#64
    · rw [bufA, ite_eq_left hd2]; exact ⟨h1a, h1b, h1c, h1d⟩
    · have h2a := (h2 hd2).1
      rw [bufA, ite_eq_right hd1] at h2a
      have hne : d1 ≠ d2 := fun heq => by subst heq; simp [AllocMap.insert] at h2a
      rw [bufA, ite_eq_right hd2, AllocMap.insert_ne _ hne]; exact ⟨h1a, h1b, h1c, h1d⟩

theorem rcAddList_append_singleton (R : BitVec 64 → Nat) (xs : List (BitVec 64)) (x : BitVec 64) :
    rcAddList R (xs ++ [x]) = rcAdd1 (rcAddList R xs) x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, rcAddList, ih]
    funext p; unfold rcAdd1; omega

theorem rcAddList_le (R : BitVec 64 → Nat) (xs : List (BitVec 64)) :
    ∀ p, R p ≤ rcAddList R xs p := by
  induction xs with
  | nil => intro _; exact Nat.le_refl _
  | cons a rest ih => intro p; unfold rcAddList rcAdd1; have := ih p; omega

theorem rcReachMs_of_mem_rcAddList {R_env R : BitVec 64 → Nat} {H : LkHeapMap}
    {xs : List (BitVec 64)} {x : BitVec 64} (hx : x ∈ xs) :
    RcReachMs R_env (rcAddList R xs) H x := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact rcReachMs_self_add1 R_env (rcAddList R rest) H x
    · exact rcReachMs_add1 (ih hrest)

/-! ## 4. Factored Pure Memory-Safety Lower-Layer Contract (`TcMemSafeLower`) -/

/-- Part 1 of `TcMemSafeLower`: invariant projections + Runtime RC/Diag/State/Tag/Ctor/Cache ops. -/
structure TcMsInvOps (R_env : BitVec 64 → Nat) (rt pool st tc : BitVec 64) (M : Nat)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  inv_mono : ∀ {H R A F d k1 k2 m}, k1 ≤ k2 → invMs H R A F d k1 m → invMs H R A F d k2 m
  inv_wf : ∀ {H R A F d k m}, invMs H R A F d k m → LkHeapWf H
  inv_noDangling : ∀ {H R A F d k m}, invMs H R A F d k m → LkHeapNoDanglingH H
  inv_live_R : ∀ {H R A F d k m q}, invMs H R A F d k m →
    rcSupp (rcFull R_env R) q → LkLiveObjAtH H q
  inv_mdata_le : ∀ {H R A F d k m p eE}, invMs H R A F d k m →
    LiveExprIn H p eE → lkMDataDepth eE ≤ M
  inv_ptrs : ∀ {H R A F d k m}, invMs H R A F d k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (st + 16#64) envP ⋆ R4) m ∧ envP ≠ 0#64)
  inv_err : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ err R1, (cell (t := i32) (tc + 72#64) err ⋆ R1) m
  inv_natDepth : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ nd R1, (cell (t := i32) (tc + 76#64) nd ⋆ R1) m ∧
      ∀ nd' m', (cell (t := i32) (tc + 76#64) nd' ⋆ R1) m' → invMs H R A F d k m'
  inv_defSafety : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ ds R1, (cell (t := i32) (tc + 32#64) ds ⋆ R1) m
  inv_natMax : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ nmax R1, (cell64 (tc + 112#64) nmax ⋆ R1) m ∧ nmax.toNat < (lkMaxMpzLimbs - 1) * 8
  inv_hooks : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ hooks R1, (cell64 (tc + 104#64) hooks ⋆ R1) m
  inv_eager : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ er R1, (cell (t := i32) (tc + 36#64) er ⋆ R1) m ∧
      ∀ v m', (cell (t := i32) (tc + 36#64) v ⋆ R1) m' → invMs H R A F d k m'
  inv_lparams : ∀ {H R A F d k lp lps m}, invMs H R A F d k m →
    LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
    ∃ prevLp R1, (cell64 (tc + 40#64) prevLp ⋆ R1) m ∧
      (∀ m1, (cell64 (tc + 40#64) lp ⋆ R1) m1 → invMs H R A F d k m1) ∧
      (∀ H' R' k' m2, MsStep R_env R H H' → invMs H' R' A F d k' m2 →
        ∃ curLp R2, (cell64 (tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (tc + 40#64) prevLp ⋆ R2) m3 → invMs H' R' A F d k' m3)
  inv_fuel : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ fl R1, (cell64 (tc + 64#64) fl ⋆ R1) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (tc + 64#64) (fl - 1#64) ⋆ R1) m' →
        invMs H R A F d (fl.toNat - 1) m')
  inv_rec : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ rd maxRd fl R1,
      (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R1) m ∧
      fl.toNat ≤ k ∧
      (rd.ult maxRd = true → fl ≠ 0#64 →
        ∀ m1, (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
               cell64 (tc + 64#64) (fl - 1#64) ⋆ R1) m1 → invMs H R A F d (fl.toNat - 1) m1)
  inv_rec_exit : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ rd R1, (cell64 (tc + 48#64) rd ⋆ R1) m ∧
      ∀ m', (cell64 (tc + 48#64) (rd - 1#64) ⋆ R1) m' → invMs H R A F d k m'
  inv_lctx_le : ∀ {H R A F d k m}, invMs H R A F d k m → d ≤ 2 ^ 64
  inv_lctx_save : ∀ {H R A F d k m}, invMs H R A F d k m →
    ∃ sh sn R1, (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R1) m ∧
      LiveLctxMemSafe H sh ∧
      (∀ H' R' d' k' m', MsStep R_env (rcAdd1 (fun _ => 0) sh) H H' →
        invMs H' (rcAdd1 R' sh) A F d' k' m' →
        ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
            invMs H' (rcAdd1 R' cur) A F d k' m'')
  inv_bufF_rd64 : ∀ {H R A F data capB ptrs d k m},
    invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m → data ≠ 0#64 →
    ∀ (i : Nat) (hi : i < ptrs.length),
      ∃ R1, (cell64 (data + BitVec.ofNat 64 (i * 8)) ptrs[i] ⋆ R1) m
  inv_objVec_rd64 : ∀ {H R A_base F_base A F data sz cap capB ptrs d k m},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H R A F d k m →
    ∀ (i : Nat) (hi : i < ptrs.length),
      ∃ R1, (cell64 (data + BitVec.ofNat 64 (i * 8)) ptrs[i] ⋆ R1) m
  inv_objVec_wr64 : ∀ {H R A_base F_base A F data sz cap capB ptrs d k m} (o : BitVec 64),
    ObjVecTok A_base F_base data sz cap capB ptrs A F →
    sz.toNat < cap.toNat → invMs H R A F d k m →
    ∃ old R1, (cell64 (data + sz * 8#64) old ⋆ R1) m ∧
      ∀ m', (cell64 (data + sz * 8#64) o ⋆ R1) m' →
        ∃ A' F', ObjVecTok A_base F_base data (sz + 1#64) cap capB (ptrs ++ [o]) A' F' ∧
          invMs H R A' F' d k m'
  inv_buf_swap : ∀ {H R A F d1 c1 p1 d2 c2 p2 d k m},
    BufTok A d1 c1 p1 → BufTok (bufA A d1 c1) d2 c2 p2 →
    invMs H R (bufA (bufA A d1 c1) d2 c2) (bufF d2 c2 p2 (bufF d1 c1 p1 F)) d k m →
    invMs H R (bufA (bufA A d2 c2) d1 c1) (bufF d1 c1 p1 (bufF d2 c2 p2 F)) d k m
  inv_objVec_swap : ∀ {H R A0 F0 A1 F1 A2 F2 d1 s1 c1 b1 p1 d2 s2 c2 b2 p2 d k m},
    ObjVecTok A0 F0 d1 s1 c1 b1 p1 A1 F1 →
    ObjVecTok A1 F1 d2 s2 c2 b2 p2 A2 F2 →
    invMs H R A2 F2 d k m →
    ∃ A1' F1' A2' F2',
      ObjVecTok A0 F0 d2 s2 c2 b2 p2 A1' F1' ∧
      ObjVecTok A1' F1' d1 s1 c1 b1 p1 A2' F2' ∧
      invMs H R A2' F2' d k m
  inv_R_eq : ∀ {H R1 R2 A F d k m}, R1 = R2 → invMs H R1 A F d k m → invMs H R2 A F d k m
  inv_rcAdd1_scalar : ∀ {H R A F d k x m}, isTaggedScalar x = true →
    invMs H R A F d k m → invMs H (rcAdd1 R x) A F d k m
  inc_ok : ∀ {H R A F d k o m} {Q : Post []}, invMs H R A F d k m → LkLiveObjAtH H o →
    (∀ H' m', LkHeapExt H H' → invMs H' (rcAdd1 R o) A F d k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_scalar_ok : ∀ {H R A F d k m} {Q : Post [i32]}, invMs H R A F d k m →
    (∀ r m', invMs H R A F d k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, 1#64, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ {H R A F d k o m} {Q : Post [i32]}, invMs H (rcAdd1 R o) A F d k m →
    (∀ r H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ {H R A F d k c e1 e2 nm m} {Q : Post []}, invMs H R A F d k m → c ≠ 0#32 →
    LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
    (∀ H' m', LkHeapExt H H' → invMs H' R A F d k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  syncEnv_ok : ∀ {H R A F d k m} {Q : Post []}, invMs H R A F d k m →
    (∀ m', invMs H R A F d k m' → Q () m') →
    Γext "lk_tc_sync_env" t1 [] (tc, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ {H R A F d k n m} {Q : Post t1}, invMs H R A F d k m →
    (∀ r, LiveNatIn H r (n.toNat % 2 ^ 63) → isTaggedScalar r = true → Q (r, ()) m) →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  tag_expr_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m → LiveExprIn H e eE →
    (∀ t,
      (t = 0#32 → ∃ i, eE = .bvar i) → (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 2#32 → ∃ id, eE = .mvar id) → (t = 3#32 → ∃ uE, eE = .sort uE) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) → (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 7#32 → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 9#32 → ∃ l, eE = .lit l) → (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
      (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
        t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty val b nd, eE = .letE nm ty val b nd) → Q (t, ()) m) →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  tag_lit_ok : ∀ {H R A F d k l lit m} {Q : Post [i32]}, invMs H R A F d k m → LiveLitIn H l lit →
    (∀ t, (t = 0#32 → ∃ n, lit = .natVal n) → (t = 1#32 → ∃ s, lit = .strVal s) → Q (t, ()) m) →
    Γext "lk_obj_tag" t1 [i32] (l, ()) m Q (fun _ _ _ _ => False)
  ctorGet_expr_ok : ∀ {H R A F d k e eE i m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    ((i = 0#32 ∧ (∃ uE, eE = .sort uE)) ∨ (i = 0#32 ∧ (∃ l, eE = .lit l)) ∨
     (i = 0#32 ∧ (∃ f a, eE = .app f a)) ∨ (i = 1#32 ∧ (∃ f a, eE = .app f a)) ∨
     (i = 0#32 ∧ (∃ nm us, eE = .const nm us)) ∨ (i = 1#32 ∧ (∃ nm us, eE = .const nm us)) ∨
     (i = 0#32 ∧ (∃ nm d b bi, eE = .lam nm d b bi)) ∨
     (i = 1#32 ∧ (∃ nm d b bi, eE = .lam nm d b bi)) ∨
     (i = 2#32 ∧ (∃ nm d b bi, eE = .lam nm d b bi)) ∨
     (i = 0#32 ∧ (∃ nm d b bi, eE = .forallE nm d b bi)) ∨
     (i = 1#32 ∧ (∃ nm d b bi, eE = .forallE nm d b bi)) ∨
     (i = 2#32 ∧ (∃ nm d b bi, eE = .forallE nm d b bi)) ∨
     (i = 0#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
     (i = 1#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
     (i = 2#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
     (i = 3#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
     (i = 1#32 ∧ (∃ md ch, eE = .mdata md ch)) ∨
     (i = 0#32 ∧ (∃ sn idx pe, eE = .proj sn idx pe)) ∨
     (i = 1#32 ∧ (∃ sn idx pe, eE = .proj sn idx pe)) ∨
     (i = 2#32 ∧ (∃ sn idx pe, eE = .proj sn idx pe))) →
    (∀ r, (∀ R', RcReachMs R_env R' H e → RcReachMs R_env R' H r) →
      (∀ uE, i = 0#32 → eE = .sort uE → LiveLevelIn H r uE) →
      (∀ l, i = 0#32 → eE = .lit l → LiveLitIn H r l) →
      (∀ f a, i = 0#32 → eE = .app f a → LiveExprIn H r f) →
      (∀ f a, i = 1#32 → eE = .app f a → LiveExprIn H r a) →
      (∀ nm us, i = 0#32 → eE = .const nm us → LiveNameIn H r nm) →
      (∀ nm us, i = 1#32 → eE = .const nm us → LiveLevelsIn H r us) →
      (∀ nm d b bi, i = 0#32 → eE = .lam nm d b bi → LiveNameIn H r nm) →
      (∀ nm d b bi, i = 1#32 → eE = .lam nm d b bi → LiveExprIn H r d) →
      (∀ nm d b bi, i = 2#32 → eE = .lam nm d b bi → LiveExprIn H r b) →
      (∀ nm d b bi, i = 0#32 → eE = .forallE nm d b bi → LiveNameIn H r nm) →
      (∀ nm d b bi, i = 1#32 → eE = .forallE nm d b bi → LiveExprIn H r d) →
      (∀ nm d b bi, i = 2#32 → eE = .forallE nm d b bi → LiveExprIn H r b) →
      (∀ nm t v b nd, i = 0#32 → eE = .letE nm t v b nd → LiveNameIn H r nm) →
      (∀ nm t v b nd, i = 1#32 → eE = .letE nm t v b nd → LiveExprIn H r t) →
      (∀ nm t v b nd, i = 2#32 → eE = .letE nm t v b nd → LiveExprIn H r v) →
      (∀ nm t v b nd, i = 3#32 → eE = .letE nm t v b nd → LiveExprIn H r b) →
      (∀ md ch, i = 1#32 → eE = .mdata md ch → LiveExprIn H r ch) →
      (∀ sn idx pe, i = 0#32 → eE = .proj sn idx pe → LiveNameIn H r sn) →
      (∀ sn idx pe, i = 1#32 → eE = .proj sn idx pe → LiveNatIn H r idx) →
      (∀ sn idx pe, i = 2#32 → eE = .proj sn idx pe → LiveExprIn H r pe) → Q (r, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (e, i, ()) m Q (fun _ _ _ _ => False)
  ctorGet_litNat_ok : ∀ {H R A F d k l n m} {Q : Post t1}, invMs H R A F d k m →
    LiveLitIn H l (.natVal n) → RcReachMs R_env R H l →
    (∀ r, RcReachMs R_env R H r → LiveNatIn H r n → Q (r, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (l, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_fvar_ok : ∀ {H R A F d k e id m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e (.fvar id) → RcReachMs R_env R H e →
    (∀ r, LiveNameIn H r id → Q (r, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (e, 0#32, ()) m Q (fun _ _ _ _ => False)
  ctorGet_lctxType_ok : ∀ {H R A F d k decl fid m} {Q : Post t1}, invMs H R A F d k m →
    LiveLctxEntryMemSafe H decl fid →
    (∀ ty tyE, LiveExprIn H ty tyE → Q (ty, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (decl, 3#32, ()) m Q (fun _ _ _ _ => False)
  mapFind_ok : ∀ {H R A F d k mp e eE m} {Q : Post t1}, invMs H R A F d k m →
    (mp = st + 40#64 ∨ mp = st + 64#64 ∨ mp = st + 88#64 ∨ mp = st + 112#64 ∨ mp = st + 136#64) →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r m', invMs H R A F d k m' →
      (r ≠ 0#64 → r ≠ 2#64 → ∃ rE, LiveExprIn H r rE) → Q (r, ()) m') →
    Γext "lk_expr_map_find" t4 t1 (rt, pool, mp, e, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ {H R A F d k mp kE kEE val valE m} {Q : Post [i32]}, invMs H R A F d k m →
    (mp = st + 40#64 ∨ mp = st + 64#64 ∨ mp = st + 88#64 ∨ mp = st + 112#64 ∨ mp = st + 136#64) →
    LiveExprIn H kE kEE → RcReachMs R_env R H kE →
    LiveExprIn H val valE → RcReachMs R_env R H val →
    (∀ r H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_map_insert" t5 [i32] (rt, pool, mp, kE, val, ()) m Q (fun _ _ _ _ => False)
  psetContains_ok : ∀ {H R A F d k ps a aE b bE m} {Q : Post [i32]}, invMs H R A F d k m →
    (ps = st + 160#64 ∨ ps = st + 184#64) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_contains" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)
  psetInsert_ok : ∀ {H R A F d k ps a aE b bE m} {Q : Post [i32]}, invMs H R A F d k m →
    (ps = st + 160#64 ∨ ps = st + 184#64) →
    LiveExprIn H a aE → RcReachMs R_env R H a →
    LiveExprIn H b bE → RcReachMs R_env R H b →
    (∀ r H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_pset_insert" t5 [i32] (rt, pool, ps, a, b, ()) m Q (fun _ _ _ _ => False)

/-- Part 2 of `TcMemSafeLower`: scratch vectors (`u64_vec`, `obj_vec`) & `LocalCtx` ops. -/
structure TcMsVecLctxOps (R_env : BitVec 64 → Nat) (rt st tc : BitVec 64)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  vecNextCap_ok : ∀ {H R A F d k cap want m} {Q : Post t1}, invMs H R A F d k m →
    (∀ ncap, (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ ncap.toNat ≤ 0x01000000) → Q (ncap, ()) m) →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ {H R A F d k n m} {Q : Post t1}, invMs H R A F d k m → n ≠ 0#64 →
    (∀ raw m',
      ((raw = 0#64 ∧ invMs H R A F d k m') ∨
       (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
         BufTok A raw capB ptrs ∧
         invMs H R (bufA A raw capB) (bufF raw capB ptrs F) d k m')) → Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_objVec_ok : ∀ {H R A_base F_base A F d k data sz cap capB ptrs ncap m} {Q : Post t1},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H R A F d k m →
    sz.toNat < ncap.toNat → ncap.toNat ≤ 0x01000000 →
    (∀ raw m',
      ((raw = 0#64 ∧ invMs H R A F d k m') ∨
       (∃ capB' A' F', raw ≠ 0#64 ∧
         ObjVecTok A_base F_base raw sz ncap capB' ptrs A' F' ∧
         invMs H R A' F' d k m')) → Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ {H R A F d k e eE data capB old n m} {Q : Post t1},
    invMs H R (bufA A data capB) (bufF data capB old F) d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e → data ≠ 0#64 → old.length = n.toNat →
    n.toNat = lkExprAppNumArgs eE → n.toNat ≤ 0x01000000 →
    (∀ hd hdE ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd hdE → RcReachMs R_env R H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m' → Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFillRev_ok : ∀ {H R A F d k e eE data capB old n m} {Q : Post t1},
    invMs H R (bufA A data capB) (bufF data capB old F) d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e → data ≠ 0#64 → old.length = n.toNat →
    n.toNat = lkExprAppNumArgs eE → n.toNat ≤ 0x01000000 →
    (∀ hd hdE ptrs m', ptrs.length = n.toNat →
      LiveExprIn H hd hdE → RcReachMs R_env R H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m' → Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_rev" t3 t1 (e, data, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ {H R A F d k data capB ptrs m} {Q : Post []},
    BufTok A data capB ptrs →
    invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m →
    (∀ m', invMs H R A F d k m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ {H R A_base F_base A F d k data sz cap capB ptrs m} {Q : Post []},
    ObjVecTok A_base F_base data sz cap capB ptrs A F →
    invMs H (rcAddList R ptrs) A F d k m →
    (∀ H' m', MsStep R_env R H H' → invMs H' R A_base F_base d k m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  lctxIsLetFvar_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_lctx_is_let_fvar" t2 [i32] (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxFindDeclFvar_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE →
    (∀ dp m', invMs H R A F d k m' →
      (dp ≠ 0#64 → ∃ fid, LiveLctxEntryMemSafe H dp fid) → Q (dp, ()) m') →
    Γext "lk_lctx_find_decl_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', LkHeapExt H H' → invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_lctx_whnf_fvar" t2 t1 (tc + 8#64, e, ()) m Q (fun _ _ _ _ => False)
  lctxMkCdeclFresh_ok : ∀ {H R A F d k unP un tyP tyE bi m} {Q : Post t1}, invMs H R A F d k m →
    LiveNameIn H unP un → RcReachMs R_env R H unP →
    LiveExprIn H tyP tyE → RcReachMs R_env R H tyP →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F (if r = 0#64 then d else d + 1) k m' →
      (r ≠ 0#64 → ∃ fid, LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, st + 24#64, unP, tyP, bi, ()) m Q (fun _ _ _ _ => False)
  lctxMkLdeclFresh_ok : ∀ {H R A F d k unP un tyP tyE valP valE m} {Q : Post t1},
    invMs H R A F d k m →
    LiveNameIn H unP un → RcReachMs R_env R H unP →
    LiveExprIn H tyP tyE → RcReachMs R_env R H tyP →
    LiveExprIn H valP valE → RcReachMs R_env R H valP →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F (if r = 0#64 then d else d + 1) k m' →
      (r ≠ 0#64 → ∃ fid, LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') →
    Γext "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] t1
      (rt, tc + 8#64, st + 24#64, unP, tyP, valP, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ {H R A_base F_base A F data sz cap capB ptrs d k m} {Q : Post [i32]},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H R A F d k m →
    (∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE) →
    (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, sz, data, ()) m Q (fun _ _ _ _ => False)
  lctxMkPi_ok : ∀ {H R A_base F_base A F data sz cap capB ptrs body bodyE remDead d k m}
      {Q : Post t1},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H R A F d k m →
    (∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE) →
    LiveExprIn H body bodyE → RcReachMs R_env R H body →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, sz, data, body, remDead, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ {H R A_base F_base A F data sz cap capB ptrs body bodyE remDead d k m}
      {Q : Post t1},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H R A F d k m →
    (∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE) →
    LiveExprIn H body bodyE → RcReachMs R_env R H body →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, sz, data, body, remDead, ()) m Q (fun _ _ _ _ => False)

/-- Part 3 of `TcMemSafeLower`: Expr/Level/Lit/Inst/Nat/Str/Accel/Unfold ops. -/
structure TcMsExprOps (R_env : BitVec 64 → Nat) (rt pool tc : BitVec 64)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  accelDispatch_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_tc_accel_dispatch" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  unfoldDef_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_tc_unfold_definition" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasFvar_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_has_fvar" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE →
    ((∃ nm d b bi, eE = .lam nm d b bi) ∨ (∃ nm d b bi, eE = .forallE nm d b bi)) →
    (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ {H R A F d k a aE b bE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ f, RcReachMs R_env R H f → LiveExprIn H f (lkExprGetAppFn eE) → Q (f, ()) m) →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE →
    (∀ n, n.toNat = lkExprAppNumArgs eE →
      (n = 1#64 → ∃ f a, eE = .app f a) →
      (n = 2#64 → ∃ f a1 a2, eE = .app (.app f a1) a2) →
      (n ≠ 0#64 ↔ ∃ f a, eE = .app f a) → Q (n, ()) m) →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  normZero_ok : ∀ {H R A F d k u uE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveLevelIn H u uE → (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_level_normalizes_to_zero" t2 [i32] (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ {H R A F d k a aE b bE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveLevelIn H a aE → RcReachMs R_env R H a →
    LiveLevelIn H b bE → RcReachMs R_env R H b →
    (∀ r H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (r, ()) m') →
    Γext "lk_level_is_equivalent" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  levelListEquiv_ok : ∀ {H R A F d k a aL b bL m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveLevelsIn H a aL → RcReachMs R_env R H a →
    LiveLevelsIn H b bL → RcReachMs R_env R H b →
    (∀ r H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (r, ()) m') →
    Γext "lk_tc_level_list_equiv" t3 [i32] (tc, a, b, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ {H R A F d k u uE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveLevelIn H u uE → RcReachMs R_env R H u →
    (∀ r H' m', LkHeapExt H H' → invMs H' R A F d k m' → Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ {H R A F d k u uE m} {Q : Post t1}, invMs H (rcAdd1 R u) A F d k m →
    LiveLevelIn H u uE → uE.DepthBounded →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ u'.DepthBounded) → Q (r, ()) m') →
    Γext "lk_level_mk_succ" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelMkIMax_ok : ∀ {H R A F d k u uE v vE m} {Q : Post t1}, invMs H R A F d k m →
    LiveLevelIn H u uE → uE.DepthBounded → RcReachMs R_env R H u →
    LiveLevelIn H v vE → vE.DepthBounded → RcReachMs R_env R H v →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ w, LiveLevelIn H' r w ∧ w.DepthBounded) → Q (r, ()) m') →
    Γext "lk_level_mk_imax" t4 t1 (rt, pool, u, v, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ {H R A F d k u uE m} {Q : Post t1}, invMs H (rcAdd1 R u) A F d k m →
    LiveLevelIn H u uE → uE.DepthBounded →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ {H R A F d k f fE a aE m} {Q : Post t1},
    invMs H (rcAdd1 (rcAdd1 R f) a) A F d k m → LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ {H R A F d k nm nmN us usL m} {Q : Post t1},
    invMs H (rcAdd1 (rcAdd1 R nm) us) A F d k m → LiveNameIn H nm nmN →
    LiveLevelsIn H us usL → (∀ u ∈ usL, u.DepthBounded) →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_const" t3 t1 (rt, nm, us, ()) m Q (fun _ _ _ _ => False)
  exprMkBVar_ok : ∀ {H R A F d k n nV m} {Q : Post t1}, invMs H (rcAdd1 R n) A F d k m →
    LiveNatIn H n nV →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_bvar" t2 t1 (rt, n, ()) m Q (fun _ _ _ _ => False)
  exprMkLam_ok : ∀ {H R A F d k nm nmN dom domE body bodyE bi m} {Q : Post t1},
    invMs H (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) A F d k m →
    LiveNameIn H nm nmN → LiveExprIn H dom domE → LiveExprIn H body bodyE →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 (rt, nm, dom, body, bi, ()) m Q
      (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ {H R A F d k sn snN idx idxN pe peE m} {Q : Post t1},
    invMs H (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) pe) A F d k m →
    LiveNameIn H sn snN → LiveNatIn H idx idxN → LiveExprIn H pe peE →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, sn, idx, pe, ()) m Q (fun _ _ _ _ => False)
  litMkNat_ok : ∀ {H R A F d k n nV m} {Q : Post t1}, invMs H (rcAdd1 R n) A F d k m →
    LiveNatIn H n nV →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ l, LiveLitIn H' r l) → Q (r, ()) m') →
    Γext "lk_lit_mk_nat" t2 t1 (rt, n, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ {H R A F d k l lit m} {Q : Post t1}, invMs H (rcAdd1 R l) A F d k m →
    LiveLitIn H l lit →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_mk_lit" t2 t1 (rt, l, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ {H R A F d k l lit m} {Q : Post t1}, invMs H R A F d k m →
    LiveLitIn H l lit → RcReachMs R_env R H l →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_lit_type" t2 t1 (rt, l, ()) m Q (fun _ _ _ _ => False)
  litEq_ok : ∀ {H R A F d k a lA b lB m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveLitIn H a lA → LiveLitIn H b lB → (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_lit_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ {H R A F d k m} {Q : Post t1}, invMs H R A F d k m →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_tc_mk_dont_care" t1 t1 (rt, ()) m Q (fun _ _ _ _ => False)
  instLParams_ok : ∀ {H R A F d k e eE ps psL vs vsL m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    LiveLpsIn H ps psL → RcReachMs R_env R H ps →
    LiveLevelsIn H vs vsL → (∀ v ∈ vsL, v.DepthBounded) → RcReachMs R_env R H vs →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, e, ps, vs, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ {H R A F d k e eE s sE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    LiveExprIn H s sE → RcReachMs R_env R H s →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        (∀ fid, sE = .fvar fid → lkExprSize rE = lkExprSize eE)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, e, s, ()) m Q (fun _ _ _ _ => False)
  inst_buf_ok : ∀ {H R A F d k e eE data capB ptrs start cnt m} {Q : Post t1},
    invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m →
    (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
    start.toNat + cnt.toNat ≤ ptrs.length →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_instantiate" t4 t1 (rt, e, cnt, data + start * 8#64, ()) m Q
      (fun _ _ _ _ => False)
  instRev_buf_ok : ∀ {H R A F d k e eE data capB ptrs start cnt m} {Q : Post t1},
    invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m →
    (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
    start.toNat + cnt.toNat ≤ ptrs.length →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, cnt, data + start * 8#64, ()) m Q
      (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ {H R A_base F_base A F d k e eE data sz cap capB ptrs m} {Q : Post t1},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  cheapBeta_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_expr_cheap_beta_reduce" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ {H R A F d k fn fnE data capB ptrs cnt m} {Q : Post t1},
    invMs H (rcAdd1 R fn) (bufA A data capB) (bufF data capB ptrs F) d k m →
    (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
    LiveExprIn H fn fnE →
    (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
    cnt.toNat ≤ ptrs.length →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_apply_rev_args" t4 t1 (rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_buf_ok : ∀ {H R A F d k fn fnE data capB ptrs start cnt m} {Q : Post t1},
    invMs H (rcAdd1 R fn) (bufA A data capB) (bufF data capB ptrs F) d k m →
    (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
    LiveExprIn H fn fnE →
    (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
    start.toNat + cnt.toNat ≤ ptrs.length →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, start, cnt, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_objVec_ok : ∀ {H R A_base F_base A F d k fn fnE data sz cap capB ptrs m} {Q : Post t1},
    ObjVecTok A_base F_base data sz cap capB ptrs A F → invMs H (rcAdd1 R fn) A F d k m →
    LiveExprIn H fn fnE →
    (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ {H R A F d k idxP n m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H idxP n → (∀ idx, Q (idx, ()) m) →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxP, ()) m Q (fun _ _ _ _ => False)
  natSizeInBytes_ok : ∀ {H R A F d k n nV m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H n nV →
    (nV < 2 ^ (8 * (lkNatSizeInBytes nV).toNat) → Q (lkNatSizeInBytes nV, ()) m) →
    Γext "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  checkNatSize_ok : ∀ {H R A F d k nb m} {Q : Post [i32]}, invMs H R A F d k m →
    (∀ r m', invMs H R A F d k m' → Q (r, ()) m') →
    Γext "lk_tc_check_nat_size" t2 [i32] (tc, nb, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ {H R A F d k n nV m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H n nV → (∀ r, (nV < 2 ^ 64 → r.toNat = nV) → Q (r, ()) m) →
    Γext "lk_nat_to_u64_sat" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  natBeq_ok : ∀ {H R A F d k a nA b nB m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H a nA → LiveNatIn H b nB → (∀ r, Q (r, ()) m) →
    Γext "lk_nat_beq" t3 t1 (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r, (r ≠ 0#64 → ∃ n, LiveNatIn H r n ∧ RcReachMs R_env R H r) → Q (r, ()) m) →
    Γext "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  natSucc_ok : ∀ {H R A F d k v n m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H v n → RcReachMs R_env R H v →
    (∀ r H' m', MsStep R_env R H H' →
      ((invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n', LiveNatIn H' r n')) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           Γext ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep R_env R H' H'' → invMs H'' R A F d k m'' → cont ec m'') →
         cCall1 Γ' "lk_nat_size_in_bytes" t1 i64 (r, ()) (fun nb =>
           cCall1 Γ' "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun okS m2 =>
             if okS = 0#32 then
               mRd32 (tc + 72#64) (fun ec => cDec Γ' rt r (cont ec)) m2
             else onOk okS m2)) m')) → Q (r, ()) m') →
    Γext "lk_nat_succ" t3 t1 (rt, pool, v, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_strict_ok : ∀ {H R A F d k op v1 n1 v2 n2 m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H v1 n1 → RcReachMs R_env R H v1 →
    LiveNatIn H v2 n2 → RcReachMs R_env R H v2 → lkNatBinOpStrictOk op n1 n2 →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32) → ∃ n, rE = .lit (.natVal n))) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1 (rt, pool, op, v1, v2, ()) m Q
      (fun _ _ _ _ => False)
  reduceNatBinop_checked_ok : ∀ {H R A F d k op v1 n1 v2 n2 m} {Q : Post t1},
    invMs H R A F d k m → LiveNatIn H v1 n1 → RcReachMs R_env R H v1 →
    LiveNatIn H v2 n2 → RcReachMs R_env R H v2 → (op = 2#32 ∨ op = 4#32) →
    (∀ r H' m', MsStep R_env R H H' →
      ((invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           Γext ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep R_env R H' H'' → invMs H'' R A F d k m'' → cont ec m'') →
         cGet Γ' r 0#32 (fun lit =>
           cGet Γ' lit 0#32 (fun rnat =>
             cCall1 Γ' "lk_nat_size_in_bytes" t1 i64 (rnat, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun okS m4 =>
                 if okS = 0#32 then
                   mRd32 (tc + 72#64) (fun ec => cDec Γ' rt r (cont ec)) m4
                 else onOk okS m4)))) m')) → Q (r, ()) m') →
    Γext "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1 (rt, pool, op, v1, v2, ()) m Q
      (fun _ _ _ _ => False)
  getCountArg_ok : ∀ {H R A F d k n nV m} {Q : Post t1}, invMs H R A F d k m →
    LiveNatIn H n nV →
    (∀ kOut H' m', LkHeapExt H H' → invMs H' R A F d k m' →
      (kOut ≠ 0xFFFFFFFFFFFFFFFF#64 → kOut.toNat = nV) → Q (kOut, ()) m') →
    Γext "lk_tc_get_count_arg" t2 t1 (tc, n, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ {H R A F d k nm nmN m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveNameIn H nm nmN → (∀ op, Q (op, ()) m) →
    Γext "lk_name_is_nat_op" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  isNatZero_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r, Q (r, ()) m) →
    Γext "lk_tc_is_nat_zero" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_tc_is_nat_succ" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_nat_lit_to_ctor" t3 t1 (rt, pool, e, ()) m Q (fun _ _ _ _ => False)
  isStrOfList_ok : ∀ {H R A F d k s sE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H s sE → (∀ r, Q (r, ()) m) →
    Γext "lk_is_str_oflist_app" t1 [i32] (s, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE → RcReachMs R_env R H e →
    (∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γext "lk_str_lit_to_ctor" t2 t1 (rt, e, ()) m Q (fun _ _ _ _ => False)
  isEagerReduce_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r, Q (r, ()) m) →
    Γext "lk_tc_is_eager_reduce" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isBoolTrue_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r, Q (r, ()) m) →
    Γext "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isQuotName_ok : ∀ {H R A F d k nm nmN m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveNameIn H nm nmN → (∀ r, Q (r, ()) m) →
    Γext "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ {H R A F d k e eE m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveExprIn H e eE → (∀ r, Q (r, ()) m) →
    Γext "lk_tc_is_constructor_app" t2 [i32] (tc, e, ()) m Q (fun _ _ _ _ => False)
  isDelta_ok : ∀ {H R A F d k e eE m} {Q : Post t1}, invMs H R A F d k m →
    LiveExprIn H e eE →
    (∀ ci, (ci ≠ 0#64 → (∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs R_env R H ci) ∧
      ∃ nm us, lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) →
    Γext "lk_tc_is_delta" t2 t1 (tc, e, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ {H R A F d k a nmA b nmB m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveNameIn H a nmA → LiveNameIn H b nmB → (∀ r, Q (r, ()) m) →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)

/-- Part 4 of `TcMemSafeLower`: Env, List, ConstantInfo, Induct/Ctor/Recursor, & Hints ops. -/
structure TcMsEnvOps (R_env : BitVec 64 → Nat) (rt pool st tc : BitVec 64)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  envFind_ok : ∀ {H R A F d k envP nm nmN m} {Q : Post t1}, invMs H R A F d k m →
    (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m) → LiveNameIn H nm nmN →
    (∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs R_env R H ci ∧
      (∀ rv, cinfo = .recInfo rv →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)) →
      Q (ci, ()) m) →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  isQuotInit_ok : ∀ {H R A F d k envP m} {Q : Post [i32]}, invMs H R A F d k m →
    (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m) → (∀ r, Q (r, ()) m) →
    Γext "lk_env_is_quot_init" t1 [i32] (envP, ()) m Q (fun _ _ _ _ => False)
  listLength_lps_ok : ∀ {H R A F d k p lps m} {Q : Post t1}, invMs H R A F d k m →
    LiveLpsIn H p lps → (∀ r, Q (r, ()) m) →
    Γext "lk_list_length" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listLength_lvls_ok : ∀ {H R A F d k p lvls m} {Q : Post t1}, invMs H R A F d k m →
    LiveLevelsIn H p lvls → (∀ r, Q (r, ()) m) →
    Γext "lk_list_length" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listHead_lps_ok : ∀ {H R A F d k p nm rest m} {Q : Post t1}, invMs H R A F d k m →
    LiveLpsIn H p (nm :: rest) → RcReachMs R_env R H p →
    (∀ h, LiveNameIn H h nm → RcReachMs R_env R H h → Q (h, ()) m) →
    Γext "lk_list_head" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listTail_lps_ok : ∀ {H R A F d k p nm rest m} {Q : Post t1}, invMs H R A F d k m →
    LiveLpsIn H p (nm :: rest) → RcReachMs R_env R H p →
    (∀ tl, LiveLpsIn H tl rest → RcReachMs R_env R H tl → Q (tl, ()) m) →
    Γext "lk_list_tail" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listHead_lvls_ok : ∀ {H R A F d k p u rest m} {Q : Post t1}, invMs H R A F d k m →
    LiveLevelsIn H p (u :: rest) → RcReachMs R_env R H p →
    (∀ h, LiveLevelIn H h u → RcReachMs R_env R H h → Q (h, ()) m) →
    Γext "lk_list_head" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listTail_lvls_ok : ∀ {H R A F d k p u rest m} {Q : Post t1}, invMs H R A F d k m →
    LiveLevelsIn H p (u :: rest) → RcReachMs R_env R H p →
    (∀ tl, LiveLevelsIn H tl rest → RcReachMs R_env R H tl → Q (tl, ()) m) →
    Γext "lk_list_tail" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ {H R A F d k ci cinfo m} {Q : Post t1}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo → RcReachMs R_env R H ci →
    (∀ lp, LiveLpsIn H lp cinfo.toConstantVal.levelParams → RcReachMs R_env R H lp → Q (lp, ()) m) →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ {H R A F d k ci cinfo m} {Q : Post t1}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo → RcReachMs R_env R H ci →
    (∀ ty, LiveExprIn H ty cinfo.toConstantVal.type → RcReachMs R_env R H ty → Q (ty, ()) m) →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoName_ok : ∀ {H R A F d k ci cinfo m} {Q : Post t1}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo → RcReachMs R_env R H ci →
    (∀ nm, LiveNameIn H nm cinfo.toConstantVal.name → RcReachMs R_env R H nm → Q (nm, ()) m) →
    Γext "lk_cinfo_name" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoHints_ok : ∀ {H R A F d k ci cinfo m} {Q : Post t1}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo → RcReachMs R_env R H ci →
    (∀ rh rhV, LiveRhIn H rh rhV → Q (rh, ()) m) →
    Γext "lk_cinfo_hints" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsUnsafe_ok : ∀ {H R A F d k ci cinfo m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo → (∀ r, Q (r, ()) m) →
    Γext "lk_cinfo_is_unsafe" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsDefn_ok : ∀ {H R A F d k ci cinfo m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo →
    (∀ r, (r ≠ 0#32 → ∃ dv, cinfo = .defnInfo dv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_defn" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ {H R A F d k ci cinfo m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo →
    (∀ r, (r ≠ 0#32 → ∃ iv, cinfo = .inductInfo iv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ {H R A F d k ci cinfo m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo →
    (∀ r, (r ≠ 0#32 → ∃ cv, cinfo = .ctorInfo cv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ {H R A F d k ci cinfo m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo →
    (∀ r, (r ≠ 0#32 → ∃ rv, cinfo = .recInfo rv) → Q (r, ()) m) →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ {H R A F d k ci cinfo m} {Q : Post t1}, invMs H R A F d k m →
    LiveCInfoIn H ci cinfo → RcReachMs R_env R H ci →
    (∀ v, RcReachMs R_env R H v →
      (∀ dv, cinfo = .defnInfo dv → LiveDefnValIn H v dv) →
      (∀ iv, cinfo = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ cv, cinfo = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ rv, cinfo = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m) →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  defnValSafety_ok : ∀ {H R A F d k dvP dv m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveDefnValIn H dvP dv → (∀ r, Q (r, ()) m) →
    Γext "lk_defn_val_safety" t1 [i32] (dvP, ()) m Q (fun _ _ _ _ => False)
  inductValCtors_ok : ∀ {H R A F d k ivP iv m} {Q : Post t1}, invMs H R A F d k m →
    LiveInductValIn H ivP iv → RcReachMs R_env R H ivP →
    (∀ cs, LiveLpsIn H cs iv.ctors → RcReachMs R_env R H cs → Q (cs, ()) m) →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasProj_ok : ∀ {H R A F d k ivP iv m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveInductValIn H ivP iv → (∀ r, Q (r, ()) m) →
    Γext "lk_induct_val_has_projections" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValNparams_ok : ∀ {H R A F d k ivP iv m} {Q : Post t1}, invMs H R A F d k m →
    LiveInductValIn H ivP iv → RcReachMs R_env R H ivP →
    (∀ r, LiveNatIn H r iv.numParams → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_induct_val_nparams" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasEta_ok : ∀ {H R A F d k ivP iv m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveInductValIn H ivP iv → (∀ r, Q (r, ()) m) →
    Γext "lk_induct_val_has_eta" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  inductValHasLargeElim_ok : ∀ {H R A F d k ivP iv m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveInductValIn H ivP iv → (∀ r, Q (r, ()) m) →
    Γext "lk_induct_val_has_large_elim" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  ctorValInduct_ok : ∀ {H R A F d k cvP cv m} {Q : Post t1}, invMs H R A F d k m →
    LiveCtorValIn H cvP cv → RcReachMs R_env R H cvP →
    (∀ nm, LiveNameIn H nm cv.induct → RcReachMs R_env R H nm → Q (nm, ()) m) →
    Γext "lk_ctor_val_induct" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNparams_ok : ∀ {H R A F d k cvP cv m} {Q : Post t1}, invMs H R A F d k m →
    LiveCtorValIn H cvP cv → RcReachMs R_env R H cvP →
    (∀ r, LiveNatIn H r cv.numParams → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_ctor_val_nparams" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorValNfields_ok : ∀ {H R A F d k cvP cv m} {Q : Post t1}, invMs H R A F d k m →
    LiveCtorValIn H cvP cv → RcReachMs R_env R H cvP →
    (∀ r, LiveNatIn H r cv.numFields → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_ctor_val_nfields" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  ctorGet_inductCval_ok : ∀ {H R A F d k ivP iv m} {Q : Post t1}, invMs H R A F d k m →
    LiveInductValIn H ivP iv → RcReachMs R_env R H ivP →
    (∀ cv, LkConstantVal.Realizes H LkPersistMap.empty iv.toConstantVal cv →
      RcReachMs R_env R H cv → Q (cv, ()) m) →
    Γext "lk_ctor_get" [i64, i32] t1 (ivP, 0#32, ()) m Q (fun _ _ _ _ => False)
  cvalName_ok : ∀ {H R A F d k cvP cv m} {Q : Post t1}, invMs H R A F d k m →
    LkConstantVal.Realizes H LkPersistMap.empty cv cvP → RcReachMs R_env R H cvP →
    (∀ nm, LiveNameIn H nm cv.name → RcReachMs R_env R H nm → Q (nm, ()) m) →
    Γext "lk_cval_name" t1 t1 (cvP, ()) m Q (fun _ _ _ _ => False)
  recValRules_ok : ∀ {H R A F d k rvP rv m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → RcReachMs R_env R H rvP →
    (∀ rs, LiveRecRulesIn H rs rv.rules → RcReachMs R_env R H rs → Q (rs, ()) m) →
    Γext "lk_rec_val_rules" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValMajorInduct_ok : ∀ {H R A F d k rvP rv m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → RcReachMs R_env R H rvP →
    (∀ nm nmN, LiveNameIn H nm nmN → Q (nm, ()) m) →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValMajorIdx_ok : ∀ {H R A F d k rvP rv m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv →
    (∀ idx, (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 →
      idx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices) → Q (idx, ()) m) →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValK_ok : ∀ {H R A F d k rvP rv m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → (∀ r, Q (r, ()) m) →
    Γext "lk_rec_val_k" t1 [i32] (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNparams_ok : ∀ {H R A F d k rvP rv m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → RcReachMs R_env R H rvP →
    (∀ r, LiveNatIn H r rv.numParams → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_rec_val_nparams" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNmotives_ok : ∀ {H R A F d k rvP rv m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → RcReachMs R_env R H rvP →
    (∀ r, LiveNatIn H r rv.numMotives → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_rec_val_nmotives" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  recValNminors_ok : ∀ {H R A F d k rvP rv m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → RcReachMs R_env R H rvP →
    (∀ r, LiveNatIn H r rv.numMinors → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_rec_val_nminors" t1 t1 (rvP, ()) m Q (fun _ _ _ _ => False)
  getRecRuleFor_ok : ∀ {H R A F d k rvP rv major majorE m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecValIn H rvP rv → RcReachMs R_env R H rvP → LiveExprIn H major majorE →
    (∀ rule, (rule ≠ 0#64 → ∃ rl, LiveRecRuleIn H rule rl ∧ RcReachMs R_env R H rule) →
      Q (rule, ()) m) →
    Γext "lk_tc_get_rec_rule_for" t3 t1 (tc, rvP, major, ()) m Q (fun _ _ _ _ => False)
  recRuleNfields_ok : ∀ {H R A F d k rlP rl m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecRuleIn H rlP rl → RcReachMs R_env R H rlP →
    (∀ r, LiveNatIn H r rl.nfields → RcReachMs R_env R H r → Q (r, ()) m) →
    Γext "lk_rec_rule_nfields" t1 t1 (rlP, ()) m Q (fun _ _ _ _ => False)
  recRuleRhs_ok : ∀ {H R A F d k rlP rl m} {Q : Post t1}, invMs H R A F d k m →
    LiveRecRuleIn H rlP rl → RcReachMs R_env R H rlP →
    (∀ rhs, LiveExprIn H rhs rl.rhs → RcReachMs R_env R H rhs → Q (rhs, ()) m) →
    Γext "lk_rec_rule_rhs" t1 t1 (rlP, ()) m Q (fun _ _ _ _ => False)
  rhCompare_ok : ∀ {H R A F d k a rhA b rhB m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveRhIn H a rhA → LiveRhIn H b rhB → (∀ r, Q (r, ()) m) →
    Γext "lk_rh_compare" t2 [i32] (a, b, ()) m Q (fun _ _ _ _ => False)
  rhIsRegular_ok : ∀ {H R A F d k a rhA m} {Q : Post [i32]}, invMs H R A F d k m →
    LiveRhIn H a rhA → (∀ r, Q (r, ()) m) →
    Γext "lk_rh_is_regular" t1 [i32] (a, ()) m Q (fun _ _ _ _ => False)

/-- Unified pure memory-safety lower-layer contract covering ALL externs of `lkTcFullRecMod`! -/
structure TcMemSafeLower (R_env : BitVec 64 → Nat) (rt pool st tc : BitVec 64) (M : Nat)
    (invMs : LkHeapMap → (BitVec 64 → Nat) → AllocMap → (Mem 64 → Prop) → Nat → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  inv : TcMsInvOps R_env rt pool st tc M invMs Γext
  vl : TcMsVecLctxOps R_env rt st tc invMs Γext
  expr : TcMsExprOps R_env rt pool tc invMs Γext
  env : TcMsEnvOps R_env rt pool st tc invMs Γext

/-! ## 5. Reusable Pure-Memory-Safety CPS Combinators (`ms*`) -/

theorem msFail {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k code e1 e2 nm m cont} (hm : invMs H R A F d k m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hk : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → cont ec m')
    (hcode : code ≠ 0#32 := by decide) :
    mTcFail (lkTcFullStepPrev Γext n) tc code e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallM hs.setErr_ok hm hcode he1 he2 hnm fun H' m' hext hm' => ?_
  obtain ⟨err, Re, hme⟩ := hs.inv_err hm'
  exact ⟨err, Re, hme, hk _ H' m' hext hm'⟩

theorem msErrCode {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k fb m cont} (hm : invMs H R A F d k m)
    (hk : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → cont ec m')
    (hfb : fb ≠ 0#32 := by decide) :
    mTcErrCode (lkTcFullStepPrev Γext n) tc fb cont m := by
  dsimp only [mTcErrCode]
  obtain ⟨err, Re, hme⟩ := hs.inv_err hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr]; exact hk err H m (LkHeapExt.refl H) hm
  · rw [ite_eq_right herr]; exact msFail hs hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hk hfb

theorem msEnsureErr {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k err m cont} (hm : invMs H R A F d k m)
    (hk : ∀ H' m', LkHeapExt H H' → invMs H' R A F d k m' → cont m') :
    mTcEnsureErr (lkTcFullStepPrev Γext n) tc err cont m := by
  dsimp only [mTcEnsureErr]
  obtain ⟨cur, Re, hme⟩ := hs.inv_err hm
  refine ⟨cur, Re, hme, ?_⟩; dsimp only
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc]
    ecallM hs.setErr_ok hm hc.2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H' m' hext hm' =>
      hk H' m' hext hm'
  · rw [ite_eq_right hc]; exact hk H m (LkHeapExt.refl H) hm

theorem msAdoptExpr {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k raw m onErr onOk}
    (hm : invMs H (if raw = 0#64 then R else rcAdd1 R raw) A F d k m)
    (hE : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : raw ≠ 0#64 → invMs H (rcAdd1 R raw) A F d k m → onOk raw m) :
    mAdoptExpr (lkTcFullStepPrev Γext n) tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; rw [ite_eq_left hr] at hm
    exact msFail hs hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hE
  · rw [ite_eq_right hr]; rw [ite_eq_right hr] at hm
    exact hO hr hm

theorem msAdoptTcRes {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k raw m onErr onOk}
    (hm : invMs H (if raw = 0#64 then R else rcAdd1 R raw) A F d k m)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : raw ≠ 0#64 → invMs H (rcAdd1 R raw) A F d k m → onOk raw m) :
    mAdoptTcRes (lkTcFullStepPrev Γext n) rt tc raw onErr onOk m := by
  dsimp only [mAdoptTcRes]
  obtain ⟨err, Re, hme⟩ := hs.inv_err hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]; rw [ite_eq_right hr] at hm
      ecallM hs.dec_ok hm fun _ H1 m1 hst1 hm1 => ?_
      obtain ⟨err1, Re1, hme1⟩ := hs.inv_err hm1
      exact ⟨err1, Re1, hme1, hE err1 H1 m1 hst1 hm1⟩
    · rw [ite_eq_right hr]; have hr0 : raw = 0#64 := Decidable.of_not_not hr
      rw [ite_eq_left hr0] at hm
      exact hE err H m (msStep_refl R_env R H) hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm
      exact msFail hs hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hext hm1 =>
        hE ec H1 m1 (msStep_of_heapExt hext) hm1
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm; exact hO hr0 hm

theorem msAdoptTcOptRes {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k raw m onErr onNone onSome}
    (hm : invMs H (if raw = 0#64 then R else rcAdd1 R raw) A F d k m)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hN : ∀ m', invMs H R A F d k m' → onNone m')
    (hS : raw ≠ 0#64 → invMs H (rcAdd1 R raw) A F d k m → onSome raw m) :
    mAdoptTcOptRes (lkTcFullStepPrev Γext n) rt tc raw onErr onNone onSome m := by
  dsimp only [mAdoptTcOptRes]
  obtain ⟨err, Re, hme⟩ := hs.inv_err hm
  refine ⟨err, Re, hme, ?_⟩; dsimp only
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]; rw [ite_eq_right hr] at hm
      ecallM hs.dec_ok hm fun _ H1 m1 hst1 hm1 => ?_
      obtain ⟨err1, Re1, hme1⟩ := hs.inv_err hm1
      exact ⟨err1, Re1, hme1, hE err1 H1 m1 hst1 hm1⟩
    · rw [ite_eq_right hr]; have hr0 : raw = 0#64 := Decidable.of_not_not hr
      rw [ite_eq_left hr0] at hm
      exact hE err H m (msStep_refl R_env R H) hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm; exact hN m hm
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm; exact hS hr0 hm

theorem msDec1N {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k m cont} : ∀ (cnt : Nat), invMs H R A F d k m →
    (∀ m', invMs H R A F d k m' → cont m') →
    cDec1N (lkTcFullStepPrev Γext n) rt cnt cont m
  | 0, hm, hk => hk m hm
  | c + 1, hm, hk => by
    dsimp only [cDec1N]
    ecallM hs.dec_scalar_ok hm fun _ m' hm' => msDec1N hs c hm' hk

theorem msRecDepthExit {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {H R A F d k m cont} (hm : invMs H R A F d k m)
    (hk : ∀ m', invMs H R A F d k m' → cont m') :
    scopedRecDepthExit tc cont m := by
  obtain ⟨rd, R1, hm1, hupd⟩ := hs.inv_rec_exit hm
  exact ⟨rd, R1, hm1, fun m' hm' => hk m' (hupd m' hm')⟩

theorem msWrapExpE {R_env rt pool st tc M invMs Γext fn as mkArgs n j H R A F d k m Q}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hfn : fn ∈ lkTcFullRecMod.fns) (has : fn.as = as) (hrs : fn.rs = tExpE)
    (hle : j ≤ n) (hm : invMs H R A F d k m)
    (hcall : ∀ Q',
      (∀ ok r err H' m', MsStep R_env R H H' →
        invMs H' (if ok = true then rcAdd1 R r else R) A F d k m' →
        (ok = true → ∃ rE, LiveExprIn H' r rE) → Q' (ok, r, err, ()) m') →
      lkTcFullRecEnv Γext j fn.name as tExpE (mkArgs rt) m Q' (fun _ _ _ _ => False))
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    cWrapExpE (lkTcFullStepPrev Γext n) fn.name as tc mkArgs m Q (fun _ _ _ _ => False) := by
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hsig : (fn.name, as, tExpE) ∈ lkTcFullRecMod.fns.map Fn.sig := by
    rw [← has, ← hrs]; exact List.mem_map_of_mem hfn
  refine cCall_intro (Or.inl ⟨hsig, (lkTcFullRecBelow_iff Γext (n + 1) _ _ _ _ _ _ _).mpr
    ⟨j, Nat.lt_succ_of_le hle, hcall _ fun ok r err H' m' hst hm' hres => ?_⟩⟩)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true] at hm' ⊢
    exact msEnsureErr hs hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_trans (hs.inv_noDangling hm) (fun q hq => hs.inv_live_R hm hq) hst
        (msStep_of_heapExt hext)) (by simp [hm'']) fun h => absurd rfl h
  · simp only [↓reduceIte, Bool.true_eq_false] at hm' ⊢
    obtain ⟨rE, hrE⟩ := hres rfl
    have hr0 : r ≠ 0#64 := liveExprIn_ne_zero hrE
    ecallM hs.dec_scalar_ok hm' fun _ m'' hm'' =>
      hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hm'') fun _ => ⟨rE, hrE⟩

theorem msWrapExpOE {R_env rt pool st tc M invMs Γext fn as mkArgs n j H R A F d k m Q}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hfn : fn ∈ lkTcFullRecMod.fns) (has : fn.as = as) (hrs : fn.rs = tExpOE)
    (hle : j ≤ n) (hm : invMs H R A F d k m)
    (hcall : ∀ Q',
      (∀ ok hv r err H' m', MsStep R_env R H H' →
        invMs H' (if ok = true ∧ hv = true then rcAdd1 R r else R) A F d k m' →
        (ok = true → hv = true → ∃ rE, LiveExprIn H' r rE) → Q' (ok, hv, r, err, ()) m') →
      lkTcFullRecEnv Γext j fn.name as tExpOE (mkArgs rt) m Q' (fun _ _ _ _ => False))
    (hQ : ∀ r H' m', MsStep R_env R H H' →
      invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    cWrapExpOE (lkTcFullStepPrev Γext n) fn.name as tc mkArgs m Q (fun _ _ _ _ => False) := by
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hsig : (fn.name, as, tExpOE) ∈ lkTcFullRecMod.fns.map Fn.sig := by
    rw [← has, ← hrs]; exact List.mem_map_of_mem hfn
  refine cCall_intro (Or.inl ⟨hsig, (lkTcFullRecBelow_iff Γext (n + 1) _ _ _ _ _ _ _).mpr
    ⟨j, Nat.lt_succ_of_le hle, hcall _ fun ok hv r err H' m' hst hm' hres => ?_⟩⟩)
  cases ok
  · simp only [↓reduceIte, Bool.false_eq_true, false_and] at hm' ⊢
    exact msEnsureErr hs hm' fun H'' m'' hext hm'' =>
      hQ 0#64 H'' m'' (msStep_trans (hs.inv_noDangling hm) (fun q hq => hs.inv_live_R hm hq) hst
        (msStep_of_heapExt hext)) (by simp [hm'']) fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte, true_and] at hm' ⊢
    cases hv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
      exact hQ 0#64 H' m' hst (by simp [hm']) fun h => absurd rfl h
    · simp only [↓reduceIte] at hm' ⊢
      obtain ⟨rE, hrE⟩ := hres rfl rfl
      have hr0 : r ≠ 0#64 := liveExprIn_ne_zero hrE
      ecallM hs.dec_scalar_ok hm' fun _ m'' hm'' =>
        hQ r H' m'' hst (by rw [ite_eq_right hr0]; exact hm'') fun _ => ⟨rE, hrE⟩

theorem msWrapExpB {R_env rt pool st tc M invMs Γext fn as mkArgs n j H R A F d k m Q}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hfn : fn ∈ lkTcFullRecMod.fns) (has : fn.as = as) (hrs : fn.rs = tExpB)
    (hle : j ≤ n) (hm : invMs H R A F d k m)
    (hcall : ∀ Q',
      (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q' (ok, eq, err, ()) m') →
      lkTcFullRecEnv Γext j fn.name as tExpB (mkArgs rt) m Q' (fun _ _ _ _ => False))
    (hQ : ∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') :
    cWrapExpB (lkTcFullStepPrev Γext n) fn.name as tc mkArgs m Q (fun _ _ _ _ => False) := by
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hsig : (fn.name, as, tExpB) ∈ lkTcFullRecMod.fns.map Fn.sig := by
    rw [← has, ← hrs]; exact List.mem_map_of_mem hfn
  refine cCall_intro (Or.inl ⟨hsig, (lkTcFullRecBelow_iff Γext (n + 1) _ _ _ _ _ _ _).mpr
    ⟨j, Nat.lt_succ_of_le hle, hcall _ fun ok eq err H' m' hst hm' => ?_⟩⟩)
  cases ok
  · simp only [↓reduceIte]
    exact msEnsureErr hs hm' fun H'' m'' hext hm'' =>
      hQ 2#32 H'' m'' (msStep_trans (hs.inv_noDangling hm) (fun q hq => hs.inv_live_R hm hq) hst
        (msStep_of_heapExt hext)) hm''
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact hQ (if eq = true then 1#32 else 0#32) H' m' hst hm'

theorem msWrapExpB_fuel {R_env rt pool st tc M invMs Γext fn as mkArgs n j H R A F d k m Q}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    (hfn : fn ∈ lkTcFullRecMod.fns) (has : fn.as = as) (hrs : fn.rs = tExpB)
    (hle : j ≤ n) (hm : invMs H R A F d k m)
    (hcall : ∀ Q',
      (∀ ok eq err H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
        (ok = true → ∃ k' < k, invMs H' R A F d k' m') → Q' (ok, eq, err, ()) m') →
      lkTcFullRecEnv Γext j fn.name as tExpB (mkArgs rt) m Q' (fun _ _ _ _ => False))
    (hQ : ∀ res H' m', MsStep R_env R H H' → invMs H' R A F d k m' →
      (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') :
    cWrapExpB (lkTcFullStepPrev Γext n) fn.name as tc mkArgs m Q (fun _ _ _ _ => False) := by
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, rt, R2, h2, ?_⟩
  have hsig : (fn.name, as, tExpB) ∈ lkTcFullRecMod.fns.map Fn.sig := by
    rw [← has, ← hrs]; exact List.mem_map_of_mem hfn
  refine cCall_intro (Or.inl ⟨hsig, (lkTcFullRecBelow_iff Γext (n + 1) _ _ _ _ _ _ _).mpr
    ⟨j, Nat.lt_succ_of_le hle, hcall _ fun ok eq err H' m' hst hm' hlt => ?_⟩⟩)
  cases ok
  · simp only [↓reduceIte]
    exact msEnsureErr hs hm' fun H'' m'' hext hm'' =>
      hQ 2#32 H'' m'' (msStep_trans (hs.inv_noDangling hm) (fun q hq => hs.inv_live_R hm hq) hst
        (msStep_of_heapExt hext)) hm'' fun h => absurd rfl h
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact hQ (if eq = true then 1#32 else 0#32) H' m' hst hm' fun _ => hlt rfl

theorem msScopedLctxEnter {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k m cont} (hm : invMs H R A F d k m)
    (hk : ∀ sh sn H1 m1, LkHeapExt H H1 →
      invMs H1 (rcAdd1 R sh) A F d k m1 →
      (∀ H' R' d' k' m', MsStep R_env (rcAdd1 (fun _ => 0) sh) H1 H' →
        invMs H' (rcAdd1 R' sh) A F d' k' m' →
        ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
            invMs H' (rcAdd1 R' cur) A F d k' m'') →
      cont sh sn m1) :
    mScopedLctxEnter (lkTcFullStepPrev Γext n) tc cont m := by
  obtain ⟨sh, sn, R1, hm1, hsh, hrest⟩ := hs.inv_lctx_save hm
  refine ⟨sh, sn, R1, hm1, ?_⟩
  ecallM hs.inc_ok hm (liveLctxMemSafe_liveObjAtH hsh) fun H1 m1 hext1 hm1' =>
    hk sh sn H1 m1 hext1 hm1' fun H' R' d' k' m' hst hm' =>
      hrest H' R' d' k' m' (msStep_trans (hs.inv_noDangling hm)
        (fun q hq => by
          by_cases hqs : q = sh
          · rw [hqs]; exact liveLctxMemSafe_liveObjAtH hsh
          · exact hs.inv_live_R hm (by
              dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢
              simp only [hqs, ↓reduceIte] at hq; omega))
        (msStep_of_heapExt hext1) hst) hm'

theorem msScopedLctxExit {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H0 H1 R0 R A F d d' k sh sn m cont}
    (hrest : ∀ H' R' d1 k' m', MsStep R_env (rcAdd1 (fun _ => 0) sh) H0 H' →
      invMs H' (rcAdd1 R' sh) A F d1 k' m' →
      ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
          invMs H' (rcAdd1 R' cur) A F d k' m'')
    (hst : MsStep R_env (rcAdd1 R0 sh) H0 H1)
    (hm : invMs H1 (rcAdd1 R sh) A F d' k m)
    (hk : ∀ H2 m2, MsStep R_env R H1 H2 → invMs H2 R A F d k m2 → cont m2) :
    mScopedLctxExit (lkTcFullStepPrev Γext n) rt tc sh sn cont m := by
  obtain ⟨cur, oldN, R2, hm2, hupd⟩ :=
    hrest H1 R d' k m (msStep_weaken (fun p => by simp only [rcAdd1]; omega) hst) hm
  refine ⟨cur, oldN, R2, hm2, fun m' hm' => ?_⟩
  ecallM hs.dec_ok (hupd m' hm') fun _ H2 m2 hst2 hm2' => hk H2 m2 hst2 hm2'

theorem msCollectAppArgs {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k e eE m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hOom : ∀ m1, invMs H R A F d k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz hd hdE capB ptrs m1,
      hd ≠ 0#64 → ptrs.length = sz.toNat → sz.toNat ≤ 0x01000000 →
      (data = 0#64 → sz = 0#64 ∧ capB = 0 ∧ ptrs = []) →
      (data ≠ 0#64 → BufTok A data capB ptrs) →
      LiveExprIn H hd hdE → RcReachMs R_env R H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m1 →
      cont data sz hd m1) :
    collectAppArgsSpec (lkTcFullStepPrev Γext n) rt e cont m := by
  dsimp only [collectAppArgsSpec]
  ecallM hs.expr.getAppNumArgs_ok hm he fun sz hszEq _ _ _ => ?_; dsimp only
  have he0 : e ≠ 0#64 := liveExprIn_ne_zero he
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0]; subst hsz0
    exact hOk 0#64 0#64 e eE 0 [] m he0 rfl (by decide) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun h => absurd rfl h) he hRe (fun _ h => by cases h) (by simpa [bufA, bufF] using hm)
  · rw [ite_eq_right hsz0]
    ecallM hs.vl.u64VecAlloc_fresh_ok hm hsz0 fun raw m1 hres => ?_; dsimp only
    rcases hres with ⟨rfl, hm1⟩ | ⟨capB, old, hraw0, holdLen, hszLe, htok, hm1⟩
    · rw [ite_eq_left rfl]; exact hOom m1 hm1
    · rw [ite_eq_right hraw0]
      ecallM hs.vl.u64VecFillFwd_ok hm1 he hRe hraw0 holdLen hszEq hszLe
        fun hd hdE ptrs m2 hlen hhd hRhd hptrs hm2 =>
        hOk raw sz hd hdE capB ptrs m2 (liveExprIn_ne_zero hhd) hlen hszLe
          (fun h => absurd h hraw0)
          (fun _ => fun hr => by
            have ⟨h1, h2, h3, h4⟩ := htok hr; exact ⟨h1, h2, by rwa [hlen, ← holdLen], h4⟩)
          hhd hRhd hptrs hm2

theorem msObjVecPushExpr {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A_base F_base A F d k data sz cap capB ptrs o m cont}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : invMs H (rcAdd1 (rcAddList R ptrs) o) A F d k m)
    (hFail : ∀ H1 m1, MsStep R_env (rcAddList R ptrs) H H1 →
      invMs H1 (rcAddList R ptrs) A F d k m1 → cont data sz cap 0#32 m1)
    (hOk : ∀ data' cap' capB' A' F' m1,
      ObjVecTok A_base F_base data' (sz + 1#64) cap' capB' (ptrs ++ [o]) A' F' →
      invMs H (rcAddList R (ptrs ++ [o])) A' F' d k m1 → cont data' (sz + 1#64) cap' 1#32 m1) :
    mObjVecPushExpr (lkTcFullStepPrev Γext n) rt data sz cap o cont m := by
  dsimp only [mObjVecPushExpr]
  have hStore : ∀ dat c cB A1 F1 m1,
      ObjVecTok A_base F_base dat sz c cB ptrs A1 F1 → sz.toNat < c.toNat →
      invMs H (rcAdd1 (rcAddList R ptrs) o) A1 F1 d k m1 →
      mWr64 (dat + sz * 8#64) o (cDec (lkTcFullStepPrev Γext n) rt 1#64
        (cont dat (sz + 1#64) c 1#32)) m1 := by
    intro dat c cB A1 F1 m1 ht hlt hm1
    obtain ⟨old, R1, hmW, hupd⟩ := hs.inv.inv_objVec_wr64 o ht hlt hm1
    refine ⟨old, R1, hmW, fun m2 hm2 => ?_⟩
    obtain ⟨A', F', ht', hm2'⟩ := hupd m2 hm2
    ecallM hs.inv.dec_scalar_ok hm2' fun _ m3 hm3 =>
      hOk dat c cB A' F' m3 ht' (hs.inv.inv_R_eq (rcAddList_append_singleton R ptrs o).symm hm3)
  have hDrop : ∀ m1, invMs H (rcAdd1 (rcAddList R ptrs) o) A F d k m1 →
      cDec (lkTcFullStepPrev Γext n) rt o (cDec (lkTcFullStepPrev Γext n) rt 1#64
        (cont data sz cap 0#32)) m1 := by
    intro m1 hm1
    ecallM hs.inv.dec_ok hm1 fun _ H1 m2 hst hm2 => by
      ecallM hs.inv.dec_scalar_ok hm2 fun _ m3 hm3 => hFail H1 m3 hst hm3
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc]
    have hcapLe : cap.toNat ≤ 0x01000000 := htok.2.2.1
    have hwant : (cap + 1#64).toNat = cap.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hult : cap.ult (sz + 1#64) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, hsc, hwant]; omega
    rw [ite_eq_right (by rw [hult]; decide)]
    ecallM hs.vl.vecNextCap_ok hm fun ncap hncap => ?_; dsimp only
    by_cases hn0 : ncap = 0#64
    · rw [ite_eq_left hn0]; exact hDrop m hm
    · rw [ite_eq_right hn0]
      obtain ⟨hge, hmax⟩ := hncap hn0
      have hltN : sz.toNat < ncap.toNat := by rw [hsc] at hge ⊢; rw [hwant] at hge; omega
      ecallM hs.vl.u64VecAlloc_objVec_ok htok hm hltN hmax fun raw m1 hres => ?_; dsimp only
      rcases hres with ⟨rfl, hm1⟩ | ⟨capB', A', F', hraw0, htok', hm1⟩
      · rw [ite_eq_left rfl]; exact hDrop m1 hm1
      · rw [ite_eq_right hraw0]; exact hStore raw ncap capB' A' F' m1 htok' hltN hm1
  · rw [ite_eq_right hsc]
    have hlt : sz.toNat < cap.toNat := by
      have hle := htok.2.1
      have hne : sz.toNat ≠ cap.toNat := fun h => hsc (BitVec.eq_of_toNat_eq h)
      omega
    exact hStore data cap capB A F m htok hlt hm

theorem msTcFindCinfo {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k nm nmN m cont} (hm : invMs H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hk : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs R_env R H ci) →
      cont ci m) :
    mTcFindCinfo (lkTcFullStepPrev Γext n) tc nm cont m := by
  dsimp only [mTcFindCinfo]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨envP, R4, h4, henv0⟩⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  rw [ite_eq_right henv0]
  refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
  ecallM hs.env.envFind_ok hm ⟨R4, h4⟩ hnm fun ci hci =>
    hk ci fun h0 => let ⟨ciV, hL, hR, _⟩ := hci h0; ⟨ciV, hL, hR⟩

theorem msTcFindCinfoArity {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k nm nmN m cont} (hm : invMs H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hk : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs R_env R H ci ∧
      (∀ rv, cinfo = .recInfo rv →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)) →
      cont ci m) :
    mTcFindCinfo (lkTcFullStepPrev Γext n) tc nm cont m := by
  dsimp only [mTcFindCinfo]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨envP, R4, h4, henv0⟩⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  rw [ite_eq_right henv0]
  refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
  ecallM hs.env.envFind_ok hm ⟨R4, h4⟩ hnm hk

theorem msInferFindCinfo {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k nm nmN m cont} (hm : invMs H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hk : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs R_env R H ci) →
      cont ci m) :
    inferTcFindCinfo (lkTcFullStepPrev Γext n) tc nm cont m := by
  dsimp only [inferTcFindCinfo]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨envP, R4, h4, henv0⟩⟩ := hs.inv.inv_ptrs hm
  refine ⟨st, R1, h1, envP, R4, h4, ?_⟩; dsimp only
  rw [ite_eq_left henv0]
  refine ⟨rt, R2, h2, pool, R3, h3, ?_⟩
  ecallM hs.env.envFind_ok hm ⟨R4, h4⟩ hnm fun ci hci =>
    hk ci fun h0 => let ⟨ciV, hL, hR, _⟩ := hci h0; ⟨ciV, hL, hR⟩

theorem msNameEq {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k a nmA b nmB m cont} (hm : invMs H R A F d k m)
    (ha : LiveNameIn H a nmA) (hb : LiveNameIn H b nmB) (hk : ∀ eq : Bool, cont eq m) :
    mNameEq (lkTcFullStepPrev Γext n) pool a b cont m := by
  dsimp only [mNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; exact hk true
  · rw [ite_eq_right hab]; ecallM hs.expr.nameEq_ok hm ha hb fun r => hk (decide (r ≠ 0#32))

theorem msInferNameEq {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k a nmA b nmB m cont} (hm : invMs H R A F d k m)
    (ha : LiveNameIn H a nmA) (hb : LiveNameIn H b nmB) (hk : ∀ eq : Bool, cont eq m) :
    inferNameEq (lkTcFullStepPrev Γext n) pool a b cont m := by
  dsimp only [inferNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; exact hk true
  · rw [ite_eq_right hab]; ecallM hs.expr.nameEq_ok hm ha hb fun r => hk (decide (r ≠ 0#32))

theorem msPsetContains {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k ps a aE b bE m onErr onOk} (hm : invMs H R A F d k m)
    (hps : ps = st + 160#64 ∨ ps = st + 184#64)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hE : ∀ ec H' m', LkHeapExt H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ b m', invMs H R A F d k m' → onOk b m') :
    mTcPsetContains (lkTcFullStepPrev Γext n) rt tc ps a b onErr onOk m := by
  dsimp only [mTcPsetContains]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  ecallM hs.psetContains_ok hm hps ha hb fun r m1 hm1 => ?_; dsimp only
  by_cases hr : r = 2#32
  · rw [ite_eq_left hr]; exact msFail hs hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hE
  · rw [ite_eq_right hr]; exact hO (decide (r ≠ 0#32)) m1 hm1

theorem msPsetInsert {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k ps a aE b bE m onErr onOk} (hm : invMs H R A F d k m)
    (hps : ps = st + 160#64 ∨ ps = st + 184#64)
    (ha : LiveExprIn H a aE) (hRa : RcReachMs R_env R H a)
    (hb : LiveExprIn H b bE) (hRb : RcReachMs R_env R H b)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onOk m') :
    mTcPsetInsert (lkTcFullStepPrev Γext n) rt tc ps a b onErr onOk m := by
  dsimp only [mTcPsetInsert]
  obtain ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := hs.inv_ptrs hm
  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
  ecallM hs.psetInsert_ok hm hps ha hRa hb hRb fun r H1 m1 hst1 hm1 => ?_; dsimp only
  by_cases hr : r = 2#32
  · rw [ite_eq_left hr]
    exact msFail hs hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hext hm2 =>
      hE ec H2 m2 (msStep_trans (hs.inv_noDangling hm) (fun q hq => hs.inv_live_R hm hq) hst1
        (msStep_of_heapExt hext)) hm2
  · rw [ite_eq_right hr]; exact hO H1 m1 hst1 hm1

theorem msLevelListEquiv {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k a aL b bL m onErr onOk} (hm : invMs H R A F d k m)
    (ha : LiveLevelsIn H a aL) (hRa : RcReachMs R_env R H a)
    (hb : LiveLevelsIn H b bL) (hRb : RcReachMs R_env R H b)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ eq H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onOk eq m') :
    mTcLevelListEquiv (lkTcFullStepPrev Γext n) tc a b onErr onOk m := by
  dsimp only [mTcLevelListEquiv]
  ecallM hs.expr.levelListEquiv_ok hm ha hRa hb hRb fun r H1 m1 hst1 hm1 => ?_; dsimp only
  by_cases hr : r = 2#32
  · rw [ite_eq_left hr]
    exact msErrCode hs.inv hm1 fun ec H2 m2 hext hm2 =>
      hE ec H2 m2 (msStep_trans (hs.inv.inv_noDangling hm) (fun q hq => hs.inv.inv_live_R hm hq)
        hst1 (msStep_of_heapExt hext)) hm2
  · rw [ite_eq_right hr]; exact hO (decide (r = 1#32)) H1 m1 hst1 hm1

theorem msLctxMkLambda {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A_base F_base A F d k data sz cap capB ptrs body bodyE m onErr onOk}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F) (hm : invMs H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE ∧ RcReachMs R_env R H p)
    (hbody : LiveExprIn H body bodyE) (hRb : RcReachMs R_env R H body)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ lam lamE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R lam) A F d k m' →
      LiveExprIn H' lam lamE → onOk lam m') :
    mTcLctxMkLambda (lkTcFullStepPrev Γext n) rt tc sz data body onErr onOk m := by
  dsimp only [mTcLctxMkLambda]
  ecallM hs.vl.lctxMkLambda_ok htok hm (fun p hp => let ⟨eE, h1, _⟩ := hptrs p hp; ⟨eE, h1⟩)
    hbody hRb fun lam H1 m1 hst1 hm1 hlam => ?_; dsimp only
  by_cases hl0 : lam = 0#64
  · rw [ite_eq_left hl0]; rw [ite_eq_left hl0] at hm1
    have hptrs1 : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H1 p eE := fun p hp =>
      let ⟨eE, heE, hRp⟩ := hptrs p hp
      ⟨eE, liveExprIn_msStep hst1 hRp heE⟩
    have hbody1 : LiveExprIn H1 body bodyE := liveExprIn_msStep hst1 hRb hbody
    ecallM hs.vl.lctxValidateFvars_ok htok hm1 hptrs1 fun ok m2 hm2 => ?_; dsimp only
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0]
      exact msFail hs.inv hm2 (liveExprIn_liveObjAtH hbody1) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m3 hext hm3 =>
          hE ec H2 m3 (msStep_trans (hs.inv.inv_noDangling hm)
            (fun q hq => hs.inv.inv_live_R hm hq) hst1 (msStep_of_heapExt hext)) hm3
    · rw [ite_eq_right hok0]
      exact msFail hs.inv hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m3 hext hm3 =>
        hE ec H2 m3 (msStep_trans (hs.inv.inv_noDangling hm)
          (fun q hq => hs.inv.inv_live_R hm hq) hst1 (msStep_of_heapExt hext)) hm3
  · rw [ite_eq_right hl0]; rw [ite_eq_right hl0] at hm1
    obtain ⟨lamE, hlamE⟩ := hlam hl0
    exact hO lam lamE H1 m1 hst1 hm1 hlamE

theorem msInferLctxMkPi {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A_base F_base A F d k data sz cap capB ptrs body bodyE remDead m onErr onOk}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F) (hm : invMs H R A F d k m)
    (hptrs : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H p eE ∧ RcReachMs R_env R H p)
    (hbody : LiveExprIn H body bodyE) (hRb : RcReachMs R_env R H body)
    (hE : ∀ ec H' m', MsStep R_env R H H' → invMs H' R A F d k m' → onErr ec m')
    (hO : ∀ pi piE H' m', MsStep R_env R H H' → invMs H' (rcAdd1 R pi) A F d k m' →
      LiveExprIn H' pi piE → onOk pi m') :
    inferLctxMkPi (lkTcFullStepPrev Γext n) rt tc sz data body remDead onErr onOk m := by
  dsimp only [inferLctxMkPi]
  ecallM hs.vl.lctxMkPi_ok htok hm (fun p hp => let ⟨eE, h1, _⟩ := hptrs p hp; ⟨eE, h1⟩)
    hbody hRb fun pi H1 m1 hst1 hm1 hpi => ?_; dsimp only
  by_cases hp0 : pi = 0#64
  · rw [ite_eq_left hp0]; rw [ite_eq_left hp0] at hm1
    have hptrs1 : ∀ p ∈ ptrs, ∃ eE, LiveExprIn H1 p eE := fun p hp =>
      let ⟨eE, heE, hRp⟩ := hptrs p hp
      ⟨eE, liveExprIn_msStep hst1 hRp heE⟩
    have hbody1 : LiveExprIn H1 body bodyE := liveExprIn_msStep hst1 hRb hbody
    ecallM hs.vl.lctxValidateFvars_ok htok hm1 hptrs1 fun ok m2 hm2 => ?_; dsimp only
    by_cases hok0 : ok = 0#32
    · rw [ite_eq_left hok0]
      exact msFail hs.inv hm2 (liveExprIn_liveObjAtH hbody1) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m3 hext hm3 =>
          hE ec H2 m3 (msStep_trans (hs.inv.inv_noDangling hm)
            (fun q hq => hs.inv.inv_live_R hm hq) hst1 (msStep_of_heapExt hext)) hm3
    · rw [ite_eq_right hok0]
      exact msFail hs.inv hm2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m3 hext hm3 =>
        hE ec H2 m3 (msStep_trans (hs.inv.inv_noDangling hm)
          (fun q hq => hs.inv.inv_live_R hm hq) hst1 (msStep_of_heapExt hext)) hm3
  · rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hm1
    obtain ⟨piE, hpiE⟩ := hpi hp0
    exact hO pi piE H1 m1 hst1 hm1 hpiE

theorem msWhnfCollectAppRevArgs {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k e eE m cont} (hm : invMs H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hOom : ∀ m1, invMs H R A F d k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz hd hdE capB ptrs m1,
      hd ≠ 0#64 → ptrs.length = sz.toNat → sz.toNat ≤ 0x01000000 →
      ((∃ f a, eE = .app f a) → sz ≠ 0#64) →
      (data = 0#64 → sz = 0#64 ∧ capB = 0 ∧ ptrs = []) →
      (data ≠ 0#64 → BufTok A data capB ptrs) →
      LiveExprIn H hd hdE → RcReachMs R_env R H hd →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs R_env R H p) →
      invMs H R (bufA A data capB) (bufF data capB ptrs F) d k m1 →
      cont data sz hd m1) :
    whnfCollectAppRevArgs (lkTcFullStepPrev Γext n) rt e cont m := by
  dsimp only [whnfCollectAppRevArgs]
  ecallM hs.expr.getAppNumArgs_ok hm he fun sz hszEq _ _ hApp => ?_; dsimp only
  have he0 : e ≠ 0#64 := liveExprIn_ne_zero he
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0]; subst hsz0
    exact hOk 0#64 0#64 e eE 0 [] m he0 rfl (by decide) (fun h => hApp.mpr h)
      (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun h => absurd rfl h) he hRe (fun _ h => by cases h) (by simpa [bufA, bufF] using hm)
  · rw [ite_eq_right hsz0]
    ecallM hs.vl.u64VecAlloc_fresh_ok hm hsz0 fun raw m1 hres => ?_; dsimp only
    rcases hres with ⟨rfl, hm1⟩ | ⟨capB, old, hraw0, holdLen, hszLe, htok, hm1⟩
    · rw [ite_eq_left rfl]; exact hOom m1 hm1
    · rw [ite_eq_right hraw0]
      ecallM hs.vl.u64VecFillRev_ok hm1 he hRe hraw0 holdLen hszEq hszLe
        fun hd hdE ptrs m2 hlen hhd hRhd hptrs hm2 =>
        hOk raw sz hd hdE capB ptrs m2 (liveExprIn_ne_zero hhd) hlen hszLe (fun _ => hsz0)
          (fun h => absurd h hraw0)
          (fun _ => fun hr => by
            have ⟨h1, h2, h3, h4⟩ := htok hr; exact ⟨h1, h2, by rwa [hlen, ← holdLen], h4⟩)
          hhd hRhd hptrs hm2

theorem msInferLctxSave {R_env rt pool st tc M invMs Γext}
    (hs : TcMsInvOps R_env rt pool st tc M invMs Γext)
    {n H R A F d k m cont} (hm : invMs H R A F d k m)
    (hk : ∀ sh sn H1 m1, LkHeapExt H H1 →
      invMs H1 (rcAdd1 R sh) A F d k m1 →
      (∀ H' R' d' k' m', MsStep R_env (rcAdd1 R sh) H1 H' →
        invMs H' (rcAdd1 R' sh) A F d' k' m' →
        ∃ cur oldN R2, (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R2) m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R2) m'' →
            invMs H' (rcAdd1 R' cur) A F d k' m'') →
      cont sh sn m1) :
    inferLctxSave (lkTcFullStepPrev Γext n) tc cont m := by
  dsimp only [inferLctxSave]
  obtain ⟨sh, sn, R1, hm1, hsh, hrest⟩ := hs.inv_lctx_save hm
  refine ⟨sh, _, by fperm hm1, sn, _, by fperm hm1, ?_⟩
  ecallM hs.inc_ok hm (liveLctxMemSafe_liveObjAtH hsh) fun H1 m1 hext1 hm1' =>
    hk sh sn H1 m1 hext1 hm1' fun H' R' d' k' m' hst hm' =>
      hrest H' R' d' k' m' (msStep_trans (hs.inv_noDangling hm)
        (fun q hq => by
          by_cases hqs : q = sh
          · rw [hqs]; exact liveLctxMemSafe_liveObjAtH hsh
          · exact hs.inv_live_R hm (by
              dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢
              simp only [hqs, ↓reduceIte] at hq; omega))
        (msStep_of_heapExt hext1) (msStep_weaken (fun p => by simp only [rcAdd1]; omega) hst)) hm'

theorem msInferObjVecPush {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A_base F_base A F d k data sz cap capB ptrs o m onFail onOk}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (hm : invMs H (rcAdd1 (rcAddList R ptrs) o) A F d k m)
    (hFail : ∀ H1 m1, MsStep R_env (rcAddList R ptrs) H H1 →
      invMs H1 (rcAddList R ptrs) A F d k m1 → onFail data sz cap m1)
    (hOk : ∀ data' cap' capB' A' F' m1,
      ObjVecTok A_base F_base data' (sz + 1#64) cap' capB' (ptrs ++ [o]) A' F' →
      invMs H (rcAddList R (ptrs ++ [o])) A' F' d k m1 → onOk data' (sz + 1#64) cap' m1) :
    inferObjVecPush (lkTcFullStepPrev Γext n) rt data sz cap o onFail onOk m := by
  dsimp only [inferObjVecPush]
  have hStore : ∀ dat c cB A1 F1 m1,
      ObjVecTok A_base F_base dat sz c cB ptrs A1 F1 → sz.toNat < c.toNat →
      invMs H (rcAdd1 (rcAddList R ptrs) o) A1 F1 d k m1 →
      mWr64 (dat + sz * 8#64) o (onOk dat (sz + 1#64) c) m1 := by
    intro dat c cB A1 F1 m1 ht hlt hm1
    obtain ⟨old, R1, hmW, hupd⟩ := hs.inv.inv_objVec_wr64 o ht hlt hm1
    refine ⟨old, R1, hmW, fun m2 hm2 => ?_⟩
    obtain ⟨A', F', ht', hm2'⟩ := hupd m2 hm2
    exact hOk dat c cB A' F' m2 ht'
      (hs.inv.inv_R_eq (rcAddList_append_singleton R ptrs o).symm hm2')
  have hDrop : ∀ m1, invMs H (rcAdd1 (rcAddList R ptrs) o) A F d k m1 →
      cDec (lkTcFullStepPrev Γext n) rt o (onFail data sz cap) m1 := by
    intro m1 hm1
    ecallM hs.inv.dec_ok hm1 fun _ H1 m2 hst hm2 => hFail H1 m2 hst hm2
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc]
    have hcapLe : cap.toNat ≤ 0x01000000 := htok.2.2.1
    have hwant : (cap + 1#64).toNat = cap.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hule : (sz + 1#64).ule cap = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not, hsc, hwant]; omega
    rw [ite_eq_right (by rw [hule]; decide)]
    ecallM hs.vl.vecNextCap_ok hm fun ncap hncap => ?_; dsimp only
    by_cases hn0 : ncap = 0#64
    · rw [ite_eq_left hn0]; exact hDrop m hm
    · rw [ite_eq_right hn0]
      obtain ⟨hge, hmax⟩ := hncap hn0
      have hltN : sz.toNat < ncap.toNat := by rw [hsc] at hge ⊢; rw [hwant] at hge; omega
      ecallM hs.vl.u64VecAlloc_objVec_ok htok hm hltN hmax fun raw m1 hres => ?_; dsimp only
      rcases hres with ⟨rfl, hm1⟩ | ⟨capB', A', F', hraw0, htok', hm1⟩
      · rw [ite_eq_left rfl]; exact hDrop m1 hm1
      · rw [ite_eq_right hraw0]; exact hStore raw ncap capB' A' F' m1 htok' hltN hm1
  · rw [ite_eq_right hsc]
    have hlt : sz.toNat < cap.toNat := by
      have hle := htok.2.1
      have hne : sz.toNat ≠ cap.toNat := fun h => hsc (BitVec.eq_of_toNat_eq h)
      omega
    exact hStore data cap capB A F m htok hlt hm

theorem msWhnfFindCinfo {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k nm nmN m cont} (hm : invMs H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hk : ∀ ci, (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs R_env R H ci) →
      cont ci m) :
    whnfTcFindCinfo (lkTcFullStepPrev Γext n) tc nm cont m :=
  msInferFindCinfo hs hm hnm hk

theorem msWhnfNameEq {R_env rt pool st tc M invMs Γext}
    (hs : TcMemSafeLower R_env rt pool st tc M invMs Γext)
    {n H R A F d k a nmA b nmB m cont} (hm : invMs H R A F d k m)
    (ha : LiveNameIn H a nmA) (hb : LiveNameIn H b nmB) (hk : ∀ eq : Bool, cont eq m) :
    whnfNameEq (lkTcFullStepPrev Γext n) pool a b cont m :=
  msInferNameEq hs hm ha hb hk

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 liveExprIn_ne_zero
#assert_std3 LiveDefnValIn
#assert_std3 LiveRecRulesIn
#assert_std3 LiveLctxEntryMemSafe
#assert_std3 LiveLctxChainMemSafe
#assert_std3 LiveLctxMemSafe
#assert_std3 bv64_nodup_len_le
#assert_std3 liveLctxChainMemSafe_nodup
#assert_std3 liveLctxChainMemSafe_len_le
#assert_std3 liveLctxChainMemSafe_mem_heap
#assert_std3 liveLctxEntryMemSafe_mono_on
#assert_std3 liveLctxChainMemSafe_mono_on
#assert_std3 liveLctxMemSafe_mono_on
#assert_std3 liveLctxChainMemSafe_liveObjAtH
#assert_std3 liveLctxMemSafe_liveObjAtH
#assert_std3 SfMemSafePairOk
#assert_std3 SfMemSafeCachesWf
#assert_std3 sfMemSafeCachesWf_mono_on
#assert_std3 sfMemSafeCachesWf_extFramed
#assert_std3 rcUnitOpt
#assert_std3 diagRc
#assert_std3 diagRc_zero
#assert_std3 RcReachMs
#assert_std3 MsStep
#assert_std3 msStep_refl
#assert_std3 msStep_of_heapExt
#assert_std3 msStep_of_heapLe
#assert_std3 msStep_weaken
#assert_std3 msStep_weaken_add1
#assert_std3 msStep_trans
#assert_std3 rcReachMs_mono_le
#assert_std3 rcReachMs_add1
#assert_std3 rcReachMs_self_add1
#assert_std3 rcReachMs_step
#assert_std3 rcReachMs_child_ctor
#assert_std3 liveExprIn_msStep
#assert_std3 liveNameIn_msStep
#assert_std3 liveLevelIn_msStep
#assert_std3 liveExprIn_sort_db
#assert_std3 liveExprIn_const_db
#assert_std3 liveLpsIn_msStep
#assert_std3 liveLevelsIn_msStep
#assert_std3 liveNatIn_msStep
#assert_std3 liveCInfoIn_msStep
#assert_std3 liveLctxMemSafe_msStep
#assert_std3 lkExprSize
#assert_std3 lkExprSize_pos
#assert_std3 lkExprSize_instPure_fvar
#assert_std3 SfTcMemSafeCfg
#assert_std3 lkExprGetAppFn
#assert_std3 SfMemSafeAccelOk
#assert_std3 SfMemSafeHooksMem
#assert_std3 SfTcMemSafeBodyAt
#assert_std3 SfTcMemSafeInvAt
#assert_std3 SfTcMemSafeInv
#assert_std3 sfTcMemSafeInvAt_depth_le
#assert_std3 sfTcMemSafeInvAt_mono
#assert_std3 sfTcMemSafeInv_mono
#assert_std3 sfTcMemSafeInvAt_sep
#assert_std3 sfTcMemSafeInv_sep
#assert_std3 ObjVecTok
#assert_std3 objVecTok_empty
#assert_std3 bufTok_of_imp
#assert_std3 bufTok_zero
#assert_std3 bufTok_swap
#assert_std3 rcAddList_append_singleton
#assert_std3 rcAddList_le
#assert_std3 rcReachMs_of_mem_rcAddList
#assert_std3 TcMsInvOps
#assert_std3 TcMsVecLctxOps
#assert_std3 TcMsExprOps
#assert_std3 TcMsEnvOps
#assert_std3 TcMemSafeLower
#assert_std3 msFail
#assert_std3 msErrCode
#assert_std3 msEnsureErr
#assert_std3 msAdoptExpr
#assert_std3 msAdoptTcRes
#assert_std3 msAdoptTcOptRes
#assert_std3 msDec1N
#assert_std3 msRecDepthExit
#assert_std3 msWrapExpE
#assert_std3 msWrapExpOE
#assert_std3 msWrapExpB
#assert_std3 msWrapExpB_fuel
#assert_std3 msScopedLctxEnter
#assert_std3 msScopedLctxExit
#assert_std3 msCollectAppArgs
#assert_std3 msObjVecPushExpr
#assert_std3 msTcFindCinfo
#assert_std3 msTcFindCinfoArity
#assert_std3 msInferFindCinfo
#assert_std3 msNameEq
#assert_std3 msInferNameEq
#assert_std3 msPsetContains
#assert_std3 msPsetInsert
#assert_std3 msLevelListEquiv
#assert_std3 msLctxMkLambda
#assert_std3 msInferLctxMkPi
#assert_std3 msWhnfCollectAppRevArgs
#assert_std3 msInferLctxSave
#assert_std3 msInferObjVecPush
#assert_std3 msWhnfFindCinfo
#assert_std3 msWhnfNameEq
#assert_std3 sfMemSafeCachesWf_empty

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
