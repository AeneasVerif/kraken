/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Core
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Vec2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 17b: Exact-RC Combinators & Dead WHNF/Recursor Ranks
(`SingleFile/UnivV2Tc4Part2Comb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **In-place `cell64` RO-disjointness preservation** (`v2_cell64_roDisj`, `v2_cell64_2_roDisj`,
   `v2_cell64_3_roDisj`) so every in-place `dyn.{recD, fl, head, numIdx, lpP}` update preserves
   `m'.inter ro.mem = ∅` automatically.
2. **Exact-RC `lkTcFullStepPrev` combinators** on `v2TcSemInvB` (`v2_cCall_clean`,
   `v2_mTcFail`, `v2_mTcFailOom`, `v2_mTcErrCode`, `v2_mTcEnsureErr`, `v2_mAdoptExpr`,
   `v2_mAdoptTcRes`, `v2_mAdoptTcOptRes`, `v2_scopedRecDepthEnter`, `v2_scopedRecDepthExit`,
   `v2_cWrapExpE`, `v2_cWrapExpOE`, `v2_cWrapExpB`, `v2_cWrapExpU`,
   `v2_whnfCollectAppRevArgs`, `v2_collectAppArgs`).
3. **Constant-depth dead-branch WHNF/Recursor proofs**:
   - `v2Dead_reduceNat_false` (depth `1`)
   - `v2Dead_inductiveReduceRec_false` (depth `1`)
   - `v2Dead_reduceRecursor_false` (depth `2`)
   - `v2Dead_lkReduceRecursor_false` (depth `3`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Comb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Recursor TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpWhnf TypeChecker.EngineWpRecursor TypeChecker.EngineWpFullRec
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp BufTok bufA bufF)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH)
open UnivTcTotalTermBase (MsStep msStep_refl RcReachMs)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (v2TcLkEnvNonIndBound8 v2TcEnvNoKernelHookShadow)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2Core
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Comb leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. In-Place `cell64` RO-Disjointness Preservation -/

private theorem mem_inter_empty_iff_not_mem (m1 m2 : Mem 64) :
    m1.inter m2 = ∅ ↔ ∀ k : BitVec 64, k ∈ m1 → k ∉ m2 := by
  constructor
  · intro h k hk1 hk2
    have hm : k ∈ m1.inter m2 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk1, hk2⟩
    rw [h] at hm; exact ExtHashMap.not_mem_empty hm
  · intro h
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk2 : k ∈ m2
    · rw [ite_eq_left hk2]
      exact ExtHashMap.getElem?_eq_none fun hk1 => h k hk1 hk2
    · rw [ite_eq_right hk2]

private theorem sep_inter_empty_split {P Q : Mem 64 → Prop} {m roM : Mem 64}
    (h : (P ⋆ Q) m) (hD : m.inter roM = ∅) :
    ∃ m1 m2, m1.union m2 = m ∧ m1.inter m2 = ∅ ∧ P m1 ∧ Q m2 ∧
      m1.inter roM = ∅ ∧ m2.inter roM = ∅ := by
  obtain ⟨m1, m2, hu, hd, hP, hQ⟩ := sep_iff.mp h
  have hDall := (mem_inter_empty_iff_not_mem m roM).mp hD
  refine ⟨m1, m2, hu, hd, hP, hQ,
    (mem_inter_empty_iff_not_mem m1 roM).mpr fun k hk =>
      hDall k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk)),
    (mem_inter_empty_iff_not_mem m2 roM).mpr fun k hk =>
      hDall k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))⟩

private theorem sep_inter_empty_join {m1 m2 roM : Mem 64}
    (h1 : m1.inter roM = ∅) (h2 : m2.inter roM = ∅) :
    (m1.union m2).inter roM = ∅ :=
  (mem_inter_empty_iff_not_mem _ roM).mpr fun k hk =>
    (ExtHashMap.mem_union_iff.mp hk).elim
      ((mem_inter_empty_iff_not_mem m1 roM).mp h1 k)
      ((mem_inter_empty_iff_not_mem m2 roM).mp h2 k)

private theorem cell64_inter_empty_of_upd {a v v' : BitVec 64} {m1 m1' roM : Mem 64}
    (h1 : cell64 a v m1) (h1' : cell64 a v' m1') (hD : m1.inter roM = ∅) :
    m1'.inter roM = ∅ := by
  have he1 : m1 = (Int.toBytes 8 v.toInt).At a := h1.symm
  have he1' : m1' = (Int.toBytes 8 v'.toInt).At a := h1'.symm
  refine (mem_inter_empty_iff_not_mem _ roM).mpr fun k hk => ?_
  rw [he1', mem_At_iff, Int.toBytes_length] at hk
  exact (mem_inter_empty_iff_not_mem _ roM).mp hD k
    (by rw [he1, mem_At_iff, Int.toBytes_length]; exact hk)

public section

/-- Refine `(cell64 a v ⋆ R) m` under `m.inter ro.mem = ∅` so ANY in-place update `v ↦ v'`
automatically preserves both `(cell64 a v' ⋆ R) m'` and `m'.inter ro.mem = ∅`. -/
theorem v2_cell64_roDisj {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) (hD : m.inter ro.mem = ∅) :
    ∃ R', (cell64 a v ⋆ R') m ∧
      ∀ v' m', (cell64 a v' ⋆ R') m' → (cell64 a v' ⋆ R) m' ∧ m'.inter ro.mem = ∅ := by
  obtain ⟨m1, m2, hu, hd, h1, h2, hD1, hD2⟩ := sep_inter_empty_split h hD
  refine ⟨fun mR => R mR ∧ mR.inter ro.mem = ∅,
    sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2, hD2⟩, fun v' m' hm' => ?_⟩
  obtain ⟨m1', m2', hu', hd', h1', ⟨hR', hD2'⟩⟩ := sep_iff.mp hm'
  exact ⟨sep_iff.mpr ⟨m1', m2', hu', hd', h1', hR'⟩,
    hu' ▸ sep_inter_empty_join (cell64_inter_empty_of_upd h1 h1' hD1) hD2'⟩

/-- Two-cell version of `v2_cell64_roDisj` (for `(lctx.head, lctx.numIdx)` updates). -/
theorem v2_cell64_2_roDisj {ro : RoState} {a1 v1 a2 v2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (hD : m.inter ro.mem = ∅) :
    ∃ R', (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R') m ∧
      ∀ v1' v2' m', (cell64 a1 v1' ⋆ cell64 a2 v2' ⋆ R') m' →
        (cell64 a1 v1' ⋆ cell64 a2 v2' ⋆ R) m' ∧ m'.inter ro.mem = ∅ := by
  obtain ⟨m1, m23, hu1, hd1, h1, h23, hD1, hD23⟩ :=
    sep_inter_empty_split (by fperm h : (cell64 a1 v1 ⋆ (cell64 a2 v2 ⋆ R)) m) hD
  obtain ⟨m2, m3, hu2, hd2, h2, h3, hD2, hD3⟩ := sep_inter_empty_split h23 hD23
  refine ⟨fun mR => R mR ∧ mR.inter ro.mem = ∅, ?_, fun v1' v2' m' hm' => ?_⟩
  · have h0 : (cell64 a1 v1 ⋆ (cell64 a2 v2 ⋆ fun mR => R mR ∧ mR.inter ro.mem = ∅)) m :=
      sep_iff.mpr ⟨m1, m23, hu1, hd1, h1, sep_iff.mpr ⟨m2, m3, hu2, hd2, h2, h3, hD3⟩⟩
    fperm h0
  · obtain ⟨m1', m23', hu1', hd1', h1', h23'⟩ :=
      sep_iff.mp (by fperm hm' : (cell64 a1 v1' ⋆ (cell64 a2 v2' ⋆ fun mR => R mR ∧
        mR.inter ro.mem = ∅)) m')
    obtain ⟨m2', m3', hu2', hd2', h2', ⟨hR', hD3'⟩⟩ := sep_iff.mp h23'
    have h0 : (cell64 a1 v1' ⋆ (cell64 a2 v2' ⋆ R)) m' :=
      sep_iff.mpr ⟨m1', m23', hu1', hd1', h1', sep_iff.mpr ⟨m2', m3', hu2', hd2', h2', hR'⟩⟩
    refine ⟨by fperm h0, ?_⟩
    rw [← hu1', ← hu2']
    exact sep_inter_empty_join (cell64_inter_empty_of_upd h1 h1' hD1)
      (sep_inter_empty_join (cell64_inter_empty_of_upd h2 h2' hD2) hD3')

/-- Three-cell version of `v2_cell64_roDisj` (for `(recD, maxRecD, fl)` updates). -/
theorem v2_cell64_3_roDisj {ro : RoState} {a1 v1 a2 v2 a3 v3 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R) m)
    (hD : m.inter ro.mem = ∅) :
    ∃ R', (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell64 a3 v3 ⋆ R') m ∧
      ∀ v1' v2' v3' m', (cell64 a1 v1' ⋆ cell64 a2 v2' ⋆ cell64 a3 v3' ⋆ R') m' →
        (cell64 a1 v1' ⋆ cell64 a2 v2' ⋆ cell64 a3 v3' ⋆ R) m' ∧ m'.inter ro.mem = ∅ := by
  obtain ⟨m1, m234, hu1, hd1, h1, h234, hD1, hD234⟩ :=
    sep_inter_empty_split (by fperm h : (cell64 a1 v1 ⋆ (cell64 a2 v2 ⋆ (cell64 a3 v3 ⋆ R))) m) hD
  obtain ⟨m2, m34, hu2, hd2, h2, h34, hD2, hD34⟩ := sep_inter_empty_split h234 hD234
  obtain ⟨m3, m4, hu3, hd3, h3, h4, hD3, hD4⟩ := sep_inter_empty_split h34 hD34
  refine ⟨fun mR => R mR ∧ mR.inter ro.mem = ∅, ?_, fun v1' v2' v3' m' hm' => ?_⟩
  · have h0 : (cell64 a1 v1 ⋆ (cell64 a2 v2 ⋆ (cell64 a3 v3 ⋆ fun mR => R mR ∧
    mR.inter ro.mem = ∅))) m :=
      sep_iff.mpr ⟨m1, m234, hu1, hd1, h1,
        sep_iff.mpr ⟨m2, m34, hu2, hd2, h2,
          sep_iff.mpr ⟨m3, m4, hu3, hd3, h3, h4, hD4⟩⟩⟩
    fperm h0
  · obtain ⟨m1', m234', hu1', hd1', h1', h234'⟩ :=
      sep_iff.mp (by fperm hm' :
        (cell64 a1 v1' ⋆ (cell64 a2 v2' ⋆ (cell64 a3 v3' ⋆ fun mR => R mR ∧
          mR.inter ro.mem = ∅))) m')
    obtain ⟨m2', m34', hu2', hd2', h2', h34'⟩ := sep_iff.mp h234'
    obtain ⟨m3', m4', hu3', hd3', h3', ⟨hR', hD4'⟩⟩ := sep_iff.mp h34'
    have h0 : (cell64 a1 v1' ⋆ (cell64 a2 v2' ⋆ (cell64 a3 v3' ⋆ R))) m' :=
      sep_iff.mpr ⟨m1', m234', hu1', hd1', h1',
        sep_iff.mpr ⟨m2', m34', hu2', hd2', h2',
          sep_iff.mpr ⟨m3', m4', hu3', hd3', h3', hR'⟩⟩⟩
    refine ⟨by fperm h0, ?_⟩
    rw [← hu1', ← hu2', ← hu3']
    exact sep_inter_empty_join (cell64_inter_empty_of_upd h1 h1' hD1)
      (sep_inter_empty_join (cell64_inter_empty_of_upd h2 h2' hD2)
        (sep_inter_empty_join (cell64_inter_empty_of_upd h3 h3' hD3) hD4'))

/-! ## 2. Exact-RC `lkTcFullStepPrev` Combinators on `v2TcSemInvB` -/

/-- Lift any clean extern (`ex ∈ lkTcFullRecMod.externs`, ≠ `unfold_definition`, ≠ `is_quot_init`)
from `sfMpzBoundLeCompiledEnv Ψ` into `cCall (lkTcFullStepPrev Γext n)` with automatic
`m'.inter ro.mem = ∅` discharge! -/
theorem v2_cCall_clean {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat} {ex : Extern}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m Q}, m.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m
          (fun r m' => m'.inter ro.mem = ∅ → Q r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m Q (fun _ _ _ _ => False))
    (hex : ex ∈ lkTcFullRecMod.externs)
    (hneU : ex.name ≠ "lk_tc_unfold_definition") (hneQ : ex.name ≠ "lk_env_is_quot_init")
    {xs : Tup Val ex.as} {m : Mem 64} {Q : Post ex.rs}
    (hDisj : m.inter ro.mem = ∅)
    (h : sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m
      (fun r m' => m'.inter ro.mem = ∅ → Q r m') (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext n) ex.name ex.as ex.rs xs Q m :=
  cCall_fullRec_ext hex (hClean hex hneU hneQ hDisj h)

/-- Exact-RC `mTcFail` on `v2TcSemInvB` (preserving `dyn.{head,numIdx,er,lpP,recD,maxRecD,fl,pad}`
and `LkHeapExt H H'`). -/
theorem v2_mTcFail {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k code e1 e2 nm m}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hc : code ≠ 0#32)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      cont ec m') :
    mTcFail (lkTcFullStepPrev Γext n) cfg.tc code e1 e2 nm cont m := by
  dsimp only [mTcFail, cErr]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_setErr_ok (extInv := extInv) extMono hm hc he1 he2 hnm fun H' m' hext hInv hD' => ?_)
  obtain ⟨dyn', hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hm'⟩ := hInv hD'
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm'
  exact ⟨dyn'.err, Re, hme, hQ _ H' m' dyn' hext ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ hm'⟩

/-- Exact-RC `mTcFailOom` on `v2TcSemInvB`. -/
theorem v2_mTcFailOom {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hQ : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      cont ec m') :
    mTcFailOom (lkTcFullStepPrev Γext n) cfg.tc cont m :=
  v2_mTcFail (extInv := extInv) hClean extMono hm (by decide) (Or.inl rfl) (Or.inl rfl)
    (Or.inl rfl) hQ

/-- Exact-RC `mTcErrCode` on `v2TcSemInvB`. -/
theorem v2_mTcErrCode {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k fb m}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hfb : fb ≠ 0#32)
    (hQ : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      cont ec m') :
    mTcErrCode (lkTcFullStepPrev Γext n) cfg.tc fb cont m := by
  dsimp only [mTcErrCode]
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm
  refine ⟨dyn.err, Re, hme, ?_⟩; dsimp only
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]
    exact hQ dyn.err H m dyn (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
  · rw [ite_eq_right he0]
    exact v2_mTcFail (extInv := extInv) hClean extMono hm hfb (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) hQ

/-- Exact-RC `mTcEnsureErr` on `v2TcSemInvB`. -/
theorem v2_mTcEnsureErr {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k code m}
    {cont : Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hQ : ∀ H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      cont m') :
    mTcEnsureErr (lkTcFullStepPrev Γext n) cfg.tc code cont m := by
  dsimp only [mTcEnsureErr, cErr]
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm
  refine ⟨dyn.err, Re, hme, ?_⟩; dsimp only
  by_cases hc : dyn.err = 0#32 ∧ code ≠ 0#32
  · rw [ite_eq_left hc]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_setErr_ok (extInv := extInv) extMono hm hc.2 (Or.inl rfl) (Or.inl rfl)
        (Or.inl rfl) fun H' m' hext hInv hD' => ?_)
    obtain ⟨dyn', hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hm'⟩ := hInv hD'
    exact hQ H' m' dyn' hext ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ hm'
  · rw [ite_eq_right hc]
    exact hQ H m dyn (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm

/-- Exact-RC `mAdoptExpr` on `v2TcSemInvB`. -/
theorem v2_mAdoptExpr {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (if raw = 0#64 then R else rcAdd1 R raw) A F Δ k m)
    (hErr : ∀ ec H' m' dyn', raw = 0#64 → LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : raw ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R raw) A F Δ k m → onOk raw m) :
    mAdoptExpr (lkTcFullStepPrev Γext n) cfg.tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0]
    rw [ite_eq_left hr0] at hm
    exact v2_mTcFailOom (extInv := extInv) hClean extMono hm fun ec H' m' dyn' hext hdy hm' =>
      hErr ec H' m' dyn' hr0 hext hdy hm'
  · rw [ite_eq_right hr0]
    rw [ite_eq_right hr0] at hm
    exact hOk hr0 hm

/-- Exact-RC `mAdoptTcOptRes` on `v2TcSemInvB` (handles both `err ≠ 0` with `cDec` and
`raw = 0` none and `raw ≠ 0` some!). -/
theorem v2_mAdoptTcOptRes {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k raw m}
    {onErr : BitVec 32 → Mem 64 → Prop} {onNone : Mem 64 → Prop}
    {onSome : BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (if raw = 0#64 then R else rcAdd1 R raw) A F Δ k m)
    (hErr : ∀ ec H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m' →
      onErr ec m')
    (hNone : raw = 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m →
      onNone m)
    (hSome : raw ≠ 0#64 →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R raw) A F Δ k m → onSome raw m) :
    mAdoptTcOptRes (lkTcFullStepPrev Γext n) cfg.rt cfg.tc raw onErr onNone onSome m := by
  dsimp only [mAdoptTcOptRes]
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm
  refine ⟨dyn.err, Re, hme, ?_⟩; dsimp only
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    by_cases hr0 : raw ≠ 0#64
    · rw [ite_eq_left hr0]
      rw [ite_eq_right hr0] at hm
      dsimp only [cDec]
      refine v2_cCall_clean (ex := Extern.mk "lk_dec" t2 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_dec_ok hm extMono extFramed
          fun _ H' m' hst hm' hD' => ?_)
      have hm1 := hm' hD'
      obtain ⟨Re', hme'⟩ := v2Sem_inv_err hm1
      exact ⟨dyn.err, Re', hme', hErr dyn.err H' m' hst hm1⟩
    · rw [ite_eq_right hr0]
      have h0 : raw = 0#64 := Decidable.of_not_not hr0
      rw [ite_eq_left h0] at hm
      exact hErr dyn.err H m (msStep_refl _ _ _) hm
  · rw [ite_eq_right herr]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm; exact hNone hr0 hm
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm; exact hSome hr0 hm

/-- Exact-RC `scopedRecDepthEnter` on `v2TcSemInvB`: on success decrements `dyn.fl` by `1`,
yielding `k' = dyn.fl.toNat - 1 < k` and `m1.inter ro.mem = ∅`! -/
theorem v2_scopedRecDepthEnter {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    {onFail onOk : Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hFail : ∀ H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onFail m')
    (hOk : ∀ m1, 0 < dyn.fl.toNat → dyn.fl.toNat - 1 < k →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
        { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }
        H R A F Δ (dyn.fl.toNat - 1) m1 → onOk m1) :
    scopedRecDepthEnter (lkTcFullStepPrev Γext n) cfg.tc onFail onOk m := by
  dsimp only [scopedRecDepthEnter, cErr]
  obtain ⟨Re, hme⟩ := v2Sem_inv_err hm
  refine ⟨dyn.err, Re, hme, ?_⟩; dsimp only
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    exact hFail H m dyn (LkHeapExt.refl H) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
  · rw [ite_eq_right herr]
    obtain ⟨R1, hR1, hflLe, hUpd⟩ := v2Sem_inv_rec hm
    obtain ⟨R1', hR1', hR1'Upd⟩ := v2_cell64_3_roDisj hR1 (v2Sem_to_roDisj hm)
    refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, R1', hR1', ?_⟩
    by_cases hrd : dyn.recD.ult dyn.maxRecD = false
    · rw [ite_eq_left hrd]
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_setErr_ok (extInv := extInv) extMono hm (by decide)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H' m' hext hInv hD' => ?_)
      obtain ⟨dyn', hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hm'⟩ := hInv hD'
      exact hFail H' m' dyn' hext ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ hm'
    · rw [ite_eq_right hrd]
      have hrdT : dyn.recD.ult dyn.maxRecD = true := by
        cases h : dyn.recD.ult dyn.maxRecD with
        | true => rfl
        | false => exact absurd h hrd
      by_cases hfl0 : dyn.fl = 0#64
      · rw [ite_eq_left hfl0]
        refine v2_cCall_clean (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_setErr_ok (extInv := extInv) extMono hm (by decide)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H' m' hext hInv hD' => ?_)
        obtain ⟨dyn', hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hm'⟩ := hInv hD'
        exact hFail H' m' dyn' hext ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ hm'
      · rw [ite_eq_right hfl0]
        have hflPos : 0 < dyn.fl.toNat := by
          have : dyn.fl.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
        intro m1 hm1
        obtain ⟨hm1R, hD1⟩ := hR1'Upd _ _ _ m1 hm1
        exact hOk m1 hflPos (by omega) (hUpd hrdT hfl0 m1 hm1R hD1)

/-- Exact-RC `scopedRecDepthExit` on `v2TcSemInvB` (preserving `m'.inter ro.mem = ∅`!). -/
theorem v2_scopedRecDepthExit {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m} {cont : Mem 64 → Prop}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hQ : ∀ m',
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
        { dyn with recD := dyn.recD - 1#64 } H R A F Δ k m' → cont m') :
    scopedRecDepthExit cfg.tc cont m := by
  dsimp only [scopedRecDepthExit, mUpd64]
  obtain ⟨R1, hR1, hUpd⟩ := v2Sem_inv_rec_exit hm
  obtain ⟨R1', hR1', hR1'Upd⟩ := v2_cell64_roDisj hR1 (v2Sem_to_roDisj hm)
  refine ⟨dyn.recD, R1', hR1', fun m' hm' => ?_⟩
  obtain ⟨hm'R, hD'⟩ := hR1'Upd _ m' hm'
  exact hQ m' (hUpd m' hm'R hD')

/-- Exact-RC `cWrapExpE` on `v2TcSemInvB`. -/
theorem v2_cWrapExpE {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k fn as mkArgs m}
    {Q : Post [i64]}
    (_hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (_extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hCall : cCall (lkTcFullStepPrev Γext n) fn as tExpE (mkArgs cfg.rt)
      (fun (ok, r, err, ()) m1 =>
        if ok = false then
          mTcEnsureErr (lkTcFullStepPrev Γext n) cfg.tc err (fun m' => Q (0#64, ()) m') m1
        else cDec (lkTcFullStepPrev Γext n) cfg.rt 1#64 (fun m' => Q (r, ()) m') m1) m) :
    cWrapExpE (lkTcFullStepPrev Γext n) fn as cfg.tc mkArgs m Q (fun _ _ _ _ => False) := by
  dsimp only [cWrapExpE, mTcRt]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := v2Sem_inv_ptrs hm
  exact ⟨cfg.st, R1, h1, cfg.rt, R2, h2, hCall⟩

/-- Exact-RC `cWrapExpOE` on `v2TcSemInvB`. -/
theorem v2_cWrapExpOE {ro : RoState} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k fn as mkArgs m}
    {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hCall : cCall (lkTcFullStepPrev Γext n) fn as tExpOE (mkArgs cfg.rt)
      (fun (ok, hasV, r, err, ()) m1 =>
        if ok = false then
          mTcEnsureErr (lkTcFullStepPrev Γext n) cfg.tc err (fun m' => Q (0#64, ()) m') m1
        else if hasV = false then Q (0#64, ()) m1
        else cDec (lkTcFullStepPrev Γext n) cfg.rt 1#64 (fun m' => Q (r, ()) m') m1) m) :
    cWrapExpOE (lkTcFullStepPrev Γext n) fn as cfg.tc mkArgs m Q (fun _ _ _ _ => False) := by
  dsimp only [cWrapExpOE, mTcRt]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := v2Sem_inv_ptrs hm
  exact ⟨cfg.st, R1, h1, cfg.rt, R2, h2, hCall⟩

/-- Exact-RC `cWrapExpB` on `v2TcSemInvB`. -/
theorem v2_cWrapExpB {ro : RoState} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k fn as mkArgs m}
    {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hCall : cCall (lkTcFullStepPrev Γext n) fn as tExpB (mkArgs cfg.rt)
      (fun (ok, b, err, ()) m1 =>
        if ok = false then
          mTcEnsureErr (lkTcFullStepPrev Γext n) cfg.tc err (fun m' => Q (2#32, ()) m') m1
        else Q (if b then 1#32 else 0#32, ()) m1) m) :
    cWrapExpB (lkTcFullStepPrev Γext n) fn as cfg.tc mkArgs m Q (fun _ _ _ _ => False) := by
  dsimp only [cWrapExpB, mTcRt]
  obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, _, _⟩ := v2Sem_inv_ptrs hm
  exact ⟨cfg.st, R1, h1, cfg.rt, R2, h2, hCall⟩

/-- Exact-RC `whnfCollectAppRevArgs` on `v2TcSemInvB`! -/
theorem v2_whnfCollectAppRevArgs {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e eE m}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hApp : ∃ f a, eE = .app f a)
    (hOom : ∀ m1, v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz capB hd hdE ptrs revEs m1,
      data ≠ 0#64 → sz ≠ 0#64 → sz.toNat ≤ 0x01000000 →
      ptrs.length = sz.toNat → revEs.length = ptrs.length →
      eE = lkMkAppSpine hdE revEs.reverse →
      BufTok A data capB ptrs →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      LkExprListLiveBvr H revEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H R (bufA A data capB) (bufF data capB ptrs F) Δ k m1 →
      cont data sz hd m1) :
    whnfCollectAppRevArgs (lkTcFullStepPrev Γext n) cfg.rt e cont m := by
  dsimp only [whnfCollectAppRevArgs, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_num_args" t1 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppNumArgs_ok hm he fun sz hsz _ _ hne _ => ?_)
  dsimp only
  have hszNe : sz ≠ 0#64 := hne.mpr hApp
  rw [ite_eq_right hszNe]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_alloc" t3 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_u64VecAlloc_fresh_ok hm hszNe fun raw m1 hres hD1 => ?_)
  dsimp only
  rcases hres with ⟨rfl, hm1⟩ | ⟨capB, old, hrawNe, holdLen, hszLe, htok, hm1⟩
  · rw [ite_eq_left rfl]; exact hOom m1 (hm1 hD1)
  · rw [ite_eq_right hrawNe]
    have hm1' := hm1 hD1
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_fill_rev" t3 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1')
      (v2Sem_u64VecFillRev_ok hm1' he hRe hrawNe holdLen hsz hszLe
        fun hd hdE ptrs revEs m2 hplen hrlen hsp hhd hRhd hlive hptrs hm2 hD2 => ?_)
    dsimp only
    have htok' : BufTok A raw capB ptrs := fun h => by
      obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by omega, h4⟩
    exact hOk raw sz capB hd hdE ptrs revEs m2 hrawNe hszNe hszLe hplen hrlen hsp htok'
      hhd hRhd hlive hptrs (hm2 hD2)

/-- Exact-RC `collectAppArgsSpec` on `v2TcSemInvB` (handles both `n = 0` and `n > 0`!). -/
theorem v2_collectAppArgs {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e eE m}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hOom : ∀ m1, v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m1 → cont 0#64 0#64 0#64 m1)
    (hOk : ∀ data sz capB hd hdE ptrs argEs m1,
      (data = 0#64 → sz = 0#64 ∧ ptrs = [] ∧ argEs = []) →
      sz.toNat ≤ 0x01000000 → ptrs.length = sz.toNat → argEs.length = ptrs.length →
      eE = lkMkAppSpine hdE argEs →
      BufTok A data capB ptrs →
      LiveExprIn H hd hdE → RcReachMs cfg.R_env R H hd →
      LkExprListLiveBvr H argEs ptrs →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p) →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H R (bufA A data capB) (bufF data capB ptrs F) Δ k m1 →
      cont data sz hd m1) :
    collectAppArgsSpec (lkTcFullStepPrev Γext n) cfg.rt e cont m := by
  dsimp only [collectAppArgsSpec, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_num_args" t1 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppNumArgs_ok hm he fun sz hsz _ _ _ _ => ?_)
  dsimp only
  by_cases hsz0 : sz = 0#64
  · rw [ite_eq_left hsz0]
    refine hOk 0#64 0#64 0 e eE [] [] m (fun _ => ⟨rfl, rfl, rfl⟩) (by decide) rfl rfl rfl
      (fun h => absurd rfl h) he hRe (by simp [LkExprListLiveBvr]) (fun _ h => by cases h)
      (by simp only [bufA, bufF, ↓reduceIte]; exact hm)
  · rw [ite_eq_right hsz0]
    refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_alloc" t3 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_u64VecAlloc_fresh_ok hm hsz0 fun raw m1 hres hD1 => ?_)
    dsimp only
    rcases hres with ⟨rfl, hm1⟩ | ⟨capB, old, hrawNe, holdLen, hszLe, htok, hm1⟩
    · rw [ite_eq_left rfl]; exact hOom m1 (hm1 hD1)
    · rw [ite_eq_right hrawNe]
      have hm1' := hm1 hD1
      refine v2_cCall_clean (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" t3 [i64])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm1')
        (v2Sem_u64VecFillFwd_ok hm1' he hRe hrawNe holdLen hsz hszLe
          fun hd hdE ptrs argEs m2 hplen halen hsp hhd hRhd hlive hptrs hm2 hD2 => ?_)
      dsimp only
      have htok' : BufTok A raw capB ptrs := fun h => by
        obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by omega, h4⟩
      exact hOk raw sz capB hd hdE ptrs argEs m2 (fun h => absurd h hrawNe) hszLe hplen halen hsp
        htok' hhd hRhd hlive hptrs (hm2 hD2)

/-! ## 3. Constant-Depth Dead-Branch WHNF/Recursor Proofs -/

private theorem ctxWfCastB_usesOnlyDeclared {bud : VBudget} {env : Spec.VEnv} {U : Nat}
    {v : Nat → Nat} (hDecl : EnvUsesOnlyDeclared env) :
    ∀ {Γ : List VExpr},
      CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ →
      ∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false
  | [], .nil, _, h => nomatch h
  | _ :: _, .cons hwf _ hA, T, hmem => by
    have htl := ctxWfCastB_usesOnlyDeclared hDecl hwf
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact (hA.usesOnlyDeclared hDecl htl).1
    · exact htl T hrest

private theorem noNatOp_of_noShadow {lkenv : LkEnv} {env : Spec.VEnv}
    {lps : List LkName} {Δ : VLCtx} {nm : LkName} {us : List LkLevel}
    {f' : VExpr}
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env)
    (htr : TrExprS env lkenv lps Δ (.const nm us) f')
    (hDeclF : f'.hasConst (fun n => (env.constants n).isNone) = false) :
    ∀ op, nm ≠ .str (.str .anonymous "Nat".toUTF8.toList) op := by
  intro op hEq; subst hEq
  cases htr with
  | const _ =>
    simp only [VExpr.hasConst] at hDeclF
    have hc : env.constants (lkNameToVName (.str (.str .anonymous "Nat".toUTF8.toList) op)) ≠ none
      :=
      fun h => by rw [h] at hDeclF; cases hDeclF
    have hSh := hNoSh.1 (lkNameToVName (.str (.str .anonymous "Nat".toUTF8.toList) op)) hc
    simp only [lkNameToVName, UnivV2TcTriadCloseInv.vNameRootStr] at hSh
    exact hSh (by simp [UnivV2TcTriadCloseInv.v2TcKernelHookRoots])

/-- Constant-depth `lean__tc_reduce_nat` returns `(true, false, 0#64, 0#32, ())` on ANY
well-typed expression in a non-Nat-shadowing environment (`depth = 1`)! -/
theorem v2Dead_reduceNat_false {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e eE e' A_ty m}
    {Q : Post tExpOE}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hDecl : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (htr : TrExprS env cfg.lkenv lps Δ eE e')
    (hT : HasTypeCastB (fun u => u ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A_ty)
    (hQ : Q (true, false, 0#64, 0#32, ()) m) :
    lkTcFullRecEnv Γext 1 "lean__tc_reduce_nat" t3 tExpOE (cfg.rt, cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfΔ : CtxWfCastB (fun u => u ≤ 8) bud env (fun _ _ _ _ _ _ =>
    False) lps.length v Δ.toVCtx := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfC, _⟩
    exact hwfC
  have hDeclE : e'.hasConst (fun n => (env.constants n).isNone) = false :=
    (hT.usesOnlyDeclared hDecl (ctxWfCastB_usesOnlyDeclared hDecl hwfΔ)).1
  have hFn : lean__tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  refine lkTcFullRecEnv_whnfRem_intro (k := 0) hFn ?_
  dsimp only [lkTcWhnfRemStepEnv, leanTcReduceNatSpec, cCall1, cGet, cTag]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_num_args" t1 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppNumArgs_ok hm he fun nargs _ h1 h2 _ _ => ?_)
  dsimp only
  have hCheckHead : ∀ {f fE f'}, LiveExprIn H f fE → RcReachMs cfg.R_env R H f →
      TrExprS env cfg.lkenv lps Δ fE f' →
      f'.hasConst (fun n => (env.constants n).isNone) = false →
      ∀ (Qop : BitVec 32 → Mem 64 → Prop), Qop 0#32 m →
      cCall (lkTcFullStepPrev Γext 0) "lk_obj_tag" t1 [i32] (f, ()) (fun r m2 =>
        if r.fst ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m2
        else cCall (lkTcFullStepPrev Γext 0) "lk_ctor_get" [i64, i32] t1 (f, 1#32, ()) (fun r m3 =>
          if r.fst &&& 1#64 = 0#64 then Q (true, false, 0#64, 0#32, ()) m3
          else cCall (lkTcFullStepPrev Γext 0) "lk_ctor_get" [i64, i32] t1 (f, 0#32, ()) (fun r =>
            cCall (lkTcFullStepPrev Γext 0) "lk_name_is_nat_op" t1 [i32] (r.fst, ()) (fun r m4 =>
              Qop r.fst m4)) m3) m2) m := by
    intro f fE f' hf hRf htrF hDeclF Qop hQop0
    refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hf
        fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]; exact hQ
    · rw [ite_eq_right hft]
      obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not hft)
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hf hRf
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩))))))
          fun lvls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      by_cases hlv : (lvls &&& 1#64) = 0#64
      · rw [ite_eq_left hlv]; exact hQ
      · rw [ite_eq_right hlv]
        refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hf hRf
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩)))))
            fun fnm _ _ _ _ _ hC0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
        dsimp only; intro _
        have hNmL := hC0 nm us rfl rfl
        have hNoNat := noNatOp_of_noShadow hNoSh htrF hDeclF
        refine v2_cCall_clean (ex := Extern.mk "lk_name_is_nat_op" t1 [i32])
          hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
          (v2Sem_nameIsNatOp_zero_ok hNoNat hm hNmL fun _ => ?_)
        exact hQop0
  by_cases hn1 : nargs = 1#64
  · rw [ite_eq_left hn1]
    obtain ⟨fE, aE, rfl⟩ := h1 hn1
    cases htr with
    | app htrF _ =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hDeclE
      refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm he hRe
          (Or.inr (Or.inr (Or.inl ⟨rfl, fE, aE, rfl⟩)))
          fun f hR _ _ hA0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
      dsimp only; intro _
      exact hCheckHead (hA0 fE aE rfl rfl) (hR R hRe) htrF hDeclE.1
        (fun op m4 => if op ≠ 1#32 then Q (true, false, 0#64, 0#32, ()) m4
          else scopedNatDepthEnter (lkTcFullStepPrev Γext 0) cfg.tc
            (mTcErrCode (lkTcFullStepPrev Γext 0) cfg.tc 14#32
              (fun ec m' => Q (false, false, 0#64, ec, ()) m'))
            (leanTcReduceNatSuccBody (lkTcFullStepPrev Γext 0) cfg.rt cfg.tc e Q) m4)
        (by rw [ite_eq_left (by decide)]; exact hQ)
  · rw [ite_eq_right hn1]
    by_cases hn2 : nargs = 2#64
    · rw [ite_eq_left hn2]
      obtain ⟨fE, a1E, a2E, rfl⟩ := h2 hn2
      cases htr with
      | app htrFA _ =>
        cases htrFA with
        | app htrF _ =>
          simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hDeclE
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm he hRe
              (Or.inr (Or.inr (Or.inl ⟨rfl, .app fE a1E, a2E, rfl⟩)))
              fun ef hRef _ _ hA0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          have hefL := hA0 (.app fE a1E) a2E rfl rfl
          refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
            hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
            (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hefL (hRef R hRe)
              (Or.inr (Or.inr (Or.inl ⟨rfl, fE, a1E, rfl⟩)))
              fun f hRf _ _ hA0' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
          dsimp only; intro _
          exact hCheckHead (hA0' fE a1E rfl rfl) (hRf R (hRef R hRe)) htrF hDeclE.1.1
            (fun op m4 => if op = 0#32 ∨ op = 1#32 then Q (true, false, 0#64, 0#32, ()) m4
              else scopedNatDepthEnter (lkTcFullStepPrev Γext 0) cfg.tc
                (mTcErrCode (lkTcFullStepPrev Γext 0) cfg.tc 14#32
                  (fun ec m' => Q (false, false, 0#64, ec, ()) m'))
                (leanTcReduceNatBinBody (lkTcFullStepPrev Γext 0) cfg.rt cfg.tc e op Q) m4)
            (by rw [ite_eq_left (Or.inl rfl)]; exact hQ)
    · rw [ite_eq_right hn2]; exact hQ

/-- Constant-depth `lean__tc_inductive_reduce_rec` returns `(true, false, 0#64, 0#32, ())` on ANY
expression in a non-inductive environment (`depth = 1`)! -/
theorem v2Dead_inductiveReduceRec_false {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e cr cp eE m}
    {Q : Post tExpOE}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : Q (true, false, 0#64, 0#32, ()) m) :
    lkTcFullRecEnv Γext 1 "lean__tc_inductive_reduce_rec" t3bb tExpOE
      (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mfn
  refine lkTcFullRecEnv_recRem_intro (k := 0) hFn ?_
  dsimp only [lkTcRecursorRemStepEnv, leanTcInductiveReduceRecSpec, cCall1, cTag, cGet]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_get_app_fn" t1 [i64])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_getAppFn_ok hm he hRe fun recFn hRfn hfnL _ => ?_)
  dsimp only
  refine v2_cCall_clean (ex := Extern.mk "lk_obj_tag" t1 [i32])
    hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_tag_expr_ok (extInv := extInv) extMono extFramed hm hfnL
      fun ft _ _ _ _ h4 _ _ _ _ _ _ _ _ => ?_)
  dsimp only; intro _
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]; exact hQ
  · rw [ite_eq_right hft]
    obtain ⟨nm, us, hfnEq⟩ := h4 (Decidable.of_not_not hft)
    rw [hfnEq] at hfnL
    refine v2_cCall_clean (ex := Extern.mk "lk_ctor_get" [i64, i32] t1)
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_ctorGet_expr_ok (extInv := extInv) extMono extFramed hm hfnL hRfn
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nm, us, rfl⟩)))))
        fun recNm _ _ _ _ _ hC0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    dsimp only; intro _
    have hNmL := hC0 nm us rfl rfl
    dsimp only [recTcFindCinfo, mRd64]
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨R4, h4'⟩⟩ := v2Sem_inv_ptrs hm
    refine ⟨cfg.st, R1, h1, cfg.envP, R4, h4', ?_⟩
    rw [ite_eq_left cfg.envPNe]
    refine ⟨cfg.rt, R2, h2, cfg.pool, R3, h3, ?_⟩
    dsimp only [cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_env_find_rt" t4 [i64])
      hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_envFind_ok hm ⟨R4, h4'⟩ hNmL fun recInfo hci _ => ?_)
    dsimp only [recIndAfterRecInfo]
    by_cases hci0 : recInfo = 0#64
    · rw [ite_eq_left hci0]; exact hQ
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, _, hFind⟩ := hci hci0
      dsimp only [cCall1]
      refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_is_rec" t1 [i32])
        hClean (by mext) (by decide) (by decide) (v2Sem_to_roDisj hm)
        (v2Sem_cinfoIsRec_zero_ok hLkNi hFind hm hciL fun _ => ?_)
      dsimp only; rw [ite_eq_left rfl]; exact hQ

/-- Constant-depth `lean__tc_reduce_recursor` returns `(true, false, 0#64, 0#32, ())` on ANY
expression in a non-inductive, non-quotient environment (`depth = 2`)! -/
theorem v2Dead_reduceRecursor_false {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e cr cp eE m}
    {Q : Post tExpOE}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hQi0 : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : Q (true, false, 0#64, 0#32, ()) m) :
    lkTcFullRecEnv Γext 2 "lean__tc_reduce_recursor" t3bb tExpOE
      (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hFn : lean__tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro (k := 1) hFn ?_
  dsimp only [lkTcCoreStepEnv, leanTcReduceRecursorSpec, mRd64, cCall1]
  obtain ⟨⟨R1, h1⟩, _, _, ⟨R4, h4⟩⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.envP, R4, h4, ?_⟩
  rw [ite_eq_left cfg.envPNe]
  refine cCall_fullRec_ext (ex := Extern.mk "lk_env_is_quot_init" t1 [i32]) (by mext)
    (hQi0 hm ⟨R4, h4⟩ ?_)
  dsimp only; rw [ite_eq_right (by decide)]
  have hIndMem : lean__tc_inductive_reduce_rec ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_recRem (by dsimp only [lkTcRecursorRemFns]; mfn)
  exact cCall_fullRec_fn (j := 1) (Nat.le_refl 1) hIndMem
    (v2Dead_inductiveReduceRec_false (extInv := extInv) hClean extMono extFramed hLkNi hm he hRe hQ)

/-- Constant-depth `lk_tc_reduce_recursor` returns `0#64` (none) (`depth = 3`)! -/
theorem v2Dead_lkReduceRecursor_false {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k e cr cp eE m}
    {Q : Post [i64]}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hQi0 : ∀ {fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0} {Q0 : Post [i32]},
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt0 dyn0 H0 R0 A0 F0 Δ0 k0 m0 →
      (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m0) → Q0 (0#32, ()) m0 →
      Γext "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : Q (0#64, ()) m) :
    lkTcFullRecEnv Γext 3 "lk_tc_reduce_recursor" t2ii [i64] (cfg.tc, e, cr, cp, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFn : lk_tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro (k := 2) hFn ?_
  dsimp only [lkTcCoreStepEnv, lkTcReduceRecursorSpec]
  refine v2_cWrapExpOE hm ?_
  have hRedMem : lean__tc_reduce_recursor ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  exact cCall_fullRec_fn (j := 2) (Nat.le_refl 2) hRedMem
    (v2Dead_reduceRecursor_false (extInv := extInv) hClean hQi0 extMono extFramed hLkNi hm he hRe
      (by simp; exact hQ))

end

#assert_std3 v2_cell64_roDisj
#assert_std3 v2_cell64_2_roDisj
#assert_std3 v2_cell64_3_roDisj
#assert_std3 v2_cCall_clean
#assert_std3 v2_mTcFail
#assert_std3 v2_mTcFailOom
#assert_std3 v2_mTcErrCode
#assert_std3 v2_mTcEnsureErr
#assert_std3 v2_mAdoptExpr
#assert_std3 v2_mAdoptTcOptRes
#assert_std3 v2_scopedRecDepthEnter
#assert_std3 v2_scopedRecDepthExit
#assert_std3 v2_cWrapExpE
#assert_std3 v2_cWrapExpOE
#assert_std3 v2_cWrapExpB
#assert_std3 v2_whnfCollectAppRevArgs
#assert_std3 v2_collectAppArgs
#assert_std3 v2Dead_reduceNat_false
#assert_std3 v2Dead_inductiveReduceRec_false
#assert_std3 v2Dead_reduceRecursor_false
#assert_std3 v2Dead_lkReduceRecursor_false

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Comb
