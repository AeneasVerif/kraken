/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 6: Level/Eqv/Expr/Beta Exact-RC + Semantic Ops
(`SingleFile/UnivV2Tc4Part2Lower3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **RO-Drop / RO-Restore Combinator (`v2Sem_drop_ro`, `v2Sem_add_ro`):**
   - Switches between `v2TcSemInvB ro` and `v2TcSemInvB { ro with mem := ∅ }` in 1 line for
     multi-step lower C0 specs whose intermediate states don't track `ro.mem`.
2. **Level & Expression Equivalence Ops on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):**
   - `v2Sem_normZero_ok`: `lk_level_normalizes_to_zero` → `u'.IsZero`
   - `v2Sem_levelEquiv_ok`: `lk_level_is_equivalent` → `l1.Equiv l2`
   - `v2Sem_levelListEquiv_ok`: `lk_tc_level_list_equiv` → `VLevel.ListEquiv l1 l2`
   - `v2Sem_checkLevel_ok`: `lk_tc_check_level` → `∃ u', lkLevelToVLevel lps uE = some u'`
   - `v2Sem_exprEqv_ok`: `lk_expr_eqv` → `aE.eqv bE = true`
3. **Remaining Expression Constructors & Cheap Beta on `v2TcSemInvB`:**
   - `v2Sem_exprMkConst_ok`: `lk_expr_mk_const` → exact `.const nmN usL`
   - `v2Sem_exprMkBVar_ok`: `lk_expr_mk_bvar` → exact `.bvar nV`
   - `v2Sem_exprMkLam_ok`: `lk_expr_mk_lam` → exact `.lam nmN domE bodyE biVal`
   - `v2Sem_cheapBeta_ok`: `lk_expr_cheap_beta_reduce` → exact `lkExprCheapBetaReduce eE`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone Core.ProofsExpr Core.ProofsCoreAlgExprHelpers
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Core.ProofsCoreAlgLevel6Base (lkLevelNormalizeLex)
open Core.ProofsLevelCanonicalBase (lkLevelIsGeqBool)
open Env.Spec
open TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open TypeChecker.EngineProofs TypeChecker.EngineWpState TypeChecker.EngineWpState2
open Spec Spec.Model
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (lkLevel_isAlwaysZero_toVLevel lkLevelEquivBool_sound
  lkHeapObjsMem_to_levelMemAt)
open UnivTcCicEnvWpBase (lkLevelToVLevel_of_paramsIn liveCtor_sep)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc sfMapSlotRc_pos_of_mem
  liveVLCtxChainWfCastB_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rc_le_add1 rcAdd1_self_pos heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkRcInv_weaken_R)
open UnivTcDefEqDeltaWpBase (LkHeapExt LiveLevelsIn liveLevelsIn_mono liveLevelsIn_mono_on
  LkLiveObjAtH lkLiveObjAtH_mono_on)
open UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcMemSafeLowerBase (sfMs_has_exprMkConst)
open UnivTcTotalTermBase (MsStep msStep_of_heapExt rcUnitOpt lkExprSize diagRc SfMemSafeCachesWf
  sfMemSafeCachesWf_mono_on liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermEnv (msLocRc)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv_algExpr)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgExprWpBase (lkPinBase_empty lkHeapPin_empty lkExprMkBVarExtSpec)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCoreOps (lkAlgLe_split_multiHeap_sub lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_bvar lkAlgLe_expr_mk_binder)
open UnivMpzBoundLeBeta (lkExprCheapBetaReduceLeSpec)
open UnivMpzBoundLeLInstLvl1 (lkAlgLe_expr_mk_const)
open UnivMpzBoundLeLvlBase (lkTempStateLe_init lkTempStateLe_to_algHeapInvLe
  lkTempStateLe_heapExt_H0)
open UnivMpzBoundLeLvlEquiv (lkLevelIsEquivalentLeSpec lkTcLevelListEquivLeSpec)
open UnivMpzBoundLeLvlChk2 (lkLevelCheckStructuralLeSpec)
open UnivMpzBoundLeNats (LkLevelNatsBound LkNameNatsBound liveLevelIn_to_natsBound
  liveLevelsIn_to_natsBound liveNameIn_to_natsBound liveExprIn_to_natsBound
  liveNatIn_to_natsBound liveExprIn_natsBound_mpzOnReach liveNameIn_natsBound_mpzOnReach
  lkHeapMpzBoundWfOnReach_rcAdd1 lkHeapMpzBoundWfOnReach_or)
open UnivMpzBoundLePart3b (lkExprNatsBound_cheapBetaReduce)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full
  sfMpzBoundLe_lift_extra sfMpzBoundLe_lift_totalTerm sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr
  lkExprSubHeap_tcWf liveExprIn_of_strictSub)
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Lower3 leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_l3" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

public section

/-! ## 0. Zero-Cost RO-Mem Drop / Restore Combinators -/

theorem v2Sem_drop_ro {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, rest⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, by ext k; simp, rest⟩

theorem v2Sem_add_ro {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m) (hD : m.inter ro.mem = ∅) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, rest⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, hD, rest⟩

end

private theorem l3_liveLevelIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [hu]; exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem l3_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) x := by
  funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

private theorem l3_liveExprIn_app_chain {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ L : List (BitVec 64), L.Nodup ∧ L.length = lkExprAppNumArgs e ∧
        ∀ q ∈ L, ∃ e', LiveExprIn H q e' ∧ lkExprSize e' ≤ lkExprSize e
  | p, .app f a, he => by
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    have heFull : LiveExprIn H p (.app f a) := ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨L', hnd', hlen', hall'⟩ := l3_liveExprIn_app_chain hwf hf
    have hpNot : p ∉ L' := fun hmem => by
      obtain ⟨e0, he0, hsz0⟩ := hall' p hmem
      have hEq := liveExprIn_func hwf he0 heFull
      subst hEq; simp only [lkExprSize] at hsz0; omega
    refine ⟨p :: L', List.nodup_cons.mpr ⟨hpNot, hnd'⟩, by simp [lkExprAppNumArgs, hlen'],
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact ⟨.app f a, heFull, Nat.le_refl _⟩
    · obtain ⟨e0, he0, hsz0⟩ := hall' q htl
      exact ⟨e0, he0, by simp only [lkExprSize]; omega⟩
  | _, .bvar _, _ | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const _ _, _
  | _, .lam _ _ _ _, _ | _, .forallE _ _ _ _, _ | _, .letE _ _ _ _ _, _
  | _, .lit _, _ | _, .mdata _ _, _ | _, .proj _ _ _, _ =>
    ⟨[], List.nodup_nil, rfl, fun _ h => nomatch h⟩

private theorem l3_nodup_sub_len {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hxNot, hnd'⟩
    have hxMem : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun hEq : z = x => hxNot (hEq ▸ hz))).mpr
        (hsub z (List.mem_cons_of_mem x hz))
    have hih := l3_nodup_sub_len hnd' hsub'
    have hle := List.length_erase_of_mem hxMem
    have hpos : 0 < ys.length := List.length_pos_of_mem hxMem
    simp only [List.length_cons]; omega

private theorem l3_liveExprIn_heap_exists {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : ∃ o, H p = some o := by
  have ofC : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → ∃ o, H p = some o := by
    intro _ _ _ hc; rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact ⟨o, ho⟩; cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact ofC hc
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact ofC hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact ofC hc
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact ofC hc

private theorem l3_nodup_lt_len {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  intro xs hnd hlt
  exact l3_nodup_sub_len hnd (ys := List.range n) (fun x hx => List.mem_range.mpr (hlt x hx)) |>
    fun h => by simpa [List.length_range] using h

private theorem l3_nodup_map_on {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: xs, hnd, hinj => by
    rcases List.nodup_cons.mp hnd with ⟨haNot, hnd'⟩
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, l3_nodup_map_on hnd'
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    exact haNot ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba) ▸ hb)

private theorem l3_liveExprIn_appNumArgs_lt_2p61 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hwf : LkHeapWf H) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (he : LiveExprIn H p e) : lkExprAppNumArgs e < 2 ^ 61 := by
  obtain ⟨m1, _, _, _, ⟨_, hcore⟩, _⟩ := sep_iff.mp hm
  obtain ⟨m2, _, _, _, hc, _⟩ := sep_iff.mp hcore
  rcases hc with ⟨_, _, _, addrs, _, _, hndA, _, _, hdom, _, _, _, _, _, _, _, _, hobj, _⟩
  have hmapNd : (addrs.map (fun q : BitVec 64 => q.toNat / 16)).Nodup :=
    l3_nodup_map_on hndA fun a ha b hb hEq => by
      obtain ⟨oa, hoa⟩ := (hdom a).mpr ha
      obtain ⟨ob, hob⟩ := (hdom b).mpr hb
      have ha16 := (hobj a oa (Or.inl hoa)).2.2.1
      have hb16 := (hobj b ob (Or.inl hob)).2.2.1
      exact BitVec.eq_of_toNat_eq (by omega)
  have hlenA : addrs.length ≤ 2 ^ 60 := by
    simpa [List.length_map] using l3_nodup_lt_len hmapNd (n := 2 ^ 60) fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; have := q.isLt; omega
  obtain ⟨L, hnd, hLlen, hall⟩ := l3_liveExprIn_app_chain hwf he
  have hsub : ∀ q ∈ L, q ∈ addrs := fun q hq =>
    let ⟨_, he'⟩ := hall q hq; (hdom q).mp (l3_liveExprIn_heap_exists he'.1)
  have hle := l3_nodup_sub_len hnd hsub
  omega

/-- Transfer `v2TcSemCachesValid` across a pure `LkHeapExt` step `H_sub → H_sub'` over
`H_real ⊆ H_real'`. -/
private theorem l3_cachesValid_inc_transfer {bud env lkenv lps v pfx0 pfx idx0 idx fvSt
    H_sub H_sub' H_real H_real' roots R_pin cs}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : ∀ p o, H_sub' p = some o → H_real' p = some o)
    (hextSub : H_sub ⊆_heap H_sub') (hwf' : LkHeapWf H_real') (hle : H_real ⊆_heap H_real')
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub) cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub') cs := by
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hBack : ∀ p e, HeapReach H_real roots p → (∃ e0, LiveExprIn H_real p e0) →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e → LiveExprIn (lkHeapMaskTwoZone H_sub) p e := by
    intro p e hr ⟨e0, he0⟩ he2
    have he0' := liveExprIn_mono hle he0
    have he2' := liveExprIn_mono
      (fun q o _ hq => ⟨o, hSub' q o hq, rfl, rfl, rfl, rfl⟩) (liveExprIn_mask_iff.mp he2)
    have hEq := liveExprIn_func hwf' he2' he0'; subst hEq
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr he0)
  have hFwd : ∀ p e, LiveExprIn (lkHeapMaskTwoZone H_sub) p e →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e := fun p e he1 =>
    liveExprIn_mask_iff.mpr (liveExprIn_mono hextSub (liveExprIn_mask_iff.mp he1))
  rcases hcsWf with ⟨_, _, hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, hs4,
    _, _, hp0, hpr0, _, _, hp1, hpr1, _⟩
  refine v2TcSemCachesValidB_transfer ?_ ?_ hV
  · intro e he hst
    have hPos : 0 < sfTcCachesMapRc cs e.key ∧ 0 < sfTcCachesMapRc cs e.val ∧
        (∃ k0, LiveExprIn H_real e.key k0) ∧ (∃ v0, LiveExprIn H_real e.val v0) := by
      simp only [List.mem_append] at he
      rcases he with (((h0 | h1) | h2) | h3) | h4
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs0 e h0 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h0 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs1 e h1 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h1 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs2 e h2 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h2 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs3 e h3 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h3 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs4 e h4 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h4 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
    have hrk : HeapReach H_real roots e.key := TwoZoneReach.root (hRoots e.key (by omega))
    have hrv : HeapReach H_real roots e.val := TwoZoneReach.root (hRoots e.val (by omega))
    exact ⟨fun kE hk2 => hBack _ _ hrk hPos.2.2.1 hk2,
      fun vE hv2 => hBack _ _ hrv hPos.2.2.2 hv2, fun rE hrE => hFwd _ _ hrE⟩
  · intro e he hst
    have hPin : HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b ∧
        (∃ a0, LiveExprIn H_real e.a a0) ∧ (∃ b0, LiveExprIn H_real e.b b0) := by
      rcases List.mem_append.mp he with h0 | h1
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp0 e h0 hst
        exact ⟨(hpr0 e h0 hst).1, (hpr0 e h0 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp1 e h1 hst
        exact ⟨(hpr1 e h1 hst).1, (hpr1 e h1 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
    have hra := heapReach_mono_root (fun q hq => hRoots q (by unfold rcSupp at hq; omega)) _ hPin.1
    have hrb := heapReach_mono_root (fun q hq => hRoots q
      (by unfold rcSupp at hq; omega)) _ hPin.2.1
    exact ⟨fun aE ha2 => hBack _ _ hra hPin.2.2.1 ha2,
      fun bE hb2 => hBack _ _ hrb hPin.2.2.2 hb2⟩

/-- Lightweight `lkTcSetErrSpec` for diagnostic `(0#64, 0#64, dn)` on RO-dropped `v2TcSemInvB`. -/
private theorem l3_setErr_dn_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
    dyn H R A F Δ k code dn m} {Q : Post []}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hcode : code ≠ 0#32) (hdn : LkLiveObjAtH H dn)
    (hQ : ∀ dyn' H' m', LkHeapExt H H' →
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.fl = dyn.fl →
      dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP →
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' R A F Δ k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, dn, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd10, hd20, hd30, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hmOrig : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m :=
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd10, hd20,
      hd30, hlen, hch, hlp, hng, hngIdx, hmem,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  dsimp only [lkTcSetErrSpec]
  have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have h96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herrNe : dyn.err ≠ 0#32
  · rw [ite_eq_left herrNe]; exact hQ dyn H m (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl hmOrig
  · rw [ite_eq_right herrNe]
    have herrZ : dyn.err = 0#32 := Classical.not_not.mp herrNe
    obtain ⟨hd1z, hd2z, hd3z⟩ := herr0 herrZ
    intro m1 hm1
    rw [hd1z, hd2z, hd3z] at hm1
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
        ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    by_cases hdn0 : dn = 0#64
    · rw [ite_eq_right (by rw [hdn0]; decide)]
      let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
      have hLocEq : (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
          fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; dsimp only [msLocRc, diagRc, dyn']; rw [hd1z, hd2z, hd3z]
      exact hQ dyn' H m1 (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
         hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hLocEq.symm ▸ hSub,
         hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
         hLocEq.symm ▸ hrc, hLocEq.symm ▸ hLive, hcsWf, hfl, fun hc => absurd hc hcode,
         Or.inl rfl, Or.inl rfl, Or.inl rfl, hlen, hch, hlp, hng, hngIdx,
         by unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dyn']; fperm hm1,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    · rw [ite_eq_left hdn0]
      let dyn0 : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
      let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := dn }
      have hLoc0 : (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
          fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; dsimp only [msLocRc, diagRc, dyn0]; rw [hd1z, hd2z, hd3z]
      have hSt0 : LkAlgHeapInvLe cfg.M H_real
          (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) := by
        rw [hLoc0]; exact v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
      have hdnRaw : LkLiveObjAtH H_sub dn := lkLiveObjAtH_mask_iff.mp (hH ▸ hdn)
      have hdnR : LkLiveObjAtH H_real dn :=
        lkLiveObjAtH_mono_on (S := fun _ => True) (lkHeapStrictSub_le hSub).to_on trivial hdnRaw
      have hm1' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn0 ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1 := by
        unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dyn0]; fperm hm1
      have hpayWf0 := v2Sem_twoZoneExt_payWf hm1'
      refine lkAlgLe_inc hSt0 hdnR hm1' fun m2 hle1 hSt1 hm2 => ?_
      have hEq1 : rcAdd1 (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) dn =
          fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; by_cases hp : p = dn <;>
          simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, dyn0, dyn', ite_eq_right hdn0,
            hp, ↓reduceIte] <;> omega
      have hSt1' : LkAlgHeapInvLe cfg.M (H_real.incAtN dn 1)
          (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) :=
        hEq1 ▸ hSt1
      have hB1' : LkHeapMpzBoundWfOnReach (H_real.incAtN dn 1)
          (rcSupp (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) :=
        hEq1 ▸ v2Sem_mpzOnReach_incAtN (hLoc0.symm ▸ hSub) hwf hpayWf0 hmpzLe hdnRaw
      let H_sub' := lkHeapUnionReach H_sub (H_real.incAtN dn 1)
        (rcSupp (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
      have hSub' := lkHeapUnionReach_strictSub (hLoc0.symm ▸ hSub) hnd hSt1'.1 hle1 hB1'
      have hextSub : LkHeapExt H_sub H_sub' :=
        lkHeapUnionReach_ext (hLoc0.symm ▸ hSub) (lkHeapExt_of_incAtN H_real dn)
      have hextM : LkHeapExt H (lkHeapMaskTwoZone H_sub') := by
        rw [hH]; exact lkHeapExt_mask hextSub
      have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
      have hm2Cell : (cell64 (cfg.tc + 96#64) 0#64 ⋆
          (LkTwoZoneExtInv cfg.rt (H_real.incAtN dn 1) LkPersistMap.empty (allocMapUnion A_base A) ⋆
           cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
           cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
           cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
           cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
           cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
           cell (t := i32) (cfg.tc + 72#64) code ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
           cell64 (cfg.tc + 80#64) 0#64 ⋆ cell64 (cfg.tc + 88#64) 0#64 ⋆
           cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m2 := by
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm2
        rw [h76, h80, h88, h96] at hm2; fperm hm2
      refine ⟨0#64, _, hm2Cell, fun m3 hm3 => ?_⟩
      have hm3' : (LkTwoZoneExtInv cfg.rt (H_real.incAtN dn 1) LkPersistMap.empty
          (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m3 := by
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; dsimp only [dyn']
        rw [h76, h80, h88, h96]; fperm hm3
      have hsem8' := l3_cachesValid_inc_transfer hSub hSub'.1 hextSub.1 hSt1'.1 hle1 hcsWf
        (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega) hsem8
      exact hQ dyn' (lkHeapMaskTwoZone H_sub') m3 hextM rfl rfl rfl rfl rfl rfl rfl
        ⟨H_sub', mF, mExt, mEnv, H_real.incAtN dn 1, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
         nodes, rfl, by ext k; simp, hmF, hAF, hFr, extMono hle1.to_on hmExt,
         sfEnvCovPinned_mono_on hnd hLiveEnv0 hle1.to_on hmEnv, hRaw, hSub',
         hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hSt1'.1, hSt1'.2.1, hSt1'.2.2.1, hSt1'.2.2.2.1, hSt1'.2.2.2.2.1, hSt1'.2.2.2.2.2.1,
         hSt1'.2.2.2.2.2.2.1, hSt1'.2.2.2.2.2.2.2,
         sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
           unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only at hq ⊢; omega)) hle1.to_on hcsWf,
         hfl, fun hc => absurd hc hcode,
         Or.inl rfl, Or.inl rfl,
         lkLiveObjAtH_mono_on (S := fun _ => True) hle1.to_on trivial hdnR,
         hlen, liveLctxChainMemSafe_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hch,
         hlp.imp id (fun ⟨lps', hlps', h1r⟩ => ⟨lps', liveLpsIn_mono hle1 hlps',
           h1r.imp id (fun hR => heapReach_mono_le_sub hle1 _ hR)⟩),
         liveNameIn_mono hle1 hng, hngIdx, hm3',
         hsem1, hsem2, hsem3, hsem4,
         liveVLCtxChainWfCastB_mono_on (S := fun _ => True)
           (lkHeapLeOn_mask hextSub.1.to_on) (fun _ _ _ _ => trivial) trivial hsem5,
         hsem6,
         hsem7.imp id (fun hL => liveLpsIn_mono (lkHeapLeOn_mask hextSub.1.to_on) hL),
         hsem8',
         v2LiveVLCtxMatchesStore_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial)
           (lkHeapLeOn_mask hextSub.1.to_on) trivial hsem9⟩

private theorem l3_levelEquiv_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
    dyn H R A F Δ k a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ha : LiveLevelIn H a aE) (hb : LiveLevelIn H b bE)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps aE = some l1 → lkLevelToVLevel lps bE = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    lkLevelIsEquivalentLeSpec (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
  have hAlg0 : LkAlgLevelHeapInvLe H_real R_tot :=
    ⟨hwf, hnd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
    (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have haSub := liveLevelIn_mask_iff.mp (hH ▸ ha)
  have hbSub := liveLevelIn_mask_iff.mp (hH ▸ hb)
  have haNb := liveLevelIn_to_natsBound hSub.2.1 haSub
  have hbNb := liveLevelIn_to_natsBound hSub.2.1 hbSub
  have haR : LiveLevelIn H_real a aE := liveLevelIn_mono (lkHeapStrictSub_le hSub) haSub
  have hbR : LiveLevelIn H_real b bE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hbSub
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  refine ⟨H_real, H_real, R_tot, fun _ => 0, aE, bE, allocMapUnion A_base A,
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF,
    lkTempStateLe_init hAlg0, hExtFr, haR, hbR, haNb, hbNb,
    Or.inl (l3_liveLevelIn_liveObjAt haR), Or.inl (l3_liveLevelIn_liveObjAt hbR), hmem,
    fun res H_real' m' _ hs' hm' hres => ?_⟩
  have hext' : LkHeapExt H_real H_real' := lkTempStateLe_heapExt_H0 hs'
  have hRc' : LkAlgHeapInvLe cfg.M H_real' R_tot := (lkTempStateLe_to_algHeapInvLe hmd hs').1
  have hB' : LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot) :=
    lkHeapMpzBoundWfOnReach_of_leOn hRc'.1 hnd hLive hB0 (fun _ h => h) hext'.1.to_on hRc'.2.2.2.2.1
  let H_sub' := lkHeapUnionReach H_sub H_real' (rcSupp R_tot)
  have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc'.1 hext'.1 hB'
  have hextH : LkHeapExt H (lkHeapMaskTwoZone H_sub') := by
    rw [hH]; exact lkHeapExt_mask (lkHeapUnionReach_ext hSub hext')
  refine hQ res (lkHeapMaskTwoZone H_sub') m' hextH (fun hD' =>
    v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
      hsem6 hsem7 hsem8 hsem9 hext'.1.to_on hRc' hSub' hm' hD') fun hne2 hne0 l1 l2 hl1 hl2 => ?_
  rcases hres with rfl | rfl
  · cases hb0 : ((aE == bE) || (lkLevelNormalizeLex aE == lkLevelNormalizeLex bE) ||
        (lkLevelIsGeqBool aE bE && lkLevelIsGeqBool bE aE)) with
    | true => exact lkLevelEquivBool_sound hb0 hl1 hl2
    | false => rw [hb0] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

private theorem l3_levelListEquivLoop_ok {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0
    fvSt R A F Δ k}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0)) :
    ∀ (aL bL : List LkLevel) {dyn H a b m} {Q : Post [i32]},
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H R A F Δ k m →
      LiveLevelsIn H a aL → LiveLevelsIn H b bL →
      (∀ r dyn' H' m', LkHeapExt H H' →
        dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.fl = dyn.fl →
        dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD → dyn'.er = dyn.er →
        dyn'.lpP = dyn.lpP →
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
          H' R A F Δ k m' →
        (r = 1#32 → ∀ l1 l2,
          lkLevelsToVLevels lps aL = some l1 → lkLevelsToVLevels lps bL = some l2 →
          VLevel.ListEquiv l1 l2) →
        Q (r, ()) m') →
      lkTcLevelListEquivLoop lkLevelIsEquivalentLeSpec cfg.tc cfg.rt cfg.pool
        (Nat.min aL.length bL.length) a b Q m
  | [], bL, dyn, H, a, b, m, Q, hm, ha, hb, hQ => by
    rw [ha]
    refine ⟨Or.inl (by decide), hQ _ dyn H m (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl hm
      fun h1 l1 l2 hl1 hl2 => ?_⟩
    cases bL with
    | nil =>
      simp only [lkLevelsToVLevels, Option.some.injEq] at hl1 hl2
      subst hl1; subst hl2; exact VLevel.ListEquiv.nil
    | cons _ _ =>
      rcases hb with ⟨_, _, hcB, _⟩
      have hbEv : (b &&& 1#64) = 0#64 := by
        have h := hcB.2.1; unfold isTaggedScalar at h; simpa using h
      rw [ite_eq_right (fun h => h.2 hbEv)] at h1; cases h1
  | _ :: _, [], dyn, H, a, b, m, Q, hm, ha, hb, hQ => by
    rw [hb]
    refine ⟨Or.inr (by decide), hQ _ dyn H m (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl hm
      fun h1 _ _ _ _ => ?_⟩
    rcases ha with ⟨_, _, hcA, _⟩
    have haEv : (a &&& 1#64) = 0#64 := by
      have h := hcA.2.1; unfold isTaggedScalar at h; simpa using h
    rw [ite_eq_right (fun h => h.1 haEv)] at h1; cases h1
  | u :: aR, w :: bR, dyn, H, a, b, m, Q, hm, ha, hb, hQ => by
    rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
    have hinv0 := msReach_to_liveHeapInv hm0
    have ha0 : LiveLevelsIn H0 a (u :: aR) := liveLvlsIn_mask_iff.mp (hH0 ▸ ha)
    have hb0 : LiveLevelsIn H0 b (w :: bR) := liveLvlsIn_mask_iff.mp (hH0 ▸ hb)
    rcases ha0 with ⟨haP, taP, hcA, hu0, hta0⟩
    rcases hb0 with ⟨hbP, tbP, hcB, hw0, htb0⟩
    have hu : LiveLevelIn H haP u := hH0 ▸ liveLevelIn_mask_iff.mpr hu0
    have hw : LiveLevelIn H hbP w := hH0 ▸ liveLevelIn_mask_iff.mpr hw0
    have hta : LiveLevelsIn H taP aR := hH0 ▸ liveLvlsIn_mask_iff.mpr hta0
    have htb : LiveLevelsIn H tbP bR := hH0 ▸ liveLvlsIn_mask_iff.mpr htb0
    obtain ⟨_, _, _, _, _, hmA⟩ := liveCtor_sep hinv0 hcA
    obtain ⟨_, _, _, _, _, hmB⟩ := liveCtor_sep hinv0 hcB
    rw [array64_cons, array64_cons, array64_nil,
      show a + 8#64 + 8 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at hmA
    rw [array64_cons, array64_cons, array64_nil,
      show b + 8#64 + 8 = b + 16#64 by rw [BitVec.add_assoc]; rfl] at hmB
    have haEven : (a &&& 1#64) = 0#64 := by
      have h := hcA.2.1; unfold isTaggedScalar at h; simpa using h
    have hbEven : (b &&& 1#64) = 0#64 := by
      have h := hcB.2.1; unfold isTaggedScalar at h; simpa using h
    have hminS : Nat.min (u :: aR).length (w :: bR).length = Nat.min aR.length bR.length + 1 := by
      simp only [List.length_cons, Nat.min_def]; split <;> split <;> omega
    rw [hminS]; dsimp only [lkTcLevelListEquivLoop, lkCps]
    refine ⟨haEven, hbEven, haP, _, by fperm hmA, hbP, _, by fperm hmB,
      l3_levelEquiv_spec hm (fun hle h => extMono hle h) (fun h => extFramed h) hu hw
        fun eq H1 m1 he1 hm1' heqSem => ?_⟩
    have hm1 := hm1' (by ext k; simp)
    by_cases heq2 : eq = 2#32
    · rw [ite_eq_left heq2]
      exact l3_setErr_dn_spec hm1 (fun hle h => extMono hle h) (by decide) (Or.inl rfl)
        fun dyn2 H2 m2 he2 h1 h2 h3 h4 h5 h6 h7 hm2 =>
          hQ 2#32 dyn2 H2 m2 (LkHeapExt.trans he1 he2) h1 h2 h3 h4 h5 h6 h7 hm2
            (fun h => by cases h)
    · rw [ite_eq_right heq2]
      by_cases heq0 : eq = 0#32
      · rw [ite_eq_left heq0]
        exact hQ 0#32 dyn H1 m1 he1 rfl rfl rfl rfl rfl rfl rfl hm1 fun h => by cases h
      · rw [ite_eq_right heq0]
        rcases hm1.to_memSafe with ⟨H10, hm10, hH10⟩
        have hinv1 := msReach_to_liveHeapInv hm10
        have hcA1 : LkTwoZoneCtor H10 LkPersistMap.empty a 1 [haP, taP] [] :=
          lkTwoZoneCtor_mask_iff.mp (hH10 ▸ lkTwoZoneCtor_monoOn he1.1.to_lkHeapMonoOn trivial
            (hH0 ▸ lkTwoZoneCtor_mask_iff.mpr hcA))
        have hcB1 : LkTwoZoneCtor H10 LkPersistMap.empty b 1 [hbP, tbP] [] :=
          lkTwoZoneCtor_mask_iff.mp (hH10 ▸ lkTwoZoneCtor_monoOn he1.1.to_lkHeapMonoOn trivial
            (hH0 ▸ lkTwoZoneCtor_mask_iff.mpr hcB))
        obtain ⟨_, _, _, _, _, hmA1⟩ := liveCtor_sep hinv1 hcA1
        obtain ⟨_, _, _, _, _, hmB1⟩ := liveCtor_sep hinv1 hcB1
        rw [array64_cons, array64_cons, array64_nil,
          show a + 8#64 + 8 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at hmA1
        rw [array64_cons, array64_cons, array64_nil,
          show b + 8#64 + 8 = b + 16#64 by rw [BitVec.add_assoc]; rfl] at hmB1
        refine ⟨taP, _, by fperm hmA1, tbP, _, by fperm hmB1,
          l3_levelListEquivLoop_ok (extInv := extInv) (fun hle h => extMono hle h)
            (fun h => extFramed h) aR bR hm1
            (liveLevelsIn_mono_on he1.1.to_on (fun _ _ _ _ => trivial) trivial hta)
            (liveLevelsIn_mono_on he1.1.to_on (fun _ _ _ _ => trivial) trivial htb)
            fun r dyn2 H2 m2 he2 h1 h2 h3 h4 h5 h6 h7 hm2 hrest =>
              hQ r dyn2 H2 m2 (LkHeapExt.trans he1 he2) h1 h2 h3 h4 h5 h6 h7 hm2
                fun hr1 l1 l2 hl1 hl2 => ?_⟩
        simp only [lkLevelsToVLevels] at hl1 hl2
        cases hu' : lkLevelToVLevel lps u with
        | none => rw [hu'] at hl1; cases hl1
        | some u' =>
          cases hw' : lkLevelToVLevel lps w with
          | none => rw [hw'] at hl2; cases hl2
          | some w' =>
            rw [hu'] at hl1; rw [hw'] at hl2
            cases ha' : lkLevelsToVLevels lps aR with
            | none => rw [ha'] at hl1; cases hl1
            | some a' =>
              cases hb' : lkLevelsToVLevels lps bR with
              | none => rw [hb'] at hl2; cases hl2
              | some b' =>
                rw [ha'] at hl1; rw [hb'] at hl2
                injection hl1 with hEq1; injection hl2 with hEq2; subst hEq1; subst hEq2
                exact VLevel.ListEquiv.cons (heqSem heq2 heq0 u' w' hu' hw')
                  (hrest hr1 a' b' ha' hb')

public section

/-! ## 1. Exact-RC + Semantic Level & ExprEqv Ops on `v2TcSemInvB` -/

/-- Exact-RC + semantic `lk_level_normalizes_to_zero` on `v2TcSemInvB`:
`z ≠ 2#32 → z ≠ 0#32 → ∀ u', lkLevelToVLevel lps uE = some u' → u'.IsZero`! -/
theorem v2Sem_normZero_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k u uE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ z m',
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', lkLevelToVLevel lps uE = some u' → u'.IsZero) →
      Q (z, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_normalizes_to_zero" [i64, i64] [i32]
      (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.normZero_has
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  obtain ⟨regs, live, addrsH, mR, _, _, hdomH, _, hwfOH, hmMH, hmR, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
  have huSub : LiveLevelIn H_sub u uE := liveLevelIn_mask_iff.mp (hH ▸ hu)
  refine ⟨LiveNatIn H_sub, uE, regs, live, mR, hmMH,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmR huSub, fun res regs' m' hsg hm' hres => ?_⟩
  refine hQ res m' (fun hD' =>
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
     hch, hlp, hng, hngIdx, hRep regs' m' hm',
     hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩) fun hne2 hne0 u' htr => ?_
  rcases hres with rfl | rfl
  · cases hz : uE.isAlwaysZero with
    | true => exact lkLevel_isAlwaysZero_toVLevel hz htr
    | false => rw [hz] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

/-- Exact-RC + semantic `lk_level_is_equivalent` on `v2TcSemInvB`:
`r ≠ 2#32 → r ≠ 0#32 → l1.Equiv l2`! -/
theorem v2Sem_levelEquiv_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ha : LiveLevelIn H a aE) (hb : LiveLevelIn H b bE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps aE = some l1 → lkLevelToVLevel lps bE = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hEx8 : ⟨"lk_level_is_equivalent", [i64, i64, i64, i64], [i32], lkLevelIsEquivalentLeSpec,
      false⟩ ∈ sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  exact sfMpzBoundLe_lift_extra (S := lkLevelIsEquivalentLeSpec) hEx8 _ _ _ _
    (l3_levelEquiv_spec hm (fun hle h => extMono hle h) (fun h => extFramed h) ha hb
      fun r H' m' hext' hm' hsem => hQ r H' m' (msStep_of_heapExt hext') hm' hsem)

/-- Exact-RC + semantic `lk_tc_level_list_equiv` on `v2TcSemInvB`:
`r = 1#32 → VLevel.ListEquiv l1 l2`! -/
theorem v2Sem_levelListEquiv_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k a aL b bL m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (ha : LiveLevelsIn H a aL) (hb : LiveLevelsIn H b bL)
    (hQ : ∀ r dyn' H' m', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.fl = dyn.fl →
      dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m') →
      (r = 1#32 → ∀ l1 l2,
        lkLevelsToVLevels lps aL = some l1 → lkLevelsToVLevels lps bL = some l2 →
        VLevel.ListEquiv l1 l2) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  have hEx9 : ⟨"lk_tc_level_list_equiv", [i64, i64, i64], [i32], lkTcLevelListEquivLeSpec,
      false⟩ ∈ sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  apply sfMpzBoundLe_lift_extra (S := lkTcLevelListEquivLeSpec) hEx9
  have hPtrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs0⟩ := hPtrs
  exact ⟨cfg.st, cfg.rt, cfg.pool, Nat.min aL.length bL.length, R0, hptrs0,
    l3_levelListEquivLoop_ok (extInv := extInv) (fun hle h => extMono hle h)
      (fun h => extFramed h) aL bL (v2Sem_drop_ro hm) ha hb
      fun r dyn' H' m' he' h1 h2 h3 h4 h5 h6 h7 hm' hsem =>
        hQ r dyn' H' m' (msStep_of_heapExt he') h1 h2 h3 h4 h5 h6 h7
          (fun hD' => v2Sem_add_ro hm' hD') hsem⟩

/-- Exact-RC + semantic `lk_tc_check_level` on `v2TcSemInvB`:
`r = 1#32 → dyn.lpP ≠ 0#64 → ∃ u', lkLevelToVLevel lps uE = some u'`! -/
theorem v2Sem_checkLevel_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k u uE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ r dyn' H' m', LkHeapExt H H' →
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.fl = dyn.fl →
      dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m') →
      (r = 1#32 → dyn.lpP ≠ 0#64 → ∃ u', lkLevelToVLevel lps uE = some u') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_check_level" [i64, i64] [i32]
      (cfg.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkTcCheckLevelSpec lkLevelCheckStructuralLeSpec)
    (by mem_extra_idx_l3 12)
  dsimp only [lkTcCheckLevelSpec, lkCps]
  have hmNR := v2Sem_drop_ro hm
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  refine ⟨dyn.lpP, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hlp0 : dyn.lpP = 0#64
  · rw [ite_eq_left hlp0]
    exact hQ 1#32 dyn H m (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl
      (fun hD' => v2Sem_add_ro hmNR hD') (fun _ hne => absurd hlp0 hne)
  · rw [ite_eq_right hlp0]
    have hlpsSub : LiveLpsIn H_sub dyn.lpP lps := liveLpsIn_mask_iff.mp (hsem7.resolve_left hlp0)
    have hlpsR : LiveLpsIn H_real dyn.lpP lps := liveLpsIn_mono (lkHeapStrictSub_le hSub) hlpsSub
    refine ⟨cfg.st, cfg.rt, cfg.pool, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
    dsimp only [lkLevelCheckStructuralLeSpec]
    have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
      (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
    have huSub : LiveLevelIn H_sub u uE := liveLevelIn_mask_iff.mp (hH ▸ hu)
    have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 huSub
    have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) huSub
    have hlpsNb : ∀ nm ∈ lps, LkNameNatsBound nm := by
      suffices ∀ (xs : List LkName) (p : BitVec 64), LiveLpsIn H_sub p xs →
          ∀ nm ∈ xs, LkNameNatsBound nm from this lps dyn.lpP hlpsSub
      intro xs; induction xs with
      | nil => intro _ _ _ h; cases h
      | cons nm rest ih =>
        intro p hlpP x hx
        rcases hlpP with ⟨np, tp, _, hnm, htr⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact liveNameIn_to_natsBound hSub.2.1 hnm
        · exact ih tp htr x htl
    refine ⟨cfg.rtNe, H_real, uE, lps, allocMapUnion A_base A,
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF,
      hmpzLe,
      hcsSz, huR, hlpsR, huNb, hlpsNb, hExtFr, hmem,
      fun undef m1 hPar hUndef hm1 => ?_⟩
    have hm1NR : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
        dyn H R A F Δ k m1 :=
      ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
       hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
       hlen, hch, hlp, hng, hngIdx, hm1,
       hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    by_cases hu0 : undef = 0#64
    · rw [ite_eq_left hu0]
      exact hQ 1#32 dyn H m1 (LkHeapExt.refl H) rfl rfl rfl rfl rfl rfl rfl
        (fun hD' => v2Sem_add_ro hm1NR hD') fun _ _ => lkLevelToVLevel_of_paramsIn (hPar hu0)
    · rw [ite_eq_right hu0]
      have hFail0 : ∀ {dn' : BitVec 64} {H1 : LkHeapMap}
          (he1 : LkHeapExt H H1)
          (hm1' : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
            dyn H1 R A F Δ k m1)
          (hdn' : LkLiveObjAtH H1 dn') (code : BitVec 32), code ≠ 0#32 →
          lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, dn', ()) m1
            (fun () m2 => Q (0#32, ()) m2) (fun _ _ _ _ => False) :=
        fun {dn' H1} he1 hm1' hdn' code hc =>
          l3_setErr_dn_spec hm1' (fun hle h => extMono hle h) hc hdn'
            fun dyn2 H2 m2 he2 h1 h2 h3 h4 h5 h6 h7 hm2 =>
              hQ 0#32 dyn2 H2 m2 (LkHeapExt.trans he1 he2) h1 h2 h3 h4 h5 h6 h7
                (fun hD2 => v2Sem_add_ro hm2 hD2) (fun h => by cases h)
      by_cases hu2 : undef = 2#64
      · rw [ite_eq_left hu2]
        exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inl rfl) _ (by decide)
      · rw [ite_eq_right hu2]
        by_cases hu4 : undef = 4#64
        · rw [ite_eq_left hu4]
          exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inl rfl) _ (by decide)
        · rw [ite_eq_right hu4]
          by_cases hu6 : undef = 6#64
          · rw [ite_eq_left hu6]
            exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inl rfl) _ (by decide)
          · rw [ite_eq_right hu6]
            rcases hUndef hu0 with h | h | h | hsc | ⟨hL, nm, hnmR, hnmNb⟩
            · exact absurd h hu2
            · exact absurd h hu4
            · exact absurd h hu6
            · exact hFail0 (LkHeapExt.refl H) hm1NR (Or.inr (Or.inl hsc)) _ (by decide)
            · let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
                rcFull cfg.R_env R q
              let roots' : BitVec 64 → Prop := fun q => rcSupp R_tot0 q ∨ undef = q
              have hBaug : LkHeapMpzBoundWfOnReach H_real roots' :=
                lkHeapMpzBoundWfOnReach_or
                  (lkHeapStrictSub_to_mpzOnReach hSub hmpzLe)
                  (liveNameIn_natsBound_mpzOnReach hwf hmpzLe hnmR hnmNb)
              let H_aug := lkHeapUnionReach H_sub H_real roots'
              have hSubAugAll := lkHeapUnionReach_strictSub hSub hnd hwf (LkHeapLe.refl H_real)
                hBaug
              have hSubAug : LkHeapStrictSub H_aug H_real (rcSupp R_tot0) :=
                ⟨hSubAugAll.1, hSubAugAll.2.1, hSubAugAll.2.2.1,
                  fun p o hr hp => hSubAugAll.2.2.2 p o
                    (heapReach_mono_root (fun _ hq => Or.inl hq) p hr) hp⟩
              have hextAugSub : LkHeapExt H_sub H_aug :=
                lkHeapUnionReach_ext hSub (LkHeapExt.refl H_real)
              have hextAugM : LkHeapExt H (lkHeapMaskTwoZone H_aug) := by
                rw [hH]; exact lkHeapExt_mask hextAugSub
              have hsem8Aug := l3_cachesValid_inc_transfer hSub hSubAug.1 hextAugSub.1 hwf
                (LkHeapLe.refl H_real) hcsWf
                (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega) hsem8
              have hm1Aug : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v
                  pfx0 ng0 fvSt dyn (lkHeapMaskTwoZone H_aug) R A F Δ k m1 :=
                ⟨H_aug, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
                 nodes, rfl, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubAug, hdisjRE,
                 hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
                 hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm1,
                 hsem1, hsem2, hsem3, hsem4,
                 liveVLCtxChainWfCastB_mono_on (S := fun _ => True)
                   (lkHeapLeOn_mask hextAugSub.1.to_on) (fun _ _ _ _ => trivial) trivial hsem5,
                 hsem6,
                 hsem7.imp id (fun hL0 =>
                   liveLpsIn_mono (lkHeapLeOn_mask hextAugSub.1.to_on) hL0),
                 hsem8Aug,
                 v2LiveVLCtxMatchesStore_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial)
                   (lkHeapLeOn_mask hextAugSub.1.to_on) trivial hsem9⟩
              have huLive : LkLiveObjAtH (lkHeapMaskTwoZone H_aug) undef := by
                apply lkLiveObjAtH_mask_iff.mpr
                rcases hL with h0 | hsc | ⟨ou, hou⟩
                · exact Or.inl h0
                · exact Or.inr (Or.inl hsc)
                · exact Or.inr (Or.inr ⟨ou, hSubAugAll.2.2.2 undef ou
                    (TwoZoneReach.root (Or.inr rfl)) hou⟩)
              exact hFail0 hextAugM hm1Aug huLive _ (by decide)

/-- Exact-RC + semantic `lk_expr_eqv` on `v2TcSemInvB`: `r = 1#32 → aE.eqv bE = true`! -/
theorem v2Sem_exprEqv_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m',
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      (r = 1#32 → aE.eqv bE = true) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hmem
    obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hZP
    rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
    exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1
  let H_e := lkExprSubHeap H_sub
  have hSubER : ∀ p o, H_e p = some o → H_real p = some o := fun p o hp =>
    hSub.1 p o (lkExprSubHeap_sub p o hp)
  have htcWf := lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmR, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSubER htcWf.1 hmem
  have haSub : LiveExprIn H_sub a aE := liveExprIn_mask_iff.mp (hH ▸ ha)
  have hbSub : LiveExprIn H_sub b bE := liveExprIn_mask_iff.mp (hH ▸ hb)
  refine ⟨cfg.M, H_e, addrsH, Fsub, aE, bE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcWf,
    hmMH, hmR, lkExprSubHeap_liveExpr haSub, lkExprSubHeap_liveExpr hbSub,
    fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (fun hD' =>
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
     hch, hlp, hng, hngIdx, hRep regs' m' hm',
     hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩) fun h1 => ?_
  rcases hres with rfl | rfl
  · cases hEq : aE.eqv bE with
    | true => rfl
    | false => rw [hEq] at h1; cases h1
  · cases h1

/-! ## 2. Remaining Expr Constructors & Cheap Beta on `v2TcSemInvB` -/

/-- Exact-RC + semantic `lk_expr_mk_const` on `v2TcSemInvB` (returns exact `.const nmN usL`). -/
theorem v2Sem_exprMkConst_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm nmN us usL m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 R nm) us) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us usL) (hdb : ∀ u ∈ usL, u.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmN usL)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_const" [i64, i64, i64] [i64] (cfg.rt, nm, us, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkConst Ψ)
  refine v2Sem_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 R nm) us) p) =
      rcAdd1 (rcAdd1 R_tot0 nm) us := by funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
  have hnmSub := liveNameIn_mask_iff.mp (hH ▸ hnm)
  have husSub := liveLvlsIn_mask_iff.mp (hH ▸ hus)
  have hnmNb := liveNameIn_to_natsBound hSub.2.1 hnmSub
  have husNb := liveLevelsIn_to_natsBound hSub.2.1 husSub
  have hnmR := liveNameIn_mono (lkHeapStrictSub_le hSub) hnmSub
  have husR := liveLevelsIn_mono (lkHeapStrictSub_le hSub) husSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_const hFr (hEq ▸ hSt) hnmR husR hdb hmTZ
    fun r H' m' hle hSt' hm' hres => ?_
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 _ _ (hres hr0).2).2 ⟨hnmNb, husNb⟩)
  obtain ⟨H'_sub, hst, hSub', hRep'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst hRep' fun hr0 =>
    liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2)

/-- Exact-RC + semantic `lk_expr_mk_bvar` on `v2TcSemInvB` (returns exact `.bvar nV`). -/
theorem v2Sem_exprMkBVar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k n nV m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R n) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hn : LiveNatIn H n nV)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar nV)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.rt, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkBVar
  refine v2Sem_algLe_consume (R_out := R) (rc_le_add1 R n) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  by_cases hsc : isTaggedScalar n = false
  · dsimp only [lkExprMkBVarExtSpec]; rw [ite_eq_left hsc]
    have hEq := l3_rcAdd1_eq R_loc cfg.R_env R n
    refine lkAlgLe_dec hFr (hEq ▸ hSt) hmTZ fun _ H' m' hle _ hSt' hm' => ?_
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
    obtain ⟨H'_sub, hst, _, hRep'⟩ := hRep 0#64 H' m' hle
      (by rw [ite_eq_left rfl]; exact hSt') (by rw [ite_eq_left rfl]; exact hB') hm'
    exact hQ 0#64 (lkHeapMaskTwoZone H'_sub) m' hst hRep' (fun h => absurd rfl h)
  · have hscT : isTaggedScalar n = true := by
      cases hsc0 : isTaggedScalar n with
      | false => exact absurd hsc0 hsc
      | true => rfl
    have hStBase : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1,
       lkRcInv_weaken_R (fun p => by simp only [R_tot0, rcFull, rcAdd1]; omega)
         hSt.2.2.2.2.2.2.1, hLive0⟩
    have hnSub := liveNatIn_mask_iff.mp (hH ▸ hn)
    have hnNb := liveNatIn_to_natsBound hSub.2.1 hnSub
    have hnR := liveNatIn_mono (lkHeapStrictSub_le hSub) hnSub
    refine lkAlgLe_expr_mk_bvar hStBase hnR hscT hmTZ fun r H' m' hPin _ hSt' hm' hres => ?_
    have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
      lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h =>
        h) hPin.1.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
      0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
            (hSt'.2.2.1 _ _ (hres hr0)).2 hnNb)
    obtain ⟨H'_sub, hst, hSub', hRep'⟩ := hRep r H' m' hPin.1.to_on hSt' hB' hm'
    exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst hRep' fun hr0 =>
      liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
        (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0))

/-- Exact-RC + semantic `lk_expr_mk_lam` on `v2TcSemInvB` (returns exact
`.lam nmN domE bodyE bi`). -/
theorem v2Sem_exprMkLam_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm nmN dom domE body bodyE bi m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hnm : LiveNameIn H nm nmN) (hdom : LiveExprIn H dom domE) (hbody : LiveExprIn H body bodyE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → ∃ biVal, LiveExprIn H' r (.lam nmN domE bodyE biVal)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
      (cfg.rt, nm, dom, body, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkLam
  refine v2Sem_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) p) =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot0 nm) dom) body := by
    funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
  let biVal : LkBinderInfo := match (bi &&& 3#32).toNat with
    | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
  have hbiMask : (bi &&& 3#32).setWidth 8 = (biVal.toU8.setWidth 32 &&& 3#32).setWidth 8 := by
    have hlt4 : (bi &&& 3#32).toNat < 4 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    apply BitVec.eq_of_toNat_eq; dsimp only [biVal]
    generalize hk : (bi &&& 3#32).toNat = k at hlt4 ⊢
    match k with
    | 0 => rw [BitVec.toNat_setWidth, hk]; decide
    | 1 => rw [BitVec.toNat_setWidth, hk]; decide
    | 2 => rw [BitVec.toNat_setWidth, hk]; decide
    | 3 => rw [BitVec.toNat_setWidth, hk]; decide
    | _ + 4 => omega
  have hnmSub := liveNameIn_mask_iff.mp (hH ▸ hnm)
  have hdomSub := liveExprIn_mask_iff.mp (hH ▸ hdom)
  have hbodySub := liveExprIn_mask_iff.mp (hH ▸ hbody)
  have hnmNb := liveNameIn_to_natsBound hSub.2.1 hnmSub
  have hdomNb := liveExprIn_to_natsBound hSub.2.1 hdomSub
  have hbodyNb := liveExprIn_to_natsBound hSub.2.1 hbodySub
  have hnmR := liveNameIn_mono (lkHeapStrictSub_le hSub) hnmSub
  have hdomR := liveExprIn_mono (lkHeapStrictSub_le hSub) hdomSub
  have hbodyR := liveExprIn_mono (lkHeapStrictSub_le hSub) hbodySub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr) hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  have hSpec := lkAlgLe_expr_mk_binder false (biE := biVal) (X := fun _ _ _ _ => False) hFr
    lkPinBase_empty (lkHeapPin_empty H_real) (fun _ => Nat.zero_le _) (hEq ▸ hSt) hnmR hdomR hbodyR
    hmTZ fun r H' m' _ hle _ hSt' hm' hres => by
      have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
        lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
      have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
        0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
        by_cases hr0 : r = 0#64
        · rw [ite_eq_left hr0]; exact hBbase
        · rw [ite_eq_right hr0]
          exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
            (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
              (hSt'.2.2.1 _ _ (hres hr0).2).2 ⟨hnmNb, hdomNb, hbodyNb⟩)
      obtain ⟨H'_sub, hst, hSub', hRep'⟩ := hRep r H' m' hle hSt' hB' hm'
      exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst hRep' fun hr0 =>
        ⟨biVal, liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
          (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2)⟩
  rcases hSpec with ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, hSucc⟩
  exact ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, fun p m' hp => by
    rcases hp with ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩
    rw [hbiMask] at hm'
    exact hSucc p m' ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩⟩

/-- Exact-RC + semantic `lk_expr_cheap_beta_reduce` on `v2TcSemInvB` (returns exact
`lkExprCheapBetaReduce eE`). -/
theorem v2Sem_cheapBeta_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce eE)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_cheap_beta_reduce" [i64, i64] [i64]
      (cfg.rt, e, ()) m Q (fun _ _ _ _ => False) := by
  have hEx24 : ⟨"lk_expr_cheap_beta_reduce", [i64, i64], [i64], lkExprCheapBetaReduceLeSpec,
      false⟩ ∈ sfMpzBoundLeExtraSpecs := by
    unfold sfMpzBoundLeExtraSpecs; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem)
  apply sfMpzBoundLe_lift_extra (S := lkExprCheapBetaReduceLeSpec) hEx24
  refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have heSub := liveExprIn_mask_iff.mp (hH ▸ he)
  have heNb := liveExprIn_to_natsBound hSub.2.1 heSub
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hAppLt := l3_liveExprIn_appNumArgs_lt_2p61 hSt.1 hmTZ heR
  refine ⟨cfg.M, H_real, R_tot0, ext, eE, F_rest, hFr, hSt, heR, hAppLt, hmTZ,
    fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 _ _ (hres hr0)).2 (lkExprNatsBound_cheapBetaReduce heNb))
  obtain ⟨H'_sub, hst, hSub', hRep'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H'_sub) m' hst hRep' fun hr0 =>
    liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0))

end

#assert_std3 v2Sem_drop_ro
#assert_std3 v2Sem_add_ro
#assert_std3 v2Sem_normZero_ok
#assert_std3 v2Sem_levelEquiv_ok
#assert_std3 v2Sem_levelListEquiv_ok
#assert_std3 v2Sem_checkLevel_ok
#assert_std3 v2Sem_exprEqv_ok
#assert_std3 v2Sem_exprMkConst_ok
#assert_std3 v2Sem_exprMkBVar_ok
#assert_std3 v2Sem_exprMkLam_ok
#assert_std3 v2Sem_cheapBeta_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower3
