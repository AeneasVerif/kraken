/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Meta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 2: `v2TcSemInvB` Exact-RC Combinators & Core Lower Ops
(`SingleFile/UnivV2Tc4Part2Lower1`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Core `v2TcSemInvB` Projections & Exact-RC Repack Combinators:**
   - `v2Sem_to_roDisj`, `v2Sem_to_liveHeapInv`, `v2Sem_to_heapWf`, `v2Sem_to_noDangling`,
     `v2Sem_to_mpzBound`, `v2Sem_mono_frame`, `v2Sem_R_eq`, `v2Sem_rcAdd1_scalar`,
     `v2Sem_repack_sameMeta`, `v2Sem_algLe_{sameR,add1,consume}`.
   - `v2Sem_lift_clean_roDisj`: lifts any `sfMpzBoundLeCompiledEnv Ψ` op (taking `m'.inter ro.mem
     = ∅` in its continuation) straight into `semAt Γ1b k` via `sfMpzBoundLe_lift_clean_externs_Γ1b`
     + `hPresSemAt` + `hMonoSemAt`!
2. **Explicit-`dyn` Structural & Control-Flow Operations on `v2TcSemInvB`:**
   - `v2Sem_inv_{ptrs,err,hooks,eager,lparams,fuel,rec,rec_exit,lctx_save,bufF_rd64,objVec_rd64}`.
3. **Exact-RC Core Runtime & Diagnostic Operations (`sfMpzBoundLeCompiledEnv Ψ`):**
   - `v2Sem_inc_ok`, `v2Sem_dec_ok`, `v2Sem_dec_scalar_ok`, `v2Sem_setErr_ok`, `v2Sem_syncEnv_ok`,
     `v2Sem_tag_expr_ok`, `v2Sem_ctorGet_expr_ok`, `v2Sem_ctorGet_fvar_ok`,
     `v2Sem_ctorGet_lctxType_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower1

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (LkExprMapEntryVal)
open Env.Spec
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.LocalCtxProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc sfMapSlotRc
  LiveVLCtxChainWfCastB liveVLCtxChainWfCastB_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull rc_le_add1 heapReach_mono_root bufF u64VecMem
  array64_frame_rd64)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH LkHeapNoDanglingH LiveLevelsIn)
open UnivTcInferCoreWpRc (LkHeapExt)
open UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcTotalTermBase
open UnivTcTotalTermEnv (AllocFramedIn msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart1 (sfMpzBoundLe_invOps_compiled_rawExt)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2TcTriadCloseInv (lkNameGenFresh)
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeBridge
open UnivV2Tc4Part2Meta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Lower1 leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Cache, Chain, & Lps Transfer Across Exact-RC Heap Steps -/

private theorem l1_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) x := by
  funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

private theorem l1_rcAdd1_ite_eq (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) q) =
      (if r = 0#64 then (fun q => R_loc q + rcFull R_env R q)
       else rcAdd1 (fun q => R_loc q + rcFull R_env R q) r) := by
  by_cases h : r = 0#64
  · simp [h]
  · simp only [h, ↓reduceIte]; exact l1_rcAdd1_eq R_loc R_env R r

private theorem l1_payWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨_, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hZP
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
  exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1

private theorem l1_mapSlotRc_pos {es : List LkExprMapEntryVal} {e : LkExprMapEntryVal}
    (he : e ∈ es) (hst : e.state ≠ 0#32) :
    0 < sfMapSlotRc es e.key ∧ 0 < sfMapSlotRc es e.val := by
  induction es with
  | nil => cases he
  | cons x tl ih =>
    rcases List.mem_cons.mp he with rfl | htl
    · unfold sfMapSlotRc; rw [ite_eq_left hst, ite_eq_left hst]; unfold rcUnit
      exact ⟨by simp; omega, by simp; omega⟩
    · obtain ⟨h1, h2⟩ := ih htl
      unfold sfMapSlotRc; split <;> omega

private theorem l1_caches_step_transfer {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfx0 pfx : LkName} {idx0 idx : Nat}
    {fvSt : SfFVarStore} {H_sub H_sub' H_real H_real' : LkHeapMap}
    {roots roots' : BitVec 64 → Prop} {R_pin : BitVec 64 → Nat} {cs : SfTcCaches}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hwf' : LkHeapWf H_real')
    (hle : LkHeapLeOn (HeapReach H_real roots) H_real H_real')
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q)
    (hRoots' : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots' q)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub) cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub') cs := by
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hLeToSub' : LkHeapLeOn (HeapReach H_real' roots') H_real' H_sub' := fun p o hr hp =>
    ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hMaskToReal' : ∀ p e, LiveExprIn (lkHeapMaskTwoZone H_sub') p e → LiveExprIn H_real' p e :=
    fun p e h => liveExprIn_mono (lkHeapStrictSub_le hSub') (liveExprIn_mask_iff.mp h)
  have hBackOnRoot : ∀ p e, HeapReach H_real roots p →
      (∃ e0, LiveExprIn H_real p e0) →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e → LiveExprIn (lkHeapMaskTwoZone H_sub) p e := by
    intro p e hr ⟨e0, he0⟩ he2
    have he0' : LiveExprIn H_real' p e0 := liveExprIn_mono_on hle (heapClosed_reach _ _) hr he0
    have he2' : LiveExprIn H_real' p e := hMaskToReal' p e he2
    have hEq : e = e0 := liveExprIn_func hwf' he2' he0'
    subst hEq
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr he0)
  have hFwdOnRoot : ∀ p e, HeapReach H_real roots p → HeapReach H_real' roots' p →
      LiveExprIn (lkHeapMaskTwoZone H_sub) p e → LiveExprIn (lkHeapMaskTwoZone H_sub') p e := by
    intro p e hr hr' he1
    have heR : LiveExprIn H_real p e :=
      liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp he1)
    have heR' : LiveExprIn H_real' p e := liveExprIn_mono_on hle (heapClosed_reach _ _) hr heR
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub' (heapClosed_reach _ _) hr' heR')
  rcases hcsWf with ⟨_, _, hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, hs4,
    _, _, hp0, hpr0, _, _, hp1, hpr1, _⟩
  refine v2TcSemCachesValidB_transfer ?_ ?_ hV
  · intro e he hst
    have hCases :
        (e ∈ cs.mInfer.es ∧ ∃ k0 v0, LiveExprIn H_real e.key k0 ∧ LiveExprIn H_real e.val v0) ∨
        (e ∈ cs.mInferOnly.es ∧ ∃ k0 v0, LiveExprIn H_real e.key k0 ∧ LiveExprIn H_real e.val v0) ∨
        (e ∈ cs.mWhnf.es ∧ ∃ k0 v0, LiveExprIn H_real e.key k0 ∧ LiveExprIn H_real e.val v0) ∨
        (e ∈ cs.mWhnfCore.es ∧ ∃ k0 v0, LiveExprIn H_real e.key k0 ∧ LiveExprIn H_real e.val v0) ∨
        (e ∈ cs.mUnfold.es ∧ ∃ k0 v0, LiveExprIn H_real e.key k0 ∧ LiveExprIn H_real e.val v0) := by
      simp only [List.mem_append] at he
      rcases he with (((h0 | h1) | h2) | h3) | h4
      · exact Or.inl ⟨h0, hs0 e h0 hst⟩
      · exact Or.inr (Or.inl ⟨h1, hs1 e h1 hst⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hs2 e h2 hst⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hs3 e h3 hst⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hs4 e h4 hst⟩)))
    have hPos : 0 < sfTcCachesMapRc cs e.key ∧ 0 < sfTcCachesMapRc cs e.val ∧
        (∃ k0, LiveExprIn H_real e.key k0) ∧ (∃ v0, LiveExprIn H_real e.val v0) := by
      rcases hCases with ⟨hm0, k0, v0, hk0, hv0⟩ | ⟨hm1, k0, v0, hk0, hv0⟩ |
        ⟨hm2, k0, v0, hk0, hv0⟩ | ⟨hm3, k0, v0, hk0, hv0⟩ | ⟨hm4, k0, v0, hk0, hv0⟩
      · obtain ⟨p1, p2⟩ := l1_mapSlotRc_pos hm0 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨p1, p2⟩ := l1_mapSlotRc_pos hm1 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨p1, p2⟩ := l1_mapSlotRc_pos hm2 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨p1, p2⟩ := l1_mapSlotRc_pos hm3 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨p1, p2⟩ := l1_mapSlotRc_pos hm4 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
    have hrk : HeapReach H_real roots e.key :=
      TwoZoneReach.root (hRoots e.key (by omega))
    have hrv : HeapReach H_real roots e.val :=
      TwoZoneReach.root (hRoots e.val (by omega))
    have hrv' : HeapReach H_real' roots' e.val :=
      TwoZoneReach.root (hRoots' e.val (by omega))
    exact ⟨fun kE hk2 => hBackOnRoot _ _ hrk hPos.2.2.1 hk2,
      fun vE hv2 => hBackOnRoot _ _ hrv hPos.2.2.2 hv2,
      fun rE hrE => hFwdOnRoot _ _ hrv hrv' hrE⟩
  · intro e he hst
    have hPin : HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b ∧
        (∃ a0, LiveExprIn H_real e.a a0) ∧ (∃ b0, LiveExprIn H_real e.b b0) := by
      rcases List.mem_append.mp he with h0 | h1
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp0 e h0 hst
        exact ⟨(hpr0 e h0 hst).1, (hpr0 e h0 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp1 e h1 hst
        exact ⟨(hpr1 e h1 hst).1, (hpr1 e h1 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
    have hra : HeapReach H_real roots e.a :=
      heapReach_mono_root (fun q hq => hRoots q (by unfold rcSupp at hq; omega)) _ hPin.1
    have hrb : HeapReach H_real roots e.b :=
      heapReach_mono_root (fun q hq => hRoots q (by unfold rcSupp at hq; omega)) _ hPin.2.1
    exact ⟨fun aE ha2 => hBackOnRoot _ _ hra hPin.2.2.1 ha2,
      fun bE hb2 => hBackOnRoot _ _ hrb hPin.2.2.2 hb2⟩

private theorem l1_mask_step_leOn {H_sub H_sub' H_real H_real' : LkHeapMap}
    {roots roots' S_sub : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hle : LkHeapLeOn (HeapReach H_real roots) H_real H_real')
    (hS : ∀ q, S_sub q → HeapReach H_real roots q ∧ HeapReach H_real' roots' q) :
    LkHeapLeOn S_sub (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') := by
  refine lkHeapLeOn_mask fun p o hSp hp => ?_
  have ⟨hr, hr'⟩ := hS p hSp
  obtain ⟨o', ho', hpay, ht, hot, hcs⟩ := hle p o hr (hSub.1 p o hp)
  exact ⟨o', hSub'.2.2.2 p o' hr' ho', hpay, ht, hot, hcs⟩

private theorem l1_mask_chain_transfer {bud env lkenv lps v}
    {H_sub H_sub' H_real H_real' : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    {head : BitVec 64} {es : List (Option LkName × VLocalDecl)}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hle : LkHeapLeOn (HeapReach H_real roots) H_real H_real')
    (hHd : roots head) (hHd' : roots' head)
    (hCh : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H_sub) head es) :
    LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H_sub') head es := by
  let S := HeapReach (lkHeapMaskTwoZone H_sub) (Eq head)
  have hLeS : LkHeapLeOn S (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') := by
    refine l1_mask_step_leOn hSub hSub' hle fun q hq => ?_
    have hqRaw : HeapReach H_sub (Eq head) q := heapReach_mask_iff.mp hq
    have hqReal : HeapReach H_real (Eq head) q :=
      heapReach_mono_le_sub (lkHeapStrictSub_le hSub) q hqRaw
    have hqR : HeapReach H_real roots q :=
      heapReach_mono_root (fun x hx => by subst hx; exact hHd) q hqReal
    have hqR' : HeapReach H_real' roots' q :=
      heapReach_mono_root (fun x hx => by subst hx; exact hHd') q
        (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hle
          (fun x hx => TwoZoneReach.root (by subst hx; exact hHd)) q hqReal)
    exact ⟨hqR, hqR'⟩
  exact liveVLCtxChainWfCastB_mono_on hLeS (heapClosed_reach _ _) (TwoZoneReach.root rfl) hCh

private theorem l1_mask_store_transfer {fvSt : SfFVarStore}
    {H_sub H_sub' H_real H_real' : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    {head : BitVec 64} {n : Nat}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hle : LkHeapLeOn (HeapReach H_real roots) H_real H_real')
    (hHd : roots head) (hHd' : roots' head)
    (hSt : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) head n) :
    v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub') head n := by
  let S := HeapReach (lkHeapMaskTwoZone H_sub) (Eq head)
  have hLeS : LkHeapLeOn S (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') := by
    refine l1_mask_step_leOn hSub hSub' hle fun q hq => ?_
    have hqRaw : HeapReach H_sub (Eq head) q := heapReach_mask_iff.mp hq
    have hqReal : HeapReach H_real (Eq head) q :=
      heapReach_mono_le_sub (lkHeapStrictSub_le hSub) q hqRaw
    have hqR : HeapReach H_real roots q :=
      heapReach_mono_root (fun x hx => by subst hx; exact hHd) q hqReal
    have hqR' : HeapReach H_real' roots' q :=
      heapReach_mono_root (fun x hx => by subst hx; exact hHd') q
        (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hle
          (fun x hx => TwoZoneReach.root (by subst hx; exact hHd)) q hqReal)
    exact ⟨hqR, hqR'⟩
  exact v2LiveVLCtxMatchesStore_mono_on (heapClosed_reach _ _) hLeS (TwoZoneReach.root rfl) hSt

private theorem l1_mask_lps_transfer {lps : List LkName}
    {H_sub H_sub' H_real H_real' : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    {R_env : BitVec 64 → Nat} {lpP : BitVec 64}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hle : LkHeapLeOn (HeapReach H_real roots) H_real H_real')
    (hEnv : ∀ q, rcSupp R_env q → roots q)
    (hEnv' : ∀ q, rcSupp R_env q → roots' q)
    (hlpR : lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real lpP lps' ∧
      (lpP = 1#64 ∨ HeapReach H_real (rcSupp R_env) lpP)))
    (hlpM : lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) lpP lps) :
    lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub') lpP lps := by
  rcases hlpM with rfl | hL
  · exact Or.inl rfl
  · rcases hlpR with rfl | ⟨_, _, h1 | hR⟩
    · exact Or.inl rfl
    · right; rw [h1] at hL ⊢
      cases lps with
      | nil => exact rfl
      | cons _ _ =>
        rcases hL with ⟨_, _, hc, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · right
      have hLeToSub' : LkHeapLeOn (HeapReach H_real' roots') H_real' H_sub' := fun p o hr hp =>
        ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
      have hRtot : HeapReach H_real roots lpP := heapReach_mono_root hEnv _ hR
      have hRtot' : HeapReach H_real' roots' lpP :=
        heapReach_mono_root hEnv' _
          (heapReach_mono_leOn_sub (heapClosed_reach H_real _) (hle.anti (heapReach_mono_root hEnv))
            (fun _ h => TwoZoneReach.root h) _ hR)
      have hLR : LiveLpsIn H_real lpP lps :=
        liveLpsIn_mono (lkHeapStrictSub_le hSub) (liveLpsIn_mask_iff.mp hL)
      have hLR' : LiveLpsIn H_real' lpP lps :=
        liveLpsIn_mono_on hle (heapClosed_reach _ _) hRtot hLR
      exact liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeToSub' (heapClosed_reach _ _) hRtot' hLR')

public section

theorem v2Sem_twoZoneExt_payWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨mZ, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp hZP
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
  exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1

theorem v2Sem_mpzOnReach_incAtN {H_sub H_real : LkHeapMap} {R_tot : BitVec 64 → Nat}
    {x : BitVec 64}
    (hSub : LkHeapStrictSub H_sub H_real (rcSupp R_tot))
    (hwf : LkHeapWf H_real) (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (hmpzLe : LkHeapMpzBoundLe H_real) (hx : LkLiveObjAtH H_sub x) :
    LkHeapMpzBoundWfOnReach (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x)) := by
  have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hmpzLe hx
  refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => hB0.2 p o a s d ls c ?_ hp hpay⟩
  refine heapReach_mono_root (fun q hq => ?_) p hr
  by_cases hqx : q = x
  · exact Or.inr hqx
  · left; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
    unfold rcSupp; omega

/-! ## 1. Core `v2TcSemInvB` Projections & Exact-RC Unpack/Repack Combinators -/

theorem v2Sem_to_roDisj {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    m.inter ro.mem = ∅ := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hD, _⟩; exact hD

theorem v2Sem_to_heapWf {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    LkHeapWf H := by
  rcases h.to_memSafe with ⟨H_sub, hm, rfl⟩
  exact lkHeapMaskTwoZone_wf (msReach_to_heapWf hm)

theorem v2Sem_to_noDangling {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    LkHeapNoDanglingH H :=
  msReachClean_to_noDangling h.to_memSafe

theorem v2Sem_mono_frame {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F F' Δ k m}
    (himp : ∀ m0, F m0 → F' m0)
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F' Δ k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, hD, hmF, rest⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, hD, himp mF hmF, rest⟩

theorem v2Sem_R_eq {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R R' A F Δ k m}
    (hEq : ∀ p, R p = R' p)
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R' A F Δ k m := by
  have hf : R = R' := funext hEq; subst hf; exact h

/-- Master same-metadata exact-RC repack for `v2TcSemInvB`: preserves `(fvSt, dyn, cs, ngPfx, ngIdx,
pfxNm, Δ)` across ANY `LkHeapLeOn` step on `H_real`! -/
theorem v2Sem_repack_sameMeta {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H_sub H_sub' H_real H_real' R R' A F Δ k mF mExt mEnv m' cs R_pin R_ext A_ext
    ngPfx ngIdx pfxNm lctxNodes}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt)
    (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hSub : LkHeapStrictSub H_sub H_real
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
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
    (hlen : lctxNodes.length = Δ.entries.length)
    (hch0 : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng0 : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hsem1 : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm ngIdx.toNat id)
    (hsem2 : v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt)
    (hsem3 : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries)
    (hsem4 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hsem5 : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries)
    (hsem6 : UnivTcCicUnifiedWpBase.SfCtxCompatCastB (fun k => k ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) cfg.lkenv lps v fvSt Δ)
    (hsem7 : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) dyn.lpP lps)
    (hsem8 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) cs)
    (hsem9 : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries.length)
    (hle : LkHeapLeOn
      (HeapReach H_real
        (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real')
    (hRc' : LkAlgHeapInvLe cfg.M H_real'
      (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R' p))
    (hSub' : LkHeapStrictSub H_sub' H_real'
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R' p)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m')
    (hDisj' : m'.inter ro.mem = ∅) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      (lkHeapMaskTwoZone H_sub') R' A F Δ k m' := by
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
  have hlp' : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real' dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real' (rcSupp cfg.R_env) dyn.lpP)) := by
    rcases hlp0 with h0 | ⟨lps', hlps', h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps', ?_, Or.inl h1⟩
      rw [h1] at hlps' ⊢
      cases lps' with
      | nil => exact rfl
      | cons _ _ =>
        rcases hlps' with ⟨_, _, hc, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · exact Or.inr ⟨lps', liveLpsIn_mono_on hleEnv (heapClosed_reach H_real _) hR hlps',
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
    · exact hRc'.2.2.2.2.2.2.2 dyn.d1 (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, rcUnitOpt]
        rw [ite_eq_right h0]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hd2' : LkLiveObjAtH H_real' dyn.d2 := by
    by_cases h0 : dyn.d2 = 0#64
    · exact Or.inl h0
    · exact hRc'.2.2.2.2.2.2.2 dyn.d2 (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, rcUnitOpt]
        rw [ite_eq_right h0]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hd3' : LkLiveObjAtH H_real' dyn.dn := by
    by_cases h0 : dyn.dn = 0#64
    · exact Or.inl h0
    · exact hRc'.2.2.2.2.2.2.2 dyn.dn (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, rcUnitOpt]
        rw [ite_eq_right h0]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hCh' := l1_mask_chain_transfer hSub hSub' hle
    (by unfold rcSupp msLocRc rcUnit; simp; omega)
    (by unfold rcSupp msLocRc rcUnit; simp; omega) hsem5
  have hLp' := l1_mask_lps_transfer hSub hSub' hle
    (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; omega)
    (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; omega) hlp0 hsem7
  have hCs' := l1_caches_step_transfer hSub hSub' hRc'.1 hle hcs0
    (fun q hq => by unfold rcSupp; dsimp only [msLocRc]; omega)
    (fun q hq => by unfold rcSupp; dsimp only [msLocRc]; omega) hsem8
  have hSt' := l1_mask_store_transfer hSub hSub' hle
    (by unfold rcSupp msLocRc rcUnit; simp; omega)
    (by unfold rcSupp msLocRc rcUnit; simp; omega) hsem9
  exact ⟨H_sub', mF, mExt, mEnv, H_real', cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, rfl, hDisj', hmF, hAF, hFr, extMono hleExt hmExt,
    sfEnvCovPinned_mono_on hnd0 hLiveEnv hleEnv hmEnv, hRaw, hSub', hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hRc'.1, hRc'.2.1, hRc'.2.2.1, hRc'.2.2.2.1, hRc'.2.2.2.2.1, hRc'.2.2.2.2.2.1,
    hRc'.2.2.2.2.2.2.1, hRc'.2.2.2.2.2.2.2, hcs', hfl, herr0, hd1', hd2', hd3', hlen, hch', hlp',
    hng', hngIdx, hm', hsem1, hsem2, hsem3, hsem4, hCh', hsem6, hLp', hCs', hSt'⟩

/-- Unpack/repack `v2TcSemInvB` for same-`R` `LkAlgHeapInvLe` ops! -/
theorem v2Sem_algLe_sameR {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m} {P : Prop}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_sub H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      H = lkHeapMaskTwoZone H_sub →
      LkHeapStrictSub H_sub H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ H_real' m',
        LkHeapLeOn (HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)))
          H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' (fun q => R_loc q + rcFull cfg.R_env R q) →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H_sub', MsStep cfg.R_env R H (lkHeapMaskTwoZone H_sub') ∧
          LkHeapStrictSub H_sub' H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) ∧
          (m'.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
              (lkHeapMaskTwoZone H_sub') R A F Δ k m')) →
      P) : P := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
  refine kRun H_sub H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hH hSub hExtFr hRc0 hmem fun H_real' m' hle hRc' hB' hm' => ?_
  let H_sub' := lkHeapReachPart H_real' (rcSupp R_tot)
  have hSub' : LkHeapStrictSub H_sub' H_real' (rcSupp R_tot) := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H (lkHeapMaskTwoZone H_sub') := by
    rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega)
  exact ⟨H_sub', hst', hSub', fun hD' =>
    v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
      hsem6 hsem7 hsem8 hsem9 hle hRc' hSub' hm' hD'⟩

/-- Unpack/repack `v2TcSemInvB` for `LkAlgHeapInvLe` ops returning a new root `r`! -/
theorem v2Sem_algLe_add1 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m} {P : Prop}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_sub H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      H = lkHeapMaskTwoZone H_sub →
      LkHeapStrictSub H_sub H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) H_real' m',
        let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
        let R_tot' := if r = 0#64 then R_tot else rcAdd1 R_tot r
        LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' R_tot' →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot') →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H_sub', MsStep cfg.R_env R H (lkHeapMaskTwoZone H_sub') ∧
          LkHeapStrictSub H_sub' H_real' (rcSupp R_tot') ∧
          (m'.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
              (lkHeapMaskTwoZone H_sub') (if r = 0#64 then R else rcAdd1 R r) A F Δ k m')) →
      P) : P := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
  refine kRun H_sub H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hH hSub hExtFr hRc0 hmem fun r H_real' m' hle hRc' hB' hm' => ?_
  let R_tot' := if r = 0#64 then R_tot else rcAdd1 R_tot r
  let H_sub' := lkHeapReachPart H_real' (rcSupp R_tot')
  have hSub' : LkHeapStrictSub H_sub' H_real' (rcSupp R_tot') := lkHeapReachPart_strictSub hB'
  have hEq := l1_rcAdd1_ite_eq R_loc cfg.R_env R r
  have hst' : MsStep cfg.R_env R H (lkHeapMaskTwoZone H_sub') := by
    rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot']
      split
      · dsimp only [R_tot]; omega
      · unfold rcAdd1; dsimp only [R_tot]; split <;> omega)
  exact ⟨H_sub', hst', hSub', fun hD' =>
    v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
      hsem6 hsem7 hsem8 hsem9 hle (hEq.symm ▸ hRc') (hEq.symm ▸ hSub') hm' hD'⟩

/-- Unpack/repack `v2TcSemInvB` for root-consuming `LkAlgHeapInvLe` ops! -/
theorem v2Sem_algLe_consume {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R_in R_out A F Δ k m} {P : Prop}
    (hRle : ∀ p, R_out p ≤ R_in p)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R_in A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_sub H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      H = lkHeapMaskTwoZone H_sub →
      LkHeapStrictSub H_sub H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R_in q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R_in q) →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) H_real' m',
        let R_tot_out := fun q => R_loc q + rcFull cfg.R_env R_out q
        let R_tot' := if r = 0#64 then R_tot_out else rcAdd1 R_tot_out r
        LkHeapLeOn (HeapReach H_real (rcSupp R_tot_out)) H_real H_real' →
        LkAlgHeapInvLe cfg.M H_real' R_tot' →
        LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot') →
        (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H_sub', MsStep cfg.R_env R_out H (lkHeapMaskTwoZone H_sub') ∧
          LkHeapStrictSub H_sub' H_real' (rcSupp R_tot') ∧
          (m'.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
              (lkHeapMaskTwoZone H_sub') (if r = 0#64 then R_out else rcAdd1 R_out r)
              A F Δ k m')) →
      P) : P := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot_in := fun q => R_loc q + rcFull cfg.R_env R_in q
  let R_tot_out := fun q => R_loc q + rcFull cfg.R_env R_out q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot_in :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
  have hSubOut : LkHeapStrictSub H_sub H_real (rcSupp R_tot_out) := by
    refine ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o ?_ hp⟩
    exact heapReach_mono_root (fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot_out, R_tot_in, R_loc] at hq ⊢
      unfold rcFull at hq ⊢; have := hRle q; omega) p hr
  have hLiveOut : ∀ q, rcSupp R_tot_out q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot_out, R_tot_in, R_loc] at hq ⊢
      unfold rcFull at hq ⊢; have := hRle q; omega)
  refine kRun H_sub H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hH hSub hExtFr hRc0 hmem fun r H_real' m' hle hRc' hB' hm' => ?_
  let R_tot' := if r = 0#64 then R_tot_out else rcAdd1 R_tot_out r
  let H_sub' := lkHeapReachPart H_real' (rcSupp R_tot')
  have hSub' : LkHeapStrictSub H_sub' H_real' (rcSupp R_tot') := lkHeapReachPart_strictSub hB'
  have hEq := l1_rcAdd1_ite_eq R_loc cfg.R_env R_out r
  have hst' : MsStep cfg.R_env R_out H (lkHeapMaskTwoZone H_sub') := by
    rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSubOut hle fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot']
      split
      · dsimp only [R_tot_out]; omega
      · unfold rcAdd1; dsimp only [R_tot_out]; split <;> omega)
  exact ⟨H_sub', hst', hSub', fun hD' =>
    v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSubOut hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLiveOut hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
      hsem6 hsem7 hsem8 hsem9 hle (hEq.symm ▸ hRc') (hEq.symm ▸ hSub') hm' hD'⟩

/-- Generic RO-disjointness + budget-API lifter from `sfMpzBoundLeCompiledEnv Ψ` directly into
`semAt Γ1b k`: automatically discharges `m'.inter ro.mem = ∅` via `hPresSemAt`! -/
theorem v2Sem_lift_clean_roDisj
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresSemAt : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m Q E)
    {ex : Extern} (hex : ex ∈ lkTcFullRecMod.externs)
    (hneU : ex.name ≠ "lk_tc_unfold_definition") (hneQ : ex.name ≠ "lk_env_is_quot_init")
    {xs : Tup Val ex.as} {m : Mem 64} {Q : Post ex.rs}
    (hDisj : m.inter ro.mem = ∅)
    (h : sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m
      (fun r m' => m'.inter ro.mem = ∅ → Q r m') (fun _ _ _ _ => False)) :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) := by
  have h1 := sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hk3 hkb ex hex hneU hneQ
    xs m _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) h
  exact hMonoSemAt _ _ _ _ _ _ _ _ (hPresSemAt _ _ _ _ _ _ _ hDisj h1)
    fun r m' ⟨hd', hq⟩ => hq hd'

/-! ## 2. Explicit-`dyn` Structural & Control-Flow Ops on `v2TcSemInvB` -/

theorem v2Sem_inv_ptrs {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    (∃ R1, (cell64 cfg.tc cfg.st ⋆ R1) m) ∧ (∃ R2, (cell64 cfg.st cfg.rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (cfg.st + 8#64) cfg.pool ⋆ R3) m) ∧
    (∃ R4, (cell64 (cfg.st + 16#64) cfg.envP ⋆ R4) m) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩⟩

theorem v2Sem_inv_err {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell (t := i32) (cfg.tc + 72#64) dyn.err ⋆ R1) m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem
  exact ⟨_, by fperm hmem⟩

theorem v2Sem_inv_hooks {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell64 (cfg.tc + 104#64) cfg.hooks ⋆ R1) m := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨_, by fperm hmem⟩

theorem v2Sem_inv_eager {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ R1) m ∧
      ∀ (er' : BitVec 32) m', (cell (t := i32) (cfg.tc + 36#64) er' ⋆ R1) m' →
        m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
          { dyn with er := er' } H R A F Δ k m' := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem, hsem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨_, by fperm hmem, fun er' m' hm' hD' =>
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes, hH, hD',
     hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd,
     hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
     hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm', hsem⟩⟩

theorem v2Sem_inv_fuel {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell64 (cfg.tc + 64#64) dyn.fl ⋆ R1) m ∧ dyn.fl.toNat ≤ k ∧
      (dyn.fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (dyn.fl - 1#64) ⋆ R1) m' →
        m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
          { dyn with fl := dyn.fl - 1#64 } H R A F Δ (dyn.fl.toNat - 1) m') := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem, hsem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨_, by fperm hmem, hfl, fun hfl0 m' hm' hD' => ?_⟩
  have h1 : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    have hpos : 0 < dyn.fl.toNat := by
      have : dyn.fl.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    rw [BitVec.toNat_sub_of_le (show (1#64 : BitVec 64).toNat ≤ dyn.fl.toNat by
      change 1 ≤ dyn.fl.toNat; omega)]; rfl
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf,
    hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, by rw [h1]; exact Nat.le_refl _,
    herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm', hsem⟩

theorem v2Sem_inv_rec {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1,
      (cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
       cell64 (cfg.tc + 64#64) dyn.fl ⋆ R1) m ∧ dyn.fl.toNat ≤ k ∧
      (dyn.recD.ult dyn.maxRecD = true → dyn.fl ≠ 0#64 → ∀ m',
        (cell64 (cfg.tc + 48#64) (dyn.recD + 1#64) ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
         cell64 (cfg.tc + 64#64) (dyn.fl - 1#64) ⋆ R1) m' →
        m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
          { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 } H R A F Δ
          (dyn.fl.toNat - 1) m') := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem, hsem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨_, by fperm hmem, hfl, fun _ hfl0 m' hm' hD' => ?_⟩
  have h1 : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    have hpos : 0 < dyn.fl.toNat := by
      have : dyn.fl.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz); omega
    rw [BitVec.toNat_sub_of_le (show (1#64 : BitVec 64).toNat ≤ dyn.fl.toNat by
      change 1 ≤ dyn.fl.toNat; omega)]; rfl
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf,
    hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, by rw [h1]; exact Nat.le_refl _,
    herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm', hsem⟩

theorem v2Sem_inv_rec_exit {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell64 (cfg.tc + 48#64) dyn.recD ⋆ R1) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (dyn.recD - 1#64) ⋆ R1) m' →
        m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
          { dyn with recD := dyn.recD - 1#64 } H R A F Δ k m' := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem, hsem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨_, by fperm hmem, fun m' hm' hD' =>
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf,
     hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
     hlp, hng, hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm', hsem⟩⟩

theorem v2Sem_inv_lparams {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k lp m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp cfg.R_env) lp) :
    ∃ R1, (cell64 (cfg.tc + 40#64) dyn.lpP ⋆ R1) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R1) m1 → m1.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
          { dyn with lpP := lp } H R A F Δ k m1) ∧
      (∀ fvSt' dyn' H' R' k' m2, MsStep cfg.R_env R H H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H' R' A F Δ k' m2 →
        ∃ R2, (cell64 (cfg.tc + 40#64) dyn'.lpP ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) dyn.lpP ⋆ R2) m3 → m3.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
              { dyn' with lpP := dyn.lpP } H' R' A F Δ k' m3) := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp0, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hlpR : LiveLpsIn H_real lp lps :=
    liveLpsIn_mono (lkHeapStrictSub_le hSub) (liveLpsIn_mask_iff.mp (hH ▸ hlp))
  have hRlpR : HeapReach H_real (rcSupp cfg.R_env) lp :=
    heapReach_mono_le_sub (lkHeapStrictSub_le hSub) lp (heapReach_mask_iff.mp (hH ▸ hRlp))
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨_, by fperm hmem, fun m1 hm1 hD1 => ?_, ?_⟩
  · exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hH, hD1, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, Or.inr ⟨lps, hlpR, Or.inr hRlpR⟩, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, Or.inr (hH ▸ hlp), hsem8, hsem9⟩
  · intro fvSt' dyn' H' R' k' m2 hst hm2
    rcases hm2 with ⟨H_sub', mF2, mExt2, mEnv2, H_real2, cs2, Rp2, Re2, Ae2, ngP2, ngI2, pfx2,
      nds2, hH', _, hmF2, hAF2, hFr2, hmExt2, hmEnv2, hRaw2, hSub2, hdjRE2, hdjRC2, hdjEC2,
      hdjBA2, hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2, hrc2, hLive2, hcsWf2, hfl2, herr2,
      hd12, hd22, hd32, hlen2, hch2, _, hng2, hngI2, hmem2,
      hs1', hs2', hs3', hs4', hs5', hs6', _, hs8', hs9'⟩
    have hleEnv : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp cfg.R_env))
        (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') :=
      (hH ▸ hH' ▸ hst).anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hEnvSubTot : ∀ q, rcSupp cfg.R_env q →
        rcSupp (fun x => (msLocRc dyn cs R_pin ngPfx x + R_ext x) + rcFull cfg.R_env R x) q :=
      fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega
    have hLeRev : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_sub :=
      fun p o hr hp => ⟨o, hSub.2.2.2 p o (heapReach_mono_root hEnvSubTot p hr) hp,
        rfl, rfl, rfl, rfl⟩
    have hlpPrevR : dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real2 dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real2 (rcSupp cfg.R_env) dyn.lpP)) := by
      rcases hlp0 with h0 | ⟨lps0, hlps0, h1 | hR0⟩
      · exact Or.inl h0
      · refine Or.inr ⟨lps0, ?_, Or.inl h1⟩
        cases lps0 with
        | nil => exact hlps0
        | cons _ _ =>
          rcases hlps0 with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
      · have hR0_m : HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp cfg.R_env) dyn.lpP :=
          heapReach_mask_iff.mpr (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hLeRev
            (fun _ h => TwoZoneReach.root h) _ hR0)
        have hlps0_m : LiveLpsIn (lkHeapMaskTwoZone H_sub) dyn.lpP lps0 :=
          liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeRev (heapClosed_reach H_real _) hR0 hlps0)
        have hR0'_m := heapReach_mono_leOn_sub (heapClosed_reach _ _) hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR0_m
        have hlps0'_m := liveLpsIn_mono_on hleEnv (heapClosed_reach _ _) hR0_m hlps0_m
        exact Or.inr ⟨lps0,
          liveLpsIn_mono (lkHeapStrictSub_le hSub2) (liveLpsIn_mask_iff.mp hlps0'_m),
          Or.inr (heapReach_mono_le_sub (lkHeapStrictSub_le hSub2) _
            (heapReach_mask_iff.mp hR0'_m))⟩
    have hlpPrevM : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub') dyn.lpP lps := by
      rcases hsem7 with h0 | hL
      · exact Or.inl h0
      · rcases hlp0 with h0 | ⟨_, _, h1 | hR0⟩
        · exact Or.inl h0
        · right; rw [h1] at hL ⊢
          cases lps with
          | nil => exact rfl
          | cons _ _ =>
            rcases hL with ⟨_, _, hc, _⟩
            exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
        · right
          have hR0_m : HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp cfg.R_env) dyn.lpP :=
            heapReach_mask_iff.mpr (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hLeRev
              (fun _ h => TwoZoneReach.root h) _ hR0)
          exact liveLpsIn_mono_on hleEnv (heapClosed_reach _ _) hR0_m hL
    unfold msTcFixedMem lkTypeCheckerMem at hmem2
    exact ⟨_, by fperm hmem2, fun m3 hm3 hD3 =>
      ⟨H_sub', mF2, mExt2, mEnv2, H_real2, cs2, Rp2, Re2, Ae2, ngP2, ngI2, pfx2, nds2, hH', hD3,
       hmF2, hAF2, hFr2, hmExt2, hmEnv2, hRaw2, hSub2, hdjRE2, hdjRC2, hdjEC2, hdjBA2, hwf2,
       hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2, hrc2, hLive2, hcsWf2, hfl2, herr2, hd12, hd22, hd32,
       hlen2, hch2, hlpPrevR, hng2, hngI2,
       by unfold msTcFixedMem lkTypeCheckerMem; fperm hm3,
       hs1', hs2', hs3', hs4', hs5', hs6', hlpPrevM, hs8', hs9'⟩⟩

theorem v2Sem_inv_lctx_save {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hCov : ∀ id e0, Δ.lookupFVar id = some e0 → fvSt id ≠ none)
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R1) m ∧
      LiveLctxMemSafe H dyn.head ∧
      (∀ fvSt' dyn' H' R' Δ' k' m',
        UnivTcCicEnvWpBase.SfFVarStore.Le fvSt fvSt' →
        MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) H H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn' H'
          (rcAdd1 R' dyn.head) A F Δ' k' m' →
        ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R2) m'' →
            m''.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
              { dyn' with head := dyn.head, numIdx := dyn.numIdx } H'
              (rcAdd1 R' dyn'.head) A F Δ k' m'') := by
  rcases h with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, nodes, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlen, hch, _, _, _, hmem, _, _, hsem3, hsem4, hsem5, hsem6, _, _, hsem9⟩
  have hLeRev : LkHeapLeOn (HeapReach H_real (rcSupp (fun x => (msLocRc dyn cs R_pin ngPfx x +
      R_ext x) + rcFull cfg.R_env R x))) H_real H_sub :=
    fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hchMask : LiveLctxChainMemSafe (lkHeapMaskTwoZone H_sub) nodes dyn.head :=
    liveLctxChainMemSafe_mask_iff.mpr (liveLctxChainMemSafe_mono_on hLeRev
      (heapClosed_reach H_real _)
      (TwoZoneReach.root (by unfold rcSupp msLocRc rcUnit; simp; omega)) hch)
  unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmem
  refine ⟨_, by fperm hmem, ⟨nodes, hH ▸ hchMask⟩, ?_⟩
  intro fvSt' dyn' H' R' Δ' k' m' hFvLe hst hm'
  rcases hm' with ⟨H_sub', mF', mExt', mEnv', H_real', cs', R_pin', R_ext', A_ext', ngPfx',
    ngIdx', pfxNm', _, hH', _, hmF', hAF', hFr', hmExt', hmEnv', hRaw', hSub', hdjRE', hdjRC',
    hdjEC', hdjBA', hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf', hfl',
    herr0', hd1', hd2', hd3', _, _, hlp', hng', hngIdx', hmem',
    hs1', hs2', _, _, _, _, hs7', hs8', _⟩
  unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem'
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmem'
  refine ⟨_, by fperm hmem', fun m'' hm'' hD'' => ?_⟩
  have hSsh : HeapReach (lkHeapMaskTwoZone H_sub)
      (rcSupp (rcFull cfg.R_env (rcAdd1 (fun _ => 0) dyn.head))) dyn.head :=
    TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp)
  have hstM : MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) (lkHeapMaskTwoZone H_sub)
      (lkHeapMaskTwoZone H_sub') := hH ▸ hH' ▸ hst
  have hchMask' : LiveLctxChainMemSafe (lkHeapMaskTwoZone H_sub') nodes dyn.head :=
    liveLctxChainMemSafe_mono_on hstM (heapClosed_reach _ _) hSsh hchMask
  have hch' : LiveLctxChainMemSafe H_real' nodes dyn.head :=
    liveLctxChainMemSafe_mono_on (lkHeapStrictSub_le hSub').to_on (fun _ _ _ _ => trivial) trivial
      (liveLctxChainMemSafe_mask_iff.mp hchMask')
  have hChWf' : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub') dyn.head Δ.entries :=
    liveVLCtxChainWfCastB_mono_on hstM (heapClosed_reach _ _) hSsh hsem5
  have hStWf' : v2LiveVLCtxMatchesStore fvSt' (lkHeapMaskTwoZone H_sub') dyn.head
      Δ.entries.length :=
    v2LiveVLCtxMatchesStore_mono_store hFvLe
      (v2LiveVLCtxMatchesStore_mono_on (heapClosed_reach _ _) hstM hSsh hsem9)
  have hCompat' : UnivTcCicUnifiedWpBase.SfCtxCompatCastB (fun k => k ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) cfg.lkenv lps v fvSt' Δ := by
    intro id d e' hfv hlu
    cases h0 : fvSt id with
    | some d0 =>
      have hEq : d = d0 := Option.some.inj (hfv.symm.trans (hFvLe id d0 h0))
      subst hEq; exact hsem6 id d e' h0 hlu
    | none => exact False.elim (hCov id e' hlu h0)
  let dyn'' : SfTcDyn := { dyn' with head := dyn.head, numIdx := dyn.numIdx }
  have hRcEq : (fun p => (msLocRc dyn'' cs' R_pin' ngPfx' p + R_ext' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn'.head) p) =
      fun p => (msLocRc dyn' cs' R_pin' ngPfx' p + R_ext' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn.head) p := by
    funext p; dsimp only [msLocRc, dyn'', diagRc]
    by_cases h1 : p = dyn.head <;> by_cases h2 : p = dyn'.head <;>
      simp only [rcUnit, rcFull, rcAdd1, h1, h2, ↓reduceIte] <;> omega
  exact ⟨H_sub', mF', mExt', mEnv', H_real', cs', R_pin', R_ext', A_ext', ngPfx', ngIdx',
    pfxNm', nodes, hH', hD'', hmF', hAF', hFr', hmExt', hmEnv', hRaw', by rw [hRcEq]; exact hSub',
    hdjRE', hdjRC', hdjEC', hdjBA', hwf', hnd', hmd', hmpz', hmpzLe', hcsSz',
    by rw [hRcEq]; exact hrc', by rw [hRcEq]; exact hLive', hcsWf', hfl', herr0', hd1', hd2', hd3',
    hlen, hch', hlp', hng', hngIdx',
    by unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem; dsimp only [dyn'']
       rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]; fperm hm'',
    hs1', hs2', hsem3, hsem4, hChWf', hCompat', hs7', hs8', hStWf'⟩

theorem v2Sem_inv_bufF_rd64 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F data capB ptrs Δ k m}
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A
      (bufF data capB ptrs F) Δ k m)
    (hd0 : data ≠ 0#64) (i : Nat) (hi : i < ptrs.length) :
    ∃ R0, (cell64 (data + BitVec.ofNat 64 (i * 8)) (ptrs[i]'hi) ⋆ R0) m := by
  rcases h with ⟨_, mVF, _, _, _, _, _, _, _, _, _, _, _, _, _, hVF, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  rw [bufF, ite_eq_right hd0] at hVF
  have h1 := sep_mono (P := Eq mVF) (fun _ hx => hx ▸ hVF) (by fperm hmem)
  unfold u64VecMem at h1; exact array64_frame_rd64 (by fperm h1) i hi

theorem v2Sem_inv_objVec_rd64 {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A_base F_base A F data sz cap capB ptrs Δ k m}
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F)
    (h : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (i : Nat) (hi : i < ptrs.length) :
    ∃ R0, (cell64 (data + BitVec.ofNat 64 (i * 8)) (ptrs[i]'hi) ⋆ R0) m := by
  rcases h with ⟨_, mVF, _, _, _, _, _, _, _, _, _, _, _, _, _, hVF, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
  by_cases hd0 : data = 0#64
  · have ⟨_, _, _, hp0, _⟩ := htok.2.2.2.1 hd0; rw [hp0] at hi; cases hi
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := htok.2.2.2.2 hd0
    have h1 := sep_mono (P := Eq mVF) (fun _ hx => hx ▸ hVF) (by fperm hmem)
    unfold u64VecMem at h1; exact array64_frame_rd64 (by fperm h1) i hi

/-! ## 3. Core Exact-RC Runtime & Diagnostic Operations (`sfMpzBoundLeCompiledEnv Ψ`) -/

theorem v2Sem_inc_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k x m} {Q : Post []}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hx : LkLiveObjAtH H x)
    (hQ : ∀ H' m', LkHeapExt H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (rcAdd1 R x) A F Δ k m') → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_inc" [i64] [] (x, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
  have hpayWf0 := v2Sem_twoZoneExt_payWf hmem
  have hxSub : LkLiveObjAtH H_sub x := lkLiveObjAtH_mask_iff.mp (hH ▸ hx)
  have hxR : LkLiveObjAtH H_real x :=
    hxSub.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, hSub.1 x o ho⟩)
  refine lkAlgLe_inc hRc0 hxR hmem fun m' hle hRc' hm' => ?_
  have hext : LkHeapExt H_real (H_real.incAtN x 1) := lkHeapExt_of_incAtN H_real x
  have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x)) := by
    have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe hxSub
    refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => hB0.2 p o a s d ls c ?_ hp hpay⟩
    refine heapReach_mono_root (fun q hq => ?_) p hr
    by_cases hqx : q = x
    · exact Or.inr hqx
    · left; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
      unfold rcSupp; omega
  have hEq := l1_rcAdd1_eq R_loc cfg.R_env R x
  let H_sub' := lkHeapUnionReach H_sub (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x))
  have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc'.1 hext.1 hB'
  have hextH : LkHeapExt H (lkHeapMaskTwoZone H_sub') := by
    rw [hH]; exact lkHeapExt_mask (lkHeapUnionReach_ext hSub hext)
  exact hQ (lkHeapMaskTwoZone H_sub') m' hextH fun hD' =>
    v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
      hsem6 hsem7 hsem8 hsem9 hle.to_on (hEq.symm ▸ hRc') (hEq.symm ▸ hSub') hm' hD'

theorem v2Sem_dec_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k x m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R x) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_dec" [i64, i64] [i32] (cfg.rt, x, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  refine v2Sem_algLe_consume (R_out := R) (rc_le_add1 R x) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest _ hSub hFr hRc0 hmTZ hRep => ?_
  have hEq := l1_rcAdd1_eq R_loc cfg.R_env R x
  have hpayWf0 := v2Sem_twoZoneExt_payWf hmTZ
  have hB0 : LkHeapMpzBoundWfOnReach H_real
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q)) :=
    lkHeapStrictSub_to_mpzOnReach hSub hRc0.2.2.2.2.1
  refine lkAlgLe_dec hFr (hEq ▸ hRc0) hmTZ fun r H_real' m' hle hsub hRc' hm' => ?_
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hRc0.1 hpayWf0 hB0 hRc'.2.2.2.2.1 hsub fun q hq => by
      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; dsimp only at hq ⊢; split <;> omega
  obtain ⟨H_sub', hst', _, hRep'⟩ := hRep 0#64 H_real' m' hle
    (by rw [ite_eq_left rfl]; exact hRc') (by rw [ite_eq_left rfl]; exact hB') hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' fun hD' => by
    have h1 := hRep' hD'; rw [ite_eq_left rfl] at h1; exact h1

theorem v2Sem_dec_scalar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k m} {Q : Post [i32]}
    (_hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_dec" [i64, i64] [i32] (cfg.rt, 1#64, ()) m Q
      (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
    (Or.inl (Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact hQ 0#32)))

theorem v2Sem_syncEnv_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k m} {Q : Post []}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hQ : Q () m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_sync_env" [i64] [] (cfg.tc, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm.to_memSafe with ⟨H_sub, hm0, _⟩
  exact sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSyncEnv _ _ _ _
    (msReach_syncEnv_spec hm0 hQ)

theorem v2Sem_tag_expr_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ t,
      (t = 0#32 → ∃ i, eE = .bvar i) → (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 2#32 → ∃ id, eE = .mvar id) → (t = 3#32 → ∃ u, eE = .sort u) →
      (t = 4#32 → ∃ nm ls, eE = .const nm ls) → (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 6#32 → ∃ nm d b bi, eE = .lam nm d b bi) →
      (t = 7#32 → ∃ nm d b bi, eE = .forallE nm d b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 9#32 → ∃ l, eE = .lit l) → (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
      (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
        t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty val b nd, eE = .letE nm ty val b nd) → Q (t, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_obj_tag" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) :=
  (sfMpzBoundLe_invOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ).tag_expr_ok hm.to_memSafe he hQ

theorem v2Sem_ctorGet_expr_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE idx m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hIdx :
      (idx = 0#32 ∧ ∃ u, eE = .sort u) ∨ (idx = 0#32 ∧ ∃ l, eE = .lit l) ∨
      (idx = 0#32 ∧ ∃ f a, eE = .app f a) ∨ (idx = 1#32 ∧ ∃ f a, eE = .app f a) ∨
      (idx = 0#32 ∧ ∃ nm ls, eE = .const nm ls) ∨ (idx = 1#32 ∧ ∃ nm ls, eE = .const nm ls) ∨
      (idx = 0#32 ∧ ∃ nm d b bi, eE = .lam nm d b bi) ∨
      (idx = 1#32 ∧ ∃ nm d b bi, eE = .lam nm d b bi) ∨
      (idx = 2#32 ∧ ∃ nm d b bi, eE = .lam nm d b bi) ∨
      (idx = 0#32 ∧ ∃ nm d b bi, eE = .forallE nm d b bi) ∨
      (idx = 1#32 ∧ ∃ nm d b bi, eE = .forallE nm d b bi) ∨
      (idx = 2#32 ∧ ∃ nm d b bi, eE = .forallE nm d b bi) ∨
      (idx = 0#32 ∧ ∃ nm ty val b nd, eE = .letE nm ty val b nd) ∨
      (idx = 1#32 ∧ ∃ nm ty val b nd, eE = .letE nm ty val b nd) ∨
      (idx = 2#32 ∧ ∃ nm ty val b nd, eE = .letE nm ty val b nd) ∨
      (idx = 3#32 ∧ ∃ nm ty val b nd, eE = .letE nm ty val b nd) ∨
      (idx = 1#32 ∧ ∃ md ch, eE = .mdata md ch) ∨
      (idx = 0#32 ∧ ∃ sn i pe, eE = .proj sn i pe) ∨
      (idx = 1#32 ∧ ∃ sn i pe, eE = .proj sn i pe) ∨
      (idx = 2#32 ∧ ∃ sn i pe, eE = .proj sn i pe))
    (hQ : ∀ val, (∀ R', RcReachMs cfg.R_env R' H e → RcReachMs cfg.R_env R' H val) →
      (∀ u, idx = 0#32 → eE = .sort u → LiveLevelIn H val u) →
      (∀ l, idx = 0#32 → eE = .lit l → LiveLitIn H val l) →
      (∀ f a, idx = 0#32 → eE = .app f a → LiveExprIn H val f) →
      (∀ f a, idx = 1#32 → eE = .app f a → LiveExprIn H val a) →
      (∀ nm ls, idx = 0#32 → eE = .const nm ls → LiveNameIn H val nm) →
      (∀ nm ls, idx = 1#32 → eE = .const nm ls → LiveLevelsIn H val ls) →
      (∀ nm d b bi, idx = 0#32 → eE = .lam nm d b bi → LiveNameIn H val nm) →
      (∀ nm d b bi, idx = 1#32 → eE = .lam nm d b bi → LiveExprIn H val d) →
      (∀ nm d b bi, idx = 2#32 → eE = .lam nm d b bi → LiveExprIn H val b) →
      (∀ nm d b bi, idx = 0#32 → eE = .forallE nm d b bi → LiveNameIn H val nm) →
      (∀ nm d b bi, idx = 1#32 → eE = .forallE nm d b bi → LiveExprIn H val d) →
      (∀ nm d b bi, idx = 2#32 → eE = .forallE nm d b bi → LiveExprIn H val b) →
      (∀ nm ty valE b nd, idx = 0#32 → eE = .letE nm ty valE b nd → LiveNameIn H val nm) →
      (∀ nm ty valE b nd, idx = 1#32 → eE = .letE nm ty valE b nd → LiveExprIn H val ty) →
      (∀ nm ty valE b nd, idx = 2#32 → eE = .letE nm ty valE b nd → LiveExprIn H val valE) →
      (∀ nm ty valE b nd, idx = 3#32 → eE = .letE nm ty valE b nd → LiveExprIn H val b) →
      (∀ md ch, idx = 1#32 → eE = .mdata md ch → LiveExprIn H val ch) →
      (∀ sn i pe, idx = 0#32 → eE = .proj sn i pe → LiveNameIn H val sn) →
      (∀ sn i pe, idx = 1#32 → eE = .proj sn i pe → LiveNatIn H val i) →
      (∀ sn i pe, idx = 2#32 → eE = .proj sn i pe → LiveExprIn H val pe) →
      Q (val, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_ctor_get" [i64, i32] [i64] (e, idx, ()) m Q
      (fun _ _ _ _ => False) :=
  (sfMpzBoundLe_invOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ).ctorGet_expr_ok
    hm.to_memSafe he hRe hIdx hQ

theorem v2Sem_ctorGet_fvar_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e fid m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e (.fvar fid)) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ np, LiveNameIn H np fid → Q (np, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_ctor_get" [i64, i32] [i64] (e, 0#32, ()) m Q
      (fun _ _ _ _ => False) :=
  (sfMpzBoundLe_invOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ).ctorGet_fvar_ok
    hm.to_memSafe he hRe hQ

theorem v2Sem_ctorGet_lctxType_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k d fid m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hd : LiveLctxEntryMemSafe H d fid)
    (hQ : ∀ typ tyE, LiveExprIn H typ tyE → Q (typ, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_ctor_get" [i64, i32] [i64] (d, 3#32, ()) m Q
      (fun _ _ _ _ => False) :=
  (sfMpzBoundLe_invOps_compiled_rawExt cfg rawBase extInv
    (fun hle h => extMono hle h) (fun h => extFramed h) Ψ).ctorGet_lctxType_ok
    hm.to_memSafe hd hQ

/-- `lk_tc_set_err` on `v2TcSemInvB`, preserving `dyn.{head,numIdx,er,lpP,recD,maxRecD,fl,pad}`
and ALL semantic invariants! -/
theorem v2Sem_setErr_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k c e1 e2 nm m} {Q : Post []}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hc : c ≠ 0#32)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', LkHeapExt H H' →
      (m'.inter ro.mem = ∅ →
        ∃ dyn', dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
          dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
          dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m') →
      Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
      (cfg.tc, c, e1, e2, nm, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr
  have hmF0 := hm
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, lctxNodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, _, _, _, hlen, hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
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
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    exact hQ H m (LkHeapExt.refl H) fun _ =>
      ⟨dyn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmF0⟩
  · rw [ite_eq_right herr]; intro m1 hm1
    have herrEq : dyn.err = 0#32 := Decidable.of_not_not herr
    obtain ⟨hd10, hd20, hd30⟩ := herr0 herrEq
    have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
    have h80 : cfg.tc + 72#64 + 8#64 = cfg.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
    have h88 : cfg.tc + 72#64 + 16#64 = cfg.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
    have h96 : cfg.tc + 72#64 + 24#64 = cfg.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
    have hliveUp : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        LkHeapExt Ha Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun {_ _ x} hle hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := hle.1 x ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    let mkSt (d1A d2A dnA : BitVec 64) (HsubA Ha : LkHeapMap) (ma : Mem 64) : Prop :=
      let dynA : SfTcDyn := { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
      let RtotA := fun p => (msLocRc dynA cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p
      LkHeapExt H_sub HsubA ∧ LkHeapExt H_real Ha ∧ LkHeapStrictSub HsubA Ha (rcSupp RtotA) ∧
      LkAlgHeapInvLe cfg.M Ha RtotA ∧
      (LkTwoZoneExtInv cfg.rt Ha LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfg dynA ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) ma
    have hStepInc : ∀ {d1A d2A dnA HsubA Ha ma x} (hx : LkLiveObjAtH H_sub x),
        mkSt d1A d2A dnA HsubA Ha ma →
        ∀ (Q1 : Post []),
          (∀ m' Hsub' Ha',
            LkHeapExt H_sub Hsub' → LkHeapExt H_real Ha' →
            LkHeapStrictSub Hsub' Ha'
              (rcSupp (rcAdd1 (fun p =>
                (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
                  cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x)) →
            LkAlgHeapInvLe cfg.M Ha'
              (rcAdd1 (fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
                cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x) →
            (LkTwoZoneExtInv cfg.rt Ha' LkPersistMap.empty (allocMapUnion A_base A) ⋆
             (msTcFixedMem cfg { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA } ngPfx ngIdx ⋆
              cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' →
            Q1 () m') →
          lkIncSpec (x, ()) ma Q1 (fun _ _ _ _ => False) := by
      intro d1A d2A dnA HsubA Ha ma x hx ⟨hExtS, hExtR, hSubA, hRcA, hmA⟩ Q1 hK
      have hxSub : LkLiveObjAtH HsubA x := hliveUp hExtS hx
      have hxA : LkLiveObjAtH Ha x :=
        hxSub.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
          Or.inr (Or.inr ⟨o, hSubA.1 x o ho⟩)
      have hpayWfA := v2Sem_twoZoneExt_payWf hmA
      refine lkAlgLe_inc hRcA hxA hmA fun m' _ hRc' hm' => ?_
      have hextInc : LkHeapExt Ha (Ha.incAtN x 1) := lkHeapExt_of_incAtN Ha x
      have hB' : LkHeapMpzBoundWfOnReach (Ha.incAtN x 1)
          (rcSupp (rcAdd1 (fun p =>
            (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
              cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x)) := by
        have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSubA hRcA.1 hpayWfA hRcA.2.2.2.2.1 hxSub
        refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => hB0.2 p o a s d ls c ?_ hp hpay⟩
        refine heapReach_mono_root (fun q hq => ?_) p hr
        by_cases hqx : q = x
        · exact Or.inr hqx
        · left; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq
          unfold rcSupp; omega
      let Hsub' := lkHeapUnionReach HsubA (Ha.incAtN x 1)
        (rcSupp (rcAdd1 (fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
          cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) x))
      have hSub' := lkHeapUnionReach_strictSub hSubA hRcA.2.1 hRc'.1 hextInc.1 hB'
      exact hK m' Hsub' (Ha.incAtN x 1) (hExtS.trans (lkHeapUnionReach_ext hSubA hextInc))
        (hExtR.trans hextInc) hSub' hRc' hm'
    have hFinish : ∀ {d1A d2A dnA HsubA Ha ma}, mkSt d1A d2A dnA HsubA Ha ma → Q () ma := by
      intro d1A d2A dnA HsubA Ha ma ⟨hExtS, hExtR, hSubA, hLeA, hmA⟩
      let dynA : SfTcDyn := { dyn with err := c, d1 := d1A, d2 := d2A, dn := dnA }
      have hEnvLe : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real Ha := hExtR.1.to_on
      have hLiveCS : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q →
          LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by unfold rcSupp at hq ⊢; unfold rcFull msLocRc; dsimp only at hq ⊢; omega)
      have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only at hq ⊢; omega)
      have hcsA : SfMemSafeCachesWf Ha R_pin cs :=
        sfMemSafeCachesWf_mono_on hnd hLiveCS hExtR.1.to_on hcsWf
      have hchA : LiveLctxChainMemSafe Ha lctxNodes dyn.head :=
        liveLctxChainMemSafe_mono_on hExtR.1.to_on (fun _ _ _ _ => trivial) trivial hch
      have hlpA : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn Ha dyn.lpP lps' ∧
          (dyn.lpP = 1#64 ∨ HeapReach Ha (rcSupp cfg.R_env) dyn.lpP)) := by
        rcases hlp with h0 | ⟨lps', hlps', h1 | hR⟩
        · exact Or.inl h0
        · exact Or.inr ⟨lps', liveLpsIn_mono hExtR.1 hlps', Or.inl h1⟩
        · exact Or.inr ⟨lps', liveLpsIn_mono hExtR.1 hlps', Or.inr
            (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hEnvLe
              (fun _ h => TwoZoneReach.root h) _ hR)⟩
      have hdLive : ∀ x, (∀ q, rcUnitOpt x q ≤ diagRc dynA q) → LkLiveObjAtH Ha x :=
        fun x hleX => by
        by_cases hx0 : x = 0#64
        · exact Or.inl hx0
        · exact hLeA.2.2.2.2.2.2.2 x (by
            have hx1 := hleX x
            simp only [dynA, rcSupp, msLocRc, rcUnitOpt, rcUnit, ite_eq_right hx0,
              ↓reduceIte] at hx1 ⊢; omega)
      have hChSem' := l1_mask_chain_transfer hSub hSubA hExtR.1.to_on
        (by unfold rcSupp msLocRc rcUnit; simp; omega)
        (by unfold rcSupp msLocRc rcUnit; simp; omega) hsem5
      have hLpSem' := l1_mask_lps_transfer hSub hSubA hExtR.1.to_on
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; omega)
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; unfold rcFull; omega) hlp hsem7
      have hCsSem' := l1_caches_step_transfer hSub hSubA hLeA.1 hExtR.1.to_on hcsWf
        (fun q hq => by unfold rcSupp; dsimp only [msLocRc]; omega)
        (fun q hq => by unfold rcSupp; dsimp only [msLocRc]; omega) hsem8
      have hStSem' := l1_mask_store_transfer hSub hSubA hExtR.1.to_on
        (by unfold rcSupp msLocRc rcUnit; simp; omega)
        (by unfold rcSupp msLocRc rcUnit; simp; omega) hsem9
      exact hQ (lkHeapMaskTwoZone HsubA) ma (hH ▸ lkHeapExt_mask hExtS) fun hD' =>
        ⟨dynA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         HsubA, mF, mExt, mEnv, Ha, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         rfl, hD', hmF, hAF, hFr, extMono hExtR.1.to_on hmExt,
         sfEnvCovPinned_mono_on hnd hLiveEnv hEnvLe hmEnv, hRaw, hSubA, hdisjRE, hdisjRC,
         hdisjEC, hdisjBA, hLeA.1, hLeA.2.1, hLeA.2.2.1, hLeA.2.2.2.1, hLeA.2.2.2.2.1,
         hLeA.2.2.2.2.2.1, hLeA.2.2.2.2.2.2.1, hLeA.2.2.2.2.2.2.2, hcsA, hfl,
         fun hc0 => absurd hc0 hc,
         hdLive dynA.d1 (fun q => by unfold diagRc; omega),
         hdLive dynA.d2 (fun q => by unfold diagRc; omega),
         hdLive dynA.dn (fun q => by unfold diagRc; omega),
         hlen, hchA, hlpA, liveNameIn_mono hExtR.1 hng, hngIdx, hmA,
         hsem1, hsem2, hsem3, hsem4, hChSem', hsem6, hLpSem', hCsSem', hStSem'⟩
    have doNm : ∀ {d1A d2A HsubA Ha ma}, mkSt d1A d2A 0#64 HsubA Ha ma →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
         else Q () ma) := by
      intro d1A d2A HsubA Ha ma hstA
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]
        refine hStepInc (lkLiveObjAtH_mask_iff.mp (hH ▸ hnm)) hstA _
          fun m6 Hsub6 H6 hExtS6 hExtR6 hSub6 hLe6 hm6 => ?_
        have hEq6 : rcAdd1 (fun p =>
              (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := 0#64 } cs R_pin ngPfx p +
                R_ext p) + rcFull cfg.R_env R p) nm =
            fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := d2A, dn := nm }
              cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
          funext p; by_cases hp : p = nm <;>
            simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right hnm0, hp,
              ↓reduceIte] <;> omega
        have hm6' : (cell64 (cfg.tc + 96#64) 0#64 ⋆
            (LkTwoZoneExtInv cfg.rt H6 LkPersistMap.empty (allocMapUnion A_base A) ⋆
             cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
             cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
             cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
             cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
             cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
             cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
             cell64 (cfg.tc + 80#64) d1A ⋆ cell64 (cfg.tc + 88#64) d2A ⋆
             cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m6 := by
          unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm6
          rw [h76, h80, h88, h96] at hm6; fperm hm6
        refine ⟨0#64, _, hm6', fun m7 hm7 => hFinish (d1A := d1A) (d2A := d2A) (dnA := nm)
          ⟨hExtS6, hExtR6, hEq6 ▸ hSub6, hEq6 ▸ hLe6, ?_⟩⟩
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]; fperm hm7
      · rw [ite_eq_right hnm0]; exact hFinish hstA
    have doE2 : ∀ {d1A HsubA Ha ma}, mkSt d1A 0#64 0#64 HsubA Ha ma →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
         else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
         else Q () ma) := by
      intro d1A HsubA Ha ma hstA
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine hStepInc (lkLiveObjAtH_mask_iff.mp (hH ▸ he2)) hstA _
          fun m4 Hsub4 H4 hExtS4 hExtR4 hSub4 hLe4 hm4 => ?_
        have hEq4 : rcAdd1 (fun p =>
              (msLocRc { dyn with err := c, d1 := d1A, d2 := 0#64, dn := 0#64 } cs R_pin ngPfx p +
                R_ext p) + rcFull cfg.R_env R p) e2 =
            fun p => (msLocRc { dyn with err := c, d1 := d1A, d2 := e2, dn := 0#64 }
              cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
          funext p; by_cases hp : p = e2 <;>
            simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right he20, hp,
              ↓reduceIte] <;> omega
        have hm4' : (cell64 (cfg.tc + 88#64) 0#64 ⋆
            (LkTwoZoneExtInv cfg.rt H4 LkPersistMap.empty (allocMapUnion A_base A) ⋆
             cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
             cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
             cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
             cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
             cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
             cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
             cell64 (cfg.tc + 80#64) d1A ⋆ cell64 (cfg.tc + 96#64) 0#64 ⋆
             cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
             cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
             cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
             cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m4 := by
          unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm4
          rw [h76, h80, h88, h96] at hm4; fperm hm4
        refine ⟨0#64, _, hm4', fun m5 hm5 => doNm (d1A := d1A) (d2A := e2)
          ⟨hExtS4, hExtR4, hEq4 ▸ hSub4, hEq4 ▸ hLe4, ?_⟩⟩
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]; fperm hm5
      · rw [ite_eq_right he20]; exact doNm hstA
    have hLoc0 : (fun p => (msLocRc { dyn with err := c, d1 := 0#64, d2 := 0#64, dn := 0#64 }
          cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; dsimp only [msLocRc, diagRc]; rw [hd10, hd20, hd30]
    have hSt1 : mkSt 0#64 0#64 0#64 H_sub H_real m1 :=
      ⟨LkHeapExt.refl H_sub, LkHeapExt.refl H_real, hLoc0 ▸ hSub,
       hLoc0 ▸ v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive,
       by rw [hd10, hd20, hd30] at hm1; unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine hStepInc (lkLiveObjAtH_mask_iff.mp (hH ▸ he1)) hSt1 _
        fun m2 Hsub2 H2 hExtS2 hExtR2 hSub2 hLe2 hm2 => ?_
      have hEq2 : rcAdd1 (fun p =>
            (msLocRc { dyn with err := c, d1 := 0#64, d2 := 0#64, dn := 0#64 } cs R_pin ngPfx p +
              R_ext p) + rcFull cfg.R_env R p) e1 =
          fun p => (msLocRc { dyn with err := c, d1 := e1, d2 := 0#64, dn := 0#64 }
            cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; by_cases hp : p = e1 <;>
          simp only [msLocRc, diagRc, rcUnitOpt, rcAdd1, rcUnit, ite_eq_right he10, hp,
            ↓reduceIte] <;> omega
      have hm2' : (cell64 (cfg.tc + 80#64) 0#64 ⋆
          (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (allocMapUnion A_base A) ⋆
           cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
           cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
           cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
           cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
           cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
           cell (t := i32) (cfg.tc + 72#64) c ⋆ cell (t := i32) (cfg.tc + 76#64) dyn.pad ⋆
           cell64 (cfg.tc + 88#64) 0#64 ⋆ cell64 (cfg.tc + 96#64) 0#64 ⋆
           cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
           cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
           cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
           cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
           Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m2 := by
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm2
        rw [h76, h80, h88, h96] at hm2; fperm hm2
      refine ⟨0#64, _, hm2', fun m3 hm3 => doE2 (d1A := e1)
        ⟨hExtS2, hExtR2, hEq2 ▸ hSub2, hEq2 ▸ hLe2, ?_⟩⟩
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76, h80, h88, h96]; fperm hm3
    · rw [ite_eq_right he10]; exact doE2 hSt1

end

#assert_std3 v2Sem_twoZoneExt_payWf
#assert_std3 v2Sem_mpzOnReach_incAtN
#assert_std3 v2Sem_to_roDisj
#assert_std3 v2Sem_to_heapWf
#assert_std3 v2Sem_to_noDangling
#assert_std3 v2Sem_mono_frame
#assert_std3 v2Sem_R_eq
#assert_std3 v2Sem_repack_sameMeta
#assert_std3 v2Sem_algLe_sameR
#assert_std3 v2Sem_algLe_add1
#assert_std3 v2Sem_algLe_consume
#assert_std3 v2Sem_lift_clean_roDisj
#assert_std3 v2Sem_inv_ptrs
#assert_std3 v2Sem_inv_err
#assert_std3 v2Sem_inv_hooks
#assert_std3 v2Sem_inv_eager
#assert_std3 v2Sem_inv_fuel
#assert_std3 v2Sem_inv_rec
#assert_std3 v2Sem_inv_rec_exit
#assert_std3 v2Sem_inv_lparams
#assert_std3 v2Sem_inv_lctx_save
#assert_std3 v2Sem_inv_bufF_rd64
#assert_std3 v2Sem_inv_objVec_rd64
#assert_std3 v2Sem_inc_ok
#assert_std3 v2Sem_dec_ok
#assert_std3 v2Sem_dec_scalar_ok
#assert_std3 v2Sem_syncEnv_ok
#assert_std3 v2Sem_tag_expr_ok
#assert_std3 v2Sem_ctorGet_expr_ok
#assert_std3 v2Sem_ctorGet_fvar_ok
#assert_std3 v2Sem_ctorGet_lctxType_ok
#assert_std3 v2Sem_setErr_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower1
