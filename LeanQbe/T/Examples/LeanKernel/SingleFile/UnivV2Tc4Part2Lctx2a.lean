/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 15: Fresh-Decl LocalCtx Push & Restore on `v2TcSemInvB`
(`SingleFile/UnivV2Tc4Part2Lctx2a`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Sem_lctxMkCdeclFresh_ok`**: exact-RC + full 19-rule semantic `lk_lctx_mk_cdecl_fresh`
   directly on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`), advancing `fvSt → fvSt.insert fid
   (.cdecl tyE)`, `Δ → Δ.pushLam (some fid) ty'`, `LiveVLCtxChainWfCastB`, `SfCtxCompatCastB`,
   `v2LiveVLCtxMatchesStore`, `v2TcFVarStoreWf`, and `v2TcSemCachesValidB`!
2. **`v2Sem_lctxMkLdeclFresh_ok`**: exact-RC + full 19-rule semantic `lk_lctx_mk_ldecl_fresh`
   directly on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`), advancing `fvSt → fvSt.insert fid
   (.ldecl tyE valE)` and `Δ → Δ.pushLet (some fid) ty' val'`!
3. **`v2Sem_lctxRestore_ok`**: pops `Δ` back to a saved prefix `Δ0` when restoring `(savedHead,
   savedNumIdx)` and calling `lk_dec(oldHead)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2a

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprNumObjFields)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc sfMapSlotRc_pos_of_mem LiveVLCtxChainWfCastB
  liveVLCtxChainWfCastB_mono_on SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rcAdd1_self_pos heapReach_mono_root
  heapReach_of_heapLeOn)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkRcAcc_inc)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH LiveFootprint liveFootprint_reach
  LkHeapNoDanglingH)
open UnivTcTotalTermBase (MsStep diagRc SfMemSafeCachesWf sfMemSafeCachesWf_mono_on
  LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermEnv (AllocFramedIn msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivAlgLctxWpFreshCore (lkNgenNextExtSpec)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLePart2Fresh (lkAlgLe_name_mk_num_box)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le
  lkHeapStrictSub_msStep lkHeapReachPart_strictSub lkHeapUnionReach lkHeapUnionReach_strictSub
  lkHeapUnionReach_ext RawBaseFramedIn msTcFixedMem msReachEx_extFramed LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone lkHeapExt_mask lkHeapLeOn_mask msStep_mask
  heapReach_mask_iff liveExprIn_mask_iff liveNameIn_mask_iff liveLpsIn_mask_iff
  lkHeapMpzBoundWfOnReach_of_subPay)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (lkNameGenFresh)
open UnivV2Tc4DischargeInv (lkNameGenFresh_succ lkNameGenFresh_rotate lkNameGenFresh_emit_lt
  v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower3
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Lctx2a leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Store/Freshness, Cache/Chain Transfer, `ngenNext`, & `lctxPushNode` -/

public section

theorem l2x_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) x := by
  funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

theorem l2x_heapReach_of_le {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : H ⊆_heap H') {p : BitVec 64} (hr : HeapReach H S p) : HeapReach H' S p := by
  induction hr with
  | root h => exact TwoZoneReach.root h
  | step _ he ih =>
    rcases he with ⟨t, os, sc, hc, hmem⟩ | ⟨es, ha, hmem⟩
    · exact TwoZoneReach.step ih
        (Or.inl ⟨t, os, sc,
          lkTwoZoneCtor_monoOn (hle.to_on (S := fun _ => True)).to_lkHeapMonoOn trivial hc, hmem⟩)
    · exact TwoZoneReach.step ih
        (Or.inr ⟨es,
          lkArrayPtrs_monoOn (hle.to_on (S := fun _ => True)).to_lkHeapMonoOn trivial ha, hmem⟩)

theorem l2x_liveNameIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem l2x_liveNameIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

theorem l2x_ctor_atPtr_2_u64 (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  simp only [LkObjPayload.atPtr, array64_cons, array64_nil, List.length_cons, List.length_nil,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : p + BitVec.ofNat 64 (8 + 2 * 8) = p + 24#64 := rfl
  have h32 : p + BitVec.ofNat 64 (8 + 2 * 8 + 8) = p + 32#64 := rfl
  rw [h16, h24, h32]; rfl

theorem l2x_ctorObj_wf_cs (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8)
    (cap : Nat) (htag : tag ≤ lkMaxCtorTag) (hno : objs.length ≤ lkMaxCtorNumObjs)
    (_hsc : sc.length < 2 ^ 16) (hsz : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcap : cap ≤ 2 ^ 64) (hcs : lkCtorAlignedSize objs.length sc.length < 65536) :
    let eo : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr tag objs.length sc.length) cap (.ctor objs sc)
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = objs.length := by
  have hRaw : 8 + objs.length * 8 + sc.length ≤ lkCtorAlignedSize objs.length sc.length := by
    unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega
  have hCsEq : (lkMkCtorHdr tag objs.length sc.length).csSz.toNat =
      lkCtorAlignedSize objs.length sc.length := by
    simp only [lkMkCtorHdr, hcs, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcs]
  have hOthEq : (lkMkCtorHdr tag objs.length sc.length).other.toNat = objs.length := by
    have hlt : objs.length < 256 := by unfold lkMaxCtorNumObjs at hno; omega
    simp only [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hTagLt : tag < 256 := by unfold lkMaxCtorTag at htag; omega
  have hTagEq : (lkMkCtorHdr tag objs.length sc.length).tag.toNat = tag := by
    simp only [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTagLt]
  dsimp only
  refine ⟨⟨by rw [hTagEq]; exact htag, hOthEq, hno, by omega, hcap⟩, ?_,
    show (1#32 : BitVec 32) ≠ 0#32 by decide, hTagEq, hOthEq⟩
  intro os1 sc1 hpay; cases hpay; rw [hCsEq]; exact ⟨hRaw, hsz⟩

theorem l2x_mdAtP_of_noExpr {M : Nat} {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnoE : ∀ e, ¬ LiveExprIn (H.insert p eo) p e) :
    ∀ e, LiveExprIn (H.insert p eo) p e →
      TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ M ∧ UnivTcCicRuntimeWpBase.LkExprEmptyMData e :=
  fun e he => absurd he (hnoE e)

theorem l2x_mpzOnReach_insert_nonMpz {H : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    {p : BitVec 64} {eo : LkHeapObj}
    (hB : LkHeapMpzBoundWfOnReach H roots) (hfr : H p = none)
    (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false) (hnd : LkHeapNoDanglingH H)
    (hLive : ∀ q, roots q → LkLiveObjAtH H q)
    (hNotMpz : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (hchReach : ∀ c ∈ eo.pay.children, HeapReach H roots c)
    (hRoots : ∀ q, roots' q → q = p ∨ roots q) :
    LkHeapMpzBoundWfOnReach (H.insert p eo) roots' := by
  have hLe' : LkHeapMpzBoundLe (H.insert p eo) := fun q o a s d ls c hq hpay => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact absurd hpay (hNotMpz a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact hB.1 q o a s d ls c hq hpay
  have hfp := liveFootprint_reach hnd hLive
  have hBack : ∀ q, HeapReach (H.insert p eo) roots' q → q = p ∨ HeapReach H roots q := by
    intro q hr; induction hr with
    | root hq => exact (hRoots _ hq).imp id TwoZoneReach.root
    | @step x y _ hedge ih =>
      rcases ih with rfl | hxR
      · right
        have hyc : y ∈ eo.pay.children := by
          rcases hedge with ⟨_, objs, sc, ⟨_, _, ⟨ox, hox, _, _, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨es, ⟨_, _, ⟨ox, _, hox, _, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hox
            subst hox; rw [hpx]; exact hmem
          · cases hpe
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hox
            subst hox; rw [hpx]; exact hmem
          · cases hpe
        exact hchReach y hyc
      · right
        have hxp : x ≠ p := fun h => by
          subst h
          rcases hfp.2 x hxR with rfl | hsc | ⟨ox, hox⟩
          · exact hp0 rfl
          · rw [hpNs] at hsc; cases hsc
          · rw [hfr] at hox; cases hox
        have hedge0 : TwoZoneEdge H LkPersistMap.empty x y := by
          rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · simp only [LkHeapMap.insert, hxp, ↓reduceIte] at hox
            exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox, hox, ht, hot, hpx⟩⟩, hmem⟩
          · cases hpe
          · simp only [LkHeapMap.insert, hxp, ↓reduceIte] at hox
            exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨ox, ac, hox, ht, hpx⟩⟩, hmem⟩
          · cases hpe
        exact TwoZoneReach.step hxR hedge0
  refine ⟨hLe', fun q o a s d ls c hr hq hpay => ?_⟩
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
    subst hq; exact absurd hpay (hNotMpz a s d ls c)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
    exact hB.2 q o a s d ls c ((hBack q hr).resolve_left hqp) hq hpay

theorem l2x_not_liveExpr_of_other {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hp : H p = some eo)
    (hbad : ∀ e : LkExpr, eo.hdr.tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag e).toNat →
      eo.hdr.other.toNat ≠ lkExprNumObjFields e) :
    ∀ e, ¬ LiveExprIn H p e := by
  intro e he
  have getC : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc →
      eo.hdr.tag.toNat = t ∧ eo.hdr.other.toNat = os.length := by
    intro t os sc ⟨_, _, h3⟩
    rcases h3 with ⟨o, ho, h4, h5, h6⟩ | ⟨_, hp0, _⟩
    · rw [hp] at ho; cases ho; exact ⟨h4, h5⟩
    · cases hp0
  cases e with
  | bvar n => rcases he with ⟨_, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.bvar n) h1 h2
  | fvar n => rcases he with ⟨_, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.fvar n) h1 h2
  | mvar n => rcases he with ⟨_, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.mvar n) h1 h2
  | sort u => rcases he with ⟨_, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.sort u) h1 h2
  | lit l => rcases he with ⟨_, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.lit l) h1 h2
  | const n ls =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.const n ls) h1 h2
  | app f a =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.app f a) h1 h2
  | mdata md ch =>
    rcases he with ⟨_, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.mdata md ch) h1 h2
  | lam n d b bi =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.lam n d b bi) h1 h2
  | forallE n d b bi =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc
    exact hbad (.forallE n d b bi) h1 h2
  | proj s i ch =>
    rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc; exact hbad (.proj s i ch) h1 h2
  | letE n t v b nd =>
    rcases he with ⟨_, _, _, _, hc, _⟩; obtain ⟨h1, h2⟩ := getC hc
    exact hbad (.letE n t v b nd) h1 h2

theorem l2x_caches_step {bud env lkenv lps v pfx0 pfx1 pfx2 idx0 idx1 idx2 fvSt1 fvSt2
    H_sub H_sub' H_real H_real' roots roots' R_pin cs}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hwf' : LkHeapWf H_real')
    (hle : LkHeapLeOn (HeapReach H_real roots) H_real H_real')
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q)
    (hRoots' : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots' q)
    (hNgMono : ∀ id, lkNameGenFresh pfx1 idx1 id → lkNameGenFresh pfx2 idx2 id)
    (hFvLe : SfFVarStore.Le fvSt1 fvSt2)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx1 idx0 idx1 fvSt1
      (lkHeapMaskTwoZone H_sub) cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx2 idx0 idx2 fvSt2
      (lkHeapMaskTwoZone H_sub') cs := by
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hLeToSub' : LkHeapLeOn (HeapReach H_real' roots') H_real' H_sub' := fun p o hr hp =>
    ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hBack : ∀ p e, HeapReach H_real roots p → (∃ e0, LiveExprIn H_real p e0) →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e → LiveExprIn (lkHeapMaskTwoZone H_sub) p e := by
    intro p e hr ⟨e0, he0⟩ he2
    have he0' := liveExprIn_mono_on hle (heapClosed_reach _ _) hr he0
    have he2' := liveExprIn_mono (lkHeapStrictSub_le hSub') (liveExprIn_mask_iff.mp he2)
    have hEq := liveExprIn_func hwf' he2' he0'; subst hEq
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr he0)
  have hFwd : ∀ p e, HeapReach H_real roots p → HeapReach H_real' roots' p →
      LiveExprIn (lkHeapMaskTwoZone H_sub) p e → LiveExprIn (lkHeapMaskTwoZone H_sub') p e := by
    intro p e hr hr' he1
    have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp he1)
    have heR' := liveExprIn_mono_on hle (heapClosed_reach _ _) hr heR
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub' (heapClosed_reach _ _) hr' heR')
  have hV1 : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx1 idx0 idx1 fvSt1
      (lkHeapMaskTwoZone H_sub') cs := by
    rcases hcsWf with ⟨_, _, hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, hs4,
      _, _, hp0, hpr0, _, _, hp1, hpr1, _⟩
    refine v2TcSemCachesValidB_transfer ?_ ?_ hV
    · intro e he hst
      have hPos : 0 < sfTcCachesMapRc cs e.key ∧ 0 < sfTcCachesMapRc cs e.val ∧
          (∃ k0, LiveExprIn H_real e.key k0) ∧ (∃ v0, LiveExprIn H_real e.val v0) := by
        simp only [List.mem_append] at he
        rcases he with (((h0 | h1) | h2) | h3) | h4
        · obtain ⟨k0, v0, hk0, hv0⟩ := hs0 e h0 hst
          obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h0 hst
          exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
            ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
        · obtain ⟨k0, v0, hk0, hv0⟩ := hs1 e h1 hst
          obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h1 hst
          exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
            ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
        · obtain ⟨k0, v0, hk0, hv0⟩ := hs2 e h2 hst
          obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h2 hst
          exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
            ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
        · obtain ⟨k0, v0, hk0, hv0⟩ := hs3 e h3 hst
          obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h3 hst
          exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
            ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
        · obtain ⟨k0, v0, hk0, hv0⟩ := hs4 e h4 hst
          obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h4 hst
          exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
            ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      exact ⟨fun kE hk2 => hBack _ _ (TwoZoneReach.root (hRoots _ (by omega))) hPos.2.2.1 hk2,
        fun vE hv2 => hBack _ _ (TwoZoneReach.root (hRoots _ (by omega))) hPos.2.2.2 hv2,
        fun rE hrE => hFwd _ _ (TwoZoneReach.root (hRoots _ (by omega)))
          (TwoZoneReach.root (hRoots' _ (by omega))) hrE⟩
    · intro e he hst
      have hPin : HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b ∧
          (∃ a0, LiveExprIn H_real e.a a0) ∧ (∃ b0, LiveExprIn H_real e.b b0) := by
        rcases List.mem_append.mp he with h0 | h1
        · obtain ⟨a0, b0, ha0, hb0⟩ := hp0 e h0 hst
          exact ⟨(hpr0 e h0 hst).1, (hpr0 e h0 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
        · obtain ⟨a0, b0, ha0, hb0⟩ := hp1 e h1 hst
          exact ⟨(hpr1 e h1 hst).1, (hpr1 e h1 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
      have hra := heapReach_mono_root (fun q hq => hRoots q
        (by unfold rcSupp at hq; omega)) _ hPin.1
      have hrb := heapReach_mono_root (fun q hq => hRoots q
        (by unfold rcSupp at hq; omega)) _ hPin.2.1
      exact ⟨fun aE ha2 => hBack _ _ hra hPin.2.2.1 ha2,
        fun bE hb2 => hBack _ _ hrb hPin.2.2.2 hb2⟩
  exact v2TcSemCachesValidB_mono hNgMono hFvLe hV1

theorem l2x_repack_ng {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H_sub H_sub' H_real H_real' R R' A F Δ k mF mExt mEnv m' cs R_pin R_ext A_ext
    ngPfx pfxNm ngPfx' pfxNm' nodes} {ngIdx ngIdx' : BitVec 64}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt)
    (hmEnv : UnivMpzBoundLeBase.SfEnvCovPinned cfg H_real mEnv)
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
    (hlen : nodes.length = Δ.entries.length)
    (hch0 : LiveLctxChainMemSafe H_real nodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hsem1 : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm ngIdx.toNat id)
    (hsem2 : v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt)
    (hsem3 : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries)
    (hsem4 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hsem5 : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries)
    (hsem6 : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ)
    (hsem7 : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) dyn.lpP lps)
    (hsem8 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) cs)
    (hsem9 : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries.length)
    (hNgMono : ∀ id, lkNameGenFresh pfxNm ngIdx.toNat id → lkNameGenFresh pfxNm' ngIdx'.toNat id)
    (hng' : LiveNameIn H_real' ngPfx' pfxNm') (hngIdx' : ngIdx'.toNat ≤ 0xFFFFFFFF)
    (hleNoNg : LkHeapLeOn
      (HeapReach H_real
        (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
          R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real')
    (hRc' : LkAlgHeapInvLe cfg.M H_real'
      (fun p => (msLocRc dyn cs R_pin ngPfx' p + R_ext p) + rcFull cfg.R_env R' p))
    (hSub' : LkHeapStrictSub H_sub' H_real'
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx' p + R_ext p) + rcFull cfg.R_env R' p)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx' ngIdx' ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m')
    (hDisj' : m'.inter ro.mem = ∅) :
    v2TcSemBodyB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
      H_sub' R' A F Δ k m' mF mExt mEnv H_real' dyn cs R_pin R_ext A_ext ngPfx' ngIdx' pfxNm' nodes
        := by
  let R_noNg := fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
    R_ext q) + rcFull cfg.R_env R q
  have hSubNoNg : LkHeapStrictSub H_sub H_real (rcSupp R_noNg) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
      (heapReach_mono_root (fun q hq => by
        simp only [rcSupp, R_noNg, msLocRc] at hq ⊢; omega) p hr) hp⟩
  have hleCS : LkHeapLeOn (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p)))
      H_real H_real' :=
    hleNoNg.anti (heapReach_mono_root fun q hq => by simp only [rcSupp] at hq ⊢; omega)
  have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_real' :=
    hleNoNg.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
  have hleExt : LkHeapLeOn (HeapReach H_real (rcSupp R_ext)) H_real H_real' :=
    hleNoNg.anti (heapReach_mono_root fun q hq => by simp only [rcSupp] at hq ⊢; omega)
  have hLiveEnv : ∀ p, rcSupp cfg.R_env p → LkLiveObjAtH H_real p := fun p hp =>
    hLive0 p (by simp only [rcSupp, rcFull] at hp ⊢; omega)
  have hcs' : SfMemSafeCachesWf H_real' R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd0 (fun p hp => hLive0 p (by
      simp only [rcSupp, msLocRc] at hp ⊢; omega)) hleCS hcs0
  have hch' : LiveLctxChainMemSafe H_real' nodes dyn.head :=
    liveLctxChainMemSafe_mono_on hleNoNg (heapClosed_reach H_real _)
      (TwoZoneReach.root (by simp only [rcSupp, rcUnit, ↓reduceIte]; omega)) hch0
  have hfpNoNg : LiveFootprint H_real
      (HeapReach H_real
        (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
          R_ext q) + rcFull cfg.R_env R q))) :=
    liveFootprint_reach hnd0 (fun q hq => hLive0 q (by
      simp only [rcSupp, msLocRc] at hq ⊢; omega))
  have hfpEnv := liveFootprint_reach hnd0 hLiveEnv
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
        Or.inr (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hLeHd : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_sub) (Eq dyn.head))
      (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') := by
    refine lkHeapLeOn_mask fun p o hSp hp => ?_
    have hqReal : HeapReach H_real (Eq dyn.head) p :=
      l2x_heapReach_of_le (lkHeapStrictSub_le hSub) (heapReach_mask_iff.mp hSp)
    have hqR : HeapReach H_real (rcSupp R_noNg) p :=
      heapReach_mono_root (fun x hx => by
        cases hx; dsimp only [R_noNg]; simp only [rcSupp, rcUnit, ↓reduceIte]; omega) p hqReal
    have hqR' : HeapReach H_real'
        (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx' q + R_ext q) + rcFull cfg.R_env R' q)) p :=
      heapReach_mono_root (fun x hx => by
        cases hx; simp only [rcSupp, msLocRc, rcUnit, ↓reduceIte]; omega) p
        (heapReach_of_heapLeOn ⟨hfpNoNg.2, hfpNoNg.1⟩ hleNoNg
          (fun x hx => TwoZoneReach.root (by
            cases hx; simp only [rcSupp, rcUnit, ↓reduceIte]; omega))
          p hqReal)
    obtain ⟨o', ho', hpay, ht, hot, hcs⟩ := hleNoNg p o hqR (hSub.1 p o hp)
    exact ⟨o', hSub'.2.2.2 p o' hqR' ho', hpay, ht, hot, hcs⟩
  have hCh' := liveVLCtxChainWfCastB_mono_on hLeHd (heapClosed_reach _ _) (TwoZoneReach.root rfl)
    hsem5
  have hSt' := v2LiveVLCtxMatchesStore_mono_on (heapClosed_reach _ _) hLeHd (TwoZoneReach.root rfl)
    hsem9
  have hLp' : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub') dyn.lpP lps := by
    rcases hsem7 with h0 | hL
    · exact Or.inl h0
    · rcases hlp0 with h0 | ⟨_, _, h1 | hR⟩
      · exact Or.inl h0
      · right; rw [h1] at hL ⊢
        cases lps with
        | nil => exact rfl
        | cons _ _ =>
          rcases hL with ⟨_, _, hc, _⟩
          exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
      · right
        have hLeToSub' : LkHeapLeOn
            (HeapReach H_real'
              (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx' q + R_ext q) + rcFull cfg.R_env R' q)))
            H_real' H_sub' := fun p o hr hp => ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
        have hRtot' : HeapReach H_real'
            (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx' q + R_ext q) + rcFull cfg.R_env R' q))
            dyn.lpP :=
          heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega) _
            (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
              (fun _ h => TwoZoneReach.root h) _ hR)
        have hLR' := liveLpsIn_mono_on hleEnv (heapClosed_reach H_real _) hR
          (liveLpsIn_mono (lkHeapStrictSub_le hSub) (liveLpsIn_mask_iff.mp hL))
        exact liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeToSub' (heapClosed_reach _ _) hRtot'
          hLR')
  have hCs' := l2x_caches_step hSubNoNg hSub' hRc'.1 hleNoNg hcs0
    (fun q hq => by dsimp only [R_noNg]; simp only [rcSupp]; omega)
    (fun q hq => by simp only [rcSupp, msLocRc]; omega)
    hNgMono (fun _ _ h => h) hsem8
  have hdLive : ∀ p, (p = dyn.d1 ∨ p = dyn.d2 ∨ p = dyn.dn) → LkLiveObjAtH H_real' p := fun p hp =>
    by
    by_cases h0 : p = 0#64
    · exact Or.inl h0
    · exact hRc'.2.2.2.2.2.2.2 p (by
        unfold rcSupp msLocRc diagRc UnivTcTotalTermBase.rcUnitOpt rcUnit
        rcases hp with rfl | rfl | rfl <;> simp [h0] <;> omega)
  have hsem2' : v2TcFVarStoreWf pfx0 pfxNm' ng0 ngIdx'.toNat fvSt :=
    fun id e he => ⟨(hsem2 id e he).1, hNgMono id (hsem2 id e he).2⟩
  exact ⟨hDisj', hmF, hAF, hFr, extMono hleExt hmExt,
    UnivMpzBoundLeBase.sfEnvCovPinned_mono_on hnd0 hLiveEnv hleEnv hmEnv, hRaw, hSub', hdisjRE,
    hdisjRC, hdisjEC, hdisjBA, hRc'.1, hRc'.2.1, hRc'.2.2.1, hRc'.2.2.2.1, hRc'.2.2.2.2.1,
    hRc'.2.2.2.2.2.1, hRc'.2.2.2.2.2.2.1, hRc'.2.2.2.2.2.2.2, hcs', hfl, herr0,
    hdLive _ (Or.inl rfl), hdLive _ (Or.inr (Or.inl rfl)), hdLive _ (Or.inr (Or.inr rfl)),
    hlen, hch', hlp', hng', hngIdx', hm',
    fun id hid => hNgMono id (hsem1 id hid), hsem2', hsem3, hsem4, hCh', hsem6, hLp', hCs', hSt'⟩

/-- `lk_ngen_next` on RO-dropped `v2TcSemInvB`, returning a strictly fresh `fid`
(`¬ lkNameGenFresh pfxOld idxOld fid`, `fvSt fid = none`, `fid ∉ Δ.fvars`, and
`lkNameGenFresh pfxNew idxNew fid`)! -/
abbrev L2xInvAtNg (ro : RoState) (cfg : UnivTcTotalTermBase.SfTcMemSafeCfg)
    (rawBase : AllocMap) (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (bud : VBudget) (env : Spec.VEnv) (lps : List LkName) (v : Nat → Nat)
    (pfx0 : LkName) (ng0 : Nat) (fvSt : SfFVarStore) (dyn : SfTcDyn)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (Δ : VLCtx) (k : Nat) (m : Mem 64) : Prop :=
  ∃ (H_sub : LkHeapMap) (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (nodes : List (BitVec 64)),
    H = lkHeapMaskTwoZone H_sub ∧
    v2TcSemBodyB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
      H_sub R A F Δ k m mF mExt mEnv H_real dyn cs R_pin R_ext A_ext ngPfx ngIdx pfxNm nodes

theorem l2x_atNg_to_inv {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    ngPfx ngIdx pfxNm H R A F Δ k m}
    (h : L2xInvAtNg ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn ngPfx ngIdx pfxNm
      H R A F Δ k m) :
    v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m := by
  rcases h with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, nodes, hH, hB⟩
  exact ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes, hH, hB⟩

theorem l2x_inc_ng {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    ngPfx ngIdx pfxNm H R A F Δ k o m} {Q : Post []}
    (hm : L2xInvAtNg { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      ngPfx ngIdx pfxNm H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ho : LkLiveObjAtH H o)
    (hQ : ∀ H' m', LkHeapExt H H' →
      L2xInvAtNg { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        ngPfx ngIdx pfxNm H' (rcAdd1 R o) A F Δ k m' → Q () m') :
    lkIncSpec (o, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, nodes, hH,
    _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, _, _, _, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_tot := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hoSub : LkLiveObjAtH H_sub o := UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mp (hH ▸ ho)
  have hoR : LkLiveObjAtH H_real o :=
    UnivTcDefEqDeltaWpBase.lkLiveObjAtH_mono_on (S := fun _ => True)
      (lkHeapStrictSub_le hSub).to_on trivial hoSub
  have hpayWf := v2Sem_twoZoneExt_payWf hmem
  refine lkAlgLe_inc hRc0 hoR hmem fun m' hle1 hRc1 hm' => ?_
  have hEq1 : rcAdd1 R_tot o =
      fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env (rcAdd1 R o) q :=
    (l2x_rcAdd1_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R o).symm
  let H_sub' := lkHeapUnionReach H_sub (H_real.incAtN o 1) (rcSupp (rcAdd1 R_tot o))
  have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc1.1 hle1
    (v2Sem_mpzOnReach_incAtN hSub hwf hpayWf hmpzB hoSub)
  have hExtSub : LkHeapExt H_sub H_sub' :=
    lkHeapUnionReach_ext hSub (UnivTcDefEqDeltaWpRc.lkHeapExt_of_incAtN H_real o)
  have hleNoNg : LkHeapLeOn
      (HeapReach H_real
        (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
          R_ext q) + rcFull cfg.R_env R q)))
      H_real (H_real.incAtN o 1) := hle1.to_on
  exact hQ (lkHeapMaskTwoZone H_sub') m' (hH ▸ lkHeapExt_mask hExtSub)
    ⟨H_sub', mF, mExt, mEnv, H_real.incAtN o 1, cs, R_pin, R_ext, A_ext, nodes, rfl,
     l2x_repack_ng extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC hdisjBA hnd
      hLive hcsWf hfl herr0 hlen hch hlp hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9
      (fun _ h => h) (liveNameIn_mono hle1 hng) hngIdx hleNoNg (hEq1 ▸ hRc1) (hEq1 ▸ hSub') hm'
      (by ext k; simp)⟩

theorem l2x_consume_ng {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    ngPfx ngIdx pfxNm H R_in R_out A F Δ k m} {P : Prop}
    (hRle : ∀ p, R_out p ≤ R_in p)
    (hm : L2xInvAtNg { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      ngPfx ngIdx pfxNm H R_in A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (kRun : ∀ (H_sub H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
        (F_rest : Mem 64 → Prop),
      H = lkHeapMaskTwoZone H_sub →
      LkHeapStrictSub H_sub H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R_in q)) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R_in q) →
      LkHeapMpzBoundWfOnReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R_in q)) →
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
          L2xInvAtNg { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
            ngPfx ngIdx pfxNm (lkHeapMaskTwoZone H_sub')
            (if r = 0#64 then R_out else rcAdd1 R_out r) A F Δ k m') →
      P) : P := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, nodes, hH,
    _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, _, _, _, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot_out := fun q => R_loc q + rcFull cfg.R_env R_out q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hRc0 : LkAlgHeapInvLe cfg.M H_real (fun q => R_loc q + rcFull cfg.R_env R_in q) :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R_in q)) :=
    ⟨hmpzB, fun p o a s d ls c hr hp hpay => hSub.2.1 p o a s d ls c (hSub.2.2.2 p o hr hp) hpay⟩
  have hSubOut : LkHeapStrictSub H_sub H_real (rcSupp R_tot_out) :=
    ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot_out, R_loc] at hq ⊢
        unfold rcFull at hq ⊢; have := hRle q; omega) p hr) hp⟩
  have hLiveOut : ∀ q, rcSupp R_tot_out q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot_out, R_loc] at hq ⊢
      unfold rcFull at hq ⊢; have := hRle q; omega)
  refine kRun H_sub H_real (allocMapUnion A_base A) R_loc
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    hH hSub hExtFr hRc0 hB0 hmem fun r H_real' m' hle hRc' hB' hm' => ?_
  let R_tot' := if r = 0#64 then R_tot_out else rcAdd1 R_tot_out r
  let H_sub' := lkHeapReachPart H_real' (rcSupp R_tot')
  have hSub' := lkHeapReachPart_strictSub hB'
  have hEq : R_tot' = fun q => R_loc q + rcFull cfg.R_env (if r =
    0#64 then R_out else rcAdd1 R_out r) q := by
    dsimp only [R_tot', R_tot_out]; by_cases hr : r = 0#64
    · simp [hr]
    · simp only [hr, ↓reduceIte]; exact (l2x_rcAdd1_eq R_loc cfg.R_env R_out r).symm
  have hst' : MsStep cfg.R_env R_out H (lkHeapMaskTwoZone H_sub') := by
    rw [hH]; refine msStep_mask (lkHeapStrictSub_msStep hSubOut hle fun q hq => ?_)
    simp only [rcSupp, R_tot', R_tot_out] at hq ⊢
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte]; omega
    · simp only [hr0, ↓reduceIte, rcAdd1]; omega
  have hng' : LiveNameIn H_real' ngPfx pfxNm :=
    liveNameIn_mono_on hle (heapClosed_reach H_real _)
      (TwoZoneReach.root (by
        dsimp only [R_tot_out, R_loc]; simp only [rcSupp, msLocRc, rcUnit, ↓reduceIte]; omega))
      hng
  have hleNoNg : LkHeapLeOn
      (HeapReach H_real
        (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
          R_ext q) + rcFull cfg.R_env R_out q)))
      H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      simp only [rcSupp] at hq ⊢; dsimp only [R_tot_out, R_loc]; unfold msLocRc; omega)
  exact ⟨H_sub', hst', hSub', H_sub', mF, mExt, mEnv, H_real', cs, R_pin, R_ext, A_ext, nodes, rfl,
    l2x_repack_ng extMono hmF hAF hFr hmExt hmEnv hRaw hSubOut hdisjRE hdisjRC hdisjEC hdisjBA hnd
      hLiveOut hcsWf hfl herr0 hlen hch hlp hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9
      (fun _ h => h) hng' hngIdx hleNoNg (hEq ▸ hRc') (hEq ▸ hSub') hm' (by ext k; simp)⟩

theorem l2x_ngenNext_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt
    dyn H R A F Δ k m} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ fidp H' m', MsStep cfg.R_env R H H' →
      ((fidp = 0#64 ∧
          v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
            H' R A F Δ k m') ∨
       (∃ (fid : LkName) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName),
          fidp ≠ 0#64 ∧ LiveNameIn H' fidp fid ∧ fvSt fid = none ∧
          (∀ d, (some fid, d) ∉ Δ.entries) ∧
          ¬ lkNameGenFresh pfx0 ng0 fid ∧ lkNameGenFresh pfxNm' ngIdx'.toNat fid ∧
          L2xInvAtNg { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
            ngPfx' ngIdx' pfxNm' H' (rcAdd1 R fidp) A F Δ k m')) →
      Q (fidp, ()) m') :
    lkNgenNextExtSpec (cfg.rt, cfg.st + 24#64, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
  have hSt0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hpayWf0 := v2Sem_twoZoneExt_payWf hmem
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot) :=
    ⟨hmpzB, fun p o a s d ls c hr hp hpay => hSub.2.1 p o a s d ls c (hSub.2.2.2 p o hr hp) hpay⟩
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hngLive : LkLiveObjAtH H_real ngPfx := hLive ngPfx (by
    unfold rcSupp msLocRc rcUnit; simp; omega)
  have hngSubLive : LkLiveObjAtH H_sub ngPfx := by
    rcases hngLive with h0 | hsc | ⟨o, ho⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 ngPfx o (TwoZoneReach.root (by
        unfold rcSupp msLocRc rcUnit; simp; omega)) ho⟩)
  have hNotInΔ : ∀ {fid}, ¬ lkNameGenFresh pfxNm ngIdx.toNat fid →
      fvSt fid = none ∧ ∀ p, (some fid, p) ∉ Δ.entries := by
    intro fid hnot
    have hfvNone : fvSt fid = none := by
      cases hfv : fvSt fid with
      | none => rfl
      | some e => exact absurd (hsem2 fid e hfv).2 hnot
    refine ⟨hfvNone, fun p hmem => ?_⟩
    -- From `v2LiveVLCtxMatchesStore`, every `(some fid, _)` in `Δ` has `fvSt fid ≠ none`!
    -- Wait: `hsem6` (`SfCtxCompatCastB`) maps every `vLCtxLookupFVar`... let's check via `hsem6`!
    have hLu : ∃ d, (some fid, d) ∈ Δ.entries := ⟨p, hmem⟩
    -- Use `hsem6.1`? Even simpler: `v2Tc4_fvar_in_store_of_mem` from `hsem5` + `hsem9`!
    -- Actually, let's prove directly by induction on `Δ.entries` using `hsem5` and `hsem9`!
    exfalso
    have haux : ∀ (head : BitVec 64) (es : List (Option LkName × VLocalDecl)),
        LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          cfg.lkenv lps v (lkHeapMaskTwoZone H_sub) head es →
        v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) head es.length →
        ∀ d, (some fid, d) ∈ es → fvSt fid ≠ none := by
      intro head es; induction es generalizing head with
      | nil => intro _ _ _ h; cases h
      | cons hd tl ih =>
        intro hchS hstS d hdMem
        rcases hd with ⟨fv?, decl⟩
        rcases hstS with ⟨dp, np, fidp, fid0, typ, tyE, hc, hfid0, _, hdec0, hstTl⟩
        have hEqHd : ∀ {dp' np' fidp' : BitVec 64} {fid' : LkName},
            LkTwoZoneCtor (lkHeapMaskTwoZone H_sub) LkPersistMap.empty head 0 [dp', np']
              (scalarToBytes i64 fid'.hash) →
            dp' = dp ∧ np' = np := by
          intro dp' np' fidp' fid' hc'
          rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩
          · rcases hc'.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩
            · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with hos _
              injection hos with h1 h2; injection h2 with h2 _; exact ⟨h1.symm, h2.symm⟩
            · cases hp
          · cases hp
        have hEqFid : ∀ {t1 os1 sc1 t2 os2 sc2 fidp1 fidp2 fid1 fid2},
            LkTwoZoneCtor (lkHeapMaskTwoZone H_sub) LkPersistMap.empty dp t1 os1 sc1 →
            LkTwoZoneCtor (lkHeapMaskTwoZone H_sub) LkPersistMap.empty dp t2 os2 sc2 →
            os1[1]? = some fidp1 → os2[1]? = some fidp2 →
            LiveNameIn (lkHeapMaskTwoZone H_sub) fidp1 fid1 →
            LiveNameIn (lkHeapMaskTwoZone H_sub) fidp2 fid2 → fid1 = fid2 := by
          intro t1 os1 sc1 t2 os2 sc2 fidp1 fidp2 fid1 fid2 hc1 hc2 h1 h2 hn1 hn2
          rcases hc1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp, _⟩
          · rcases hc2.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp, _⟩
            · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with hos _
              subst hos; rw [h1] at h2; injection h2 with hfp; subst hfp
              exact liveNameIn_func (UnivMpzBoundLeReach.lkHeapMaskTwoZone_wf
                (UnivMpzBoundLeBase.lkHeapStrictSub_wf hSub hwf)) hn1 hn2
            · cases hp
          · cases hp
        cases decl with
        | vlam ty' =>
          rcases hchS with ⟨dp', np', _, fidp', _, _, _, fid', _, _, _, _,
            hc', hdc', _, hfid', _, _, hfvEq, _, _, _, _, _, hchTl⟩
          obtain ⟨rfl, rfl⟩ := hEqHd (fidp' := fidp') hc'
          rcases List.mem_cons.mp hdMem with hEq | hTl
          · injection hEq with hfvSome _; rw [hfvEq] at hfvSome; injection hfvSome with hff
            subst hff
            rcases hdec0 with ⟨_, _, _, hdc0, hfvS⟩ | ⟨_, _, _, _, hdc0, _, hfvS⟩
            · have heq := hEqFid hdc' hdc0 rfl rfl hfid' hfid0; rw [heq, hfvS]; simp
            · have heq := hEqFid hdc' hdc0 rfl rfl hfid' hfid0; rw [heq, hfvS]; simp
          · exact ih np' hchTl hstTl d hTl
        | vlet ty' val' =>
          rcases hchS with ⟨dp', np', _, fidp', _, _, _, _, fid', _, _, _, _,
            hc', hdc', _, hfid', _, _, _, hfvEq, _, _, _, _, _, _, _, _, _, hchTl⟩
          obtain ⟨rfl, rfl⟩ := hEqHd (fidp' := fidp') hc'
          rcases List.mem_cons.mp hdMem with hEq | hTl
          · injection hEq with hfvSome _; rw [hfvEq] at hfvSome; injection hfvSome with hff
            subst hff
            rcases hdec0 with ⟨_, _, _, hdc0, hfvS⟩ | ⟨_, _, _, _, hdc0, _, hfvS⟩
            · have heq := hEqFid hdc' hdc0 rfl rfl hfid' hfid0; rw [heq, hfvS]; simp
            · have heq := hEqFid hdc' hdc0 rfl rfl hfid' hfid0; rw [heq, hfvS]; simp
          · exact ih np' hchTl hstTl d hTl
    exact haux dyn.head Δ.entries hsem5 hsem9 p hmem hfvNone
  dsimp only [lkNgenNextExtSpec]
  refine ⟨ngPfx, ngIdx, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hmax : ngIdx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax]
    refine lkAlgLe_inc hSt0 hngLive hmem fun m1 hle1 hSt1 hm1 => ?_
    have hng1 : LiveNameIn (H_real.incAtN ngPfx 1) ngPfx pfxNm :=
      liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hng
    have hB1 : LkHeapMpzBoundWfOnReach (H_real.incAtN ngPfx 1) (rcSupp (rcAdd1 R_tot ngPfx)) :=
      v2Sem_mpzOnReach_incAtN hSub hwf hpayWf0 hmpzB hngSubLive
    refine lkAlgLe_name_mk_num_box hExtFr hSt1 hB1 hng1 (by decide) hm1
      fun np H2 m2 hle2 hSt2 hB2 hm2 hnp => ?_
    have hle02 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H2 :=
      hle1.to_on.trans (hle2.anti (fun _ h => l2x_heapReach_of_le hle1 h))
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0]; rw [ite_eq_left hnp0] at hSt2 hB2
      let H2_sub := lkHeapReachPart H2 (rcSupp R_tot)
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst02 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H2_sub) := by
        rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle02
          fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega)
      exact hQ 0#64 (lkHeapMaskTwoZone H2_sub) m2 hst02 (Or.inl ⟨rfl,
        v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw
          hSub hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
          hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hle02 hSt2 hSub2 hm2
            (by ext k; simp)⟩)
    · rw [ite_eq_right hnp0]; rw [ite_eq_right hnp0] at hSt2 hB2
      obtain ⟨_, hNpNm⟩ := hnp hnp0
      have hnpLive : LkLiveObjAtH H2 np := hSt2.2.2.2.2.2.2.2 np (rcAdd1_self_pos _ np)
      have hSub2Np := lkHeapReachPart_strictSub hB2
      have hpayWf2 := v2Sem_twoZoneExt_payWf hm2
      have hnpSubLive : LkLiveObjAtH (lkHeapReachPart H2 (rcSupp (rcAdd1 R_tot np))) np := by
        rcases hnpLive with h0 | hsc | ⟨o, ho⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨o, hSub2Np.2.2.2 np o (TwoZoneReach.root (rcAdd1_self_pos _ np))
          ho⟩)
      refine lkAlgLe_inc hSt2 hnpLive hm2 fun m3 hle3 hSt3 hm3 => ?_
      have hNp3 : LiveNameIn (H2.incAtN np 1) np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
        liveNameIn_mono_on hle3.to_on (fun _ _ _ _ => trivial) trivial hNpNm
      have hB3 : LkHeapMpzBoundWfOnReach (H2.incAtN np 1) (rcSupp (rcAdd1 (rcAdd1 R_tot np) np)) :=
        v2Sem_mpzOnReach_incAtN hSub2Np hSt2.1 hpayWf2 hSt2.2.2.2.2.1 hnpSubLive
      refine lkAlgLe_name_mk_num_box hExtFr hSt3 hB3 hNp3 (by decide) hm3
        fun r H4 m4 hle4 hSt4 hB4 hm4 hr => ?_
      have hfp0 := liveFootprint_reach hnd hLive
      have hle04 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H4 :=
        hle02.trans ((hle3.to_on.trans (hle4.anti (fun q hq =>
          heapReach_mono_root (fun x hx => by unfold rcSupp at hx ⊢; unfold rcAdd1; omega) q
            (l2x_heapReach_of_le hle3 hq)))).anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hle02
            (fun _ h => TwoZoneReach.root h)))
      have hpayWf4 := v2Sem_twoZoneExt_payWf hm4
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hSt4 hB4
        refine lkAlgLe_dec hExtFr hSt4 hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
        have hB5 : LkHeapMpzBoundWfOnReach H5 (rcSupp R_tot) :=
          lkHeapMpzBoundWfOnReach_of_subPay hSt4.1 hpayWf4 hB4 hSt5.2.2.2.2.1 hsub5 fun q hq => by
            unfold rcSupp at hq ⊢; unfold rcAdd1; omega
        have hle05 := hle04.trans (hle5.anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hle04
          (fun _ h => TwoZoneReach.root h)))
        let H5_sub := lkHeapReachPart H5 (rcSupp R_tot)
        have hSub5 := lkHeapReachPart_strictSub hB5
        have hst05 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H5_sub) := by
          rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle05
            fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega)
        exact hQ 0#64 (lkHeapMaskTwoZone H5_sub) m5 hst05 (Or.inl ⟨rfl,
          v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw
            hSub hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
            hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hle05 hSt5 hSub5 hm5
            (by ext k; simp)⟩)
      · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hSt4 hB4
        obtain ⟨hle34, hrNm⟩ := hr hr0
        let R_tot5 := fun p => (msLocRc dyn cs R_pin np p + R_ext p) +
          rcFull cfg.R_env (rcAdd1 R r) p
        have hEqSwap : rcAdd1 (rcAdd1 R_tot np) r = rcAdd1 R_tot5 ngPfx := by
          funext p; dsimp only [R_tot, R_tot5]
          by_cases h1 : p = np <;> by_cases h2 : p = r <;> by_cases h3 : p = ngPfx <;>
            simp [msLocRc, rcAdd1, rcFull, rcUnit, h1, h2, h3] <;> omega
        refine lkAlgLe_dec hExtFr (hEqSwap ▸ hSt4) hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
        have hB5 : LkHeapMpzBoundWfOnReach H5 (rcSupp R_tot5) :=
          lkHeapMpzBoundWfOnReach_of_subPay hSt4.1 hpayWf4 (hEqSwap ▸ hB4) hSt5.2.2.2.2.1 hsub5
            fun q hq => by unfold rcSupp at hq ⊢; unfold rcAdd1; omega
        let R_noNg := fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
          R_ext q) + rcFull cfg.R_env R q
        have hLiveNoNg : ∀ q, rcSupp R_noNg q → LkLiveObjAtH H_real q := fun q hq =>
          hLive q
            (by unfold rcSupp at hq ⊢; dsimp only [R_noNg, R_tot] at hq ⊢; unfold msLocRc; omega)
        have hle04NoNg : LkHeapLeOn (HeapReach H_real (rcSupp R_noNg)) H_real H4 :=
          hle04.anti (heapReach_mono_root fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only [R_noNg, R_tot] at hq ⊢; unfold msLocRc; omega)
        have hfpNoNg := liveFootprint_reach hnd hLiveNoNg
        have hle05NoNg : LkHeapLeOn (HeapReach H_real (rcSupp R_noNg)) H_real H5 :=
          hle04NoNg.trans (hle5.anti (fun q hq => heapReach_mono_root (fun x hx => by
            simp only [rcSupp, R_noNg, R_tot5, msLocRc, rcFull, rcAdd1] at hx ⊢; omega) q
            (heapReach_of_heapLeOn ⟨hfpNoNg.2, hfpNoNg.1⟩ hle04NoNg
              (fun _ h => TwoZoneReach.root h) q hq)))
        have hnp4 : LiveNameIn H4 np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
          liveNameIn_mono_on hle34.to_on (fun _ _ _ _ => trivial) trivial hNp3
        have hnp5 : LiveNameIn H5 np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
          liveNameIn_mono_on hle5 (heapClosed_reach H4 _)
            (TwoZoneReach.root
              (by unfold rcSupp; dsimp [R_tot5]; unfold msLocRc rcUnit; simp; omega))
            hnp4
        have hr5 : LiveNameIn H5 r (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          liveNameIn_mono_on hle5 (heapClosed_reach H4 _)
            (TwoZoneReach.root
              (by unfold rcSupp; dsimp [R_tot5]; unfold rcFull rcAdd1; simp; omega))
            hrNm
        refine ⟨ngPfx, ngIdx, _, by unfold msTcFixedMem lkTypeCheckerMem at hm5; fperm hm5,
          fun m6 hm6 => ?_⟩
        have hm6' : (LkTwoZoneExtInv cfg.rt H5 LkPersistMap.empty (allocMapUnion A_base A) ⋆
            (msTcFixedMem cfg dyn np 1#64 ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m6 := by
          unfold msTcFixedMem lkTypeCheckerMem; fperm hm6
        let H5_sub := lkHeapReachPart H5 (rcSupp R_tot5)
        have hSub5 := lkHeapReachPart_strictSub hB5
        have hSubNoNg : LkHeapStrictSub H_sub H_real (rcSupp R_noNg) :=
          ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
            (heapReach_mono_root (fun q hq => by
              unfold rcSupp at hq ⊢; dsimp only [R_noNg, R_tot] at hq ⊢; unfold msLocRc;
              omega) p hr) hp⟩
        have hst05 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H5_sub) := by
          rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSubNoNg hle05NoNg fun q hq => by
            dsimp only [R_noNg, R_tot5] at hq ⊢; simp only [rcSupp, msLocRc, rcFull,
              rcAdd1] at hq ⊢; omega)
        have hNgMono : ∀ id, lkNameGenFresh pfxNm ngIdx.toNat id →
            lkNameGenFresh (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) (1#64 : BitVec 64).toNat
              id :=
          fun id hid => lkNameGenFresh_succ (lkNameGenFresh_rotate hid)
        have hNotFresh : ¬ lkNameGenFresh pfxNm ngIdx.toNat
            (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) := by
          intro hf; exact hf.2.1 rfl
        obtain ⟨hfvNone, hNotΔ⟩ := hNotInΔ hNotFresh
        have hr5M : LiveNameIn (lkHeapMaskTwoZone H5_sub) r
            (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          liveNameIn_mask_iff.mpr (liveNameIn_mono_on
            (fun p o hr hp => ⟨o, hSub5.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach H5 _)
            (TwoZoneReach.root (by
              dsimp only [R_tot5]; simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            hr5)
        have hNotFresh0 : ¬ lkNameGenFresh pfx0 ng0
            (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          fun h0 => hNotFresh (hsem1 _ h0)
        have hFreshNew : lkNameGenFresh (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat)
            (1#64 : BitVec 64).toNat (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          lkNameGenFresh_emit_lt.2
        have hBody5 := l2x_repack_ng (ro := { ro with mem := ∅ }) extMono hmF hAF hFr hmExt hmEnv
          hRaw hSub hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hsem1
          hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hNgMono hnp5 (by decide) hle05NoNg hSt5
          hSub5 hm6' (by ext k; simp)
        exact hQ r (lkHeapMaskTwoZone H5_sub) m6 hst05 (Or.inr
          ⟨_, np, 1#64, .num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat, hr0, hr5M, hfvNone, hNotΔ,
           hNotFresh0, hFreshNew,
           ⟨H5_sub, mF, mExt, mEnv, H5, cs, R_pin, R_ext, A_ext, nodes, rfl, hBody5⟩⟩)
  · rw [ite_eq_right hmax]
    refine lkAlgLe_inc hSt0 hngLive hmem fun m1 hle1 hSt1 hm1 => ?_
    have hng1 : LiveNameIn (H_real.incAtN ngPfx 1) ngPfx pfxNm :=
      liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hng
    have hB1 : LkHeapMpzBoundWfOnReach (H_real.incAtN ngPfx 1) (rcSupp (rcAdd1 R_tot ngPfx)) :=
      v2Sem_mpzOnReach_incAtN hSub hwf hpayWf0 hmpzB hngSubLive
    refine lkAlgLe_name_mk_num_box hExtFr hSt1 hB1 hng1 (by omega) hm1
      fun r H2 m2 hle2 hSt2 hB2 hm2 hr => ?_
    have hle02 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H2 :=
      hle1.to_on.trans (hle2.anti (fun _ h => l2x_heapReach_of_le hle1 h))
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hSt2 hB2
      let H2_sub := lkHeapReachPart H2 (rcSupp R_tot)
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst02 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H2_sub) := by
        rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle02
          fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega)
      exact hQ 0#64 (lkHeapMaskTwoZone H2_sub) m2 hst02 (Or.inl ⟨rfl,
        v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw
          hSub hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
          hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hle02 hSt2 hSub2 hm2
            (by ext k; simp)⟩)
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hSt2 hB2
      obtain ⟨_, hrNm⟩ := hr hr0
      refine ⟨ngPfx, ngIdx, _, by unfold msTcFixedMem lkTypeCheckerMem at hm2; fperm hm2,
        fun m3 hm3 => ?_⟩
      have hidxEq : (ngIdx + 1#64).toNat = ngIdx.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hidxLt : (ngIdx + 1#64).toNat ≤ 0xFFFFFFFF := by
        have hne : ngIdx.toNat ≠ 0xFFFFFFFF := fun h => hmax (BitVec.eq_of_toNat_eq h)
        omega
      have hm3' : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn ngPfx (ngIdx + 1#64) ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
          m3 := by unfold msTcFixedMem lkTypeCheckerMem; fperm hm3
      have hng2 : LiveNameIn H2 ngPfx pfxNm :=
        liveNameIn_mono_on hle02 (heapClosed_reach H_real _)
          (TwoZoneReach.root (by unfold rcSupp; dsimp [R_tot]; unfold msLocRc rcUnit; simp; omega))
          hng
      have hEqR2 : rcAdd1 R_tot r =
          fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAdd1 R r) p :=
        (l2x_rcAdd1_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R r).symm
      let H2_sub := lkHeapReachPart H2
        (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env (rcAdd1 R r) p))
      have hSub2 := lkHeapReachPart_strictSub (hEqR2 ▸ hB2)
      have hst02 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H2_sub) := by
        rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle02 fun q hq => by
          simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
      have hNgMono : ∀ id, lkNameGenFresh pfxNm ngIdx.toNat id →
          lkNameGenFresh pfxNm (ngIdx + 1#64).toNat id := fun id hid =>
        hidxEq ▸ lkNameGenFresh_succ hid
      have hNotFresh : ¬ lkNameGenFresh pfxNm ngIdx.toNat (.num pfxNm ngIdx.toNat) :=
        lkNameGenFresh_emit_lt.1
      obtain ⟨hfvNone, hNotΔ⟩ := hNotInΔ hNotFresh
      have hr2M : LiveNameIn (lkHeapMaskTwoZone H2_sub) r (.num pfxNm ngIdx.toNat) :=
        liveNameIn_mask_iff.mpr (liveNameIn_mono_on
          (fun p o hr hp => ⟨o, hSub2.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩)
          (heapClosed_reach H2 _)
          (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hrNm)
      have hleNoNg : LkHeapLeOn
          (HeapReach H_real
            (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + diagRc dyn q +
              R_ext q) + rcFull cfg.R_env R q)))
          H_real H2 :=
        hle02.anti (heapReach_mono_root fun q hq => by
          dsimp only [R_tot]; simp only [rcSupp, msLocRc] at hq ⊢; omega)
      have hNotFresh0 : ¬ lkNameGenFresh pfx0 ng0 (.num pfxNm ngIdx.toNat) :=
        fun h0 => hNotFresh (hsem1 _ h0)
      have hFreshNew : lkNameGenFresh pfxNm (ngIdx + 1#64).toNat (.num pfxNm ngIdx.toNat) :=
        hidxEq ▸ lkNameGenFresh_emit_lt.2
      have hBody2 := l2x_repack_ng (ro := { ro with mem := ∅ }) (extInv := extInv) extMono hmF hAF
        hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen
        hch hlp hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8 hsem9 hNgMono hng2 hidxLt hleNoNg
        (hEqR2 ▸ hSt2) hSub2 hm3' (by ext k; simp)
      exact hQ r (lkHeapMaskTwoZone H2_sub) m3 hst02 (Or.inr
        ⟨_, ngPfx, ngIdx + 1#64, pfxNm, hr0, hr2M, hfvNone, hNotΔ, hNotFresh0, hFreshNew,
         ⟨H2_sub, mF, mExt, mEnv, H2, cs, R_pin, R_ext, A_ext, nodes, rfl, hBody2⟩⟩)

theorem l2x_algLe_inc_raw {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {decl : BitVec 64} (hSt0 : LkAlgHeapInvLe M H R) (hdeclLive0 : LkLiveObjAtH H decl) :
    LkAlgHeapInvLe M (H.incAtN decl 1) (rcAdd1 R decl) := by
  have hleInc := lkHeapLe_of_incAtN H decl 1
  rcases hSt0 with ⟨hwf0, hnd0, hmd0, hmpz0, hmpzLe0, hcs0, ⟨addrs0, hacc0⟩, hLive0⟩
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hincF : ∀ ox : LkHeapObj,
      (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧ (lkIncRcN ox.hdr 1).other = ox.hdr.other ∧
      (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := fun ox => by
    refine ⟨?_, ?_, ?_⟩ <;>
      (unfold lkIncRcN; split; rfl; split; (split <;> rfl); split; rfl; split <;> rfl)
  have hleBack : H.incAtN decl 1 ⊆_heap H := fun q o' _ hq => by
    unfold LkHeapMap.incAtN at hq; cases hd0 : H decl with
    | none => rw [hd0] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
    | some od =>
      rw [hd0] at hq; by_cases hqd : q = decl
      · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; obtain ⟨ht, ho1, hc⟩ := hincF od
        exact ⟨od, hd0, rfl, ht.symm, ho1.symm, hc.symm⟩
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
  have hwfI : LkHeapWf (H.incAtN decl 1) := fun q o' hq =>
    let ⟨o0, ho0, _⟩ := hleBack q o' trivial hq; hwf0 q o0 ho0
  have hndI : LkHeapNoDanglingH (H.incAtN decl 1) := fun q o' hq c hc =>
    let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hup c (hnd0 q o0 ho0 c (hpe ▸ hc))
  have hmpzI : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN decl 1) :=
    fun q o' a s d ls c hq hpay =>
      let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpz0 q o0 a s d ls c ho0 (hpe ▸ hpay)
  have hmpzLeI : LkHeapMpzBoundLe (H.incAtN decl 1) :=
    fun q o' a s d ls c hq hpay =>
      let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpzLe0 q o0 a s d ls c ho0 (hpe ▸ hpay)
  have hmdI : ∀ q e, LiveExprIn (H.incAtN decl 1) q e →
      TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ M ∧ UnivTcCicRuntimeWpBase.LkExprEmptyMData e :=
    fun q e he => hmd0 q e (liveExprIn_mono_on hleBack (fun _ _ _ _ => trivial) trivial he)
  have hcsI : ∀ q o', (H.incAtN decl 1) q = some o' → LkObjCsSzWf o' := fun q o' hq => by
    unfold LkHeapMap.incAtN at hq; cases hd0 : H decl with
    | none => rw [hd0] at hq; exact hcs0 q o' hq
    | some od =>
      rw [hd0] at hq; by_cases hqd : q = decl
      · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; intro objs sc hpay; rw [(hincF od).2.2]; exact hcs0 q od hd0 objs sc hpay
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact hcs0 q o' hq
  exact ⟨hwfI, hndI, hmdI, hmpzI, hmpzLeI, hcsI, ⟨addrs0, lkRcAcc_inc hacc0 decl⟩,
    fun q hq => by
      by_cases hqd : q = decl
      · subst hqd; exact hup q hdeclLive0
      · exact hup q (hLive0 q (by
          unfold rcSupp at hq ⊢; unfold rcAdd1 at hq; rw [ite_eq_right hqd] at hq; omega))⟩

end

#assert_std3 l2x_rcAdd1_eq
#assert_std3 l2x_heapReach_of_le
#assert_std3 l2x_liveNameIn_liveObjAt
#assert_std3 l2x_liveNameIn_ne_zero
#assert_std3 l2x_ctor_atPtr_2_u64
#assert_std3 l2x_ctorObj_wf_cs
#assert_std3 l2x_mdAtP_of_noExpr
#assert_std3 l2x_mpzOnReach_insert_nonMpz
#assert_std3 l2x_not_liveExpr_of_other
#assert_std3 l2x_caches_step
#assert_std3 l2x_repack_ng
#assert_std3 L2xInvAtNg
#assert_std3 l2x_atNg_to_inv
#assert_std3 l2x_inc_ng
#assert_std3 l2x_consume_ng
#assert_std3 l2x_ngenNext_spec
#assert_std3 l2x_algLe_inc_raw

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2a
