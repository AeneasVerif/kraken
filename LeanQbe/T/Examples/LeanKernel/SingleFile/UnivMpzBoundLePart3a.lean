/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 3a (`SingleFile/UnivMpzBoundLePart3a`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) reachable-MPZ discharge of the
first `24` fields of Part 3/4 (`TcMsExprOps`) over `SfTcMemSafeInvAtMemReach cfg Ψ` inside closed
zero-mock `sfMpzBoundLeCompiledEnv Ψ`:
- `SfMemSafeAccelReachErrZeroOk` & `SfTcMemSafeInvAtMemReachClosed` (`accelDispatch_ok` for both
  Plain `hooks = 0#64` AND Mode-V `hooks ≠ 0#64`!)
- Expr queries (`hasLooseBvars`, `hasFvar`, `binderInfo`, `exprEqv`, `getAppFn`, `getAppNumArgs`)
- Level ops (`normZero`, `levelEquiv`, `levelListEquiv`, `checkLevel`, `levelMkSucc`, `levelMkIMax`)
- Expr/Lit ctors (`exprMkSort`, `exprMkApp`, `exprMkConst`, `exprMkBVar`, `exprMkLam`,
  `exprMkProj`, `litMkNat`, `exprMkLit`, `litType`, `litEq`, `mkDontCare`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2 (lkMkStringHdr)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge (lkNatBeqSpec)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (lkStringEqSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters (lkLitHashAt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkAppSpineMem lkLitEqSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
  (lkLitTypeBytes lkFreshAsciiStrObj)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  (LkExprEmptyMData lkLiveHeapInv_extract_expr_data lkHeapObjsMem_to_levelMemAt
    lkHeapObjsMem_to_literalMemAt lkHeapObjsMem_to_natPairCompat)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
  hiding lkAlgRc_lit_mk_nat lkAlgRc_expr_mk_lit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open scoped LeanQbe.T.FC

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePart3a leaked arch imports: {arch.toList}"
end

local macro "mem_extra_idx" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 1. Private Helpers (`lit_mk_nat`, `expr_mk_lit`, `NatsBound` & `strictSub`) -/

private theorem liveLevelIn_liveObjAt_p3a {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [hu]; exact Or.inr (Or.inl (by decide))
  | succ _ =>
    rcases hu with ⟨_, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
  | max _ _ | imax _ _ =>
    rcases hu with ⟨_, _, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
  | param _ | mvar _ =>
    rcases hu with ⟨_, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)

private theorem liveNatIn_liveObjAt_p3a {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact Or.inr (Or.inl (by unfold lkBox isTaggedScalar; simp [BitVec.and_or_distrib_right]))
  · exact Or.inr (Or.inr ⟨_, ho⟩)
  · cases hp

private theorem liveLitIn_liveObjAt_p3a {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (hl : LiveLitIn H p l) : LkLiveObjAtH H p := by
  cases l with
  | natVal _ =>
    rcases hl with ⟨_, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
  | strVal _ =>
    rcases hl with ⟨_, hc, _⟩
    exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)

private theorem liveLevelIn_of_strictSub_p3a {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {u : LkLevel} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (hu : LiveLevelIn H_real p u) : LiveLevelIn H p u :=
  liveLevelIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr hu

private theorem liveExprIn_of_strictSub_p3a {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {e : LkExpr} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (he : LiveExprIn H_real p e) : LiveExprIn H p e :=
  liveExprIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr he

private theorem liveLitIn_of_strictSub_p3a {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {l : LkLiteral} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (hl : LiveLitIn H_real p l) : LiveLitIn H p l :=
  liveLitIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr hl

private theorem liveExprIn_no_emptySc_p3a {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} (hpay : eo.pay = .ctor objs []) (e : LkExpr)
    (he : LiveExprIn (H.insert p eo) p e) : False := by
  have hne : ∀ tag os sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag os sc →
      sc ≠ [] → False := fun tag os sc hc hsc => by
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
      subst ho; rw [hpay] at hp; cases hp; exact hsc rfl
    · cases hpe
  have hlen8 : ∀ v : BitVec 64, scalarToBytes i64 v ≠ [] := fun v h => by
    have := congrArg List.length h; rw [scalarToBytes_length] at this; cases this
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hne _ _ _ hc (by intro h; simp at h)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hne _ _ _ hc (by intro h; simp at h)

private theorem ctor_obj_wf_cs_p3a {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj)
    (hon : nObj ≤ lkMaxCtorNumObjs) (hs : sc.length = nSc) (hSc8 : nSc % 8 = 0)
    (hcsLt : 8 + nObj * 8 + nSc < 65536) (hge : 8 + nObj * 8 + nSc ≤ cap) (hle : cap ≤ 2 ^ 64) :
    (LkObjPayload.ctor objs sc).Wf (lkMkCtorHdr tag nObj nSc) cap ∧
    LkObjCsSzWf ⟨lkMkCtorHdr tag nObj nSc, cap, .ctor objs sc⟩ ∧
    (lkMkCtorHdr tag nObj nSc).rc = 1#32 ∧ (lkMkCtorHdr tag nObj nSc).rc ≠ 0#32 ∧
    (lkMkCtorHdr tag nObj nSc).tag.toNat = tag ∧ (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt ht (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hon (by decide)
  have hal : lkCtorAlignedSize nObj nSc = 8 + nObj * 8 + nSc := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have h1 : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht256]
  have h2 : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho256]
  have h3 : (lkMkCtorHdr tag nObj nSc).csSz.toNat = 8 + nObj * 8 + nSc := by
    simp only [lkMkCtorHdr, hal, ite_eq_left hcsLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt]
  refine ⟨⟨h1.symm ▸ ht, h2.trans ho.symm, ho.symm ▸ hon, by rw [ho, hs]; exact hge, hle⟩,
    fun _ _ hp => by
      cases hp; exact ⟨by rw [ho, hs, h3]; exact Nat.le_refl _, by rw [h3]; exact hge⟩,
    rfl, by simp [lkMkCtorHdr], h1, h2⟩

private theorem pay_ctor1_p3a (p a : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] []).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, array64_cons, array64_nil,
    bytes_nil, sep_emp, show 8 + 1 * 8 + 0 = 16 from rfl]

private theorem pay_ctor1_u64_p3a (p a v : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] (scalarToBytes i64 v)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  have hlen : (scalarToBytes i64 v).length = 8 := by rw [scalarToBytes_length]; rfl
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, hlen, array64_cons, array64_nil,
    sep_emp, show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show 8 + 1 * 8 + 8 = 24 from rfl]
  rfl

private theorem lkAlgLe_lit_mk_nat {M : Nat} {rt val : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R val)) (hn : LiveNatIn H val n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLitIn H' r (.natVal n)) → Q (r, ()) m') :
    lkLitMkExtSpec 0 (rt, val, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' _ hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h16, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap, pay := .ctor [val] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_p3a (tag := 0) (nObj := 1) (nSc := 0) (cap := cap) (objs := [val]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h16 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_p3a]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hlit : LiveLitIn (H.insert p eo) p (.natVal n) :=
      ⟨val, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNatIn_mono hle0 hn⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [val]) := by simpa [rcAddList] using hSt
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact liveNatIn_liveObjAt_p3a hn)
      fun e he => False.elim (liveExprIn_no_emptySc_p3a (eo := eo) rfl e he)
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hlit⟩

private theorem lkAlgLe_expr_mk_lit {M : Nat} {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R lit)) (hl : LiveLitIn H lit l)
    (hAt : lkLitHashAt lit l.hash m)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lit l)) → Q (r, ()) m') :
    lkExprMkLitExtSpec (rt, lit, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R0, hAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' _ hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap,
        pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_p3a (tag := 9) (nObj := 1) (nSc := 8) (cap := cap) (objs := [lit])
        (sc := scalarToBytes i64 (LkExpr.lit l).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_u64_p3a, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexpr : LiveExprIn (H.insert p eo) p (.lit l) :=
      ⟨lit, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLitIn_mono hle0 hl⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [lit]) := by simpa [rcAddList] using hSt
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact liveLitIn_liveObjAt_p3a hl)
      fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hexpr; subst heq; exact ⟨Nat.zero_le _, trivial⟩
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hexpr⟩

private theorem lkDontCareExpr_natsBound_p3a : LkExprNatsBound lkDontCareExpr :=
  ⟨trivial, fun _ h => nomatch h⟩

private theorem liveExpr_appSpine_mem {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hwf : LkHeapWf H) :
    ∀ {e : BitVec 64} {eE : LkExpr} {R_env R : BitVec 64 → Nat},
      LiveExprIn H e eE → RcReachMs R_env R H e →
      ∃ (hd : BitVec 64) (addrs : List (BitVec 64)),
        addrs.length = lkExprAppNumArgs eE ∧ addrs.Nodup ∧ (∀ q ∈ addrs, q ≠ 0#64) ∧
        (∀ q ∈ addrs, ∃ qE, LiveExprIn H q qE ∧ lkExprAppNumArgs qE ≤ lkExprAppNumArgs eE ∧
          0 < lkExprAppNumArgs qE) ∧
        lkAppSpineMem m e hd (lkExprAppNumArgs eE) ∧
        RcReachMs R_env R H hd ∧ LiveExprIn H hd (lkExprGetAppFn eE) := by
  intro e eE R_env R he hRe
  induction eE generalizing e with
  | app fE aE ihf _ =>
    obtain ⟨fp, ap, hc, hf, ha⟩ := he
    have he0 : LiveExprIn H e (.app fE aE) := ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨hd, addrs, hlen, hnd, hne0, hlt, hsp, hRhd, hhd⟩ :=
      ihf hf (rcReachMs_child_ctor hRe hc (by simp))
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [array64_cons, array64_cons, array64_nil] at hmC
    have heNotMem : e ∉ addrs := fun hm => by
      obtain ⟨qE, hqE, hleQ, _⟩ := hlt e hm
      have hEq : qE = .app fE aE := liveExprIn_func hwf hqE he0
      rw [hEq, lkExprAppNumArgs] at hleQ; omega
    refine ⟨hd, e :: addrs, by simp [lkExprAppNumArgs, hlen], List.nodup_cons.mpr ⟨heNotMem, hnd⟩,
      fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hc.1) (hne0 q),
      fun q hq => (List.mem_cons.mp hq).elim
        (fun h => h ▸ ⟨.app fE aE, he0, Nat.le_refl _, by simp [lkExprAppNumArgs]⟩)
        (fun htl => let ⟨qE, hqE, hleQ, hposQ⟩ := hlt q htl
                    ⟨qE, hqE, by simp only [lkExprAppNumArgs]; omega, hposQ⟩),
      ⟨hc.2.1, hdr, fp, _, BitVec.eq_of_toNat_eq htag, by fperm hmC, hsp⟩, hRhd, hhd⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    have ⟨_, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩
  | const _ _ | mdata _ _ =>
    have ⟨_, _, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    have ⟨_, _, _, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩
  | letE _ _ _ _ _ =>
    have ⟨_, _, _, _, hc, _⟩ := he
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    exact ⟨e, [], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
      ⟨rfl, hc.2.1, hdr, _,
        (fun h => by have := congrArg BitVec.toNat h; rw [htag] at this; cases this),
        by fperm hmC⟩, hRe, he⟩

/-! ## 2. Closed Mode-V Reachable-MPZ Accel Callback Contract (`accelDispatch_ok`) -/

public section

/-- Reachable-MPZ Mode-V callback memory-safety contract: preserves `LkAlgHeapInvLe` AND
`LkHeapMpzBoundWfOnReach` on `H'`, `fuelNew ≤ fuel0`, and `werr ≠ 0 → r = 0`!
(100% vacuous for Plain mode `cfg.hooks = 0#64`.) -/
@[expose] def SfMemSafeAccelReachErrZeroOk (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (H : LkHeapMap) (R_loc R : BitVec 64 → Nat) (A : AllocMap) (raw e : BitVec 64)
    (eE : LkExpr) (fuel0 : BitVec 64) (F_rest : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    LkExtFramed A (region raw 96 ⋆ F_rest) →
    LkHeapWf H → LkHeapNoDanglingH H →
    (∀ p e0, LiveExprIn H p e0 → lkMDataDepth e0 ≤ cfg.M ∧ LkExprEmptyMData e0) →
    LkHeapMpzWf H → LkHeapMpzBoundLe H →
    LkHeapMpzBoundWfOnReach H (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) →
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
      (werr ≠ 0#32 → r = 0#64) →
      LkHeapWf H' → LkHeapNoDanglingH H' →
      (∀ p e0, LiveExprIn H' p e0 → lkMDataDepth e0 ≤ cfg.M ∧ LkExprEmptyMData e0) →
      LkHeapMpzWf H' → LkHeapMpzBoundLe H' →
      LkHeapMpzBoundWfOnReach H'
        (rcSupp (fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q)) →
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

/-- Closed reachable-MPZ memory-safety invariant supporting BOTH Plain mode (`hooks = 0#64`) AND
live Mode-V callbacks (`hooks ≠ 0#64`). -/
@[expose] def SfTcMemSafeInvAtMemReachClosed (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m ∧
  (cfg.hooks ≠ 0#64 → SfMemSafeAccelReachErrZeroOk cfg Ψ)

/-- Plain-mode equivalence: when `cfg.hooks = 0#64`, `SfTcMemSafeInvAtMemReachClosed` is identical
to raw `SfTcMemSafeInvAtMemReach`! -/
theorem sfTcMemSafeInvAtMemReachClosed_of_plain {cfg Ψ H R A F d k m} (hp : cfg.hooks = 0#64)
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) :
    SfTcMemSafeInvAtMemReachClosed cfg Ψ H R A F d k m :=
  ⟨hm, fun h => absurd hp h⟩

/-- Plain-mode (`cfg.hooks = 0#64`) `lk_tc_accel_dispatch` over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_accelDispatch_plain_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hp : cfg.hooks = 0#64) (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (_he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
  dsimp only [lkTcAccelDispatchSpec]
  have hHk : ∃ R0, (cell64 (cfg.tc + 104#64) cfg.hooks ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hmem⟩
    unfold msRestMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hHk
  refine ⟨cfg.hooks, R0, hR0, ?_⟩; rw [ite_eq_left hp]
  exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm) (fun h => absurd rfl h)

/-- Unified Plain + Mode-V `lk_tc_accel_dispatch` over `SfTcMemSafeInvAtMemReachClosed`! -/
theorem msReach_accelDispatch_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hmC : SfTcMemSafeInvAtMemReachClosed cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachClosed cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hm, hAccOk⟩ := hmC
  by_cases hp : cfg.hooks = 0#64
  · exact msReach_accelDispatch_plain_ok hp hm he hRe fun r H' m' hst hm' hres =>
      hQ r H' m' hst ⟨hm', hAccOk⟩ hres
  · apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
    dsimp only [lkTcAccelDispatchSpec]
    have hinv := msReach_to_liveHeapInv hm
    rcases hm with ⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSub,
      hdisj, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, hmem⟩
    have hHkCell : ∃ Rh0, (cell64 (cfg.tc + 104#64) cfg.hooks ⋆ Rh0) m := by
      unfold msRestMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rh0, hRh0⟩ := hHkCell
    refine ⟨cfg.hooks, Rh0, hRh0, ?_⟩; rw [ite_eq_right hp]
    let FnoHk : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er dyn.lpP
        dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Eq mF
    obtain ⟨mHk, mNoHk, huHk, hdHk, hHkMem, hmNoHk⟩ := sep_iff.mp
      (by unfold msRestMem at hmem; dsimp only [FnoHk]; fperm hmem :
        (SfMemSafeHooksMem cfg Ψ ⋆ FnoHk) m)
    rcases hHkMem with ⟨h0, _⟩ | ⟨_, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hAk⟩, hOldOk⟩
    · exact absurd h0 hp
    · have hmAk : (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ FnoHk) m :=
        sep_iff.mpr ⟨mHk, mNoHk, huHk, hdHk, hAk, hmNoHk⟩
      have hRet0 : ∀ (rj' : BitVec 64) (m' : Mem 64),
          (lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rj' ⋆ FnoHk) m' →
          Q (0#64, ()) m' := fun rj' m' hm' => by
        have hS := sep_mono (P := lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rj')
          (P' := SfMemSafeHooksMem cfg Ψ)
          (fun _ hx => Or.inr ⟨hp, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rj', hx⟩, hOldOk⟩) hm'
        exact hQ 0#64 H m' (msStep_refl _ _ _)
          ⟨⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSub, hdisj,
            hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
            hlen, hch, hlp, hng, hngIdx,
            by unfold msRestMem; dsimp only [FnoHk] at hS; fperm hS⟩, hAccOk⟩
          (fun h => absurd rfl h)
      refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, FnoHk, hmAk, ?_⟩
      by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
      · rw [ite_eq_left hdis]; exact hRet0 rej m hmAk
      · rw [ite_eq_right hdis]
        have heNe : e ≠ 0#64 := liveExprIn_ne_zero he
        obtain ⟨eHdr, hnsE, hDataAt⟩ :
            ∃ eHdr : LeanObjHdr, isTaggedScalar e = false ∧ lkExprObjDataAt e eHdr eE.data m := by
          obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv he
          have hns : isTaggedScalar e = false := by
            cases eE with
            | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hc.2.1
            | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hc.2.1
            | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
              rcases he with ⟨_, _, _, hc, _⟩; exact hc.2.1
            | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hc.2.1
          exact ⟨hdr, hns, ⟨R0, hda⟩⟩
        rw [ite_eq_right (by intro h; rcases h with h | h; exact heNe h; rw [hnsE] at h; cases h)]
        obtain ⟨Re, hReHdr⟩ : ∃ Re, (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m := by
          obtain ⟨R0, h0⟩ := hDataAt; exact ⟨_, by fperm h0⟩
        refine ⟨eHdr, Re, hReHdr, ?_⟩
        by_cases htag5 : eHdr.tag ≠ 5#8
        · rw [ite_eq_left htag5]; exact fun m' hm' => hRet0 (rej + 1#64) m' hm'
        · rw [ite_eq_right htag5]
          refine ⟨eE.data, hDataAt, ?_⟩
          by_cases hgnd : lkDataIsGround eE.data = false
          · rw [ite_eq_left hgnd]; exact fun m' hm' => hRet0 (rej + 1#64) m' hm'
          · rw [ite_eq_right hgnd]
            refine ⟨cfg.st, cfg.rt, _, by unfold msRestMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
            let Fmal : Mem 64 → Prop :=
              lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                cfg.hooks cfg.natMax ⋆
              cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
              cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
              cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
              lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
              lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Eq mF
            have hmMal : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
                (allocMapUnion cs.bufLive A) ⋆ Fmal) m := by
              dsimp only [FnoHk] at hmAk; dsimp only [Fmal]; fperm hmAk
            refine lkTwoZoneExt_malloc_buf hmMal fun raw m1 hres => ?_
            rcases hres with ⟨rfl, hm1⟩ |
                ⟨capRaw, hraw0, _, h96le, _, _, _, hfitRaw, hrawExtNone, _, hm1⟩
            · rw [ite_eq_left rfl]
              have hm1Inv : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m1 := by
                have hS := sep_mono
                  (P := lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej)
                  (P' := SfMemSafeHooksMem cfg Ψ)
                  (fun _ hx => Or.inr
                    ⟨hp, ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hx⟩, hOldOk⟩)
                  (by dsimp only [Fmal] at hm1; fperm hm1)
                exact ⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSub,
                  hdisj, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1,
                  hd2, hd3, hlen, hch, hlp, hng, hngIdx, by unfold msRestMem; fperm hS⟩
              exact msReach_setErr_spec hm1Inv (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun H2 m2 hext2 hm2 => hQ 0#64 H2 m2 (msStep_of_heapExt hext2)
                  ⟨hm2, hAccOk⟩ (fun h => absurd rfl h)
            · rw [ite_eq_right hraw0]
              have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
              have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                (by omega) (by omega)
                (by fperm hm1 : (region raw capRaw ⋆
                  (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
                    ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆ Fmal)) m1)
              let FrEnv : Mem 64 → Prop :=
                region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
                LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
                  ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                  cfg.hooks cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
                cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Eq mF
              have hEsep : (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
                  FrEnv) m1 := by dsimp only [Fmal] at hspRaw; dsimp only [FrEnv]; fperm hspRaw
              obtain ⟨mE, mRE, huE, hdE, ⟨⟨henvNe, eE', cE, lE, tE, ver, uE, qi, tl, sl,
                hqi, htl, hsl, hcne, h1E, h2E, hmE⟩, hUpVer, hPowE⟩, hmRE⟩ := sep_iff.mp hEsep
              have hveq : ver = cfg.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
              have hE' : (cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                  (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆
                   cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) uE ⋆
                   (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl))) mE := by fperm hmE
              have hComb := sep_iff.mpr ⟨mE, mRE, huE, hdE, hE', hmRE⟩
              let R1 : Mem 64 → Prop :=
                lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
                cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
                cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
                cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
                lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
                cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
                cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆
                cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) uE ⋆
                (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl) ⋆
                region (raw + 96#64) (capRaw - 96) ⋆
                LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
                  ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej ⋆ Eq mF
              refine ⟨cfg.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
              refine ⟨cfg.envVer, by
                dsimp only [FrEnv, R1] at hComb ⊢; unfold lkTypeCheckerMem at hComb; fperm hComb,
                fun m2 hm2 => ?_⟩
              let F_rest : Mem 64 → Prop :=
                region (raw + 96#64) (capRaw - 96) ⋆
                lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety dyn.er
                  dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
                  cfg.hooks cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
                cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Eq mF
              have hm2Acc : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
                    ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                  lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 dyn.fl 0#32 0#32 1#32 1#32
                    cfg.envP cfg.envVer ⋆
                  (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
                  F_rest) m2 := by
                have hEnvBack := sep_mono
                  (P := cell64 (cfg.envP + 40#64) cfg.envVer ⋆
                    (lkEnvStructMem cfg.envP eE' cE lE tE qi tl ⋆
                     cell64 (cfg.envP + 48#64) 0#64 ⋆ cell64 (cfg.envP + 56#64) uE ⋆
                     (if cE = 0#64 then emp else lkEnvEntriesMem eE' sl)))
                  (P' := lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
                  (fun mx hx => ⟨⟨henvNe, eE', cE, lE, tE, cfg.envVer, uE, qi, tl, sl,
                    hqi, htl, hsl, hcne, h1E, h2E, by fperm hx⟩, ⟨_, hx⟩,
                    fun cap0 Rc0 hcap0 hc0 => by
                      have hcapE : cap0 = cE := by
                        unfold lkEnvStructMem at hx
                        exact Option.some.inj ((loadVal_cell64 hcap0).symm.trans
                          (loadVal_cell64 (by fperm hx)))
                      subst hcapE
                      exact hPowE cap0 _ (by unfold lkEnvStructMem at hmE; fperm hmE) hc0⟩)
                  (by dsimp only [R1] at hm2; fperm hm2)
                have hHkEx := sep_mono
                  (P := lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej)
                  (P' := fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0)
                  (fun _ hx => ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, hx⟩)
                  (by fperm hEnvBack)
                dsimp only [F_rest]; unfold lkTypeCheckerMem; fperm hHkEx
              have hExtFrRaw : LkExtFramed ((allocMapUnion cs.bufLive A).insert raw capRaw)
                  (region raw 96 ⋆ F_rest) := fun q c hq m0 hm0 => by
                by_cases hqr : q = raw
                · subst hqr
                  exact sep_mem_of_left (by fperm hm0 : (region q 96 ⋆ _) m0)
                    (fun _ hr => mem_dom_of_region_pos (by decide) hr)
                · rw [AllocMap.insert_ne _ hqr] at hq
                  unfold allocMapUnion at hq
                  cases hcb : cs.bufLive q with
                  | some c1 =>
                    rw [hcb] at hq; cases hq
                    exact sep_mem_of_left
                      (by dsimp only [F_rest] at hm0; fperm hm0 : (cs.mem cfg.st ⋆ _) m0)
                      (sfMemSafeCachesWf_extFramed hcsWf q c hcb)
                  | none =>
                    rw [hcb] at hq
                    exact sep_mem_of_left
                      (by dsimp only [F_rest] at hm0; fperm hm0 : (Eq mF ⋆ _) m0)
                      (hFr q c hq)
              have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
              have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
              have hReR : RcReachMs cfg.R_env R H_real e :=
                heapReach_mono_le_sub (lkHeapStrictSub_le hSub) e hRe
              refine hAccOk hp H_real (msLocRc dyn cs R_pin ngPfx) R
                ((allocMapUnion cs.bufLive A).insert raw capRaw) raw e eE dyn.fl F_rest m2 _
                hExtFrRaw hwf hnd hmd hmpz hmpzLe hB0 hcsSz hrc hLive heR hReR hm2Acc
                fun r H' m3 fuelNew werr e' wcE wcC wcL dcE dcC dcL cenv' cver' uc' pi' cpi'
                  hle' hflNew hWerr0 hwf' hnd' hmd' hmpz' hmpzLe' hB' hcsSz' hrc' hLive' hRes'
                  hm3 => ?_
              let R3 : Mem 64 → Prop :=
                LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
                  ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                (fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                  lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0) ⋆
                region (raw + 96#64) (capRaw - 96) ⋆
                cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
                cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
                cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
                cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
                lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
                cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
                cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
                cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
                cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
                lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Eq mF
              refine ⟨dyn.fl, fuelNew, werr, e', wcE, wcC, wcL, dcE, dcC, dcL, cenv', cver', uc',
                pi', cpi', R3,
                by dsimp only [F_rest, R3] at hm3 ⊢; unfold lkTypeCheckerMem at hm3; fperm hm3,
                fun m4 hm4 => ?_⟩
              let dyn' : SfTcDyn := { dyn with fl := fuelNew }
              have hEraseEq : ((allocMapUnion cs.bufLive A).insert raw capRaw).erase raw =
                  allocMapUnion cs.bufLive A := by
                funext q; by_cases hq : q = raw
                · subst hq; simp [AllocMap.erase, hrawExtNone]
                · simp [AllocMap.erase, AllocMap.insert, hq]
              have hm4Mrg : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
                    ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                  region raw capRaw ⋆ msRestMem cfg Ψ H_real dyn' cs ngPfx ngIdx (Eq mF)) m4 := by
                have hHk4 := sep_mono
                  (P := fun m0 => ∃ cb cbCtx inHook wpMode hits misses rej,
                    lkAccelHooksMem cfg.hooks cb cbCtx inHook wpMode hits misses rej m0)
                  (P' := SfMemSafeHooksMem cfg Ψ)
                  (fun _ hx => Or.inr ⟨hp, hx, hOldOk⟩)
                  (by dsimp only [R3] at hm4; fperm hm4)
                have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
                    (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty
                      ((allocMapUnion cs.bufLive A).insert raw capRaw) ⋆
                     msRestMem cfg Ψ H_real dyn' cs ngPfx ngIdx (Eq mF))) m4 := by
                  unfold msRestMem lkTypeCheckerMem; fperm hHk4
                rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
                  (by omega) (by omega)] at hsp4; fperm hsp4
              have hExtFrAfter : LkExtFramed (allocMapUnion cs.bufLive A)
                  (msRestMem cfg Ψ H_real dyn' cs ngPfx ngIdx (Eq mF)) :=
                ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H_real) (dyn := dyn') (ngPfx := ngPfx)
                  (ngIdx := ngIdx) hFr hcsWf
              refine lkTwoZoneExt_free_buf hraw0 (by omega) (AllocMap.insert_self _ _ _)
                (hEraseEq.symm ▸ hExtFrAfter) hm4Mrg fun m5 hm5 => ?_
              rw [hEraseEq] at hm5
              let R_tot' := fun p => msLocRc dyn' cs R_pin ngPfx p +
                rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p
              have hSt' : LkAlgHeapInvLe cfg.M H' R_tot' :=
                ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩
              let H'_sub := lkHeapReachPart H' (rcSupp R_tot')
              have hSub' : LkHeapStrictSub H'_sub H' (rcSupp R_tot') :=
                lkHeapReachPart_strictSub hB'
              have hms05 : MsStep cfg.R_env R H H'_sub :=
                lkHeapStrictSub_msStep hSub hle' (fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only [R_tot', dyn', msLocRc]; split
                  · omega
                  · unfold rcFull at hq ⊢; unfold rcAdd1; omega)
              have hm5Inv : SfTcMemSafeInvAtMemReach cfg Ψ H'_sub
                  (if r = 0#64 then R else rcAdd1 R r) A F d k m5 :=
                msReach_repack_le (dyn := dyn') hmF hAF hFr hdisj hnd hLive hcsWf
                  (Nat.le_trans hflNew hfl) herr0 hlen hch hlp hng hngIdx hle' hSt' hSub' hm5
              by_cases hw0 : werr ≠ 0#32
              · rw [ite_eq_left hw0]
                have hr0 : r = 0#64 := hWerr0 hw0
                rw [ite_eq_right (by rw [hr0]; decide)]
                rw [ite_eq_left hr0] at hm5Inv
                have hEcNe : lkWhnfErrToTcErr werr ≠ 0#32 := by
                  unfold lkWhnfErrToTcErr; split; decide; split <;> decide
                refine msReach_setErr_spec hm5Inv hEcNe (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                  fun H6 m6 hext6 hm6 => ?_
                have hfp0 : LiveFootprint H (HeapReach H (rcSupp (rcFull cfg.R_env R))) := by
                  refine ⟨heapClosed_reach H _, fun q hq => ?_⟩
                  have hrR : HeapReach H_real
                      (rcSupp (fun x => msLocRc dyn cs R_pin ngPfx x + rcFull cfg.R_env R x)) q :=
                    heapReach_mono_root
                      (fun x hx => by unfold rcSupp at hx ⊢; dsimp only; omega) q
                      (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) q hq)
                  rcases (liveFootprint_reach hnd hLive).2 q hrR with h0 | hsc | ⟨oq, hoq⟩
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl hsc)
                  · exact Or.inr (Or.inr ⟨oq, hSub.2.2.2 q oq hrR hoq⟩)
                exact hQ 0#64 H6 m6
                  (hms05.trans (hext6.1.to_on.anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hms05
                    (fun _ h => TwoZoneReach.root h))))
                  ⟨by rw [ite_eq_left rfl]; exact hm6, hAccOk⟩ (fun h => absurd rfl h)
              · rw [ite_eq_right hw0]
                exact hQ r H'_sub m5 hms05 ⟨hm5Inv, hAccOk⟩ fun hr0 =>
                  let ⟨rE, hrE⟩ := hRes' hr0
                  ⟨rE, liveExprIn_of_strictSub_p3a hSub'
                    (TwoZoneReach.root (by
                      unfold rcSupp; dsimp only [R_tot']; rw [ite_eq_right hr0]
                      unfold rcFull rcAdd1; simp only [↓reduceIte]; omega)) hrE⟩

/-! ## 3. Read-Only Expr & Level Query Discharges -/

/-- Part 3a (`hasLooseBvars_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_hasLooseBvars_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_has_loose_bvars" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.hasLooseBvars_has
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hm) he
  exact ⟨hdr, eE.data, R0, hda, hQ _ m hm⟩

/-- Part 3a (`hasFvar_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_hasFvar_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_has_fvar" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.hasFvar_has
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hm) he
  exact ⟨hdr, eE.data, R0, hda, hQ _ m hm⟩

/-- Part 3a (`binderInfo_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_binderInfo_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hbi : (∃ nm dom b bi, eE = .lam nm dom b bi) ∨ (∃ nm dom b bi, eE = .forallE nm dom b bi))
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_binder_info" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.exprBinderInfo_has
  have hinv := msReach_to_liveHeapInv hm
  have hbiCell : ∀ u : BitVec 8,
      bytes (e + 40#64) [u.toNat.toUInt8] = cell (t := i8) (e + 40#64) u := by
    intro u; have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
    rw [← hall u]; rfl
  rcases hbi with ⟨nm, dom, b, bi, rfl⟩ | ⟨nm, dom, b, bi, rfl⟩
  · rcases he with ⟨nmp, dp, bp, hc, _, _, _⟩
    obtain ⟨hdr, F1, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h32 : e + BitVec.ofNat 64 (8 + [nmp, dp, bp].length * 8) = e + 32#64 := rfl
    rw [h32] at hmC
    have hsp := bytes_append_split (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm dom b bi).data)
      [bi.toU8.toNat.toUInt8] 8 (by rw [scalarToBytes_length]; rfl)
      (by simp [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl])
    rw [hsp, show e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 by rw [BitVec.add_assoc]; rfl,
      hbiCell bi.toU8] at hmC
    have htag6 : hdr.tag = 6#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨hc.2.1, hdr, array64 (e + 8#64) [nmp, dp, bp] ⋆
      bytes (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm dom b bi).data) ⋆ F1, ?_⟩
    rw [ite_eq_left (Or.inl htag6)]
    exact ⟨bi.toU8, by fperm hmC, hQ _ m hm⟩
  · rcases he with ⟨nmp, dp, bp, hc, _, _, _⟩
    obtain ⟨hdr, F1, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    have h32 : e + BitVec.ofNat 64 (8 + [nmp, dp, bp].length * 8) = e + 32#64 := rfl
    rw [h32] at hmC
    have hsp := bytes_append_split (e + 32#64) (scalarToBytes i64 (LkExpr.forallE nm dom b bi).data)
      [bi.toU8.toNat.toUInt8] 8 (by rw [scalarToBytes_length]; rfl)
      (by simp [List.length_append, scalarToBytes_length, show i64.bytes = 8 from rfl])
    rw [hsp, show e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 by rw [BitVec.add_assoc]; rfl,
      hbiCell bi.toU8] at hmC
    have htag7 : hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨hc.2.1, hdr, array64 (e + 8#64) [nmp, dp, bp] ⋆
      bytes (e + 32#64) (scalarToBytes i64 (LkExpr.forallE nm dom b bi).data) ⋆ F1, ?_⟩
    rw [ite_eq_left (Or.inr htag7)]
    exact ⟨bi.toU8, by fperm hmC, hQ _ m hm⟩

/-- Part 3a (`exprEqv_ok`) over `SfTcMemSafeInvAtMemReach` inside `sfMpzBoundLeCompiledEnv`. -/
theorem msReach_exprEqv_compiled_ok {cfg Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_totalTerm (fun _ _ _ _ h => h) _ _ _ _ (msReach_exprEqv_ok hm ha hb hQ)

/-- Part 3a (`getAppFn_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_getAppFn_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ f, RcReachMs cfg.R_env R H f → LiveExprIn H f (lkExprGetAppFn eE) → Q (f, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_get_app_fn" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.getAppFn_has
  obtain ⟨hd, _, _, _, _, _, hsp, hRhd, hhd⟩ :=
    liveExpr_appSpine_mem (msReach_to_liveHeapInv hm) (msReach_to_heapWf hm) he hRe
  exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ hd hRhd hhd⟩

/-- Part 3a (`getAppNumArgs_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_getAppNumArgs_ok {cfg Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ n, n.toNat = lkExprAppNumArgs eE →
      (n = 1#64 → ∃ f a, eE = .app f a) →
      (n = 2#64 → ∃ f a1 a2, eE = .app (.app f a1) a2) →
      (n ≠ 0#64 ↔ ∃ f a, eE = .app f a) → Q (n, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_get_app_num_args" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.exprGetAppNumArgs_has
  have hReDummy : RcReachMs cfg.R_env (rcAdd1 R e) H e := rcReachMs_self_add1 cfg.R_env R H e
  obtain ⟨hd, addrs, hlen, hnd, hne0, _, hsp, _, _⟩ :=
    liveExpr_appSpine_mem (msReach_to_liveHeapInv hm) (msReach_to_heapWf hm) he hReDummy
  have hlt64 : lkExprAppNumArgs eE < 2 ^ 64 := by
    have hnd0 : (0#64 :: addrs).Nodup := List.nodup_cons.mpr ⟨fun hm => hne0 0#64 hm rfl, hnd⟩
    have hle := bv64_nodup_len_le hnd0
    simp only [List.length_cons, hlen] at hle; omega
  refine ⟨hd, lkExprAppNumArgs eE, hsp, hQ (BitVec.ofNat 64 (lkExprAppNumArgs eE)) ?_ ?_ ?_ ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  · intro h1
    have htn : lkExprAppNumArgs eE = 1 := by
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; exact this
    cases eE with
    | app f a => exact ⟨f, a, rfl⟩
    | _ => simp [lkExprAppNumArgs] at htn
  · intro h2
    have htn : lkExprAppNumArgs eE = 2 := by
      have := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; exact this
    cases eE with
    | app f a2 =>
      cases f with
      | app f0 a1 => exact ⟨f0, a1, a2, rfl⟩
      | _ => simp [lkExprAppNumArgs] at htn
    | _ => simp [lkExprAppNumArgs] at htn
  · constructor
    · intro hne
      cases eE with
      | app f a => exact ⟨f, a, rfl⟩
      | _ => simp [lkExprAppNumArgs] at hne
    · rintro ⟨f, a, rfl⟩ h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this
      simp [lkExprAppNumArgs] at this

/-! ## 4. Level Ops (`normZero`, `levelEquiv`, `levelListEquiv`, `checkLevel`, `mkSucc`,
`mkIMax`) -/

/-- Part 3a (`normZero_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_normZero_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_normalizes_to_zero" [i64, i64] [i32]
      (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.normZero_has
  obtain ⟨regs, live, addrs, mR, F0, _, hdom, _, hpayWf, hmMH, hmR, hRep⟩ :=
    msReach_split_multiHeap_sub hm
  exact ⟨LiveNatIn H, uE, regs, live, mR, hmMH,
    lkHeapObjsMem_to_levelMemAt hdom hpayWf hmR hu,
    fun res regs' m' hsg hm' _ => hQ res m' (hRep regs' m' hsg hm')⟩

end

private theorem msReach_levelEquiv_spec {cfg Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    {X : XPost} (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (ha : LiveLevelIn H a aE) (hb : LiveLevelIn H b bE)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    lkLevelIsEquivalentLeSpec (cfg.rt, cfg.pool, a, b, ()) m Q X := by
  refine msReach_algLe_sameR_ext hm fun H_real ext R_loc F_rest hSub hFr hLe0 hmTZ hRep => ?_
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  have hAlg0 : LkAlgLevelHeapInvLe H_real R_tot :=
    ⟨hLe0.1, hLe0.2.1, hLe0.2.2.2.1, hLe0.2.2.2.2.1, hLe0.2.2.2.2.2.1,
      hLe0.2.2.2.2.2.2.1, hLe0.2.2.2.2.2.2.2⟩
  have haNb : LkLevelNatsBound aE := liveLevelIn_to_natsBound hSub.2.1 ha
  have hbNb : LkLevelNatsBound bE := liveLevelIn_to_natsBound hSub.2.1 hb
  have haR : LiveLevelIn H_real a aE := liveLevelIn_mono (lkHeapStrictSub_le hSub) ha
  have hbR : LiveLevelIn H_real b bE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hb
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot) :=
    lkHeapStrictSub_to_mpzOnReach hSub hLe0.2.2.2.2.1
  refine ⟨H_real, H_real, R_tot, fun _ => 0, aE, bE, ext, F_rest,
    lkTempStateLe_init hAlg0, hFr, haR, hbR, haNb, hbNb,
    Or.inl (liveLevelIn_liveObjAt_p3a haR), Or.inl (liveLevelIn_liveObjAt_p3a hbR), hmTZ,
    fun res H_real' m' _ hs' hm' _ => ?_⟩
  obtain ⟨hLe', hext'⟩ := lkTempStateLe_to_algHeapInvLe hLe0.2.2.1 hs'
  have hB' : LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot) :=
    lkHeapMpzBoundWfOnReach_of_leOn hLe'.1 hLe0.2.1 hLe0.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hext'.1.to_on hLe'.2.2.2.2.1
  obtain ⟨H', hextH, _, hm'⟩ := hRep H_real' m' hext' hLe' hB' hm'
  exact hQ res H' m' hextH hm'

private theorem msReach_levelListEquivLoop_ok {cfg Ψ R A F d k} :
    ∀ (aL bL : List LkLevel) {H a b m} {Q : Post [i32]},
      SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m →
      LiveLevelsIn H a aL → LiveLevelsIn H b bL →
      (∀ r H' m', LkHeapExt H H' →
        SfTcMemSafeInvAtMemReach cfg Ψ H' R A F d k m' → Q (r, ()) m') →
      lkTcLevelListEquivLoop lkLevelIsEquivalentLeSpec cfg.tc cfg.rt cfg.pool
        (Nat.min aL.length bL.length) a b Q m
  | [], _, H, a, b, m, Q, hm, ha, _, hQ => by
    rw [ha]; exact ⟨Or.inl (by decide), hQ _ H m (LkHeapExt.refl H) hm⟩
  | _ :: _, [], H, a, b, m, Q, hm, _, hb, hQ => by
    rw [hb]; exact ⟨Or.inr (by decide), hQ _ H m (LkHeapExt.refl H) hm⟩
  | u :: aR, v :: bR, H, a, b, m, Q, hm, ha, hb, hQ => by
    have hinv := msReach_to_liveHeapInv hm
    rcases ha with ⟨haP, taP, hcA, hu, hta⟩
    rcases hb with ⟨hbP, tbP, hcB, hv, htb⟩
    obtain ⟨_, _, _, _, _, hmA⟩ := liveCtor_sep hinv hcA
    obtain ⟨_, _, _, _, _, hmB⟩ := liveCtor_sep hinv hcB
    rw [array64_cons, array64_cons, array64_nil,
      show a + 8#64 + 8 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at hmA
    rw [array64_cons, array64_cons, array64_nil,
      show b + 8#64 + 8 = b + 16#64 by rw [BitVec.add_assoc]; rfl] at hmB
    have haEven : (a &&& 1#64) = 0#64 := by
      have h := hcA.2.1; unfold isTaggedScalar at h; simpa using h
    have hbEven : (b &&& 1#64) = 0#64 := by
      have h := hcB.2.1; unfold isTaggedScalar at h; simpa using h
    have hminS : Nat.min (u :: aR).length (v :: bR).length = Nat.min aR.length bR.length + 1 := by
      simp only [List.length_cons, Nat.min_def]; split <;> split <;> omega
    rw [hminS]; dsimp only [lkTcLevelListEquivLoop, lkCps]
    refine ⟨haEven, hbEven, haP, _, by fperm hmA, hbP, _, by fperm hmB,
      msReach_levelEquiv_spec hm hu hv fun eq H1 m1 he1 hm1 => ?_⟩
    by_cases heq2 : eq = 2#32
    · rw [ite_eq_left heq2]
      exact msReach_setErr_spec hm1 (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun H2 m2 he2 hm2 => hQ 2#32 H2 m2 (LkHeapExt.trans he1 he2) hm2
    · rw [ite_eq_right heq2]
      by_cases heq0 : eq = 0#32
      · rw [ite_eq_left heq0]; exact hQ 0#32 H1 m1 he1 hm1
      · rw [ite_eq_right heq0]
        have hinv1 := msReach_to_liveHeapInv hm1
        have hcA1 := lkTwoZoneCtor_monoOn he1.1.to_lkHeapMonoOn trivial hcA
        have hcB1 := lkTwoZoneCtor_monoOn he1.1.to_lkHeapMonoOn trivial hcB
        obtain ⟨_, _, _, _, _, hmA1⟩ := liveCtor_sep hinv1 hcA1
        obtain ⟨_, _, _, _, _, hmB1⟩ := liveCtor_sep hinv1 hcB1
        rw [array64_cons, array64_cons, array64_nil,
          show a + 8#64 + 8 = a + 16#64 by rw [BitVec.add_assoc]; rfl] at hmA1
        rw [array64_cons, array64_cons, array64_nil,
          show b + 8#64 + 8 = b + 16#64 by rw [BitVec.add_assoc]; rfl] at hmB1
        refine ⟨taP, _, by fperm hmA1, tbP, _, by fperm hmB1,
          msReach_levelListEquivLoop_ok aR bR hm1
            (liveLevelsIn_mono_on he1.1.to_on (fun _ _ _ _ => trivial) trivial hta)
            (liveLevelsIn_mono_on he1.1.to_on (fun _ _ _ _ => trivial) trivial htb)
            fun r H2 m2 he2 hm2 => hQ r H2 m2 (LkHeapExt.trans he1 he2) hm2⟩

public section

/-- Part 3a (`levelEquiv_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_levelEquiv_ok {cfg Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (ha : LiveLevelIn H a aE) (hb : LiveLevelIn H b bE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_extra (S := lkLevelIsEquivalentLeSpec) (by mem_extra_idx 8) _ _ _ _
    (msReach_levelEquiv_spec hm ha hb fun r H' m' hext' hm' =>
      hQ r H' m' (msStep_of_heapExt hext') hm')

/-- Part 3a (`levelListEquiv_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_levelListEquiv_ok {cfg Ψ H R A F d k a aL b bL m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (ha : LiveLevelsIn H a aL) (hb : LiveLevelsIn H b bL)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.tc, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkTcLevelListEquivLeSpec) (by mem_extra_idx 9)
  have hPtrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hmem⟩
    unfold msRestMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs0⟩ := hPtrs
  exact ⟨cfg.st, cfg.rt, cfg.pool, Nat.min aL.length bL.length, R0, hptrs0,
    msReach_levelListEquivLoop_ok aL bL hm ha hb fun r H' m' he' hm' =>
      hQ r H' m' (msStep_of_heapExt he') hm'⟩

/-- Part 3a (`checkLevel_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_checkLevel_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_check_level" [i64, i64] [i32]
      (cfg.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkTcCheckLevelSpec lkLevelCheckStructuralLeSpec)
    (by mem_extra_idx 12)
  dsimp only [lkTcCheckLevelSpec, lkCps]
  rcases hm with ⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSub,
    hdisj, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  have hmOrig : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m :=
    ⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSub, hdisj, hwf, hnd,
      hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
      hngIdx, hmem⟩
  refine ⟨dyn.lpP, _, by unfold msRestMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hlp0 : dyn.lpP = 0#64
  · rw [ite_eq_left hlp0]; exact hQ 1#32 H m (LkHeapExt.refl H) hmOrig
  · rw [ite_eq_right hlp0]
    rcases hlp with h0 | ⟨lps, hlps, hlpR⟩
    · exact absurd h0 hlp0
    · refine ⟨cfg.st, cfg.rt, cfg.pool, _,
        by unfold msRestMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
      dsimp only [lkLevelCheckStructuralLeSpec]
      have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H_real) (dyn := dyn) (ngPfx := ngPfx)
        (ngIdx := ngIdx) hFr hcsWf
      have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
      have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
      have hlpsNb : ∀ nm ∈ lps, LkNameNatsBound nm := by
        have hlpsH : LiveLpsIn H dyn.lpP lps := by
          rcases hlpR with h1 | hR
          · cases lps with
            | nil => exact hlps
            | cons _ _ =>
              rcases hlps with ⟨_, _, hc, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
          · exact liveLpsIn_mono_on
              (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
              (heapClosed_reach H_real _)
              (heapReach_mono_root
                (fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
                dyn.lpP hR) hlps
        clear hlpR hlps
        generalize dyn.lpP = p at hlpsH
        induction lps generalizing p with
        | nil => intro _ h; cases h
        | cons nm rest ih =>
          rcases hlpsH with ⟨np, tp, _, hnm, htr⟩
          intro x hx; rcases List.mem_cons.mp hx with rfl | htl
          · exact liveNameIn_to_natsBound hSub.2.1 hnm
          · exact ih tp htr x htl
      refine ⟨cfg.rtNe, H_real, uE, lps, allocMapUnion cs.bufLive A,
        msRestMem cfg Ψ H_real dyn cs ngPfx ngIdx (Eq mF), hmpzLe, hcsSz, huR, hlps, huNb, hlpsNb,
        hExtFr, hmem, fun undef m1 _ hUndef hm1 => ?_⟩
      have hm1At : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m1 :=
        ⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSub, hdisj, hwf,
          hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
          Or.inr ⟨lps, hlps, hlpR⟩, hng, hngIdx, hm1⟩
      by_cases hu0 : undef = 0#64
      · rw [ite_eq_left hu0]; exact hQ 1#32 H m1 (LkHeapExt.refl H) hm1At
      · rw [ite_eq_right hu0]
        by_cases hu2 : undef = 2#64
        · rw [ite_eq_left hu2]
          exact msReach_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 hm2
        · rw [ite_eq_right hu2]
          by_cases hu4 : undef = 4#64
          · rw [ite_eq_left hu4]
            exact msReach_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 hm2
          · rw [ite_eq_right hu4]
            by_cases hu6 : undef = 6#64
            · rw [ite_eq_left hu6]
              exact msReach_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 hm2
            · rw [ite_eq_right hu6]
              rcases hUndef hu0 with h | h | h | hsc | ⟨hL, nm, hnmR, hnmNb⟩
              · exact absurd h hu2
              · exact absurd h hu4
              · exact absurd h hu6
              · exact msReach_setErr_spec hm1At (by decide) (Or.inl rfl) (Or.inl rfl)
                  (Or.inr (Or.inl hsc)) fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 he2 hm2
              · let R_tot0 := fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q
                let roots' : BitVec 64 → Prop := fun q => rcSupp R_tot0 q ∨ q = undef
                have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
                have hBnm := liveNameIn_natsBound_mpzOnReach hwf hmpzLe hnmR hnmNb
                have hBaug : LkHeapMpzBoundWfOnReach H_real roots' :=
                  lkHeapMpzBoundWfOnReach_or hB0
                    ⟨hBnm.1, fun p o a s d ls c hr hp hpay => hBnm.2 p o a s d ls c
                      (heapReach_mono_root (fun q hq => hq.symm) p hr) hp hpay⟩
                let H_aug := lkHeapUnionReach H H_real roots'
                have hSubAugAll := lkHeapUnionReach_strictSub hSub hnd hwf (LkHeapLe.refl H_real)
                  hBaug
                have hSubAug : LkHeapStrictSub H_aug H_real (rcSupp R_tot0) :=
                  ⟨hSubAugAll.1, hSubAugAll.2.1, hSubAugAll.2.2.1,
                    fun p o hr hp => hSubAugAll.2.2.2 p o
                      (heapReach_mono_root (fun _ hq => Or.inl hq) p hr) hp⟩
                have hextAug : LkHeapExt H H_aug :=
                  lkHeapUnionReach_ext hSub (LkHeapExt.refl H_real)
                have hm1Aug : SfTcMemSafeInvAtMemReach cfg Ψ H_aug R A F d k m1 :=
                  ⟨mF, H_real, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFr, hSubAug,
                    hdisj, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1,
                    hd2, hd3, hlen, hch, Or.inr ⟨lps, hlps, hlpR⟩, hng, hngIdx, hm1⟩
                have huLive : LkLiveObjAtH H_aug undef := by
                  rcases hL with h0 | hsc | ⟨ou, hou⟩
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl hsc)
                  · exact Or.inr (Or.inr ⟨ou, hSubAugAll.2.2.2 undef ou
                      (TwoZoneReach.root (Or.inr rfl)) hou⟩)
                exact msReach_setErr_spec hm1Aug (by decide) (Or.inl rfl) (Or.inl rfl) huLive
                  fun H2 m2 he2 hm2 => hQ 0#32 H2 m2 (LkHeapExt.trans hextAug he2) hm2

/-- Part 3a (`levelMkSucc_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_levelMkSucc_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 R u) A F d k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ u', LiveLevelIn H' r u' ∧ u'.DepthBounded) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_mk_succ" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLvlMkSuccExt
  refine msReach_algLe_consume (R_out := R) (rc_le_add1 R u) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq := ms_rcAdd1_eq R_loc cfg.R_env R u
  have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
  have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_level_mk_succ hFr (hEq ▸ hSt) huR hdb hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2.1 huNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    let ⟨_, hL, hdb'⟩ := hres hr0
    ⟨.succ uE, liveLevelIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hL, hdb'⟩

/-- Part 3a (`levelMkIMax_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_levelMkIMax_ok {cfg Ψ H R A F d k u uE v vE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (hu : LiveLevelIn H u uE) (hdbU : uE.DepthBounded)
    (hv : LiveLevelIn H v vE) (hdbV : vE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ w, LiveLevelIn H' r w ∧ w.DepthBounded) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, u, v, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkLevelMkIMaxLeSpec) (by mem_extra_idx 5)
  refine msReach_algLe_add1 hm fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
  have hvNb : LkLevelNatsBound vE := liveLevelIn_to_natsBound hSub.2.1 hv
  have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
  have hvR : LiveLevelIn H_real v vE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hv
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  refine ⟨cfg.M, H_real, R_tot0, ext, F_rest, uE, vE, hFr, hSt, huR, hvR, hdbU, hdbV, huNb, hvNb,
    hmTZ, fun r H' m' hPin hSt' hm' hres => ?_⟩
  have hBbase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hPin.1.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveLevelIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).1
          (lkLevelNatsBound_mkIMax huNb hvNb))
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hPin.1.to_on hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    let ⟨hL, hdb'⟩ := hres hr0
    ⟨LkLevel.mkIMax uE vE, liveLevelIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hL, hdb'⟩

/-! ## 5. Expr & Lit Constructor Discharges (`11` Ops) -/

/-- Part 3a (`exprMkSort_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkSort_ok {cfg Ψ H R A F d k u uE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 R u) A F d k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_sort" [i64, i64] [i64] (cfg.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hMkSortExt
  refine msReach_algLe_consume (R_out := R) (rc_le_add1 R u) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq := ms_rcAdd1_eq R_loc cfg.R_env R u
  have huNb : LkLevelNatsBound uE := liveLevelIn_to_natsBound hSub.2.1 hu
  have huR : LiveLevelIn H_real u uE := liveLevelIn_mono (lkHeapStrictSub_le hSub) hu
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_sort hFr (hEq ▸ hSt) huR hdb hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 trivial huNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨.sort uE, liveExprIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩

/-- Part 3a (`exprMkApp_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkApp_ok {cfg Ψ H R A F d k f fE a aE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 (rcAdd1 R f) a) A F d k m)
    (hf : LiveExprIn H f fE) (ha : LiveExprIn H a aE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_app" [i64, i64, i64] [i64] (cfg.rt, f, a, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkApp Ψ)
  refine msReach_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 R f) a) p) =
      rcAdd1 (rcAdd1 R_tot0 f) a := by funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
  have hfNb : LkExprNatsBound fE := liveExprIn_to_natsBound hSub.2.1 hf
  have haNb : LkExprNatsBound aE := liveExprIn_to_natsBound hSub.2.1 ha
  have hfR := liveExprIn_mono (lkHeapStrictSub_le hSub) hf
  have haR := liveExprIn_mono (lkHeapStrictSub_le hSub) ha
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty H_real) (fun _ => Nat.zero_le _)
    (hEq ▸ hSt) hfR haR hmTZ fun r H' m' _ hle _ hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 r _ (hres hr0).2).2 ⟨hfNb, haNb⟩)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨.app fE aE, liveExprIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩

/-- Part 3a (`exprMkConst_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkConst_ok {cfg Ψ H R A F d k nm nmN us usL m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 (rcAdd1 R nm) us) A F d k m)
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H us usL) (hdb : ∀ u ∈ usL, u.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_const" [i64, i64, i64] [i64] (cfg.rt, nm, us, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkConst Ψ)
  refine msReach_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 R nm) us) p) =
      rcAdd1 (rcAdd1 R_tot0 nm) us := by funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
  have hnmNb : LkNameNatsBound nmN := liveNameIn_to_natsBound hSub.2.1 hnm
  have husNb : ∀ u ∈ usL, LkLevelNatsBound u := liveLevelsIn_to_natsBound hSub.2.1 hus
  have hnmR := liveNameIn_mono (lkHeapStrictSub_le hSub) hnm
  have husR := liveLevelsIn_mono (lkHeapStrictSub_le hSub) hus
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_const hFr (hEq ▸ hSt) hnmR husR hdb hmTZ
    fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 trivial ⟨hnmNb, husNb⟩)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨.const nmN usL, liveExprIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩

/-- Part 3a (`exprMkBVar_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkBVar_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 R n) A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_bvar" [i64, i64] [i64] (cfg.rt, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkBVar
  refine msReach_algLe_consume (R_out := R) (rc_le_add1 R n) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  by_cases hsc : isTaggedScalar n = false
  · dsimp only [lkExprMkBVarExtSpec]; rw [ite_eq_left hsc]
    have hEq := ms_rcAdd1_eq R_loc cfg.R_env R n
    refine lkAlgLe_dec hFr (hEq ▸ hSt) hmTZ fun _ H' m' hle _ hSt' hm' => ?_
    have hB' := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
      hSt'.2.2.2.2.1
    obtain ⟨H'_sub, hst, _, hm'⟩ := hRep 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt')
      (by rw [ite_eq_left rfl]; exact hB') hm'
    exact hQ 0#64 H'_sub m' hst hm' (fun h => absurd rfl h)
  · have hscT : isTaggedScalar n = true := by
      cases hsc0 : isTaggedScalar n with
      | false => exact absurd hsc0 hsc
      | true => rfl
    have hStBase : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      lkAlgLe_weaken_R (fun p => by simp only [R_tot0, rcFull, rcAdd1]; omega) hSt
    have hnNb := liveNatIn_to_natsBound hSub.2.1 hn
    have hnR := liveNatIn_mono (lkHeapStrictSub_le hSub) hn
    refine lkAlgLe_expr_mk_bvar hStBase hnR hscT hmTZ fun r H' m' hPin _ hSt' hm' hres => ?_
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h)
      hPin.1.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H'
        (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0) trivial hnNb)
    obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hPin.1.to_on hSt' hB' hm'
    exact hQ r H'_sub m' hst hm' fun hr0 =>
      ⟨.bvar nV, liveExprIn_of_strictSub_p3a hSub'
        (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0)⟩

/-- Part 3a (`exprMkLam_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkLam_ok {cfg Ψ H R A F d k nm nmN dom domE body bodyE bi m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 (rcAdd1 (rcAdd1 R nm) dom) body) A F d k m)
    (hnm : LiveNameIn H nm nmN) (hdom : LiveExprIn H dom domE) (hbody : LiveExprIn H body bodyE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] [i64]
      (cfg.rt, nm, dom, body, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkLam
  refine msReach_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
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
  have hnmNb := liveNameIn_to_natsBound hSub.2.1 hnm
  have hdomNb := liveExprIn_to_natsBound hSub.2.1 hdom
  have hbodyNb := liveExprIn_to_natsBound hSub.2.1 hbody
  have hnmR := liveNameIn_mono (lkHeapStrictSub_le hSub) hnm
  have hdomR := liveExprIn_mono (lkHeapStrictSub_le hSub) hdom
  have hbodyR := liveExprIn_mono (lkHeapStrictSub_le hSub) hbody
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  have hSpec := lkAlgLe_expr_mk_binder false (biE := biVal) (X := fun _ _ _ _ => False) hFr
    lkPinBase_empty (lkHeapPin_empty H_real) (fun _ => Nat.zero_le _) (hEq ▸ hSt) hnmR hdomR hbodyR
    hmTZ fun r H' m' _ hle _ hSt' hm' hres => by
      have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
        hSt'.2.2.2.2.1
      have hB' : LkHeapMpzBoundWfOnReach H'
          (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
        by_cases hr0 : r = 0#64
        · rw [ite_eq_left hr0]; exact hBbase
        · rw [ite_eq_right hr0]
          exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
            (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
              (hSt'.2.2.1 r _ (hres hr0).2).2 ⟨hnmNb, hdomNb, hbodyNb⟩)
      obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
      exact hQ r H'_sub m' hst hm' fun hr0 =>
        ⟨.lam nmN domE bodyE biVal, liveExprIn_of_strictSub_p3a hSub'
          (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩
  rcases hSpec with ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, hSucc⟩
  exact ⟨tH, bH, td, bd, regs, live, rm, R0, hT, hB, hm0, hOom, fun p m' hp => by
    rcases hp with ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩
    rw [hbiMask] at hm'
    exact hSucc p m' ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, hm'⟩⟩

/-- Part 3a (`exprMkProj_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkProj_ok {cfg Ψ H R A F d k sn snN idx idxN pe peE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) pe) A F d k m)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (hpe : LiveExprIn H pe peE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_proj" [i64, i64, i64, i64] [i64]
      (cfg.rt, sn, idx, pe, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkProj
  refine msReach_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R sn) idx) pe) p) =
      rcAdd1 (rcAdd1 (rcAdd1 R_tot0 sn) idx) pe := by
    funext p; simp only [R_tot0, rcAdd1, rcFull]; omega
  have hsnNb := liveNameIn_to_natsBound hSub.2.1 hsn
  have hidxNb := liveNatIn_to_natsBound hSub.2.1 hidx
  have hpeNb := liveExprIn_to_natsBound hSub.2.1 hpe
  have hsnR := liveNameIn_mono (lkHeapStrictSub_le hSub) hsn
  have hidxR := liveNatIn_mono (lkHeapStrictSub_le hSub) hidx
  have hpeR := liveExprIn_mono (lkHeapStrictSub_le hSub) hpe
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_proj hFr lkPinBase_empty (lkHeapPin_empty H_real) (fun _ => Nat.zero_le _)
    (hEq ▸ hSt) hsnR hidxR hpeR hmTZ fun r H' m' _ hle _ hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2
          (hSt'.2.2.1 r _ (hres hr0).2).2 ⟨hsnNb, hidxNb, hpeNb⟩)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨.proj snN idxN peE, liveExprIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩

/-- Part 3a (`litMkNat_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_litMkNat_ok {cfg Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 R n) A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ l, LiveLitIn H' r l) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lit_mk_nat" [i64, i64] [i64] (cfg.rt, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_litMkNat Ψ)
  refine msReach_algLe_consume (R_out := R) (rc_le_add1 R n) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq := ms_rcAdd1_eq R_loc cfg.R_env R n
  have hnNb := liveNatIn_to_natsBound hSub.2.1 hn
  have hnR := liveNatIn_mono (lkHeapStrictSub_le hSub) hn
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_lit_mk_nat hFr (hEq ▸ hSt) hnR hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveLitIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 hnNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨.natVal nV, liveLitIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩

/-- Part 3a (`exprMkLit_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_exprMkLit_ok {cfg Ψ H R A F d k l lit m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H (rcAdd1 R l) A F d k m) (hl : LiveLitIn H l lit)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_mk_lit" [i64, i64] [i64] (cfg.rt, l, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_exprMkLit Ψ)
  refine msReach_algLe_consume (R_out := R) (rc_le_add1 R l) hm
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hEq := ms_rcAdd1_eq R_loc cfg.R_env R l
  have hlNb := liveLitIn_to_natsBound hSub.2.1 hl
  have hlR := liveLitIn_mono (lkHeapStrictSub_le hSub) hl
  have hAt : lkLitHashAt l lit.hash m :=
    lkTwoZoneExt_liveLit_to_hashAt_le hmTZ hSt.2.2.2.2.1 hlR
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) := by
    have hBi := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    exact ⟨hBi.1, fun p o a0 s d ls c hr hp hpay => hBi.2 p o a0 s d ls c
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
        unfold rcFull at hq ⊢; simp only [rcAdd1]; omega) p hr)
      hp hpay⟩
  have hLive0 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0] at hq
      unfold rcFull at hq ⊢; simp only [rcAdd1]; omega)
  refine lkAlgLe_expr_mk_lit hFr (hEq ▸ hSt) hlR hAt hmTZ fun r H' m' hle hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hLive0 hB0 (fun _ h => h) hle
    hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).2 trivial hlNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨.lit lit, liveExprIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).2⟩

/-- Part 3a (`litType_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_litType_ok {cfg Ψ H R A F d k l lit m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m) (hl : LiveLitIn H l lit)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lit_type" [i64, i64] [i64] (cfg.rt, l, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hLitTy
  dsimp only [lkLitTypeLiveSpec, lkCps]
  have hinv := msReach_to_liveHeapInv hm
  refine msReach_algLe_add1 hm fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hFr0 : LkFreshRcOk H_real H_real [] := lkFreshRcOk_init hmTZ
  have hRepFresh : ∀ (roots : List (BitVec 64)) (r : BitVec 64) {H' : LkHeapMap} {m' : Mem 64}
      (hrE : r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ LkExprNatsBound rE),
      LkFreshRcOk H_real H' roots →
      (∀ p, (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) p = R_tot0 p + roots.count p) →
      (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
      ∃ H'_sub, MsStep cfg.R_env R H H'_sub ∧
        LkHeapStrictSub H'_sub H' (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) ∧
        SfTcMemSafeInvAtMemReach cfg Ψ H'_sub (if r = 0#64 then R else rcAdd1 R r) A F d k m' := by
    intro roots r H' m' hrE hFrOk hEqR hm'
    have hle := lkFreshRcOk_to_heapLe hFrOk
    have hEqFn : (fun p => R_tot0 p + roots.count p) =
        (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) := (funext hEqR).symm
    have hSt' : LkAlgHeapInvLe cfg.M H' (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) :=
      hEqFn ▸ lkAlgLe_freshRcOk_to_algLe hSt hFrOk
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
      (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H'
        (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        obtain ⟨rE, hlive, hnb⟩ := hrE hr0
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hlive
            (hSt'.2.2.1 r rE hlive).2 hnb)
    exact hRep r H' m' hle.to_on hSt' hB' hm'
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, lit = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, lit = .strVal sbs ∧ tag = 1#32)) →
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
          lkCps lkNameMkStrExtSpec (cfg.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps lkExprMkConstExtSpec (cfg.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 hgeom hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · obtain ⟨H'_sub, hst, _, hm'⟩ := hRepFresh [] 0#64 (fun h => absurd rfl h) hFr0
        (fun _ => by simp) (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      exact hQ 0#64 H'_sub m1 hst hm' (fun h => absurd rfl h)
    · let bs := lkLitTypeBytes tag
      let strObj := lkFreshAsciiStrObj bs capS
      have hpayWf : strObj.pay.Wf strObj.hdr capS := by
        dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
        exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
      have hm2' : (MultiHeapInv cfg.rt regs1 (live.insert s capS) ⋆
          lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr s strObj.hdr ⋆ strObj.pay.atPtr s capS ⋆ R0) m2 := by
        dsimp only [strObj, LkHeapObj.atPtr] at hm2 ⊢; fperm hm2
      obtain ⟨hHs, hm2Ext⟩ := hIns s capS regs1 m2 strObj.hdr strObj.pay hgeom hsNe hsAl hsNs
        (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide) hnone hpayWf rfl hm2'
      have hFrS : LkFreshRcOk H_real (H_real.insert s strObj) [s] :=
        lkFreshRcOk_alloc (eo := strObj)
          (by simpa [strObj, lkFreshAsciiStrObj, LkObjPayload.children] using hFr0)
          hHs hsNe hsNs rfl (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide)
          (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      have hStrLive : LiveStrIn (H_real.insert s strObj) s bs :=
        ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
          Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
            by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
      have hFrS' : LkFreshRcOk H_real (H_real.insert s strObj) [1#64, s] :=
        lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrS
      refine lkFresh_nameMkStr_step hFr hFrS' (pre := .anonymous) rfl hStrLive hm2Ext
        fun nm H1 m3 hres1 => ?_; dsimp only
      rcases hres1 with ⟨rfl, hFr1, hm3⟩ | ⟨hnm0, _, hFr1, hNm1, hm3⟩
      · rw [ite_eq_left rfl]
        obtain ⟨H1_sub, hst, _, hm'⟩ := hRepFresh [] 0#64 (fun h => absurd rfl h) hFr1
          (fun _ => by simp) hm3
        exact hQ 0#64 H1_sub m3 hst hm' (fun h => absurd rfl h)
      · rw [ite_eq_right hnm0]
        have hFr1' : LkFreshRcOk H_real H1 [nm, 1#64] := by
          rcases lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, addrs, hnd, hdom, hrc⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
            (fun r hr => h9 r (by
              rcases List.mem_cons.mp hr with rfl | hr
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp hr with rfl | h
                · exact List.mem_cons_self
                · cases h)),
            addrs, hnd, hdom, fun q o hq h0 => ?_⟩
          simpa [List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            hrc q o hq h0
        refine lkFresh_exprMkConst_step hFr (lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr1) hFr1'
          hNm1 (us := []) rfl (fun _ h => nomatch h) hm3 fun ty H2 m4 hres2 => ?_
        rcases hres2 with ⟨rfl, hFr2, hm4⟩ | ⟨hty0, _, hFr2, hTy2, _, hm4⟩
        · obtain ⟨H2_sub, hst, _, hm'⟩ := hRepFresh [] 0#64 (fun h => absurd rfl h) hFr2
            (fun _ => by simp) hm4
          exact hQ 0#64 H2_sub m4 hst hm' (fun h => absurd rfl h)
        · have hTyNb : LkExprNatsBound (.const (.str .anonymous bs) []) :=
            ⟨trivial, fun _ h => nomatch h⟩
          obtain ⟨H2_sub, hst, hSub2, hm'⟩ := hRepFresh [ty] ty
            (fun _ => ⟨.const (.str .anonymous bs) [], hTy2, hTyNb⟩) hFr2 (fun p => by
              rw [ite_eq_right hty0]; unfold rcAdd1; by_cases hp : p = ty
              · subst hp; simp
              · simp [hp, Ne.symm hp]) hm4
          exact hQ ty H2_sub m4 hst hm' fun _ =>
            ⟨.const (.str .anonymous bs) [], liveExprIn_of_strictSub_p3a hSub2
              (TwoZoneReach.root (by rw [ite_eq_right hty0]; exact rcAdd1_self_pos _ ty)) hTy2⟩
  dsimp only [lkObjTagSpec]
  cases lit with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    have htag0 : hdr.tag.setWidth 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
    exact ⟨hdr, _, by fperm hmC, mkPost _ (Or.inl ⟨n, rfl, htag0⟩)⟩
  | strVal sbs =>
    rcases hl with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    have htag1 : hdr.tag.setWidth 32 = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
    exact ⟨hdr, _, by fperm hmC, mkPost _ (Or.inr ⟨sbs, rfl, htag1⟩)⟩

/-- Part 3a (`litEq_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_litEq_ok {cfg Ψ H R A F d k a lA b lB m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (ha : LiveLitIn H a lA) (hb : LiveLitIn H b lB)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lit_eq" [i64, i64, i64] [i32] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.litEq_has
  dsimp only [lkLitEqSpec]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; exact hQ 1#32 m hm
  · rw [ite_eq_right hab]
    have hwf := msReach_to_heapWf hm
    have hmpzB := msReach_to_mpzBound hm
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, _, hpayWf, hmMH, hmR, _⟩ :=
      msReach_split_multiHeap_sub hm
    have hObjsM : (lkHeapObjsMem H addrs ⋆ (F0 ⋆ MultiHeapInv cfg.rt regs live)) m := by
      have h1 := sep_mono_r (fun _ h => h ▸ hmR) hmMH; fperm h1
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM ha
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM hb
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwf hpayWf hmpzB hObjsM
    cases lA <;> cases lB
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      dsimp only [lkNatBeqSpec]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      exact ⟨n1, n2, Rnp, hRnp, by by_cases hne : n1 = n2 <;> simp [hne, hQ _ m hm]⟩
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 m hm
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 m hm
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; exact hQ 1#32 m hm
      · rw [ite_eq_right hsp]; exact ⟨s1, s2, hs1, hs2, hQ _ m hm⟩

/-- Part 3a (`mkDontCare_ok`) over `SfTcMemSafeInvAtMemReach`. -/
theorem msReach_mkDontCare_ok {cfg Ψ H R A F d k m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReach cfg Ψ H R A F d k m)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReach cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_mk_dont_care" [i64] [i64] (cfg.rt, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkDontCare
  refine msReach_algLe_add1 hm fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  refine lkAlgLe_tc_mk_dont_care hFr hSt hmTZ fun r H' m' hle _ hSt' hm' hres => ?_
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).1
          (hSt'.2.2.1 r _ (hres hr0).1).2 lkDontCareExpr_natsBound_p3a)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    ⟨_, liveExprIn_of_strictSub_p3a hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) (hres hr0).1⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 SfMemSafeAccelReachErrZeroOk
#assert_std3 SfTcMemSafeInvAtMemReachClosed
#assert_std3 sfTcMemSafeInvAtMemReachClosed_of_plain
#assert_std3 msReach_accelDispatch_plain_ok
#assert_std3 msReach_accelDispatch_ok
#assert_std3 msReach_hasLooseBvars_ok
#assert_std3 msReach_hasFvar_ok
#assert_std3 msReach_binderInfo_ok
#assert_std3 msReach_exprEqv_compiled_ok
#assert_std3 msReach_getAppFn_ok
#assert_std3 msReach_getAppNumArgs_ok
#assert_std3 msReach_normZero_ok
#assert_std3 msReach_levelEquiv_ok
#assert_std3 msReach_levelListEquiv_ok
#assert_std3 msReach_checkLevel_ok
#assert_std3 msReach_levelMkSucc_ok
#assert_std3 msReach_levelMkIMax_ok
#assert_std3 msReach_exprMkSort_ok
#assert_std3 msReach_exprMkApp_ok
#assert_std3 msReach_exprMkConst_ok
#assert_std3 msReach_exprMkBVar_ok
#assert_std3 msReach_exprMkLam_ok
#assert_std3 msReach_exprMkProj_ok
#assert_std3 msReach_litMkNat_ok
#assert_std3 msReach_exprMkLit_ok
#assert_std3 msReach_litType_ok
#assert_std3 msReach_litEq_ok
#assert_std3 msReach_mkDontCare_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
