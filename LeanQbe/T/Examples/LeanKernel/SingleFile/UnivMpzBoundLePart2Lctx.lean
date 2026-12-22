/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 2 Fresh-Decl LocalCtx Ops
(`SingleFile/UnivMpzBoundLePart2Lctx`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) reachable-MPZ discharge of
`lk_lctx_mk_cdecl_fresh` and `lk_lctx_mk_ldecl_fresh` over `SfTcMemSafeInvAtMemReach cfg Ψ`
directly inside closed zero-mock `sfMpzBoundLeCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Lctx

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprNumObjFields)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
  hiding rcAddList rcAddList_nil rcAddList_cons
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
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
    throwError "SingleFile.UnivMpzBoundLePart2Lctx leaked arch imports: {arch.toList}"
end

/-! ## 1. Reachable-MPZ LocalCtx & NameGen Private Helpers -/

private theorem lkCtorObj_csSzWf_l {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {cap : Nat} (hsz : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcap : lkCtorAlignedSize objs.length sc.length < 65536) :
    LkObjCsSzWf (LkHeapObj.mk (lkMkCtorHdr tag objs.length sc.length) cap (.ctor objs sc)) :=
  lkObjCsSzWf_mkCtor hcap hsz

private theorem lkHeapMpzBoundWfOnReach_add_scalar_l {H : LkHeapMap} {R : BitVec 64 → Nat}
    {sc : BitVec 64} (hwf : LkHeapWf H) (hSc : isTaggedScalar sc = true)
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp R)) :
    LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R sc)) := by
  refine ⟨hB.1, fun p o a s' d ls c hr hp hpay => hB.2 p o a s' d ls c ?_ hp hpay⟩
  have aux : ∀ q, HeapReach H (rcSupp (rcAdd1 R sc)) q → (∃ oq, H q = some oq) →
      HeapReach H (rcSupp R) q := by
    intro q hrq
    induction hrq with
    | root hrt =>
      rename_i q0
      intro hsome
      by_cases hq : q0 = sc
      · rw [hq] at hsome; rcases hsome with ⟨oq, hoq⟩
        have hns := (hwf sc oq hoq).2; rw [hSc] at hns; cases hns
      · exact TwoZoneReach.root (by
          unfold rcSupp rcAdd1 at hrt; rw [ite_eq_right hq] at hrt
          unfold rcSupp; omega)
    | @step x y _ hed ih =>
      intro _
      have hx : ∃ ox, H x = some ox := by
        rcases hed with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _⟩ | ⟨_, hp0, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨ox, _, hox, _, _⟩ | ⟨_, _, _, hp0, _⟩⟩, _⟩
        · exact ⟨ox, hox⟩
        · cases hp0
        · exact ⟨ox, hox⟩
        · cases hp0
      exact TwoZoneReach.step (ih hx) hed
  exact aux p hr ⟨o, hp⟩

private theorem lkAlgLe_incAtN_one_l {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {decl : BitVec 64} (hLe : LkAlgHeapInvLe M H R) (hdecl : LkLiveObjAtH H decl) :
    LkAlgHeapInvLe M (H.incAtN decl 1) (rcAdd1 R decl) := by
  rcases hLe with ⟨hwf0, hnd0, hmd0, hmpz0, hmpzLe0, hcs0, ⟨addrs0, hacc0⟩, hLive0⟩
  have hleInc := lkHeapLe_of_incAtN H decl 1
  have hincF : ∀ ox : LkHeapObj,
      (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧ (lkIncRcN ox.hdr 1).other = ox.hdr.other ∧
      (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := fun ox => by
    refine ⟨?_, ?_, ?_⟩ <;>
      (unfold lkIncRcN; split; rfl; split; (split <;> rfl); split; rfl; split <;> rfl)
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hleBack : (H.incAtN decl 1) ⊆_heap H := fun q o' _ hq => by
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
  have hmdI : ∀ q e, LiveExprIn (H.incAtN decl 1) q e →
      lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := fun q e he =>
    hmd0 q e (liveExprIn_mono_on hleBack (fun _ _ _ _ => trivial) trivial he)
  have hmpzI : LkHeapMpzWf (H.incAtN decl 1) := fun q o' a s d ls c hq hpay =>
    let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpz0 q o0 a s d ls c ho0 (hpe ▸ hpay)
  have hmpzLeI : LkHeapMpzBoundLe (H.incAtN decl 1) := fun q o' a s d ls c hq hpay =>
    let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq
    hmpzLe0 q o0 a s d ls c ho0 (hpe ▸ hpay)
  have hcsI : ∀ q o', (H.incAtN decl 1) q = some o' → LkObjCsSzWf o' := fun q o' hq => by
    unfold LkHeapMap.incAtN at hq; cases hd0 : H decl with
    | none => rw [hd0] at hq; exact hcs0 q o' hq
    | some od =>
      rw [hd0] at hq; by_cases hqd : q = decl
      · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; intro objs sc hpay
        rw [(hincF od).2.2]; exact hcs0 q od hd0 objs sc hpay
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact hcs0 q o' hq
  exact ⟨hwfI, hndI, hmdI, hmpzI, hmpzLeI, hcsI, ⟨addrs0, lkRcAcc_inc hacc0 decl⟩,
    fun q hq => by
      by_cases hqd : q = decl
      · subst hqd; exact hup q hdecl
      · exact hup q (hLive0 q (by
          simp only [rcSupp, rcAdd1] at hq ⊢; rw [ite_eq_right hqd] at hq; omega))⟩

private theorem ctor_atPtr_2_u64_l (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  rfl

private abbrev msLocRcNoNg (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat) :
    BitVec 64 → Nat :=
  fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit dyn.head p + diagRc dyn p

private theorem liveNameIn_of_strictSub_l {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {nm : LkName} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (hnm : LiveNameIn H_real p nm) : LiveNameIn H p nm :=
  liveNameIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr hnm

private theorem liveExprIn_of_strictSub_l {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {e : LkExpr} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (he : LiveExprIn H_real p e) : LiveExprIn H p e :=
  liveExprIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr he

private theorem liveLctxEntry_of_strictSub_l {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {fid : LkName} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (he : LiveLctxEntryMemSafe H_real p fid) :
    LiveLctxEntryMemSafe H p fid :=
  liveLctxEntryMemSafe_mono_on
    (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr he

private theorem lkTwoZoneExt_payWf_l {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  rcases sep_pure_l.mp hm with ⟨_, hm'⟩
  obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm' :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  exact fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.2.2.1

private theorem msReach_liveFootprint_l {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    LiveFootprint H (HeapReach H (rcSupp (rcFull cfg.R_env R))) := by
  rcases hm with ⟨_, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, _, _, _, _, _, _, _, _, _, hSub,
    _, _, _, _, _, hnd, _, _, _, _, _, hLive, _⟩
  refine ⟨heapClosed_reach H _, fun q hq => ?_⟩
  have hrR : HeapReach H_real
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) q :=
    heapReach_mono_root (fun x hx => by unfold rcSupp at hx ⊢; dsimp only; omega) q
      (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) q hq)
  have hliveR : LkLiveObjAtH H_real q :=
    (liveFootprint_reach hnd hLive).2 q hrR
  rcases hliveR with h0 | hsc | ⟨oq, hoq⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨oq, hSub.2.2.2 q oq hrR hoq⟩)

private theorem msReach_msStep_trans_l {cfg rawBase extInv H1 H2 H3 R A F d k m1}
    (hm1 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H1 R A F d k m1)
    (h12 : MsStep cfg.R_env R H1 H2) (h23 : MsStep cfg.R_env R H2 H3) :
    MsStep cfg.R_env R H1 H3 := by
  have hfp := msReach_liveFootprint_l hm1
  exact h12.trans (h23.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ h12
    (fun _ h => TwoZoneReach.root h)))

private theorem msReach_live_full_l {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
  (msReach_liveFootprint_l hm).2 q (TwoZoneReach.root hq)

private theorem msReach_repack_lctx_ng {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H' H_real H_real' R R' A F d' k mF mExt mEnv m'}
    {dyn dyn' : SfTcDyn} {cs : SfTcCaches} {R_pin R_ext : BitVec 64 → Nat} {A_ext : AllocMap}
    {ngPfx' ngIdx' : BitVec 64} {pfxNm' : LkName} {nodes' : List (BitVec 64)}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none)
    (hdisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H_real)
    (hLive0 : ∀ p,
      rcSupp (fun q => (msLocRcNoNg dyn cs R_pin q + R_ext q) + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H_real p)
    (hcs0 : SfMemSafeCachesWf H_real R_pin cs) (hfl : dyn'.fl.toNat ≤ k)
    (herr0 : dyn'.err = 0#32 → dyn'.d1 = 0#64 ∧ dyn'.d2 = 0#64 ∧ dyn'.dn = 0#64)
    (hlen' : nodes'.length = d') (hch' : LiveLctxChainMemSafe H_real' nodes' dyn'.head)
    (hlp0 : dyn'.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn'.lpP lps ∧
      (dyn'.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn'.lpP)))
    (hng' : LiveNameIn H_real' ngPfx' pfxNm') (hngIdx' : ngIdx'.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn
      (HeapReach H_real
        (rcSupp (fun q => (msLocRcNoNg dyn cs R_pin q + R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real')
    (hLe' : LkAlgHeapInvLe cfg.M H_real'
      (fun p => (msLocRc dyn' cs R_pin ngPfx' p + R_ext p) + rcFull cfg.R_env R' p))
    (hSub' : LkHeapStrictSub H' H_real'
      (rcSupp (fun p => (msLocRc dyn' cs R_pin ngPfx' p + R_ext p) + rcFull cfg.R_env R' p)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn' ngPfx' ngIdx' ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m') :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R' A F d' k m' := by
  have hleCS : LkHeapLeOn
      (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [msLocRcNoNg] at hq ⊢; omega)
  have hLiveCS : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q →
      LkLiveObjAtH H_real q := fun q hq =>
    hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [msLocRcNoNg] at hq ⊢; omega)
  have hcs' : SfMemSafeCachesWf H_real' R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd0 hLiveCS hleCS hcs0
  have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
  have hleExt : LkHeapLeOn (HeapReach H_real (rcSupp R_ext)) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
    hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
  have hfpEnv : LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
    liveFootprint_reach hnd0 hLiveEnv
  have hlp' : dyn'.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real' dyn'.lpP lps ∧
      (dyn'.lpP = 1#64 ∨ HeapReach H_real' (rcSupp cfg.R_env) dyn'.lpP)) := by
    rcases hlp0 with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      cases lps with
      | nil => exact hlps
      | cons _ _ =>
        rcases hlps with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv hfpEnv.1 hR hlps,
        Or.inr (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hdLive : ∀ x, (∀ q, rcUnitOpt x q ≤ diagRc dyn' q) → LkLiveObjAtH H_real' x :=
    fun x hleX => by
      by_cases hx0 : x = 0#64
      · exact Or.inl hx0
      · exact hLe'.2.2.2.2.2.2.2 x (by
          unfold rcSupp; dsimp only [msLocRc]; have hx1 := hleX x
          unfold rcUnitOpt rcUnit at hx1; rw [ite_eq_right hx0, ite_eq_left rfl] at hx1; omega)
  exact ⟨mF, mExt, mEnv, H_real', dyn', cs, R_pin, R_ext, A_ext, ngPfx', ngIdx', pfxNm', nodes',
    hmF, hAF, hFr, extMono hleExt hmExt, lkEnvLiveMemVerCov_mono_on hnd0 hLiveEnv hleEnv hmEnv,
    hRaw, hSub', hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hLe'.1, hLe'.2.1, hLe'.2.2.1, hLe'.2.2.2.1, hLe'.2.2.2.2.1, hLe'.2.2.2.2.2.1,
    hLe'.2.2.2.2.2.2.1, hLe'.2.2.2.2.2.2.2, hcs', hfl, herr0,
    hdLive dyn'.d1 (fun q => by unfold diagRc; omega),
    hdLive dyn'.d2 (fun q => by unfold diagRc; omega),
    hdLive dyn'.dn (fun q => by unfold diagRc; omega),
    hlen', hch', hlp', hng', hngIdx', hm'⟩

private theorem msReach_ngenNext_spec {cfg rawBase extInv H R A F d k m} {Q : Post [i64]}
    {X : XPost}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ fidp H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'
        (if fidp = 0#64 then R else rcAdd1 R fidp) A F d k m' →
      (fidp ≠ 0#64 → ∃ fid, LiveNameIn H' fidp fid) → Q (fidp, ()) m') :
    lkNgenNextExtSpec (cfg.rt, cfg.st + 24#64, ()) m Q X := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot := fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot) :=
    lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hpayWf0 := lkTwoZoneExt_payWf_l hmem
  have hngLive : LkLiveObjAtH H_real ngPfx := hLive ngPfx (by
    unfold rcSupp; dsimp only [R_tot, msLocRc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hngSub : LkLiveObjAtH H ngPfx := by
    rcases hngLive with h0 | hsc | ⟨o, ho⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 ngPfx o (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_tot, msLocRc]; unfold rcUnit
        rw [ite_eq_left rfl]; omega)) ho⟩)
  dsimp only [lkNgenNextExtSpec]
  refine ⟨ngPfx, ngIdx, _, by unfold msTcFixedMem at hmem; fperm hmem, ?_⟩
  by_cases hmax : ngIdx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax]
    refine lkAlgLe_inc hLe0 hngLive hmem fun m1 hle1 hSt1 hm1 => ?_
    have hB1 : LkHeapMpzBoundWfOnReach (H_real.incAtN ngPfx 1) (rcSupp (rcAdd1 R_tot ngPfx)) := by
      have hBi := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe hngSub
      refine ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c ?_ hp hpay⟩
      refine heapReach_mono_root (fun q hq => ?_) p hr
      by_cases hqn : q = ngPfx
      · exact Or.inr hqn
      · left; unfold rcSupp rcAdd1 at hq; simp only [hqn, ↓reduceIte] at hq
        unfold rcSupp; omega
    have hng1 : LiveNameIn (H_real.incAtN ngPfx 1) ngPfx pfxNm :=
      liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hng
    refine lkAlgLe_name_mk_num_box hExtFr hSt1 hB1 hng1 (by decide) hm1
      fun np H2 m2 hle2 hSt2 hB2 hm2 hnp => ?_
    have hle02 := hle1.to_on.trans (hle2.anti (fun _ h => heapReach_of_heapLe_l hle1 h))
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0]; rw [ite_eq_left hnp0] at hSt2 hB2
      let H2_sub := lkHeapReachPart H2 (rcSupp R_tot)
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst02 : MsStep cfg.R_env R H H2_sub :=
        lkHeapStrictSub_msStep hSub hle02
          (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot]; omega)
      exact hQ 0#64 H2_sub m2 hst02
        (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
          hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle02 hSt2 hSub2 hm2)
        (fun h => absurd rfl h)
    · rw [ite_eq_right hnp0]; rw [ite_eq_right hnp0] at hSt2 hB2
      obtain ⟨_, hNpNm⟩ := hnp hnp0
      have hnpLive : LkLiveObjAtH H2 np := hSt2.2.2.2.2.2.2.2 np (rcAdd1_self_pos _ np)
      have hSub2Tmp := lkHeapReachPart_strictSub hB2
      have hpayWf2 := lkTwoZoneExt_payWf_l hm2
      have hnpSub2 : LkLiveObjAtH (lkHeapReachPart H2 (rcSupp (rcAdd1 R_tot np))) np := by
        rcases hnpLive with h0 | hsc | ⟨o, ho⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨o,
            hSub2Tmp.2.2.2 np o (TwoZoneReach.root (rcAdd1_self_pos _ np)) ho⟩)
      refine lkAlgLe_inc hSt2 hnpLive hm2 fun m3 hle3 hSt3 hm3 => ?_
      have hB3 : LkHeapMpzBoundWfOnReach (H2.incAtN np 1)
          (rcSupp (rcAdd1 (rcAdd1 R_tot np) np)) := by
        have hBi := lkHeapMpzBoundWfOnReach_of_incAtN hSub2Tmp hSt2.1 hpayWf2 hSt2.2.2.2.2.1 hnpSub2
        refine ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c ?_ hp hpay⟩
        refine heapReach_mono_root (fun q hq => ?_) p hr
        by_cases hqn : q = np
        · exact Or.inr hqn
        · left; unfold rcSupp rcAdd1 at hq ⊢; simp only [hqn, ↓reduceIte] at hq; omega
      have hNp3 : LiveNameIn (H2.incAtN np 1) np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
        liveNameIn_mono_on hle3.to_on (fun _ _ _ _ => trivial) trivial hNpNm
      refine lkAlgLe_name_mk_num_box hExtFr hSt3 hB3 hNp3 (by decide) hm3
        fun r H4 m4 hle4 hSt4 hB4 hm4 hr => ?_
      have hfp0 : LiveFootprint H_real (HeapReach H_real (rcSupp R_tot)) :=
        liveFootprint_reach hnd hLive
      have hle04 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H4 :=
        hle02.trans ((hle3.to_on.trans (hle4.anti (fun q hq =>
          heapReach_mono_root (fun x hx => by
            unfold rcSupp at hx ⊢; unfold rcAdd1; omega) q
            (heapReach_of_heapLe_l hle3 hq)))).anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hle02
            (fun _ h => TwoZoneReach.root h)))
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hSt4 hB4
        have hpayWf4 := lkTwoZoneExt_payWf_l hm4
        refine lkAlgLe_dec hExtFr hSt4 hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
        have hB5 : LkHeapMpzBoundWfOnReach H5 (rcSupp R_tot) :=
          lkHeapMpzBoundWfOnReach_of_subPay hSt4.1 hpayWf4 hB4 hSt5.2.2.2.2.1 hsub5
            (fun q hq => by unfold rcSupp at hq ⊢; unfold rcAdd1; omega)
        have hle05 := hle04.trans (hle5.anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hle04
          (fun _ h => TwoZoneReach.root h)))
        let H5_sub := lkHeapReachPart H5 (rcSupp R_tot)
        have hSub5 := lkHeapReachPart_strictSub hB5
        have hst05 : MsStep cfg.R_env R H H5_sub :=
          lkHeapStrictSub_msStep hSub hle05
            (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot]; omega)
        exact hQ 0#64 H5_sub m5 hst05
          (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
            hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle05 hSt5 hSub5 hm5)
          (fun h => absurd rfl h)
      · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hSt4 hB4
        obtain ⟨hle34, hrNm⟩ := hr hr0
        have hEqSwap :
            rcAdd1 (rcAdd1 R_tot np) r =
            rcAdd1
              (fun p => (msLocRc dyn cs R_pin np p + R_ext p) +
                rcFull cfg.R_env (rcAdd1 R r) p) ngPfx := by
          funext p
          by_cases h1 : p = np <;> by_cases h2 : p = r <;> by_cases h3 : p = ngPfx <;>
            simp [R_tot, msLocRc, rcAdd1, rcFull, rcUnit, h1, h2, h3] <;> omega
        have hpayWf4 := lkTwoZoneExt_payWf_l hm4
        refine lkAlgLe_dec hExtFr (hEqSwap ▸ hSt4) hm4 fun _ H5 m5 hle5 hsub5 hSt5 hm5 => ?_
        have hB4' : LkHeapMpzBoundWfOnReach H4
            (rcSupp (rcAdd1
              (fun p => (msLocRc dyn cs R_pin np p + R_ext p) +
                rcFull cfg.R_env (rcAdd1 R r) p) ngPfx)) := by
          rw [← hEqSwap]; exact hB4
        have hB5 : LkHeapMpzBoundWfOnReach H5
            (rcSupp (fun p => (msLocRc dyn cs R_pin np p + R_ext p) +
              rcFull cfg.R_env (rcAdd1 R r) p)) :=
          lkHeapMpzBoundWfOnReach_of_subPay hSt4.1 hpayWf4 hB4' hSt5.2.2.2.2.1 hsub5
            (fun q hq => Nat.lt_of_lt_of_le hq
              (rc_le_add1
                (fun p => (msLocRc dyn cs R_pin np p + R_ext p) +
                  rcFull cfg.R_env (rcAdd1 R r) p) ngPfx q))
        have hLiveNoNg :
            ∀ q, rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) +
              rcFull cfg.R_env R p) q →
            LkLiveObjAtH H_real q := fun q hq =>
          hLive q (by simp only [rcSupp, msLocRcNoNg, msLocRc] at hq ⊢; omega)
        have hle04NoNg : LkHeapLeOn
            (HeapReach H_real (rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) +
              rcFull cfg.R_env R p)))
            H_real H4 :=
          hle04.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, R_tot, msLocRc, msLocRcNoNg] at hq ⊢; omega)
        have hfpNoNg := liveFootprint_reach hnd hLiveNoNg
        have hle05NoNg : LkHeapLeOn
            (HeapReach H_real (rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) +
              rcFull cfg.R_env R p)))
            H_real H5 :=
          hle04NoNg.trans (hle5.anti (fun q hq => heapReach_mono_root (fun x hx => by
            simp only [rcSupp, msLocRc, msLocRcNoNg, rcFull, rcAdd1] at hx ⊢; omega) q
            (heapReach_of_heapLeOn ⟨hfpNoNg.2, hfpNoNg.1⟩ hle04NoNg
              (fun _ h => TwoZoneReach.root h) q hq)))
        have hSubNoNg : LkHeapStrictSub H H_real
            (rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) + rcFull cfg.R_env R p)) :=
          ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hrp hp => hSub.2.2.2 p o
            (heapReach_mono_root (fun x hx => by
              simp only [rcSupp, msLocRc, msLocRcNoNg] at hx ⊢; omega) p hrp) hp⟩
        let R_tot5 :=
          fun p => (msLocRc dyn cs R_pin np p + R_ext p) + rcFull cfg.R_env (rcAdd1 R r) p
        let H5_sub := lkHeapReachPart H5 (rcSupp R_tot5)
        have hSub5 := lkHeapReachPart_strictSub hB5
        have hms05 : MsStep cfg.R_env R H H5_sub :=
          lkHeapStrictSub_msStep hSubNoNg hle05NoNg (fun q hq => by
            simp only [rcSupp, R_tot5, msLocRc, rcFull, rcAdd1] at hq ⊢; omega)
        have hch5 : LiveLctxChainMemSafe H5 nodes dyn.head :=
          liveLctxChainMemSafe_mono_on hle05NoNg (heapClosed_reach H_real _)
            (TwoZoneReach.root (by simp only [rcSupp, msLocRcNoNg, rcUnit, ↓reduceIte]; omega)) hch
        have hnp4 : LiveNameIn H4 np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
          liveNameIn_mono_on hle34.to_on (fun _ _ _ _ => trivial) trivial hNp3
        have hnp5 : LiveNameIn H5 np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
          liveNameIn_mono_on hle5 (heapClosed_reach H4 _)
            (TwoZoneReach.root (by simp only [rcSupp, msLocRc, rcUnit, ↓reduceIte]; omega)) hnp4
        have hr5 : LiveNameIn H5 r (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          liveNameIn_mono_on hle5 (heapClosed_reach H4 _)
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hrNm
        have hr5_sub : LiveNameIn H5_sub r
            (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          liveNameIn_of_strictSub_l hSub5
            (TwoZoneReach.root (by
              simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hr5
        refine ⟨ngPfx, ngIdx, _, by unfold msTcFixedMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
        have hm6' : (LkTwoZoneExtInv cfg.rt H5 LkPersistMap.empty (allocMapUnion A_base A) ⋆
            (msTcFixedMem cfg dyn np 1#64 ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m6 := by
          unfold msTcFixedMem; fperm hm6
        exact hQ r H5_sub m6 hms05
          (by rw [ite_eq_right hr0]
              exact msReach_repack_lctx_ng extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC
                hdisjEC hdisjBA hnd hLiveNoNg hcsWf hfl herr0 hlen
                hch5 hlp hnp5 (by decide) hle05NoNg hSt5 hSub5 hm6')
          (fun _ => ⟨_, hr5_sub⟩)
  · rw [ite_eq_right hmax]
    refine lkAlgLe_inc hLe0 hngLive hmem fun m1 hle1 hSt1 hm1 => ?_
    have hB1 : LkHeapMpzBoundWfOnReach (H_real.incAtN ngPfx 1) (rcSupp (rcAdd1 R_tot ngPfx)) := by
      have hBi := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe hngSub
      refine ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c ?_ hp hpay⟩
      refine heapReach_mono_root (fun q hq => ?_) p hr
      by_cases hqn : q = ngPfx
      · exact Or.inr hqn
      · left; unfold rcSupp rcAdd1 at hq; simp only [hqn, ↓reduceIte] at hq
        unfold rcSupp; omega
    have hng1 : LiveNameIn (H_real.incAtN ngPfx 1) ngPfx pfxNm :=
      liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hng
    refine lkAlgLe_name_mk_num_box hExtFr hSt1 hB1 hng1 (by omega) hm1
      fun r H2 m2 hle2 hSt2 hB2 hm2 hr => ?_
    have hle02 := hle1.to_on.trans (hle2.anti (fun _ h => heapReach_of_heapLe_l hle1 h))
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hSt2 hB2
      let H2_sub := lkHeapReachPart H2 (rcSupp R_tot)
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst02 : MsStep cfg.R_env R H H2_sub :=
        lkHeapStrictSub_msStep hSub hle02
          (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot]; omega)
      exact hQ 0#64 H2_sub m2 hst02
        (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
          hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle02 hSt2 hSub2 hm2)
        (fun h => absurd rfl h)
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hSt2 hB2
      obtain ⟨_, hrNm⟩ := hr hr0
      refine ⟨ngPfx, ngIdx, _, by unfold msTcFixedMem at hm2; fperm hm2, fun m3 hm3 => ?_⟩
      have hidxLt : (ngIdx + 1#64).toNat ≤ 0xFFFFFFFF := by
        have hne : ngIdx.toNat ≠ 0xFFFFFFFF := fun h => hmax (BitVec.eq_of_toNat_eq h)
        have : (ngIdx + 1#64).toNat = (ngIdx.toNat + 1) % 2 ^ 64 := by
          rw [BitVec.toNat_add]; rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      have hch2 := liveLctxChainMemSafe_mono_on hle02 (heapClosed_reach H_real _)
        (TwoZoneReach.root (by simp only [rcSupp, R_tot, msLocRc, rcUnit, ↓reduceIte]; omega)) hch
      have hng2 := liveNameIn_mono_on hle02 (heapClosed_reach H_real _)
        (TwoZoneReach.root (by simp only [rcSupp, R_tot, msLocRc, rcUnit, ↓reduceIte]; omega)) hng
      have hm3' : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn ngPfx (ngIdx + 1#64) ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
          m3 := by
        unfold msTcFixedMem; fperm hm3
      have hLiveNoNg :
          ∀ q, rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) + rcFull cfg.R_env R p) q →
          LkLiveObjAtH H_real q := fun q hq =>
        hLive q (by simp only [rcSupp, msLocRc, msLocRcNoNg] at hq ⊢; omega)
      have hle02NoNg : LkHeapLeOn
          (HeapReach H_real (rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) +
            rcFull cfg.R_env R p)))
          H_real H2 :=
        hle02.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_tot, msLocRc, msLocRcNoNg] at hq ⊢; omega)
      have hEqR := ms_rcAdd1_eq (fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p) cfg.R_env R r
      let R_tot2 := fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R r) p
      have hB2' : LkHeapMpzBoundWfOnReach H2 (rcSupp R_tot2) := by
        dsimp only [R_tot2]; rw [hEqR]; exact hB2
      let H2_sub := lkHeapReachPart H2 (rcSupp R_tot2)
      have hSub2 := lkHeapReachPart_strictSub hB2'
      have hst02 : MsStep cfg.R_env R H H2_sub :=
        lkHeapStrictSub_msStep hSub hle02 (fun q hq => by
          simp only [rcSupp, R_tot2, rcFull, rcAdd1] at hq ⊢; omega)
      have hr2_sub : LiveNameIn H2_sub r (.num pfxNm ngIdx.toNat) :=
        liveNameIn_of_strictSub_l hSub2
          (TwoZoneReach.root (by simp only [rcSupp, R_tot2, rcFull, rcAdd1, ↓reduceIte]; omega))
          hrNm
      exact hQ r H2_sub m3 hst02
        (by rw [ite_eq_right hr0]
            exact msReach_repack_lctx_ng extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC
              hdisjEC hdisjBA hnd hLiveNoNg hcsWf hfl herr0 hlen
              hch2 hlp hng2 hidxLt hle02NoNg (by rw [hEqR]; exact hSt2) hSub2 hm3')
        (fun _ => ⟨_, hr2_sub⟩)

private theorem msReach_lctxPushNode_step {cfg rawBase extInv H R A F d k}
    {idxNum fidp decl : BitVec 64} {fid : LkName} {m : Mem 64} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H (rcAdd1 R decl) A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hfid : LiveNameIn H fidp fid) (hent : LiveLctxEntryMemSafe H decl fid)
    (hQ : ∀ res H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if res = 0#64 then R else rcAdd1 R res)
        A F (if res = 0#64 then d else d + 1) k m' → Q (res, ()) m') :
    lkAllocCtorRegionSpec (cfg.rt, 0#32, 2#32, 8#32, ()) m
      (fun (node, ()) m1 =>
        if node = 0#64 then
          lkDecExtCoreSpec (cfg.rt, decl, ()) m1 (fun _ m2 => Q (0#64, ()) m2)
            (fun _ _ _ _ => False)
        else
          lkNameHashSpec (fidp, ()) m1
            (fun (h, ()) m2 =>
              lkIncSpec (decl, ()) m2
                (fun () m3 =>
                  lkCtorSetSpec (node, 0#32, decl, ()) m3
                    (fun () m4 =>
                      ∃ (head4 : BitVec 64) (R4 : Mem 64 → Prop),
                        (cell64 (cfg.tc + 8#64) head4 ⋆ R4) m4 ∧
                        lkCtorSetSpec (node, 1#32, head4, ()) m4
                          (fun () m5 =>
                            lkCtorSetU64Spec (node, 16#32, h, ()) m5
                              (fun () m6 =>
                                ∃ (h6 i6 p6 : BitVec 64) (R6 : Mem 64 → Prop),
                                  (lkLocalCtxMem (cfg.tc + 8#64) h6 i6 p6 ⋆ R6) m6 ∧
                                  ∀ m7, (lkLocalCtxMem (cfg.tc + 8#64) node
                                      (idxNum + 1#64) p6 ⋆ R6) m7 → Q (decl, ()) m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot :=
    fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAdd1 R decl) p
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot) :=
    lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hExtFr := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hpayWf0 := lkTwoZoneExt_payWf_l hmem
  have hfidR : LiveNameIn H_real fidp fid :=
    liveNameIn_mono_on (lkHeapStrictSub_le hSub).to_on (fun _ _ _ _ => trivial) trivial hfid
  have hentR : LiveLctxEntryMemSafe H_real decl fid :=
    liveLctxEntryMemSafe_mono_on (lkHeapStrictSub_le hSub).to_on (fun _ _ _ _ => trivial) trivial
      hent
  dsimp only [lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmMH, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmem
  refine ⟨regs, live, rm, R0, hmMH, fun node m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hn0, hal, hns, h32, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hLiveSub : ∀ q, rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env R p) q →
        LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by simp only [rcSupp, msLocRc, rcFull, rcAdd1] at hq ⊢; omega)
    have hEqD := ms_rcAdd1_eq (fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p) cfg.R_env R decl
    have hLe0D : LkAlgHeapInvLe cfg.M H_real
        (rcAdd1 (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env R p) decl) := by
      rw [← hEqD]; exact hLe0
    have hB0D : LkHeapMpzBoundWfOnReach H_real
        (rcSupp (rcAdd1 (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env R p) decl)) := by
      rw [← hEqD]; exact hB0
    refine lkAlgLe_dec hExtFr hLe0D hm1' fun _ H2 m2 hle2 hsub2 hSt2 hm2 => ?_
    have hB2 : LkHeapMpzBoundWfOnReach H2
        (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) :=
      lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf0 hB0D hSt2.2.2.2.2.1 hsub2
        (fun q hq => by unfold rcSupp at hq ⊢; unfold rcAdd1; omega)
    have hSubOut : LkHeapStrictSub H H_real
        (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
        (heapReach_mono_root (fun x hx => by
          simp only [rcSupp, rcFull, rcAdd1] at hx ⊢; omega) p hr) hp⟩
    let H2_sub := lkHeapReachPart H2
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
    have hSub2 := lkHeapReachPart_strictSub hB2
    have hst02 : MsStep cfg.R_env R H H2_sub :=
      lkHeapStrictSub_msStep hSubOut hle2 (fun q hq => by unfold rcSupp at hq ⊢; dsimp only; omega)
    exact hQ 0#64 H2_sub m2 hst02
      (msReachEx_repack_le extMono hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA
        hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng hngIdx hle2 hSt2 hSub2 hm2)
  · rw [ite_eq_right hn0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h32' : 32 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl, show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil, sep_emp,
      show node + 8#64 + 8 = node + 16#64 by rw [BitVec.add_assoc]; rfl,
      show 8 + 2 * 8 = 24 from rfl] at hm1
    have hregSp : region (node + 24#64) (cap - 24) =
        (region (node + 24#64) 8 ⋆ region (node + 32#64) (cap - 32)) := by
      have hsp := region_split_at (p := node + 24#64) (a := 8) (b := cap - 24)
        (by omega) (by omega)
      rw [show node + 24#64 + BitVec.ofNat 64 8 = node + 32#64 by rw [BitVec.add_assoc]; rfl] at hsp
      exact hsp
    rw [show node + BitVec.ofNat 64 24 = node + 24#64 from rfl, hregSp] at hm1
    obtain ⟨mW, mRestW, huW, hdW, hmW, hmRestW⟩ := sep_iff.mp
      (by fperm hm1 : (region (node + 24#64) 8 ⋆ _) m1)
    obtain ⟨ws, hwsLen, hws⟩ := region_to_array64 1 (by decide) hmW
    rcases ws with _ | ⟨w2, _ | _⟩ <;> simp at hwsLen
    simp only [array64, sep_emp] at hws
    have hm1W : (MultiHeapInv cfg.rt regs' (live.insert node cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 0 2 8) ⋆
        cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ region (node + 32#64) (cap - 32) ⋆ R0) m1 := by
      have h0 := sep_iff.mpr ⟨mW, mRestW, huW, hdW, hws, hmRestW⟩; fperm h0
    let eoTmp : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 w2).length) cap
        (.ctor [1#64, 1#64] (scalarToBytes i64 w2))
    have hszLe : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCap : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoTmpWf, _, heoTmpRc, heoTmpTag, heoTmpOth⟩ :=
      lkCtorObj_wf_cs_lctx 0 [1#64, 1#64]
      (scalarToBytes i64 w2) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcapLt hcsCap
    have hmTmpPay : (MultiHeapInv cfg.rt regs' (live.insert node cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m1 := by
      dsimp only [eoTmp]; rw [ctor_atPtr_2_u64_l,
        show [1#64, 1#64].length = 2 from rfl,
        show (scalarToBytes i64 w2).length = 8 by rw [scalarToBytes_length]; rfl]
      fperm hm1W
    obtain ⟨hfr, hm1Ext⟩ := hIns node cap regs' m1 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hmTmpPay
    let H1 : LkHeapMap := H_real.insert node eoTmp
    have hch1 : ∀ c ∈ [1#64, 1#64], LkLiveObjAtH H_real c := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    have hMd1 : ∀ e, LiveExprIn H1 node e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e :=
      fun e he =>
        (not_liveExprIn_of_other_ne (H := H1) (eo := eoTmp) (by simp [H1, LkHeapMap.insert])
          (fun e' ht => by
            dsimp only [eoTmp] at ht ⊢; rw [heoTmpTag] at ht; rw [heoTmpOth]
            cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
          e he).elim
    have hSt0Sc : LkAlgHeapInvLe cfg.M H_real (rcAddList R_tot [1#64, 1#64]) := by
      have hEq : rcAddList R_tot [1#64, 1#64] = rcAdd1 (rcAdd1 R_tot 1#64) 1#64 := rfl
      rw [hEq]
      exact lkAlgLe_add_scalar (Or.inr (by decide)) (lkAlgLe_add_scalar (Or.inr (by decide)) hLe0)
    obtain ⟨hle01, hSt1⟩ := lkAlgLe_insert_fresh_steal hSt0Sc hn0 hns hfr rfl rfl
      (fun _ _ _ _ _ h => by cases h) (lkCtorObj_csSzWf_l hszLe hcsCap) hch1 hMd1
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1Ext hSt1.2.2.2.2.2.1
    have hfid1 : LiveNameIn H1 fidp fid := liveNameIn_mono_on hle01.to_on (fun _ _ _ _ => trivial)
      trivial hfidR
    have hHash1 := liveNameIn_hashAt_l hinv1 hfid1
    have hHashWrap : ∀ {K : Post [i64]}, K (fid.hash, ()) m1 →
        lkNameHashSpec (fidp, ()) m1 K (fun _ _ _ _ => False) := by
      intro K hK; dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hHash1
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hHash1 ⊢; exact hHash1 ▸ hK
      · rw [ite_eq_right hsc] at hHash1 ⊢
        obtain ⟨Rf, hRf⟩ := hHash1; exact ⟨fid.hash, Rf, hRf, hK⟩
    refine hHashWrap ?_
    have hdeclLive1 : LkLiveObjAtH H1 decl := hSt1.2.2.2.2.2.2.2 decl (by
      unfold rcSupp rcAdd1; dsimp only [R_tot]; unfold rcFull rcAdd1; simp only [↓reduceIte]; omega)
    refine lkAlgLe_inc hSt1 hdeclLive1 hm1Ext fun m3 _ _ hm3 => ?_
    let H2 : LkHeapMap := H1.incAtN decl 1
    have hdeclLive0 : LkLiveObjAtH H_real decl := hLive decl (by
      unfold rcSupp rcFull rcAdd1; simp only [↓reduceIte]; omega)
    have hndN : node ≠ decl := fun heq => by
      subst heq
      rcases hdeclLive0 with rfl | hscD | ⟨od, hod⟩
      · exact hn0 rfl
      · exact absurd hscD (by rw [hns]; decide)
      · rw [hfr] at hod; cases hod
    have hH2node : H2 node = some eoTmp := by
      dsimp only [H2, LkHeapMap.incAtN]
      cases hdd : H1 decl with
      | none => simp [H1, LkHeapMap.insert]
      | some od => simp [LkHeapMap.insert, hndN, H1]
    have hheadLive0 : LkLiveObjAtH H_real dyn.head := hLive dyn.head (by
      unfold rcSupp msLocRc rcUnit; simp only [↓reduceIte]; omega)
    rcases sep_pure_l.mp hm3 with ⟨_, hm3'⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3' :
      (LkZoneCoreInv cfg.rt H2 [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
       (LkPersistMem LkPersistMap.empty ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m3)
    have hnodeMem : node ∈ w.addrs := (w.domH node).mp ⟨eoTmp, hH2node⟩
    obtain ⟨hObjsSp⟩ : Nonempty (lkHeapObjsMem H2 w.addrs =
        (eoTmp.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node))) :=
      ⟨lkHeapObjsMem_split_mem H2 w.nd hnodeMem hH2node⟩
    let RwBase : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ region (node + 32#64) (cap - 32) ⋆
      MultiHeapInv cfg.rt w.regs w.live ⋆ lkRtMetaMem cfg.rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
    have hm3Node : (cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ RwBase) m3 := by
      dsimp only [LkZoneCoreData.mem] at hmW; rw [hObjsSp] at hmW
      dsimp only [LkHeapObj.atPtr, eoTmp] at hmW; rw [ctor_atPtr_2_u64_l] at hmW
      dsimp only [RwBase, eoTmp]; fperm hmW
    have hnO0 : node + 8#64 + ((0#32).setWidth 64 <<< 3) = node + 8#64 := by simp
    have hnO1 : node + 8#64 + ((1#32).setWidth 64 <<< 3) = node + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have hnO2 : node + 8#64 + (16#32).setWidth 64 = node + 24#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO0]; fperm hm3Node, fun m4 hm4 => ?_⟩
    rw [hnO0] at hm4
    obtain ⟨R4, hm4Ctx⟩ : ∃ R4, (cell64 (cfg.tc + 8#64) dyn.head ⋆ R4) m4 := by
      dsimp only [RwBase] at hm4; unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hm4
      exact ⟨_, by fperm hm4⟩
    refine ⟨dyn.head, R4, hm4Ctx, 1#64,
      cell64 (node + 8#64) decl ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO1]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [hnO1] at hm5
    refine ⟨w2, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆ RwBase,
      by rw [hnO2]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [hnO2] at hm6
    let Rlctx : Mem 64 → Prop :=
      cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆
      cell64 (node + 24#64) fid.hash ⋆ LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆
      region (node + 32#64) (cap - 32) ⋆ MultiHeapInv cfg.rt w.regs w.live ⋆
      lkRtMetaMem cfg.rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      cell64 cfg.tc cfg.st ⋆ cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
      cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
      cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
      cell64 (cfg.tc + 64#64) dyn.fl ⋆
      lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF
    have hm6Lctx : (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rlctx) m6 := by
      dsimp only [RwBase, Rlctx] at hm6 ⊢; unfold msTcFixedMem lkTypeCheckerMem at hm6; fperm hm6
    refine ⟨dyn.head, dyn.numIdx, cfg.pool, Rlctx, hm6Lctx, fun m7 hm7 => ?_⟩
    let eoFin : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [decl, dyn.head].length (scalarToBytes i64 fid.hash).length) cap
        (.ctor [decl, dyn.head] (scalarToBytes i64 fid.hash))
    let H3 : LkHeapMap := H2.insert node eoFin
    have hszFin : lkCtorAlignedSize [decl, dyn.head].length
        (scalarToBytes i64 fid.hash).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCapFin : lkCtorAlignedSize [decl, dyn.head].length
        (scalarToBytes i64 fid.hash).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoFinWf, _, heoFinRc, heoFinTag, heoFinOth⟩ := lkCtorObj_wf_cs_lctx 0
      [decl, dyn.head] (scalarToBytes i64 fid.hash) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcapLt hcsCapFin
    have hH3eq : H3 = (H_real.incAtN decl 1).insert node eoFin := by
      funext q; dsimp only [H3, H2, H1, LkHeapMap.incAtN]
      by_cases hqn : q = node
      · subst hqn; simp [LkHeapMap.insert]
      · cases hdd : H_real decl with
        | none =>
          have h1d : (H_real.insert node eoTmp) decl = none := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; simp [LkHeapMap.insert, hqn]
        | some od =>
          have h1d : (H_real.insert node eoTmp) decl = some od := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; by_cases hqd : q = decl
          · subst hqd; simp [LkHeapMap.insert, hqn]
          · simp [LkHeapMap.insert, hqn, hqd]
    have hfrInc : (H_real.incAtN decl 1) node = none := by
      dsimp only [LkHeapMap.incAtN]; cases hdd : H_real decl with
      | none => exact hfr
      | some od => simp [LkHeapMap.insert, hndN, hfr]
    have hleInc := lkHeapLe_of_incAtN H_real decl 1
    have hleFin := hleInc.trans (lkHeapLe_of_alloc (obj := eoFin) hfrInc)
    have hle03 : H_real ⊆_heap H3 := hH3eq.symm ▸ hleFin
    let dyn' : SfTcDyn := { dyn with head := node, numIdx := idxNum + 1#64 }
    have hObjsFin : lkHeapObjsMem H3 w.addrs =
        (eoFin.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) := by
      rw [lkHeapObjsMem_split_mem H3 w.nd hnodeMem
        (by simp only [H3, LkHeapMap.insert, ↓reduceIte]; rfl)]
      congr 1; exact lkHeapObjsMem_congr (w.addrs.erase node) (fun q hq => by
        have hqn : q ≠ node := fun h => by subst h; exact List.Nodup.not_mem_erase w.nd hq
        simp [H3, LkHeapMap.insert, hqn])
    have hwObjWf' : ∀ p o, (H3 p = some o ∨ LkHeapMap.empty p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
        w.live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ w.live mpD = some lcap) := by
      intro p o hp; rcases hp with hp | hp
      · by_cases hpn : p = node
        · subst hpn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          have hprev := w.objWf p eoTmp (Or.inl hH2node)
          exact ⟨hn0, hns, hal, heoFinRc, hprev.2.2.2.2.1, heoFinWf, fun _ _ h => by cases h⟩
        · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte] at hp
          exact w.objWf p o (Or.inl hp)
      · cases hp
    have hwDom' : ∀ p, (∃ o, H3 p = some o) ↔ p ∈ w.addrs := fun p => by
      by_cases hpn : p = node
      · subst hpn
        exact ⟨fun _ => hnodeMem, fun _ => ⟨eoFin, by simp only [H3, LkHeapMap.insert, ↓reduceIte]⟩⟩
      · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte]; exact w.domH p
    have hwLiveDom' : ∀ p, (∃ c, w.live p = some c) ↔
        (p ∈ w.addrs ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < w.rm.delCap ∧ p = w.rm.delStack) ∨
         (∃ c, allocMapUnion A_base A p = some c) ∨
         ∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap)) := fun p => by
      rw [w.liveDom p]
      have hmpzEq : (∃ q o lcap, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
            o.pay.mpzBuf? = some (p, lcap)) ↔
          (∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
            o.pay.mpzBuf? = some (p, lcap)) := by
        constructor <;> rintro ⟨q, o, lcap, hq | hq, hmp⟩
        · by_cases hqn : q = node
          · subst hqn; rw [hH2node] at hq; cases hq; cases hmp
          · exact ⟨q, o, lcap, Or.inl (by simp [H3, LkHeapMap.insert, hqn, hq]), hmp⟩
        · cases hq
        · by_cases hqn : q = node
          · subst hqn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; cases hmp
          · simp only [H3, LkHeapMap.insert, hqn, ↓reduceIte] at hq
            exact ⟨q, o, lcap, Or.inl hq, hmp⟩
        · cases hq
      simp only [hmpzEq]
    let w' : LkZoneCoreData cfg.rt H3 [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 :=
      { regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
        dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
        disjHQ := fun _ => Or.inr rfl, domH := hwDom', domQ := w.domQ,
        delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
        liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos,
        extra := w.extra, objWf := hwObjWf', liveDom := hwLiveDom' }
    have hhdrEq : eoTmp.hdr = eoFin.hdr := by
      dsimp only [eoTmp, eoFin]
      rw [show [1#64, 1#64].length = 2 from rfl, show [decl, dyn.head].length = 2 from rfl,
        scalarToBytes_length, scalarToBytes_length]
    have hm7Node : (LkZoneCoreData.mem w' ⋆
        (LkPersistMem LkPersistMap.empty ⋆
          (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))) m7 := by
      dsimp only [LkZoneCoreData.mem, w']; rw [hObjsFin]
      dsimp only [LkHeapObj.atPtr, eoFin]; rw [ctor_atPtr_2_u64_l]
      dsimp only [Rlctx] at hm7; rw [hhdrEq] at hm7; dsimp only [eoFin] at hm7
      unfold msTcFixedMem lkTypeCheckerMem; fperm hm7
    have hm7TZ : (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m7 :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by
        have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆
          (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) hm7Node
        fperm hcore⟩
    -- Build `LkAlgHeapInvLe` + `LkHeapMpzBoundWfOnReach` on `H3`!
    let R_pre := fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn p +
      R_ext p + rcFull cfg.R_env (rcAdd1 R decl) p
    have hEqPre : rcAddList R_pre [decl, dyn.head] = rcAdd1 R_tot decl := by
      funext p; by_cases h1 : p = decl <;> by_cases h2 : p = dyn.head <;>
        simp [R_pre, R_tot, rcAddList, rcAdd1, msLocRc, rcUnit, h1, h2] <;> omega
    have hStInc : LkAlgHeapInvLe cfg.M (H_real.incAtN decl 1) (rcAddList R_pre [decl, dyn.head]) :=
      hEqPre ▸ lkAlgLe_incAtN_one_l hLe0 hdeclLive0
    have hchFin : ∀ c ∈ [decl, dyn.head], LkLiveObjAtH (H_real.incAtN decl 1) c := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      have hup : ∀ q, LkLiveObjAtH H_real q → LkLiveObjAtH (H_real.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      rcases hc with h1 | h2
      · rw [h1]; exact hup decl hdeclLive0
      · rw [h2]; exact hup dyn.head hheadLive0
    have hMdFin : ∀ e, LiveExprIn ((H_real.incAtN decl 1).insert node eoFin) node e →
        lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e := fun e he =>
      (not_liveExprIn_of_other_ne (H := (H_real.incAtN decl 1).insert node eoFin) (eo := eoFin)
        (by simp [LkHeapMap.insert]) (fun e' ht => by
          dsimp only [eoFin] at ht ⊢; rw [heoFinTag] at ht; rw [heoFinOth]
          cases e' <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
        e he).elim
    obtain ⟨_, hSt3'⟩ := lkAlgLe_insert_fresh_steal hStInc hn0 hns hfrInc rfl rfl
      (fun _ _ _ _ _ h => by cases h) (lkCtorObj_csSzWf_l hszFin hcsCapFin) hchFin hMdFin
    have hdeclSub : LkLiveObjAtH H decl := by
      rcases hdeclLive0 with h0 | hsc | ⟨o, ho⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 decl o (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_tot]; unfold rcFull rcAdd1
          simp only [↓reduceIte]; omega)) ho⟩)
    have hBInc : LkHeapMpzBoundWfOnReach (H_real.incAtN decl 1)
        (rcSupp (rcAddList R_pre [decl, dyn.head])) := by
      rw [hEqPre]
      have hBi := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe hdeclSub
      refine ⟨hBi.1, fun p o a s d ls c hr hp hpay => hBi.2 p o a s d ls c ?_ hp hpay⟩
      refine heapReach_mono_root (fun q hq => ?_) p hr
      by_cases hqd : q = decl
      · exact Or.inr hqd
      · left; unfold rcSupp rcAdd1 at hq; simp only [hqd, ↓reduceIte] at hq
        unfold rcSupp; omega
    have hB3' := lkHeapMpzBoundWfOnReach_insert_nonMpz hBInc (p := node) (eo := eoFin)
      rfl (fun _ _ _ _ _ h => by cases h)
    have hEqR3 : rcAdd1 R_pre node = fun p =>
        (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAdd1 R decl) p := by
      funext p; by_cases h1 : p = node <;>
        simp [R_pre, rcAdd1, msLocRc, dyn', diagRc, rcUnit, h1] <;> omega
    have hStFin : LkAlgHeapInvLe cfg.M H3
        (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env (rcAdd1 R decl) p) :=
      hH3eq.symm ▸ (hEqR3 ▸ hSt3')
    have hBFin : LkHeapMpzBoundWfOnReach H3
        (rcSupp (fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env (rcAdd1 R decl) p)) :=
      hH3eq.symm ▸ (hEqR3 ▸ hB3')
    let R_tot3 := fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env (rcAdd1 R decl) p
    let H3_sub := lkHeapReachPart H3 (rcSupp R_tot3)
    have hSub3 := lkHeapReachPart_strictSub hBFin
    have hSubOut : LkHeapStrictSub H H_real
        (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr hp => hSub.2.2.2 p o
        (heapReach_mono_root (fun x hx => by
          simp only [rcSupp, rcFull, rcAdd1] at hx ⊢; omega) p hr) hp⟩
    have hst03 : MsStep cfg.R_env R H H3_sub :=
      lkHeapStrictSub_msStep hSubOut hle03.to_on (fun q hq => by
        simp only [rcSupp, R_tot3, rcFull, rcAdd1] at hq ⊢; omega)
    have hnotMem : node ∉ nodes := fun hm => by
      obtain ⟨o, ho⟩ := liveLctxChainMemSafe_mem_heap hch node hm
      rw [hfr] at ho; cases ho
    have hch3 : LiveLctxChainMemSafe H3 (node :: nodes) node :=
      LiveLctxChainMemSafe.cons hnotMem
        ⟨hn0, hns, Or.inl ⟨eoFin, by simp [H3, LkHeapMap.insert], heoFinTag, heoFinOth, rfl⟩⟩
        (liveLctxEntryMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hentR)
        (liveLctxChainMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hch)
    have hng3 : LiveNameIn H3 ngPfx pfxNm :=
      liveNameIn_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hng
    have hLiveNoNg :
        ∀ q, rcSupp (fun p => (msLocRcNoNg dyn cs R_pin p + R_ext p) + rcFull cfg.R_env R p) q →
        LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by simp only [rcSupp, msLocRc, msLocRcNoNg, rcFull, rcAdd1] at hq ⊢; omega)
    have hdecl0 : decl ≠ 0#64 := by
      rcases hentR with ⟨_, _, _, _, _, _, _, _, hc, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ <;>
        exact hc.1
    exact hQ decl H3_sub m7 hst03
      (by rw [ite_eq_right hdecl0, ite_eq_right hdecl0]
          exact msReach_repack_lctx_ng extMono (dyn := dyn) (dyn' := dyn') hmF hAF hFr hmExt hmEnv
            hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveNoNg hcsWf hfl herr0
            (by simp [List.length_cons, hlen]) hch3 hlp hng3 hngIdx hle03.to_on
            hStFin hSub3 hm7TZ)

public section

/-- Part 2 (`lctxMkCdeclFresh_ok`): real compiled `lk_lctx_mk_cdecl_fresh` directly over
`SfTcMemSafeInvAtMemReachEx cfg rawBase extInv` inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_lctxMkCdeclFresh_ok {cfg rawBase extInv Ψ H R A F d k unP un tyP tyE bi m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hun : LiveNameIn H unP un) (hRun : RcReachMs cfg.R_env R H unP)
    (hty : LiveExprIn H tyP tyE) (hRty : RcReachMs cfg.R_env R H tyP)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F
        (if r = 0#64 then d else d + 1) k m' →
      (r ≠ 0#64 → ∃ fid, LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, unP, tyP, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algLctx Ψ).1
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  by_cases hng0 : cfg.st + 24#64 = 0#64
  · rw [ite_eq_left (Or.inr hng0)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl, ite_eq_left rfl]; exact hm)
      (fun h => absurd rfl h)
  · rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hng0)]
    have hun0 : unP ≠ 0#64 := by
      cases un with
      | anonymous => rw [hun]; decide
      | str _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
    have hty0 : tyP ≠ 0#64 := liveExprIn_ne_zero hty
    refine msReach_ngenNext_spec hm (fun hle h => extMono hle h) (fun h => extFramed h)
      fun fidp H1 m1 hst01 hm1 hfid1 => ?_
    by_cases hf0 : fidp = 0#64
    · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm1
      exact hQ 0#64 H1 m1 hst01 hm1 (fun h => absurd rfl h)
    · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm1
      obtain ⟨fid, hfid⟩ := hfid1 hf0
      have hfidLive : LkLiveObjAtH H1 fidp :=
        msReach_live_full_l hm1 fidp (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      refine msReach_lk_inc_spec hm1 (fun hle h => extMono hle h) hfidLive
        fun H2 m2 hext12 hm2 => ?_
      have hst02 := msReach_msStep_trans_l hm hst01 (msStep_of_heapExt hext12)
      have hfid2 : LiveNameIn H2 fidp fid :=
        liveNameIn_mono_on hext12.1.to_on (fun _ _ _ _ => trivial) trivial hfid
      refine msReach_algLe_consume (R_out := rcAdd1 R fidp) (fun p => rc_le_add1 _ fidp p) hm2
        (fun hle h => extMono hle h) (fun h => extFramed h)
        fun H_real2 ext2 R_loc2 F_rest2 hSub2 hFr2 hSt2 hm2TZ hRep2 => ?_
      have hEq2 := ms_rcAdd1_eq R_loc2 cfg.R_env (rcAdd1 R fidp) fidp
      have hB2 := lkHeapStrictSub_to_mpzOnReach hSub2 hSt2.2.2.2.2.1
      have hfid2R : LiveNameIn H_real2 fidp fid :=
        liveNameIn_mono_on (lkHeapStrictSub_le hSub2).to_on (fun _ _ _ _ => trivial) trivial hfid2
      refine lkAlgLe_expr_mk_fvar hFr2 (hEq2 ▸ hSt2) (hEq2 ▸ hB2)
        hfid2R hm2TZ fun fv H_real3 m3 hle23 hSt3 hB3 hm3 hfv3 => ?_
      obtain ⟨H3, hst23, hSub3, hm3Mem⟩ := hRep2 fv H_real3 m3 hle23 hSt3 hB3 hm3
      have hst03 := msReach_msStep_trans_l hm hst02 (hst23.anti (heapReach_mono_root
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
      by_cases hfv0 : fv = 0#64
      · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hm3Mem
        refine msReach_lk_dec_spec hm3Mem (fun hle h => extMono hle h) (fun h => extFramed h)
          fun _ H4 m4 hst34 hm4 => ?_
        exact hQ 0#64 H4 m4 (msReach_msStep_trans_l hm hst03 hst34) hm4 (fun h => absurd rfl h)
      · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hm3Mem
        rw [ite_eq_right hfv0] at hSub3
        obtain ⟨_, hFv3R⟩ := hfv3 hfv0
        have hFv3 : LiveExprIn H3 fv (.fvar fid) :=
          liveExprIn_of_strictSub_l hSub3
            (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hFv3R
        dsimp only [lkLctxMkCdeclExtSpec]
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                             · exact cfg.tc8Ne h
                             · exact hf0 h
                             · exact hun0 h
                             · exact hty0 h)]
        have hIdxM : ∃ idxNum R0, (cell64 (cfg.tc + 8#64 + 8#64) idxNum ⋆ R0) m3 := by
          rcases hm3Mem with ⟨_, _, _, _, dyn3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem3⟩
          unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem3
          exact ⟨dyn3.numIdx, _, by fperm hmem3⟩
        obtain ⟨idxNum, R0, hIdx3⟩ := hIdxM
        refine ⟨idxNum, R0, hIdx3, ?_⟩
        by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
        · rw [ite_eq_left hovf]
          refine msReach_lk_dec_spec hm3Mem (fun hle h => extMono hle h) (fun h => extFramed h)
            fun _ H4 m4 hst34 hm4 => ?_
          refine msReach_lk_dec_spec hm4 (fun hle h => extMono hle h) (fun h => extFramed h)
            fun _ H5 m5 hst45 hm5 => ?_
          have hst04 := msReach_msStep_trans_l hm hst03 (hst34.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
          exact hQ 0#64 H5 m5 (msReach_msStep_trans_l hm hst04 hst45) hm5 (fun h => absurd rfl h)
        · rw [ite_eq_right hovf]
          have hidxLt : idxNum.toNat < 2 ^ 63 := by
            have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
            change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < idxNum.toNat) at h
            have h1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
            omega
          have hcl0 : HeapClosed H (HeapReach H (rcSupp (rcFull cfg.R_env R))) :=
            heapClosed_reach H _
          have hun3 : LiveNameIn H3 unP un := liveNameIn_mono_on hst03 hcl0 hRun hun
          have hty3 : LiveExprIn H3 tyP tyE := liveExprIn_mono_on hst03 hcl0 hRty hty
          have hfid3 : LiveNameIn H3 fidp fid :=
            liveNameIn_mono_on hst23 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hfid2
          have hfid3L : LkLiveObjAtH H3 fidp :=
            msReach_live_full_l hm3Mem fidp
              (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          have hun3L : LkLiveObjAtH H3 unP := liveNameIn_liveObjAt_f hun3
          have hty3L : LkLiveObjAtH H3 tyP := liveExprIn_liveObjAtH hty3
          refine msReach_lk_inc_spec hm3Mem (fun hle h => extMono hle h) hfid3L
            fun H4 m4 hext34 hm4 => ?_
          have hun4L : LkLiveObjAtH H4 unP :=
            liveNameIn_liveObjAt_f
              (liveNameIn_mono_on hext34.1.to_on (fun _ _ _ _ => trivial) trivial hun3)
          refine msReach_lk_inc_spec hm4 (fun hle h => extMono hle h) hun4L
            fun H5 m5 hext45 hm5 => ?_
          have hext35 := LkHeapExt.trans hext34 hext45
          have hty5L : LkLiveObjAtH H5 tyP :=
            liveExprIn_liveObjAtH
              (liveExprIn_mono_on hext35.1.to_on (fun _ _ _ _ => trivial) trivial hty3)
          refine msReach_lk_inc_spec hm5 (fun hle h => extMono hle h) hty5L
            fun H6 m6 hext56 hm6 => ?_
          have hext36 := LkHeapExt.trans hext35 hext56
          have hst06 := msReach_msStep_trans_l hm hst03 (msStep_of_heapExt hext36)
          have hfid6 := liveNameIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hfid3
          have hun6 := liveNameIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hun3
          have hty6 := liveExprIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hty3
          let R_base := rcAdd1 (rcAdd1 R fidp) fv
          refine msReach_algLe_consume (R_out := R_base)
            (fun p => by unfold R_base rcAdd1; omega) hm6
            (fun hle h => extMono hle h) (fun h => extFramed h)
            fun H_real6 ext6 R_loc6 F_rest6 hSub6 hFr6 hSt6 hm6TZ hRep6 => ?_
          have hEq6 : rcAddList (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
              [lkBox idxNum, fidp, unP, tyP] =
              rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env
                (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) p) (lkBox idxNum) := by
            funext p; simp only [rcAddList, rcAdd1, rcFull]; omega
          have hSt6List := hEq6 ▸ lkAlgLe_add_scalar (Or.inr (lkBox_isTaggedScalar_l idxNum)) hSt6
          have hB6 := lkHeapStrictSub_to_mpzOnReach hSub6 hSt6.2.2.2.2.1
          have hB6List : LkHeapMpzBoundWfOnReach H_real6
              (rcSupp (rcAddList (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
                [lkBox idxNum, fidp, unP, tyP])) := by
            rw [hEq6]
            exact lkHeapMpzBoundWfOnReach_add_scalar_l hSt6.1 (lkBox_isTaggedScalar_l idxNum) hB6
          have hfid6R := liveNameIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hfid6
          have hun6R := liveNameIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hun6
          have hty6R := liveExprIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hty6
          refine lkAlgLe_ldecl_mk_cdecl hFr6 hSt6List hB6List hidxLt hfid6R hun6R hty6R hm6TZ
            fun decl H_real7 m7 hle67 hSt7 hB7 hm7 hdecl7 => ?_
          obtain ⟨H7, hst67, hSub7, hm7Mem⟩ := hRep6 decl H_real7 m7 hle67 hSt7 hB7 hm7
          have hst07 := msReach_msStep_trans_l hm hst06 (hst67.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
          by_cases hd0 : decl = 0#64
          · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm7Mem
            refine msReach_lk_dec_spec hm7Mem (fun hle h => extMono hle h) (fun h => extFramed h)
              fun _ H8 m8 hst78 hm8 => ?_
            refine msReach_lk_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
              fun _ H9 m9 hst89 hm9 => ?_
            have hst08 := msReach_msStep_trans_l hm hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
            exact hQ 0#64 H9 m9 (msReach_msStep_trans_l hm hst08 hst89) hm9 (fun h => absurd rfl h)
          · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm7Mem hSub7
            obtain ⟨_, hent7R⟩ := hdecl7 hd0
            have hent7 : LiveLctxEntryMemSafe H7 decl fid :=
              liveLctxEntry_of_strictSub_l hSub7
                (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hent7R
            have hfid7 : LiveNameIn H7 fidp fid :=
              liveNameIn_mono_on hst67 (heapClosed_reach H6 _)
                (TwoZoneReach.root
                  (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hfid6
            have hFv6 : LiveExprIn H6 fv (.fvar fid) :=
              liveExprIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hFv3
            have hFv7 : LiveExprIn H7 fv (.fvar fid) :=
              liveExprIn_mono_on hst67 (heapClosed_reach H6 _)
                (TwoZoneReach.root
                  (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv6
            refine msReach_lctxPushNode_step (idxNum := idxNum)
              (Q := fun (res, ()) m8 =>
                if res = 0#64 then
                  lkDecExtCoreSpec (cfg.rt, fv, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (0#64, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                else
                  lkDecExtCoreSpec (cfg.rt, res, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (fv, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
              hm7Mem (fun hle h => extMono hle h) (fun h => extFramed h) hfid7 hent7
              fun res H8 m8 hst78 hm8 => ?_
            dsimp only
            have hst08 := msReach_msStep_trans_l hm hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; rw [ite_eq_left hres0, ite_eq_left hres0] at hm8
              refine msReach_lk_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
                fun _ H9 m9 hst89 hm9 => ?_
              refine msReach_lk_dec_spec hm9 (fun hle h => extMono hle h) (fun h => extFramed h)
                fun _ H10 m10 hst910 hm10 => ?_
              have hst09 := msReach_msStep_trans_l hm hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ 0#64 H10 m10 (msReach_msStep_trans_l hm hst09 hst910) hm10
                (fun h => absurd rfl h)
            · rw [ite_eq_right hres0]; rw [ite_eq_right hres0, ite_eq_right hres0] at hm8
              have hFv8 : LiveExprIn H8 fv (.fvar fid) :=
                liveExprIn_mono_on hst78 (heapClosed_reach H7 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv7
              refine msReach_lk_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
                fun _ H9 m9 hst89 hm9 => ?_
              have hFv9 : LiveExprIn H9 fv (.fvar fid) :=
                liveExprIn_mono_on hst89 (heapClosed_reach H8 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv8
              have hSwap : R_base = rcAdd1 (rcAdd1 R fv) fidp := by
                funext p; unfold R_base rcAdd1; split <;> split <;> omega
              refine msReach_lk_dec_spec (extInv := extInv) (hSwap ▸ hm9)
                (fun hle h => extMono hle h) (fun h => extFramed h) fun _ H10 m10 hst910 hm10 => ?_
              have hFv10 : LiveExprIn H10 fv (.fvar fid) :=
                liveExprIn_mono_on hst910 (heapClosed_reach H9 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hFv9
              have hst09 := msReach_msStep_trans_l hm hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
              have hst010 := msReach_msStep_trans_l hm hst09 (hst910.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ fv H10 m10 hst010
                (by rw [ite_eq_right hfv0, ite_eq_right hfv0]; exact hm10)
                (fun _ => ⟨fid, hFv10⟩)

/-- Part 2 (`lctxMkLdeclFresh_ok`): real compiled `lk_lctx_mk_ldecl_fresh` directly over
`SfTcMemSafeInvAtMemReachEx cfg rawBase extInv` inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_lctxMkLdeclFresh_ok {cfg rawBase extInv Ψ H R A F d k unP un tyP tyE valP valE m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hun : LiveNameIn H unP un) (hRun : RcReachMs cfg.R_env R H unP)
    (hty : LiveExprIn H tyP tyE) (hRty : RcReachMs cfg.R_env R H tyP)
    (hval : LiveExprIn H valP valE) (hRval : RcReachMs cfg.R_env R H valP)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F
        (if r = 0#64 then d else d + 1) k m' →
      (r ≠ 0#64 → ∃ fid, LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, unP, tyP, valP, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algLctx Ψ).2.1
  dsimp only [lkLctxMkLdeclFreshExtSpec]
  by_cases hng0 : cfg.st + 24#64 = 0#64
  · rw [ite_eq_left (Or.inr hng0)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl, ite_eq_left rfl]; exact hm)
      (fun h => absurd rfl h)
  · rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hng0)]
    have hun0 : unP ≠ 0#64 := by
      cases un with
      | anonymous => rw [hun]; decide
      | str _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
    have hty0 : tyP ≠ 0#64 := liveExprIn_ne_zero hty
    have hval0 : valP ≠ 0#64 := liveExprIn_ne_zero hval
    refine msReach_ngenNext_spec hm (fun hle h => extMono hle h) (fun h => extFramed h)
      fun fidp H1 m1 hst01 hm1 hfid1 => ?_
    by_cases hf0 : fidp = 0#64
    · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm1
      exact hQ 0#64 H1 m1 hst01 hm1 (fun h => absurd rfl h)
    · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm1
      obtain ⟨fid, hfid⟩ := hfid1 hf0
      have hfidLive : LkLiveObjAtH H1 fidp :=
        msReach_live_full_l hm1 fidp (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      refine msReach_lk_inc_spec hm1 (fun hle h => extMono hle h) hfidLive
        fun H2 m2 hext12 hm2 => ?_
      have hst02 := msReach_msStep_trans_l hm hst01 (msStep_of_heapExt hext12)
      have hfid2 : LiveNameIn H2 fidp fid :=
        liveNameIn_mono_on hext12.1.to_on (fun _ _ _ _ => trivial) trivial hfid
      refine msReach_algLe_consume (R_out := rcAdd1 R fidp) (fun p => rc_le_add1 _ fidp p) hm2
        (fun hle h => extMono hle h) (fun h => extFramed h)
        fun H_real2 ext2 R_loc2 F_rest2 hSub2 hFr2 hSt2 hm2TZ hRep2 => ?_
      have hEq2 := ms_rcAdd1_eq R_loc2 cfg.R_env (rcAdd1 R fidp) fidp
      have hB2 := lkHeapStrictSub_to_mpzOnReach hSub2 hSt2.2.2.2.2.1
      have hfid2R : LiveNameIn H_real2 fidp fid :=
        liveNameIn_mono_on (lkHeapStrictSub_le hSub2).to_on (fun _ _ _ _ => trivial) trivial hfid2
      refine lkAlgLe_expr_mk_fvar hFr2 (hEq2 ▸ hSt2) (hEq2 ▸ hB2)
        hfid2R hm2TZ fun fv H_real3 m3 hle23 hSt3 hB3 hm3 hfv3 => ?_
      obtain ⟨H3, hst23, hSub3, hm3Mem⟩ := hRep2 fv H_real3 m3 hle23 hSt3 hB3 hm3
      have hst03 := msReach_msStep_trans_l hm hst02 (hst23.anti (heapReach_mono_root
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
      by_cases hfv0 : fv = 0#64
      · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hm3Mem
        refine msReach_lk_dec_spec hm3Mem (fun hle h => extMono hle h) (fun h => extFramed h)
          fun _ H4 m4 hst34 hm4 => ?_
        exact hQ 0#64 H4 m4 (msReach_msStep_trans_l hm hst03 hst34) hm4 (fun h => absurd rfl h)
      · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hm3Mem hSub3
        obtain ⟨_, hFv3R⟩ := hfv3 hfv0
        have hFv3 : LiveExprIn H3 fv (.fvar fid) :=
          liveExprIn_of_strictSub_l hSub3
            (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hFv3R
        dsimp only [lkLctxMkLdeclExtSpec]
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h | h
                             · exact cfg.tc8Ne h
                             · exact hf0 h
                             · exact hun0 h
                             · exact hty0 h
                             · exact hval0 h)]
        have hIdxM : ∃ idxNum R0, (cell64 (cfg.tc + 8#64 + 8#64) idxNum ⋆ R0) m3 := by
          rcases hm3Mem with ⟨_, _, _, _, dyn3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem3⟩
          unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem3
          exact ⟨dyn3.numIdx, _, by fperm hmem3⟩
        obtain ⟨idxNum, R0, hIdx3⟩ := hIdxM
        refine ⟨idxNum, R0, hIdx3, ?_⟩
        by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
        · rw [ite_eq_left hovf]
          refine msReach_lk_dec_spec hm3Mem (fun hle h => extMono hle h) (fun h => extFramed h)
            fun _ H4 m4 hst34 hm4 => ?_
          refine msReach_lk_dec_spec hm4 (fun hle h => extMono hle h) (fun h => extFramed h)
            fun _ H5 m5 hst45 hm5 => ?_
          have hst04 := msReach_msStep_trans_l hm hst03 (hst34.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
          exact hQ 0#64 H5 m5 (msReach_msStep_trans_l hm hst04 hst45) hm5 (fun h => absurd rfl h)
        · rw [ite_eq_right hovf]
          have hidxLt : idxNum.toNat < 2 ^ 63 := by
            have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
            change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < idxNum.toNat) at h
            have h1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
            omega
          have hcl0 : HeapClosed H (HeapReach H (rcSupp (rcFull cfg.R_env R))) :=
            heapClosed_reach H _
          have hun3 : LiveNameIn H3 unP un := liveNameIn_mono_on hst03 hcl0 hRun hun
          have hty3 : LiveExprIn H3 tyP tyE := liveExprIn_mono_on hst03 hcl0 hRty hty
          have hval3 : LiveExprIn H3 valP valE := liveExprIn_mono_on hst03 hcl0 hRval hval
          have hfid3 : LiveNameIn H3 fidp fid :=
            liveNameIn_mono_on hst23 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hfid2
          have hfid3L : LkLiveObjAtH H3 fidp :=
            msReach_live_full_l hm3Mem fidp
              (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          refine msReach_lk_inc_spec hm3Mem (fun hle h => extMono hle h) hfid3L
            fun H4 m4 hext34 hm4 => ?_
          have hun4L : LkLiveObjAtH H4 unP :=
            liveNameIn_liveObjAt_f
              (liveNameIn_mono_on hext34.1.to_on (fun _ _ _ _ => trivial) trivial hun3)
          refine msReach_lk_inc_spec hm4 (fun hle h => extMono hle h) hun4L
            fun H5 m5 hext45 hm5 => ?_
          have hext35 := LkHeapExt.trans hext34 hext45
          have hty5L : LkLiveObjAtH H5 tyP :=
            liveExprIn_liveObjAtH
              (liveExprIn_mono_on hext35.1.to_on (fun _ _ _ _ => trivial) trivial hty3)
          refine msReach_lk_inc_spec hm5 (fun hle h => extMono hle h) hty5L
            fun H6 m6 hext56 hm6 => ?_
          have hext36 := LkHeapExt.trans hext35 hext56
          have hval6L : LkLiveObjAtH H6 valP :=
            liveExprIn_liveObjAtH
              (liveExprIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hval3)
          refine msReach_lk_inc_spec hm6 (fun hle h => extMono hle h) hval6L
            fun H6b m6b hext66b hm6b => ?_
          have hext36b := LkHeapExt.trans hext36 hext66b
          have hst06b := msReach_msStep_trans_l hm hst03 (msStep_of_heapExt hext36b)
          have hfid6 := liveNameIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hfid3
          have hun6 := liveNameIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hun3
          have hty6 := liveExprIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hty3
          have hval6 := liveExprIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hval3
          let R_base := rcAdd1 (rcAdd1 R fidp) fv
          refine msReach_algLe_consume (R_out := R_base)
            (fun p => by unfold R_base rcAdd1; omega) hm6b
            (fun hle h => extMono hle h) (fun h => extFramed h)
            fun H_real6 ext6 R_loc6 F_rest6 hSub6 hFr6 hSt6 hm6TZ hRep6 => ?_
          have hEq6 : rcAddList (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
              [lkBox idxNum, fidp, unP, tyP, valP] =
              rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env
                (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) valP) p) (lkBox idxNum) := by
            funext p; simp only [rcAddList, rcAdd1, rcFull]; omega
          have hSt6List := hEq6 ▸ lkAlgLe_add_scalar (Or.inr (lkBox_isTaggedScalar_l idxNum)) hSt6
          have hB6 := lkHeapStrictSub_to_mpzOnReach hSub6 hSt6.2.2.2.2.1
          have hB6List : LkHeapMpzBoundWfOnReach H_real6
              (rcSupp (rcAddList (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
                [lkBox idxNum, fidp, unP, tyP, valP])) := by
            rw [hEq6]
            exact lkHeapMpzBoundWfOnReach_add_scalar_l hSt6.1 (lkBox_isTaggedScalar_l idxNum) hB6
          have hfid6R := liveNameIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hfid6
          have hun6R := liveNameIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hun6
          have hty6R := liveExprIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hty6
          have hval6R := liveExprIn_mono_on (lkHeapStrictSub_le hSub6).to_on
            (fun _ _ _ _ => trivial) trivial hval6
          refine lkAlgLe_ldecl_mk_ldecl hFr6 hSt6List hB6List hidxLt hfid6R hun6R hty6R hval6R hm6TZ
            fun decl H_real7 m7 hle67 hSt7 hB7 hm7 hdecl7 => ?_
          obtain ⟨H7, hst67, hSub7, hm7Mem⟩ := hRep6 decl H_real7 m7 hle67 hSt7 hB7 hm7
          have hst07 := msReach_msStep_trans_l hm hst06b (hst67.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
          by_cases hd0 : decl = 0#64
          · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm7Mem
            refine msReach_lk_dec_spec hm7Mem (fun hle h => extMono hle h) (fun h => extFramed h)
              fun _ H8 m8 hst78 hm8 => ?_
            refine msReach_lk_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
              fun _ H9 m9 hst89 hm9 => ?_
            have hst08 := msReach_msStep_trans_l hm hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
            exact hQ 0#64 H9 m9 (msReach_msStep_trans_l hm hst08 hst89) hm9 (fun h => absurd rfl h)
          · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm7Mem hSub7
            obtain ⟨_, hent7R⟩ := hdecl7 hd0
            have hent7 : LiveLctxEntryMemSafe H7 decl fid :=
              liveLctxEntry_of_strictSub_l hSub7
                (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hent7R
            have hfid7 : LiveNameIn H7 fidp fid :=
              liveNameIn_mono_on hst67 (heapClosed_reach H6b _)
                (TwoZoneReach.root
                  (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hfid6
            have hFv6 : LiveExprIn H6b fv (.fvar fid) :=
              liveExprIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hFv3
            have hFv7 : LiveExprIn H7 fv (.fvar fid) :=
              liveExprIn_mono_on hst67 (heapClosed_reach H6b _)
                (TwoZoneReach.root
                  (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv6
            refine msReach_lctxPushNode_step (idxNum := idxNum)
              (Q := fun (res, ()) m8 =>
                if res = 0#64 then
                  lkDecExtCoreSpec (cfg.rt, fv, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (0#64, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                else
                  lkDecExtCoreSpec (cfg.rt, res, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (fv, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
              hm7Mem (fun hle h => extMono hle h) (fun h => extFramed h) hfid7 hent7
              fun res H8 m8 hst78 hm8 => ?_
            dsimp only
            have hst08 := msReach_msStep_trans_l hm hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; rw [ite_eq_left hres0, ite_eq_left hres0] at hm8
              refine msReach_lk_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
                fun _ H9 m9 hst89 hm9 => ?_
              refine msReach_lk_dec_spec hm9 (fun hle h => extMono hle h) (fun h => extFramed h)
                fun _ H10 m10 hst910 hm10 => ?_
              have hst09 := msReach_msStep_trans_l hm hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ 0#64 H10 m10 (msReach_msStep_trans_l hm hst09 hst910) hm10
                (fun h => absurd rfl h)
            · rw [ite_eq_right hres0]; rw [ite_eq_right hres0, ite_eq_right hres0] at hm8
              have hFv8 : LiveExprIn H8 fv (.fvar fid) :=
                liveExprIn_mono_on hst78 (heapClosed_reach H7 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv7
              refine msReach_lk_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
                fun _ H9 m9 hst89 hm9 => ?_
              have hFv9 : LiveExprIn H9 fv (.fvar fid) :=
                liveExprIn_mono_on hst89 (heapClosed_reach H8 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv8
              have hSwap : R_base = rcAdd1 (rcAdd1 R fv) fidp := by
                funext p; unfold R_base rcAdd1; split <;> split <;> omega
              refine msReach_lk_dec_spec (extInv := extInv) (hSwap ▸ hm9)
                (fun hle h => extMono hle h) (fun h => extFramed h) fun _ H10 m10 hst910 hm10 => ?_
              have hFv10 : LiveExprIn H10 fv (.fvar fid) :=
                liveExprIn_mono_on hst910 (heapClosed_reach H9 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hFv9
              have hst09 := msReach_msStep_trans_l hm hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
              have hst010 := msReach_msStep_trans_l hm hst09 (hst910.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ fv H10 m10 hst010
                (by rw [ite_eq_right hfv0, ite_eq_right hfv0]; exact hm10)
                (fun _ => ⟨fid, hFv10⟩)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msReach_lctxMkCdeclFresh_ok
#assert_std3 msReach_lctxMkLdeclFresh_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Lctx
