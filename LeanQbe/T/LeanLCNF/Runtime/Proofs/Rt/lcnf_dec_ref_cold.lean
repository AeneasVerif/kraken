/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_dec_ref_cold` (`Runtime.Proofs.Rt.lcnf_dec_ref_cold`)

Proves `lcnf_dec_ref_cold_wp` for `lcnf_dec_ref_cold.body` against `lcnfDecRefColdSpec`
(`Γ`-parametric over `hFree`, `framecalc.check true`, `0` legacy or hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
open scoped LeanQbe.T.FC

/-! ## 1. Iterative Cold-Dec State, Invariants & Transition Helpers -/

private structure Hide (P : Prop) : Prop where
  val : P

private structure DecState where
  st : RtC0State
  curObjs : List LcnfObj
  wl : List (BitVec 64)

private def DecInv (rt root : BitVec 64) (objs : List LcnfObj) (st0 : RtC0State)
    (R : Mem 64 → Prop) (ds : DecState) (m : Mem 64) : Prop :=
  ds.curObjs.length ≤ objs.length ∧ ds.st.PreservesMeta st0 ∧ ds.st.rem = st0.rem ∧
  (rtC0Inv rt ds.st ⋆ lcnfHeap ds.curObjs ⋆ R) m ∧ lcnfHeapClosed ds.curObjs ∧
  (ds.curObjs.map LcnfObj.addr).Nodup ∧ ds.wl.length ≤ ds.st.workCap ∧ ds.wl.Nodup ∧
  ds.st.workBuf.take ds.wl.length = ds.wl ∧ (∀ o' ∈ ds.curObjs, o'.Wf) ∧
  (∀ p ∈ ds.curObjs, p.rc = 0#32 → ∀ f ∈ p.childFields, f &&& 1#64 = 0#64 →
    ∃ q ∈ ds.curObjs, q.addr = f ∧ q.rc = 0#32) ∧
  (∀ a ∈ ds.wl, ∃ o' ∈ ds.curObjs, o'.addr = a ∧ o'.rc = 1#32) ∧
  (∀ y ∈ ds.curObjs, 0 < y.rc.toInt →
    nonPersistRefs ds.curObjs y.addr + (if y.addr ∈ ds.wl then 1 else 0) ≤ y.rc.toNat) ∧
  (∀ o' ∈ ds.curObjs, ∃ ox ∈ objs, ox.addr = o'.addr ∧ SameNonRc ox o' ∧
    ((ox.rc = 0#32 ∧ o'.rc = 0#32) ∨
      (0 < ox.rc.toInt ∧ 0 < o'.rc.toInt ∧ o'.rc.toInt ≤ ox.rc.toInt))) ∧
  (∀ ox ∈ objs, ox.rc = 0#32 → ∃ o' ∈ ds.curObjs, o'.addr = ox.addr ∧ o'.rc = 0#32) ∧
  (∀ ox ∈ objs, 0 < ox.rc.toInt → ∀ o' ∈ ds.curObjs, o'.addr = ox.addr →
    o'.rc.toNat + (if ox.addr = root then 1 else 0) +
      nonPersistRefs (freedObjs objs ds.curObjs) ox.addr =
      ox.rc.toNat + (if ox.addr ∈ ds.wl then 1 else 0)) ∧
  (∀ f ∈ freedObjs objs ds.curObjs,
    f.rc.toNat = (if f.addr = root then 1 else 0) +
      nonPersistRefs (freedObjs objs ds.curObjs) f.addr ∧ NonPersistReach objs root f.addr) ∧
  (∀ a ∈ ds.wl, NonPersistReach objs root a)

private structure DecInnerState where
  st : RtC0State
  curObjs : List LcnfObj
  wl : List (BitVec 64)
  i : Nat

private def DecInnerInv (rt root : BitVec 64) (objs : List LcnfObj) (st0 : RtC0State)
    (R : Mem 64 → Prop) (idxX : Nat) (xAddr : BitVec 64) (len0 : Nat)
    (dis : DecInnerState) (m : Mem 64) : Prop :=
  dis.curObjs.length = len0 ∧ len0 ≤ objs.length ∧ dis.st.PreservesMeta st0 ∧
  dis.st.rem = st0.rem ∧ (rtC0Inv rt dis.st ⋆ lcnfHeap dis.curObjs ⋆ R) m ∧
  lcnfHeapClosed dis.curObjs ∧ (dis.curObjs.map LcnfObj.addr).Nodup ∧
  dis.wl.length ≤ dis.st.workCap ∧ dis.wl.Nodup ∧ dis.st.workBuf.take dis.wl.length = dis.wl ∧
  (∃ hx : idxX < dis.curObjs.length, ∃ hilen : dis.i ≤ dis.curObjs[idxX].childFields.length,
    dis.curObjs[idxX].addr = xAddr ∧ dis.curObjs[idxX].rc = 1#32 ∧ xAddr ∉ dis.wl ∧
    nonPersistRefs (dis.curObjs.eraseIdx idxX) xAddr = 0 ∧
    xAddr ∉ dis.curObjs[idxX].childFields ∧ NonPersistReach objs root xAddr) ∧
  (∀ o' ∈ dis.curObjs, o'.Wf) ∧
  (∀ p ∈ dis.curObjs, p.rc = 0#32 → ∀ f ∈ p.childFields, f &&& 1#64 = 0#64 →
    ∃ q ∈ dis.curObjs, q.addr = f ∧ q.rc = 0#32) ∧
  (∀ a ∈ dis.wl, ∃ o' ∈ dis.curObjs, o'.addr = a ∧ o'.rc = 1#32) ∧
  (∀ hx : idxX < dis.curObjs.length, ∀ y ∈ dis.curObjs, 0 < y.rc.toInt →
    nonPersistRefs (dis.curObjs.eraseIdx idxX) y.addr +
      List.count y.addr (dis.curObjs[idxX].childFields.drop dis.i) +
      (if y.addr ∈ dis.wl then 1 else 0) ≤ y.rc.toNat) ∧
  (∀ o' ∈ dis.curObjs, ∃ ox ∈ objs, ox.addr = o'.addr ∧ SameNonRc ox o' ∧
    ((ox.rc = 0#32 ∧ o'.rc = 0#32) ∨
      (0 < ox.rc.toInt ∧ 0 < o'.rc.toInt ∧ o'.rc.toInt ≤ ox.rc.toInt))) ∧
  (∀ ox ∈ objs, ox.rc = 0#32 → ∃ o' ∈ dis.curObjs, o'.addr = ox.addr ∧ o'.rc = 0#32) ∧
  (∀ hx : idxX < dis.curObjs.length, ∀ ox ∈ objs, 0 < ox.rc.toInt →
    ∀ o' ∈ dis.curObjs, o'.addr = ox.addr → o'.addr ≠ xAddr →
    o'.rc.toNat + (if ox.addr = root then 1 else 0) +
      nonPersistRefs (freedObjs objs dis.curObjs) ox.addr +
      List.count ox.addr (dis.curObjs[idxX].childFields.take dis.i) =
      ox.rc.toNat + (if ox.addr ∈ dis.wl then 1 else 0)) ∧
  (∀ ox ∈ objs, ox.addr = xAddr → ox.rc.toNat =
    (if xAddr = root then 1 else 0) + nonPersistRefs (freedObjs objs dis.curObjs) xAddr) ∧
  (∀ f ∈ freedObjs objs dis.curObjs,
    f.rc.toNat = (if f.addr = root then 1 else 0) +
      nonPersistRefs (freedObjs objs dis.curObjs) f.addr ∧ NonPersistReach objs root f.addr) ∧
  (∀ a ∈ dis.wl, NonPersistReach objs root a)

private theorem dec_rel_of_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 : RtC0State}
    {R : Mem 64 → Prop} {ds : DecState} {m : Mem 64}
    (hRoot : ∃ obj ∈ objs, obj.addr = root ∧ obj.rc = 1#32)
    (hNodupO : (objs.map LcnfObj.addr).Nodup)
    (hWfO : ∀ o ∈ objs, o.Wf) (hClosedO : lcnfHeapClosed objs)
    (hinv : DecInv rt root objs st0 R ds m) (hwl : ds.wl = []) :
    DecColdRel root objs ds.curObjs := by
  rcases hinv with ⟨_, _, _, _, hClosedC, _, _, _, _, hWfC, hPersC, _, hRcC, hRelO', hZero, hExactC,
    hFreeInv, _⟩
  refine ⟨hRoot, hWfO, hClosedO, hClosedC, fun o' ho' => ?_, hPersC,
    fun y hy hyPos => by simpa [hwl] using hRcC y hy hyPos, hZero,
    fun ox hoxM hoxPos => ⟨fun o' ho' ho'a => by
      simpa [Nat.add_assoc, hwl] using hExactC ox hoxM hoxPos o' ho' ho'a, hFreeInv ox⟩⟩
  obtain ⟨ox, hoxM, hoxa, ⟨ha, hcs, hot, htg, hfn, har, hcp, has, hsl, hfd, hsd, hlb⟩, hrc⟩ :=
    hRelO' o' ho'
  have hNeRoot : o'.addr ≠ root := fun hEq => by
    rcases hRoot with ⟨oroot, horM, horA, horRc⟩
    obtain rfl := nodup_addr_eq_of_mem hNodupO hoxM horM (hoxa.trans hEq |>.trans horA.symm)
    have hEx := hExactC ox hoxM (by simp [horRc]) o' ho' (hEq.trans horA.symm)
    rw [horA, hwl] at hEx; simp only [↓reduceIte, List.not_mem_nil, horRc] at hEx
    rcases hrc with ⟨h0, _⟩ | ⟨_, hp, _⟩
    · exact absurd (horRc.symm.trans h0) (by decide)
    · have hnz : o'.rc ≠ 0#32 := fun hz => by simp [hz] at hp
      have hrcPos : 0 < o'.rc.toNat :=
        Nat.pos_of_ne_zero fun h => hnz ((rc32_toNat_eq_zero_iff _).mp h)
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; omega
  exact ⟨hWfC o' ho', hNeRoot, ox, hoxM, hoxa, hcs, hot, htg, hfn, har, hcp, has, hsl, hfd,
    hsd, hlb, hrc⟩

private theorem dec_erase_nonPersistRefs_set {curObjs : List LcnfObj}
    {idxX idxC : Nat} (hx : idxX < curObjs.length) (hc : idxC < curObjs.length)
    (hne : idxC ≠ idxX) {rc' : BitVec 32} (h1 : curObjs[idxC].rc ≠ 0#32) (h2 : rc' ≠ 0#32)
    (y : BitVec 64) : let curObjs' := curObjs.set idxC (curObjs[idxC].withRc rc')
    nonPersistRefs (curObjs'.eraseIdx idxX) y = nonPersistRefs (curObjs.eraseIdx idxX) y := by
  intro curObjs'; have hx' : idxX < curObjs'.length := by simp [curObjs', hx]
  have hf1 := nonPersistRefs_focus curObjs' hx' y
  have hf2 := nonPersistRefs_focus curObjs hx y
  have hsame := nonPersistRefs_set_same_nz curObjs hc h1 h2 y
  have hxEq : curObjs'[idxX] = curObjs[idxX] := List.getElem_set_ne hne hx'
  rw [hf1, hf2, hxEq] at hsame; omega

private theorem dec_free_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 st' : RtC0State}
    {R : Mem 64 → Prop} {idxX : Nat} {xAddr : BitVec 64} {len0 : Nat}
    {dis : DecInnerState} {m m' : Mem 64} (hNodupO : (objs.map LcnfObj.addr).Nodup)
    (hWfO : ∀ o ∈ objs, o.Wf) (hInv : DecInnerInv rt root objs st0 R idxX xAddr len0 dis m)
    (hx : idxX < dis.curObjs.length) (hiEnd : dis.i = dis.curObjs[idxX].childFields.length)
    (hMeta' : st'.PreservesMeta dis.st) (hRem' : st'.rem = dis.st.rem)
    (hWb' : st'.workBuf = dis.st.workBuf)
    (hm' : (rtC0Inv rt st' ⋆ lcnfHeap (dis.curObjs.eraseIdx idxX) ⋆ R) m') :
    DecInv rt root objs st0 R ⟨st', dis.curObjs.eraseIdx idxX, dis.wl⟩ m' := by
  rcases hInv with ⟨hlenI, hlenLe, hPreI, hRemI, hmI, hClosedI, hNodupI, hWlCap, hWlNodup,
    hWlTake, ⟨_, hilen, hxA, hxRc1, hxNotWl, hNpX0, hXNotInCf, hReachX⟩, hWfI, hPersI, hWlMem,
    hRcI, hRelI, hZeroI, hExactI, hExactX, hFreeI, hWlReach⟩
  let nextObjs := dis.curObjs.eraseIdx idxX
  have hPre' := Lib.preservesMeta_trans hPreI hMeta'; have hRem'' := hRem'.trans hRemI
  have hWlCap' : dis.wl.length ≤ st'.workCap := by
    simpa [RtC0State.workCap, hMeta'.2.2.2.2.2.1] using hWlCap
  have hWbTake' : st'.workBuf.take dis.wl.length = dis.wl := hWb'.symm ▸ hWlTake
  have hLenNext : nextObjs.length ≤ objs.length := by
    have : nextObjs.length = dis.curObjs.length - 1 := List.length_eraseIdx_of_lt hx; omega
  have hXNotInNext : xAddr ∉ nextObjs.map LcnfObj.addr := by
    rw [map_addr_eraseIdx_mem hNodupI hx xAddr]; simp [hxA]
  have hNodupNext : (nextObjs.map LcnfObj.addr).Nodup := lcnfHeap_nodup_addrs (hm_heap_left hm')
  have hMemSub : ∀ q ∈ nextObjs, q ∈ dis.curObjs ∧ q.addr ≠ xAddr := fun q hq =>
    ⟨List.mem_of_mem_eraseIdx hq, fun heq => hXNotInNext (heq ▸ List.mem_map_of_mem hq)⟩
  have hBackMem : ∀ q ∈ dis.curObjs, q.addr ≠ xAddr → q ∈ nextObjs := fun q hq hne => by
    obtain ⟨q', hq'M, hq'A⟩ := List.mem_map.mp
      ((map_addr_eraseIdx_mem hNodupI hx q.addr).mpr ⟨List.mem_map_of_mem hq, hxA ▸ hne⟩)
    exact nodup_addr_eq_of_mem hNodupI (hMemSub q' hq'M).1 hq hq'A ▸ hq'M
  have hXNe0 : ∀ {q}, q ∈ dis.curObjs → q.rc = 0#32 → q.addr ≠ xAddr := fun hq h0 heq => by
    have := nodup_addr_eq_of_mem hNodupI hq (List.getElem_mem hx) (heq.trans hxA.symm)
    rw [this, hxRc1] at h0; exact absurd h0 (by decide)
  have hClosedNext : lcnfHeapClosed nextObjs := fun p hp f hf hev => by
    obtain ⟨hpI, _⟩ := hMemSub p hp; obtain ⟨q, hqI, hqA⟩ := hClosedI p hpI f hf hev
    refine ⟨q, hBackMem q hqI (fun hqx => ?_), hqA⟩
    by_cases hp0 : p.rc = 0#32
    · obtain ⟨q', hq'I, hq'A, hq'0⟩ := hPersI p hpI hp0 f hf hev
      exact hXNe0 hq'I hq'0 (hq'A.trans (hqA.symm.trans hqx))
    · exact nonPersistRefs_eq_zero_imp nextObjs xAddr hNpX0 p hp hp0 ((hqA.symm.trans hqx) ▸ hf)
  have hPersNext : ∀ p ∈ nextObjs, p.rc = 0#32 → ∀ f ∈ p.childFields,
      f &&& 1#64 = 0#64 → ∃ q ∈ nextObjs, q.addr = f ∧ q.rc = 0#32 := fun p hp hp0 f hf hev => by
    obtain ⟨q, hqI, hqA, hq0⟩ := hPersI p (hMemSub p hp).1 hp0 f hf hev
    exact ⟨q, hBackMem q hqI (hXNe0 hqI hq0), hqA, hq0⟩
  have hOxX : ∃ ox ∈ objs, ox.addr = xAddr ∧ ox.rc ≠ 0#32 ∧
      ox.childFields = dis.curObjs[idxX].childFields := by
    obtain ⟨ox, hoxM, hoxa, hsame, hrc⟩ := hRelI _ (List.getElem_mem hx)
    refine ⟨ox, hoxM, hoxa.trans hxA, ?_, (SameNonRc.childFields_eq hsame).symm⟩
    rcases hrc with ⟨_, hz⟩ | ⟨hpos, _⟩
    · exact absurd (hz.symm.trans hxRc1) (by decide)
    · exact fun hz => by simp [hz] at hpos
  have hDropErase :=
    nonPersistRefs_freedObjs_eraseIdx hNodupO hNodupI hx (by simpa [hxA] using hOxX)
  refine ⟨hLenNext, hPre', hRem'', hm', hClosedNext, hNodupNext, hWlCap', hWlNodup, hWbTake',
    fun o' ho' => hWfI o' (hMemSub o' ho').1, hPersNext, ?_, ?_,
    fun o' ho' => hRelI o' (hMemSub o' ho').1, ?_, ?_, ?_, hWlReach⟩
  · intro a ha; obtain ⟨o', ho'M, ho'A, ho'1⟩ := hWlMem a ha
    exact ⟨o', hBackMem o' ho'M (fun heq => hxNotWl ((ho'A.symm.trans heq) ▸ ha)), ho'A, ho'1⟩
  · intro y hy hyPos; have hyI := hRcI hx y (hMemSub y hy).1 hyPos
    rwa [List.drop_of_length_le (by omega), List.count_nil, Nat.add_zero] at hyI
  · intro ox hoxM hox0; obtain ⟨o', ho'M, ho'A, ho'0⟩ := hZeroI ox hoxM hox0
    exact ⟨o', hBackMem o' ho'M (hXNe0 ho'M ho'0), ho'A, ho'0⟩
  · intro ox hoxM hoxPos o' ho' ho'A; obtain ⟨ho'I, ho'Ne⟩ := hMemSub o' ho'
    have hEx := hExactI hx ox hoxM hoxPos o' ho'I ho'A ho'Ne; dsimp only at hEx ⊢
    rw [hiEnd, List.take_length] at hEx; rw [hDropErase ox.addr]; omega
  · intro f hf; simp only [freedObjs, List.mem_filter, Bool.not_eq_true'] at hf
    have hfW := hf.1; rw [hDropErase f.addr]
    by_cases hfEq : f.addr = xAddr
    · rw [List.count_eq_zero.mpr (hfEq ▸ hXNotInCf), Nat.add_zero, hfEq]
      exact ⟨hExactX f hfW hfEq, hfEq ▸ hReachX⟩
    · have hfOld : f ∈ freedObjs objs dis.curObjs := by
        simp only [freedObjs, List.mem_filter, Bool.not_eq_true'] at hf ⊢; refine ⟨hfW, ?_⟩
        cases hC : (dis.curObjs.map LcnfObj.addr).contains f.addr
        · rfl
        · have hfNext : (nextObjs.map LcnfObj.addr).contains f.addr = true :=
            List.contains_iff_mem.mpr ((map_addr_eraseIdx_mem hNodupI hx f.addr).mpr
              ⟨List.contains_iff_mem.mp hC, hxA ▸ hfEq⟩)
          exact absurd (hfNext ▸ hf.2) (by decide)
      have hfNotCf : f.addr ∉ dis.curObjs[idxX].childFields := fun hin => by
        obtain ⟨q, hqI, hqA⟩ :=
          hClosedI _ (List.getElem_mem hx) f.addr hin (objWf_addr_even (hWfO f hfW))
        simp only [freedObjs, List.mem_filter, Bool.not_eq_true'] at hfOld
        have hmem : (dis.curObjs.map LcnfObj.addr).contains f.addr = true :=
          List.contains_iff_mem.mpr (hqA ▸ List.mem_map_of_mem hqI)
        exact absurd (hmem ▸ hfOld.2) (by decide)
      rw [List.count_eq_zero.mpr hfNotCf, Nat.add_zero]; exact hFreeI f hfOld

private theorem dec_push_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 : RtC0State}
    {R : Mem 64 → Prop} {idxX idxC : Nat} {xAddr c : BitVec 64} {len0 : Nat}
    {dis : DecInnerState} {m : Mem 64} (hCap : objs.length ≤ st0.workCap)
    (hInv : DecInnerInv rt root objs st0 R idxX xAddr len0 dis m)
    (hx : idxX < dis.curObjs.length) (hiLt : dis.i < dis.curObjs[idxX].childFields.length)
    (hcMem : idxC < dis.curObjs.length) (hcAddr : dis.curObjs[idxC].addr = c)
    (hcCf : dis.curObjs[idxX].childFields[dis.i] = c) (hcEven : c &&& 1#64 = 0#64)
    (hcRc1 : dis.curObjs[idxC].rc = 1#32) : c ∉ dis.wl ∧ dis.wl.length < dis.st.workCap ∧
    (∀ (wb : List (BitVec 64)) (hlen : wb.length = dis.st.hdr.s_work_cap.toNat) (m' : Mem 64),
      wb = dis.st.workBuf.set dis.wl.length c →
      (rtC0Inv rt (RtC0State.withWorkBuf dis.st wb hlen) ⋆ lcnfHeap dis.curObjs ⋆ R) m' →
      DecInnerInv rt root objs st0 R idxX xAddr len0
        ⟨RtC0State.withWorkBuf dis.st wb hlen, dis.curObjs, dis.wl ++ [c], dis.i + 1⟩ m') := by
  rcases hInv with ⟨hlenI, hlenLe, hPreI, hRemI, hmI, hClosedI, hNodupI, hWlCap, hWlNodup,
    hWlTake, ⟨_, _, hxA, hxRc1, hxNotWl, hNpX0, hXNotInCf, hReachX⟩, hWfI, hPersI, hWlMem,
    hRcI, hRelI, hZeroI, hExactI, hExactX, hFreeI, hWlReach⟩
  have hcNeX : c ≠ xAddr := fun heq => hXNotInCf (heq ▸ hcCf ▸ List.getElem_mem hiLt)
  have hcNotIn : c ∉ dis.wl := fun hin => by
    have hInDrop : c ∈ dis.curObjs[idxX].childFields.drop dis.i := by
      have h0 : 0 < (dis.curObjs[idxX].childFields.drop dis.i).length := by simp; omega
      have : (dis.curObjs[idxX].childFields.drop dis.i)[0] = c := by simpa using hcCf
      exact this ▸ List.getElem_mem h0
    have hCntPos : 1 ≤ List.count c (dis.curObjs[idxX].childFields.drop dis.i) :=
      Nat.succ_le_of_lt (List.count_pos_iff.mpr hInDrop)
    have hRc := hRcI hx dis.curObjs[idxC] (List.getElem_mem hcMem) (by simp [hcRc1])
    simp only [hcAddr, hin, ↓reduceIte, hcRc1] at hRc
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; omega
  have hCapLt : dis.wl.length < dis.st.workCap :=
    work_push_lt_cap hWlNodup (hxA ▸ hxNotWl) hcNotIn hcNeX
      ⟨dis.curObjs[idxX], List.getElem_mem hx, hxA⟩
      ⟨dis.curObjs[idxC], List.getElem_mem hcMem, hcAddr⟩
      (fun a ha => by obtain ⟨o', ho'M, ho'A, _⟩ := hWlMem a ha; exact ⟨o', ho'M, ho'A⟩)
      (by simpa [RtC0State.workCap, hPreI.2.2.2.2.2.1] using Nat.le_trans (hlenI ▸ hlenLe) hCap)
  refine ⟨hcNotIn, hCapLt, fun wb hlen m' hwb hm' => ?_⟩
  let st' := RtC0State.withWorkBuf dis.st wb hlen
  have hIdxWork : dis.wl.length < dis.st.workBuf.length := by rw [dis.st.workLen]; exact hCapLt
  have hPre' : st'.PreservesMeta st0 := Lib.preservesMeta_trans hPreI
    (by simp [st', RtC0State.withWorkBuf, RtC0State.PreservesMeta])
  have hTake' : st'.workBuf.take (dis.wl ++ [c]).length = dis.wl ++ [c] := by
    rw [List.length_append, List.length_singleton]
    change wb.take (dis.wl.length + 1) = dis.wl ++ [c]
    rw [hwb]; exact workBuf_take_set dis.st.workBuf hIdxWork c dis.wl hWlTake
  have hNodupWl' : (dis.wl ++ [c]).Nodup := nodup_append_singleton hWlNodup hcNotIn
  have hReachC : NonPersistReach objs root c := by
    obtain ⟨oxX, hoxXM, hoxXA, hsameX, _⟩ := hRelI _ (List.getElem_mem hx)
    obtain ⟨oxC, hoxCM, hoxCA, _, hrcC⟩ := hRelI _ (List.getElem_mem hcMem)
    have hoxCNz : oxC.rc ≠ 0#32 := by
      rcases hrcC with ⟨_, hz⟩ | ⟨hpos, _⟩
      · exact absurd (hz.symm.trans hcRc1) (by decide)
      · exact fun hz => by simp [hz] at hpos
    exact NonPersistReach.step hReachX ⟨oxX, hoxXM, hoxXA.trans hxA, by
        rw [← SameNonRc.childFields_eq hsameX]; exact hcCf ▸ List.getElem_mem hiLt⟩
      hcEven ⟨oxC, hoxCM, hoxCA.trans hcAddr, hoxCNz⟩
  refine ⟨hlenI, hlenLe, hPre', hRemI, hm', hClosedI, hNodupI,
    by simpa [st', RtC0State.withWorkBuf, RtC0State.workCap] using Nat.succ_le_of_lt hCapLt,
    hNodupWl', hTake',
    ⟨hx, by dsimp only; omega, hxA, hxRc1, fun hin => by
      simp at hin; rcases hin with h | h; exact hxNotWl h; exact hcNeX h.symm,
      hNpX0, hXNotInCf, hReachX⟩, hWfI, hPersI, ?_, ?_, hRelI, hZeroI, ?_, hExactX, hFreeI, ?_⟩
  · intro a ha; simp only [List.mem_append, List.mem_singleton] at ha; rcases ha with h | rfl
    · exact hWlMem a h
    · exact ⟨dis.curObjs[idxC], List.getElem_mem hcMem, hcAddr, hcRc1⟩
  · intro hx' y hy hyPos; have hyI := hRcI hx y hy hyPos
    have hCnt := count_drop_succ y.addr dis.curObjs[idxX].childFields hiLt
    rw [hcCf] at hCnt; rw [mem_append_singleton_ite hcNotIn y.addr]; dsimp only; omega
  · intro hx' ox hoxM hoxPos o' ho' ho'A ho'Ne
    have hEx := hExactI hx ox hoxM hoxPos o' ho' ho'A ho'Ne
    have hCnt := count_take_succ ox.addr dis.curObjs[idxX].childFields hiLt
    rw [hcCf] at hCnt; rw [mem_append_singleton_ite hcNotIn ox.addr]; dsimp only; omega
  · intro a ha; simp only [List.mem_append, List.mem_singleton] at ha; rcases ha with h | rfl
    · exact hWlReach a h
    · exact hReachC

private theorem dec_skip_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 : RtC0State}
    {R : Mem 64 → Prop} {idxX : Nat} {xAddr c : BitVec 64} {len0 : Nat}
    {dis : DecInnerState} {m : Mem 64}
    (hInv : DecInnerInv rt root objs st0 R idxX xAddr len0 dis m)
    (hx : idxX < dis.curObjs.length) (hiLt : dis.i < dis.curObjs[idxX].childFields.length)
    (hcCf : dis.curObjs[idxX].childFields[dis.i] = c)
    (hYNeC : ∀ y ∈ dis.curObjs, 0 < y.rc.toInt → y.addr ≠ c)
    (hOxNeC : ∀ ox ∈ objs, 0 < ox.rc.toInt → ox.addr ≠ c) :
    DecInnerInv rt root objs st0 R idxX xAddr len0 ⟨dis.st, dis.curObjs, dis.wl, dis.i + 1⟩ m := by
  rcases hInv with ⟨hlenI, hlenLe, hPreI, hRemI, hmI, hClosedI, hNodupI, hWlCap, hWlNodup,
    hWlTake, ⟨_, _, hxA, hxRc1, hxNotWl, hNpX0, hXNotInCf, hReachX⟩, hWfI, hPersI, hWlMem,
    hRcI, hRelI, hZeroI, hExactI, hExactX, hFreeI, hWlReach⟩
  refine ⟨hlenI, hlenLe, hPreI, hRemI, hmI, hClosedI, hNodupI, hWlCap, hWlNodup, hWlTake,
    ⟨hx, by dsimp only; omega, hxA, hxRc1, hxNotWl, hNpX0, hXNotInCf, hReachX⟩,
    hWfI, hPersI, hWlMem, ?_, hRelI, hZeroI, ?_, hExactX, hFreeI, hWlReach⟩
  · intro _ y hy hyPos; have := hRcI hx y hy hyPos
    have hCnt := count_drop_succ y.addr dis.curObjs[idxX].childFields hiLt
    rw [hcCf] at hCnt; simp only [hYNeC y hy hyPos, ↓reduceIte] at hCnt; dsimp only; omega
  · intro _ ox hoxM hoxPos o' ho' ho'A ho'Ne; have := hExactI hx ox hoxM hoxPos o' ho' ho'A ho'Ne
    have hCnt := count_take_succ ox.addr dis.curObjs[idxX].childFields hiLt
    rw [hcCf] at hCnt; simp only [hOxNeC ox hoxM hoxPos, ↓reduceIte] at hCnt; dsimp only; omega

private theorem dec_sub1_inv {rt root : BitVec 64} {objs : List LcnfObj} {st0 : RtC0State}
    {R : Mem 64 → Prop} {idxX idxC : Nat} {xAddr c : BitVec 64} {len0 : Nat}
    {dis : DecInnerState} {m m' : Mem 64}
    (hInv : DecInnerInv rt root objs st0 R idxX xAddr len0 dis m)
    (hx : idxX < dis.curObjs.length) (hiLt : dis.i < dis.curObjs[idxX].childFields.length)
    (hcMem : idxC < dis.curObjs.length) (hcAddr : dis.curObjs[idxC].addr = c)
    (hcCf : dis.curObjs[idxX].childFields[dis.i] = c) (hcGt1 : 1 < dis.curObjs[idxC].rc.toNat)
    (hm' : (rtC0Inv rt dis.st ⋆ lcnfHeap (dis.curObjs.set idxC
      (dis.curObjs[idxC].withRc (dis.curObjs[idxC].rc - 1#32))) ⋆ R) m') :
    DecInnerInv rt root objs st0 R idxX xAddr len0
      ⟨dis.st, dis.curObjs.set idxC (dis.curObjs[idxC].withRc (dis.curObjs[idxC].rc - 1#32)),
      dis.wl, dis.i + 1⟩ m' := by
  rcases hInv with ⟨hlenI, hlenLe, hPreI, hRemI, hmI, hClosedI, hNodupI, hWlCap, hWlNodup,
    hWlTake, ⟨_, hilen, hxA, hxRc1, hxNotWl, hNpX0, hXNotInCf, hReachX⟩, hWfI, hPersI,
    hWlMem, hRcI, hRelI, hZeroI, hExactI, hExactX, hFreeI, hWlReach⟩
  let rc' := dis.curObjs[idxC].rc - 1#32
  let curObjs' := dis.curObjs.set idxC (dis.curObjs[idxC].withRc rc')
  have hwfC := hWfI _ (List.getElem_mem hcMem)
  have hCNeX : idxC ≠ idxX := fun h => by
    subst h; rw [hxRc1] at hcGt1; exact absurd hcGt1 (by decide)
  have hCNz : dis.curObjs[idxC].rc ≠ 0#32 := fun hz => by
    rw [hz] at hcGt1; exact absurd hcGt1 (by decide)
  have hRc'ToNat : rc'.toNat = dis.curObjs[idxC].rc.toNat - 1 := objRc_sub1_toNat hcGt1
  have hCToInt : dis.curObjs[idxC].rc.toInt = dis.curObjs[idxC].rc.toNat := by
    have hlt := objWf_rc_lt hwfC; simp [BitVec.toInt_eq_toNat_cond]; omega
  have hRc'Pos : 0 < rc'.toInt := by
    have hSub := objWf_rc_sub1_toInt hwfC hcGt1
    change 0 < (dis.curObjs[idxC].rc - 1#32).toInt; rw [hSub, hCToInt]; omega
  have hRc'Nz : rc' ≠ 0#32 := fun hz => by simp [hz] at hRc'Pos
  have hCNotInWl : c ∉ dis.wl := fun hin => by
    obtain ⟨o', ho'M, ho'A, ho'1⟩ := hWlMem c hin
    have := nodup_addr_eq_of_mem hNodupI ho'M (List.getElem_mem hcMem) (ho'A.trans hcAddr.symm)
    rw [← this, ho'1] at hcGt1; exact absurd hcGt1 (by decide)
  have hNodup' : (curObjs'.map LcnfObj.addr).Nodup := lcnfHeap_nodup_addrs (hm_heap_left hm')
  have hsetNe : ∀ {k}, k ≠ idxC → (hk : k < curObjs'.length) →
      curObjs'[k]'hk = dis.curObjs[k]'(by simpa [curObjs'] using hk) :=
    fun hne hk => List.getElem_set_ne (Ne.symm hne) hk
  have hsetC : curObjs'[idxC]'(by simp [curObjs', hcMem]) = dis.curObjs[idxC].withRc rc' := by
    simp [curObjs']
  have hPers' : ∀ p ∈ curObjs', p.rc = 0#32 → ∀ f ∈ p.childFields, f &&& 1#64 = 0#64 →
      ∃ q ∈ curObjs', q.addr = f ∧ q.rc = 0#32 := fun p hp hp0 f hf hev => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjNeC : j ≠ idxC := fun heq => by
      subst heq; simp [curObjs', LcnfObj.withRc] at hp0; exact hRc'Nz hp0
    rw [hsetNe hjNeC hj] at hp0 hf
    obtain ⟨q, hqI, hqA, hq0⟩ :=
      hPersI _ (List.getElem_mem (by simpa [curObjs'] using hj)) hp0 f hf hev
    obtain ⟨jq, hjq, rfl⟩ := List.mem_iff_getElem.mp hqI
    have hjq' : jq < curObjs'.length := by simp [curObjs', hjq]
    have hse := hsetNe (fun heq => by subst heq; exact hCNz hq0) hjq'
    exact ⟨curObjs'[jq], List.getElem_mem hjq', by rw [hse]; exact hqA, by rw [hse]; exact hq0⟩
  have hNpEraseEq := fun y => dec_erase_nonPersistRefs_set hx hcMem hCNeX hCNz hRc'Nz y
  have hFreeEq : freedObjs objs curObjs' = freedObjs objs dis.curObjs :=
    freedObjs_set_rc objs dis.curObjs hcMem rc'
  have hx' : idxX < curObjs'.length := by simp [curObjs', hx]
  refine ⟨by simp [hlenI], hlenLe, hPreI, hRemI, hm', lcnfHeapClosed_set_withRc hClosedI hcMem rc',
    hNodup', hWlCap, hWlNodup, hWlTake,
    ⟨hx', by dsimp only; rw [List.getElem_set_ne hCNeX]; omega,
      by dsimp only; rw [List.getElem_set_ne hCNeX]; exact hxA,
      by dsimp only; rw [List.getElem_set_ne hCNeX]; exact hxRc1, hxNotWl,
      by rw [hNpEraseEq]; exact hNpX0,
      by dsimp only; rw [List.getElem_set_ne hCNeX]; exact hXNotInCf,
      hReachX⟩, ?_, hPers', ?_, ?_, ?_, ?_, ?_,
    fun ox hoxM hoxA => by rw [hFreeEq]; exact hExactX ox hoxM hoxA,
    fun f hf => by rw [hFreeEq] at hf ⊢; exact hFreeI f hf, hWlReach⟩
  · intro o' ho'; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho'
    by_cases hjC : j = idxC
    · subst hjC; rw [hsetC]; exact lcnfObjWf_withRc hwfC (Int.le_of_lt hRc'Pos)
    · rw [hsetNe hjC hj]; exact hWfI _ (List.getElem_mem (by simpa [curObjs'] using hj))
  · intro a ha; obtain ⟨o', ho'M, ho'A, ho'1⟩ := hWlMem a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho'M
    have hj' : j < curObjs'.length := by simpa [curObjs'] using hj
    have hse := hsetNe (fun heq => by
      subst heq; exact hCNotInWl ((ho'A.symm.trans hcAddr) ▸ ha)) hj'
    exact ⟨curObjs'[j], List.getElem_mem hj', by rw [hse]; exact ho'A, by rw [hse]; exact ho'1⟩
  · intro hx'' y hy hyPos; dsimp only at hyPos ⊢
    rw [hNpEraseEq y.addr, List.getElem_set_ne hCNeX]
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hjI : j < dis.curObjs.length := by simpa [curObjs'] using hj
    have hCnt := count_drop_succ curObjs'[j].addr dis.curObjs[idxX].childFields hiLt
    by_cases hjC : j = idxC
    · subst hjC; have hy0 := hRcI hx dis.curObjs[j] (List.getElem_mem hjI) (by omega)
      have haEq : curObjs'[j].addr = c := by rw [hsetC]; exact hcAddr
      rw [haEq, hcCf] at hCnt; simp only [↓reduceIte] at hCnt
      simp only [List.getElem_set_self, LcnfObj.withRc] at hyPos ⊢; rw [hcAddr] at hy0 ⊢
      simp only [hCNotInWl, ↓reduceIte] at hy0 ⊢
      change nonPersistRefs (dis.curObjs.eraseIdx idxX) c +
        List.count c (dis.curObjs[idxX].childFields.drop (dis.i + 1)) + 0 ≤ rc'.toNat; omega
    · have hse := hsetNe hjC hj; rw [hse] at hyPos hCnt ⊢
      have hy0 := hRcI hx dis.curObjs[j] (List.getElem_mem hjI) hyPos
      have hneA : dis.curObjs[j].addr ≠ c :=
        fun h => hjC (nodup_addr_idx_eq hNodupI hjI hcMem (h.trans hcAddr.symm))
      rw [hcCf] at hCnt; simp only [hneA, ↓reduceIte] at hCnt; omega
  · intro o' ho'; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho'
    have hjI : j < dis.curObjs.length := by simpa [curObjs'] using hj
    obtain ⟨ox, hoxM, hoxa, hsame, hrc⟩ := hRelI _ (List.getElem_mem hjI)
    by_cases hjC : j = idxC
    · subst hjC; rw [hsetC]; refine ⟨ox, hoxM, hoxa, SameNonRc.withRc_r hsame rc', Or.inr ?_⟩
      rcases hrc with ⟨_, hz⟩ | ⟨hoxP, _, hle⟩
      · exact False.elim (hCNz hz)
      · have hSub := objWf_rc_sub1_toInt hwfC hcGt1
        exact ⟨hoxP, hRc'Pos, Int.le_trans
          (by change (dis.curObjs[j].rc - 1#32).toInt ≤ dis.curObjs[j].rc.toInt
              rw [hSub]; exact Int.sub_le_self _ (by decide)) hle⟩
    · rw [hsetNe hjC hj]; exact ⟨ox, hoxM, hoxa, hsame, hrc⟩
  · intro ox hoxM hox0; obtain ⟨o', ho'M, ho'A, ho'0⟩ := hZeroI ox hoxM hox0
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho'M
    have hj' : j < curObjs'.length := by simpa [curObjs'] using hj
    have hse := hsetNe (fun heq => by subst heq; exact hCNz ho'0) hj'
    exact ⟨curObjs'[j], List.getElem_mem hj', by rw [hse]; exact ho'A, by rw [hse]; exact ho'0⟩
  · intro hx'' ox hoxM hoxPos o' ho' ho'A ho'Ne; dsimp only at ho' ho'A ho'Ne ⊢
    rw [hFreeEq, List.getElem_set_ne hCNeX]; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho'
    have hjI : j < dis.curObjs.length := by simpa [curObjs'] using hj
    have hCnt := count_take_succ ox.addr dis.curObjs[idxX].childFields hiLt; rw [hcCf] at hCnt
    by_cases hjC : j = idxC
    · subst hjC; rw [List.getElem_set_self] at ho'A ho'Ne ⊢
      have ho'A' : dis.curObjs[j].addr = ox.addr := ho'A
      have ho'Ne' : dis.curObjs[j].addr ≠ xAddr := ho'Ne
      have hEx := hExactI hx ox hoxM hoxPos dis.curObjs[j] (List.getElem_mem hjI) ho'A' ho'Ne'
      have hoxC : ox.addr = c := ho'A'.symm.trans hcAddr; rw [hoxC] at hCnt hEx ⊢
      simp only [LcnfObj.withRc]
      change rc'.toNat + (if c = root then 1 else 0) +
        nonPersistRefs (freedObjs objs dis.curObjs) c +
        List.count c (dis.curObjs[idxX].childFields.take (dis.i + 1)) =
        ox.rc.toNat + (if c ∈ dis.wl then 1 else 0)
      simp only [↓reduceIte] at hCnt; omega
    · have hse := hsetNe hjC hj; rw [hse] at ho'A ho'Ne ⊢
      have hEx := hExactI hx ox hoxM hoxPos dis.curObjs[j] (List.getElem_mem hjI) ho'A ho'Ne
      have hneC : ox.addr ≠ c :=
        fun h => hjC (nodup_addr_idx_eq hNodupI hjI hcMem (ho'A.trans (h.trans hcAddr.symm)))
      simp only [hneC, ↓reduceIte] at hCnt; omega

/-! ## 2. `lcnf_dec_ref_cold_wp` -/

private theorem dec_init_inv {rt : BitVec 64} {st : RtC0State} {objs : List LcnfObj}
    {R : Mem 64 → Prop} {idx0 : Nat} {m2 : Mem 64}
    (hidx0 : idx0 < objs.length) (hCap : objs.length ≤ st.workCap)
    (hrc0 : objs[idx0].rc = 1#32) (hWfO : ∀ o ∈ objs, o.Wf) (hClosedO : lcnfHeapClosed objs)
    (hNodupO : (objs.map LcnfObj.addr).Nodup) (hRcSound : RcSound objs[idx0].addr objs)
    (hWork0 : 0 < (RtC0State.withColdDecsInc st).workBuf.length)
    (hm2' : (rtC0Inv rt
      (RtC0State.withWorkBuf (RtC0State.withColdDecsInc st)
        ((RtC0State.withColdDecsInc st).workBuf.set 0 objs[idx0].addr)
        (by simpa using (RtC0State.withColdDecsInc st).workLen)) ⋆ lcnfHeap objs ⋆ R) m2) :
    DecInv rt objs[idx0].addr objs st R
      ⟨RtC0State.withWorkBuf (RtC0State.withColdDecsInc st)
        ((RtC0State.withColdDecsInc st).workBuf.set 0 objs[idx0].addr)
        (by simpa using (RtC0State.withColdDecsInc st).workLen),
        objs, [objs[idx0].addr]⟩ m2 := by
  let st1 := RtC0State.withColdDecsInc st
  let wb2 := st1.workBuf.set 0 objs[idx0].addr
  let st2 := RtC0State.withWorkBuf st1 wb2 (by simpa [wb2] using st1.workLen)
  have hPre1 : st1.PreservesMeta st := by
    simp [st1, RtC0State.withColdDecsInc, RtC0State.withColdDecs, RtC0State.PreservesMeta]
  have hPre2 : st2.PreservesMeta st := Lib.preservesMeta_trans hPre1
    (by simp [st2, RtC0State.withWorkBuf, RtC0State.PreservesMeta])
  have hTake : st2.workBuf.take 1 = [objs[idx0].addr] :=
    workBuf_init_take1 st1.workBuf hWork0 objs[idx0].addr
  refine ⟨Nat.le_refl _, hPre2, rfl, hm2', hClosedO, hNodupO,
    by dsimp only [st2, st1, RtC0State.withWorkBuf, RtC0State.withColdDecsInc,
      RtC0State.withColdDecs]; change 1 ≤ st.workCap; omega,
    by simp, hTake, hWfO, hRcSound.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha
    exact ⟨objs[idx0], List.getElem_mem hidx0, rfl, hrc0⟩
  · intro y hy hyPos; simpa only [List.mem_singleton] using hRcSound.2 y hy hyPos
  · intro o' ho'; refine ⟨o', ho', rfl, SameNonRc.refl o', ?_⟩
    by_cases hz : o'.rc = 0#32
    · exact Or.inl ⟨hz, hz⟩
    · exact Or.inr ⟨objWf_rc_pos (hWfO o' ho') hz, objWf_rc_pos (hWfO o' ho') hz, Int.le_refl _⟩
  · intro ox hoxM hox0; exact ⟨ox, hoxM, rfl, hox0⟩
  · intro ox hoxM _ o' ho' ho'A; dsimp only at ho'
    obtain rfl := nodup_addr_eq_of_mem hNodupO ho' hoxM ho'A
    rw [freedObjs_self]; simp [nonPersistRefs]
  · intro f hf; rw [freedObjs_self] at hf; simp at hf
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha
    exact NonPersistReach.refl ⟨objs[idx0], List.getElem_mem hidx0, rfl, by simp [hrc0]⟩

private theorem dec_inner_init_inv {rt a0 : BitVec 64} {objs : List LcnfObj} {st : RtC0State}
    {R : Mem 64 → Prop} {ds : DecState} {mL : Mem 64} {idxX : Nat} {xAddr : BitVec 64}
    {wl' : List (BitVec 64)}
    (hNodupO : (objs.map LcnfObj.addr).Nodup)
    (hInv : DecInv rt a0 objs st R ds mL)
    (hxC : idxX < ds.curObjs.length) (hxLA : ds.curObjs[idxX].addr = xAddr)
    (hxLRc1 : ds.curObjs[idxX].rc = 1#32)
    (hWlSplit : wl' ++ [xAddr] = ds.wl) (hXNotIn : xAddr ∉ wl') (hNodupWl' : wl'.Nodup)
    (hWl'Len : wl'.length = ds.wl.length - 1)
    (hTake' : ds.st.workBuf.take (ds.wl.length - 1) = wl')
    (hXInWl : xAddr ∈ ds.wl)
    (hNpErase0 : nonPersistRefs (ds.curObjs.eraseIdx idxX) ds.curObjs[idxX].addr = 0)
    (hXNotInCf : ds.curObjs[idxX].addr ∉ ds.curObjs[idxX].childFields) :
    DecInnerInv rt a0 objs st R idxX ds.curObjs[idxX].addr ds.curObjs.length
      ⟨ds.st, ds.curObjs, wl', 0⟩ mL := by
  rcases hInv with ⟨hlenLe, hPreL, hRemL, hmL, hClosedL, hNodupL, hWlCap, _, _,
    hWfL, hPersL, hWlMem, hRcL, hRelL, hZeroL, hExactL, hFreeL, hWlReach⟩
  have hxNz : ds.curObjs[idxX].rc ≠ 0#32 := by simp [hxLRc1]
  refine ⟨rfl, hlenLe, hPreL, hRemL, hmL, hClosedL, hNodupL,
    by dsimp only; rw [hWl'Len]; omega, hNodupWl',
    by dsimp only; rw [hWl'Len]; exact hTake',
    ⟨hxC, by dsimp only; omega, rfl, hxLRc1, hxLA ▸ hXNotIn, hNpErase0, hXNotInCf,
      hWlReach _ (hxLA ▸ hXInWl)⟩, hWfL, hPersL, ?_, ?_, hRelL, hZeroL, ?_, ?_, hFreeL, ?_⟩
  · intro a ha; exact hWlMem a (hWlSplit ▸ List.mem_append_left [xAddr] ha)
  · intro hx' y hy hyPos; have hy0 := hRcL y hy hyPos
    have hFoc := nonPersistRefs_focus ds.curObjs hxC y.addr
    simp only [hxNz, ↓reduceIte] at hFoc
    dsimp only at hyPos ⊢; rw [List.drop_zero]
    by_cases hyX : y.addr = ds.curObjs[idxX].addr
    · have hyW : y.addr ∈ ds.wl := (hyX.trans hxLA) ▸ hXInWl
      have hyW' : y.addr ∉ wl' := (hyX.trans hxLA) ▸ hXNotIn
      simp only [hyW, hyW', ↓reduceIte] at hy0 ⊢; omega
    · have hneX : y.addr ≠ xAddr := fun h => hyX (h.trans hxLA.symm)
      have hIte := hWlSplit ▸ mem_append_singleton_ite hXNotIn y.addr
      simp only [hneX, ↓reduceIte, Nat.add_zero] at hIte; rw [hIte] at hy0; omega
  · intro hx' ox hoxM hoxPos o' ho' ho'A ho'Ne
    have hEx := hExactL ox hoxM hoxPos o' ho' ho'A
    have hneX : ox.addr ≠ xAddr := fun heq => ho'Ne (ho'A.trans (heq.trans hxLA.symm))
    have hIte := hWlSplit ▸ mem_append_singleton_ite hXNotIn ox.addr
    simp only [hneX, ↓reduceIte, Nat.add_zero] at hIte
    simpa [List.take_zero, List.count_nil, Nat.add_zero, hIte] using hEx
  · intro ox hoxM hoxA
    have hoxPos : 0 < ox.rc.toInt := by
      obtain ⟨o0, ho0M, ho0A, _, hrc⟩ := hRelL ds.curObjs[idxX] (List.getElem_mem hxC)
      have := nodup_addr_eq_of_mem hNodupO hoxM ho0M (hoxA.trans ho0A.symm)
      rcases hrc with ⟨_, hz⟩ | ⟨hpos, _⟩
      · exact absurd (hz.symm.trans hxLRc1) (by decide)
      · exact this ▸ hpos
    have hEx := hExactL ox hoxM hoxPos ds.curObjs[idxX] (List.getElem_mem hxC) hoxA.symm
    rw [hoxA, hxLRc1] at hEx; simp only [hxLA ▸ hXInWl, ↓reduceIte] at hEx
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at hEx
    dsimp only; omega
  · intro a ha; exact hWlReach a (hWlSplit ▸ List.mem_append_left [xAddr] ha)

private theorem dec_inner_child_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {rt a0 : BitVec 64} {objs : List LcnfObj} {st : RtC0State} {R : Mem 64 → Prop}
    {idxX len0 : Nat} {xAddr c : BitVec 64} {ds : DecState} {dis : DecInnerState}
    {mI : Mem 64} {Jjoin : Cont [i64]}
    (hCap : objs.length ≤ st.workCap) (hWfO : ∀ o ∈ objs, o.Wf)
    (hNodupO : (objs.map LcnfObj.addr).Nodup)
    (hPreL : ds.st.PreservesMeta st)
    (hAll : DecInnerInv rt a0 objs st R idxX xAddr len0 dis mI)
    (hxI : idxX < dis.curObjs.length) (hiLt : dis.i < dis.curObjs[idxX].childFields.length)
    (hcDef : dis.curObjs[idxX].childFields[dis.i] = c)
    (hJoin : ∀ (st_1 : DecInnerState) (m' : Mem 64),
      st_1.i = dis.i + 1 ∧ DecInnerInv rt a0 objs st R idxX xAddr len0 st_1 m' →
      Jjoin (BitVec.ofNat 64 st_1.wl.length, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.and i64, (Arg.var c, Arg.imm 1, ())⟩ fun p =>
      .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var p.fst, Arg.imm 0, ())⟩ fun p =>
      .jnz (Arg.var p.fst)
        (.load i64 (Arg.var c) fun ld =>
        .let_ ⟨OpCode.and i64, (Arg.var ld, Arg.imm 4294967295, ())⟩ fun p =>
        .group (sig := [[i64]])
          (fun _Js => Blocks.cons (fun p =>
            .jump (Jjoin, ()).fst (Arg.var p.fst, ())) Blocks.nil)
          fun Js =>
          .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_1 =>
          .jnz (Arg.var p_1.fst)
            (.let_ ⟨OpCode.cmp .eq i64 .bool (by decide),
                (Arg.var (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()).fst,
                 Arg.var st.hdr.s_work_cap, ())⟩ fun p =>
            .jnz (Arg.var p.fst)
              (.exit (as := [i64, i64]) "lcnf_panic" (Arg.var rt, Arg.imm 4, ()))
              (.let_ ⟨OpCode.mul i64,
                  (Arg.var (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()).fst,
                   Arg.imm 8, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64, (Arg.var ds.st.hdr.s_work, Arg.var p.fst, ())⟩ fun p =>
              .store (t := i64) (Arg.var c) (Arg.var p.fst)
                (.let_ ⟨OpCode.add i64,
                    (Arg.var (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()).fst,
                     Arg.imm 1, ())⟩ fun p =>
                .jump Js.fst (Arg.var p.fst, ()))))
            (.group (sig := [[]])
              (fun _Js_1 => Blocks.cons (fun _ =>
                .jump Js.fst
                  (Arg.var (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()).fst, ()))
                Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.cmp .ugt i64 .bool (by decide),
                  (Arg.var p.fst, Arg.imm 1, ())⟩ fun p_2 =>
              .jnz (Arg.var p_2.fst)
                (.let_ ⟨OpCode.cmp .ult i64 .bool (by decide),
                    (Arg.var p.fst, Arg.imm 2147483648, ())⟩ fun p =>
                .jnz (Arg.var p.fst)
                  (.let_ ⟨OpCode.sub i64, (Arg.var ld, Arg.imm 1, ())⟩ fun p =>
                  .store (t := i64) (Arg.var p.fst) (Arg.var c) (.jump Js.fst ()))
                  (.jump Js.fst ()))
                (.jump Js.fst ())))
        (.jump (Jjoin, ()).fst
          (Arg.var (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()).fst, ()))) mI := by
  have hAllH : Hide (DecInnerInv rt a0 objs st R idxX xAddr len0 dis mI) := ⟨hAll⟩
  rcases hAll with ⟨_, _, hPreI, _, hmI, hClosedI, hNodupI, hWlICap, _, _, _, hWfI, _, _, _,
    hRelI, _, _, _, _, _⟩
  have hWlILt64 : dis.wl.length < 2 ^ 64 := Nat.lt_of_le_of_lt hWlICap dis.st.hdr.s_work_cap.isLt
  have hmIH : Hide ((rtC0Inv rt dis.st ⋆ lcnfHeap dis.curObjs ⋆ R) mI) := ⟨hmI⟩
  have hJoinH : Hide (∀ (st_1 : DecInnerState) (m' : Mem 64),
      st_1.i = dis.i + 1 ∧ DecInnerInv rt a0 objs st R idxX xAddr len0 st_1 m' →
      Jjoin (BitVec.ofNat 64 st_1.wl.length, ()) m') := ⟨hJoin⟩
  clear hmI hJoin
  sym =>
    fsteps_nogrp
    ftactic =>
      have hcEven : c &&& 1#64 = 0#64 := hc
      obtain ⟨qC, hqCMem, hqCAddr⟩ := hClosedI _ (List.getElem_mem hxI) _
        (hcDef ▸ List.getElem_mem hiLt) hcEven
      obtain ⟨idxC, hidxC, rfl⟩ := List.mem_iff_getElem.mp hqCMem
      have hwfC := hWfI _ (List.getElem_mem hidxC)
      refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ dis.curObjs[idxC].header
        (hqCAddr ▸ lcnfHeap_load_header hidxC (hm_heap_left hmIH.val)) ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state1 (fun disNext : DecInnerState => BitVec.ofNat 64 disNext.wl.length)
            (fun disNext mNext => disNext.i = dis.i + 1 ∧
              DecInnerInv rt a0 objs st R idxX xAddr len0 disNext mNext)
            (fun Jjoin2 disNext mNext hJ2 => by dsimp only [wp, vals, Arg.val]
                                                exact hJoinH.val disNext mNext hJ2)
            (fun Jjoin2 hJoin2 => ?_)
          have hJoin2H : Hide (∀ (st_1 : DecInnerState) (m' : Mem 64),
                st_1.i = dis.i + 1 ∧ DecInnerInv rt a0 objs st R idxX xAddr len0 st_1 m' →
                Jjoin2 (BitVec.ofNat 64 st_1.wl.length, ()) m') := ⟨hJoin2⟩
          clear hJoin2
          sym =>
            fsteps_nogrp
            ftactic =>
              have hCRc1 : dis.curObjs[idxC].rc = 1#32 :=
                bv64_ofNat_eq_one_iff.mp (by
                  have h := (by assumption : dis.curObjs[idxC].header &&& 4294967295#64 = 1#64)
                  erw [hdr_rc hwfC] at h; exact h)
              obtain ⟨_, hWorkLtCap, _⟩ :=
                dec_push_inv hCap hAllH.val hxI hiLt hidxC hqCAddr hcDef hcEven hCRc1
              exfalso
              exact work_overflow_absurd hWorkLtCap hWlILt64 rfl
                hPreI.2.2.2.2.2.1 (by simpa using hc)
            ftactic =>
              have hCRc1 : dis.curObjs[idxC].rc = 1#32 :=
                bv64_ofNat_eq_one_iff.mp (by
                  have h := (by assumption : dis.curObjs[idxC].header &&& 4294967295#64 = 1#64)
                  erw [hdr_rc hwfC] at h; exact h)
              obtain ⟨_, hWorkLtCap, hPush⟩ :=
                dec_push_inv hCap hAllH.val hxI hiLt hidxC hqCAddr hcDef hcEven hCRc1
              have hIdxWork : dis.wl.length < dis.st.workBuf.length := by
                rw [dis.st.workLen]; exact hWorkLtCap
              rw [show ds.st.hdr.s_work = dis.st.hdr.s_work from
                hPreL.2.2.2.2.1.symm.trans hPreI.2.2.2.2.1]
              refine FC.Head.head_wp_store rfl (by erw [bv64_mul8_comm dis.wl.length]; rfl)
                (rtC0Inv_store_work hIdxWork c (by simpa [sep_assoc] using hmIH.val))
                (fun mI2 hmI2 => ?_)
              let wbI2 := dis.st.workBuf.set dis.wl.length c
              let hlenI2 : wbI2.length = dis.st.hdr.s_work_cap.toNat := by
                simpa [wbI2] using dis.st.workLen
              have hmI2H : Hide ((rtC0Inv rt (RtC0State.withWorkBuf dis.st wbI2 hlenI2) ⋆
                  lcnfHeap dis.curObjs ⋆ R) mI2) := ⟨by simpa [sep_assoc] using hmI2⟩
              clear hmI2
              sym =>
                fsteps_nogrp
                ftactic =>
                  erw [bv64_ofNat_add1 dis.wl.length]
                  rw [← show (dis.wl ++ [c]).length = dis.wl.length + 1 by simp]
                  exact hJoin2H.val ⟨_, dis.curObjs, dis.wl ++ [c], dis.i + 1⟩ mI2
                    ⟨rfl, hPush wbI2 hlenI2 mI2 rfl hmI2H.val⟩
            ftactic =>
              have hCRc1 : dis.curObjs[idxC].rc ≠ 1#32 := fun h =>
                hc (by erw [hdr_rc hwfC, h]; rfl)
              erw [hdr_rc hwfC]
              refine wp_join_state0 (α := DecInnerState)
                (fun disNext mNext => disNext.i = dis.i + 1 ∧ disNext.wl = dis.wl ∧
                  DecInnerInv rt a0 objs st R idxX xAddr len0 disNext mNext)
                (fun Jjoin3 disNext mNext ⟨hiN, hwlN, hInvN⟩ => by
                  dsimp only [wp, vals, Arg.val]; rw [← hwlN]
                  exact hJoin2H.val disNext mNext ⟨hiN, hInvN⟩)
                (fun Jjoin3 hJoin3 => ?_)
              have hJoin3H : Hide (∀ (st_1 : DecInnerState) (m' : Mem 64),
                    st_1.i = dis.i + 1 ∧ st_1.wl = dis.wl ∧
                    DecInnerInv rt a0 objs st R idxX xAddr len0 st_1 m' → Jjoin3 () m') :=
                ⟨hJoin3⟩
              clear hJoin3
              have hlt64 : dis.curObjs[idxC].rc.toNat < 2 ^ 64 :=
                Nat.lt_trans dis.curObjs[idxC].rc.isLt (by decide)
              have hlt := objWf_rc_lt hwfC
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hCGt1 : 1 < dis.curObjs[idxC].rc.toNat := by
                    have h := (by assumption : 1 % 2 ^ 64 < dis.curObjs[idxC].rc.toNat % 2 ^ 64)
                    rwa [Nat.mod_eq_of_lt hlt64] at h
                  refine FC.Head.head_wp_store (lcnfObjHeader_sub1_wf dis.curObjs[idxC] hwfC hCGt1)
                    rfl (hqCAddr ▸ lcnfHeap_store_rc hidxC (dis.curObjs[idxC].rc - 1#32)
                      (hm_heap_left hmIH.val)) (fun mI1 hmI1 => ?_)
                  let curObjs' := dis.curObjs.set idxC
                    (dis.curObjs[idxC].withRc (dis.curObjs[idxC].rc - 1#32))
                  have hmI1' : (rtC0Inv rt dis.st ⋆ lcnfHeap curObjs' ⋆ R) mI1 :=
                    hm_heap_unleft hmI1
                  dsimp only [wp, vals, Arg.val]
                  exact hJoin3H.val ⟨dis.st, curObjs', dis.wl, dis.i + 1⟩ mI1
                    ⟨rfl, rfl, dec_sub1_inv hAllH.val hxI hiLt hidxC hqCAddr hcDef hCGt1 hmI1'⟩
                ftactic =>
                  have hCRc0 : dis.curObjs[idxC].rc = 0#32 := (rc32_toNat_eq_zero_iff _).mp (by
                    have h : ¬ 1 < dis.curObjs[idxC].rc.toNat := by
                      have h0 := (by assumption :
                        ¬ (1 % 2 ^ 64 < dis.curObjs[idxC].rc.toNat % 2 ^ 64))
                      rwa [Nat.mod_eq_of_lt hlt64] at h0
                    have : dis.curObjs[idxC].rc.toNat ≠ 1 :=
                      fun h1 => hCRc1 ((rc32_toNat_eq_one_iff _).mp h1)
                    omega)
                  refine hJoin3H.val ⟨dis.st, dis.curObjs, dis.wl, dis.i + 1⟩ mI ⟨rfl, rfl, ?_⟩
                  refine dec_skip_inv hAllH.val hxI hiLt hcDef
                    (fun y hy hyPos heq => ?_) (fun ox hox hoxPos heq => ?_)
                  · rw [nodup_addr_eq_of_mem hNodupI hy (List.getElem_mem hidxC)
                      (heq.trans hqCAddr.symm), hCRc0] at hyPos
                    exact absurd hyPos (by decide)
                  · obtain ⟨ox0, hox0M, hox0A, _, hrc0⟩ := hRelI _ (List.getElem_mem hidxC)
                    obtain rfl := nodup_addr_eq_of_mem hNodupO hox hox0M
                      (heq.trans (hqCAddr.symm.trans hox0A.symm))
                    rcases hrc0 with ⟨hz, _⟩ | ⟨_, hp, _⟩
                    · rw [hz] at hoxPos; exact absurd hoxPos (by decide)
                    · rw [hCRc0] at hp; exact absurd hp (by decide)
    ftactic =>
      have hcEven : ¬c &&& 1#64 = 0#64 := hc
      refine hJoinH.val ⟨dis.st, dis.curObjs, dis.wl, dis.i + 1⟩ mI ⟨rfl, ?_⟩
      exact dec_skip_inv hAllH.val hxI hiLt hcDef
        (fun y hy _ heq => hcEven ((show y.addr = c from heq) ▸ objWf_addr_even (hWfI y hy)))
        (fun ox hox _ heq => hcEven ((show ox.addr = c from heq) ▸ objWf_addr_even (hWfO ox hox)))

private theorem dec_inner_free_exit_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hFree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec)
    {rt a0 : BitVec 64} {objs : List LcnfObj} {st : RtC0State} {R : Mem 64 → Prop}
    {idxX len0 : Nat} {xAddr : BitVec 64} {dis : DecInnerState} {mI : Mem 64} {J : Cont [i64]}
    (hWfO : ∀ o ∈ objs, o.Wf) (hNodupO : (objs.map LcnfObj.addr).Nodup)
    (hAll : DecInnerInv rt a0 objs st R idxX xAddr len0 dis mI)
    (hxI : idxX < dis.curObjs.length) (hiEq : dis.i = dis.curObjs[idxX].childFields.length)
    (hIH : ∀ (st' : DecState) (m'' : Mem 64), st'.curObjs.length < len0 →
      DecInv rt a0 objs st R st' m'' → J (BitVec.ofNat 64 st'.wl.length, ()) m'') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := []) "lcnf_free_obj" (Arg.var rt, Arg.var xAddr, ()) fun _ =>
        .jump (J, ()).fst
          (Arg.var (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()).fst, ())) mI := by
  have hAllH : Hide (DecInnerInv rt a0 objs st R idxX xAddr len0 dis mI) := ⟨hAll⟩
  rcases hAll with ⟨hlenI, _, _, _, hmI, _, _, _, _, _, ⟨_, _, hxIA, _, _, _, _, _⟩, hWfI, _, _, _,
    _, _, _, _, _, _⟩
  have hwfXI := hWfI _ (List.getElem_mem hxI)
  have hmFocus : (rtC0Inv rt dis.st ⋆ freeObjLayout dis.curObjs[idxX].addr
      dis.curObjs[idxX].totalBytes dis.curObjs[idxX].header ⋆
      (lcnfHeap (dis.curObjs.eraseIdx idxX) ⋆ R)) mI := by
    have hf1 := hm_heap_left hmI
    rw [lcnfHeap_focus dis.curObjs hxI, ← lcnfHeap_eraseIdx] at hf1
    have hf2 : ((freeObjLayout dis.curObjs[idxX].addr dis.curObjs[idxX].totalBytes
          dis.curObjs[idxX].header ⋆ lcnfHeap (dis.curObjs.eraseIdx idxX)) ⋆
        (rtC0Inv rt dis.st ⋆ R)) mI :=
      sep_mono (fun _ h => sep_mono (fun _ h0 => lcnfObjMem_to_freeObjLayout hwfXI h0) h) hf1
    exact sep_cast hf2 (by ac_rfl)
  rw [← hxIA]; simp only [wp]
  refine ⟨(fun _ m' => J (BitVec.ofNat 64 dis.wl.length, ()) m'), X,
    hFree (rt, dis.curObjs[idxX].addr, ()) mI _ X ?_, (fun _ _ hp => hp), (fun _ _ _ _ hx => hx)⟩
  simp only [lcnfFreeObjSpec,
    show (dis.curObjs[idxX].addr &&& 1#64 ≠ 0#64) = False by simp [objWf_addr_even hwfXI],
    ↓reduceIte]
  refine ⟨dis.st, dis.curObjs[idxX].header, dis.curObjs[idxX].totalBytes,
    lcnfHeap (dis.curObjs.eraseIdx idxX) ⋆ R, hwfXI.1, hwfXI.2.1,
    hwfXI.2.2.2.2.2.2.1, hwfXI.2.2.2.2.2.2.2.1, hwfXI.2.2.2.2.2.2.2.2.1, hmFocus,
    fun st' m' hM' hR' hW' hm' => hIH ⟨st', dis.curObjs.eraseIdx idxX, dis.wl⟩ m'
      (by rw [List.length_eraseIdx_of_lt hxI, hlenI]; omega)
      (dec_free_inv hNodupO hWfO hAllH.val hxI hiEq hM' hR' hW'
        (by simpa only [sep_assoc] using hm'))⟩

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_dec_ref_cold`. -/
public theorem lcnf_dec_ref_cold_wp (Γ : Env)
    (hFree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec) :
    ∀ (xs : Tup Val lcnf_dec_ref_cold.as) (m : Mem 64)
      (Q : Post lcnf_dec_ref_cold.rs) (X : XPost),
    lcnfDecRefColdSpec xs m Q X → Func.wp Γ lcnf_dec_ref_cold.body xs m Q X := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q X hspec
  dsimp only [lcnf_dec_ref_cold, lcnf_dec_ref_cold_body, Func.wp] at Q ⊢
  dsimp only [lcnfDecRefColdSpec] at hspec
  rcases hspec with ⟨hEven, st, objs, R, hCap, hm, ⟨obj0, ho0, had0, hrc0⟩, hWfO, hClosedO,
    hRcSound, hCont⟩
  have hNodupO := lcnfHeap_nodup_addrs (hm_heap_left hm)
  obtain ⟨idx0, hidx0, rfl⟩ := List.mem_iff_getElem.mp ho0
  subst had0
  have hmF := rtC0Inv_focus_hdr (R := lcnfHeap objs ⋆ R) (by rw [← sep_assoc]; exact hm)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      exfalso; exact workCap_ne_zero_of_lt hidx0 hCap (by
        have := congrArg BitVec.toNat hc
        simpa using this)
    ftactic =>
      rename_i m1p hm1p _
      let st1 := RtC0State.withColdDecsInc st
      have hWork0 : 0 < st1.workBuf.length := by rw [st1.workLen]; change 0 < st.workCap; omega
      simp only [toRtHdrRec_set_s_st_cold_decs] at hm1p
      have hmWork1 : (rtC0Inv rt st1 ⋆ (lcnfHeap objs ⋆ R)) m1p := by
        apply rtC0Inv_withHdr_rec (st := st)
        rw [sep_assoc]; exact hm1p
      clear hm1p
      refine FC.Head.head_wp_store rfl
        (by simp [st1, RtC0State.withColdDecsInc, RtC0State.withColdDecs])
        (rtC0Inv_store_work hWork0 objs[idx0].addr hmWork1) (fun m2 hm2 => ?_)
      let wb2 := st1.workBuf.set 0 objs[idx0].addr
      let st2 := RtC0State.withWorkBuf st1 wb2 (by simpa [wb2] using st1.workLen)
      have hm2' : (rtC0Inv rt st2 ⋆ lcnfHeap objs ⋆ R) m2 := by simpa [sep_assoc] using hm2
      clear hm2
      refine rt_wp_while_state1 (fun ds : DecState => BitVec.ofNat 64 ds.wl.length)
        (fun ds : DecState => ds.curObjs.length) (DecInv rt objs[idx0].addr objs st R)
        (fun J hJ => ?_) (fun J ds mL hInv hIH => ?_)
      · dsimp only [wp, vals, Arg.val]
        exact hJ ⟨st2, objs, [objs[idx0].addr]⟩ m2
          (dec_init_inv hidx0 hCap hrc0 hWfO hClosedO hNodupO hRcSound hWork0 hm2')
      · have hInvH : Hide (DecInv rt objs[idx0].addr objs st R ds mL) := ⟨hInv⟩
        rcases hInv with ⟨hlenLe, hPreL, hRemL, hmL, hClosedL, hNodupL, hWlCap, hWlNodup, hWlTake,
          hWfL, hPersL, hWlMem, hRcL, hRelL, hZeroL, hExactL, hFreeL, hWlReach⟩
        have hWlLt64 : ds.wl.length < 2 ^ 64 := Nat.lt_of_le_of_lt hWlCap ds.st.hdr.s_work_cap.isLt
        have hmLH : Hide ((rtC0Inv rt ds.st ⋆ lcnfHeap ds.curObjs ⋆ R) mL) := ⟨hmL⟩
        clear hmL
        sym =>
          fsteps_nogrp
          ftactic =>
            have hWlPos : 0 < ds.wl.length := by rw [Nat.mod_eq_of_lt hWlLt64] at hc; omega
            have hWlNe : ds.wl ≠ [] := List.ne_nil_of_length_pos hWlPos
            let sp' := ds.wl.length - 1
            let xAddr := ds.wl[sp']; let wl' := ds.wl.take sp'
            have hWlSplit : wl' ++ [xAddr] = ds.wl := nodup_take_last hWlNe
            have hXNotIn : xAddr ∉ wl' := mem_not_in_take_last hWlNe hWlNodup
            have hNodupWl' : wl'.Nodup := (List.nodup_append.mp (hWlSplit ▸ hWlNodup)).1
            have hTake' : ds.st.workBuf.take sp' = wl' := by
              calc ds.st.workBuf.take sp' = (ds.st.workBuf.take ds.wl.length).take sp' := by
                      rw [List.take_take, Nat.min_eq_left (by omega)]
                _ = wl' := by rw [hWlTake]
            have hXInWl : xAddr ∈ ds.wl := List.getElem_mem _
            obtain ⟨oxX, hxLM, hxLA, hxLRc1⟩ := hWlMem xAddr hXInWl
            obtain ⟨idxX, hxC, rfl⟩ := List.mem_iff_getElem.mp hxLM
            have hxWf := hWfL _ (List.getElem_mem hxC)
            have hxNz : ds.curObjs[idxX].rc ≠ 0#32 := by simp [hxLRc1]
            have hNpTot0 : nonPersistRefs ds.curObjs ds.curObjs[idxX].addr = 0 := by
              have := hRcL _ (List.getElem_mem hxC) (by simp [hxLRc1])
              simp only [hxLA ▸ hXInWl, ↓reduceIte, hxLRc1] at this
              have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; omega
            have hNpErase0 :
                nonPersistRefs (ds.curObjs.eraseIdx idxX) ds.curObjs[idxX].addr = 0 := by
              have := nonPersistRefs_focus ds.curObjs hxC ds.curObjs[idxX].addr
              simp only [hxNz, ↓reduceIte] at this; omega
            have hXNotInCf := nonPersistRefs_eq_zero_imp ds.curObjs ds.curObjs[idxX].addr hNpTot0
              ds.curObjs[idxX] (List.getElem_mem hxC) hxNz
            have hSpWork : sp' < ds.st.workBuf.length := by
              rw [ds.st.workLen]; change sp' < ds.st.workCap; omega
            have hWorkAtSp : ds.st.workBuf[sp'] = ds.curObjs[idxX].addr :=
              (workBuf_pop_eq ds.st.workBuf ds.wl hWlTake (by rw [ds.st.workLen]; exact hWlCap)
                (by omega)).trans hxLA.symm
            erw [bv64_sub1_mul8 hWlPos hWlLt64]
            rw [show st.hdr.s_work = ds.st.hdr.s_work from hPreL.2.2.2.2.1]
            have hloadWork : loadVal mL i64 (ds.st.hdr.s_work + BitVec.ofNat 64 (8 * sp')) =
                some ds.curObjs[idxX].addr := by
              simpa only [hWorkAtSp] using rtC0Inv_load_work hSpWork
                (by simpa [sep_assoc] using hmLH.val)
            refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ ds.curObjs[idxX].addr hloadWork ?_
            refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ ds.curObjs[idxX].header
              (lcnfHeap_load_header hxC (hm_heap_left hmLH.val)) ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                have hOfSub1 : BitVec.ofNat 64 ds.wl.length - 1#64 = BitVec.ofNat 64 sp' :=
                  bv64_ofNat_sub1 hWlPos hWlLt64
                let len0 := ds.curObjs.length
                refine wp_join_state (fun _ : Unit =>
                    (BitVec.ofNat 64 ds.curObjs[idxX].childFields.length,
                      objFieldsOff ds.curObjs[idxX], ()))
                  (fun _ m' => m' = mL) (fun _ _ m' hmEq => ?_) (fun K hK => ?_)
                · subst hmEq
                  refine rt_wp_while_state
                    (fun dis : DecInnerState =>
                      (BitVec.ofNat 64 dis.wl.length, BitVec.ofNat 64 dis.i, ()))
                    (fun dis : DecInnerState => ds.curObjs[idxX].childFields.length - dis.i)
                    (DecInnerInv rt objs[idx0].addr objs st R idxX ds.curObjs[idxX].addr len0)
                    (fun L hL => ?_) (fun L dis mI hInvI hIL => ?_)
                  · dsimp only [wp, vals, Arg.val]; erw [hOfSub1]
                    have hWl'Len : wl'.length = sp' := by dsimp [wl']; rw [List.length_take]; omega
                    rw [← hWl'Len]
                    exact hL ⟨ds.st, ds.curObjs, wl', 0⟩ m'
                      (dec_inner_init_inv hNodupO hInvH.val hxC hxLA hxLRc1 hWlSplit hXNotIn
                        hNodupWl' hWl'Len hTake' hXInWl hNpErase0 hXNotInCf)
                  · have hAllH : Hide (DecInnerInv rt objs[idx0].addr objs st R idxX
                        ds.curObjs[idxX].addr len0 dis mI) := ⟨hInvI⟩
                    rcases hInvI with ⟨_, _, _, _, hmI, _, _, _, _, _,
                      ⟨hxI, hiLen, hxIA, _, _, _, _, _⟩, hWfI, _, _, _, hRelI, _, _, _, _, _⟩
                    have hwfXI := hWfI _ (List.getElem_mem hxI)
                    have hiLt64 : dis.i < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt hiLen (objWf_childFields_lt hwfXI)
                    have hcfLenLt64 : dis.curObjs[idxX].childFields.length < 2 ^ 64 :=
                      objWf_childFields_lt hwfXI
                    have hxICf : dis.curObjs[idxX].childFields = ds.curObjs[idxX].childFields := by
                      obtain ⟨oxX, _, hoxaX, hsameX, _⟩ := hRelI _ (List.getElem_mem hxI)
                      obtain ⟨ox0, _, hoxa0, hsame0, _⟩ := hRelL _ (List.getElem_mem hxC)
                      have := nodup_addr_eq_of_mem hNodupO ‹_› ‹_›
                        (hoxaX.trans hxIA |>.trans hoxa0.symm)
                      rw [SameNonRc.childFields_eq hsameX, this, SameNonRc.childFields_eq hsame0]
                    have hmIH : Hide ((rtC0Inv rt dis.st ⋆ lcnfHeap dis.curObjs ⋆ R) mI) := ⟨hmI⟩
                    clear hmI
                    rw [← hxICf]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hiLt : dis.i < dis.curObjs[idxX].childFields.length := by
                          rw [Nat.mod_eq_of_lt hiLt64, Nat.mod_eq_of_lt hcfLenLt64] at hc; exact hc
                        let c := dis.curObjs[idxX].childFields[dis.i]
                        erw [bv64_8_mul dis.i]
                        have hloadC : loadVal mI i64 (dis.curObjs[idxX].addr +
                            objFieldsOff dis.curObjs[idxX] +
                            BitVec.ofNat 64 (8 * dis.i)) = some c :=
                          lcnfHeap_load_child hxI hwfXI (hm_heap_left hmIH.val) hiLt
                        have hxIOff : objFieldsOff dis.curObjs[idxX] =
                            objFieldsOff ds.curObjs[idxX] := by
                          obtain ⟨oxX, _, hoxaX, hsameX, _⟩ := hRelI _ (List.getElem_mem hxI)
                          obtain ⟨ox0, _, hoxa0, hsame0, _⟩ := hRelL _ (List.getElem_mem hxC)
                          have := nodup_addr_eq_of_mem hNodupO ‹_› ‹_›
                            (hoxaX.trans hxIA |>.trans hoxa0.symm)
                          simp [objFieldsOff, hsameX.2.2.2.1, this, hsame0.2.2.2.1]
                        rw [hxIOff, hxIA] at hloadC
                        refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ c hloadC ?_
                        refine wp_join_state1
                          (fun disNext : DecInnerState => BitVec.ofNat 64 disNext.wl.length)
                          (fun disNext mNext => disNext.i = dis.i + 1 ∧
                            DecInnerInv rt objs[idx0].addr objs st R idxX ds.curObjs[idxX].addr len0
                              disNext mNext)
                          (fun Jjoin disNext mNext ⟨hiNext, hInvNext⟩ => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                erw [bv64_ofNat_add1 dis.i]; rw [← hiNext]
                                exact hIL disNext mNext (by rw [hiNext, ← hxICf]; omega) hInvNext)
                          (fun Jjoin hJoin => dec_inner_child_step_wp hCap hWfO hNodupO hPreL
                            hAllH.val hxI hiLt rfl hJoin)
                      ftactic =>
                        have hiEq : dis.i = dis.curObjs[idxX].childFields.length := by
                          rw [Nat.mod_eq_of_lt hiLt64, Nat.mod_eq_of_lt hcfLenLt64] at hc; omega
                        exact dec_inner_free_exit_wp hFree hWfO hNodupO hAllH.val hxI hiEq hIH
                · exact tag_dispatch_wp hxC hxWf (hm_heap_left hmLH.val) _ (hK () mL rfl)
          ftactic =>
            have hWl0 : ds.wl = [] := List.eq_nil_of_length_eq_zero (by
              change ¬ 0 < ds.wl.length % 2 ^ 64 at hc
              rw [Nat.mod_eq_of_lt hWlLt64] at hc; omega)
            exact hCont ds.st ds.curObjs mL hPreL hRemL
              (dec_rel_of_inv ⟨objs[idx0], List.getElem_mem hidx0, rfl, hrc0⟩ hNodupO hWfO hClosedO
                hInvH.val hWl0) hmLH.val

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
