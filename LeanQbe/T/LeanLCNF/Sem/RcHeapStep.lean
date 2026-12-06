/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.Perceus4
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers

/-!
# Shared Perceus Heap-Lens Preservation & Invariant Bundle (`Sem.RcHeapStep`)

Deduplicates `objs.set` and `objs.eraseIdx` heap-invariant preservation proofs across
`PerceusDel`, `PerceusMut1`, `PerceusMut`, `PerceusDec`, and `PerceusLet*`:
1. `PerceusCoreInv`: bundled core invariant (`RcInv`, `CleanVars`, `ParentsOwned`, `NoRcCorrect`,
   `ParentChildBacked`, `SharedTargetsHeap`, `HandlesInHeap`, `EntryPres`).
2. `objs.set idx o'` preservation: `heapClean_set_obj`, `nonPersistRefs_set_same`,
   `handlesRcSound_set_same_rc`, `backed_set_same_rc`, `resStateInv_set_le_rc`,
   `obj_set_mem_of_ne`, `obj_set_pres_of_ne`, `obj_set_pres_all`.
3. `objs.eraseIdx idx` preservation: `map_eraseIdx`, `heapClean_eraseIdx`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public section

/-! ## 1. Bundled Core Invariant (`PerceusCoreInv`) -/

/-- Core invariant tuple preserved by Perceus simulation steps. -/
structure PerceusCoreInv (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (rf : RcFrame) (σ : HState) : Prop where
  rcInv : RcInv rt rf σ
  clean : CleanVars rf.ctx
  po : ParentsOwned rf.ctx
  norc : NoRcCorrect rf.ctx
  pcb : ParentChildBacked rf σ.objs
  sth : SharedTargetsHeap rf
  hih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs
  epres : EntryPres rf0 σ0 rf σ

/-! ## 2. `objs.set` Heap-Lens Preservation Helpers -/

theorem obj_set_mem_of_ne {objs : List LcnfObj} {idx : Nat} (hidx : idx < objs.length)
    (o' : LcnfObj) {q : LcnfObj} (hq : q ∈ objs) (hqne : q.addr ≠ objs[idx].addr) :
    q ∈ objs.set idx o' := by
  obtain ⟨j, hj, hgetj⟩ := obj_mem_idx hq
  exact (list_mem_set_iff hidx).mpr
    (Or.inr ⟨j, hj, fun h => by subst h; exact hqne (congrArg LcnfObj.addr hgetj.symm), hgetj⟩)

theorem obj_set_pres_of_ne {objs : List LcnfObj} {idx : Nat} (hidx : idx < objs.length)
    (o' : LcnfObj) :
    ∀ q ∈ objs, q.Wf → q.addr ≠ objs[idx].addr → ∃ q' ∈ objs.set idx o', ObjDataEq q q' :=
  fun q hq hqwf hqne => ⟨q, obj_set_mem_of_ne hidx o' hq hqne, objDataEq_refl q hqwf⟩

theorem obj_set_pres_all {objs : List LcnfObj} {idx : Nat} (hidx : idx < objs.length)
    {o' : LcnfObj} (ho'a : o'.addr = objs[idx].addr) (ho'rc : o'.rc = objs[idx].rc)
    (ho'ch : o'.childFields = objs[idx].childFields) :
    ∀ q ∈ objs, q.Wf → (fun _ : BitVec 64 => True) q.addr →
      ∃ q' ∈ objs.set idx o', q'.addr = q.addr ∧ q'.rc = q.rc ∧ q'.childFields = q.childFields := by
  intro q hq _ _
  obtain ⟨j, hj, hgetj⟩ := obj_mem_idx hq
  by_cases hjx : j = idx
  · subst hjx
    exact ⟨o', (list_mem_set_iff hidx).mpr (Or.inl rfl),
      ho'a.trans (congrArg LcnfObj.addr hgetj),
      ho'rc.trans (congrArg LcnfObj.rc hgetj),
      ho'ch.trans (congrArg LcnfObj.childFields hgetj)⟩
  · exact ⟨q, (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hjx, hgetj⟩), rfl, rfl, rfl⟩

theorem heapClean_set_obj {rt : BitVec 64} {σ : HState} (hheap : HeapClean rt σ)
    {idx : Nat} (hidx : idx < σ.objs.length) {o' : LcnfObj}
    (ho'w : o'.Wf) (ho'a : o'.addr = σ.objs[idx].addr) (ho'rc : o'.rc.toNat < 2 ^ 31 - 1)
    (hch : ∀ f ∈ o'.childFields, f &&& 1#64 = 0#64 → ∃ q ∈ σ.objs, q.addr = f) :
    HeapClean rt
      { st := σ.st, objs := σ.objs.set idx o', scr := σ.scr, scrLimbs := σ.scrLimbs } := by
  obtain ⟨⟨hbn, hwf_all, hclosed, hcap, hrc_all⟩, hnodup_objs⟩ := hheap
  have hnodup' : ((σ.objs.set idx o').map LcnfObj.addr).Nodup := by
    rw [list_map_addr_set_eq hidx ho'a]
    exact hnodup_objs
  have hwf' : ∀ q ∈ σ.objs.set idx o', q.Wf := by
    intro q hq
    rw [list_mem_set_iff hidx] at hq
    rcases hq with rfl | ⟨j, hj, _, rfl⟩
    · exact ho'w
    · exact hwf_all _ (List.getElem_mem hj)
  have hmem_addr : ∀ f, (∃ q ∈ σ.objs, q.addr = f) → ∃ t ∈ σ.objs.set idx o', t.addr = f := by
    rintro f ⟨q, hq, rfl⟩
    obtain ⟨k, hk, hgetk⟩ := obj_mem_idx hq
    by_cases hkx : k = idx
    · subst hkx
      exact ⟨o', (list_mem_set_iff hidx).mpr (Or.inl rfl), ho'a.trans (congrArg LcnfObj.addr hgetk)⟩
    · exact ⟨q, (list_mem_set_iff hidx).mpr (Or.inr ⟨k, hk, hkx, hgetk⟩), rfl⟩
  have hclosed' : lcnfHeapClosed (σ.objs.set idx o') := by
    intro q hq f hf hevf
    rw [list_mem_set_iff hidx] at hq
    rcases hq with rfl | ⟨j, hj, _, rfl⟩
    · exact hmem_addr f (hch f hf hevf)
    · exact hmem_addr f (hclosed _ (List.getElem_mem hj) f hf hevf)
  have hcap' : (σ.objs.set idx o').length ≤ σ.st.workCap := by simpa using hcap
  have hrc' : ∀ q ∈ σ.objs.set idx o', q.rc.toNat < 2 ^ 31 - 1 := by
    intro q hq
    rw [list_mem_set_iff hidx] at hq
    rcases hq with rfl | ⟨j, hj, _, rfl⟩
    · exact ho'rc
    · exact hrc_all _ (List.getElem_mem hj)
  exact ⟨⟨hbn, hwf', hclosed', hcap', hrc'⟩, hnodup'⟩

theorem nonPersistRefs_set_same {objs : List LcnfObj} {idx : Nat} (hidx : idx < objs.length)
    {o' : LcnfObj} (hrc0 : o'.rc = 0#32 ↔ objs[idx].rc = 0#32)
    (hch : ∀ a, List.count a o'.childFields = List.count a objs[idx].childFields) :
    ∀ a, nonPersistRefs (objs.set idx o') a = nonPersistRefs objs a := by
  intro a
  have hidx' : idx < (objs.set idx o').length := by simp [hidx]
  have h1 := nonPersistRefs_focus (objs.set idx o') hidx' a
  have h2 := nonPersistRefs_focus objs hidx a
  have hget : (objs.set idx o')[idx] = o' := by simp
  have her : (objs.set idx o').eraseIdx idx = objs.eraseIdx idx := by
    simp [List.eraseIdx_set_eq]
  rw [hget, her] at h1
  by_cases hrc : objs[idx].rc = 0#32
  · have hrc' : o'.rc = 0#32 := hrc0.mpr hrc
    simp only [hrc, hrc', ite_true] at h1 h2
    omega
  · have hrc' : o'.rc ≠ 0#32 := fun h => hrc (hrc0.mp h)
    simp only [hrc, hrc', ite_false, hch a] at h1 h2
    omega

theorem handlesRcSound_set_same_rc {hs : List (BitVec 64)} {objs : List LcnfObj}
    (hsound : HandlesRcSound hs objs)
    {idx : Nat} (hidx : idx < objs.length) {o' : LcnfObj}
    (ho'a : o'.addr = objs[idx].addr) (ho'rc : o'.rc = objs[idx].rc)
    (hnpre : ∀ a, nonPersistRefs (objs.set idx o') a = nonPersistRefs objs a)
    (h0ch : o'.rc = 0#32 → o'.childFields = objs[idx].childFields) :
    HandlesRcSound hs (objs.set idx o') := by
  refine ⟨?_, ?_⟩
  · intro p hp hp0 f hf hevf
    rw [list_mem_set_iff hidx] at hp
    have hstep0 : ∀ q ∈ objs, q.rc = 0#32 →
        ∃ t ∈ objs.set idx o', t.addr = q.addr ∧ t.rc = 0#32 := by
      intro q hq hq0
      obtain ⟨k, hk, hgetk⟩ := obj_mem_idx hq
      by_cases hkx : k = idx
      · subst hkx
        exact ⟨o', (list_mem_set_iff hidx).mpr (Or.inl rfl),
          ho'a.trans (congrArg LcnfObj.addr hgetk),
          ho'rc.trans (hgetk ▸ hq0)⟩
      · exact ⟨q, (list_mem_set_iff hidx).mpr (Or.inr ⟨k, hk, hkx, hgetk⟩), rfl, hq0⟩
    rcases hp with rfl | ⟨j, hj, _, rfl⟩
    · have ho0 : objs[idx].rc = 0#32 := ho'rc.symm.trans hp0
      have hf' : f ∈ objs[idx].childFields := (h0ch hp0) ▸ hf
      obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 _ (List.getElem_mem hidx) ho0 f hf' hevf
      obtain ⟨t, ht, hta, ht0⟩ := hstep0 q hq hq0
      exact ⟨t, ht, hta.trans hqa, ht0⟩
    · obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 _ (List.getElem_mem hj) hp0 f hf hevf
      obtain ⟨t, ht, hta, ht0⟩ := hstep0 q hq hq0
      exact ⟨t, ht, hta.trans hqa, ht0⟩
  · intro y hy hypos
    rw [hnpre y.addr]
    rw [list_mem_set_iff hidx] at hy
    rcases hy with rfl | ⟨j, hj, _, rfl⟩
    · rw [ho'rc] at hypos
      rw [ho'a, ho'rc]
      exact hsound.2 _ (List.getElem_mem hidx) hypos
    · exact hsound.2 _ (List.getElem_mem hj) hypos

theorem resStateInv_set_le_rc {σ : HState} {rem wr rcr : Nat}
    (hres : ResStateInv σ rem wr rcr) {idx : Nat} (hidx : idx < σ.objs.length)
    {o' : LcnfObj} (hrc : o'.rc.toNat ≤ σ.objs[idx].rc.toNat) :
    ResStateInv { st := σ.st, objs := σ.objs.set idx o', scr := σ.scr, scrLimbs := σ.scrLimbs }
      rem wr rcr := by
  refine ⟨hres.1, by simpa using hres.2.1, ?_⟩
  have hle : maxObjRc (σ.objs.set idx o') ≤ maxObjRc σ.objs := by
    apply maxObjRc_set_le
    intro _
    exact hrc
  have hmax : Nat.max 1 (maxObjRc (σ.objs.set idx o')) ≤ Nat.max 1 (maxObjRc σ.objs) :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hle (Nat.le_max_right _ _)⟩
  have := hres.2.2
  dsimp only
  omega

theorem backed_set_same_rc {objs : List LcnfObj} {rs : List (BitVec 64)}
    {idx : Nat} (hidx : idx < objs.length) {o' : LcnfObj}
    (hwf : ∀ q ∈ objs, q.Wf)
    (ho'a : o'.addr = objs[idx].addr) (ho'rc : o'.rc = objs[idx].rc)
    (ho'ch : o'.childFields = objs[idx].childFields) :
    ∀ a, Backed objs rs a → Backed (objs.set idx o') rs a := by
  intro a hb
  exact backed_mono_heap (obj_set_pres_all hidx ho'a ho'rc ho'ch)
    (fun _ _ _ _ _ _ _ => trivial) hwf (fun _ hr => ⟨hr, trivial⟩) trivial hb

/-! ## 3. `objs.eraseIdx` Heap-Lens Preservation Helpers -/

theorem map_eraseIdx {α β : Type} (f : α → β) (xs : List α) (idx : Nat) :
    (xs.eraseIdx idx).map f = (xs.map f).eraseIdx idx := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ i => simp [List.eraseIdx_cons_succ, ih i]

theorem heapClean_eraseIdx {rt : BitVec 64} {σ : HState} (hheap : HeapClean rt σ)
    {idx : Nat} (hidx : idx < σ.objs.length)
    {st' : RtC0State} (hmeta : st'.PreservesMeta σ.st)
    (hchild_ne : ∀ q ∈ σ.objs, q.Wf → q.addr ≠ σ.objs[idx].addr →
      ∀ f ∈ q.childFields, f &&& 1#64 = 0#64 → f ≠ σ.objs[idx].addr) :
    HeapClean rt
      { st := st', objs := σ.objs.eraseIdx idx, scr := σ.scr, scrLimbs := σ.scrLimbs } := by
  obtain ⟨⟨hbn, hwf_all, hclosed, hcap, hrc_all⟩, hnodup_objs⟩ := hheap
  let objs' := σ.objs.eraseIdx idx
  have hbn' : BigNumRtWf rt st' σ.scr σ.scrLimbs := bigNumRtWf_of_preservesMeta hbn hmeta
  have hnodup' : (objs'.map LcnfObj.addr).Nodup := by
    rw [show objs' = σ.objs.eraseIdx idx from rfl, map_eraseIdx]
    exact list_nodup_eraseIdx hnodup_objs idx
  have hwf' : ∀ q ∈ objs', q.Wf := fun q hq =>
    hwf_all q (mem_of_mem_eraseIdx_nodup hnodup_objs hidx hq).1
  have hclosed' : lcnfHeapClosed objs' := by
    intro q hq f hf hevf
    obtain ⟨hq_old, hq_ne⟩ := mem_of_mem_eraseIdx_nodup hnodup_objs hidx hq
    have hne : f ≠ σ.objs[idx].addr := hchild_ne q hq_old (hwf_all q hq_old) hq_ne f hf hevf
    obtain ⟨t, ht, hta⟩ := hclosed q hq_old f hf hevf
    exact ⟨t, mem_eraseIdx_of_addr_ne hidx ht (hta.symm ▸ hne), hta⟩
  have hcap' : objs'.length ≤ st'.workCap := by
    have hlen : objs'.length ≤ σ.objs.length := by simp [objs', List.length_eraseIdx, hidx]
    have hwc : st'.workCap = σ.st.workCap := by simp [RtC0State.workCap, hmeta.2.2.2.2.2.1]
    omega
  have hrc' : ∀ q ∈ objs', q.rc.toNat < 2 ^ 31 - 1 := fun q hq =>
    hrc_all q (mem_of_mem_eraseIdx_nodup hnodup_objs hidx hq).1
  exact ⟨⟨hbn', hwf', hclosed', hcap', hrc'⟩, hnodup'⟩

end

end LeanQbe.T.LeanLCNF.Sem
