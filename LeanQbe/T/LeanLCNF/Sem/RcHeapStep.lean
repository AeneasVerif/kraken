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

/-! ## 1. Bundled Invariants (`PerceusCoreInv`, `PerceusInv`, `PerceusResInv`) -/

/-- Every live exclusive non-scalar non-persistent `.ctor` in `rf.envP` is an even heap pointer
    in `rf.envH`. -/
@[expose] public def ExclCtorHeap (rf : RcFrame) : Prop :=
  ∀ v ∈ rf.ctx.vars, v.isLive = true → v.excl = true → v.noRc = false →
    v.persistent = false → ∀ cidx fs sc, rf.envP v.id = some (.ctor cidx fs sc) →
      ∃ bv, rf.envH v.id = some (v.ty, .i64 bv) ∧ bv &&& 1#64 = 0#64

/-- Well-formedness of the partial scalar-initialization shadow mask `sm`: unique variable keys. -/
@[expose] public def ShadowSmWf (sm : List (Nat × Nat × List Bool)) : Prop :=
  (sm.map Prod.fst).Nodup

/-- Scalar shadow agreement: unmasked live vars have `ρP = envP`; partially initialized exclusive
    ctors have matching prefix scalar bytes on all `true` mask bits. -/
@[expose] public def ShadowOk (sm : List (Nat × Nat × List Bool)) (ctx : RcCtx)
    (ρP envP : PValEnv) : Prop :=
  ∀ v ∈ ctx.vars, v.isLive = true →
    if isVarScalarInit sm v.id then ρP v.id = envP v.id
    else
      ∃ sz m, sm.find? (·.1 == v.id) = some (v.id, sz, m) ∧
        ∃ cidx fs pscal hscal,
          ρP v.id = some (.ctor cidx fs pscal) ∧
          envP v.id = some (.ctor cidx fs hscal) ∧
          pscal.length = m.length ∧ hscal.length = m.length ∧ fs.length = sz ∧
          ∀ i, i < m.length → m[i]! = true → pscal[i]? = hscal[i]?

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

/-- Full Perceus simulation invariant bundle over `(sm, ρP, rf, σ)`. -/
structure PerceusInv (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (sm : List (Nat × Nat × List Bool)) (ρP : PValEnv) (rf : RcFrame) (σ : HState) : Prop where
  core : PerceusCoreInv rt rf0 σ0 rf σ
  sbp : SharedBoolPreds rf.ctx
  excl : ExclCtorHeap rf
  smWf : ShadowSmWf sm
  shadow : ShadowOk sm rf.ctx ρP rf.envP

/-- Resource-aware Perceus simulation invariant bundle (`PerceusInv` + `ResStateInv`). -/
structure PerceusResInv (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (sm : List (Nat × Nat × List Bool)) (ρP : PValEnv) (rf : RcFrame) (σ : HState)
    (rem wr rcr : Nat) : Prop where
  inv : PerceusInv rt rf0 σ0 sm ρP rf σ
  res : ResStateInv σ rem wr rcr

namespace PerceusCoreInv

theorem heap {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    (h : PerceusCoreInv rt rf0 σ0 rf σ) : HeapClean rt σ := h.rcInv.1

theorem nodup {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    (h : PerceusCoreInv rt rf0 σ0 rf σ) : (rf.ctx.vars.map RcVar.id).Nodup := h.rcInv.2.1

end PerceusCoreInv

namespace PerceusInv

theorem rcInv {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    RcInv rt rf σ := h.core.rcInv
theorem clean {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    CleanVars rf.ctx := h.core.clean
theorem po {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    ParentsOwned rf.ctx := h.core.po
theorem norc {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    NoRcCorrect rf.ctx := h.core.norc
theorem pcb {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    ParentChildBacked rf σ.objs := h.core.pcb
theorem sth {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    SharedTargetsHeap rf := h.core.sth
theorem hih {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs := h.core.hih
theorem epres {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    EntryPres rf0 σ0 rf σ := h.core.epres
theorem sbv {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    SharedBoolVars rf.ctx := sharedBoolPreds_vars h.sbp
theorem heap {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    HeapClean rt σ := h.core.rcInv.1
theorem nodup {rt rf0 σ0 sm ρP rf σ} (h : PerceusInv rt rf0 σ0 sm ρP rf σ) :
    (rf.ctx.vars.map RcVar.id).Nodup := h.core.rcInv.2.1

end PerceusInv

theorem shadowSmWf_filter {sm : List (Nat × Nat × List Bool)}
    (hsm : ShadowSmWf sm) (x : Nat) : ShadowSmWf (sm.filter (·.1 != x)) :=
  hsm.sublist ((List.filter_sublist).map Prod.fst)

theorem shadowSmWf_ctorBindMask {sm : List (Nat × Nat × List Bool)}
    (hsm : ShadowSmWf sm) (x : Nat) (ci : LcCtor) : ShadowSmWf (ctorBindMask x ci sm) := by
  unfold ctorBindMask
  by_cases hc : !ci.isScalar && 0 < 8 * ci.usize + ci.ssize
  · simp only [hc, ite_true, ShadowSmWf, List.map_cons, List.nodup_cons]
    refine ⟨?_, shadowSmWf_filter hsm x⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    rw [List.mem_filter] at he
    simp at he
  · simp only [hc]
    exact shadowSmWf_filter hsm x

private theorem filterMap_fst_sublist {α : Type}
    (sm : List (Nat × α)) (f : Nat × α → Option (Nat × α))
    (hf : ∀ e e', f e = some e' → e'.1 = e.1) :
    ((sm.filterMap f).map Prod.fst).Sublist (sm.map Prod.fst) := by
  induction sm with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases ha : f a with
    | none => exact List.Sublist.cons _ ih
    | some a' =>
      simp only [List.map_cons]
      rw [hf a a' ha]
      exact List.Sublist.cons_cons _ ih

theorem shadowSmWf_initScalarBytes {sm : List (Nat × Nat × List Bool)}
    (hsm : ShadowSmWf sm) (x n off nb : Nat) :
    ShadowSmWf (initScalarBytes sm x n off nb) := by
  unfold ShadowSmWf initScalarBytes
  let f : Nat × Nat × List Bool → Option (Nat × Nat × List Bool) := fun e =>
    let (k, sz, m) := e
    if k == x then
      let m' := setBytesTrue m (8 * (n - sz) + off) nb
      if m'.all id then none else some (k, sz, m')
    else some (k, sz, m)
  have hsub := filterMap_fst_sublist sm f (fun ⟨k, sz, m⟩ e' h => by
    dsimp only [f] at h
    by_cases hkx : (k == x) = true
    · simp only [hkx, ite_true] at h
      by_cases hall : (setBytesTrue m (8 * (n - sz) + off) nb).all id = true
      · simp [hall] at h
      · simp [hall] at h; cases h; rfl
    · simp [hkx] at h; cases h; rfl)
  exact hsm.sublist hsub

theorem isVarScalarInit_iff_find_none {sm : List (Nat × Nat × List Bool)} (x : Nat) :
    isVarScalarInit sm x = true ↔ sm.find? (·.1 == x) = none := by
  simp only [isVarScalarInit, List.all_eq_true, List.find?_eq_none, bne_iff_ne, ne_eq,
    beq_iff_eq]

theorem find_some_mem {α : Type} {xs : List α} {p : α → Bool} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?_cons] at h
    cases hp : p x with
    | true =>
      simp only [hp] at h; cases h
      exact ⟨List.mem_cons_self, hp⟩
    | false =>
      simp only [hp] at h
      obtain ⟨hm, hpa⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hpa⟩

theorem find_eq_some_of_mem_nodup {sm : List (Nat × Nat × List Bool)}
    (hsm : ShadowSmWf sm) {x sz : Nat} {m : List Bool} (hm : (x, sz, m) ∈ sm) :
    sm.find? (·.1 == x) = some (x, sz, m) :=
  find?_eq_some_of_nodup_map Prod.fst hsm hm

theorem isVarScalarInit_filter_eq {sm : List (Nat × Nat × List Bool)}
    (x y : Nat) (hne : y ≠ x) :
    isVarScalarInit (sm.filter (·.1 != x)) y = isVarScalarInit sm y := by
  apply Bool.eq_iff_iff.mpr
  simp only [isVarScalarInit, List.all_eq_true, List.mem_filter, bne_iff_ne, ne_eq, and_imp]
  grind

theorem find_filter_eq_of_ne {sm : List (Nat × Nat × List Bool)}
    (x y : Nat) (hne : y ≠ x) :
    (sm.filter (·.1 != x)).find? (·.1 == y) = sm.find? (·.1 == y) := by
  induction sm with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.filter_cons]
    by_cases hex : (e.1 != x) = true
    · simp only [hex, ite_true, List.find?_cons]
      cases h : (e.1 == y) <;> simp [ih]
    · have hex_eq : e.1 = x := by cases h : (e.1 == x) <;> simp_all
      have hne_y : (e.1 == y) = false := beq_false_of_ne (hex_eq ▸ hne.symm)
      simp only [hex, List.find?_cons, hne_y]
      exact ih

theorem varInv_pres_ne {rf rf' : RcFrame} {objs objs' : List LcnfObj} {bv : BitVec 64}
    (hvars : ∀ u ∈ rf.ctx.vars, VarInv u rf objs)
    (hpres_p : ∀ q ∈ objs, q.Wf → q.addr ≠ bv → ∃ q' ∈ objs', ObjDataEq q q')
    (hclosed_p : ∀ q ∈ objs, q.Wf → q.addr ≠ bv →
      ∀ f ∈ q.childFields, f &&& 1#64 = 0#64 → f ≠ bv)
    (hq_mem' : ∀ q ∈ objs, q.addr ≠ bv → q ∈ objs')
    (hback1 : ∀ a, a ≠ bv → Backed objs (frameHandles rf) a → Backed objs' (frameHandles rf') a)
    (hback_eg : ∀ a, a ≠ bv → Backed objs (rf.extH ++ rf.ghostH) a →
      Backed objs' (rf'.extH ++ rf'.ghostH) a)
    (hback_par : ∀ p pv, pv ∈ rf.ctx.vars → pv.id = p → pv.noRc = false →
      pv.persistent = false → (0 < pv.owned ∨ pv.borrowed = true) → ∀ a, a ≠ bv →
      Backed objs ((match rf.envH p with
        | some (_, w) => (match w.toBV64? with | some bp => [bp] | none => [])
        | none => []) ++ (rf.extH ++ rf.ghostH)) a →
      ∃ pv' ∈ rf'.ctx.vars, pv'.id = p ∧ pv'.noRc = false ∧ pv'.persistent = false ∧
        (0 < pv'.owned ∨ pv'.borrowed = true) ∧
        Backed objs' ((match rf'.envH p with
          | some (_, w) => (match w.toBV64? with | some bp => [bp] | none => [])
          | none => []) ++ (rf'.extH ++ rf'.ghostH)) a)
    {u : RcVar} (hu : u ∈ rf.ctx.vars) (hulive : u.isLive = true)
    {u' : RcVar} (hu'id : u'.id = u.id) (hu'ty : u'.ty = u.ty) (hu'no : u'.noRc = u.noRc)
    (hu'pers : u'.persistent = u.persistent) (hu'own : u'.owned = u.owned)
    (hu'excl : u'.excl = u.excl) (hu'bor : u'.borrowed = u.borrowed)
    (hu'par : u'.parent? = u.parent?)
    (hpu : rf'.envP u.id = rf.envP u.id) (hhu : rf'.envH u.id = rf.envH u.id)
    (hne : (!u.ty.isScalar) = true → ∀ w, rf.envH u.id = some (u.ty, w) → w.toBV64? ≠ some bv) :
    VarInv u' rf' objs' := by
  intro _
  obtain ⟨pu, wu, hp, hh, hrep, hnon⟩ := hvars u hu hulive
  have hrep_u : ValRep u'.ty pu wu objs' := by
    rw [hu'ty]
    refine valRep_mono_pred (P := fun a => a ≠ bv) hpres_p hclosed_p hrep ?_
    intro hns bvu hwu _
    have hnsb : (!u.ty.isScalar) = true := by cases h : u.ty.isScalar <;> simp_all
    have := hne hnsb _ (hwu ▸ hh)
    simpa [Word.toBV64?, Word.i64] using this
  refine ⟨pu, wu, by rw [hu'id, hpu, hp], by rw [hu'id, hu'ty, hhu, hh], hrep_u, fun hns => ?_⟩
  have hns_u : ¬u.ty.isScalar = true := hu'ty ▸ hns
  obtain ⟨bvu, hwu, hno_u, hpers_u, hex_u, hbor_u⟩ := hnon hns_u
  have hnsb : (!u.ty.isScalar) = true := by cases h : u.ty.isScalar <;> simp_all
  have hne_bv : bvu ≠ bv := by
    have := hne hnsb _ (hwu ▸ hh)
    simpa [Word.toBV64?, Word.i64] using this
  refine ⟨bvu, hwu, fun h => hno_u (hu'no ▸ h), fun hp hev_u => ?_, fun hexu => ?_, ?_⟩
  · obtain ⟨o_u, ho_u, ho_ua, ho_urc⟩ := hpers_u (hu'pers ▸ hp) hev_u
    exact ⟨o_u, hq_mem' o_u ho_u (ho_ua.symm ▸ hne_bv), ho_ua, ho_urc⟩
  · obtain ⟨hx1, hx2, hx3, hxo⟩ := hex_u (hu'excl ▸ hexu)
    refine ⟨hu'no ▸ hx1, hu'pers ▸ hx2, hu'own ▸ hx3, fun hevu => ?_⟩
    obtain ⟨o_u, ho_u, ho_ua, ho_urc⟩ := hxo hevu
    exact ⟨o_u, hq_mem' o_u ho_u (ho_ua.symm ▸ hne_bv), ho_ua, ho_urc⟩
  · intro hno' hpers' hbor' hevu
    obtain ⟨hbk1, hbk2⟩ := hbor_u (hu'no ▸ hno') (hu'pers ▸ hpers') (hu'bor ▸ hbor') hevu
    refine ⟨hback1 bvu hne_bv hbk1, ?_⟩
    rw [hu'par]
    cases hpar : u.parent? with
    | none =>
      rw [hpar] at hbk2; dsimp only at hbk2
      exact hback_eg bvu hne_bv hbk2
    | some p =>
      rw [hpar] at hbk2; dsimp only at hbk2
      obtain ⟨pv, hpv_m, hpv_id, hpv_no, hpv_ps, hpv_pos, hpv_bk⟩ := hbk2
      exact hback_par p pv hpv_m hpv_id hpv_no hpv_ps hpv_pos bvu hne_bv hpv_bk

theorem entryPres_avoid {rf0 rf rf' : RcFrame} {σ0 σ σ' : HState} {bv : BitVec 64}
    (hepres : EntryPres rf0 σ0 rf σ)
    (hhs_step : HeapStepRel (rf0.extH ++ rf0.ghostH) σ σ')
    (hext : rf'.extH = rf.extH) (hgh : rf'.ghostH = rf.ghostH)
    (hq_mem' : ∀ q ∈ σ.objs, q.addr ≠ bv → q ∈ σ'.objs)
    (hnpre : ∀ a, a ≠ bv → nonPersistRefs σ'.objs a = nonPersistRefs σ.objs a)
    (hlive_eq : ∀ a, IsolatedAddr a rf σ.objs → bv ≠ a →
      ∀ u ∈ rf'.ctx.vars, u.isLive = true → (!u.ty.isScalar) = true →
      ∀ w, rf'.envH u.id = some (u.ty, w) → w.toBV64? ≠ some a)
    (hne_self : ∀ a, IsolatedAddr a rf σ.objs → bv ≠ a) :
    EntryPres rf0 σ0 rf' σ' := by
  obtain ⟨hhs0, hiso0, hext0, hgh0⟩ := hepres
  refine ⟨heapStepRel_trans hhs0 hhs_step, fun a ha hiso_a0 => ?_, hext ▸ hext0, hgh ▸ hgh0⟩
  obtain ⟨⟨hiso_live, hiso_np, o_a, ho_a, ho_awf, ho_aa, ho_arc1⟩, ha_rc1⟩ := hiso0 a ha hiso_a0
  have hne_bv := hne_self a ⟨hiso_live, hiso_np, o_a, ho_a, ho_awf, ho_aa, ho_arc1⟩
  refine ⟨⟨hlive_eq a ⟨hiso_live, hiso_np, o_a, ho_a, ho_awf, ho_aa, ho_arc1⟩ hne_bv,
    by rw [hnpre a hne_bv.symm]; exact hiso_np,
    o_a, hq_mem' o_a ho_a (ho_aa.symm ▸ hne_bv.symm), ho_awf, ho_aa, ho_arc1⟩, ?_⟩
  intro q0 hq0 hqa0
  obtain ⟨q, hq, hdeq, hq1⟩ := ha_rc1 q0 hq0 hqa0
  exact ⟨q, hq_mem' q hq ((hdeq.1.trans hqa0).symm ▸ hne_bv.symm), hdeq, hq1⟩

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
