module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound0
public import LeanQbe.T.LeanLCNF.Sem.LowerSound1c
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3a
import LeanQbe.T.Logic.MemLemmas

/-!
# Global Once-Cell & Persistent Object Preservation (`LowerSound3aOnce`)

Proves `GlobalsPres` preservation for:
* Heap address uniqueness (`hstate_mem_nodup_addr`).
* `HDecN` (`emitDec_wp_once`).
* All Phase-1 `HPrim.wp` primitives allowed under `allowBigNat = true` (`hPrim_wp_globalsPres`),
  without modifying any existing `LowerSound2*` or `LowerSound3a*` modules.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

/-! ## 1. Heap Address Uniqueness & Persistence Helpers -/

private def joinDotCharsOnce : List String → List Char
  | [] => []
  | [s] => s.toList
  | s :: rs => s.toList ++ ['.'] ++ joinDotCharsOnce rs

private theorem splitDot_go_nonempty_once (cs acc : List Char) : splitDot.go cs acc ≠ [] := by
  induction cs generalizing acc with
  | nil => simp [splitDot.go]
  | cons c cs ih =>
    by_cases hc : c = '.'
    · subst hc; simp [splitDot.go]
    · simp only [splitDot.go, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: acc)

private theorem splitDot_go_join_once (cs acc : List Char) :
    joinDotCharsOnce (splitDot.go cs acc) = acc.reverse ++ cs := by
  induction cs generalizing acc with
  | nil => simp [splitDot.go, joinDotCharsOnce]
  | cons c cs ih =>
    by_cases hc : c = '.'
    · subst hc
      simp only [splitDot.go, beq_self_eq_true, ↓reduceIte]
      have hne := splitDot_go_nonempty_once cs []
      cases h : splitDot.go cs [] with
      | nil => exact absurd h hne
      | cons t rs =>
        have ih' := ih []; rw [h] at ih'
        simp only [joinDotCharsOnce, String.toList_ofList, List.append_assoc,
          List.cons_append, List.nil_append] at ih' ⊢
        simp [ih']
    · simp only [splitDot.go, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
      rw [ih (c :: acc)]; simp

private theorem splitDot_inj_once {s1 s2 : String} (h : splitDot s1 = splitDot s2) : s1 = s2 := by
  have h1 := splitDot_go_join_once s1.toList []
  have h2 := splitDot_go_join_once s2.toList []
  simp only [splitDot] at h
  rw [h] at h1
  simp only [List.reverse_nil, List.nil_append] at h1 h2
  exact String.ext (h1.symm.trans h2)

theorem hstate_mem_nodup_addr {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (σ.mem rt ⋆ R) m) : (σ.objs.map LcnfObj.addr).Nodup := by
  rw [hstate_mem_unfold] at hm
  have hm' : (lcnfHeap σ.objs ⋆ (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  exact lcnfHeap_nodup_addrs hm'

private theorem incRcVal_zero : incRcVal 0#32 = 0#32 := by decide
private theorem decNonExclRc_zero : decNonExclRc 0#32 = 0#32 := by decide

private theorem withRc_self (o : LcnfObj) : o.withRc o.rc = o := by
  cases o; rfl

private theorem withRc_self_of_eq {o : LcnfObj} {rc' : BitVec 32} (h : o.rc = rc') :
    o.withRc rc' = o := by
  rw [← h]; exact withRc_self o

private theorem mem_incObjList_ite (ret : BitVec 64) {objs : List LcnfObj} {o : LcnfObj}
    (ho : o ∈ objs) (ho0 : o.rc = 0#32) :
    o ∈ (if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then objs
      else objs.map fun y => if y.addr = ret then y.withRc (incRcVal y.rc) else y) := by
  by_cases hsc : ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc]; exact ho
  · rw [ite_eq_right hsc, List.mem_map]
    refine ⟨o, ho, ?_⟩
    by_cases had : o.addr = ret
    · simp only [had, ↓reduceIte, ho0, incRcVal_zero]; exact withRc_self_of_eq ho0
    · simp [had]

private theorem lcnfObj_eq_of_fields {a b : LcnfObj}
    (h1 : a.addr = b.addr) (h2 : a.rc = b.rc) (h3 : a.csSz = b.csSz) (h4 : a.other = b.other)
    (h5 : a.tag = b.tag) (h6 : a.funId = b.funId) (h7 : a.arity = b.arity)
    (h8 : a.cap = b.cap) (h9 : a.arrSize = b.arrSize) (h10 : a.strLen = b.strLen)
    (h11 : a.fields = b.fields) (h12 : a.scalarData = b.scalarData)
    (h13 : a.limbs = b.limbs) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rfl

private theorem mem_of_nodup_addr_eq :
    ∀ {objs : List LcnfObj}, (objs.map LcnfObj.addr).Nodup →
      ∀ {o₁ o₂ : LcnfObj}, o₁ ∈ objs → o₂ ∈ objs → o₁.addr = o₂.addr → o₁ = o₂
  | [], _, _, _, h1, _, _ => by cases h1
  | _ :: _, hnd, _, _, h1, h2, had => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨_, h2', had.symm⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨_, h1', had⟩))
    · exact mem_of_nodup_addr_eq hnd.2 h1' h2' had

private theorem decColdRel_pres_persist {root : BitVec 64} {pfx objs0 objs' : List LcnfObj}
    (hpfx : ∀ r ∈ pfx, r.rc ≠ 0#32) (hnd : (objs0.map LcnfObj.addr).Nodup)
    (hdc : DecColdRel root (pfx ++ objs0) objs') :
    ∀ o ∈ objs0, o.rc = 0#32 → o ∈ objs' := by
  intro o ho hrc
  obtain ⟨o', ho', had', hrc'⟩ :=
    hdc.2.2.2.2.2.2.2.1 o (List.mem_append_right pfx ho) hrc
  obtain ⟨_, _, oOld, hoOldMem, hadOld, hcs, hoth, htag, hfid, har, hcap, harr, hlen,
    hfld, hsc, hlm, hor⟩ := hdc.2.2.2.2.1 o' ho'
  have hrcOld : oOld.rc = 0#32 := by
    rcases hor with ⟨h0, _⟩ | ⟨_, hgt, _⟩
    · exact h0
    · exfalso; rw [hrc'] at hgt; revert hgt; decide
  have hoOld0 : oOld ∈ objs0 := by
    rcases List.mem_append.mp hoOldMem with hp | h0
    · exact absurd hrcOld (hpfx oOld hp)
    · exact h0
  have heqOld : oOld = o := mem_of_nodup_addr_eq hnd hoOld0 ho (hadOld.trans had')
  subst heqOld
  have heq : o' = oOld :=
    lcnfObj_eq_of_fields hadOld.symm (hrc'.trans hrc.symm)
      hcs hoth htag hfid har hcap harr hlen hfld hsc hlm
  rw [← heq]
  exact ho'

private theorem decObjRel_pres_persist {root : BitVec 64} {pfx objs0 objs' : List LcnfObj}
    (hpfx : ∀ r ∈ pfx, r.rc ≠ 0#32) (hnd : (objs0.map LcnfObj.addr).Nodup)
    (hdo : DecObjRel root (pfx ++ objs0) objs') :
    ∀ o ∈ objs0, o.rc = 0#32 → o ∈ objs' := by
  intro o ho hrc
  unfold DecObjRel at hdo
  by_cases hsc : root = 0#64 ∨ (root &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at hdo; rw [hdo]; exact List.mem_append_right pfx ho
  · rw [ite_eq_right hsc] at hdo
    rcases hdo with ⟨obj, _, _, hif⟩
    by_cases hrc1 : obj.rc = 1#32
    · rw [ite_eq_left hrc1] at hif
      exact decColdRel_pres_persist hpfx hnd hif o ho hrc
    · rw [ite_eq_right hrc1] at hif
      rw [hif, List.mem_map]
      refine ⟨o, List.mem_append_right pfx ho, ?_⟩
      by_cases had : o.addr = root
      · simp only [had, ↓reduceIte, hrc, decNonExclRc_zero]; rw [← hrc, withRc_self]
      · simp [had]

private theorem mem_eraseIdx_of_ne {α : Type} :
    ∀ (xs : List α) {k : Nat} (hk : k < xs.length) {x : α},
      x ∈ xs → x ≠ xs[k]'hk → x ∈ xs.eraseIdx k
  | [], _, hk, _, _, _ => by cases hk
  | _ :: _, 0, _, _, hx, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hne
    · exact hx'
  | _ :: xs, k + 1, hk, _, hx, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (mem_eraseIdx_of_ne xs (Nat.lt_of_succ_lt_succ hk) hx' hne)

private theorem nodup_map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat), (xs.map f).Nodup → ((xs.eraseIdx k).map f).Nodup
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp only [List.map_cons, List.nodup_cons] at h; exact h.2
  | _ :: xs, k + 1, h => by
    simp only [List.map_cons, List.nodup_cons, List.eraseIdx_cons_succ] at h ⊢
    refine ⟨fun hmem => h.1 ?_, nodup_map_eraseIdx f xs k h.2⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
    exact List.mem_map.mpr ⟨y, List.mem_of_mem_eraseIdx hy, hyEq⟩

private theorem incObjList_map_addr (v : BitVec 64) (objs : List LcnfObj) :
    (incObjList v objs).map LcnfObj.addr = objs.map LcnfObj.addr := by
  unfold incObjList
  split
  · rfl
  · rw [List.map_map]
    congr 1
    funext o
    by_cases had : o.addr = v <;> simp [had, LcnfObj.withRc]

private theorem incObjList_pres_persist (v : BitVec 64) {objs : List LcnfObj} {o : LcnfObj}
    (ho : o ∈ objs) (hrc : o.rc = 0#32) : o ∈ incObjList v objs := by
  unfold incObjList
  split
  · exact ho
  · rw [List.mem_map]
    refine ⟨o, ho, ?_⟩
    by_cases had : o.addr = v
    · simp only [had, ↓reduceIte, hrc, incRcVal_zero]; rw [← hrc, withRc_self]
    · simp [had]

private theorem incElemsList_map_addr : ∀ (vs : List (BitVec 64)) (objs : List LcnfObj),
    (incElemsList vs objs).map LcnfObj.addr = objs.map LcnfObj.addr
  | [], _ => rfl
  | v :: vs, objs => by
    dsimp only [incElemsList]
    rw [incElemsList_map_addr vs, incObjList_map_addr]

private theorem incElemsList_pres_persist : ∀ (vs : List (BitVec 64)) {objs : List LcnfObj}
    {o : LcnfObj}, o ∈ objs → o.rc = 0#32 → o ∈ incElemsList vs objs
  | [], _, _, ho, _ => ho
  | v :: vs, _, _, ho, hrc =>
    incElemsList_pres_persist vs (incObjList_pres_persist v ho hrc) hrc

private theorem incChildrenObjs_map_addr (fields : List (BitVec 64)) (objs : List LcnfObj) :
    (incChildrenObjs fields objs).map LcnfObj.addr = objs.map LcnfObj.addr := by
  unfold incChildrenObjs
  rw [List.map_map]
  congr 1
  funext o
  by_cases hgt : 0 < o.rc.toInt <;> simp [hgt, LcnfObj.withRc]

private theorem incChildrenObjs_pres_persist (fields : List (BitVec 64)) {objs : List LcnfObj}
    {o : LcnfObj} (ho : o ∈ objs) (hrc : o.rc = 0#32) :
    o ∈ incChildrenObjs fields objs := by
  unfold incChildrenObjs
  rw [List.mem_map]
  refine ⟨o, ho, ?_⟩
  have hnot : ¬ (0 < o.rc.toInt) := by rw [hrc]; decide
  simp [hnot]

private theorem addRcObjList_pres_persist (v : BitVec 64) (delta : Nat) {objs : List LcnfObj}
    {o : LcnfObj} (ho : o ∈ objs) (hrc : o.rc = 0#32) : o ∈ addRcObjList v delta objs := by
  unfold addRcObjList
  rw [List.mem_map]
  exact ⟨o, ho, by simp [hrc]⟩

private theorem markPersistRel_pres_persist {v : BitVec 64} {objs objs' : List LcnfObj}
    (hmp : MarkPersistRel v objs objs') {o : LcnfObj} (ho : o ∈ objs) (hrc : o.rc = 0#32) :
    o ∈ objs' := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ho
  have hlt' : idx < objs'.length := by rw [hmp.1]; exact hidx
  have hzp : (objs[idx]'hidx, objs'[idx]'hlt') ∈ objs.zip objs' := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hmp.1, hidx], by simp⟩
  have hpair := hmp.2.2.2.2 _ hzp
  dsimp only at hpair
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, h14, _⟩ := hpair
  have hrc' : (objs'[idx]'hlt').rc = 0#32 := by
    rcases h14 with h | h
    · exact h.trans hrc
    · exact h
  have heq := lcnfObj_eq_of_fields h1 (hrc'.trans hrc.symm) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [← heq]
  exact List.getElem_mem hlt'

private theorem mem_insertIdx_of_le {α : Type} :
    ∀ (xs : List α) (k : Nat) (v x : α), x ∈ xs → x ∈ xs.insertIdx k v
  | [], 0, _, _, hx => by cases hx
  | [], _ + 1, _, _, hx => by cases hx
  | _ :: _, 0, _, _, hx => List.mem_cons_of_mem _ hx
  | _ :: ys, k + 1, v, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_insertIdx_of_le ys k v x hx')

private theorem mem_insertIdx_self_of_le {α : Type} :
    ∀ (xs : List α) (k : Nat) (v : α), k ≤ xs.length → v ∈ xs.insertIdx k v
  | _, 0, _, _ => List.mem_cons_self ..
  | [], k + 1, _, hk => by simp at hk
  | _ :: ys, k + 1, v, hk => by
    simp only [List.insertIdx_succ_cons]
    exact List.mem_cons_of_mem _ (mem_insertIdx_self_of_le ys k v (Nat.le_of_succ_le_succ hk))

private theorem mem_insertIdx_cases {α : Type} :
    ∀ (xs : List α) (k : Nat) (v z : α), z ∈ xs.insertIdx k v → z = v ∨ z ∈ xs
  | [], 0, _, _, hz => Or.inl (by simpa using hz)
  | [], _ + 1, _, _, hz => by simp at hz
  | _ :: _, 0, _, _, hz => by simpa using hz
  | y :: ys, k + 1, v, z, hz => by
    simp only [List.insertIdx_succ_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Or.inr (List.mem_cons_self ..)
    · exact (mem_insertIdx_cases ys k v z hz').imp id (List.mem_cons_of_mem y)

private theorem nodup_map_insertIdx {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat) (v : α),
      (xs.map f).Nodup → f v ∉ xs.map f → ((xs.insertIdx k v).map f).Nodup
  | [], 0, _, _, _ => by simp
  | [], _ + 1, _, _, _ => by simp
  | _ :: _, 0, _, hnd, hnotin => List.nodup_cons.mpr ⟨hnotin, hnd⟩
  | _ :: xs, k + 1, v, hnd, hnotin => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or,
      List.insertIdx_succ_cons] at hnd hnotin ⊢
    refine ⟨fun hm => ?_, nodup_map_insertIdx f xs k v hnd.2 hnotin.2⟩
    rcases List.mem_map.mp hm with ⟨z, hz, hzEq⟩
    rcases mem_insertIdx_cases xs k v z hz with rfl | hzx'
    · exact absurd hzEq hnotin.1
    · exact hnd.1 (List.mem_map.mpr ⟨z, hzx', hzEq⟩)

private theorem addr_not_mem_eraseIdx {objs : List LcnfObj} {k : Nat} (hk : k < objs.length)
    (hnd : (objs.map LcnfObj.addr).Nodup) :
    (objs[k]'hk).addr ∉ ((objs.eraseIdx k).map LcnfObj.addr) := by
  induction objs generalizing k with
  | nil => cases hk
  | cons _ xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero => exact hnd.1
    | succ k' =>
      intro hm
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.mem_cons] at hm
      rcases hm with hx | hrest
      · exact hnd.1 (hx ▸ List.mem_map.mpr ⟨xs[k']'(Nat.lt_of_succ_lt_succ hk),
          List.getElem_mem _, rfl⟩)
      · exact ih (Nat.lt_of_succ_lt_succ hk) hnd.2 hrest

private theorem arrayMid_pres_and_nodup {objs mid1 : List LcnfObj} {k : Nat}
    (hk : k < objs.length) (fields : List (BitVec 64))
    (h1 : (objs[k]'hk).rc = 1#32 → mid1 = objs.eraseIdx k)
    (h2 : (objs[k]'hk).rc ≠ 1#32 →
      mid1 = (incChildrenObjs fields (objs.eraseIdx k)).insertIdx k
        ((objs[k]'hk).withRc (decNonExclRc (objs[k]'hk).rc)))
    (hnd : (objs.map LcnfObj.addr).Nodup) :
    (mid1.map LcnfObj.addr).Nodup ∧ ∀ o ∈ objs, o.rc = 0#32 → o ∈ mid1 := by
  by_cases hrc : (objs[k]'hk).rc = 1#32
  · rw [h1 hrc]
    refine ⟨nodup_map_eraseIdx LcnfObj.addr objs k hnd, fun o ho ho0 => ?_⟩
    refine mem_eraseIdx_of_ne objs hk ho fun heq => ?_
    rw [heq, hrc] at ho0; cases ho0
  · rw [h2 hrc]
    have hndEr := nodup_map_eraseIdx LcnfObj.addr objs k hnd
    have hnot : (objs[k]'hk).addr ∉
        ((incChildrenObjs fields (objs.eraseIdx k)).map LcnfObj.addr) := by
      rw [incChildrenObjs_map_addr]; exact addr_not_mem_eraseIdx hk hnd
    have hndMid := nodup_map_insertIdx LcnfObj.addr
      (incChildrenObjs fields (objs.eraseIdx k)) k
      ((objs[k]'hk).withRc (decNonExclRc (objs[k]'hk).rc)) (by
        rw [incChildrenObjs_map_addr]; exact hndEr) (by
        simpa [LcnfObj.withRc] using hnot)
    refine ⟨hndMid, fun o ho ho0 => ?_⟩
    by_cases heq : o = objs[k]'hk
    · rw [heq]
      have ho0' : (objs[k]'hk).rc = 0#32 := by rw [← heq]; exact ho0
      have hself :
          ((objs[k]'hk).withRc (decNonExclRc (objs[k]'hk).rc)) = objs[k]'hk := by
        rw [ho0', decNonExclRc_zero]; exact withRc_self_of_eq ho0'
      rw [hself]
      have hlen : k ≤ (incChildrenObjs fields (objs.eraseIdx k)).length := by
        unfold incChildrenObjs; rw [List.length_map, List.length_eraseIdx_of_lt hk]; omega
      exact mem_insertIdx_self_of_le _ k _ hlen
    · refine mem_insertIdx_of_le _ k _ o ?_
      exact incChildrenObjs_pres_persist fields (mem_eraseIdx_of_ne objs hk ho heq) ho0

/-! ## 2. `HDecN` and `HPrim.wp` Preservation Theorems -/

theorem hDec1Rel_globalsPres {x : BitVec 64} {ty : LcTy} {σ σ' : HState}
    (hrel : HDec1Rel x ty σ σ') : GlobalsPres σ σ' := by
  unfold HDec1Rel at hrel
  split at hrel
  · rw [hrel]; exact GlobalsPres.refl σ
  · split at hrel
    · rw [hrel]; exact GlobalsPres.refl σ
    · rcases hrel with ⟨_, _, _, _, rfl⟩ | ⟨idx, hidx, _, hgt, rfl⟩ | ⟨hpm, _, _, _, hdc⟩
      · exact GlobalsPres.refl _
      · refine ⟨rfl, fun _ o ho _ ho0 => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
        by_cases hij : j = idx
        · subst hij; rw [ho0] at hgt; exfalso; revert hgt; decide
        · have hne : idx ≠ j := Ne.symm hij
          have hj' : j < (σ.objs.set idx
              (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32))).length := by
            simpa using hj
          have hmem : (σ.objs.set idx
              (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32)))[j]'hj' =
              σ.objs[j]'hj := List.getElem_set_ne hne hj'
          rw [← hmem]
          exact List.getElem_mem hj'
      · exact ⟨hpm.2.1.symm, fun hnd o ho _ hrc => decColdRel_pres_persist
          (pfx := []) (fun _ h => by cases h) hnd hdc o ho hrc⟩

theorem hDec1_globalsPres {x : BitVec 64} {ty : LcTy} {chk : Bool}
    {K : HState → Prop} {σ : HState}
    (h : HDecN x ty chk 1 K σ) : HDecN x ty chk 1 (fun σ' => GlobalsPres σ σ' ∧ K σ') σ := by
  rw [HDecN.eq_2] at h ⊢
  refine ⟨h.1, fun σ' hrel => ?_⟩
  rw [HDecN.eq_1]
  exact ⟨hDec1Rel_globalsPres hrel, h.2 σ' hrel⟩

theorem emitDec_wp_once {lits : List (Nat × Nat)} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg xArg : LArg} {ty : LcTy} {chk : Bool}
    {k : LM LExpr} {QT_K : HState → Prop}
    {rt vx : BitVec 64} {R : Mem 64 → Prop}
    (hrtΓ : Env.le rtCoreCallEnv Γ) (hkMono : LMMono k) :
    ∀ (cnt n n' : Nat) (e : LExpr) (ρ : Frontend.C0.VEnv) (J : JEnv)
      (σ : HState) (mem : Mem 64),
      (emitDec rtArg xArg ty cnt chk k).run n = .ok (e, n') →
      LArg.eval ρ i64 rtArg = some rt → argIdsBelow rtArg n →
      LArg.eval ρ i64 xArg = some vx → argIdsBelow xArg n →
      HInv rt σ → OnceCellGlobalsOk lits σ → (σ.mem rt ⋆ R) mem →
      HDecN vx ty chk cnt QT_K σ →
      (∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk : Nat)
          (σ' : HState) (m' : Mem 64),
        n ≤ nr → k.run nr = .ok (ek, nk) →
        VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
        HInv rt σ' → OnceCellGlobalsOk lits σ' → (σ'.mem rt ⋆ R) m' → QT_K σ' →
        LExpr.wp Γ QT XT ek ρ' J' m') →
      LExpr.wp Γ QT XT e ρ J mem := by
  intro cnt
  induction cnt with
  | zero =>
    intro n n' e ρ J σ mem hrun _ _ _ _ hinv honce hm hdec hk
    rw [HDecN.eq_1] at hdec
    unfold emitDec at hrun
    exact hk e ρ J n n' σ mem (Nat.le_refl n) hrun (VEnvAgreeBelow.refl n ρ)
      (JEnvAgreeBelow.refl n J) hinv honce hm hdec
  | succ cnt' ih =>
    intro n n' e ρ J σ mem hrun hrt hnrt hx hnx hinv honce hm hdec hk
    rw [HDecN.eq_2] at hdec
    rcases hdec with ⟨hpre, hcont⟩
    unfold emitDec at hrun
    let m0 : LcModule := { name := "", roots := [], decls := [], externs := [], snaps := [] }
    refine emitDec1_wp (HCallEnvOk_bot (m := m0) hrtΓ) hrun (emitDec_mono hkMono cnt')
      hrt hnrt hx hnx hpre hinv hm ?_
    intro ek1 ρ1 J1 nr1 nk1 σ1 m1 hn1 hek1 hagr1 hJagr1 hinv1 hm1 hrel1
    have hnd := hstate_mem_nodup_addr hm
    have honce1 : OnceCellGlobalsOk lits σ1 :=
      honce.of_globalsPres hnd (hDec1Rel_globalsPres hrel1)
    refine ih nr1 nk1 ek1 ρ1 J1 σ1 m1 hek1 ((hagr1.eval hnrt).trans hrt)
      (argIdsBelow_mono hn1 hnrt) ((hagr1.eval hnx).trans hx) (argIdsBelow_mono hn1 hnx)
      hinv1 honce1 hm1 (hcont σ1 hrel1) ?_
    intro ek2 ρ2 J2 nr2 nk2 σ2 m2 hn2 hek2 hagr2 hJagr2 hinv2 honce2 hm2 hqt2
    exact hk ek2 ρ2 J2 nr2 nk2 σ2 m2 (Nat.le_trans hn1 hn2) hek2
      ((hagr2.mono hn1).trans hagr1) ((hJagr2.mono hn1).trans hJagr1) hinv2 honce2 hm2 hqt2

private theorem hNatReprFastWp_globalsPres {n : BitVec 64} {K : HPost} {X : HXPost} {σ : HState}
    (h : HNatReprFastWp n K X σ) :
    HNatReprFastWp n (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  rcases h with ⟨val, hnih, hwf, hrest⟩
  refine ⟨val, hnih, hwf, ?_⟩
  dsimp only at hrest ⊢
  by_cases hsc : (n &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at hrest ⊢
    exact ⟨hrest.1, fun s st' h0 h8 hpm hle hc =>
      ⟨GlobalsPres.of_preservesMeta_cons hpm, hrest.2 s st' h0 h8 hpm hle hc⟩⟩
  · rw [ite_eq_right hsc] at hrest ⊢
    rcases hrest with ⟨nObj, hm, had, hc, hrc, hif⟩
    refine ⟨nObj, hm, had, hc, hrc, ?_⟩
    by_cases hcn : trimZeroLimbsLen nObj.limbs nObj.arrSize = 0
    · rw [ite_eq_left hcn] at hif ⊢
      refine ⟨hif.1, fun s st' objs' h0 h8 hpm hle hsc' hdec => ?_⟩
      refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _
        (decObjRel_pres_persist (pfx := []) (fun _ h => by cases h) hnd hdec o ho ho0)⟩, ?_⟩
      exact hif.2 s st' objs' h0 h8 hpm hle hsc' hdec
    · rw [ite_eq_right hcn] at hif ⊢
      by_cases hcap : mpzMaxLimbsNat < trimZeroLimbsLen nObj.limbs nObj.arrSize
      · rw [ite_eq_left hcap] at hif ⊢; exact hif
      · rw [ite_eq_right hcap] at hif ⊢
        refine ⟨hif.1, fun s st' objs' h0 h8 hpm hle hsc' hdec => ?_⟩
        refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _
          (decObjRel_pres_persist (pfx := []) (fun _ h => by cases h) hnd hdec o ho ho0)⟩, ?_⟩
        exact hif.2 s st' objs' h0 h8 hpm hle hsc' hdec

private theorem natBitsPost_sub {op : Nat} {aVal : Nat} {bRaw res : BitVec 64}
    {objs objs' : List LcnfObj} (h : natBitsPost op aVal bRaw res objs objs') :
    ∀ o ∈ objs, o ∈ objs' := by
  unfold natBitsPost at h
  by_cases h13 : op = 13
  · rw [ite_eq_left h13] at h; rw [h.1]; exact fun _ ho => ho
  · rw [ite_eq_right h13] at h
    by_cases h14 : op = 14
    · rw [ite_eq_left h14] at h; exact h.2
    · rw [ite_eq_right h14] at h
      by_cases h19 : op = 19
      · rw [ite_eq_left h19] at h; rw [h.2]; exact fun _ ho => ho
      · rw [ite_eq_right h19] at h
        rcases h with ⟨_, _, hsub, _⟩
        exact hsub

private theorem natArithPost_sub {op : Nat} {aVal bVal : Nat} {res : BitVec 64}
    {objs objs' : List LcnfObj} (h : natArithPost op aVal bVal res objs objs') :
    ∀ o ∈ objs, o ∈ objs' := by
  unfold natArithPost at h
  by_cases h6 : op = 6
  · rw [ite_eq_left h6] at h; rw [h.2]; exact fun _ ho => ho
  · rw [ite_eq_right h6] at h
    by_cases h7 : op = 7
    · rw [ite_eq_left h7] at h; rw [h.2]; exact fun _ ho => ho
    · rw [ite_eq_right h7] at h
      by_cases h8 : op = 8
      · rw [ite_eq_left h8] at h; rw [h.2]; exact fun _ ho => ho
      · rw [ite_eq_right h8] at h; exact h.2

private theorem hNatPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hnotPow : op ≠ "pow")
    (h : HNatPrimWp rt op as K X σ) :
    HNatPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HNatPrimWp at h ⊢
  cases hinfo : natBinSlowInfo? op with
  | some p =>
    rcases p with ⟨code, resW, isBits⟩
    simp only [hinfo] at h ⊢
    rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
    cases ha : wa.toBV64? with
    | none => simp [ha] at h
    | some a => cases hb : wb.toBV64? with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb] at h ⊢
        cases hf : natBinFast? op a b with
        | some w => simp only [hf] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
        | none =>
          simp only [hf] at h ⊢
          cases isBits
          · rcases h with ⟨aVal, bVal, ha', hb', hok, hk⟩
            refine ⟨aVal, bVal, ha', hb', hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
            exact ⟨GlobalsPres.of_preservesMeta_sub h1 (natArithPost_sub h4),
              hk res st' scr' objs' h1 h2 h3 h4⟩
          · rcases h with ⟨aVal, ha', hok, hk⟩
            refine ⟨aVal, ha', hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
            exact ⟨GlobalsPres.of_preservesMeta_sub h1 (natBitsPost_sub h4),
              hk res st' scr' objs' h1 h2 h3 h4⟩
  | none =>
    simp only [hinfo] at h ⊢
    by_cases hpr : op = "pred"
    · subst hpr
      rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with
      | none => simp [ha] at h
      | some a =>
        simp only [ha] at h ⊢
        by_cases hsc : ((a &&& 1#64) != 0#64) = true
        · simp only [hsc, ↓reduceIte] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases h with ⟨aVal, bVal, ha', hb', hok, hk⟩
          refine ⟨aVal, bVal, ha', hb', hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
          exact ⟨GlobalsPres.of_preservesMeta_sub h1 (natArithPost_sub h4),
            hk res st' scr' objs' h1 h2 h3 h4⟩
    by_cases hlg : op = "log2"
    · subst hlg
      rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with
      | none => simp [ha] at h
      | some _ =>
        simp only [ha] at h ⊢
        rcases h with ⟨aVal, ha', hok, hk⟩
        refine ⟨aVal, ha', hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
        exact ⟨GlobalsPres.of_preservesMeta_sub h1 (natBitsPost_sub h4),
          hk res st' scr' objs' h1 h2 h3 h4⟩
    by_cases hgcd : op = "gcd"
    · subst hgcd
      rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with
      | none => simp [ha] at h
      | some _ => cases hb : wb.toBV64? with
        | none => simp [ha, hb] at h
        | some _ =>
          simp only [ha, hb] at h ⊢
          rcases h with ⟨aVal, bVal, ha', hb', hok, hk⟩
          refine ⟨aVal, bVal, ha', hb', hok, fun res st' scr' objs' h1 h2 h3 h4 hsub => ?_⟩
          exact ⟨GlobalsPres.of_preservesMeta_sub h1 hsub,
            hk res st' scr' objs' h1 h2 h3 h4 hsub⟩
    by_cases hrf : op = "reprFast"
    · subst hrf
      rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with
      | none => simp [ha] at h
      | some a => simp only [ha] at h ⊢; exact hNatReprFastWp_globalsPres h
    have hne : op ≠ "pred" ∧ op ≠ "log2" ∧ op ≠ "pow" ∧ op ≠ "gcd" ∧ op ≠ "reprFast" := by
      exact ⟨hpr, hlg, hnotPow, hgcd, hrf⟩
    simp [hne] at h

private theorem hUintOfNatWp_globalsPres {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K : HPost} {σ : HState} (h : HUintOfNatWp rt w wa decAfter K σ) :
    HUintOfNatWp rt w wa decAfter (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HUintOfNatWp at h ⊢
  cases ha : wa.toBV64? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases decAfter
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · simp only [hsc, ↓reduceIte] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases h with ⟨aVal, ha', hok, hk⟩
        refine ⟨aVal, ha', hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
        exact ⟨GlobalsPres.of_preservesMeta_sub h1 (natBitsPost_sub h4),
          hk res st' scr' objs' h1 h2 h3 h4⟩
    · simp only [↓reduceIte] at h ⊢
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · simp only [hsc, ↓reduceIte] at h ⊢; exact hDec1_globalsPres h
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases h with ⟨aVal, ha', hok, hk⟩
        refine ⟨aVal, ha', hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
        simp only [natBitsPost, ↓reduceIte] at h4
        have hk' := hDec1_globalsPres (hk res st' scr' objs' h1 h2 h3 h4)
        refine HDecN_mono (fun σ2 h2p => ?_) 1 _ hk'
        rcases h2p with ⟨⟨hg2, ho2⟩, hkVal⟩
        refine ⟨⟨hg2.trans h1.2.1.symm, fun hnd o ho hwf ho0 => ?_⟩, hkVal⟩
        have hnd1 : (objs'.map LcnfObj.addr).Nodup := by rw [h4.1]; exact hnd
        have ho1 : o ∈ objs' := by rw [h4.1]; exact ho
        exact ho2 hnd1 o ho1 hwf ho0

private theorem hUintPrimWp_globalsPres {rt : BitVec 64} {w : Nat} {op : String}
    {as : List Word} {K : HPost} {σ : HState} (h : HUintPrimWp rt w op as K σ) :
    HUintPrimWp rt w op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HUintPrimWp at h ⊢
  cases hpure : uintPure? w op as with
  | some r => simp only [hpure] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
  | none =>
    simp only [hpure] at h ⊢
    by_cases h1 : op = "ofNat" ∨ op = "ofNatLT"
    · rcases h1 with rfl | rfl
      · rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
        exact hUintOfNatWp_globalsPres h
      · rcases as with _ | ⟨wa, _ | ⟨_, _ | _⟩⟩ <;> try exact False.elim h
        · exact hUintOfNatWp_globalsPres h
        · exact hUintOfNatWp_globalsPres h
    by_cases h2 : op = "ofBitVec"
    · subst h2
      rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
      exact hUintOfNatWp_globalsPres h
    by_cases h3 : op = "toNat" ∨ op = "toBitVec"
    · rcases h3 with rfl | rfl <;> (
        rcases as with _ | ⟨a, _ | _⟩ <;> try exact False.elim h
        cases ha : a.toBits? w with
        | none => simp [ha] at h
        | some av =>
          simp only [ha] at h ⊢
          by_cases hlt : (w < 64 || (av.setWidth 64 >>> 63) == 0#64) = true
          · simp only [hlt, ↓reduceIte] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rcases h with ⟨aVal, ha', hok, hk⟩
            refine ⟨aVal, ha', hok, fun res st' scr' objs' h1s h2s h3s h4s => ?_⟩
            exact ⟨GlobalsPres.of_preservesMeta_sub h1s (natBitsPost_sub h4s),
              hk res st' scr' objs' h1s h2s h3s h4s⟩)
    have hne : op ≠ "ofNat" ∧ op ≠ "ofNatLT" ∧ op ≠ "ofBitVec" ∧
        op ≠ "toNat" ∧ op ≠ "toBitVec" := by
      clear h hpure K σ; simp_all
    simp [hne] at h


private theorem forall5_globals_sub {σ : HState} {rt : BitVec 64} {w : Nat}
    {f : Nat} {P4 : BitVec 64 → List LcnfObj → Prop} {K : HPost}
    (hk : ∀ res st' scr' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scr' →
      P4 res objs' → (∀ o ∈ σ.objs, o ∈ objs') →
      K ⟨.bits w, res.setWidth w⟩ { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' }) :
    ∀ res st' scr' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → BigNumRtWf rt st' σ.scr scr' →
      P4 res objs' → (∀ o ∈ σ.objs, o ∈ objs') →
      GlobalsPres σ { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' } ∧
      K ⟨.bits w, res.setWidth w⟩ { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' } :=
  let _ := f
  fun res st' scr' objs' h1 h2 h3 h4 hsub =>
    ⟨GlobalsPres.of_preservesMeta_sub h1 hsub, hk res st' scr' objs' h1 h2 h3 h4 hsub⟩

private theorem hIntConvWp_globalsPres {rt : BitVec 64} {code : Nat} {a : BitVec 64}
    {resW : Nat} {K : HPost} {σ : HState} (hnot2 : code ≠ 2)
    (h : HIntConvWp rt code a resW K σ) :
    HIntConvWp rt code a resW (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HIntConvWp at h ⊢
  by_cases h1 : code = 1
  · subst h1
    rcases h with ⟨aVal, ha, hok, hk⟩
    refine ⟨aVal, ha, hok, ?_⟩
    with_reducible exact forall5_globals_sub (f := 0) hk
  by_cases h3 : code = 3
  · subst h3
    rcases h with ⟨z, hz, hok, hk⟩
    refine ⟨z, hz, hok, ?_⟩
    with_reducible exact forall5_globals_sub (f := 0) hk
  by_cases h9 : code = 9
  · subst h9
    rcases h with ⟨z, hz, hok, hk⟩
    refine ⟨z, hz, hok, ?_⟩
    with_reducible exact forall5_globals_sub (f := 0) hk
  by_cases h13 : code = 13
  · subst h13
    rcases h with ⟨hc, hk⟩
    refine ⟨hc, ?_⟩
    with_reducible exact forall5_globals_sub (f := 0) hk
  by_cases h16 : code = 16
  · subst h16
    rcases h with ⟨z, hz, hk⟩
    exact ⟨z, hz, GlobalsPres.refl σ, hk⟩
  split at h <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl hnot2
    | exact absurd rfl h3
    | exact absurd rfl h9
    | exact absurd rfl h13
    | exact absurd rfl h16
    | exact False.elim h

private theorem hIntAddSubCmpWp_globalsPres {rt : BitVec 64} {code : Nat}
    {a b : BitVec 64} {resW : Nat} {K : HPost} {σ : HState}
    (h : HIntAddSubCmpWp rt code a b resW K σ) :
    HIntAddSubCmpWp rt code a b resW (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  rcases h with ⟨av, bv, ha, hb, hs, hc, hc4, hk⟩
  refine ⟨av, bv, ha, hb, hs, hc, hc4, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
  have hsub : ∀ o ∈ σ.objs, o ∈ objs' := by
    by_cases c4 : code = 4
    · rw [ite_eq_left c4] at h4; exact h4.2
    · rw [ite_eq_right c4] at h4
      by_cases c5 : code = 5
      · rw [ite_eq_left c5] at h4; exact h4.2
      · rw [ite_eq_right c5] at h4
        by_cases c10 : code = 10
        · rw [ite_eq_left c10] at h4; rw [h4.2]; exact fun _ ho => ho
        · rw [ite_eq_right c10] at h4
          by_cases c11 : code = 11
          · rw [ite_eq_left c11] at h4; rw [h4.2]; exact fun _ ho => ho
          · rw [ite_eq_right c11] at h4; rw [h4.2]; exact fun _ ho => ho
  exact ⟨GlobalsPres.of_preservesMeta_sub h1 hsub, hk res st' scr' objs' h1 h2 h3 h4⟩

private theorem hIntPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (hnot : op ≠ "negSucc") (h : HIntPrimWp rt op as K σ) :
    HIntPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HIntPrimWp at h ⊢
  by_cases h1 : op = "ofNat" ∨ op = "natAbs"
  · rcases h1 with rfl | rfl <;> (
      rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with
      | none => simp [ha] at h
      | some a =>
        simp only [ha] at h ⊢
        by_cases hsc : ((a &&& 1#64) ≠ 0#64 ∧ (a >>> 63) = 0#64)
        · rw [ite_eq_left hsc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
        · rw [ite_eq_right hsc] at h ⊢
          exact hIntConvWp_globalsPres (by simp [intOpCode]) h)
  by_cases h2 : op = "add"
  · subst h2
    rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
    cases ha : wa.toBV64? with | none => simp [ha] at h | some a =>
    cases hb : wb.toBV64? with | none => simp [ha, hb] at h | some b =>
    simp only [ha, hb, ite_true] at h ⊢
    by_cases hsm : ((a &&& b) &&& 1#64) ≠ 0#64 ∧
        (a.sshiftRight 1 + b.sshiftRight 1 + BitVec.ofNat 64 (2 ^ 62)) <
          BitVec.ofNat 64 (2 ^ 63)
    · rw [ite_eq_left hsm] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
    · rw [ite_eq_right hsm] at h ⊢; exact hIntAddSubCmpWp_globalsPres h
  by_cases h2b : op = "sub"
  · subst h2b
    rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
    cases ha : wa.toBV64? with | none => simp [ha] at h | some a =>
    cases hb : wb.toBV64? with | none => simp [ha, hb] at h | some b =>
    simp only [ha, hb, show ("sub" = "add") = False from by decide, ite_false] at h ⊢
    by_cases hsm : ((a &&& b) &&& 1#64) ≠ 0#64 ∧
        (a.sshiftRight 1 - b.sshiftRight 1 + BitVec.ofNat 64 (2 ^ 62)) <
          BitVec.ofNat 64 (2 ^ 63)
    · rw [ite_eq_left hsm] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
    · rw [ite_eq_right hsm] at h ⊢; exact hIntAddSubCmpWp_globalsPres h
  by_cases h3 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h3 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with | none => simp [ha] at h | some a =>
      cases hb : wb.toBV64? with | none => simp [ha, hb] at h | some b =>
      simp only [ha, hb] at h ⊢
      by_cases hboth : ((a &&& b) &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hboth] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
      · rw [ite_eq_right hboth] at h ⊢; exact hIntAddSubCmpWp_globalsPres h)
  by_cases h4 : op = "neg" ∨ op = "decNonneg"
  · rcases h4 with rfl | rfl <;> (
      rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with | none => simp [ha] at h | some a =>
      simp only [ha] at h ⊢; exact hIntConvWp_globalsPres (by simp [intOpCode]) h)
  by_cases h5 : op = "mul" ∨ op = "ediv" ∨ op = "emod" ∨ op = "tdiv" ∨ op = "tmod"
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
      cases ha : wa.toBV64? with | none => simp [ha] at h | some a =>
      cases hb : wb.toBV64? with | none => simp [ha, hb] at h | some b =>
      simp only [ha, hb] at h ⊢
      rcases h with ⟨av, bv, ha', hb', hc, hs, ht, hc4, hk⟩
      exact ⟨av, bv, ha', hb', hc, hs, ht, hc4, fun res st' scr' objs' h1s h2s h3s h4s hsub =>
        ⟨GlobalsPres.of_preservesMeta_sub h1s hsub,
          hk res st' scr' objs' h1s h2s h3s h4s hsub⟩⟩)
  by_cases h6 : op = "divExact"
  · subst h6
    rcases as with _ | ⟨wa, _ | ⟨wb, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
    cases ha : wa.toBV64? with | none => simp [ha] at h | some a =>
    cases hb : wb.toBV64? with | none => simp [ha, hb] at h | some b =>
    simp only [ha, hb] at h ⊢
    rcases h with ⟨av, bv, ha', hb', hc, hs, ht, hc4, hk⟩
    exact ⟨av, bv, ha', hb', hc, hs, ht, hc4, fun res st' scr' objs' h1s h2s h3s h4s hsub =>
      ⟨GlobalsPres.of_preservesMeta_sub h1s hsub,
        hk res st' scr' objs' h1s h2s h3s h4s hsub⟩⟩
  have hne : op ≠ "ofNat" ∧ op ≠ "natAbs" ∧ op ≠ "add" ∧ op ≠ "sub" ∧
      op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "negSucc" ∧
      op ≠ "neg" ∧ op ≠ "decNonneg" ∧ op ≠ "mul" ∧ op ≠ "ediv" ∧
      op ≠ "emod" ∧ op ≠ "tdiv" ∧ op ≠ "tmod" ∧ op ≠ "divExact" := by
    clear h K σ; simp_all
  simp [hne] at h

private theorem hUintOfNatWp_mono {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintOfNatWp rt w wa decAfter K₁ σ) : HUintOfNatWp rt w wa decAfter K₂ σ := by
  unfold HUintOfNatWp at h ⊢
  cases ha : wa.toBV64? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases decAfter
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · simp only [hsc, ↓reduceIte] at h ⊢; exact hK _ _ h
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases h with ⟨aVal, ha', hok, hk⟩
        exact ⟨aVal, ha', hok, fun r st' sc' o' h1 h2 h3 h4 =>
          hK _ _ (hk r st' sc' o' h1 h2 h3 h4)⟩
    · simp only [↓reduceIte] at h ⊢
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · simp only [hsc, ↓reduceIte] at h ⊢; exact HDecN_mono (fun _ => hK _ _) 1 _ h
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases h with ⟨aVal, ha', hok, hk⟩
        exact ⟨aVal, ha', hok, fun r st' sc' o' h1 h2 h3 h4 =>
          HDecN_mono (fun _ => hK _ _) 1 _ (hk r st' sc' o' h1 h2 h3 h4)⟩

private theorem hCharPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (h : HCharPrimWp rt op as K σ) :
    HCharPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HCharPrimWp at h ⊢
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases as with _ | ⟨wn, _ | _⟩ <;> try exact False.elim h
    cases hwn : wn.toBV64? with
    | none => simp [hwn] at h
    | some _ => simp only [hwn] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
  by_cases h2 : op = "ofNatAux"
  · subst h2
    rcases as with _ | ⟨wn, _ | ⟨_, _ | _⟩⟩ <;> try exact False.elim h
    refine hUintOfNatWp_mono (fun r σ' hr => ?_) (hUintOfNatWp_globalsPres h)
    cases htw : r.toWidth 32 with
    | none => simp [htw] at hr
    | some _ => simp only [htw] at hr ⊢; exact ⟨hr.1, hr.2⟩
  by_cases h3 : op = "utf8Size"
  · subst h3
    rcases as with _ | ⟨wc, _ | _⟩ <;> try exact False.elim h
    cases hwc : wc.toBits? 32 with
    | none => simp [hwc] at h
    | some _ => simp only [hwc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
  have hne : op ≠ "ofNat" ∧ op ≠ "ofNatAux" ∧ op ≠ "utf8Size" := by
    clear h K σ; simp_all
  simp [hne] at h

private theorem hInt64PrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (h : HInt64PrimWp rt op as K σ) :
    HInt64PrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HInt64PrimWp at h ⊢
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
    exact hUintOfNatWp_globalsPres h
  by_cases h2 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h2 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
      cases ha : wa.toBits? 64 with | none => simp [ha] at h | some _ =>
      cases hb : wb.toBits? 64 with | none => simp [ha, hb] at h | some _ =>
      simp only [ha, hb] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩)
  by_cases h3 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
        op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
  · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hUintPrimWp_globalsPres h
  by_cases h4 : op = "toInt"
  · subst h4
    rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
    cases ha : wa.toBits? 64 with
    | none => simp [ha] at h
    | some x =>
      simp only [ha] at h ⊢
      split at h
      · next hsm => rw [ite_eq_left hsm]; exact ⟨GlobalsPres.refl σ, h⟩
      · next hsm =>
        rw [ite_eq_right hsm]
        unfold HIntConvWp at h ⊢
        rcases h with ⟨hc, hk⟩
        refine ⟨hc, ?_⟩
        with_reducible exact forall5_globals_sub (f := 0) hk
  have hne : op ≠ "ofNat" ∧ op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "add" ∧
      op ≠ "sub" ∧ op ≠ "mul" ∧ op ≠ "land" ∧ op ≠ "lor" ∧ op ≠ "xor" ∧ op ≠ "neg" ∧
      op ≠ "complement" ∧ op ≠ "toInt" := by
    clear h K σ; simp_all
  simp [hne] at h

private theorem hArraySetBody_globalsPres {σ : HState} {k : Nat} (hk : k < σ.objs.length)
    {old : BitVec 64} {st' : RtC0State} {objs' : List LcnfObj}
    {fields : List (BitVec 64)} {rObj : LcnfObj} {mid1 mid2 : List LcnfObj}
    (hpm : st'.PreservesMeta σ.st) (hr1 : rObj.rc = 1#32)
    (h1 : (σ.objs[k]'hk).rc = 1#32 → mid1 = σ.objs.eraseIdx k)
    (h2 : (σ.objs[k]'hk).rc ≠ 1#32 →
      mid1 = (incChildrenObjs fields (σ.objs.eraseIdx k)).insertIdx k
        ((σ.objs[k]'hk).withRc (decNonExclRc (σ.objs[k]'hk).rc)))
    (hmid2 : mid2 = rObj :: mid1) (hdec : DecObjRel old mid2 objs') :
    GlobalsPres σ { σ with st := st', objs := objs' } := by
  refine ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => ?_⟩
  obtain ⟨hndMid, hpresMid⟩ := arrayMid_pres_and_nodup hk fields h1 h2 hnd
  have hpfx : ∀ x ∈ [rObj], x.rc ≠ 0#32 := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hr1]; decide
    · cases hx'
  have hdec' : DecObjRel old ([rObj] ++ mid1) objs' := by simpa [hmid2] using hdec
  exact decObjRel_pres_persist hpfx hndMid hdec' o (hpresMid o ho ho0) ho0

private theorem hArraySetWp_globalsPres {arr idx v : BitVec 64} {K : HPost} {σ : HState}
    (h : HArraySetWp arr idx v K σ) :
    HArraySetWp arr idx v (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  rcases h with ⟨k, hk, had, hcan, hnotin, hwf, hcl, hif⟩
  refine ⟨k, hk, had, hcan, hnotin, hwf, hcl, ?_⟩
  dsimp only at hif ⊢
  by_cases hlt :
      (if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat else (σ.objs[k]'hk).fields.length) <
      (σ.objs[k]'hk).fields.length
  · rw [dite_eq_left hlt] at hif ⊢
    rcases hif with ⟨hrc, h1, h2, hK⟩
    refine ⟨hrc, h1, h2, fun r st' objs' hr0 hr8 hpm hrem hrEq rObj mid1 mid2
        hrObj hmid1a hmid1b hmid2 hdec => ?_⟩
    have hr1 : rObj.rc = 1#32 := by rw [hrObj]; rfl
    exact ⟨hArraySetBody_globalsPres hk hpm hr1 hmid1a hmid1b hmid2 hdec,
      hK r st' objs' hr0 hr8 hpm hrem hrEq rObj mid1 mid2 hrObj hmid1a hmid1b hmid2 hdec⟩
  · rw [dite_eq_right hlt] at hif ⊢
    rcases hif with ⟨h1, hK⟩
    refine ⟨h1, fun st' objs' hpm hrem hdec => ?_⟩
    refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 =>
      decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd hdec o ho ho0⟩,
      hK st' objs' hpm hrem hdec⟩

private theorem hArrayUsetWp_globalsPres {arr idx v : BitVec 64} {K : HPost} {σ : HState}
    (h : HArrayUsetWp arr idx v K σ) :
    HArrayUsetWp arr idx v (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  rcases h with ⟨k, hk, had, hcan, hnotin, hwf, hcl, hif⟩
  refine ⟨k, hk, had, hcan, hnotin, hwf, hcl, ?_⟩
  dsimp only at hif ⊢
  by_cases hlt : idx.toNat < (σ.objs[k]'hk).fields.length
  · rw [dite_eq_left hlt] at hif ⊢
    rcases hif with ⟨hrc, h1, h2, hK⟩
    refine ⟨hrc, h1, h2, fun r st' objs' hr0 hr8 hpm hrem hrEq rObj mid1 mid2
        hrObj hmid1a hmid1b hmid2 hdec => ?_⟩
    have hr1 : rObj.rc = 1#32 := by rw [hrObj]; rfl
    exact ⟨hArraySetBody_globalsPres hk hpm hr1 hmid1a hmid1b hmid2 hdec,
      hK r st' objs' hr0 hr8 hpm hrem hrEq rObj mid1 mid2 hrObj hmid1a hmid1b hmid2 hdec⟩
  · rw [dite_eq_right hlt] at hif ⊢
    rcases hif with ⟨h1, hK⟩
    refine ⟨h1, fun st' objs' hpm hrem hdec => ?_⟩
    refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 =>
      decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd hdec o ho ho0⟩,
      hK st' objs' hpm hrem hdec⟩

private theorem hArrayPushSwapBody_globalsPres {σ : HState} {k : Nat} (hk : k < σ.objs.length)
    {st' : RtC0State} {rObj : LcnfObj} {childObjs' : List LcnfObj}
    {fields : List (BitVec 64)}
    (hpm : st'.PreservesMeta σ.st)
    (h1 : (σ.objs[k]'hk).rc = 1#32 → childObjs' = σ.objs.eraseIdx k)
    (h2 : (σ.objs[k]'hk).rc ≠ 1#32 →
      childObjs' = incChildrenObjs fields (σ.objs.eraseIdx k)) :
    GlobalsPres σ { σ with st := st', objs :=
      if (σ.objs[k]'hk).rc = 1#32 then rObj :: childObjs'
      else rObj :: (σ.objs[k]'hk).withRc (decNonExclRc (σ.objs[k]'hk).rc) :: childObjs' } := by
  refine ⟨hpm.2.1.symm, fun _ o ho _ ho0 => ?_⟩
  by_cases hrc : (σ.objs[k]'hk).rc = 1#32
  · rw [ite_eq_left hrc, h1 hrc]
    refine List.mem_cons_of_mem _ (mem_eraseIdx_of_ne σ.objs hk ho fun heq => ?_)
    rw [heq, hrc] at ho0; cases ho0
  · rw [ite_eq_right hrc, h2 hrc]
    refine List.mem_cons_of_mem _ ?_
    by_cases heq : o = σ.objs[k]'hk
    · rw [heq]
      have ho0' : (σ.objs[k]'hk).rc = 0#32 := by rw [← heq]; exact ho0
      have hself :
          (σ.objs[k]'hk).withRc (decNonExclRc (σ.objs[k]'hk).rc) = σ.objs[k]'hk := by
        rw [ho0', decNonExclRc_zero]; exact withRc_self_of_eq ho0'
      rw [hself]
      exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (incChildrenObjs_pres_persist fields
        (mem_eraseIdx_of_ne σ.objs hk ho heq) ho0)

private theorem hArrayPrimWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HArrayPrimWp op as K X σ) :
    HArrayPrimWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HArrayPrimWp at h ⊢
  by_cases h1 : op = "size" ∨ op = "usize"
  · rcases h1 with rfl | rfl <;> (
      rcases as with _ | ⟨_, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim h
      cases hwa : wa.toBV64? with
      | none => simp [hwa] at h
      | some _ =>
        simp only [hwa] at h ⊢
        rcases h with ⟨ao, hm, ha, hc, hk⟩
        exact ⟨ao, hm, ha, hc, GlobalsPres.refl σ, hk⟩)
  by_cases h2 : op = "propagateMark"
  · subst h2
    rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    exact ⟨h.1, GlobalsPres.refl σ, h.2⟩
  by_cases h3 : op = "empty"
  · subst h3
    rcases as with _ | ⟨_, _ | _⟩ <;> try exact False.elim h
    exact ⟨h.1, fun p st' h0 h8 hpm hle hc =>
      ⟨GlobalsPres.of_preservesMeta_cons hpm, h.2 p st' h0 h8 hpm hle hc⟩⟩
  by_cases h4 : op = "mkEmpty" ∨ op = "emptyWithCapacity"
  · rcases h4 with rfl | rfl <;> (
      rcases as with _ | ⟨_, _ | ⟨wc, _ | _⟩⟩ <;> try exact False.elim h
      cases hwc : wc.toBV64? with
      | none => simp [hwc] at h
      | some cap =>
        simp only [hwc] at h ⊢
        by_cases hle : (if cap &&& 1#64 ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ arrMaxCap
        · rw [ite_eq_left hle] at h ⊢
          exact ⟨h.1, fun p st' h0 h8 hpm hle' hc =>
            ⟨GlobalsPres.of_preservesMeta_cons hpm, h.2 p st' h0 h8 hpm hle' hc⟩⟩
        · rw [ite_eq_right hle] at h ⊢; exact h)
  by_cases h5 : op = "push"
  · subst h5
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wv, _ | _⟩⟩⟩ <;> try exact False.elim h
    cases hwa : wa.toBV64? with
    | none => simp [hwa] at h
    | some _ => cases hwv : wv.toBV64? with
      | none => simp [hwa, hwv] at h
      | some _ =>
        simp only [hwa, hwv] at h ⊢
        rcases h with ⟨k, hk, ha, hc, hwf, hsh, hif⟩
        refine ⟨k, hk, ha, hc, hwf, hsh, ?_⟩
        by_cases hcap : (σ.objs[k]'hk).cap ≤ (σ.objs[k]'hk).fields.length ∧
            arrMaxCap ≤ (σ.objs[k]'hk).cap
        · rw [ite_eq_left hcap] at hif ⊢; exact hif
        · rw [ite_eq_right hcap] at hif ⊢
          exact ⟨hif.1, fun r st' ch' h0 h8 hpm hle heq hrc hc1 hc2 =>
            ⟨hArrayPushSwapBody_globalsPres hk hpm hc1 hc2,
              hif.2 r st' ch' h0 h8 hpm hle heq hrc hc1 hc2⟩⟩
  by_cases h6 : op = "get!Internal"
  · subst h6
    rcases as with _ | ⟨_, _ | ⟨wdv, _ | ⟨wa, _ | ⟨wi, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wdv.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wa.toBV64? with
      | none => simp [h1s, h2s] at h
      | some _ => cases h3s : wi.toBV64? with
        | none => simp [h1s, h2s, h3s] at h
        | some _ =>
          simp only [h1s, h2s, h3s] at h ⊢
          rcases h with ⟨ao, hm, ha, hc, hwf, hret, hk⟩
          exact ⟨ao, hm, ha, hc, hwf, hret, ⟨⟨rfl, fun _ o ho _ ho0 =>
            mem_incObjList_ite _ ho ho0⟩, hk⟩⟩
  by_cases h7 : op = "get!InternalBorrowed"
  · subst h7
    rcases as with _ | ⟨_, _ | ⟨wdv, _ | ⟨wa, _ | ⟨wi, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wdv.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wa.toBV64? with
      | none => simp [h1s, h2s] at h
      | some _ => cases h3s : wi.toBV64? with
        | none => simp [h1s, h2s, h3s] at h
        | some _ =>
          simp only [h1s, h2s, h3s] at h ⊢
          rcases h with ⟨ao, hm, ha, hc, hwf, hk⟩
          exact ⟨ao, hm, ha, hc, hwf, GlobalsPres.refl σ, hk⟩
  by_cases h8 : op = "set!"
  · subst h8
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wa.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wi.toBV64? with
      | none => simp [h1s, h2s] at h
      | some _ => cases h3s : wv.toBV64? with
        | none => simp [h1s, h2s, h3s] at h
        | some _ => simp only [h1s, h2s, h3s] at h ⊢; exact hArraySetWp_globalsPres h
  by_cases h9 : op = "set"
  · subst h9
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;>
      try exact False.elim h
    cases h1s : wa.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wi.toBV64? with
      | none => simp [h1s, h2s] at h
      | some _ => cases h3s : wv.toBV64? with
        | none => simp [h1s, h2s, h3s] at h
        | some _ => simp only [h1s, h2s, h3s] at h ⊢; exact hArraySetWp_globalsPres h
  have hne : op ≠ "size" ∧ op ≠ "usize" ∧ op ≠ "propagateMark" ∧ op ≠ "empty" ∧
      op ≠ "mkEmpty" ∧ op ≠ "emptyWithCapacity" ∧ op ≠ "push" ∧
      op ≠ "get!Internal" ∧ op ≠ "get!InternalBorrowed" ∧ op ≠ "set!" ∧ op ≠ "set" := by
    clear h K X σ; simp_all
  simp [hne] at h

private theorem hArrayPrimExtWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HArrayPrimExtWp op as K X σ) :
    HArrayPrimExtWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HArrayPrimExtWp at h ⊢
  by_cases h1 : op = "mk"
  · subst h1
    rcases as with _ | ⟨_, _ | ⟨wl, _ | _⟩⟩ <;> try exact False.elim h
    cases hwl : wl.toBV64? with
    | none => simp [hwl] at h
    | some _ =>
      simp only [hwl] at h ⊢
      rcases h with ⟨elems, hl, hwf, hel, hif⟩
      refine ⟨elems, hl, hwf, hel, ?_⟩
      by_cases hcap : arrMaxCap < elems.length
      · rw [ite_eq_left hcap] at hif ⊢; exact hif
      · rw [ite_eq_right hcap] at hif ⊢
        refine ⟨hif.1, hif.2.1, fun arr st' objs' h0 h8 hpm hle hc hdec => ?_⟩
        have hgp : GlobalsPres σ
            { σ with st := st', objs := mkArrObj arr 1#32 elems.length elems :: objs' } := by
          refine ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _ ?_⟩
          have hnd1 : ((incElemsList elems σ.objs).map LcnfObj.addr).Nodup := by
            rw [incElemsList_map_addr]; exact hnd
          exact decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd1 hdec o
            (incElemsList_pres_persist elems ho ho0) ho0
        exact ⟨hgp, hif.2.2 arr st' objs' h0 h8 hpm hle hc hdec⟩
  by_cases h2 : op = "toList"
  · subst h2
    rcases as with _ | ⟨_, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim h
    cases hwa : wa.toBV64? with
    | none => simp [hwa] at h
    | some _ =>
      simp only [hwa] at h ⊢
      rcases h with ⟨ao, hm, ha, hc, hwf, hel, ho1, hrem, hk⟩
      refine ⟨ao, hm, ha, hc, hwf, hel, ho1, hrem,
        fun res st' resObjs objs' hpm hle hex hdec => ?_⟩
      have hgp : GlobalsPres σ { σ with st := st', objs := resObjs ++ objs' } := by
        refine ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_append_right resObjs ?_⟩
        have hnd1 : ((incElemsList ao.fields.reverse σ.objs).map LcnfObj.addr).Nodup := by
          rw [incElemsList_map_addr]; exact hnd
        exact decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd1 hdec o
          (incElemsList_pres_persist ao.fields.reverse ho ho0) ho0
      exact ⟨hgp, hk res st' resObjs objs' hpm hle hex hdec⟩
  by_cases h3 : op = "replicate"
  · subst h3
    rcases as with _ | ⟨_, _ | ⟨wn, _ | ⟨wv, _ | _⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wn.toBV64? with
    | none => simp [h1s] at h
    | some n => cases h2s : wv.toBV64? with
      | none => simp [h1s, h2s] at h
      | some v =>
        simp only [h1s, h2s] at h ⊢
        by_cases hcap : (n &&& 1#64) = 0#64 ∨ arrMaxCap < (n >>> 1).toNat
        · rw [ite_eq_left hcap] at h ⊢; exact h
        · rw [ite_eq_right hcap] at h ⊢
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            fun arr st' objs' h0 h8 hpm hle hc hc0 hc1 hgt => ?_⟩
          have hk := h.2.2.2.2 arr st' objs' h0 h8 hpm hle hc hc0 hc1 hgt
          refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _ ?_⟩, hk⟩
          have hcnt := Nat.lt_trichotomy ((n >>> 1).toNat) 1
          rcases hcnt with hlt1 | heq1 | hgt1
          · have hc0' : (n >>> 1).toNat = 0 := by omega
            exact decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd
              (hc0 hc0') o ho ho0
          · rw [hc1 heq1]; exact ho
          · have hg := hgt hgt1
            by_cases hsc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
            · rw [ite_eq_left hsc] at hg; rw [hg]; exact ho
            · rw [ite_eq_right hsc] at hg
              rcases hg with ⟨_, _, _, hrcif⟩
              split at hrcif
              · rw [hrcif]; exact addRcObjList_pres_persist v _ ho ho0
              · exact markPersistRel_pres_persist hrcif ho ho0
  by_cases h4 : op = "getInternal"
  · subst h4
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    exact hArrayPrimWp_globalsPres h
  by_cases h4b : op = "getInternalBorrowed"
  · subst h4b
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    exact hArrayPrimWp_globalsPres h
  by_cases h5 : op = "uget"
  · subst h5
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wa.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wi.toBV64? with
      | none => simp [h1s, h2s] at h
      | some idx =>
        simp only [h1s, h2s] at h ⊢
        rcases h with ⟨ao, hm, ha, hc, hwf, hif⟩
        refine ⟨ao, hm, ha, hc, hwf, ?_⟩
        by_cases hlt : idx.toNat < ao.fields.length
        · rw [dite_eq_left hlt] at hif ⊢
          exact ⟨hif.1, ⟨⟨rfl, fun _ o ho _ ho0 => mem_incObjList_ite _ ho ho0⟩, hif.2⟩⟩
        · rw [dite_eq_right hlt] at hif ⊢; exact hif
  by_cases h6 : op = "ugetBorrowed"
  · subst h6
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wa.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wi.toBV64? with
      | none => simp [h1s, h2s] at h
      | some idx =>
        simp only [h1s, h2s] at h ⊢
        rcases h with ⟨ao, hm, ha, hc, hwf, hif⟩
        refine ⟨ao, hm, ha, hc, hwf, ?_⟩
        by_cases hlt : idx.toNat < ao.fields.length
        · rw [dite_eq_left hlt] at hif ⊢; exact ⟨GlobalsPres.refl σ, hif⟩
        · rw [dite_eq_right hlt] at hif ⊢; exact hif
  by_cases h7 : op = "uset"
  · subst h7
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;>
      try exact False.elim h
    cases h1s : wa.toBV64? with
    | none => simp [h1s] at h
    | some _ => cases h2s : wi.toBV64? with
      | none => simp [h1s, h2s] at h
      | some _ => cases h3s : wv.toBV64? with
        | none => simp [h1s, h2s, h3s] at h
        | some _ => simp only [h1s, h2s, h3s] at h ⊢; exact hArrayUsetWp_globalsPres h
  by_cases h8 : op = "pop"
  · subst h8
    rcases as with _ | ⟨_, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim h
    cases hwa : wa.toBV64? with
    | none => simp [hwa] at h
    | some _ =>
      simp only [hwa] at h ⊢
      rcases h with ⟨k, hk, ha, hc, hnotin, hwf, hcl, hsh, hexcl, hkfn⟩
      refine ⟨k, hk, ha, hc, hnotin, hwf, hcl, hsh, hexcl,
        fun r st' objs' hr0 hr8 hpm hrem hrEq rObj mid1 mid2
          hrObj hmid1a hmid1b hmid2 hdec => ?_⟩
      have hkOrig := hkfn r st' objs' hr0 hr8 hpm hrem hrEq rObj mid1 mid2
        hrObj hmid1a hmid1b hmid2 hdec
      refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 => ?_⟩, hkOrig⟩
      obtain ⟨hndMid, hpresMid⟩ := arrayMid_pres_and_nodup hk _ hmid1a hmid1b hnd
      by_cases hpos : 0 < (σ.objs[k]'hk).fields.length
      · rw [dite_eq_left hpos] at hdec
        have hpfx : ∀ x ∈ [rObj], x.rc ≠ 0#32 := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hrObj, mkArrObj]
          · cases hx'
        exact decObjRel_pres_persist hpfx hndMid (by simpa [hmid2] using hdec) o
          (hpresMid o ho ho0) ho0
      · rw [dite_eq_right hpos] at hdec
        rw [hdec, hmid2]
        exact List.mem_cons_of_mem _ (hpresMid o ho ho0)
  by_cases h9 : op = "swap"
  · subst h9
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wj, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try exact False.elim h
    cases h1s : wa.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some i =>
    cases h3s : wj.toBV64? with | none => simp [h1s, h2s, h3s] at h | some j =>
    simp only [h1s, h2s, h3s] at h ⊢
    rcases h with ⟨k, hk, ha, hc, hwf, hif⟩
    refine ⟨k, hk, ha, hc, hwf, ?_⟩
    by_cases hbd : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
        (i >>> 1).toNat < (σ.objs[k]'hk).fields.length ∧
        (j >>> 1).toNat < (σ.objs[k]'hk).fields.length
    · rw [dite_eq_left hbd] at hif ⊢
      exact ⟨hif.1, fun r st' ch' h0 h8 hpm hle heq hca hc1 hc2 =>
        ⟨hArrayPushSwapBody_globalsPres hk hpm hc1 hc2,
          hif.2 r st' ch' h0 h8 hpm hle heq hca hc1 hc2⟩⟩
    · rw [dite_eq_right hbd] at hif ⊢
      simp only [show ("swap" == "swapIfInBounds") = false from by decide,
        Bool.false_eq_true, ↓reduceIte] at hif ⊢
      exact hif
  by_cases h10 : op = "swapIfInBounds"
  · subst h10
    rcases as with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wj, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wa.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some i =>
    cases h3s : wj.toBV64? with | none => simp [h1s, h2s, h3s] at h | some j =>
    simp only [h1s, h2s, h3s] at h ⊢
    rcases h with ⟨k, hk, ha, hc, hwf, hif⟩
    refine ⟨k, hk, ha, hc, hwf, ?_⟩
    by_cases hbd : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
        (i >>> 1).toNat < (σ.objs[k]'hk).fields.length ∧
        (j >>> 1).toNat < (σ.objs[k]'hk).fields.length
    · rw [dite_eq_left hbd] at hif ⊢
      exact ⟨hif.1, fun r st' ch' h0 h8 hpm hle heq hca hc1 hc2 =>
        ⟨hArrayPushSwapBody_globalsPres hk hpm hc1 hc2,
          hif.2 r st' ch' h0 h8 hpm hle heq hca hc1 hc2⟩⟩
    · rw [dite_eq_right hbd] at hif ⊢
      simp only [show ("swapIfInBounds" == "swapIfInBounds") = true from by decide,
        ↓reduceIte] at hif ⊢
      exact ⟨GlobalsPres.refl σ, hif⟩
  have hne : op ≠ "mk" ∧ op ≠ "toList" ∧ op ≠ "replicate" ∧ op ≠ "getInternal" ∧
      op ≠ "getInternalBorrowed" ∧ op ≠ "uget" ∧ op ≠ "ugetBorrowed" ∧ op ≠ "uset" ∧
      op ≠ "pop" ∧ op ≠ "swap" ∧ op ≠ "swapIfInBounds" := by
    clear h K X σ; simp_all
  simp [hne] at h

private theorem baSetPres_globalsPres {σ : HState} {k : Nat} (hk : k < σ.objs.length)
    {st' : RtC0State} {rObj : LcnfObj} (hpm : st'.PreservesMeta σ.st) :
    let decObj := (σ.objs[k]'hk).withRc (decNonExclRc (σ.objs[k]'hk).rc)
    let objs' :=
      if (σ.objs[k]'hk).rc = 1#32 then σ.objs.set k rObj
      else rObj :: σ.objs.set k decObj
    GlobalsPres σ { σ with st := st', objs := objs' } := by
  refine ⟨hpm.2.1.symm, fun _ o ho _ ho0 => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  dsimp only
  by_cases hrc : (σ.objs[k]'hk).rc = 1#32
  · rw [ite_eq_left hrc]
    by_cases hij : j = k
    · subst hij; rw [ho0] at hrc; cases hrc
    · have hj' : j < (σ.objs.set k rObj).length := by simpa using hj
      have hm : (σ.objs.set k rObj)[j]'hj' = σ.objs[j]'hj :=
        List.getElem_set_ne (Ne.symm hij) hj'
      rw [← hm]; exact List.getElem_mem hj'
  · rw [ite_eq_right hrc]
    refine List.mem_cons_of_mem _ ?_
    by_cases hij : j = k
    · subst hij
      let d0 := (σ.objs[j]'hk).withRc (decNonExclRc (σ.objs[j]'hk).rc)
      have hself : d0 = σ.objs[j]'hk := by
        dsimp only [d0]
        rw [ho0, decNonExclRc_zero]; exact withRc_self_of_eq ho0
      have hk' : j < (σ.objs.set j d0).length := by simpa using hk
      have hget : (σ.objs.set j d0)[j]'hk' = d0 := List.getElem_set_self hk'
      have hmem : d0 ∈ σ.objs.set j d0 :=
        Eq.subst (motive := fun x => x ∈ σ.objs.set j d0) hget (List.getElem_mem hk')
      exact Eq.subst (motive := fun x => x ∈ σ.objs.set j d0) hself hmem
    · have hj' : j < (σ.objs.set k ((σ.objs[k]'hk).withRc
          (decNonExclRc (σ.objs[k]'hk).rc))).length := by simpa using hj
      have hm : (σ.objs.set k ((σ.objs[k]'hk).withRc
          (decNonExclRc (σ.objs[k]'hk).rc)))[j]'hj' = σ.objs[j]'hj :=
        List.getElem_set_ne (Ne.symm hij) hj'
      rw [← hm]; exact List.getElem_mem hj'

private theorem hByteArrayPrimWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HByteArrayPrimWp op as K X σ) :
    HByteArrayPrimWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HByteArrayPrimWp at h ⊢
  by_cases h1 : op = "size" ∨ op = "usize"
  · rcases h1 with rfl | rfl <;> (
      rcases as with _ | ⟨wba, _ | _⟩ <;> try exact False.elim h
      cases hwa : wba.toBV64? with
      | none => simp [hwa] at h
      | some _ =>
        simp only [hwa] at h ⊢
        rcases h with ⟨bo, hm, ha, hc, hk⟩
        exact ⟨bo, hm, ha, hc, GlobalsPres.refl σ, hk⟩)
  by_cases h2 : op = "propagateMark"
  · subst h2
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact False.elim h
    exact ⟨h.1, GlobalsPres.refl σ, h.2⟩
  by_cases h3 : op = "get!"
  · subst h3
    rcases as with _ | ⟨wba, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some _ =>
    simp only [h1s, h2s] at h ⊢
    rcases h with ⟨bo, hm, ha, hc, hk⟩
    exact ⟨bo, hm, ha, hc, GlobalsPres.refl σ, hk⟩
  by_cases h3b : op = "get"
  · subst h3b
    rcases as with _ | ⟨wba, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some _ =>
    simp only [h1s, h2s] at h ⊢
    rcases h with ⟨bo, hm, ha, hc, hk⟩
    exact ⟨bo, hm, ha, hc, GlobalsPres.refl σ, hk⟩
  by_cases h4 : op = "push"
  · subst h4
    rcases as with _ | ⟨wba, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wb.toBits? 8 with | none => simp [h1s, h2s] at h | some _ =>
    simp only [h1s, h2s] at h ⊢
    rcases h with ⟨k, hk, ha, hc, hif⟩
    refine ⟨k, hk, ha, hc, ?_⟩
    by_cases hcap : (σ.objs[k]'hk).cap ≤ (σ.objs[k]'hk).arrSize ∧
        baMaxCap ≤ (σ.objs[k]'hk).cap
    · rw [ite_eq_left hcap] at hif ⊢; exact hif
    · rw [ite_eq_right hcap] at hif ⊢
      exact ⟨hif.1, fun r st' h0 h8 hpm hle heq hb =>
        ⟨baSetPres_globalsPres hk hpm, hif.2 r st' h0 h8 hpm hle heq hb⟩⟩
  have hne : op ≠ "size" ∧ op ≠ "usize" ∧ op ≠ "propagateMark" ∧
      op ≠ "get!" ∧ op ≠ "get" ∧ op ≠ "push" := by
    clear h K X σ; simp_all
  simp [hne] at h

private theorem hByteArrayPrimExtWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HByteArrayPrimExtWp op as K X σ) :
    HByteArrayPrimExtWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HByteArrayPrimExtWp at h ⊢
  by_cases h1 : op = "empty"
  · subst h1
    cases as with
    | cons _ _ => exact False.elim h
    | nil =>
      by_cases hbe : σ.st.hdr.s_ba_empty ≠ 0#64
      · rw [ite_eq_left hbe] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
      · rw [ite_eq_right hbe] at h ⊢
        refine ⟨h.1, h.2.1, fun p st' h0 h8 hpm hle he => ?_⟩
        exact ⟨⟨hpm.2.1.symm, fun _ _ ho _ _ => List.mem_cons_of_mem _ ho⟩,
          h.2.2 p st' h0 h8 hpm hle he⟩
  by_cases h2 : op = "emptyWithCapacity"
  · subst h2
    rcases as with _ | ⟨wc, _ | _⟩ <;> try exact False.elim h
    cases hwc : wc.toBV64? with
    | none => simp [hwc] at h
    | some cap =>
      simp only [hwc] at h ⊢
      by_cases hle : (if cap &&& 1#64 ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ baMaxCap
      · rw [ite_eq_left hle] at h ⊢
        exact ⟨h.1, fun p st' h0 h8 hpm hle' hc =>
          ⟨GlobalsPres.of_preservesMeta_cons hpm, h.2 p st' h0 h8 hpm hle' hc⟩⟩
      · rw [ite_eq_right hle] at h ⊢; exact h
  by_cases h3 : op = "mk"
  · subst h3
    rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
    cases hwa : wa.toBV64? with
    | none => simp [hwa] at h
    | some _ =>
      simp only [hwa] at h ⊢
      rcases h with ⟨o, hm, ha, hc, hbf, hwf, hrc, hcan, hk⟩
      refine ⟨o, hm, ha, hc, hbf, hwf, hrc, hcan,
        fun ba st' objs' h0 h8 hpm hle hb hdec => ?_⟩
      exact ⟨⟨hpm.2.1.symm, fun hnd x hx _ hx0 => List.mem_cons_of_mem _
        (decObjRel_pres_persist (pfx := []) (fun _ hz => by cases hz) hnd hdec x hx hx0)⟩,
        hk ba st' objs' h0 h8 hpm hle hb hdec⟩
  by_cases h3b : op = "data"
  · subst h3b
    rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
    cases hwa : wa.toBV64? with
    | none => simp [hwa] at h
    | some _ =>
      simp only [hwa] at h ⊢
      rcases h with ⟨o, hm, ha, hc, hwf, hrc, hif⟩
      refine ⟨o, hm, ha, hc, hwf, hrc, ?_⟩
      by_cases hcap : arrMaxCap < o.scalarData.length
      · rw [ite_eq_left hcap] at hif ⊢; exact hif
      · rw [ite_eq_right hcap] at hif ⊢
        refine ⟨hif.1, fun arr st' objs' h0 h8 hpm hle ha' hdec => ?_⟩
        exact ⟨⟨hpm.2.1.symm, fun hnd x hx _ hx0 => List.mem_cons_of_mem _
          (decObjRel_pres_persist (pfx := []) (fun _ hz => by cases hz) hnd hdec x hx hx0)⟩,
          hif.2 arr st' objs' h0 h8 hpm hle ha' hdec⟩
  by_cases h4 : op = "uget"
  · subst h4
    rcases as with _ | ⟨wba, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some _ =>
    simp only [h1s, h2s] at h ⊢
    rcases h with ⟨bo, hm, ha, hc, hk⟩
    exact ⟨bo, hm, ha, hc, GlobalsPres.refl σ, hk⟩
  by_cases h5 : op = "set!"
  · subst h5
    rcases as with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | _⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some idx =>
    cases h3s : wb.toBits? 8 with | none => simp [h1s, h2s, h3s] at h | some _ =>
    have hbeq : ("set!" == "uset") = false := rfl
    simp only [h1s, h2s, h3s, hbeq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h with ⟨k, hk, ha, hc, hif⟩
    refine ⟨k, hk, ha, hc, ?_⟩
    by_cases hge : (if (0#64 : BitVec 64) ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else (σ.objs[k]'hk).arrSize) ≥ (σ.objs[k]'hk).arrSize
    · rw [ite_eq_left hge] at hif ⊢; exact ⟨GlobalsPres.refl σ, hif⟩
    · rw [ite_eq_right hge] at hif ⊢
      exact ⟨hif.1, fun r st' h0 h8 hpm hle heq hb =>
        ⟨baSetPres_globalsPres hk hpm, hif.2 r st' h0 h8 hpm hle heq hb⟩⟩
  by_cases h5c : op = "set"
  · subst h5c
    rcases as with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some idx =>
    cases h3s : wb.toBits? 8 with | none => simp [h1s, h2s, h3s] at h | some _ =>
    have hbeq : ("set" == "uset") = false := rfl
    simp only [h1s, h2s, h3s, hbeq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h with ⟨k, hk, ha, hc, hif⟩
    refine ⟨k, hk, ha, hc, ?_⟩
    by_cases hge : (if (0#64 : BitVec 64) ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else (σ.objs[k]'hk).arrSize) ≥ (σ.objs[k]'hk).arrSize
    · rw [ite_eq_left hge] at hif ⊢; exact ⟨GlobalsPres.refl σ, hif⟩
    · rw [ite_eq_right hge] at hif ⊢
      exact ⟨hif.1, fun r st' h0 h8 hpm hle heq hb =>
        ⟨baSetPres_globalsPres hk hpm, hif.2 r st' h0 h8 hpm hle heq hb⟩⟩
  by_cases h5b : op = "uset"
  · subst h5b
    rcases as with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim h
    cases h1s : wba.toBV64? with | none => simp [h1s] at h | some _ =>
    cases h2s : wi.toBV64? with | none => simp [h1s, h2s] at h | some idx =>
    cases h3s : wb.toBits? 8 with | none => simp [h1s, h2s, h3s] at h | some _ =>
    have hbeq : ("uset" == "uset") = true := rfl
    simp only [h1s, h2s, h3s, hbeq, ↓reduceIte] at h ⊢
    rcases h with ⟨k, hk, ha, hc, hif⟩
    refine ⟨k, hk, ha, hc, ?_⟩
    by_cases hge : (if (1#64 : BitVec 64) ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else (σ.objs[k]'hk).arrSize) ≥ (σ.objs[k]'hk).arrSize
    · rw [ite_eq_left hge] at hif ⊢; exact ⟨GlobalsPres.refl σ, hif⟩
    · rw [ite_eq_right hge] at hif ⊢
      exact ⟨hif.1, fun r st' h0 h8 hpm hle heq hb =>
        ⟨baSetPres_globalsPres hk hpm, hif.2 r st' h0 h8 hpm hle heq hb⟩⟩
  by_cases h6 : op = "beq" ∨ op = "decEq" ∨ op = "decidableLT" ∨ op = "compare"
  · rcases h6 with rfl | rfl | rfl | rfl <;> (
      rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim h
      cases h1s : wa.toBV64? with | none => simp [h1s] at h | some _ =>
      cases h2s : wb.toBV64? with | none => simp [h1s, h2s] at h | some _ =>
      simp only [h1s, h2s] at h ⊢
      rcases h with ⟨ao, hao, bo, hbo, haa, hba, hca, hcb, hk⟩
      exact ⟨ao, hao, bo, hbo, haa, hba, hca, hcb, GlobalsPres.refl σ, hk⟩)
  have hne : op ≠ "empty" ∧ op ≠ "emptyWithCapacity" ∧ op ≠ "mk" ∧ op ≠ "data" ∧
      op ≠ "uget" ∧ op ≠ "set!" ∧ op ≠ "set" ∧ op ≠ "uset" ∧
      op ≠ "beq" ∧ op ≠ "decEq" ∧ op ≠ "decidableLT" ∧ op ≠ "compare" := by
    exact ⟨h1, h2, h3, h3b, h4, h5, h5c, h5b, fun he => h6 (Or.inl he),
      fun he => h6 (Or.inr (Or.inl he)), fun he => h6 (Or.inr (Or.inr (Or.inl he))),
      fun he => h6 (Or.inr (Or.inr (Or.inr he)))⟩
  simp [hne] at h

private theorem hStringAppendWp_globalsPres {s1 s2 : BitVec 64} {K : HPost} {X : HXPost}
    {σ : HState} (h : HStringAppendWp s1 s2 K X σ) :
    HStringAppendWp s1 s2 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  rcases h with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hwf, hif⟩
  refine ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hwf, ?_⟩
  dsimp only at hif ⊢
  by_cases h0 : (strPayload o2).length = 0
  · rw [ite_eq_left h0] at hif ⊢; exact ⟨GlobalsPres.refl σ, hif⟩
  · rw [ite_eq_right h0] at hif ⊢
    by_cases hcap : strMaxCap ≤ (strPayload o1).length + (strPayload o2).length
    · rw [ite_eq_left hcap] at hif ⊢; exact hif
    · rw [ite_eq_right hcap] at hif ⊢
      refine ⟨hif.1, fun r st' objs' h0' h8 hpm hle hin hnin => ?_⟩
      have hk := hif.2 r st' objs' h0' h8 hpm hle hin hnin
      refine ⟨⟨hpm.2.1.symm, fun hnd o ho hwo ho0 => ?_⟩, hk⟩
      by_cases hip : o1.rc = 1#32 ∧ (strPayload o1 ++ strPayload o2).length + 1 ≤ o1.cap
      · obtain ⟨_, _, hobjs⟩ := hin hip
        rw [hobjs, List.mem_map]
        refine ⟨o, ho, ?_⟩
        by_cases had : o.addr = s1
        · have hoeq : o = o1 := mem_of_nodup_addr_eq hnd ho hm1 (had.trans ha1.symm)
          subst hoeq; rw [ho0] at hip; cases hip.1
        · simp [had]
      · obtain ⟨objs1, hdec, rfl⟩ := hnin hip
        exact List.mem_cons_of_mem _
          (decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd hdec o ho ho0)

private theorem hStringPrimWp_globalsPres {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HStringPrimWp parts as K X σ) :
    HStringPrimWp parts as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HStringPrimWp at h ⊢
  rcases parts with _ | ⟨p0, rest⟩
  · exact False.elim h
  · rcases rest with _ | ⟨p1, rest2⟩
    · by_cases hlen : p0 = "length" ∨ p0 = "utf8ByteSize"
      · rcases hlen with rfl | rfl <;> (
          rcases as with _ | ⟨ws, _ | _⟩ <;> try exact False.elim h
          cases hs : ws.toBV64? with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs] at h ⊢
            rcases h with ⟨so, hm, ha, hc, hk⟩
            exact ⟨so, hm, ha, hc, GlobalsPres.refl σ, hk⟩)
      by_cases hpm : p0 = "propagateMark"
      · subst hpm
        rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact False.elim h
        exact ⟨h.1, GlobalsPres.refl σ, h.2⟩
      by_cases happ : p0 = "append"
      · subst happ
        rcases as with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> try exact False.elim h
        cases h1s : w1.toBV64? with | none => simp [h1s] at h | some _ =>
        cases h2s : w2.toBV64? with | none => simp [h1s, h2s] at h | some _ =>
        simp only [h1s, h2s] at h ⊢; exact hStringAppendWp_globalsPres h
      by_cases hcmp : p0 = "decEq" ∨ p0 = "decidableLT"
      · rcases hcmp with rfl | rfl <;> (
          rcases as with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> try exact False.elim h
          cases h1s : w1.toBV64? with | none => simp [h1s] at h | some s1 =>
          cases h2s : w2.toBV64? with | none => simp [h1s, h2s] at h | some s2 =>
          simp only [h1s, h2s] at h ⊢
          by_cases heqs : s1 = s2
          · rw [ite_eq_left heqs] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
          · rw [ite_eq_right heqs] at h ⊢
            rcases h with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hk⟩
            exact ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, GlobalsPres.refl σ, hk⟩)
      have hne : p0 ≠ "length" ∧ p0 ≠ "utf8ByteSize" ∧ p0 ≠ "propagateMark" ∧
          p0 ≠ "append" ∧ p0 ≠ "decEq" ∧ p0 ≠ "decidableLT" := by
        clear h K X σ; simp_all
      simp [hne] at h
    · rcases rest2 with _ | ⟨_, _⟩
      · by_cases h1 : p0 = "Internal" ∧ p1 = "length"
        · rcases h1 with ⟨rfl, rfl⟩
          rcases as with _ | ⟨ws, _ | _⟩ <;> try exact False.elim h
          cases hs : ws.toBV64? with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs] at h ⊢
            rcases h with ⟨so, hm, ha, hc, hk⟩
            exact ⟨so, hm, ha, hc, GlobalsPres.refl σ, hk⟩
        by_cases h2 : p0 = "Internal" ∧ p1 = "append"
        · rcases h2 with ⟨rfl, rfl⟩
          rcases as with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> try exact False.elim h
          cases h1s : w1.toBV64? with | none => simp [h1s] at h | some _ =>
          cases h2s : w2.toBV64? with | none => simp [h1s, h2s] at h | some _ =>
          simp only [h1s, h2s] at h ⊢; exact hStringAppendWp_globalsPres h
        have hne : ¬ (p0 = "Internal" ∧ p1 = "length") ∧ ¬ (p0 = "Internal" ∧ p1 = "append") :=
          ⟨h1, h2⟩
        split at h <;> simp_all
      · split at h <;> simp_all

private theorem hStringPosOp_globalsPres {σ : HState} {op : BitVec 64} {rw : Nat}
    {ws wi we : Word} {K : HPost}
    (h : (match ws.toBV64?, wi.toBV64?, we.toBV64? with
      | some s, some idxV, some endV =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          let objs := σ.objs.eraseIdx k
          sObj.addr = s ∧ StrCanon sObj ∧
          (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
            ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
          (∀ o ∈ objs, o.Wf) ∧
          let bs := strPayload sObj
          if op = 3#64 then
            let b := strPosClamp idxV bs.length
            let e := strPosClamp endV bs.length
            let sub := if b < e then (bs.take e).drop b else []
            let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
            canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
              StrCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
          else
            let σ' :=
              if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
                { σ with objs := sObj :: incObjList idxV objs }
              else σ
            K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
      | _, _, _ => False)) :
    (match ws.toBV64?, wi.toBV64?, we.toBV64? with
      | some s, some idxV, some endV =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          let objs := σ.objs.eraseIdx k
          sObj.addr = s ∧ StrCanon sObj ∧
          (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
            ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
          (∀ o ∈ objs, o.Wf) ∧
          let bs := strPayload sObj
          if op = 3#64 then
            let b := strPosClamp idxV bs.length
            let e := strPosClamp endV bs.length
            let sub := if b < e then (bs.take e).drop b else []
            let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
            canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
              StrCanon rObj →
              GlobalsPres σ { σ with st := st', objs := rObj :: σ.objs } ∧
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
          else
            let σ' :=
              if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
                { σ with objs := sObj :: incObjList idxV objs }
              else σ
            GlobalsPres σ σ' ∧ K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
      | _, _, _ => False) := by
  cases h1 : ws.toBV64? with
  | none => simp [h1] at h
  | some s => cases h2 : wi.toBV64? with
    | none => simp [h1, h2] at h
    | some idxV => cases h3 : we.toBV64? with
      | none => simp [h1, h2, h3] at h
      | some endV =>
        simp only [h1, h2, h3] at h ⊢
        rcases h with ⟨k, hk, ha, hc, hi, hwf, hif⟩
        refine ⟨k, hk, ha, hc, hi, hwf, ?_⟩
        by_cases h3' : op = 3#64
        · rw [ite_eq_left h3'] at hif ⊢
          exact ⟨hif.1, fun r st' h0 h8 hpm hle hc' =>
            ⟨GlobalsPres.of_preservesMeta_cons hpm, hif.2 r st' h0 h8 hpm hle hc'⟩⟩
        · rw [ite_eq_right h3'] at hif ⊢
          refine ⟨?_, hif⟩
          by_cases hinc : op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64
          · rw [ite_eq_left hinc]
            refine ⟨rfl, fun _ o ho _ ho0 => ?_⟩
            by_cases heq : o = σ.objs[k]'hk
            · rw [heq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (incObjList_pres_persist idxV
                (mem_eraseIdx_of_ne σ.objs hk ho heq) ho0)
          · rw [ite_eq_right hinc]; exact GlobalsPres.refl σ

private theorem hStringPrimExtWp_none {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hnone : parts ∉ [["toListImpl"], ["data"], ["ofList"], ["mk"], ["push"], ["compare"],
      ["Pos", "Raw", "get"], ["Pos", "Raw", "get!"], ["get"], ["get!"], ["Internal", "get"],
      ["Pos", "Raw", "get'"], ["get'"], ["decodeChar"],
      ["Pos", "Raw", "next"], ["next"], ["Internal", "next"], ["Pos", "Raw", "next'"],
      ["Pos", "next"], ["Pos", "Raw", "atEnd"], ["atEnd"], ["Internal", "atEnd"],
      ["Pos", "Raw", "isValid"],
      ["Pos", "Raw", "extract"], ["extract"], ["Internal", "extract"],
      ["getUTF8Byte"], ["getUtf8Byte"], ["Internal", "getUTF8Byte"]])
    (h : HStringPrimExtWp parts as K X σ) : False := by
  unfold HStringPrimExtWp at h
  split at h <;> first | exact False.elim h | (exfalso; apply hnone; simp)

private theorem hStringPrimExtWp_globalsPres {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HStringPrimExtWp parts as K X σ) :
    HStringPrimExtWp parts as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  have hOrig := h
  unfold HStringPrimExtWp at h ⊢
  rcases parts with _ | ⟨p1, ps1⟩
  · exact False.elim h
  · rcases ps1 with _ | ⟨p2, ps2⟩
    · by_cases h1 : p1 = "toListImpl" ∨ p1 = "data"
      · rcases h1 with rfl | rfl <;> (
          rcases as with _ | ⟨ws, _ | _⟩ <;> try exact False.elim h
          cases hs : ws.toBV64? with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs] at h ⊢
            rcases h with ⟨so, hm, ha, hc, hwf, hrc, hrem, hk⟩
            refine ⟨so, hm, ha, hc, hwf, hrc, hrem,
              fun res st' rO objs' hpm hle hex hdec => ?_⟩
            refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_append_right rO
              (decObjRel_pres_persist (pfx := []) (fun _ hz => by cases hz) hnd hdec o ho ho0)⟩,
              hk res st' rO objs' hpm hle hex hdec⟩)
      by_cases h2 : p1 = "ofList" ∨ p1 = "mk"
      · rcases h2 with rfl | rfl <;> (
          rcases as with _ | ⟨wcs, _ | _⟩ <;> try exact False.elim h
          cases hcs : wcs.toBV64? with
          | none => simp [hcs] at h
          | some _ =>
            simp only [hcs] at h ⊢
            rcases h with ⟨cps, hl, hwf, hc, hif⟩
            refine ⟨cps, hl, hwf, hc, ?_⟩
            by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
            · rw [ite_eq_left hcap] at hif ⊢; exact hif
            · rw [ite_eq_right hcap] at hif ⊢
              refine ⟨hif.1, fun r st' objs' h0 h8 hpm hle hc' hdec => ?_⟩
              refine ⟨⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _
                (decObjRel_pres_persist (pfx := [])
                  (fun _ hz => by cases hz) hnd hdec o ho ho0)⟩,
                hif.2 r st' objs' h0 h8 hpm hle hc' hdec⟩)
      by_cases h3 : p1 = "push"
      · subst h3
        rcases as with _ | ⟨ws, _ | ⟨wc, _ | _⟩⟩ <;> try exact False.elim h
        cases hs : ws.toBV64? with | none => simp [hs] at h | some s =>
        cases hc : wc.toBits? 32 with | none => simp [hs, hc] at h | some c =>
        simp only [hs, hc] at h ⊢
        rcases h with ⟨k, hk, ha, hcs, hif⟩
        refine ⟨k, hk, ha, hcs, ?_⟩
        by_cases hcap : strMaxCap ≤
            (strPayload (σ.objs[k]'hk) ++ utf8EncodeBytes c.toNat).length
        · rw [ite_eq_left hcap] at hif ⊢; exact hif
        · rw [ite_eq_right hcap] at hif ⊢
          exact ⟨hif.1, fun r st' h0 h8 hpm hle heq hc' =>
            ⟨baSetPres_globalsPres hk hpm, hif.2 r st' h0 h8 hpm hle heq hc'⟩⟩
      by_cases hcmp : p1 = "compare"
      · subst hcmp
        rcases as with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> try exact False.elim h
        cases h1s : w1.toBV64? with | none => simp [h1s] at h | some s1 =>
        cases h2s : w2.toBV64? with | none => simp [h1s, h2s] at h | some s2 =>
        simp only [h1s, h2s] at h ⊢
        by_cases heqs : s1 = s2
        · rw [ite_eq_left heqs] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
        · rw [ite_eq_right heqs] at h ⊢
          rcases h with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hk⟩
          exact ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, GlobalsPres.refl σ, hk⟩
      by_cases h4 : p1 = "get" ∨ p1 = "get!"
      · rcases h4 with rfl | rfl <;> (
          rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
          exact hStringPosOp_globalsPres h)
      by_cases h4b : p1 = "next" ∨ p1 = "atEnd"
      · rcases h4b with rfl | rfl <;> (
          rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
          exact hStringPosOp_globalsPres h)
      by_cases h5 : p1 = "get'" ∨ p1 = "decodeChar"
      · rcases h5 with rfl | rfl <;> (
          rcases as with _ | ⟨ws, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
          exact hStringPosOp_globalsPres h)
      by_cases h5b : p1 = "getUTF8Byte" ∨ p1 = "getUtf8Byte"
      · rcases h5b with rfl | rfl <;> (
          rcases as with _ | ⟨ws, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
          exact hStringPosOp_globalsPres h)
      by_cases h6 : p1 = "extract"
      · subst h6
        rcases as with _ | ⟨ws, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim h
        exact hStringPosOp_globalsPres h
      exact False.elim (hStringPrimExtWp_none (by
        clear h hOrig K X σ; simp [h1, h2, h3, hcmp, h4, h4b, h5, h5b, h6]) hOrig)
    · rcases ps2 with _ | ⟨p3, ps3⟩
      · by_cases hi : p1 = "Internal"
        · subst hi
          by_cases h1 : p2 = "get" ∨ p2 = "next"
          · rcases h1 with rfl | rfl <;> (
              rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
              exact hStringPosOp_globalsPres h)
          by_cases h1b : p2 = "atEnd"
          · subst h1b
            rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
            exact hStringPosOp_globalsPres h
          by_cases h2 : p2 = "extract"
          · subst h2
            rcases as with _ | ⟨ws, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim h
            exact hStringPosOp_globalsPres h
          by_cases h3 : p2 = "getUTF8Byte"
          · subst h3
            rcases as with _ | ⟨ws, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
            exact hStringPosOp_globalsPres h
          exact False.elim (hStringPrimExtWp_none (by
            clear h hOrig K X σ; simp [h1, h1b, h2, h3]) hOrig)
        by_cases hpn : p1 = "Pos" ∧ p2 = "next"
        · rcases hpn with ⟨rfl, rfl⟩
          rcases as with _ | ⟨ws, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
          exact hStringPosOp_globalsPres h
        by_cases hp1 : p1 = "Pos"
        · subst hp1
          have h2 : p2 ≠ "next" := fun he => hpn ⟨rfl, he⟩
          exact False.elim (hStringPrimExtWp_none (by
            clear h hOrig K X σ; simp [h2]) hOrig)
        · exact False.elim (hStringPrimExtWp_none (by
            clear h hOrig K X σ; simp [hi, hp1]) hOrig)
      · rcases ps3 with _ | ⟨_, _⟩
        · by_cases hpr : p1 = "Pos" ∧ p2 = "Raw"
          · rcases hpr with ⟨rfl, rfl⟩
            by_cases h1 : p3 = "get" ∨ p3 = "get!"
            · rcases h1 with rfl | rfl <;> (
                rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
                exact hStringPosOp_globalsPres h)
            by_cases h1b : p3 = "next" ∨ p3 = "atEnd"
            · rcases h1b with rfl | rfl <;> (
                rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
                exact hStringPosOp_globalsPres h)
            by_cases h1c : p3 = "isValid"
            · subst h1c
              rcases as with _ | ⟨ws, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim h
              exact hStringPosOp_globalsPres h
            by_cases h2 : p3 = "get'" ∨ p3 = "next'"
            · rcases h2 with rfl | rfl <;> (
                rcases as with _ | ⟨ws, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim h
                exact hStringPosOp_globalsPres h)
            by_cases h3 : p3 = "extract"
            · subst h3
              rcases as with _ | ⟨ws, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim h
              exact hStringPosOp_globalsPres h
            exact False.elim (hStringPrimExtWp_none (by
              clear h hOrig K X σ
              obtain ⟨ha1, ha2⟩ := not_or.mp h1
              obtain ⟨hb1, hb2⟩ := not_or.mp h1b
              obtain ⟨hc1, hc2⟩ := not_or.mp h2
              simp [ha1, ha2, hb1, hb2, h1c, hc1, hc2, h3]) hOrig)
          by_cases hp1 : p1 = "Pos"
          · subst hp1
            have hp2 : p2 ≠ "Raw" := fun he => hpr ⟨rfl, he⟩
            exact False.elim (hStringPrimExtWp_none (by
              clear h hOrig K X σ; simp [hp2]) hOrig)
          · exact False.elim (hStringPrimExtWp_none (by
              clear h hOrig K X σ; simp [hp1]) hOrig)
        · exact False.elim (hStringPrimExtWp_none (by clear h hOrig K X σ; simp) hOrig)

private theorem hPrim_wp_uint_eq_once {rt : BitVec 64} {name ty op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} {w : Nat}
    (hsp : splitDot name = [ty, op]) (hu : uintWidth? ty = some w) :
    HPrim.wp rt name as K X σ ↔
      (if op = "repr" then
        match as with
        | [wa] =>
          HUintPrimWp rt w "toNat" [wa]
            (fun nw σ1 => match nw.toBV64? with
              | some n => HNatReprFastWp n K X σ1
              | none => False) σ
        | _ => False
      else HUintPrimWp rt w op as K σ) := by
  rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [uintWidth?] at hu; cases hu;
     by_cases hrepr : op = "repr"
     · subst hrepr; simp [HPrim.wp, hsp, uintWidth?]
       try (rcases as with _ | ⟨wa, _ | _⟩ <;> rfl)
     · simp [HPrim.wp, hsp, uintWidth?, hrepr])

private theorem hPrim_uint_case_globalsPres {rt : BitVec 64} {name ty op : String}
    {as : List Word} {K : HPost} {X : HXPost} {σ : HState} {w : Nat}
    (hsp : splitDot name = [ty, op]) (hu : uintWidth? ty = some w)
    (hnot64 : name ≠ "UInt64.repr" ∧ name ≠ "USize.repr")
    (h : HPrim.wp rt name as K X σ) :
    HPrim.wp rt name as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  rw [hPrim_wp_uint_eq_once hsp hu] at h ⊢
  by_cases hrepr : op = "repr"
  · subst hrepr
    rw [ite_eq_left rfl] at h ⊢
    rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
    rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl
    · dsimp only [uintWidth?] at hu; cases hu
      dsimp only [HUintPrimWp, uintPure?] at h ⊢
      cases ha : wa.toBits? 8 with
      | none => simp [ha] at h
      | some av =>
        simp only [ha] at h ⊢
        exact hNatReprFastWp_globalsPres h
    · dsimp only [uintWidth?] at hu; cases hu
      dsimp only [HUintPrimWp, uintPure?] at h ⊢
      cases ha : wa.toBits? 16 with
      | none => simp [ha] at h
      | some av =>
        simp only [ha] at h ⊢
        exact hNatReprFastWp_globalsPres h
    · dsimp only [uintWidth?] at hu; cases hu
      dsimp only [HUintPrimWp, uintPure?] at h ⊢
      cases ha : wa.toBits? 32 with
      | none => simp [ha] at h
      | some av =>
        simp only [ha] at h ⊢
        exact hNatReprFastWp_globalsPres h
    · exfalso
      have : splitDot "UInt64.repr" = ["UInt64", "repr"] := rfl
      rw [← this] at hsp; exact hnot64.1 (splitDot_inj_once hsp)
    · exfalso
      have : splitDot "USize.repr" = ["USize", "repr"] := rfl
      rw [← this] at hsp; exact hnot64.2 (splitDot_inj_once hsp)
  · rw [ite_eq_right hrepr] at h ⊢
    exact hUintPrimWp_globalsPres h

private theorem hPrim_wp_eq_nat {rt : BitVec 64} {name op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hsp : splitDot name = ["Nat", op]) :
    HPrim.wp rt name as K X σ ↔ HNatPrimWp rt op as K X σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_eq_array {rt : BitVec 64} {name op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hsp : splitDot name = ["Array", op]) :
    HPrim.wp rt name as K X σ ↔ HArrayPrimWp op as K X σ ∨ HArrayPrimExtWp op as K X σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_eq_ba {rt : BitVec 64} {name op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hsp : splitDot name = ["ByteArray", op]) :
    HPrim.wp rt name as K X σ ↔
      HByteArrayPrimWp op as K X σ ∨ HByteArrayPrimExtWp op as K X σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_eq_char {rt : BitVec 64} {name op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hsp : splitDot name = ["Char", op]) :
    HPrim.wp rt name as K X σ ↔ HCharPrimWp rt op as K σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_eq_int {rt : BitVec 64} {name op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hsp : splitDot name = ["Int", op]) :
    HPrim.wp rt name as K X σ ↔ HIntPrimWp rt op as K σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_eq_int64 {rt : BitVec 64} {name op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hsp : splitDot name = ["Int64", op]) :
    HPrim.wp rt name as K X σ ↔ HInt64PrimWp rt op as K σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_eq_oob {rt : BitVec 64} {name : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = ["outOfBounds", "_redArg"]) :
    HPrim.wp rt name as K X σ ↔
      (match as with
      | [w] => if w.toBV64?.isSome then X panicOobCode σ else False
      | _ => False) := by
  simp [HPrim.wp, hsp]
  try (rcases as with _ | ⟨w, _ | _⟩ <;> rfl)

private theorem hPrim_wp_eq_str {rt : BitVec 64} {name : String} {rest : List String}
    {as : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = "String" :: rest) :
    HPrim.wp rt name as K X σ ↔
      HStringPrimWp rest as K X σ ∨ HStringPrimExtWp rest as K X σ := by
  simp [HPrim.wp, hsp]

private theorem hPrim_wp_rest2_none {rt : BitVec 64} {name p0 p1 : String}
    {as : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = [p0, p1])
    (_hstr : p0 ≠ "String") (_hnat : p0 ≠ "Nat") (_harr : p0 ≠ "Array") (_hba : p0 ≠ "ByteArray")
    (_hch : p0 ≠ "Char") (_hi : p0 ≠ "Int") (_hi64 : p0 ≠ "Int64")
    (hoob : ¬(p0 = "outOfBounds" ∧ p1 = "_redArg")) (hu : uintWidth? p0 = none)
    (h : HPrim.wp rt name as K X σ) : False := by
  unfold HPrim.wp at h; rw [hsp] at h
  by_cases ho1 : p0 = "outOfBounds"
  · subst ho1; have ho2 : p1 ≠ "_redArg" := fun he => hoob ⟨rfl, he⟩; simp [ho2, hu] at h
  · simp [ho1, hu] at h

private theorem hPrim_rest2_globalsPres {rt : BitVec 64} {name p0 p1 : String}
    {as : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hstr : p0 ≠ "String")
    (hnot : name ≠ "Int.negSucc" ∧ name ≠ "UInt64.repr" ∧
      name ≠ "USize.repr" ∧ name ≠ "Nat.pow")
    (hsp : splitDot name = [p0, p1])
    (h : HPrim.wp rt name as K X σ) :
    HPrim.wp rt name as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  by_cases hnat : p0 = "Nat"
  · subst hnat
    rw [hPrim_wp_eq_nat hsp] at h ⊢
    have hp1 : p1 ≠ "pow" := fun he => by
      subst he
      have : splitDot "Nat.pow" = ["Nat", "pow"] := rfl
      rw [← this] at hsp; exact hnot.2.2.2 (splitDot_inj_once hsp)
    exact hNatPrimWp_globalsPres hp1 h
  by_cases harr : p0 = "Array"
  · subst harr
    rw [hPrim_wp_eq_array hsp] at h ⊢
    exact Or.imp hArrayPrimWp_globalsPres hArrayPrimExtWp_globalsPres h
  by_cases hba : p0 = "ByteArray"
  · subst hba
    rw [hPrim_wp_eq_ba hsp] at h ⊢
    exact Or.imp hByteArrayPrimWp_globalsPres hByteArrayPrimExtWp_globalsPres h
  by_cases hch : p0 = "Char"
  · subst hch
    rw [hPrim_wp_eq_char hsp] at h ⊢
    exact hCharPrimWp_globalsPres h
  by_cases hi : p0 = "Int"
  · subst hi
    rw [hPrim_wp_eq_int hsp] at h ⊢
    have hp1 : p1 ≠ "negSucc" := fun he => by
      subst he
      have : splitDot "Int.negSucc" = ["Int", "negSucc"] := rfl
      rw [← this] at hsp; exact hnot.1 (splitDot_inj_once hsp)
    exact hIntPrimWp_globalsPres hp1 h
  by_cases hi64 : p0 = "Int64"
  · subst hi64
    rw [hPrim_wp_eq_int64 hsp] at h ⊢
    exact hInt64PrimWp_globalsPres h
  by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
  · rcases hoob with ⟨rfl, rfl⟩
    rw [hPrim_wp_eq_oob hsp] at h ⊢
    rcases as with _ | ⟨_, _ | _⟩ <;> try exact False.elim h
    exact h
  cases hu : uintWidth? p0 with
  | none =>
    exact False.elim (hPrim_wp_rest2_none hsp hstr hnat harr hba hch hi hi64 hoob hu h)
  | some _ => exact hPrim_uint_case_globalsPres hsp hu ⟨hnot.2.1, hnot.2.2.1⟩ h

private theorem hPrim_rest3_globalsPres {rt : BitVec 64} {name p0 p1 p2 : String}
    {as : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hstr : p0 ≠ "String") (hsp : splitDot name = [p0, p1, p2])
    (h : HPrim.wp rt name as K X σ) :
    HPrim.wp rt name as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
  · rcases hsys with ⟨rfl, rfl, rfl⟩
    unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
    exact ⟨GlobalsPres.refl σ, h⟩
  · unfold HPrim.wp at h; rw [hsp] at h
    by_cases h1 : p0 = "System"
    · subst h1
      by_cases h2 : p1 = "Platform"
      · subst h2
        have h3 : p2 ≠ "getNumBits" := fun he => hsys ⟨rfl, rfl, he⟩
        simp [h3] at h
      · simp [h2] at h
    · simp [hstr, h1] at h

theorem hPrim_wp_globalsPres {rt : BitVec 64} {name : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hnot : name ≠ "Int.negSucc" ∧ name ≠ "UInt64.repr" ∧
      name ≠ "USize.repr" ∧ name ≠ "Nat.pow")
    (h : HPrim.wp rt name as K X σ) :
    HPrim.wp rt name as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  by_cases hsplit : ∃ rest, splitDot name = "String" :: rest
  · rcases hsplit with ⟨rest, hsp⟩
    rw [hPrim_wp_eq_str hsp] at h ⊢
    exact Or.imp hStringPrimWp_globalsPres hStringPrimExtWp_globalsPres h
  · have hnoStr : ∀ rest, splitDot name ≠ "String" :: rest := fun rest hr => hsplit ⟨rest, hr⟩
    cases hsp : splitDot name with
    | nil =>
      unfold HPrim.wp at h; rw [hsp] at h; cases h
    | cons p0 rest =>
      have hstr : p0 ≠ "String" := fun he => hnoStr rest (by rw [hsp, he])
      rcases rest with _ | ⟨p1, rest2⟩
      · by_cases hg : p0 = "getObjTagNat"
        · subst hg
          unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; dsimp only [Option.bind] at h ⊢
          rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim h
          · cases ha : a.toBV64? with
            | none => simp [ha] at h
            | some x =>
              simp only [ha] at h ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
              · rw [ite_eq_right hsc] at h ⊢
                rcases h with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, GlobalsPres.refl σ, hk⟩
          · cases hb : b.toBV64? with
            | none => simp [hb] at h
            | some x =>
              simp only [hb] at h ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
              · rw [ite_eq_right hsc] at h ⊢
                rcases h with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, GlobalsPres.refl σ, hk⟩
        · unfold HPrim.wp at h; rw [hsp] at h; simp [hstr, hg] at h
      · rcases rest2 with _ | ⟨p2, rest3⟩
        · exact hPrim_rest2_globalsPres hstr hnot hsp h
        · rcases rest3 with _ | ⟨_, _⟩
          · exact hPrim_rest3_globalsPres hstr hsp h
          · unfold HPrim.wp at h; rw [hsp] at h; simp [hstr] at h

end LeanQbe.T.LeanLCNF.Sem
