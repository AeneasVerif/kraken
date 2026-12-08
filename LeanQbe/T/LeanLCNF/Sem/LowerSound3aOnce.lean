module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound0
public import LeanQbe.T.LeanLCNF.Sem.LowerSound1c
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3a
import LeanQbe.T.Logic.MemLemmas
meta import Lean.Elab.Tactic

/-!
# Global Once-Cell & Persistent Object Preservation (`LowerSound3aOnce`)

Proves `GlobalsPres` preservation for:
* Heap address uniqueness (`hstate_mem_nodup_addr`).
* `HDecN` (`emitDec_wp_once`).
* All Phase-1 `HPrim.wp` primitives allowed under `allowBigNat = true` (`hPrim_wp_globalsPres`),
  without modifying any existing `LowerSound2*` or `LowerSound3a*` modules.
-/

set_option autoImplicit false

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

public theorem hstate_mem_nodup_addr {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {m : Mem 64}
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
  have heqOld : oOld = o := eq_of_nodup_map LcnfObj.addr hnd hoOld0 ho (hadOld.trans had')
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

public theorem hDec1Rel_globalsPres {x : BitVec 64} {ty : LcTy} {σ σ' : HState}
    (hrel : HDec1Rel x ty σ σ') : GlobalsPres σ σ' := by
  unfold HDec1Rel at hrel
  split at hrel
  · rw [hrel]; exact GlobalsPres.refl σ
  · split at hrel
    · rw [hrel]; exact GlobalsPres.refl σ
    · rcases hrel with ⟨_, _, _, _, rfl⟩ | ⟨idx, hidx, _, hgt, rfl⟩ | ⟨hpm, _, _, _, _, hdc⟩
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

public theorem hDec1_globalsPres {x : BitVec 64} {ty : LcTy} {chk : Bool}
    {K : HState → Prop} {σ : HState}
    (h : HDecN x ty chk 1 K σ) : HDecN x ty chk 1 (fun σ' => GlobalsPres σ σ' ∧ K σ') σ := by
  rw [HDecN.eq_2] at h ⊢
  refine ⟨h.1, fun σ' hrel => ?_⟩
  rw [HDecN.eq_1]
  exact ⟨hDec1Rel_globalsPres hrel, h.2 σ' hrel⟩

public theorem emitDec_wp_once {lits : List (Nat × Nat)} {Γ : Env} {rs : List Ty}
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

private theorem globalsPres_cons_mem {σ : HState} {st' : RtC0State} {rObj : LcnfObj}
    (hpm : st'.PreservesMeta σ.st) :
    GlobalsPres σ { σ with st := st', objs := rObj :: σ.objs } :=
  ⟨hpm.2.1.symm, fun _ _ ho _ _ => List.mem_cons_of_mem _ ho⟩

private theorem globalsPres_cons_dec {σ : HState} {st' : RtC0State} {rObj : LcnfObj}
    {old : BitVec 64} {objs' : List LcnfObj}
    (hpm : st'.PreservesMeta σ.st) (hdec : DecObjRel old σ.objs objs') :
    GlobalsPres σ { σ with st := st', objs := rObj :: objs' } :=
  ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _
    (decObjRel_pres_persist (pfx := []) (fun _ h => by cases h) hnd hdec o ho ho0)⟩

private theorem globalsPres_append_dec {σ : HState} {st' : RtC0State} {rO objs' : List LcnfObj}
    {old : BitVec 64} (hpm : st'.PreservesMeta σ.st) (hdec : DecObjRel old σ.objs objs') :
    GlobalsPres σ { σ with st := st', objs := rO ++ objs' } :=
  ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_append_right rO
    (decObjRel_pres_persist (pfx := []) (fun _ h => by cases h) hnd hdec o ho ho0)⟩

private theorem globalsPres_dec {σ : HState} {st' : RtC0State} {old : BitVec 64}
    {objs' : List LcnfObj} (hpm : st'.PreservesMeta σ.st) (hdec : DecObjRel old σ.objs objs') :
    GlobalsPres σ { σ with st := st', objs := objs' } :=
  ⟨hpm.2.1.symm, fun hnd o ho _ ho0 =>
    decObjRel_pres_persist (pfx := []) (fun _ h => by cases h) hnd hdec o ho ho0⟩

private theorem globalsPres_cons_dec_incElems {σ : HState} {st' : RtC0State} {rObj : LcnfObj}
    {old : BitVec 64} {elems : List (BitVec 64)} {objs' : List LcnfObj}
    (hpm : st'.PreservesMeta σ.st)
    (hdec : DecObjRel old (incElemsList elems σ.objs) objs') :
    GlobalsPres σ { σ with st := st', objs := rObj :: objs' } :=
  ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _
    (decObjRel_pres_persist (pfx := []) (fun _ h => by cases h)
      (by rw [incElemsList_map_addr]; exact hnd) hdec o
      (incElemsList_pres_persist elems ho ho0) ho0)⟩

private theorem globalsPres_append_dec_incElems {σ : HState} {st' : RtC0State}
    {rO objs' : List LcnfObj} {old : BitVec 64} {elems : List (BitVec 64)}
    (hpm : st'.PreservesMeta σ.st)
    (hdec : DecObjRel old (incElemsList elems σ.objs) objs') :
    GlobalsPres σ { σ with st := st', objs := rO ++ objs' } :=
  ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_append_right rO
    (decObjRel_pres_persist (pfx := []) (fun _ h => by cases h)
      (by rw [incElemsList_map_addr]; exact hnd) hdec o
      (incElemsList_pres_persist elems ho ho0) ho0)⟩

private theorem globalsPres_incObjList (ret : BitVec 64) (σ : HState) :
    GlobalsPres σ { σ with
      objs := if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
        else σ.objs.map (fun y => if y.addr = ret then y.withRc (incRcVal y.rc) else y) } :=
  ⟨rfl, fun _ _ ho _ ho0 => mem_incObjList_ite ret ho ho0⟩

private theorem globalsPres_of_preservesMetaExceptBaEmpty_cons {σ : HState} {st' : RtC0State}
    {newObj : LcnfObj} (hpm : st'.PreservesMetaExceptBaEmpty σ.st) :
    GlobalsPres σ { σ with st := st', objs := newObj :: σ.objs } :=
  ⟨hpm.2.1.symm, fun _ _ ho _ _ => List.mem_cons_of_mem _ ho⟩

private theorem hDec1_natBits_globalsPres {a : BitVec 64} {aVal : Nat}
    {bRaw res : BitVec 64} {K : HState → Prop} {st' : RtC0State}
    {objs' : List LcnfObj} {scrLimbs' : List (BitVec 64)} {σ : HState}
    (hpm : st'.PreservesMeta σ.st)
    (h4 : natBitsPost 13 aVal bRaw res σ.objs objs')
    (hdec : HDecN a .tobject true 1 K
      { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }) :
    HDecN a .tobject true 1
      (fun σ2 => GlobalsPres σ σ2 ∧ K σ2)
      { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' } := by
  unfold natBitsPost at h4
  rw [ite_eq_left rfl] at h4
  refine HDecN_mono (fun σ2 ⟨⟨hg2, ho2⟩, hkVal⟩ => ?_) 1 _ (hDec1_globalsPres hdec)
  refine ⟨⟨hg2.trans hpm.2.1.symm, fun hnd o ho hwf ho0 => ?_⟩, hkVal⟩
  exact ho2 (by rw [h4.1]; exact hnd) o (by rw [h4.1]; exact ho) hwf ho0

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

private theorem hArrayPopBody_globalsPres {σ : HState} {k : Nat} (hk : k < σ.objs.length)
    {st' : RtC0State} {rObj : LcnfObj} {mid1 mid2 objs' : List LcnfObj}
    {fields : List (BitVec 64)}
    (hpm : st'.PreservesMeta σ.st) (hr1 : rObj.rc = 1#32)
    (h1 : (σ.objs[k]'hk).rc = 1#32 → mid1 = σ.objs.eraseIdx k)
    (h2 : (σ.objs[k]'hk).rc ≠ 1#32 →
      mid1 = (incChildrenObjs fields (σ.objs.eraseIdx k)).insertIdx k
        ((σ.objs[k]'hk).withRc (decNonExclRc (σ.objs[k]'hk).rc)))
    (hmid2 : mid2 = rObj :: mid1)
    (hdec : if _ : 0 < (σ.objs[k]'hk).fields.length then
        DecObjRel (σ.objs[k]'hk).fields[(σ.objs[k]'hk).fields.length - 1] mid2 objs'
      else objs' = mid2) :
    GlobalsPres σ { σ with st := st', objs := objs' } := by
  refine ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => ?_⟩
  obtain ⟨hndMid, hpresMid⟩ := arrayMid_pres_and_nodup hk fields h1 h2 hnd
  by_cases hpos : 0 < (σ.objs[k]'hk).fields.length
  · rw [dite_eq_left hpos] at hdec
    have hpfx : ∀ x ∈ [rObj], x.rc ≠ 0#32 := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hr1]; decide
      · cases hx'
    exact decObjRel_pres_persist hpfx hndMid (by simpa [hmid2] using hdec) o
      (hpresMid o ho ho0) ho0
  · rw [dite_eq_right hpos] at hdec
    rw [hdec, hmid2]
    exact List.mem_cons_of_mem _ (hpresMid o ho ho0)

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
      rw [hself]; exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (incChildrenObjs_pres_persist fields
        (mem_eraseIdx_of_ne σ.objs hk ho heq) ho0)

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
      rw [← List.getElem_set_ne (Ne.symm hij) hj']
      exact List.getElem_mem hj'
  · rw [ite_eq_right hrc]
    refine List.mem_cons_of_mem _ ?_
    by_cases hij : j = k
    · subst hij
      let d0 := (σ.objs[j]'hk).withRc (decNonExclRc (σ.objs[j]'hk).rc)
      have hself : d0 = σ.objs[j]'hk := by
        dsimp only [d0]; rw [ho0, decNonExclRc_zero]; exact withRc_self_of_eq ho0
      have hk' : j < (σ.objs.set j d0).length := by simpa using hk
      have hmem : d0 ∈ σ.objs.set j d0 :=
        Eq.subst (motive := fun x => x ∈ σ.objs.set j d0) (List.getElem_set_self hk')
          (List.getElem_mem hk')
      exact Eq.subst (motive := fun x => x ∈ σ.objs.set j d0) hself hmem
    · have hj' : j < (σ.objs.set k ((σ.objs[k]'hk).withRc
          (decNonExclRc (σ.objs[k]'hk).rc))).length := by simpa using hj
      rw [← List.getElem_set_ne (Ne.symm hij) hj']
      exact List.getElem_mem hj'

private theorem hArrayReplicateBody_globalsPres {σ : HState} {n v arr : BitVec 64}
    {st' : RtC0State} {objs' : List LcnfObj} (hpm : st'.PreservesMeta σ.st)
    (hc0 : (n >>> 1).toNat = 0 → DecObjRel v σ.objs objs')
    (hc1 : (n >>> 1).toNat = 1 → objs' = σ.objs)
    (hgt : 1 < (n >>> 1).toNat →
      if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then objs' = σ.objs
      else ∃ o ∈ σ.objs, o.addr = v ∧
        if o.rc = 0#32 ∨ o.rc.toNat + ((n >>> 1).toNat - 1) ≤ 2147483647 then
          objs' = addRcObjList v ((n >>> 1).toNat - 1) σ.objs
        else MarkPersistRel v σ.objs objs') :
    GlobalsPres σ
      { st := st',
        objs := mkArrObj arr 1#32 (n >>> 1).toNat (List.replicate (n >>> 1).toNat v) :: objs',
        scr := σ.scr, scrLimbs := σ.scrLimbs } := by
  refine ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => List.mem_cons_of_mem _ ?_⟩
  rcases Nat.lt_trichotomy ((n >>> 1).toNat) 1 with hlt1 | heq1 | hgt1
  · exact decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd
      (hc0 (by omega)) o ho ho0
  · rw [hc1 heq1]; exact ho
  · have hg := hgt hgt1
    by_cases hsc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hsc] at hg; rw [hg]; exact ho
    · rw [ite_eq_right hsc] at hg
      rcases hg with ⟨_, _, _, hrcif⟩
      split at hrcif
      · rw [hrcif]; exact addRcObjList_pres_persist v _ ho ho0
      · exact markPersistRel_pres_persist hrcif ho ho0

private theorem hStringAppendBody_globalsPres {σ : HState} {s1 r : BitVec 64}
    {o1 rObj1 rObj2 : LcnfObj} {st' : RtC0State} {objs' : List LcnfObj} {Ptail : Prop}
    (hm1 : o1 ∈ σ.objs) (ha1 : o1.addr = s1) (hpm : st'.PreservesMeta σ.st)
    (hin : o1.rc = 1#32 ∧ Ptail →
      r = s1 ∧ st' = σ.st ∧
      objs' = σ.objs.map fun o => if o.addr = s1 then rObj1 else o)
    (hnin : ¬(o1.rc = 1#32 ∧ Ptail) →
      ∃ objs1, DecObjRel s1 σ.objs objs1 ∧ objs' = rObj2 :: objs1) :
    GlobalsPres σ { σ with st := st', objs := objs' } := by
  refine ⟨hpm.2.1.symm, fun hnd o ho _ ho0 => ?_⟩
  by_cases hip : o1.rc = 1#32 ∧ Ptail
  · obtain ⟨_, _, hobjs⟩ := hin hip
    rw [hobjs, List.mem_map]
    refine ⟨o, ho, ?_⟩
    by_cases had : o.addr = s1
    · have hoeq : o = o1 := eq_of_nodup_map LcnfObj.addr hnd ho hm1 (had.trans ha1.symm)
      subst hoeq; rw [ho0] at hip; cases hip.1
    · simp [had]
  · obtain ⟨objs1, hdec, rfl⟩ := hnin hip
    exact List.mem_cons_of_mem _
      (decObjRel_pres_persist (pfx := []) (fun _ hx => by cases hx) hnd hdec o ho ho0)

private theorem hStringPosBody_globalsPres {σ : HState} {k : Nat} (hk : k < σ.objs.length)
    {op idxV : BitVec 64} :
    GlobalsPres σ (if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
      { σ with objs := (σ.objs[k]'hk) :: incObjList idxV (σ.objs.eraseIdx k) } else σ) := by
  by_cases hinc : op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64
  · rw [ite_eq_left hinc]
    refine ⟨rfl, fun _ o ho _ ho0 => ?_⟩
    by_cases heq : o = σ.objs[k]'hk
    · rw [heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (incObjList_pres_persist idxV
        (mem_eraseIdx_of_ne σ.objs hk ho heq) ho0)
  · rw [ite_eq_right hinc]; exact GlobalsPres.refl σ

section GlobalsPresTactic

open Lean Meta Elab Tactic

private theorem ite_post_gp_imp {c : Bool} {F₁ F₂ G₁ G₂ : Word → HState → Prop}
    {r : Word} {σ : HState}
    (hT : c = true → F₁ r σ → F₂ r σ) (hF : c = false → G₁ r σ → G₂ r σ)
    (h : (if c then F₁ else G₁) r σ) : (if c then F₂ else G₂) r σ := by
  cases c
  · rw [ite_eq_right Bool.false_ne_true] at h ⊢; exact hF rfl h
  · rw [ite_eq_left rfl] at h ⊢; exact hT rfl h

private theorem ite_gp_branch {c : Prop} [Decidable c] {t₁ t₂ e₁ e₂ : Prop}
    (ht : c → t₁ → t₂) (he : ¬ c → e₁ → e₂) : ite c t₁ e₁ → ite c t₂ e₂ := by
  intro h; by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact ht hc h
  · rw [ite_eq_right hc] at h ⊢; exact he hc h

private theorem dite_gp_branch {c : Prop} [Decidable c] {t₁ t₂ : c → Prop} {e₁ e₂ : ¬ c → Prop}
    (ht : ∀ hc : c, t₁ hc → t₂ hc) (he : ∀ hnc : ¬ c, e₁ hnc → e₂ hnc) :
    dite c t₁ e₁ → dite c t₂ e₂ := by
  intro h; by_cases hc : c
  · rw [dite_eq_left hc] at h ⊢; exact ht hc h
  · rw [dite_eq_right hc] at h ⊢; exact he hc h

private theorem eq_ndrec_symm_gp_imp {α : Sort _} {a b : α} {p₁ p₂ : Prop}
    (h : b = a) (hp : p₁ → p₂) :
    @Eq.ndrec_symm α a (fun _ => Prop) p₁ b h →
    @Eq.ndrec_symm α a (fun _ => Prop) p₂ b h := by
  subst h; exact hp

private theorem eq_ndrec_gp_imp {α : Sort _} {a b : α} {p₁ p₂ : Prop}
    (h : a = b) (hp : p₁ → p₂) :
    @Eq.ndrec α a (fun _ => Prop) p₁ b h →
    @Eq.ndrec α a (fun _ => Prop) p₂ b h := by
  subst h; exact hp

private theorem dite_true_false {c : Prop} [Decidable c] {t : c → Prop} {e : ¬ c → Prop}
    (ht : ∀ hc : c, t hc → False) (he : ∀ hnc : ¬ c, e hnc → False)
    (h : dite c t e) : False := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem and_gp_imp {P Q₁ Q₂ : Prop}
    (hQ : P → Q₁ → Q₂) : P ∧ Q₁ → P ∧ Q₂ :=
  fun ⟨hp, hq⟩ => ⟨hp, hQ hp hq⟩

private theorem forall_gp_imp {α : Sort _} {P₁ P₂ : α → Prop}
    (h : ∀ x, P₁ x → P₂ x) : (∀ x, P₁ x) → (∀ x, P₂ x) :=
  fun f x => h x (f x)

private meta def gpHasVar (e : Lean.Expr) (k : FVarId) : Bool :=
  (e.find? fun sub => match sub with | .fvar fv => fv == k | _ => false).isSome

private meta def gpIsPostApp (e : Lean.Expr) (k : FVarId) : Bool :=
  e.getAppFn.isFVar && e.getAppFn.fvarId! == k

private meta def gpIsAppliedIte (e : Lean.Expr) : Bool :=
  e.getAppNumArgs > 5 && e.getAppFn.isConstOf ``ite

private meta def gpWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .no })
    (whnfCore e)

private meta def gpIsSparseCases (fn : Lean.Name) : Bool :=
  fn.toString.contains "_sparseCasesOn_"

private meta def gpDiscrOf? (fn : Lean.Name) (args : Array Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let env ← getEnv
  let cand? :=
    if let some (.recInfo rval) := env.find? fn then
      let idx := rval.getMajorIdx
      if h : idx < args.size then some args[idx] else none
    else if fn == ``List.casesOn && args.size >= 4 then some args[2]!
    else if fn == ``Option.casesOn && args.size >= 4 then some args[2]!
    else if fn == ``Bool.casesOn && args.size >= 3 then some args[1]!
    else if fn == ``Sigma.casesOn && args.size >= 4 then some args[3]!
    else if fn == ``Ty.casesOn && args.size >= 3 then some args[1]!
    else if gpIsSparseCases fn && args.size >= 4 then some args[2]!
    else none
  let some d := cand? | return none
  let d' ← gpWhnf (← instantiateMVars d)
  if (← isConstructorApp? d').isSome then
    return none
  return some d'

private meta def gpUnfoldHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  let val' := val.instantiateLevelParams ci.levelParams fn.constLevels!
  return some (val'.betaRev e.getAppRevArgs)

private meta partial def reduceOptMatchStep (e : Lean.Expr) : MetaM Lean.Expr := do
  if (e.isApp && e.getAppFn.isLambda) || e.isLet then
    return ← gpWhnf e
  let fn := e.getAppFn
  let some nm := fn.constName? | return e
  if nm == ``Option.casesOn || nm == ``Option.rec ||
      nm == ``List.casesOn || nm == ``List.rec then
    return ← gpWhnf e
  if nm == ``Option.bind && e.getAppNumArgs >= 4 then
    let optArg ← gpWhnf (e.getArg! 2)
    if optArg.isAppOf ``Option.none || optArg.isAppOf ``Option.some then
      if let some u ← gpUnfoldHead? e then
        return ← gpWhnf u
  if nm.toString.contains ".match_" || nm.toString.contains "_sparseCasesOn_" then
    let hasCtor ← e.getAppArgs.anyM fun a => do
      let a' ← gpWhnf a
      return a'.isAppOf ``Option.none || a'.isAppOf ``Option.some ||
        a'.isAppOf ``List.nil || a'.isAppOf ``List.cons ||
        a'.isAppOf ``Bool.true || a'.isAppOf ``Bool.false
    if hasCtor then
      if let some u ← gpUnfoldHead? e then
        return ← gpWhnf u
  return e

private meta partial def reduceOptMatchExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:16] do
    let next ← Meta.transform cur (post := fun sub => do
      return .done (← reduceOptMatchStep sub))
    if next == cur then
      return cur
    cur := next
  return cur

private meta def gpReduceOptTactic (loc : Option Lean.Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let reduceHyp (fvarId : FVarId) (gCur : MVarId) : MetaM MVarId :=
    gCur.withContext do
      let ld ← fvarId.getDecl
      let ty ← instantiateMVars ld.type
      let ty' ← reduceOptMatchExpr ty
      if ty' == ty then return gCur
      else
        let g1 ← gCur.assert ld.userName ty' (mkFVar fvarId)
        let (_, g2) ← g1.intro1P
        g2.tryClear fvarId
  let mut gCur := g
  let mut doGoal := true
  if let some locStx := loc then
    let expanded := expandLocation locStx
    match expanded with
    | .targets hyps type =>
      doGoal := type
      let hypIds ← gCur.withContext do
        hyps.filterMapM fun h => return (← getLCtx).findFromUserName? h.getId |>.map (·.fvarId)
      for fvarId in hypIds do
        gCur ← reduceHyp fvarId gCur
    | .wildcard =>
      let fvarIds ← gCur.withContext do
        let mut out := #[]
        for ld in ← getLCtx do
          if !ld.isImplementationDetail then
            out := out.push ld.fvarId
        return out
      for fvarId in fvarIds do
        gCur ← reduceHyp fvarId gCur
  if doGoal then
    gCur ← gCur.withContext do
      let tgt ← instantiateMVars (← gCur.getType)
      let tgt' ← reduceOptMatchExpr tgt
      if tgt' != tgt then gCur.replaceTargetDefEq tgt' else pure gCur
  replaceMainGoal [gCur]

private meta def gpResolveLemma? (fn : Lean.Name) : MetaM (Option Lean.Name) := do
  let env ← getEnv
  let raw := match fn with
    | .str p s =>
      let cap := match s.toList with
        | [] => s
        | c :: cs => String.ofList (c.toLower :: cs)
      Lean.Name.mkStr p (cap ++ "_globalsPres")
    | _ => fn.appendAfter "_globalsPres"
  let priv := mkPrivateName env raw
  if env.contains priv then return some priv
  if env.contains raw then return some raw
  return none

private meta def assignOrRefl (g : MVarId) : MetaM Bool :=
  g.withContext do
    if ← g.isAssigned then return true
    let tgt ← instantiateMVars (← g.getType)
    if !(← Meta.isProp tgt) then return false
    for ld in ← getLCtx do
      if !ld.isImplementationDetail then
        let s ← saveState
        if ← isDefEq ld.type tgt then
          g.assign ld.toExpr
          return true
        restoreState s
    if tgt.isEq then
      let s ← saveState
      if ← isDefEq tgt.appFn!.appArg! tgt.appArg! then
        g.assign (← mkEqRefl tgt.appArg!)
        return true
      restoreState s
    return false

private meta def tryApplyDebug (lem : Lean.Name) (g : MVarId)
    (extra : MVarId → TermElabM Bool := fun sub => assignOrRefl sub) :
    TermElabM (Except String Unit) := do
  let s ← saveState
  try
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
    for sub in gs.reverse do
      if !(← sub.isAssigned) then
        let isP ← sub.withContext (Meta.isProp (← instantiateMVars (← sub.getType)))
        if isP then
          if !(← extra sub) then
            let msg := s!"{lem}: unclosed subgoal {← ppExpr (← instantiateMVars (← sub.getType))}"
            restoreState s
            return .error msg
    for sub in gs do
      if !(← sub.isAssigned) then
        let st ← ppExpr (← instantiateMVars (← sub.getType))
        let msg := s!"{lem}: uninstantiated implicit {st}"
        restoreState s
        return .error msg
    return .ok ()
  catch e =>
    let msg := s!"{lem}: apply err {← e.toMessageData.toString}"
    restoreState s
    return .error msg

private meta def tryApplyClose (lem : Lean.Name) (g : MVarId)
    (extra : MVarId → TermElabM Bool := fun sub => assignOrRefl sub) : TermElabM Bool := do
  match ← tryApplyDebug lem g extra with
  | .ok () => return true
  | .error _ => return false

private meta def solveSubExtra (sub : MVarId) : TermElabM Bool := do
  if ← assignOrRefl sub then return true
  sub.withContext do
    let tgt ← instantiateMVars (← sub.getType)
    for ld in ← getLCtx do
      if !ld.isImplementationDetail then
        for lem in [``natArithPost_sub, ``natBitsPost_sub] do
          let s ← saveState
          try
            let prf ← mkAppM lem #[ld.toExpr]
            if ← isDefEq (← inferType prf) tgt then
              sub.assign prf
              return true
          catch _ => pure ()
          restoreState s
    if tgt.isEq then
      for ld in ← getLCtx do
        if !ld.isImplementationDetail then
          let ldTy ← instantiateMVars ld.type
          if ldTy.isEq then
            let s ← saveState
            try
              let rem ← Lean.Elab.Tactic.run sub do
                let stx := mkIdent ld.userName
                evalTactic (← `(tactic| try rw [$stx:ident]; simp [mkArrObj]))
              if rem.isEmpty then return true
            catch _ => pure ()
            restoreState s
    return false

private meta def solveLeafGlobalsPres (g : MVarId) : TermElabM (Except String Unit) := do
  let mut errs : Array String := #[]
  for lem in [
    ``GlobalsPres.refl,
    ``globalsPres_incObjList,
    ``hStringPosBody_globalsPres,
    ``GlobalsPres.of_preservesMeta_cons,
    ``globalsPres_of_preservesMetaExceptBaEmpty_cons,
    ``globalsPres_cons_mem,
    ``GlobalsPres.of_preservesMeta_sub,
    ``globalsPres_dec,
    ``globalsPres_cons_dec,
    ``globalsPres_append_dec,
    ``globalsPres_cons_dec_incElems,
    ``globalsPres_append_dec_incElems,
    ``baSetPres_globalsPres,
    ``hArrayReplicateBody_globalsPres,
    ``hStringAppendBody_globalsPres,
    ``hArrayPushSwapBody_globalsPres,
    ``hArraySetBody_globalsPres,
    ``hArrayPopBody_globalsPres
  ] do
    match ← tryApplyDebug lem g solveSubExtra with
    | .ok () => return .ok ()
    | .error msg =>
      if !msg.contains "apply err" then errs := errs.push msg
  return .error (String.intercalate " | " errs.toList)

private meta partial def solveGlobalsPresGoal (kFVar : FVarId) (topWp : Lean.Name)
    (depth : Nat) (g : MVarId) : TermElabM Unit := do
  if depth > 96 then
    throwTacticEx `gp_globals_pres g m!"depth exceeded at:\n{← g.getType}"
  let recLoop := solveGlobalsPresGoal kFVar topWp (depth + 1)
  try
    if ← g.withContext (do g.contradiction {}; return true) then return
  catch _ => pure ()
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    match tgt with
    | .forallE _ dom body _ =>
      if body.hasLooseBVars then
        let (_, g') ← g.intro1
        recLoop g'
      else
        let lhs ← gpWhnf dom
        let rhs ← gpWhnf body
        let tgtNorm := Lean.mkForall `_ .default lhs rhs
        let g ← if tgtNorm == tgt then pure g else g.replaceTargetDefEq tgtNorm
        if lhs.isConstOf ``False then
          let (hv, g') ← g.intro1
          g'.withContext do
            g'.assign (← mkAppOptM ``False.elim #[some rhs, some (mkFVar hv)])
          return
        if !gpHasVar lhs kFVar && !gpHasVar rhs kFVar then
          if lhs == rhs || (← withReducible (isDefEq lhs rhs)) then
            let (hv, g') ← g.intro1
            g'.assign (mkFVar hv)
            return
        if gpIsPostApp lhs kFVar && rhs.isAppOfArity ``And 2 then
          let rhsTail := rhs.appArg!
          if ← withReducible (isDefEq lhs rhsTail) then
            let (hk, g') ← g.intro1
            let [gpGoal, kGoal] ← withReducible (g'.apply (mkConst ``And.intro))
              | throwTacticEx `gp_globals_pres g m!"unexpected And.intro subgoals"
            kGoal.assign (mkFVar hk)
            match ← solveLeafGlobalsPres gpGoal with
            | .ok () => return
            | .error msg =>
              let hyps ← gpGoal.withContext do
                let arr := (← getLCtx).decls.toArray.filterMap id
                let mut out := m!""
                for i in [:min arr.size 6] do
                  let ld := arr[arr.size - 1 - i]!
                  if !ld.isImplementationDetail then
                    out := m!"{out} | {← instantiateMVars ld.type}"
                return out
              throwTacticEx `gp_globals_pres gpGoal
                m!"leaf failed ({msg}):\n{← gpGoal.getType}\nREV_HYPS:{hyps}"
        if lhs.isAppOf ``HDecN && rhs.isAppOf ``HDecN then
          let sDec ← saveState
          let (hdec, g') ← g.intro1
          let ok ← g'.withContext do
            if ← tryApplyClose ``hDec1_globalsPres g' then return true
            if ← tryApplyClose ``hDec1_natBits_globalsPres g' solveSubExtra then return true
            for ld in ← getLCtx do
              if !ld.isImplementationDetail then
                for ld2 in ← getLCtx do
                  if !ld2.isImplementationDetail then
                    let sTry ← saveState
                    try
                      let prf ← mkAppM ``hDec1_natBits_globalsPres
                        #[ld.toExpr, ld2.toExpr, mkFVar hdec]
                      if ← isDefEq (← inferType prf) (← instantiateMVars (← g'.getType)) then
                        g'.assign prf
                        return true
                    catch _ => pure ()
                    restoreState sTry
            return false
          if ok then return
          restoreState sDec
        if lhs.isAppOfArity ``And 2 && rhs.isAppOfArity ``And 2 then
          let l1 := lhs.appFn!.appArg!
          let r1 := rhs.appFn!.appArg!
          if !gpHasVar l1 kFVar && !gpHasVar r1 kFVar &&
              (l1 == r1 || (← withReducible (isDefEq l1 r1))) then
            let [gR] ← withReducible (g.apply (mkConst ``and_gp_imp))
              | throwTacticEx `gp_globals_pres g m!"unexpected and_gp_imp subgoals"
            let (_, gR') ← gR.intro1
            recLoop gR'
            return
          let gs ← withReducible (g.apply (mkConst ``And.imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Or 2 && rhs.isAppOfArity ``Or 2 then
          let gs ← withReducible (g.apply (mkConst ``Or.imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Exists 2 && rhs.isAppOfArity ``Exists 2 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Exists.imp))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
          let gs ← withReducible (g.apply (mkConst ``ite_gp_branch))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5 then
          let gs ← withReducible (g.apply (mkConst ``dite_gp_branch))
          gs.forM fun g' => do
            let (hcFv, g'') ← g'.intro1
            let gNext ← g''.withContext do
              let hTy ← instantiateMVars (← inferType (mkFVar hcFv))
              if hTy.isEq && (hTy.appFn!.appArg!.isFVar || hTy.appArg!.isFVar) then
                try
                  let symmFlag := hTy.appArg!.isFVar && !hTy.appFn!.appArg!.isFVar
                  let (_, gsSub) ← Lean.Meta.substCore g'' hcFv (symm := symmFlag)
                  pure gsSub
                catch _ => pure g''
              else pure g''
            recLoop gNext
          return
        if gpIsAppliedIte lhs && gpIsAppliedIte rhs then
          let gs ← withReducible (g.apply (mkConst ``ite_post_gp_imp))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isAppOfArity ``Eq.ndrec_symm 6 && rhs.isAppOfArity ``Eq.ndrec_symm 6 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``eq_ndrec_symm_gp_imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Eq.ndrec 6 && rhs.isAppOfArity ``Eq.ndrec 6 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``eq_ndrec_gp_imp))
          gs.forM recLoop
          return
        if lhs.isForall && rhs.isForall then
          if ← withReducible (isDefEq lhs.bindingDomain! rhs.bindingDomain!) then
            let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``forall_gp_imp))
            gs.forM fun g' => do
              let (_, g'') ← g'.intro1
              recLoop g''
            return
        if let (some fnL, some fnR) := (lhs.getAppFn.constName?, rhs.getAppFn.constName?) then
          if fnL == fnR then
            if let some d' ← gpDiscrOf? fnL lhs.getAppArgs then
              let (fv, gCur) ← if d'.isFVar then pure (d'.fvarId!, g)
                else do
                  let (newFvs, gNext) ← g.generalize #[{ expr := d' }]
                  pure (newFvs[0]!, gNext)
              let subGs ← gCur.cases fv
              for sg in subGs do
                recLoop sg.mvarId
              return
            if fnL != topWp && lhs.getAppArgs.any (fun a => a == mkFVar kFVar) then
              if let some gpName ← gpResolveLemma? fnL then
                let sApp ← saveState
                try
                  let (hv, g') ← g.intro1
                  let gs ← g'.withContext (withReducible (g'.apply (mkConst gpName)))
                  for sub in gs.reverse do
                    if !(← sub.isAssigned) then
                      sub.withContext do
                        if ← withReducible
                            (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
                          sub.assign (mkFVar hv)
                  let rem ← gs.filterM (fun sub => return !(← sub.isAssigned))
                  let mut left : List MVarId := []
                  for r in rem do
                    if !(← assignOrRefl r) then
                      let sDec ← saveState
                      try
                        let rs ← Lean.Elab.Tactic.run r (evalTactic (← `(tactic| decide)))
                        if !rs.isEmpty then left := left ++ rs
                      catch _ =>
                        restoreState sDec
                        left := left ++ [r]
                  if left.isEmpty then return
                  left.forM recLoop
                  return
                catch _ => pure ()
                restoreState sApp
            if let (some lhs', some rhs') :=
                (← gpUnfoldHead? lhs, ← gpUnfoldHead? rhs) then
              let gUnf ← g.replaceTargetDefEq (Lean.mkForall `_ .default lhs' rhs')
              solveGlobalsPresGoal kFVar .anonymous (depth + 1) gUnf
              return
        throwTacticEx `gp_globals_pres g m!"unhandled GlobalsPres goal:\n{lhs}\n⊢\n{rhs}"
    | _ =>
      throwTacticEx `gp_globals_pres g m!"expected implication target, got:\n{tgt}"

private meta def gpGlobalsPresTactic : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let kFVar ← lctx.findFromUserName? `K |>.map (·.fvarId) |>.getDM
      (throwError "gp_globals_pres: missing K")
    let h ← lctx.findFromUserName? `h |>.map (·.fvarId) |>.getDM
      (throwError "gp_globals_pres: missing h")
    let (_, gRev) ← g.revert #[h]
    let tgt ← gRev.getType
    let lhs := tgt.bindingDomain!
    let topWp := lhs.getAppFn.constName?.getD .anonymous
    solveGlobalsPresGoal kFVar topWp 0 gRev

end GlobalsPresTactic

local elab "gp_reduce_opt_match" loc:(Lean.Parser.Tactic.location)? : tactic =>
  gpReduceOptTactic loc

local elab "gp_globals_pres" : tactic =>
  gpGlobalsPresTactic

private theorem hNatBitsSlowWp_globalsPres {rt : BitVec 64} {op : Nat} {a b : BitVec 64}
    {resW : Nat} {K : HPost} {σ : HState} (h : HNatBitsSlowWp rt op a b resW K σ) :
    HNatBitsSlowWp rt op a b resW (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hNatArithSlowWp_globalsPres {rt : BitVec 64} {op : Nat} {a b : BitVec 64}
    {resW : Nat} {K : HPost} {σ : HState} (h : HNatArithSlowWp rt op a b resW K σ) :
    HNatArithSlowWp rt op a b resW (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hNatReprFastWp_globalsPres {n : BitVec 64} {K : HPost} {X : HXPost} {σ : HState}
    (h : HNatReprFastWp n K X σ) :
    HNatReprFastWp n (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hUintOfNatWp_globalsPres {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K : HPost} {σ : HState} (h : HUintOfNatWp rt w wa decAfter K σ) :
    HUintOfNatWp rt w wa decAfter (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hNatPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hnotPow : op ≠ "pow")
    (h : HNatPrimWp rt op as K X σ) :
    HNatPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hUintPrimWp_globalsPres {rt : BitVec 64} {w : Nat} {op : String}
    {as : List Word} {K : HPost} {σ : HState} (h : HUintPrimWp rt w op as K σ) :
    HUintPrimWp rt w op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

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
  · subst h1; rcases h with ⟨aVal, ha, hok, hk⟩
    exact ⟨aVal, ha, hok, by with_reducible exact forall5_globals_sub (f := 0) hk⟩
  by_cases h3 : code = 3
  · subst h3; rcases h with ⟨z, hz, hok, hk⟩
    exact ⟨z, hz, hok, by with_reducible exact forall5_globals_sub (f := 0) hk⟩
  by_cases h9 : code = 9
  · subst h9; rcases h with ⟨z, hz, hok, hk⟩
    exact ⟨z, hz, hok, by with_reducible exact forall5_globals_sub (f := 0) hk⟩
  by_cases h13 : code = 13
  · subst h13; rcases h with ⟨hc, hk⟩
    exact ⟨hc, by with_reducible exact forall5_globals_sub (f := 0) hk⟩
  by_cases h16 : code = 16
  · subst h16; rcases h with ⟨z, hz, hk⟩; exact ⟨z, hz, GlobalsPres.refl σ, hk⟩
  delta HIntConvWp.match_1 at h
  exfalso; revert h
  repeat first
    | exact False.elim
    | (refine dite_true_false
        (fun hc _ => by
          first
            | exact h1 hc | exact hnot2 hc | exact h3 hc
            | exact h9 hc | exact h13 hc | exact h16 hc)
        (fun _ => ?_))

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

private theorem hIntMulDivWp_globalsPres {rt : BitVec 64} {code : Nat}
    {a b : BitVec 64} {resW : Nat} {K : HPost} {σ : HState}
    (h : HIntMulDivWp rt code a b resW K σ) :
    HIntMulDivWp rt code a b resW (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hIntPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (hnot : op ≠ "negSucc")
    (h : HIntPrimWp rt op as K σ) :
    HIntPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hCharPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (h : HCharPrimWp rt op as K σ) :
    HCharPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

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
      delta HInt64PrimWp.match_1 at h ⊢
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
      try repeat rw [dite_eq_right (by decide)] at h ⊢
      rw [dite_eq_left rfl] at h ⊢
      cases hwa : wa.toBits? 64 with
      | none => rw [hwa] at h; gp_reduce_opt_match at h; cases h
      | some a =>
        rw [hwa] at h
        cases hwb : wb.toBits? 64 with
        | none => rw [hwb] at h; gp_reduce_opt_match at h; cases h
        | some b => rw [hwb] at h; gp_reduce_opt_match at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩)
  by_cases h5 : op = "toInt"
  · subst h5
    rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
    delta HInt64PrimWp.match_1 at h ⊢
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
    try repeat rw [dite_eq_right (by decide)] at h ⊢
    rw [dite_eq_left rfl] at h ⊢
    match hopt : wa.toBits? 64 with
    | none => rw [hopt] at h; gp_reduce_opt_match at h; cases h
    | some x =>
      rw [hopt] at h; gp_reduce_opt_match at h ⊢
      with_reducible refine ite_gp_branch (fun _ hk => ⟨?_, hk⟩) (fun _ hk => ?_) h
      · exact GlobalsPres.refl σ
      · exact hIntConvWp_globalsPres (by decide) hk
  by_cases h6 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
      op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
  · rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hUintPrimWp_globalsPres h
  rcases not_or.mp h2 with ⟨h2a, h2bc⟩; rcases not_or.mp h2bc with ⟨h2b, h2c⟩
  rcases not_or.mp h6 with ⟨h6a, h6r1⟩; rcases not_or.mp h6r1 with ⟨h6b, h6r2⟩
  rcases not_or.mp h6r2 with ⟨h6c, h6r3⟩; rcases not_or.mp h6r3 with ⟨h6d, h6r4⟩
  rcases not_or.mp h6r4 with ⟨h6e, h6r5⟩; rcases not_or.mp h6r5 with ⟨h6f, h6r6⟩
  rcases not_or.mp h6r6 with ⟨h6g, h6h⟩
  delta HInt64PrimWp.match_1 at h
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
  repeat rw [dite_eq_right (by first
    | exact h1 | exact h2a | exact h2b | exact h2c | exact h5
    | exact h6a | exact h6b | exact h6c | exact h6d | exact h6e | exact h6f
    | exact h6g | exact h6h)] at h
  exact False.elim h

private theorem hArraySetWp_globalsPres {arr idx v : BitVec 64} {K : HPost} {σ : HState}
    (h : HArraySetWp arr idx v K σ) :
    HArraySetWp arr idx v (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hArrayUsetWp_globalsPres {arr idx v : BitVec 64} {K : HPost} {σ : HState}
    (h : HArrayUsetWp arr idx v K σ) :
    HArrayUsetWp arr idx v (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hArrayPrimWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HArrayPrimWp op as K X σ) :
    HArrayPrimWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hArrayPrimExtWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HArrayPrimExtWp op as K X σ) :
    HArrayPrimExtWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hByteArrayPrimWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HByteArrayPrimWp op as K X σ) :
    HByteArrayPrimWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hByteArrayPrimExtWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HByteArrayPrimExtWp op as K X σ) :
    HByteArrayPrimExtWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStringAppendWp_globalsPres {s1 s2 : BitVec 64} {K : HPost} {X : HXPost}
    {σ : HState} (h : HStringAppendWp s1 s2 K X σ) :
    HStringAppendWp s1 s2 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStringPrimWp_globalsPres {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HStringPrimWp parts as K X σ) :
    HStringPrimWp parts as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStringPosOp_globalsPres {op : BitVec 64} {rw : Nat} {ws wi we : Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hwp : match ws.toBV64?, wi.toBV64?, we.toBV64? with
      | some s, some idxV, some endV =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          let objs := σ.objs.eraseIdx k
          sObj.addr = s ∧ StrCanon sObj ∧
          (∀ o ∈ objs, o.Wf) ∧
          let bs := strPayload sObj
          if op = 3#64 then
            let range := strPosExtractRange bs idxV endV
            let b := range.1
            let e := range.2
            let sub := if b < e then (bs.take e).drop b else []
            let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
            canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
              st'.rem ≤ σ.st.rem →
              let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
              StrCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
          else if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
            let nextK (newLimbs : List (BitVec 64)) : Prop :=
              if 33554429 < newLimbs.length then X panicCapCode σ
              else
                canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
                ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                  st'.rem ≤ σ.st.rem →
                  let rObj := mkMpzObj r 1#32 newLimbs
                  MpzCanon rObj →
                  K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
            if (idxV &&& 1#64) = 0#64 then
              ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
                nextK (mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
            else
              nextK [0x8000000000000000#64]
          else
            K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ
      | _, _, _ => False) :
    match ws.toBV64?, wi.toBV64?, we.toBV64? with
    | some s, some idxV, some endV =>
      ∃ (k : Nat) (hk : k < σ.objs.length),
        let sObj := σ.objs[k]'hk
        let objs := σ.objs.eraseIdx k
        sObj.addr = s ∧ StrCanon sObj ∧
        (∀ o ∈ objs, o.Wf) ∧
        let bs := strPayload sObj
        if op = 3#64 then
          let range := strPosExtractRange bs idxV endV
          let b := range.1
          let e := range.2
          let sub := if b < e then (bs.take e).drop b else []
          let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
          canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
          ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
            st'.rem ≤ σ.st.rem →
            let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
            StrCanon rObj →
            GlobalsPres σ { σ with st := st', objs := rObj :: σ.objs } ∧
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
        else if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
          let nextK (newLimbs : List (BitVec 64)) : Prop :=
            if 33554429 < newLimbs.length then X panicCapCode σ
            else
              canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
              ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                st'.rem ≤ σ.st.rem →
                let rObj := mkMpzObj r 1#32 newLimbs
                MpzCanon rObj →
                GlobalsPres σ { σ with st := st', objs := rObj :: σ.objs } ∧
                  K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
          if (idxV &&& 1#64) = 0#64 then
            ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
              nextK (mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
          else
            nextK [0x8000000000000000#64]
        else
          GlobalsPres σ σ ∧ K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ
    | _, _, _ => False := by
  cases hws : ws.toBV64? with
  | none => rw [hws] at hwp; gp_reduce_opt_match at hwp; cases hwp
  | some _ =>
    rw [hws] at hwp
    cases hwi : wi.toBV64? with
    | none => rw [hwi] at hwp; gp_reduce_opt_match at hwp; cases hwp
    | some idxV =>
      rw [hwi] at hwp
      cases hwe : we.toBV64? with
      | none => rw [hwe] at hwp; gp_reduce_opt_match at hwp; cases hwp
      | some _ =>
        rw [hwe] at hwp; gp_reduce_opt_match at hwp ⊢
        rcases hwp with ⟨k, hk, h1, h2, h3, hbody⟩
        refine ⟨k, hk, h1, h2, h3, ?_⟩
        try dsimp only at hbody ⊢
        by_cases hop3 : op = 3#64
        · rw [ite_eq_left hop3] at hbody ⊢
          exact ⟨hbody.1, fun r st' hr0 hr8 hpm hrem hcan =>
            ⟨globalsPres_cons_mem hpm, hbody.2 r st' hr0 hr8 hpm hrem hcan⟩⟩
        · rw [ite_eq_right hop3] at hbody ⊢
          by_cases hop1 : op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64)
          · rw [ite_eq_left hop1] at hbody ⊢
            have hnext : ∀ newLimbs : List (BitVec 64),
                (if 33554429 < newLimbs.length then X panicCapCode σ
                 else canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
                   ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                     st'.rem ≤ σ.st.rem →
                     let rObj := mkMpzObj r 1#32 newLimbs
                     MpzCanon rObj →
                     K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }) →
                (if 33554429 < newLimbs.length then X panicCapCode σ
                 else canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
                   ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                     st'.rem ≤ σ.st.rem →
                     let rObj := mkMpzObj r 1#32 newLimbs
                     MpzCanon rObj →
                     GlobalsPres σ { σ with st := st', objs := rObj :: σ.objs } ∧
                       K ⟨.bits rw, r.setWidth rw⟩
                         { σ with st := st', objs := rObj :: σ.objs }) := by
              intro newLimbs hb
              by_cases hbig : 33554429 < newLimbs.length
              · rw [ite_eq_left hbig] at hb ⊢; exact hb
              · rw [ite_eq_right hbig] at hb ⊢
                exact ⟨hb.1, fun r st' hr0 hr8 hpm hrem hcan =>
                  ⟨globalsPres_cons_mem hpm, hb.2 r st' hr0 hr8 hpm hrem hcan⟩⟩
            by_cases hev : (idxV &&& 1#64) = 0#64
            · rw [ite_eq_left hev] at hbody ⊢
              rcases hbody with ⟨iObj, hi1, hi2, hi3, hi4⟩
              exact ⟨iObj, hi1, hi2, hi3, hnext _ hi4⟩
            · rw [ite_eq_right hev] at hbody ⊢
              exact ⟨hbody.1, fun r st' hr0 hr8 hpm hrem hcan =>
                ⟨globalsPres_cons_mem hpm, hbody.2 r st' hr0 hr8 hpm hrem hcan⟩⟩
          · rw [ite_eq_right hop1] at hbody ⊢
            exact ⟨GlobalsPres.refl σ, hbody⟩

private theorem hStringPrimExtWp_globalsPres {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HStringPrimExtWp parts as K X σ) :
    HStringPrimExtWp parts as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  by_cases h1 : parts = ["toListImpl"] ∨ parts = ["data"]
  · rcases h1 with rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | _⟩ <;> try exact False.elim h
      delta HStringPrimExtWp at h ⊢
      dsimp only at h ⊢
      delta HStringPrimExtWp.match_3 at h ⊢
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
      try repeat rw [dite_eq_right (by decide)] at h ⊢
      rw [dite_eq_left rfl] at h ⊢
      cases hw0 : w0.toBV64? with
      | none => rw [hw0] at h; gp_reduce_opt_match at h; cases h
      | some _ =>
        rw [hw0] at h; gp_reduce_opt_match at h ⊢
        rcases h with ⟨sObj, hso, hsa, hsc, hwf, hrc, hmem, hk⟩
        exact ⟨sObj, hso, hsa, hsc, hwf, hrc, hmem,
          fun res st' resObjs objs' h1 h2 h3 h4 =>
            ⟨globalsPres_append_dec h1 h4, hk res st' resObjs objs' h1 h2 h3 h4⟩⟩)
  by_cases h2 : parts = ["ofList"] ∨ parts = ["mk"]
  · rcases h2 with rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | _⟩ <;> try exact False.elim h
      delta HStringPrimExtWp at h ⊢
      dsimp only at h ⊢
      delta HStringPrimExtWp.match_3 at h ⊢
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
      try repeat rw [dite_eq_right (by decide)] at h ⊢
      rw [dite_eq_left rfl] at h ⊢
      cases hw0 : w0.toBV64? with
      | none => rw [hw0] at h; gp_reduce_opt_match at h; cases h
      | some _ =>
        rw [hw0] at h; gp_reduce_opt_match at h ⊢
        rcases h with ⟨cps, hl, hwf, hrc, hrest⟩
        refine ⟨cps, hl, hwf, hrc, ?_⟩
        try dsimp only at hrest ⊢
        by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
        · rw [ite_eq_left hcap] at hrest ⊢; exact hrest
        · rw [ite_eq_right hcap] at hrest ⊢
          exact ⟨hrest.1, fun r st' objs' h1 h2 h3 h4 h5 h6 =>
            ⟨globalsPres_cons_dec h3 h6, hrest.2 r st' objs' h1 h2 h3 h4 h5 h6⟩⟩)
  by_cases h3 : parts = ["push"]
  · subst h3
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
    delta HStringPrimExtWp at h ⊢
    dsimp only at h ⊢
    delta HStringPrimExtWp.match_3 at h ⊢
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
    try repeat rw [dite_eq_right (by decide)] at h ⊢
    rw [dite_eq_left rfl] at h ⊢
    cases hw0 : w0.toBV64? with
    | none => rw [hw0] at h; gp_reduce_opt_match at h; cases h
    | some _ =>
      rw [hw0] at h
      cases hw1 : w1.toBits? 32 with
      | none => rw [hw1] at h; gp_reduce_opt_match at h; cases h
      | some c =>
        rw [hw1] at h; gp_reduce_opt_match at h ⊢
        rcases h with ⟨k, hk, ha, hc, hrest⟩
        refine ⟨k, hk, ha, hc, ?_⟩
        try dsimp only at hrest ⊢
        by_cases hcap :
            strMaxCap ≤ (strPayload σ.objs[k] ++ utf8EncodeBytes c.toNat).length
        · rw [ite_eq_left hcap] at hrest ⊢; exact hrest
        · rw [ite_eq_right hcap] at hrest ⊢
          exact ⟨hrest.1, fun r st' h1 h2 h3 h4 h5 h6 =>
            ⟨baSetPres_globalsPres hk h3, hrest.2 r st' h1 h2 h3 h4 h5 h6⟩⟩
  by_cases h4 : parts = ["compare"]
  · subst h4
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
    delta HStringPrimExtWp at h ⊢
    dsimp only at h ⊢
    delta HStringPrimExtWp.match_3 at h ⊢
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
    try repeat rw [dite_eq_right (by decide)] at h ⊢
    rw [dite_eq_left rfl] at h ⊢
    cases hw0 : w0.toBV64? with
    | none => rw [hw0] at h; gp_reduce_opt_match at h; cases h
    | some bv0 =>
      rw [hw0] at h
      cases hw1 : w1.toBV64? with
      | none => rw [hw1] at h; gp_reduce_opt_match at h; cases h
      | some bv1 =>
        rw [hw1] at h; gp_reduce_opt_match at h ⊢
        by_cases hsq : bv0 = bv1
        · rw [ite_eq_left hsq] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
        · rw [ite_eq_right hsq] at h ⊢
          rcases h with ⟨s1, hs1, ha1, hc1, s2, hs2, ha2, hc2, hk⟩
          exact ⟨s1, hs1, ha1, hc1, s2, hs2, ha2, hc2, ⟨GlobalsPres.refl σ, hk⟩⟩
  by_cases h5 : parts = ["Pos", "Raw", "get"] ∨ parts = ["Pos", "Raw", "get!"] ∨
      parts = ["get"] ∨ parts = ["get!"] ∨ parts = ["Internal", "get"]
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  by_cases h6 :
      parts = ["Pos", "Raw", "get'"] ∨ parts = ["get'"] ∨ parts = ["decodeChar"]
  · rcases h6 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  by_cases h7 : parts = ["Pos", "Raw", "next"] ∨ parts = ["next"] ∨ parts = ["Internal", "next"]
  · rcases h7 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  by_cases h8 : parts = ["Pos", "Raw", "next'"] ∨ parts = ["Pos", "next"]
  · rcases h8 with rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  by_cases h9 :
      parts = ["Pos", "Raw", "atEnd"] ∨ parts = ["atEnd"] ∨ parts = ["Internal", "atEnd"]
  · rcases h9 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  by_cases h10 : parts = ["Pos", "Raw", "isValid"]
  · subst h10
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim h
    exact hStringPosOp_globalsPres h
  by_cases h11 :
      parts = ["Pos", "Raw", "extract"] ∨ parts = ["extract"] ∨ parts = ["Internal", "extract"]
  · rcases h11 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  by_cases h12 : parts = ["getUTF8Byte"] ∨ parts = ["getUtf8Byte"] ∨
      parts = ["Internal", "getUTF8Byte"]
  · rcases h12 with rfl | rfl | rfl <;> (
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
      exact hStringPosOp_globalsPres h)
  unfold HStringPrimExtWp at h
  dsimp only at h
  delta HStringPrimExtWp.match_3 at h
  rcases parts with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
  · cases h
  · simp only [List.cons.injEq, and_true, not_or] at h1 h2 h3 h4 h5 h6 h7 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
    exfalso; revert h
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            first
              | exact h1.1 hc | exact h1.2 hc | exact h2.1 hc | exact h2.2 hc
              | exact h3 hc | exact h4 hc | exact h5.2.2.1 hc | exact h5.2.2.2.1 hc
              | exact h6.2.1 hc | exact h6.2.2 hc | exact h7.2.1 hc | exact h9.2.1 hc
              | exact h11.2.1 hc | exact h12.1 hc | exact h12.2.1 hc
              | (subst hc; cases h))
          (fun _ => ?_))
  · simp only [List.cons.injEq, and_true, not_or, not_and] at h5 h7 h8 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
    exfalso; revert h
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    first
                      | exact h5.2.2.2.2 rfl hc2 | exact h7.2.2 rfl hc2 | exact h9.2.2 rfl hc2
                      | exact h11.2.2 rfl hc2 | exact h12.2.2 rfl hc2 | exact h8.2 rfl hc2
                      | (subst hc2; cases h2))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · simp only [List.cons.injEq, and_true, not_or, not_and] at h5 h6 h7 h8 h9 h10 h11
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
    exfalso; revert h
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by
                            first
                              | exact h5.1 rfl rfl hc3 | exact h5.2.1 rfl rfl hc3
                              | exact h6.1 rfl rfl hc3 | exact h7.1 rfl rfl hc3
                              | exact h8.1 rfl rfl hc3 | exact h9.1 rfl rfl hc3
                              | exact h10 rfl rfl hc3 | exact h11.1 rfl rfl hc3
                              | (subst hc3; cases h3))
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
    exfalso; revert h
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by subst hc3; cases h3)
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))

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
  rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl
  all_goals
    (dsimp only [uintWidth?] at hu; cases hu
     unfold HPrim.wp; rw [hsp]
     delta HPrim.wp.match_5
     dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2]
     repeat rw [dite_eq_right (by decide)]
     first
       | rw [show uintWidth? "UInt8" = some 8 from rfl]
       | rw [show uintWidth? "UInt16" = some 16 from rfl]
       | rw [show uintWidth? "UInt32" = some 32 from rfl]
       | rw [show uintWidth? "UInt64" = some 64 from rfl]
       | rw [show uintWidth? "USize" = some 64 from rfl]
     gp_reduce_opt_match
     by_cases hrepr : op = "repr"
     · subst hrepr
       rw [ite_eq_left (by decide), ite_eq_left rfl]
       rcases as with _ | ⟨wa, _ | _⟩ <;> rfl
     · have hne : ¬((op == "repr") = true) := by
         rw [beq_false_of_ne hrepr]; exact Bool.false_ne_true
       rw [ite_eq_right hne, ite_eq_right hrepr])

private theorem hUintToNatRepr_small_globalsPres {rt : BitVec 64} {w : Nat} (hw : w < 64)
    {wa : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : HUintPrimWp rt w "toNat" [wa]
      (fun nw σ1 => match nw.toBV64? with
        | some n => HNatReprFastWp n K X σ1 | none => False) σ) :
    HUintPrimWp rt w "toNat" [wa]
      (fun nw σ1 => match nw.toBV64? with
        | some n => HNatReprFastWp n (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ1
        | none => False) σ := by
  have hup : uintPure? w "toNat" [wa] = none := by
    unfold uintPure?
    delta uintPure?.match_1
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2]
    repeat rw [dite_eq_right (by decide)]
    rfl
  unfold HUintPrimWp at h ⊢
  rw [hup] at h ⊢
  gp_reduce_opt_match at h ⊢
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
  repeat rw [dite_eq_right (by decide)] at h ⊢
  rw [dite_eq_left rfl] at h ⊢
  cases ha : wa.toBits? w with
  | none => rw [ha] at h; gp_reduce_opt_match at h; cases h
  | some av =>
    rw [ha] at h; gp_reduce_opt_match at h ⊢
    have hlt : (w < 64 || (av.setWidth 64 >>> 63) == 0#64) = true := by
      rw [decide_eq_true hw, Bool.true_or]
    rw [ite_eq_left hlt] at h ⊢
    gp_reduce_opt_match at h ⊢
    exact hNatReprFastWp_globalsPres h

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
      exact hUintToNatRepr_small_globalsPres (by decide) h
    · dsimp only [uintWidth?] at hu; cases hu
      exact hUintToNatRepr_small_globalsPres (by decide) h
    · dsimp only [uintWidth?] at hu; cases hu
      exact hUintToNatRepr_small_globalsPres (by decide) h
    · exfalso
      have : splitDot "UInt64.repr" = ["UInt64", "repr"] := rfl
      rw [← this] at hsp; exact hnot64.1 (splitDot_inj hsp)
    · exfalso
      have : splitDot "USize.repr" = ["USize", "repr"] := rfl
      rw [← this] at hsp; exact hnot64.2 (splitDot_inj hsp)
  · rw [ite_eq_right hrepr] at h ⊢
    exact hUintPrimWp_globalsPres h

private theorem hPrim_wp_rest2_none {rt : BitVec 64} {name p0 p1 : String}
    {as : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = [p0, p1])
    (hstr : p0 ≠ "String") (hnat : p0 ≠ "Nat") (harr : p0 ≠ "Array") (hba : p0 ≠ "ByteArray")
    (hch : p0 ≠ "Char") (hi : p0 ≠ "Int") (hi64 : p0 ≠ "Int64")
    (hoob : ¬(p0 = "outOfBounds" ∧ p1 = "_redArg")) (hu : uintWidth? p0 = none)
    (h : HPrim.wp rt name as K X σ) : False := by
  unfold HPrim.wp at h; rw [hsp] at h
  delta HPrim.wp.match_5 at h
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
  exfalso; revert h
  repeat first
    | exact False.elim
    | (intro h; rw [hu] at h; gp_reduce_opt_match at h; cases h)
    | (refine dite_true_false
        (fun hc h => by
          first
            | exact hnat hc | exact harr hc | exact hstr hc | exact hba hc
            | exact hch hc | exact hi hc | exact hi64 hc
            | (subst hc; revert h
               repeat first
                 | exact False.elim
                 | (refine dite_true_false
                     (fun hc2 h2 => by
                       first
                         | exact hoob ⟨rfl, hc2⟩
                         | (subst hc2; cases h2))
                     (fun _ => ?_))))
        (fun _ => ?_))

public theorem hPrim_wp_globalsPres {rt : BitVec 64} {name : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hnot : name ≠ "Int.negSucc" ∧ name ≠ "UInt64.repr" ∧
      name ≠ "USize.repr" ∧ name ≠ "Nat.pow")
    (h : HPrim.wp rt name as K X σ) :
    HPrim.wp rt name as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  by_cases hsplit : ∃ rest, splitDot name = "String" :: rest
  · rcases hsplit with ⟨rest, hsp⟩
    unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
    exact Or.imp hStringPrimWp_globalsPres hStringPrimExtWp_globalsPres h
  · have hnoStr : ∀ rest, splitDot name ≠ "String" :: rest := fun rest hr => hsplit ⟨rest, hr⟩
    cases hsp : splitDot name with
    | nil => unfold HPrim.wp at h; rw [hsp] at h; cases h
    | cons p0 rest =>
      have hstr : p0 ≠ "String" := fun he => hnoStr rest (by rw [hsp, he])
      rcases rest with _ | ⟨p1, rest2⟩
      · by_cases hg : p0 = "getObjTagNat"
        · subst hg
          unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; dsimp only [Option.bind] at h ⊢
          rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim h
          · delta HPrim.wp.match_5 at h ⊢
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
            repeat rw [dite_eq_right (by decide)] at h ⊢
            rw [dite_eq_left rfl] at h ⊢
            gp_reduce_opt_match at h ⊢
            cases ha : a.toBV64? with
            | none => rw [ha] at h; gp_reduce_opt_match at h; cases h
            | some x =>
              rw [ha] at h; gp_reduce_opt_match at h ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
              · rw [ite_eq_right hsc] at h ⊢
                rcases h with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, GlobalsPres.refl σ, hk⟩
          · delta HPrim.wp.match_5 at h ⊢
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
            repeat rw [dite_eq_right (by decide)] at h ⊢
            rw [dite_eq_left rfl] at h ⊢
            gp_reduce_opt_match at h ⊢
            cases hb : b.toBV64? with
            | none => rw [hb] at h; gp_reduce_opt_match at h; cases h
            | some x =>
              rw [hb] at h; gp_reduce_opt_match at h ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
              · rw [ite_eq_right hsc] at h ⊢
                rcases h with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, GlobalsPres.refl σ, hk⟩
        · unfold HPrim.wp at h; rw [hsp] at h
          delta HPrim.wp.match_5 at h
          dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
          exfalso; revert h
          repeat first
            | exact False.elim
            | (refine dite_true_false
                (fun hc h => by
                  first
                    | exact hstr hc | exact hg hc | (subst hc; cases h))
                (fun _ => ?_))
      · rcases rest2 with _ | ⟨p2, rest3⟩
        · by_cases hnat : p0 = "Nat"
          · subst hnat
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            have hp1 : p1 ≠ "pow" := fun he => by
              subst he
              have : splitDot "Nat.pow" = ["Nat", "pow"] := rfl
              rw [← this] at hsp; exact hnot.2.2.2 (splitDot_inj hsp)
            exact hNatPrimWp_globalsPres hp1 h
          by_cases harr : p0 = "Array"
          · subst harr
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            exact Or.imp hArrayPrimWp_globalsPres hArrayPrimExtWp_globalsPres h
          by_cases hba : p0 = "ByteArray"
          · subst hba
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            exact Or.imp hByteArrayPrimWp_globalsPres hByteArrayPrimExtWp_globalsPres h
          by_cases hch : p0 = "Char"
          · subst hch
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            exact hCharPrimWp_globalsPres h
          by_cases hi : p0 = "Int"
          · subst hi
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            have hp1 : p1 ≠ "negSucc" := fun he => by
              subst he
              have : splitDot "Int.negSucc" = ["Int", "negSucc"] := rfl
              rw [← this] at hsp; exact hnot.1 (splitDot_inj hsp)
            exact hIntPrimWp_globalsPres hp1 h
          by_cases hi64 : p0 = "Int64"
          · subst hi64
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            exact hInt64PrimWp_globalsPres h
          by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
          · rcases hoob with ⟨rfl, rfl⟩
            unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
            rcases as with _ | ⟨w0, _ | _⟩ <;> try exact False.elim h
            delta HPrim.wp.match_5 at h ⊢
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
            repeat rw [dite_eq_right (by decide)] at h ⊢
            rw [dite_eq_left rfl] at h ⊢
            cases hbv : w0.toBV64? with
            | none => rw [hbv] at h; gp_reduce_opt_match at h; cases h
            | some v =>
              rw [hbv] at h; gp_reduce_opt_match at h ⊢
              refine ⟨h.1, ?_, h.2⟩
              refine ⟨rfl, fun _ o ho _ hrc0 => ?_⟩
              by_cases hneg : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hneg]; exact ho
              · rw [ite_eq_right hneg]
                refine List.mem_map.mpr ⟨o, ho, ?_⟩
                by_cases hoa : o.addr = v
                · rw [ite_eq_left hoa]
                  have hinc0 : incRcVal o.rc = o.rc := by rw [hrc0]; decide
                  rw [hinc0]
                  cases o; rfl
                · rw [ite_eq_right hoa]
          cases hu : uintWidth? p0 with
          | none =>
            exact False.elim (hPrim_wp_rest2_none hsp hstr hnat harr hba hch hi hi64 hoob hu h)
          | some _ => exact hPrim_uint_case_globalsPres hsp hu ⟨hnot.2.1, hnot.2.2.1⟩ h
        · rcases rest3 with _ | ⟨_, _⟩
          · by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
            · rcases hsys with ⟨rfl, rfl, rfl⟩
              unfold HPrim.wp at h ⊢; rw [hsp] at h ⊢; try dsimp only at h ⊢
              exact ⟨GlobalsPres.refl σ, h⟩
            · unfold HPrim.wp at h; rw [hsp] at h
              delta HPrim.wp.match_5 at h
              dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
              exfalso; revert h
              repeat first
                | exact False.elim
                | (refine dite_true_false
                    (fun hc h => by
                      first
                        | exact hstr hc
                        | (subst hc; revert h
                           repeat first
                             | exact False.elim
                             | (refine dite_true_false
                                 (fun hc2 h2 => by
                                   subst hc2; revert h2
                                   repeat first
                                     | exact False.elim
                                     | (refine dite_true_false
                                         (fun hc3 h3 => by
                                           first
                                             | exact hsys ⟨rfl, rfl, hc3⟩
                                             | (subst hc3; cases h3))
                                         (fun _ => ?_)))
                                 (fun _ => ?_))))
                    (fun _ => ?_))
          · unfold HPrim.wp at h; rw [hsp] at h
            delta HPrim.wp.match_5 at h
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h
            exfalso; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc h => by
                    first
                      | exact hstr hc
                      | (subst hc; revert h
                         repeat first
                           | exact False.elim
                           | (refine dite_true_false
                               (fun hc2 h2 => by
                                 subst hc2; revert h2
                                 repeat first
                                   | exact False.elim
                                   | (refine dite_true_false
                                       (fun hc3 h3 => by subst hc3; cases h3)
                                       (fun _ => ?_)))
                               (fun _ => ?_))))
                  (fun _ => ?_))

end LeanQbe.T.LeanLCNF.Sem
