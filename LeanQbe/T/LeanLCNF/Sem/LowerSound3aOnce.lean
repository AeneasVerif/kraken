module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound0
public import LeanQbe.T.LeanLCNF.Sem.LowerSound1c
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3a
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.LeanLCNF.Sem.NoSplitTactic
import LeanQbe.T.Logic.FrameCalc.Tactic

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
      array64 σ.scr σ.scrLimbs ⋆ R)) m := by
    fperm hm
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
  by_cases hrc : (!ty.needsRc) = true
  · rw [ite_eq_left hrc] at hrel; rw [hrel]; exact GlobalsPres.refl σ
  · rw [ite_eq_right hrc] at hrel
    by_cases hbit : (x &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hbit] at hrel; rw [hrel]; exact GlobalsPres.refl σ
    · rw [ite_eq_right hbit] at hrel
      rcases hrel with ⟨_, _, _, _, rfl⟩ | ⟨idx, hidx, _, hgt, rfl⟩ | ⟨hpm, _, _, _, _, hdc⟩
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
  dsimp only [HDecN] at h ⊢
  refine ⟨h.1, fun σ' hrel => ?_⟩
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
    dsimp only [HDecN] at hdec
    unfold emitDec at hrun
    exact hk e ρ J n n' σ mem (Nat.le_refl n) hrun (VEnvAgreeBelow.refl n ρ)
      (JEnvAgreeBelow.refl n J) hinv honce hm hdec
  | succ cnt' ih =>
    intro n n' e ρ J σ mem hrun hrt hnrt hx hnx hinv honce hm hdec hk
    dsimp only [HDecN] at hdec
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
      rcases hg with ⟨w, _, _, hrcif⟩
      by_cases hrc : w.rc = 0#32 ∨ w.rc.toNat + ((n >>> 1).toNat - 1) ≤ 2147483647
      · rw [ite_eq_left hrc] at hrcif
        rw [hrcif]; exact addRcObjList_pres_persist v _ ho ho0
      · rw [ite_eq_right hrc] at hrcif
        exact markPersistRel_pres_persist hrcif ho ho0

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

local macro "gp_globals_pres" : tactic =>
  `(tactic| ns_globals_pres_with
    [hDec1_globalsPres, hDec1_natBits_globalsPres] ;
    [natArithPost_sub, natBitsPost_sub] ;
    [GlobalsPres.refl, globalsPres_incObjList, hStringPosBody_globalsPres,
     GlobalsPres.of_preservesMeta_cons, globalsPres_of_preservesMetaExceptBaEmpty_cons,
     globalsPres_cons_mem, GlobalsPres.of_preservesMeta_sub, globalsPres_dec,
     globalsPres_cons_dec, globalsPres_append_dec, globalsPres_cons_dec_incElems,
     globalsPres_append_dec_incElems, baSetPres_globalsPres, hArrayReplicateBody_globalsPres,
     hStringAppendBody_globalsPres, hArrayPushSwapBody_globalsPres, hArraySetBody_globalsPres,
     hArrayPopBody_globalsPres])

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

private theorem ite_bool_opt_ne' {α : Type} {c : Bool} {v : α} {r : Option α} {t : α}
    (hr : r ≠ some t) (hv : v ≠ t) : (if c = true then some v else r) ≠ some t := by
  cases c
  · exact hr
  · intro h; exact hv (Option.some.inj h)

private theorem hNatPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (hnotPow : op ≠ "pow")
    (h : HNatPrimWp rt op as K X σ) :
    HNatPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HNatPrimWp at h ⊢
  cases ht : parseNatOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    cases hs : tag.slowInfo? with
    | none =>
      rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;>
        (cases tag <;> (try cases hs) <;> try exact False.elim h)
      · unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢
        cases ha : w0.toBV64? with
        | none => rw [ha] at h; exact False.elim h
        | some _ =>
          rw [ha] at h; dsimp only at h ⊢
          exact ite_mono_imp (fun _ hk => ⟨GlobalsPres.refl σ, hk⟩)
            (fun _ => hNatArithSlowWp_globalsPres) h
      · unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢
        cases ha : w0.toBV64? with
        | none => rw [ha] at h; exact False.elim h
        | some _ => rw [ha] at h; exact hNatBitsSlowWp_globalsPres h
      · unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢
        cases hn : w0.toBV64? with
        | none => rw [hn] at h; exact False.elim h
        | some _ => rw [hn] at h; exact hNatReprFastWp_globalsPres h
      · exfalso
        unfold parseNatOp? at ht
        simp only [beq_false_of_ne hnotPow, Bool.false_eq_true, ↓reduceIte] at ht
        revert ht
        repeat apply ite_bool_opt_ne'
        all_goals (intro hc; cases hc)
      · unfold HNatPrimOpWp at h ⊢; dsimp only [NatPrimOp.slowInfo?] at h ⊢; gp_globals_pres
    | some info =>
      rcases info with ⟨code, resW, isBits⟩
      rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;>
        try (unfold HNatPrimOpWp at h; rw [hs] at h; exact False.elim h)
      unfold HNatPrimOpWp at h ⊢; rw [hs] at h ⊢; dsimp only [HNatPrimOpWp] at h ⊢
      cases ha : wa.toBV64? <;> cases hb : wb.toBV64? <;> rw [ha, hb] at h <;>
        try exact False.elim h
      rename_i va vb
      dsimp only [HNatPrimOpWp] at h ⊢
      cases hf : (if (((va &&& vb) &&& 1#64) == 0#64) then none
          else natBinFastTag? tag va vb) with
      | some _ => rw [hf] at h; exact ⟨GlobalsPres.refl σ, h⟩
      | none =>
        rw [hf] at h; dsimp only [HNatPrimOpWp] at h ⊢
        cases isBits with
        | false => exact hNatArithSlowWp_globalsPres h
        | true => exact hNatBitsSlowWp_globalsPres h

private theorem hUintPrimWp_globalsPres {rt : BitVec 64} {w : Nat} {op : String}
    {as : List Word} {K : HPost} {σ : HState} (h : HUintPrimWp rt w op as K σ) :
    HUintPrimWp rt w op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HUintPrimWp at h ⊢
  cases hp : uintPure? w op as with
  | some _ => rw [hp] at h; exact ⟨GlobalsPres.refl σ, h⟩
  | none => rw [hp] at h; gp_globals_pres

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
  unfold HIntPrimWp at h ⊢
  cases ht : parseIntOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim h)
    · unfold HIntPrimOpWp at h ⊢; dsimp only [IntPrimOp.opCode] at h ⊢
      cases ha : w0.toBV64? with
      | none => rw [ha] at h; exact False.elim h
      | some _ =>
        rw [ha] at h; dsimp only at h ⊢
        exact ite_mono_imp (fun _ hk => ⟨GlobalsPres.refl σ, hk⟩)
          (fun _ => hIntConvWp_globalsPres (by decide)) h
    · exfalso
      unfold parseIntOp? at ht
      simp only [beq_false_of_ne hnot, Bool.false_eq_true, ↓reduceIte] at ht
      revert ht
      repeat apply ite_bool_opt_ne'
      all_goals (intro hc; cases hc)
    · unfold HIntPrimOpWp at h ⊢; dsimp only [IntPrimOp.opCode] at h ⊢
      cases ha : w0.toBV64? with
      | none => rw [ha] at h; exact False.elim h
      | some _ => rw [ha] at h; exact hIntConvWp_globalsPres (by decide) h
    · unfold HIntPrimOpWp at h ⊢; dsimp only [IntPrimOp.opCode] at h ⊢
      cases ha : w0.toBV64? with
      | none => rw [ha] at h; exact False.elim h
      | some _ =>
        rw [ha] at h; dsimp only at h ⊢
        exact ite_mono_imp (fun _ hk => ⟨GlobalsPres.refl σ, hk⟩)
          (fun _ => hIntConvWp_globalsPres (by decide)) h
    · unfold HIntPrimOpWp at h ⊢; dsimp only [IntPrimOp.opCode] at h ⊢
      cases ha : w0.toBV64? with
      | none => rw [ha] at h; exact False.elim h
      | some _ => rw [ha] at h; exact hIntConvWp_globalsPres (by decide) h
    all_goals
      unfold HIntPrimOpWp at h ⊢; dsimp only [IntPrimOp.opCode] at h ⊢
      cases ha : w0.toBV64? <;> cases hb : w1.toBV64? <;> rw [ha, hb] at h <;>
        (try exact False.elim h) <;> dsimp only at h ⊢ <;>
        first
          | exact hIntMulDivWp_globalsPres h
          | exact ite_mono_imp (fun _ hk => ⟨GlobalsPres.refl σ, hk⟩)
              (fun _ => hIntAddSubCmpWp_globalsPres) h

private theorem hCharOfNatAux_globalsPres {rt : BitVec 64} {wn : Word} {K : HPost} {σ : HState}
    (h : HUintOfNatWp rt 64 wn false
      (fun r σ' => match r.toWidth 32 with | some r' => K r' σ' | none => False) σ) :
    HUintOfNatWp rt 64 wn false
      (fun r σ' => match r.toWidth 32 with
        | some r' => GlobalsPres σ σ' ∧ K r' σ' | none => False) σ := by
  gp_globals_pres

private theorem hCharPrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (h : HCharPrimWp rt op as K σ) :
    HCharPrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HCharPrimWp at h ⊢
  cases ht : parseCharOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> (cases tag <;> try exact False.elim h)
    · unfold HCharPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HCharPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · exact hCharOfNatAux_globalsPres h

private theorem hInt64PrimWp_globalsPres {rt : BitVec 64} {op : String} {as : List Word}
    {K : HPost} {σ : HState} (h : HInt64PrimWp rt op as K σ) :
    HInt64PrimWp rt op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  unfold HInt64PrimWp at h ⊢
  cases ht : parseInt64Op? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> (cases tag <;> try exact False.elim h)
    · exact hUintOfNatWp_globalsPres h
    · unfold HInt64PrimOpWp at h ⊢; dsimp only at h ⊢
      cases hopt : wa.toBits? 64 with
      | none => rw [hopt] at h; ns_reduce_opt at h; exact False.elim h
      | some x =>
        rw [hopt] at h; ns_reduce_opt at h ⊢
        with_reducible refine ite_mono_imp (fun _ hk => ⟨?_, hk⟩) (fun _ hk => ?_) h
        · exact GlobalsPres.refl σ
        · exact hIntConvWp_globalsPres (by decide) hk
    · unfold HInt64PrimOpWp at h ⊢
      dsimp only [Int64PrimOp.toUintOp?, Option.bind, uintPureOp?] at h ⊢
      cases ha : wa.toBits? 64 with
      | none => rw [ha] at h; exact False.elim h
      | some _ => rw [ha] at h; exact ⟨GlobalsPres.refl σ, h⟩
    · unfold HInt64PrimOpWp at h ⊢
      dsimp only [Int64PrimOp.toUintOp?, Option.bind, uintPureOp?] at h ⊢
      cases ha : wa.toBits? 64 with
      | none => rw [ha] at h; exact False.elim h
      | some _ => rw [ha] at h; exact ⟨GlobalsPres.refl σ, h⟩
    all_goals
      unfold HInt64PrimOpWp at h ⊢; dsimp only at h ⊢
      try dsimp only [Int64PrimOp.toUintOp?, Option.bind, uintPureOp?] at h ⊢
      cases ha : wa.toBits? 64 <;> cases hb : wb.toBits? 64 <;> rw [ha, hb] at h <;>
        (try ns_reduce_opt at h ⊢) <;>
        first | exact False.elim h | exact ⟨GlobalsPres.refl σ, h⟩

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
  unfold HArrayPrimWp at h ⊢
  cases ht : parseArrayOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim h)
    all_goals
      unfold HArrayPrimOpWp at h ⊢; dsimp only at h ⊢
      first
        | exact ⟨h.1, GlobalsPres.refl σ, h.2⟩
        | (cases h1 : w1.toBV64? <;> cases h2 : w2.toBV64? <;> cases h3 : w3.toBV64? <;>
             rw [h1, h2, h3] at h <;>
             first | exact False.elim h | exact hArraySetWp_globalsPres h)
        | gp_globals_pres

private theorem hArrMkBody_globalsPres {wlist : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : hArrMkBody wlist K X σ) :
    hArrMkBody wlist (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hArrToListBody_globalsPres {wa : Word} {K : HPost} {σ : HState}
    (h : hArrToListBody wa K σ) :
    hArrToListBody wa (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hArrReplicateBody_globalsPres {wn wv : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : hArrReplicateBody wn wv K X σ) :
    hArrReplicateBody wn wv (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hArrPopBody_globalsPres {wa : Word} {K : HPost} {σ : HState}
    (h : hArrPopBody wa K σ) :
    hArrPopBody wa (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hArrSwapBody_globalsPres {cb : Bool} {wa wi wj : Word} {K : HPost} {X : HXPost}
    {σ : HState} (h : hArrSwapBody cb wa wi wj K X σ) :
    hArrSwapBody cb wa wi wj (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hArrayPrimExtWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HArrayPrimExtWp op as K X σ) :
    HArrayPrimExtWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HArrayPrimExtWp at h ⊢
  cases ht : parseArrayOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim h)
    · exact hArrMkBody_globalsPres h
    · exact hArrToListBody_globalsPres h
    · exact hArrPopBody_globalsPres h
    · exact hArrReplicateBody_globalsPres h
    · exact hArrayPrimWp_globalsPres (op := "get!Internal")
        (as := [Word.i64 1#64, Word.i64 1#64, w1, w2]) h
    · exact hArrayPrimWp_globalsPres (op := "get!InternalBorrowed")
        (as := [Word.i64 1#64, Word.i64 1#64, w1, w2]) h
    · unfold HArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · exact hArrSwapBody_globalsPres h
    · unfold HArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢
      cases h1 : w1.toBV64? <;> cases h2 : w2.toBV64? <;> cases h3 : w3.toBV64? <;>
        rw [h1, h2, h3] at h <;> first | exact False.elim h | exact hArrayUsetWp_globalsPres h
    · exact hArrSwapBody_globalsPres h

private theorem hByteArrayPrimWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HByteArrayPrimWp op as K X σ) :
    HByteArrayPrimWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HByteArrayPrimWp at h ⊢
  cases ht : parseByteArrayOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim h)
    all_goals unfold HByteArrayPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres

private theorem hBaMkBody_globalsPres {wa : Word} {K : HPost} {σ : HState}
    (h : hBaMkBody wa K σ) :
    hBaMkBody wa (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hBaDataBody_globalsPres {wba : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : hBaDataBody wba K X σ) :
    hBaDataBody wba (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hBaSetBody_globalsPres {ub : BitVec 64} {wba wi wb : Word} {K : HPost} {σ : HState}
    (h : hBaSetBody ub wba wi wb K σ) :
    hBaSetBody ub wba wi wb (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hByteArrayPrimExtWp_globalsPres {op : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HByteArrayPrimExtWp op as K X σ) :
    HByteArrayPrimExtWp op as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HByteArrayPrimExtWp at h ⊢
  cases ht : parseByteArrayOp? op with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim h)
    · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · exact hBaMkBody_globalsPres h
    · exact hBaDataBody_globalsPres h
    · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HByteArrayPrimExtOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · exact hBaSetBody_globalsPres h
    · exact hBaSetBody_globalsPres h
    · exact hBaSetBody_globalsPres h

private theorem hStringAppendWp_globalsPres {s1 s2 : BitVec 64} {K : HPost} {X : HXPost}
    {σ : HState} (h : HStringAppendWp s1 s2 K X σ) :
    HStringAppendWp s1 s2 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStringPrimWp_globalsPres {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HStringPrimWp parts as K X σ) :
    HStringPrimWp parts as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HStringPrimWp at h ⊢
  cases ht : parseStringOp? parts with
  | none => rw [ht] at h; exact False.elim h
  | some tag =>
    rw [ht] at h; try dsimp only at h ⊢
    rcases as with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> (cases tag <;> try exact False.elim h)
    · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · exact ⟨h.1, GlobalsPres.refl σ, h.2⟩
    · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢
      cases h1 : w0.toBV64? <;> cases h2 : w1.toBV64? <;> rw [h1, h2] at h <;>
        first | exact False.elim h | exact hStringAppendWp_globalsPres h
    · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres
    · unfold HStringPrimOpWp at h ⊢; dsimp only at h ⊢; gp_globals_pres

private theorem hStringPosOp_globalsPres {op : BitVec 64} {rw : Nat} {ws wi we : Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (h : hStrPosOpBody op rw ws wi we K X σ) :
    hStrPosOpBody op rw ws wi we (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStrToList_globalsPres {w0 : Word} {K : HPost} {σ : HState}
    (h : hStrToListBody w0 K σ) :
    hStrToListBody w0 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hStrOfList_globalsPres {w0 : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : hStrOfListBody w0 K X σ) :
    hStrOfListBody w0 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStrPush_globalsPres {w0 w1 : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : hStrPushBody w0 w1 K X σ) :
    hStrPushBody w0 w1 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  gp_globals_pres

private theorem hStrCompare_globalsPres {w0 w1 : Word} {K : HPost} {σ : HState}
    (h : hStrCompareBody w0 w1 K σ) :
    hStrCompareBody w0 w1 (fun r σ' => GlobalsPres σ σ' ∧ K r σ') σ := by
  gp_globals_pres

private theorem hStringPrimExtWp_globalsPres {parts : List String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState} (h : HStringPrimExtWp parts as K X σ) :
    HStringPrimExtWp parts as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  unfold HStringPrimExtWp at h ⊢
  generalize hStrExtKind? parts = k? at h ⊢
  rcases k? with _ | k
  · exact False.elim h
  · cases k <;> rcases as with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim h
    · exact hStrToList_globalsPres h
    · exact hStrOfList_globalsPres h
    · exact hStrPush_globalsPres h
    · exact hStrCompare_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h
    · exact hStringPosOp_globalsPres h

private theorem classifyPrim_not_excluded {name : String}
    (hnot : name ≠ "Int.negSucc" ∧ name ≠ "UInt64.repr" ∧
      name ≠ "USize.repr" ∧ name ≠ "Nat.pow") :
    (∀ op, classifyPrim name = some (.nat op) → op ≠ "pow") ∧
    (∀ op, classifyPrim name = some (.int op) → op ≠ "negSucc") ∧
    (∀ w, classifyPrim name = some (.uint w "repr") → w < 64) := by
  unfold classifyPrim
  rcases hsp : splitDot name with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;>
    simp only [classifyPrimParts]
  · exact ⟨(by intros _ h; cases h), (by intros _ h; cases h), (by intros _ h; cases h)⟩
  · exact ⟨(fun _ h => by repeat (split at h <;> try cases h)),
      (fun _ h => by repeat (split at h <;> try cases h)),
      (fun _ h => by repeat (split at h <;> try cases h))⟩
  · refine ⟨fun op h heq => ?_, fun op h heq => ?_, fun w h => ?_⟩
    · subst heq
      by_cases hp0 : p0 = "Nat"
      · subst hp0; cases h
        exact hnot.2.2.2
          (splitDot_inj (hsp.trans (show ["Nat", "pow"] = splitDot "Nat.pow" from rfl)))
      · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte] at h
        repeat (split at h <;> try cases h)
    · subst heq
      by_cases hp0 : p0 = "Int"
      · subst hp0; cases h
        exact hnot.1
          (splitDot_inj (hsp.trans (show ["Int", "negSucc"] = splitDot "Int.negSucc" from rfl)))
      · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte] at h
        repeat (split at h <;> try cases h)
    · repeat (split at h <;> try cases h)
      rename_i hw _
      rcases uintWidth?_eq_some_iff.mp hw with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · decide
      · decide
      · decide
      · exact absurd (splitDot_inj
          (hsp.trans (show ["UInt64", "repr"] = splitDot "UInt64.repr" from rfl))) hnot.2.1
      · exact absurd (splitDot_inj
          (hsp.trans (show ["USize", "repr"] = splitDot "USize.repr" from rfl))) hnot.2.2.1
  · exact ⟨(fun _ h => by repeat (split at h <;> try cases h)),
      (fun _ h => by repeat (split at h <;> try cases h)),
      (fun _ h => by repeat (split at h <;> try cases h))⟩

private theorem hUintToNatRepr_small_globalsPres {rt : BitVec 64} {w : Nat} (hw : w < 64)
    {wa : Word} {K : HPost} {X : HXPost} {σ : HState}
    (h : HUintPrimWp rt w "toNat" [wa]
      (fun nw σ1 => match nw.toBV64? with
        | some n => HNatReprFastWp n K X σ1 | none => False) σ) :
    HUintPrimWp rt w "toNat" [wa]
      (fun nw σ1 => match nw.toBV64? with
        | some n => HNatReprFastWp n (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ1
        | none => False) σ := by
  have hup : uintPure? w "toNat" [wa] = none := rfl
  unfold HUintPrimWp at h ⊢
  rw [hup] at h ⊢
  change (match wa.toBits? w with
    | none => False
    | some av =>
      let x := av.setWidth 64
      if w < 64 || (x >>> 63) == 0#64 then
        (match (Word.i64 ((x <<< 1) ||| 1#64)).toBV64? with
          | some n => HNatReprFastWp n K X σ | none => False)
      else HNatBitsSlowWp rt 14 x 0#64 64
        (fun nw σ1 => match nw.toBV64? with
          | some n => HNatReprFastWp n K X σ1 | none => False) σ) at h
  change (match wa.toBits? w with
    | none => False
    | some av =>
      let x := av.setWidth 64
      if w < 64 || (x >>> 63) == 0#64 then
        (match (Word.i64 ((x <<< 1) ||| 1#64)).toBV64? with
          | some n => HNatReprFastWp n (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ
          | none => False)
      else HNatBitsSlowWp rt 14 x 0#64 64
        (fun nw σ1 => match nw.toBV64? with
          | some n => HNatReprFastWp n (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ1
          | none => False) σ)
  cases ha : wa.toBits? w with
  | none => rw [ha] at h; exact False.elim h
  | some av =>
    rw [ha] at h; dsimp only at h ⊢
    have hlt : (w < 64 || (av.setWidth 64 >>> 63) == 0#64) = true := by
      rw [decide_eq_true hw, Bool.true_or]
    rw [ite_eq_left hlt] at h ⊢
    exact hNatReprFastWp_globalsPres h

private theorem hPrim_getObjTagNat_globals {a : Word} {K : HPost} {σ : HState}
    (h : match a.toBV64? with
      | some x =>
        if (x &&& 1#64) ≠ 0#64 then K (Word.i64 x) σ
        else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
          K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
      | none => False) :
    match a.toBV64? with
      | some x =>
        if (x &&& 1#64) ≠ 0#64 then GlobalsPres σ σ ∧ K (Word.i64 x) σ
        else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
          GlobalsPres σ σ ∧ K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
      | none => False := by
  cases ha : a.toBV64? with
  | none => rw [ha] at h; cases h
  | some x =>
    rw [ha] at h; dsimp only at h ⊢
    by_cases hsc : (x &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hsc] at h ⊢; exact ⟨GlobalsPres.refl σ, h⟩
    · rw [ite_eq_right hsc] at h ⊢
      rcases h with ⟨o, hm, ha', hwf, hk⟩
      exact ⟨o, hm, ha', hwf, GlobalsPres.refl σ, hk⟩

public theorem hPrim_wp_globalsPres {rt : BitVec 64} {name : String} {as : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hnot : name ≠ "Int.negSucc" ∧ name ≠ "UInt64.repr" ∧
      name ≠ "USize.repr" ∧ name ≠ "Nat.pow")
    (h : HPrim.wp rt name as K X σ) :
    HPrim.wp rt name as (fun r σ' => GlobalsPres σ σ' ∧ K r σ') X σ := by
  have hexcl := classifyPrim_not_excluded hnot
  unfold classifyPrim at hexcl; unfold HPrim.wp at h ⊢
  cases hfam : classifyPrimParts (splitDot name) with
  | none => rw [hfam] at h; exact False.elim h
  | some fam =>
    rw [hfam] at h
    cases fam with
    | float _ => exact False.elim h
    | nat op => exact hNatPrimWp_globalsPres (hexcl.1 op hfam) h
    | array _ => exact Or.imp hArrayPrimWp_globalsPres hArrayPrimExtWp_globalsPres h
    | string _ => exact Or.imp hStringPrimWp_globalsPres hStringPrimExtWp_globalsPres h
    | byteArray _ => exact Or.imp hByteArrayPrimWp_globalsPres hByteArrayPrimExtWp_globalsPres h
    | char _ => exact hCharPrimWp_globalsPres h
    | int op => exact hIntPrimWp_globalsPres (hexcl.2.1 op hfam) h
    | int64 _ => exact hInt64PrimWp_globalsPres h
    | getNumBits => (try dsimp only at h ⊢); exact ⟨GlobalsPres.refl σ, h⟩
    | getObjTagNat =>
      try dsimp only at h ⊢
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim h
      · exact hPrim_getObjTagNat_globals h
      · exact hPrim_getObjTagNat_globals h
    | outOfBounds =>
      try dsimp only at h ⊢
      rcases as with _ | ⟨w0, _ | _⟩ <;> try exact False.elim h
      dsimp only at h ⊢
      cases hbv : w0.toBV64? with
      | none => rw [hbv] at h; exact False.elim h
      | some v =>
        rw [hbv] at h; dsimp only at h ⊢
        refine ⟨h.1, ⟨rfl, fun _ o ho _ hrc0 => ?_⟩, h.2⟩
        by_cases hneg : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hneg]; exact ho
        · rw [ite_eq_right hneg]
          refine List.mem_map.mpr ⟨o, ho, ?_⟩
          by_cases hoa : o.addr = v
          · rw [ite_eq_left hoa, show incRcVal o.rc = o.rc by rw [hrc0]; decide]
            cases o; rfl
          · rw [ite_eq_right hoa]
    | uint w op =>
      dsimp only at h ⊢
      by_cases hrepr : (op == "repr") = true
      · rw [ite_eq_left hrepr] at h ⊢
        rcases as with _ | ⟨wa, _ | _⟩ <;> try exact False.elim h
        have hop : op = "repr" := beq_iff_eq.mp hrepr
        subst hop
        exact hUintToNatRepr_small_globalsPres (hexcl.2.2 w hfam) h
      · rw [ite_eq_right hrepr] at h ⊢
        exact hUintPrimWp_globalsPres h

end LeanQbe.T.LeanLCNF.Sem
