/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Array (`tag 246`) Helpers for `Runtime.Proofs.Containers` (`L3bHelpers`)

Shared layout, allocation, heap-list, child-RC increment, and COW exclusivity helpers
used across the `8` `Array` WP proofs (`r2_alloc_array`, `r2_ensure_excl_array`,
`lcnf_array_{mk_empty,get,set,push,pop,swap}`).

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

public theorem ArrCanon.cap_lt_64 {o : LcnfObj} (h : ArrCanon o) : o.cap < 2 ^ 64 := by
  have := h.2.2.2.2.2.2.2
  unfold arrMaxCap at this
  omega

public theorem ArrCanon.len_lt_64 {o : LcnfObj} (h : ArrCanon o) :
    o.fields.length < 2 ^ 64 := by
  have := h.2.2.2.2.2.2.1
  have := h.cap_lt_64
  omega

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. `Array` Memory, Layout, and Heap-List Helpers -/

public theorem arr_align8_allocBytes (n : Nat) :
    align8 (arrAllocBytes n) = arrAllocBytes n := by
  unfold arrAllocBytes align8
  omega

public theorem arr_allocBytes_fit {cap : BitVec 64} (h : cap.toNat ≤ arrMaxCap) :
    ((24 : BitVec 64) + 8#64 * cap).toNat = arrAllocBytes cap.toNat ∧
      arrAllocBytes cap.toNat ≤ 268435448 := by
  unfold arrMaxCap at h
  unfold arrAllocBytes
  have hlt : 24 + 8 * cap.toNat ≤ 268435448 := by omega
  have hbv : ((24 : BitVec 64) + 8#64 * cap).toNat = 24 + 8 * cap.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    have h24 : (24 : BitVec 64).toNat = 24 := rfl
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h24, h8]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hbv, hlt⟩

public theorem mkArrObj_totalBytes (p : BitVec 64) (rc : BitVec 32) {cap : Nat}
    (elems : List (BitVec 64)) : (mkArrObj p rc cap elems).totalBytes = arrAllocBytes cap := by
  unfold LcnfObj.totalBytes mkArrObj arrAllocBytes
  simp [arrayTag]

public theorem mkArrObj_mem_of_parts {p : BitVec 64} {rc : BitVec 32} {cap : Nat}
    {elems : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p (mkArrObj p rc cap elems).header ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 elems.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 cap) ⋆
        array64 (p + 24#64) elems ⋆
        region (p + BitVec.ofNat 64 (24 + 8 * elems.length)) (8 * (cap - elems.length)) ⋆ R) m) :
    (lcnfObjMem (mkArrObj p rc cap elems) ⋆ R) m := by
  have htag : (mkArrObj p rc cap elems).tag = arrayTag := rfl
  rw [lcnfObjMem_array_eq htag]
  exact sep_cast hm (by ac_rfl)

public theorem ptr_add_24_mul8 (p : BitVec 64) (n : Nat) :
    p + 24#64 + BitVec.ofNat 64 (8 * n) = p + BitVec.ofNat 64 (24 + 8 * n) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

public theorem cell64_merge_region {a v : BitVec 64} {n : Nat} (hfit : 8 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ region (a + 8#64) n ⋆ R) m) :
    (region a (8 + n) ⋆ R) m := by
  have hm' : (cell64 a v ⋆ (region (a + 8#64) n ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hr : (region a 8 ⋆ (region (a + 8#64) n ⋆ R)) m :=
    sep_mono (fun _ => cell64_to_region) hm'
  have hr' : ((region a 8 ⋆ region (a + 8#64) n) ⋆ R) m := sep_cast hr (by ac_rfl)
  rw [← @region_split a 8 n hfit] at hr'
  exact hr'

public theorem lcnfHeap_insertIdx {xs : List LcnfObj} {k : Nat} (hk : k ≤ xs.length)
    (x : LcnfObj) :
    lcnfHeap (xs.insertIdx k x) = lcnfObjMem x ⋆ lcnfHeap xs := by
  induction k generalizing xs with
  | zero => simp [List.insertIdx, lcnfHeap]
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
      simp only [List.insertIdx_succ_cons, lcnfHeap, ih hk]
      ac_rfl

public theorem mem_of_mem_eraseIdx_arr {α : Type _} {xs : List α} {i : Nat} {a : α}
    (h : a ∈ xs.eraseIdx i) : a ∈ xs := by
  rw [List.eraseIdx_eq_take_drop_succ] at h
  rcases List.mem_append.mp h with ht | hd
  · exact List.mem_of_mem_take ht
  · exact List.mem_of_mem_drop hd

public theorem eraseIdx_set_eq_self {α : Type _} (xs : List α) {j : Nat} (a : α) :
    (xs.set j a).eraseIdx j = xs.eraseIdx j := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j => simp [List.set, List.eraseIdx_cons_succ, ih]

public theorem mem_eraseIdx_of_addr_ne {objs : List LcnfObj} {k : Nat} (hk : k < objs.length)
    {y : LcnfObj} (hy : y ∈ objs) (hne : y.addr ≠ objs[k].addr) :
    y ∈ objs.eraseIdx k := by
  obtain ⟨jy, hjyLen, hjyEq⟩ := List.getElem_of_mem hy
  have hneIdx : jy ≠ k := fun h => hne (by subst h; rw [← hjyEq])
  have hmem : y ∈ objs.take k ++ objs.drop (k + 1) := by
    rcases Nat.lt_trichotomy jy k with hlt | heq | hgt
    · exact List.mem_append_left _ (by
        rw [← hjyEq]; exact List.mem_take_iff_getElem.mpr ⟨jy, by omega, rfl⟩)
    · exact absurd heq hneIdx
    · exact List.mem_append_right _ (by
        rw [← hjyEq, List.mem_drop_iff_getElem]
        exact ⟨jy - (k + 1), by omega, by congr 1; omega⟩)
  simpa [List.eraseIdx_eq_take_drop_succ] using hmem

public theorem list_set_eq_map_of_nodup {objs : List LcnfObj}
    (hnodup : (objs.map LcnfObj.addr).Nodup) {j : Nat} (hj : j < objs.length)
    (fn : LcnfObj → LcnfObj) :
    objs.set j (fn objs[j]) =
      objs.map (fun o => if o.addr = objs[j].addr then fn o else o) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < objs.length := by simpa using hi1
    simp only [List.getElem_set, List.getElem_map]
    split
    · rename_i heq
      subst heq
      simp
    · rename_i hne
      have had : objs[i].addr ≠ objs[j].addr := by
        intro heqa
        have hi' : i < (objs.map LcnfObj.addr).length := by simp [hi]
        have hj' : j < (objs.map LcnfObj.addr).length := by simp [hj]
        have heq := (hnodup.getElem_inj (i := i) (j := j) (hi := hi') (hj := hj')).mp
          (by rw [List.getElem_map, List.getElem_map]; exact heqa)
        exact hne heq.symm
      simp [had]

/-! ## 2. Child-RC Increment & COW Heap Closure Helpers -/

public theorem arr_wf_rc_bounds {o : LcnfObj} (hwf : o.Wf) (hrc : 0 < o.rc.toInt) :
    1 ≤ o.rc.toNat ∧ o.rc.toNat < 2147483648 := by
  have h1 := hwf.2.2.1
  rw [BitVec.toInt_eq_toNat_cond] at hrc h1
  split at hrc <;> omega

public theorem withRc_self (o : LcnfObj) : o.withRc o.rc = o := by
  cases o; rfl

public theorem incChildrenObjs_nil (childObjs : List LcnfObj)
    (hwf : ∀ y ∈ childObjs, y.Wf) :
    incChildrenObjs [] childObjs = childObjs := by
  unfold incChildrenObjs
  induction childObjs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons]
    congr 1
    · by_cases hpos : 0 < y.rc.toInt
      · simp only [hpos, ↓reduceIte, List.count_nil, Nat.add_zero]
        have hlt31 : y.rc.toNat < 2147483648 := by
          have h0 := (hwf y (List.mem_cons_self ..)).2.2.1
          rw [BitVec.toInt_eq_toNat_cond] at hpos h0
          split at hpos <;> omega
        have hbv : BitVec.ofNat 32 y.rc.toNat = y.rc := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hbv, withRc_self]
      · simp only [hpos, ↓reduceIte]
    · exact ih (fun z hz => hwf z (List.mem_cons_of_mem y hz))

public theorem arrObj_wf_decNonExclRc {o : LcnfObj} (hwf : o.Wf) (hne1 : o.rc ≠ 1#32) :
    (o.withRc (decNonExclRc o.rc)).Wf := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, htag⟩
  by_cases hgt : (1 : Int) < o.rc.toInt
  · simp only [decNonExclRc, hgt, ↓reduceIte]
    have hnat := arr_wf_rc_bounds ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, htag⟩ (by omega)
    have hge2 : 2 ≤ o.rc.toNat := by
      have hne1n : o.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hsub : (o.rc - 1#32).toNat = o.rc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by show 1 ≤ o.rc.toNat; omega)]
      rfl
    have hint : (o.rc - 1#32).toInt = (o.rc.toNat - 1 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, hsub]; split <;> omega
    refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, ?_⟩
    · simp [LcnfObj.withRc, hint]; omega
    · dsimp only [LcnfObj.withRc]; exact htag
  · simp only [decNonExclRc, hgt, ↓reduceIte]
    have h0 : o.rc.toInt = 0 := by
      by_cases h1eq : o.rc.toInt = 1
      · exfalso
        rw [BitVec.toInt_eq_toNat_cond] at h1eq
        have hrcNat1 : o.rc.toNat = 1 := by split at h1eq <;> omega
        exact hne1 (BitVec.eq_of_toNat_eq (by simpa using hrcNat1))
      · omega
    refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, ?_⟩
    · dsimp only [LcnfObj.withRc]; exact h3
    · dsimp only [LcnfObj.withRc]; exact htag

public theorem count_take_le {α : Type _} [BEq α] (a : α) (xs : List α) (i : Nat) :
    List.count a (xs.take i) ≤ List.count a xs := by
  have hsp : xs.take i ++ xs.drop i = xs := List.take_append_drop i xs
  have hcnt := congrArg (List.count a) hsp
  rw [List.count_append] at hcnt
  omega

public theorem count_take_succ_eq {α : Type _} [BEq α] [LawfulBEq α] (a : α) (xs : List α)
    {i : Nat} (hi : i < xs.length) :
    List.count a (xs.take (i + 1)) =
      List.count a (xs.take i) + if xs[i] == a then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton]

public theorem incChildrenObjs_wf {fields : List (BitVec 64)} {childObjs : List LcnfObj}
    (hwf : ∀ y ∈ childObjs, y.Wf)
    (hbound : ∀ y ∈ childObjs, 0 < y.rc.toInt →
      y.rc.toInt + (List.count y.addr fields : Int) < 2147483648)
    (i : Nat) :
    ∀ z ∈ incChildrenObjs (fields.take i) childObjs, z.Wf := by
  intro z hz
  simp only [incChildrenObjs, List.mem_map] at hz
  rcases hz with ⟨y, hy, rfl⟩
  have hyWf := hwf y hy
  by_cases hpos : 0 < y.rc.toInt
  · simp only [hpos, ↓reduceIte]
    have hb := hbound y hy hpos
    have hc := count_take_le y.addr fields i
    have hnat := arr_wf_rc_bounds hyWf hpos
    have hyInt : y.rc.toInt = (y.rc.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hsumLt : y.rc.toNat + List.count y.addr (fields.take i) < 2147483648 := by omega
    have hbv : (BitVec.ofNat 32 (y.rc.toNat + List.count y.addr (fields.take i))).toInt =
        (y.rc.toNat + List.count y.addr (fields.take i) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rcases hyWf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, htag⟩
    refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, ?_⟩
    · dsimp only [LcnfObj.withRc]; omega
    · dsimp only [LcnfObj.withRc]; exact htag
  · simp only [hpos, ↓reduceIte]; exact hyWf

public theorem incChildrenObjs_step_skip {fields : List (BitVec 64)}
    {childObjs : List LcnfObj} (hwf : ∀ y ∈ childObjs, y.Wf) {i : Nat} (hi : i < fields.length)
    (hskip : fields[i] = 0#64 ∨ (fields[i] &&& 1#64) ≠ 0#64) :
    incChildrenObjs (fields.take (i + 1)) childObjs =
      incChildrenObjs (fields.take i) childObjs := by
  unfold incChildrenObjs
  apply List.map_congr_left
  intro y hy
  have hyWf := hwf y hy
  have hne : fields[i] ≠ y.addr := by
    intro heq
    rw [heq] at hskip
    rcases hskip with h0 | h1
    · exact hyWf.1 h0
    · exact h1 (bv64_and1_zero_of_mod8 hyWf.2.1)
  have hbeq : (fields[i] == y.addr) = false := beq_false_of_ne hne
  rw [count_take_succ_eq y.addr fields hi, hbeq]
  simp

public theorem incChildrenObjs_step_hit {fields : List (BitVec 64)} {childObjs : List LcnfObj}
    (hwf : ∀ y ∈ childObjs, y.Wf)
    (hnodup : (childObjs.map LcnfObj.addr).Nodup)
    (hbound : ∀ y ∈ childObjs, 0 < y.rc.toInt →
      y.rc.toInt + (List.count y.addr fields : Int) < 2147483648)
    {i j : Nat} (hi : i < fields.length) (hj : j < childObjs.length)
    (haddr : childObjs[j].addr = fields[i]) :
    let cur := incChildrenObjs (fields.take i) childObjs
    have hjCur : j < cur.length := by simpa [cur, incChildrenObjs] using hj
    cur.set j (cur[j].withRc (incRcVal cur[j].rc)) =
      incChildrenObjs (fields.take (i + 1)) childObjs := by
  intro cur hjCur
  apply List.ext_getElem
  · simp [cur, incChildrenObjs]
  · intro m hm1 hm2
    have hm : m < childObjs.length := by simpa [cur, incChildrenObjs] using hm1
    simp only [cur, List.getElem_set, incChildrenObjs, List.getElem_map]
    split
    · rename_i hmj
      subst hmj
      have hyWf := hwf childObjs[j] (List.getElem_mem hj)
      by_cases hpos : 0 < childObjs[j].rc.toInt
      · have hnat := arr_wf_rc_bounds hyWf hpos
        have hb := hbound childObjs[j] (List.getElem_mem hj) hpos
        have hcnt1 := count_take_succ_eq childObjs[j].addr fields hi
        have hbeq : (fields[i] == childObjs[j].addr) = true := beq_iff_eq.mpr haddr.symm
        rw [hbeq] at hcnt1
        have hcle := count_take_le childObjs[j].addr fields (i + 1)
        have hyInt : childObjs[j].rc.toInt = (childObjs[j].rc.toNat : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
        have hlt231 :
            childObjs[j].rc.toNat + List.count childObjs[j].addr (fields.take (i + 1)) <
              2147483648 := by omega
        have hprevLt :
            childObjs[j].rc.toNat + List.count childObjs[j].addr (fields.take i) <
              2147483647 := by simp at hcnt1; omega
        simp only [hpos, ↓reduceIte, hcnt1]
        have hbvPos : 0 < (BitVec.ofNat 32
            (childObjs[j].rc.toNat + List.count childObjs[j].addr (fields.take i))).toInt := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          split <;> omega
        have hbvLt : (BitVec.ofNat 32
            (childObjs[j].rc.toNat + List.count childObjs[j].addr (fields.take i))).toInt <
            2147483647 := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          split <;> omega
        dsimp only [incRcVal, LcnfObj.withRc]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hbvPos, hbvLt⟩)]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hmA : childObjs[j].rc.toNat +
            List.count childObjs[j].addr (fields.take i) < 2 ^ 32 := by omega
        have hmB : (1 : Nat) < 2 ^ 32 := by decide
        have hmC : (childObjs[j].rc.toNat +
            List.count childObjs[j].addr (fields.take i)) + 1 < 2 ^ 32 := by omega
        have hmD : childObjs[j].rc.toNat +
            (List.count childObjs[j].addr (fields.take i) + 1) < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hmA, Nat.mod_eq_of_lt hmB,
          Nat.mod_eq_of_lt hmC, Nat.mod_eq_of_lt hmD]
        omega
      · have h0 : childObjs[j].rc.toInt = 0 := by have := hyWf.2.2.1; omega
        have hrc0 : childObjs[j].rc = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          have hlt32 := childObjs[j].rc.isLt
          rw [BitVec.toInt_eq_toNat_cond] at h0
          split at h0 <;> simp at * <;> omega
        simp only [hpos, false_and, ↓reduceIte, incRcVal, withRc_self]
    · rename_i hne
      have had : childObjs[m].addr ≠ childObjs[j].addr := by
        intro heqa
        have hm' : m < (childObjs.map LcnfObj.addr).length := by simp [hm]
        have hj' : j < (childObjs.map LcnfObj.addr).length := by simp [hj]
        have heq := (hnodup.getElem_inj (i := m) (j := j) (hi := hm') (hj := hj')).mp
          (by rw [List.getElem_map, List.getElem_map]; exact heqa)
        exact hne heq.symm
      have hne2 : fields[i] ≠ childObjs[m].addr := by rw [← haddr]; exact had.symm
      have hbeq : (fields[i] == childObjs[m].addr) = false := beq_false_of_ne hne2
      rw [count_take_succ_eq childObjs[m].addr fields hi, hbeq]
      simp

public theorem incChildrenObjs_rc_ne_one {fields : List (BitVec 64)} {childObjs : List LcnfObj}
    (hwf : ∀ y ∈ childObjs, y.Wf)
    (hbound : ∀ y ∈ childObjs, 0 < y.rc.toInt →
      y.rc.toInt + (List.count y.addr fields : Int) < 2147483648)
    {v : BitVec 64} (hvMem : v ∈ fields) {z : LcnfObj}
    (hzMem : z ∈ incChildrenObjs fields childObjs) (hzAddr : z.addr = v) : z.rc ≠ 1#32 := by
  simp only [incChildrenObjs, List.mem_map] at hzMem
  rcases hzMem with ⟨y, hy, rfl⟩
  have hyWf := hwf y hy
  by_cases hpos : 0 < y.rc.toInt
  · simp only [hpos, ↓reduceIte, LcnfObj.withRc] at hzAddr ⊢
    have hnat := arr_wf_rc_bounds hyWf hpos
    have hb := hbound y hy hpos
    have hyInt : y.rc.toInt = (y.rc.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hcntPos : 1 ≤ List.count y.addr fields :=
      Nat.succ_le_of_lt (List.count_pos_iff.mpr (hzAddr ▸ hvMem))
    have hlt231 : y.rc.toNat + List.count y.addr fields < 2147483648 := by omega
    intro h1
    have h1n := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1n
    have h1r : (1#32 : BitVec 32).toNat = 1 := rfl
    omega
  · simp only [hpos, ↓reduceIte]
    intro h1
    have h0 : y.rc.toInt = 0 := by have := hyWf.2.2.1; omega
    rw [h1] at h0; revert h0; decide

public theorem arr_cow_closed_bound {arrObj : LcnfObj} {objs : List LcnfObj} {k : Nat}
    (hk : k < objs.length) (hobj : objs[k] = arrObj) (hcanon : ArrCanon arrObj)
    (hnotSelf : ¬ arrObj.addr ∈ arrObj.fields) (hclosed : lcnfHeapClosed objs) :
    ∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ objs.eraseIdx k, y.addr = f := by
  intro f hfMem hf0
  have hcf : f ∈ arrObj.childFields := by
    simp only [LcnfObj.childFields, hcanon.2.2.2.2.2.1]
    simp [hfMem]
  obtain ⟨y, hyMem, hyAddr⟩ := hclosed arrObj (hobj ▸ List.getElem_mem hk) f hcf hf0
  have hne : y.addr ≠ objs[k].addr := by
    intro heq
    have had : arrObj.addr = f := by rw [← hobj, ← heq, hyAddr]
    exact hnotSelf (had ▸ hfMem)
  exact ⟨y, mem_eraseIdx_of_addr_ne hk hyMem hne, hyAddr⟩

public theorem arr_r2_dec_in_bounds {rt : BitVec 64} {arrObj : LcnfObj} {objs : List LcnfObj}
    {k : Nat} {st st1 : RtC0State} {rObj : LcnfObj} {mid1 mid2 : List LcnfObj}
    {old : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k < objs.length) (hobj : objs[k] = arrObj) (hcanon : ArrCanon arrObj)
    (hnotSelf : ¬ arrObj.addr ∈ arrObj.fields)
    (hwfObjs : ∀ o ∈ objs, o.Wf) (hclosed : lcnfHeapClosed objs)
    (hrc1Ok : arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
      ∀ o2 ∈ rObj :: objs.eraseIdx k, o2.addr = old → o2.rc = 1#32 →
        (rObj :: objs.eraseIdx k).length ≤ st.workCap ∧
          lcnfHeapClosed (rObj :: objs.eraseIdx k) ∧ RcSound old (rObj :: objs.eraseIdx k))
    (hbound : arrObj.rc ≠ 1#32 → ∀ y ∈ objs.eraseIdx k,
      0 < y.rc.toInt → y.rc.toInt + (List.count y.addr arrObj.fields : Int) < 2147483648)
    (holdMem : old ∈ arrObj.fields) (hcanR : ArrCanon rObj)
    (hpr1 : st1.PreservesMeta st)
    (hm1 : arrObj.rc = 1#32 → mid1 = objs.eraseIdx k)
    (hm2 : arrObj.rc ≠ 1#32 →
      mid1 = (incChildrenObjs arrObj.fields (objs.eraseIdx k)).insertIdx k
        (arrObj.withRc (decNonExclRc arrObj.rc)))
    (hmid2 : mid2 = rObj :: mid1) (_hm : (rtC0Inv rt st1 ⋆ lcnfHeap mid2 ⋆ R) m)
    (hold0 : old ≠ 0#64) (hold1 : (old &&& 1#64) = 0#64) :
    (∀ o ∈ mid2, o.Wf) ∧
      ∃ obj ∈ mid2, obj.addr = old ∧
        (obj.rc = 1#32 → mid2.length ≤ st1.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) := by
  have hwfArr := hwfObjs arrObj (hobj ▸ List.getElem_mem hk)
  have hwfMid1 : ∀ o ∈ mid1, o.Wf := by
    intro o ho
    by_cases hrc1 : arrObj.rc = 1#32
    · rw [hm1 hrc1] at ho
      exact hwfObjs o (mem_of_mem_eraseIdx_arr ho)
    · rw [hm2 hrc1] at ho
      rcases (List.mem_insertIdx
        (by simp [incChildrenObjs, List.length_eraseIdx, hk]; omega)).mp ho with rfl | hinc
      · exact arrObj_wf_decNonExclRc hwfArr hrc1
      · have hinc' : o ∈ incChildrenObjs (arrObj.fields.take arrObj.fields.length)
            (objs.eraseIdx k) := by simpa [List.take_length] using hinc
        exact incChildrenObjs_wf
          (fun y hy => hwfObjs y (mem_of_mem_eraseIdx_arr hy))
          (hbound hrc1) arrObj.fields.length o hinc'
  have hwfMid2 : ∀ o ∈ mid2, o.Wf := by
    intro o ho
    rw [hmid2] at ho
    rcases List.mem_cons.mp ho with rfl | hm1'
    · exact hcanR.wf
    · exact hwfMid1 o hm1'
  refine ⟨hwfMid2, ?_⟩
  obtain ⟨y, hyInErase, hyAddr⟩ :=
    arr_cow_closed_bound hk hobj hcanon hnotSelf hclosed old holdMem hold1
  by_cases hrc1 : arrObj.rc = 1#32
  · have hyMid2 : y ∈ mid2 := by
      rw [hmid2, hm1 hrc1]; exact List.mem_cons_of_mem _ hyInErase
    refine ⟨y, hyMid2, hyAddr, fun hyRc => ?_⟩
    have hwc : st1.workCap = st.workCap := by simp [RtC0State.workCap, hpr1.2.2.2.2.2.1]
    rw [hwc]
    have hyMid2' : y ∈ rObj :: objs.eraseIdx k := List.mem_cons_of_mem _ hyInErase
    have hspec := hrc1Ok hrc1 hold0 hold1 y hyMid2' hyAddr hyRc
    rw [hmid2, hm1 hrc1]
    exact hspec
  · let z := if 0 < y.rc.toInt
      then y.withRc (BitVec.ofNat 32 (y.rc.toNat + List.count y.addr arrObj.fields)) else y
    have hzInc : z ∈ incChildrenObjs arrObj.fields (objs.eraseIdx k) := by
      simp only [incChildrenObjs, List.mem_map]
      exact ⟨y, hyInErase, rfl⟩
    have hzAddr : z.addr = old := by dsimp only [z]; split <;> exact hyAddr
    have hzMid2 : z ∈ mid2 := by
      rw [hmid2, hm2 hrc1]
      exact List.mem_cons_of_mem _
        ((List.mem_insertIdx
          (by simp [incChildrenObjs, List.length_eraseIdx, hk]; omega)).mpr (Or.inr hzInc))
    have hzne1 : z.rc ≠ 1#32 :=
      incChildrenObjs_rc_ne_one (fun o ho => hwfObjs o (mem_of_mem_eraseIdx_arr ho))
        (hbound hrc1) holdMem hzInc hzAddr
    exact ⟨z, hzMid2, hzAddr, fun h1 => absurd h1 hzne1⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
