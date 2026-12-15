/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared `ByteArray` & `Array` Helpers for `Runtime.Proofs.Containers` (`L3bHelpers`)

Coalesces the live `L3a` (`ByteArray` / RC / byte load-store) and `L3b` (`Array` layout,
allocation, heap-list, child-RC increment, and COW exclusivity) helpers used across
`Runtime.Proofs.Containers.*`.

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem BaCanon.arrSize_lt_64 {o : LcnfObj} (hc : BaCanon o) : o.arrSize < 2 ^ 64 := by
  have h1 := hc.2.2.2.2.2.2.2.1
  have h2 := hc.2.2.2.2.2.2.2.2
  unfold baMaxCap at h2; omega

public theorem RtC0State.workCap_eq_of_preservesMeta {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.workCap = st.workCap :=
  Runtime.Proofs.Lib.workCap_eq_of_preservesMeta h

private theorem ArrCanon.cap_lt_64 {o : LcnfObj} (h : ArrCanon o) : o.cap < 2 ^ 64 := by
  have hc := h.2.2.2.2.2.2.2
  unfold arrMaxCap at hc; omega

public theorem ArrCanon.len_lt_64 {o : LcnfObj} (h : ArrCanon o) :
    o.fields.length < 2 ^ 64 := by
  have := h.2.2.2.2.2.2.1
  have := h.cap_lt_64
  omega

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. `ByteArray` & RC Load/Store Helpers -/

public theorem r2_c0_load_bytes_bv {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i) = some (BitVec.ofNat 8 (bs[i.toNat]'hi).toNat) :=
  r2_load_bytes_bv h hi hlen

public theorem r2_c0_store_bytes_bv {a i : BitVec 64} {bs : List UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes a bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + i) ∧
      (bytes a (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R) (storeMem m i8 (a + i) v) :=
  store_bytes_at_bv v hi hlen hm

public theorem obj_rc_mask_toNat (o : LcnfObj) (hwf : o.Wf) :
    (o.header &&& 4294967295#64).toNat = o.rc.toNat ∧ o.rc.toNat < 2147483648 := by
  have hrcEq := LcnfObj.header_rc o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1
  have h0 := hwf.2.2.1
  have hlt := o.rc.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h0
  refine ⟨?_, by split at h0 <;> omega⟩
  rw [hrcEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]

public theorem ba_load_header_mid {o : LcnfObj} {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ lcnfObjMem o ⋆ R) m) : loadVal m i64 o.addr = some o.header :=
  lcnfObjMem_load_header (by fperm hm)

public theorem ba_load_sz {o : LcnfObj} (hc : BaCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 o.arrSize) :=
  loadVal_cell64 (by fperm (lcnfObjMem_sarray_elim hc hm))

public theorem ba_load_sz_mid {o : LcnfObj} (hc : BaCanon o) {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 o.arrSize) :=
  ba_load_sz hc (R := A ⋆ R) (by fperm hm)

public theorem ba_load_cap_mid {o : LcnfObj} (hc : BaCanon o) {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 16#64) = some (BitVec.ofNat 64 o.cap) :=
  loadVal_cell64 (by fperm (lcnfObjMem_sarray_elim hc (R := A ⋆ R) (by fperm hm)))

/-! ## 2. `Array` Memory, Layout, and Heap-List Helpers -/

public theorem arr_align8_allocBytes (n : Nat) :
    align8 (arrAllocBytes n) = arrAllocBytes n := by unfold arrAllocBytes align8; omega

public theorem arr_allocBytes_fit {cap : BitVec 64} (h : cap.toNat ≤ arrMaxCap) :
    ((24 : BitVec 64) + 8#64 * cap).toNat = arrAllocBytes cap.toNat ∧
      arrAllocBytes cap.toNat ≤ 268435448 := by
  unfold arrMaxCap at h; unfold arrAllocBytes
  exact ⟨by c0_grind, by omega⟩

public theorem mkArrObj_mem_of_parts {p : BitVec 64} {rc : BitVec 32} {cap : Nat}
    {elems : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p (mkArrObj p rc cap elems).header ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 elems.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 cap) ⋆
        array64 (p + 24#64) elems ⋆
        region (p + BitVec.ofNat 64 (24 + 8 * elems.length)) (8 * (cap - elems.length)) ⋆ R) m) :
    (lcnfObjMem (mkArrObj p rc cap elems) ⋆ R) m := by
  have htag : (mkArrObj p rc cap elems).tag = arrayTag := rfl
  rw [lcnfObjMem_array_eq htag]; fperm hm

public theorem mkArrObj_mem_rt_of_parts {rt p : BitVec 64} {st : RtC0State} {rc : BitVec 32}
    {cap : Nat} {elems : List (BitVec 64)} {K H R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p (mkArrObj p rc cap elems).header ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 elems.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 cap) ⋆
        array64 (p + 24#64) elems ⋆
        region (p + BitVec.ofNat 64 (24 + 8 * elems.length)) (8 * (cap - elems.length)) ⋆
        (rtC0Inv rt st ⋆ K ⋆ H ⋆ R)) m) :
    (rtC0Inv rt st ⋆ lcnfObjMem (mkArrObj p rc cap elems) ⋆ K ⋆ H ⋆ R) m := by
  fperm (mkArrObj_mem_of_parts hm)

public theorem ptr_add_24_mul8 (p : BitVec 64) (n : Nat) :
    p + 24#64 + BitVec.ofNat 64 (8 * n) = p + BitVec.ofNat 64 (24 + 8 * n) := by c0_grind

public theorem cell64_merge_region {a v : BitVec 64} {n : Nat} (hfit : 8 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ region (a + 8#64) n ⋆ R) m) :
    (region a (8 + n) ⋆ R) m := by
  have h1 : ((region a 8 ⋆ region (a + 8#64) n) ⋆ R) m := fperm!%
    (sep_mono (fun _ h => cell64_to_region h)
      (fperm!% hm : (cell64 a v ⋆ (region (a + 8#64) n ⋆ R)) m))
  rw [region_merge_eq (a := a) (n1 := 8) (n2 := n) rfl hfit] at h1
  exact h1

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
      ext m; constructor <;> (intro h; fperm h)

public theorem mem_of_mem_eraseIdx_arr {α : Type _} {xs : List α} {i : Nat} {a : α}
    (h : a ∈ xs.eraseIdx i) : a ∈ xs := by
  rw [List.eraseIdx_eq_take_drop_succ] at h
  rcases List.mem_append.mp h with ht | hd
  · exact List.mem_of_mem_take ht
  · exact List.mem_of_mem_drop hd

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (eraseIdx_set_eq_self list_set_eq_map_of_nodup)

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

/-! ## 3. Child-RC Increment & COW Heap Closure Helpers -/

private theorem arr_wf_rc_bounds {o : LcnfObj} (hwf : o.Wf) (hrc : 0 < o.rc.toInt) :
    1 ≤ o.rc.toNat ∧ o.rc.toNat < 2147483648 := by
  have h1 := hwf.2.2.1
  rw [BitVec.toInt_eq_toNat_cond] at hrc h1
  split at hrc <;> omega

private theorem withRc_self (o : LcnfObj) : o.withRc o.rc = o := by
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
        have hbv : BitVec.ofNat 32 y.rc.toNat = y.rc := by wnf_omega
        rw [hbv, withRc_self]
      · simp only [hpos, ↓reduceIte]
    · exact ih (fun z hz => hwf z (List.mem_cons_of_mem y hz))

private theorem arrObj_wf_decNonExclRc {o : LcnfObj} (hwf : o.Wf) (hne1 : o.rc ≠ 1#32) :
    (o.withRc (decNonExclRc o.rc)).Wf := by
  refine RtCommon.lcnfObjWf_withRc hwf ?_
  by_cases hgt : (1 : Int) < o.rc.toInt
  · simp only [decNonExclRc, hgt, ↓reduceIte]
    have hnat := arr_wf_rc_bounds hwf (by omega)
    have hsub : (o.rc - 1#32).toNat = o.rc.toNat - 1 := by c0_grind
    rw [BitVec.toInt_eq_toNat_cond, hsub]; split <;> omega
  · simp only [decNonExclRc, hgt, ↓reduceIte]; exact hwf.2.2.1

private theorem count_take_le {α : Type _} [BEq α] (a : α) (xs : List α) (i : Nat) :
    List.count a (xs.take i) ≤ List.count a xs := by
  have hcnt := congrArg (List.count a) (List.take_append_drop i xs)
  rw [List.count_append] at hcnt; omega

private theorem count_take_succ_eq {α : Type _} [BEq α] [LawfulBEq α] (a : α) (xs : List α)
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
    intro heq; rw [heq] at hskip
    rcases hskip with h0 | h1
    · exact hyWf.1 h0
    · exact h1 (bv64_and1_zero_of_mod8 hyWf.2.1)
  rw [count_take_succ_eq y.addr fields hi, beq_false_of_ne hne]; simp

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
  apply List.ext_getElem (by simp [cur, incChildrenObjs])
  intro m hm1 hm2
  have hm : m < childObjs.length := by simpa [cur, incChildrenObjs] using hm1
  simp only [cur, List.getElem_set, incChildrenObjs, List.getElem_map]
  split
  · rename_i hmj; subst hmj
    have hyWf := hwf childObjs[j] (List.getElem_mem hj)
    by_cases hpos : 0 < childObjs[j].rc.toInt
    · have hnat := arr_wf_rc_bounds hyWf hpos
      have hb := hbound childObjs[j] (List.getElem_mem hj) hpos
      have hcnt1 := count_take_succ_eq childObjs[j].addr fields hi
      rw [beq_iff_eq.mpr haddr.symm] at hcnt1
      have hcle := count_take_le childObjs[j].addr fields (i + 1)
      have hyInt : childObjs[j].rc.toInt = (childObjs[j].rc.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have hprevLt :
          childObjs[j].rc.toNat + List.count childObjs[j].addr (fields.take i) < 2147483647 := by
        simp at hcnt1; omega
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
      congr 1; wnf_omega
    · have h0 : childObjs[j].rc.toInt = 0 := by have := hyWf.2.2.1; omega
      have hrc0 : childObjs[j].rc = 0#32 := by
        have := childObjs[j].rc.isLt
        rw [BitVec.toInt_eq_toNat_cond] at h0; split at h0 <;> wnf_omega
      simp only [hpos, false_and, ↓reduceIte, incRcVal, withRc_self]
  · rename_i hne
    have had : childObjs[m].addr ≠ childObjs[j].addr := fun heqa => by
      have hm' : m < (childObjs.map LcnfObj.addr).length := by simp [hm]
      have hj' : j < (childObjs.map LcnfObj.addr).length := by simp [hj]
      exact hne ((hnodup.getElem_inj (i := m) (j := j) (hi := hm') (hj := hj')).mp
        (by rw [List.getElem_map, List.getElem_map]; exact heqa)).symm
    rw [count_take_succ_eq childObjs[m].addr fields hi,
      beq_false_of_ne (by rw [← haddr]; exact had.symm)]
    simp

private theorem incChildrenObjs_rc_ne_one {fields : List (BitVec 64)} {childObjs : List LcnfObj}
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
    intro h1
    have h1n := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1n
    have : (1#32 : BitVec 32).toNat = 1 := rfl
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
  have hcf : f ∈ arrObj.childFields := by simp [LcnfObj.childFields, hcanon.2.2.2.2.2.1, hfMem]
  obtain ⟨y, hyMem, hyAddr⟩ := hclosed arrObj (hobj ▸ List.getElem_mem hk) f hcf hf0
  refine ⟨y, mem_eraseIdx_of_addr_ne hk hyMem fun heq => ?_, hyAddr⟩
  exact hnotSelf ((show arrObj.addr = f by rw [← hobj, ← heq, hyAddr]) ▸ hfMem)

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
    · rw [hm1 hrc1] at ho; exact hwfObjs o (mem_of_mem_eraseIdx_arr ho)
    · rw [hm2 hrc1] at ho
      rcases (List.mem_insertIdx
        (by simp [incChildrenObjs, List.length_eraseIdx, hk]; omega)).mp ho with rfl | hinc
      · exact arrObj_wf_decNonExclRc hwfArr hrc1
      · exact incChildrenObjs_wf
          (fun y hy => hwfObjs y (mem_of_mem_eraseIdx_arr hy))
          (hbound hrc1) arrObj.fields.length o (by simpa [List.take_length] using hinc)
  have hwfMid2 : ∀ o ∈ mid2, o.Wf := fun o ho => by
    rw [hmid2] at ho
    rcases List.mem_cons.mp ho with rfl | hm1'
    · exact hcanR.wf
    · exact hwfMid1 o hm1'
  refine ⟨hwfMid2, ?_⟩
  obtain ⟨y, hyInErase, hyAddr⟩ :=
    arr_cow_closed_bound hk hobj hcanon hnotSelf hclosed old holdMem hold1
  by_cases hrc1 : arrObj.rc = 1#32
  · refine ⟨y, by rw [hmid2, hm1 hrc1]; exact List.mem_cons_of_mem _ hyInErase, hyAddr,
      fun hyRc => ?_⟩
    rw [show st1.workCap = st.workCap by simp [RtC0State.workCap, hpr1.2.2.2.2.2.1],
      hmid2, hm1 hrc1]
    exact hrc1Ok hrc1 hold0 hold1 y (List.mem_cons_of_mem _ hyInErase) hyAddr hyRc
  · let z := if 0 < y.rc.toInt
      then y.withRc (BitVec.ofNat 32 (y.rc.toNat + List.count y.addr arrObj.fields)) else y
    have hzInc : z ∈ incChildrenObjs arrObj.fields (objs.eraseIdx k) :=
      List.mem_map.mpr ⟨y, hyInErase, rfl⟩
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
