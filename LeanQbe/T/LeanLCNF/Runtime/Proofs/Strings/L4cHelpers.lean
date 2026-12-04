/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Shared `Strings` L4c Helpers (`Runtime.Proofs.Strings.L4cHelpers`)

Shared list-representation, UTF-8, heap focus/set, FrameCalc array/ByteArray assembly,
reference-count update (`incObjList` / `addRcObjList`), and `Γ`-parametric
`r2_inc_obj` / `r2_dec_obj` call wrappers used across the `6` `L4c` leaf proofs
(`lcnf_string_to_list`, `lcnf_string_mk`, `lcnf_ba_data`, `lcnf_array_mk`,
`lcnf_array_to_list`, `lcnf_array_replicate`).

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Pure BitVec, List, and UTF-8 Helpers -/

public theorem bv64_one_and1_ne_zero : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide

public theorem bv64_sext1_toNat : (BitVec.signExtend 64 1#32 : BitVec 64).toNat = 1 := by decide

public theorem r2b_listConsHeaderWord_eq :
    (72620647070564353 : BitVec 64) = listConsHeaderWord := by
  decide

public theorem bv64_toNat_ofNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_mul8_ofNat (k : Nat) :
    (8 : BitVec 64) * BitVec.ofNat 64 k = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

public theorem bv64_add16_assoc (a : BitVec 64) : (a + 8#64) + 8#64 = a + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
  omega

public theorem bv_box_u8_eq (b : UInt8) :
    ((BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) <<< (BitVec.signExtend 64 1#32)) ||| 1#64) =
      boxNat b.toNat := by
  have h1 : (BitVec.signExtend 64 1#32 : BitVec 64).toNat = 1 := by decide
  rw [BitVec.shiftLeft_eq', h1]
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hbit : ∀ k : Nat, (2 * k) ||| 1 = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show 1 / 2 = 0 by decide, show (2 * k) / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega]
  apply BitVec.eq_of_toNat_eq
  simp only [boxNat, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (1 : Nat) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * b.toNat + 1 < 2 ^ 64),
    show b.toNat * 2 ^ 1 = 2 * b.toNat by omega]
  exact hbit b.toNat

public theorem list_drop_pred_cons {α : Type _} (xs : List α) {k : Nat}
    (hk0 : 0 < k) (hk : k ≤ xs.length) :
    xs.drop (k - 1) = xs[k - 1] :: xs.drop k := by
  have hk' : k - 1 < xs.length := by omega
  have heq : xs.drop (k - 1) = xs[k - 1] :: xs.drop (k - 1 + 1) :=
    List.drop_eq_getElem_cons hk'
  have h1 : k - 1 + 1 = k := by omega
  rwa [h1] at heq

public theorem list_replicate_snoc {α : Type _} (n : Nat) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

public theorem list_pairwise_ne_getElem {α : Type _} :
    ∀ {xs : List α}, xs.Pairwise (· ≠ ·) → ∀ {i j : Nat}
      (hi : i < xs.length) (hj : j < xs.length), i ≠ j → xs[i] ≠ xs[j]
  | _ :: _xs, .cons hhd _, 0, _j + 1, _, hj, _ => fun hEq =>
    hhd _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hEq
  | _ :: _xs, .cons hhd _, _i + 1, 0, hi, _, _ => fun hEq =>
    hhd _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hEq.symm
  | _ :: _xs, .cons _ htl, _i + 1, _j + 1, hi, hj, hij =>
    list_pairwise_ne_getElem htl (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      (fun h => hij (congrArg Nat.succ h))

public theorem list_map_addr_eq_set {objs : List LcnfObj}
    (hnodup : (objs.map LcnfObj.addr).Nodup) {i : Nat} (hi : i < objs.length)
    (p : LcnfObj → Prop) [DecidablePred p] (f : LcnfObj → LcnfObj)
    (hp : p objs[i]) :
    objs.map (fun o => if o.addr = objs[i].addr ∧ p o then f o else o) =
      objs.set i (f objs[i]) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < objs.length := by simp at hj1; exact hj1
    simp only [List.getElem_map, List.getElem_set]
    by_cases hij : i = j
    · subst hij
      simp [hp]
    · have hne : objs[j].addr ≠ objs[i].addr := by
        have h := list_pairwise_ne_getElem hnodup
          (i := j) (j := i) (by simp; exact hj) (by simp; exact hi) (Ne.symm hij)
        simpa [List.getElem_map] using h
      rw [ite_eq_right (by simp [hne]), ite_eq_right hij]

public theorem utf8DecodeFrom_step {bs : List UInt8} {idx : Nat} (h : idx < bs.length) :
    utf8DecodeFrom bs idx =
      ((utf8DecodeCpAt bs idx <<< 1) ||| 1#64) ::
        utf8DecodeFrom bs (idx + utf8DecodeStepAt bs idx) := by
  conv => lhs; unfold utf8DecodeFrom
  rw [dite_eq_left h]

public theorem utf8DecodeFrom_end {bs : List UInt8} {idx : Nat} (h : ¬ idx < bs.length) :
    utf8DecodeFrom bs idx = [] := by
  conv => lhs; unfold utf8DecodeFrom
  rw [dite_eq_right h]

public theorem utf8LenNat_ge1 (cp : Nat) : 1 ≤ utf8LenNat cp := by
  unfold utf8LenNat; split <;> first | omega | (split <;> first | omega | (split <;> omega))

public theorem utf8LenNat_le4 (cp : Nat) : utf8LenNat cp ≤ 4 := by
  unfold utf8LenNat; split <;> first | omega | (split <;> first | omega | (split <;> omega))

public theorem utf8EncodeList_append (xs ys : List (BitVec 64)) :
    utf8EncodeList (xs ++ ys) = utf8EncodeList xs ++ utf8EncodeList ys := by
  induction xs with
  | nil => simp [utf8EncodeList]
  | cons x xs ih => simp [utf8EncodeList, ih, List.append_assoc]

public theorem utf8EncodeList_single (hd : BitVec 64) :
    utf8EncodeList [hd] = utf8EncodeBytes ((hd >>> 1) &&& 0xffffffff#64).toNat := by
  simp [utf8EncodeList]

public theorem utf8EncodeList_len_ge (xs : List (BitVec 64)) :
    xs.length ≤ (utf8EncodeList xs).length := by
  induction xs with
  | nil => simp [utf8EncodeList]
  | cons x xs ih =>
    simp only [utf8EncodeList, List.length_cons, List.length_append, utf8EncodeBytes_length]
    have := utf8LenNat_ge1 ((x >>> 1) &&& 0xffffffff#64).toNat
    omega

/-! ## 2. List-in-Heap, Load/Store, and Separation Helpers -/

public theorem exclListMem_and1 {p : BitVec 64} {xs : List (BitVec 64)} {os : List LcnfObj}
    (h : ExclListMem p xs os) :
    ((p &&& 1#64) = 0#64 →
      ∃ hd tl nxt o restO, xs = hd :: tl ∧ os = o :: restO ∧
        o = mkListConsObj p 1#32 hd nxt ∧ p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧
        ExclListMem nxt tl restO) ∧
    ((p &&& 1#64) ≠ 0#64 → p = 1#64 ∧ xs = [] ∧ os = []) := by
  cases h with
  | nil =>
    exact ⟨fun hz => absurd hz bv64_one_and1_ne_zero, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | @cons _ hd nxt tl o restO ho hp0 hp8 htl =>
    have h0 := bv64_and1_zero_of_mod8 hp8
    exact ⟨fun _ => ⟨hd, tl, nxt, o, restO, rfl, rfl, ho, hp0, hp8, htl⟩,
      fun hne => absurd h0 hne⟩

public theorem isListInHeap_and1 {objs : List LcnfObj} {p : BitVec 64} {xs : List (BitVec 64)}
    (h : IsListInHeap objs p xs) :
    ((p &&& 1#64) = 0#64 →
      ∃ hd tl nxt node, xs = hd :: tl ∧ node ∈ objs ∧ node.addr = p ∧
        ListConsCanon node ∧ node.fields = [hd, nxt] ∧ IsListInHeap objs nxt tl) ∧
    ((p &&& 1#64) ≠ 0#64 → p = 1#64 ∧ xs = []) := by
  cases h with
  | nil =>
    exact ⟨fun hz => absurd hz bv64_one_and1_ne_zero, fun _ => ⟨rfl, rfl⟩⟩
  | @cons _ hd nxt tl node hmem ha hc hf hp0 htl =>
    exact ⟨fun _ => ⟨hd, tl, nxt, node, rfl, hmem, ha, hc, hf, htl⟩,
      fun hne => absurd hp0 hne⟩

@[c0_load] public theorem r2b_c0_load_cell64_raw8 {a v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ R) m) :
    loadVal m i64 (a + 8) = some v1 := by
  have hm' : (cell64 (a + 8#64) v1 ⋆ (cell64 a v0 ⋆ cell64 (a + 16#64) v2 ⋆ R)) m := by
    framecalc [-FC.cell64_eq_bytes]
  exact loadVal_cell64 hm'

@[c0_load] public theorem r2b_c0_load_cell64_raw16 {a v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ R) m) :
    loadVal m i64 (a + 16) = some v2 := by
  have hm' : (cell64 (a + 16#64) v2 ⋆ (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ R)) m := by
    framecalc [-FC.cell64_eq_bytes]
  exact loadVal_cell64 hm'

public theorem wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a v0 : BitVec 64} (v : Val i64) {R : Mem 64 → Prop} {k : Expr Val Cont rs} {m : Mem 64}
    (hm : (cell64 a v0 ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (Arg.imm (t := i64) v) (Arg.var (t := i64) a) k) m :=
  wp_store_sep (by simpa only [Arg.val_var, Arg.val_imm] using store_cell64 v hm) hk

public theorem wp_store64_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a v0 v : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs} {m : Mem 64}
    (hm : (cell64 a v0 ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (Arg.var (t := i64) v) (Arg.var (t := i64) a) k) m :=
  wp_store_sep (by simpa only [Arg.val_var] using store_cell64 v hm) hk

public theorem r2b_mkArrObj_mem_of_parts {p : BitVec 64} {rc : BitVec 32} {cap : Nat}
    {elems : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p (mkArrObj p rc cap elems).header ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 elems.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 cap) ⋆
        array64 (p + 24#64) elems ⋆
        region (p + BitVec.ofNat 64 (24 + 8 * elems.length)) (8 * (cap - elems.length)) ⋆ R) m) :
    (lcnfObjMem (mkArrObj p rc cap elems) ⋆ R) m := by
  have htag : (mkArrObj p rc cap elems).tag = arrayTag := rfl
  rw [lcnfObjMem_array_eq htag]
  dsimp only [mkArrObj]
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

public theorem mkArrObj_mem_of_filled {arr : BitVec 64} {len : Nat}
    {elems : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : elems.length = len)
    (hm : (cell64 arr arrHeaderWord ⋆ cell64 (arr + 8#64) (BitVec.ofNat 64 len) ⋆
      cell64 (arr + 16#64) (BitVec.ofNat 64 len) ⋆ array64 (arr + 24#64) elems ⋆
      region ((arr + 24#64) + BitVec.ofNat 64 (8 * elems.length)) (8 * (len - elems.length)) ⋆
      R) m) :
    (lcnfObjMem (mkArrObj arr (1#32) len elems) ⋆ R) m := by
  rw [lcnfObjMem_array_eq (o := mkArrObj arr (1#32) len elems) rfl]
  simp only [mkArrObj, hlen]
  have hzero : 8 * (len - len) = 0 := by omega
  have hzeroE : 8 * (len - elems.length) = 0 := by omega
  rw [hzeroE, region_zero, Std.ExtHashMap.sep_emp] at hm
  rw [hzero, region_zero, Std.ExtHashMap.sep_emp]
  have hhdr : (mkArrObj arr (1#32) len elems).header = arrHeaderWord :=
    mkArrObj_header arr len elems
  simp only [mkArrObj] at hhdr
  rw [hhdr]
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

public theorem r2b_listCons_load8 {o : LcnfObj} (hc : ListConsCanon o) {hd nxt : BitVec 64}
    (hf : o.fields = [hd, nxt]) {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some hd := by
  obtain ⟨h1, n1, hf1, hmem⟩ := lcnfObjMem_listCons_eq hc
  rw [hf] at hf1
  injection hf1 with heq1 heq2
  subst heq1
  rw [hmem] at hm
  have hm' : (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) hd ⋆
      cell64 (o.addr + 16#64) n1 ⋆ R) m := by
    framecalc [-FC.cell64_eq_bytes]
  exact r2b_c0_load_cell64_raw8 hm'

public theorem r2b_listCons_load16 {o : LcnfObj} (hc : ListConsCanon o) {hd nxt : BitVec 64}
    (hf : o.fields = [hd, nxt]) {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 16#64) = some nxt := by
  obtain ⟨h1, n1, hf1, hmem⟩ := lcnfObjMem_listCons_eq hc
  rw [hf] at hf1
  injection hf1 with heq1 heq2
  injection heq2 with heq3 _
  subst heq1; subst heq3
  rw [hmem] at hm
  have hm' : (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) hd ⋆
      cell64 (o.addr + 16#64) nxt ⋆ R) m := by
    framecalc [-FC.cell64_eq_bytes]
  exact r2b_c0_load_cell64_raw16 hm'

public theorem l4c_ba_load_sz {o : LcnfObj} (hc : BaCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 o.scalarData.length) := by
  have hs := lcnfObjMem_sarray_elim hc hm
  have hars : o.arrSize = o.scalarData.length := hc.2.2.2.2.2.2.1
  rw [hars] at hs
  have hm' : (cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.scalarData.length) ⋆
      (cell64 o.addr o.header ⋆ cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
        bytes (o.addr + 24#64) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
          (baAllocBytes o.cap - (24 + o.scalarData.length)) ⋆ R)) m := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  exact loadVal_cell64 hm'

public theorem l4c_ba_sarray_bytes {o : LcnfObj} (hc : BaCanon o) :
    lcnfObjMem o =
      (bytes (o.addr + 24#64) o.scalarData ⋆
        (cell64 o.addr o.header ⋆
          cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
          cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
          region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
            (baAllocBytes o.cap - (24 + o.scalarData.length)))) := by
  rw [lcnfObjMem_sarray_eq hc.2.2.2.2.2.1]
  have htb : o.totalBytes = baAllocBytes o.cap := by
    unfold LcnfObj.totalBytes baAllocBytes
    simp [hc.2.2.2.2.2.1, hc.2.2.2.2.1, sarrayTag, arrayTag]
  rw [htb]
  ac_rfl

public theorem lcnfHeap_focus_elem {objs : List LcnfObj} {o : LcnfObj} {k : Nat}
    (hk : k < objs.length) (hobj : objs[k] = o) :
    lcnfHeap objs =
      (lcnfObjMem o ⋆ (lcnfHeap (objs.take k) ⋆ lcnfHeap (objs.drop (k + 1)))) := by
  rw [lcnfHeap_focus objs hk, hobj]

public theorem lcnfHeap_focus_obj {objs : List LcnfObj} {o : LcnfObj} (ho : o ∈ objs) :
    ∃ i, ∃ (hi : i < objs.length), objs[i] = o ∧
      lcnfHeap objs = lcnfObjMem o ⋆ (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1))) := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ho
  have hf := lcnfHeap_focus objs hi
  rw [heq] at hf
  exact ⟨i, hi, heq, hf⟩

public theorem lcnfHeap_set_focus {objs : List LcnfObj} {o' : LcnfObj} {i : Nat}
    (hi : i < objs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o' ⋆ (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1))) ⋆ R) m) :
    (lcnfHeap (objs.set i o') ⋆ R) m := by
  rw [lcnfHeap_set objs hi o']
  exact hm

public theorem store_array64_snoc_step {arr : BitVec 64} {len : Nat}
    {filled : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : filled.length < len) (hle : 8 * (len - filled.length) ≤ 2 ^ 64)
    (hm : (array64 (arr + 24#64) filled ⋆
      region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)) (8 * (len - filled.length)) ⋆
      R) m) :
    let p := (arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)
    storeOk m i64 p ∧
      (array64 (arr + 24#64) (filled ++ [v]) ⋆
        region ((arr + 24#64) + BitVec.ofNat 64 (8 * (filled ++ [v]).length))
          (8 * (len - (filled ++ [v]).length)) ⋆
        R) (storeMem m i64 p v) := by
  have hmReg : (region ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length))
      (8 * (len - filled.length)) ⋆ (array64 (arr + 24#64) filled ⋆ R)) m := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  obtain ⟨w, hmCell⟩ := region_pop_cell64 (by omega) hle hmReg
  have hmCell' : (cell64 ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)) w ⋆
      (region (((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)) + 8#64)
        (8 * (len - filled.length) - 8) ⋆ array64 (arr + 24#64) filled ⋆ R)) m := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  obtain ⟨hstOk, hmStored⟩ := store_cell64 v hmCell'
  refine ⟨hstOk, ?_⟩
  have h1 : (array64 (arr + 24#64) (filled ++ [v]) ⋆
      region (((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)) + 8#64)
        (8 * (len - filled.length) - 8) ⋆ R) (storeMem m i64
          ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)) v) := by
    rw [array64_append (arr + 24#64) filled [v], array64_cons, array64_nil,
      Std.ExtHashMap.sep_emp]
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  have hptr : ((arr + 24#64) + BitVec.ofNat 64 (8 * filled.length)) + 8#64 =
      (arr + 24#64) + BitVec.ofNat 64 (8 * (filled ++ [v]).length) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]
  have hrem : 8 * (len - filled.length) - 8 = 8 * (len - (filled ++ [v]).length) := by
    simp; omega
  rw [hptr, hrem] at h1
  exact h1

/-! ## 3. RC, `incObjList`, `addRcObjList`, and `Γ`-Parametric Call Wrappers -/

public theorem bv32_toNat_of_nonneg (x : BitVec 32) (h : 0 ≤ x.toInt) :
    x.toNat < 2147483648 ∧ x.toInt = ↑x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  by_cases hlt : 2 * x.toNat < 2 ^ 32
  · rw [ite_eq_left hlt]
    exact ⟨by omega, rfl⟩
  · rw [ite_eq_right hlt] at h
    have hbd : x.toNat < 2 ^ 32 := x.isLt
    omega

public theorem bv32_nonneg_of_toNat_lt (x : BitVec 32) (hlt : x.toNat < 2147483648) :
    0 ≤ x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  omega

public theorem incRcVal_nonneg (rc : BitVec 32) (h : 0 ≤ rc.toInt) :
    0 ≤ (incRcVal rc).toInt := by
  unfold incRcVal
  by_cases hlt : 0 < rc.toInt ∧ rc.toInt < 2147483647
  · rw [ite_eq_left hlt]
    have ⟨_, hto⟩ := bv32_toNat_of_nonneg rc h
    apply bv32_nonneg_of_toNat_lt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right hlt]
    exact h

public theorem lcnfObj_withRc_wf {o : LcnfObj} (hwf : o.Wf) {rc' : BitVec 32}
    (hrc : 0 ≤ rc'.toInt) : (o.withRc rc').Wf := by
  rcases hwf with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10⟩
  simp only [LcnfObj.Wf, LcnfObj.withRc, LcnfObj.totalBytes] at h7 h8 h9 h10 ⊢
  exact ⟨h1, h2, hrc, h4, h5, h6, h7, h8, h9, h10⟩

public theorem incObjList_wf (v : BitVec 64) {objs : List LcnfObj}
    (hwf : ∀ o ∈ objs, o.Wf) : ∀ o ∈ incObjList v objs, o.Wf := by
  unfold incObjList
  by_cases hv : v = 0#64 ∨ v &&& 1#64 ≠ 0#64
  · rw [ite_eq_left hv]; exact hwf
  · rw [ite_eq_right hv]
    intro o ho
    rw [List.mem_map] at ho
    rcases ho with ⟨x, hx, rfl⟩
    by_cases ha : x.addr = v
    · rw [ite_eq_left ha]
      exact lcnfObj_withRc_wf (hwf x hx) (incRcVal_nonneg x.rc (hwf x hx).2.2.1)
    · rw [ite_eq_right ha]
      exact hwf x hx

public theorem incElemsList_wf (xs : List (BitVec 64)) {objs : List LcnfObj}
    (hwf : ∀ o ∈ objs, o.Wf) : ∀ o ∈ incElemsList xs objs, o.Wf := by
  induction xs generalizing objs with
  | nil => rw [incElemsList.eq_1]; exact hwf
  | cons x xs ih =>
    rw [incElemsList.eq_2]
    exact ih (incObjList_wf x hwf)

public theorem incElemsList_append (xs ys : List (BitVec 64)) (objs : List LcnfObj) :
    incElemsList (xs ++ ys) objs = incElemsList ys (incElemsList xs objs) := by
  induction xs generalizing objs with
  | nil => simp [incElemsList.eq_1]
  | cons x xs ih => simp [incElemsList.eq_2, ih]

public theorem incObjList_exists_withRc (v : BitVec 64) {objs : List LcnfObj} {o : LcnfObj}
    (ho : o ∈ objs) (hrc : 0 ≤ o.rc.toInt) :
    ∃ rc', o.withRc rc' ∈ incObjList v objs ∧ 0 ≤ rc'.toInt := by
  unfold incObjList
  by_cases hv : v = 0#64 ∨ v &&& 1#64 ≠ 0#64
  · rw [ite_eq_left hv]
    refine ⟨o.rc, ?_, hrc⟩
    have : o.withRc o.rc = o := by cases o; rfl
    rw [this]; exact ho
  · rw [ite_eq_right hv]
    by_cases ha : o.addr = v
    · refine ⟨incRcVal o.rc, ?_, incRcVal_nonneg o.rc hrc⟩
      rw [List.mem_map]
      exact ⟨o, ho, by simp [ha]⟩
    · refine ⟨o.rc, ?_, hrc⟩
      have heq : o.withRc o.rc = o := by cases o; rfl
      rw [heq, List.mem_map]
      exact ⟨o, ho, by simp [ha]⟩

public theorem incElemsList_exists_withRc (xs : List (BitVec 64)) {objs : List LcnfObj}
    {o : LcnfObj} (ho : o ∈ objs) (hrc : 0 ≤ o.rc.toInt) :
    ∃ rc', o.withRc rc' ∈ incElemsList xs objs ∧ 0 ≤ rc'.toInt := by
  induction xs generalizing objs o with
  | nil =>
    rw [incElemsList.eq_1]
    exact ⟨o.rc, by cases o; exact ho, hrc⟩
  | cons x xs ih =>
    rw [incElemsList.eq_2]
    obtain ⟨rc1, ho1, hrc1⟩ := incObjList_exists_withRc x ho hrc
    obtain ⟨rc2, ho2, hrc2⟩ := ih ho1 hrc1
    refine ⟨rc2, ?_, hrc2⟩
    simpa [LcnfObj.withRc] using ho2

public theorem incObjList_has_addr (w v : BitVec 64) {objs : List LcnfObj}
    (hv : v = 0#64 ∨ v &&& 1#64 ≠ 0#64 ∨ ∃ o ∈ objs, o.addr = v) :
    v = 0#64 ∨ v &&& 1#64 ≠ 0#64 ∨ ∃ o ∈ incObjList w objs, o.addr = v := by
  rcases hv with rfl | hodd | ⟨o, ho, hoa⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hodd)
  · unfold incObjList
    by_cases hw : w = 0#64 ∨ w &&& 1#64 ≠ 0#64
    · rw [ite_eq_left hw]; exact Or.inr (Or.inr ⟨o, ho, hoa⟩)
    · rw [ite_eq_right hw]
      refine Or.inr (Or.inr ⟨if o.addr = w then o.withRc (incRcVal o.rc) else o, ?_, ?_⟩)
      · rw [List.mem_map]; exact ⟨o, ho, rfl⟩
      · by_cases ha : o.addr = w
        · rw [ite_eq_left ha]; simpa [LcnfObj.withRc] using hoa
        · rw [ite_eq_right ha]; exact hoa

public theorem listConsCanon_withRc {o : LcnfObj} (hc : ListConsCanon o) {rc' : BitVec 32}
    (hrc : 0 ≤ rc'.toInt) : ListConsCanon (o.withRc rc') := by
  rcases hc with ⟨h1, h2, _, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, hrc, h4, h5, h6, h7, h8⟩

public theorem isListInHeap_incObjList (w : BitVec 64) {objs : List LcnfObj}
    {p : BitVec 64} {xs : List (BitVec 64)} (h : IsListInHeap objs p xs) :
    IsListInHeap (incObjList w objs) p xs := by
  induction h with
  | nil => exact .nil
  | cons hmem ha hcan hf heven _ ih =>
    obtain ⟨rc', hmem', hrc'⟩ := incObjList_exists_withRc w hmem hcan.2.2.1
    exact .cons hmem' (by simpa [LcnfObj.withRc] using ha)
      (listConsCanon_withRc hcan hrc') (by simpa [LcnfObj.withRc] using hf) heven ih

public theorem l4c_wp_call_r2_inc_obj {Γ : Env} (hinc : Γ.Has "r2_inc_obj" r2IncObjSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    (v : BitVec 64) {objs : List LcnfObj} (hwf : ∀ o ∈ objs, o.Wf)
    (hv : v = 0#64 ∨ v &&& 1#64 ≠ 0#64 ∨ ∃ o ∈ objs, o.addr = v)
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hm : (lcnfHeap objs ⋆ R) m)
    (hcont : ∀ m', (lcnfHeap (incObjList v objs) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "r2_inc_obj" [i64] [] (Arg.var v, ()) k) m := by
  apply @wp_call_of_spec _ _ _ _ _ _ [i64] []
  apply hinc
  dsimp only [r2IncObjSpec, vals, Arg.val_var]
  by_cases himm : v = 0#64 ∨ v &&& 1#64 ≠ 0#64
  · rw [ite_eq_left himm]
    have hincEq : incObjList v objs = objs := by simp [incObjList, himm]
    refine hcont m ?_
    rw [hincEq]
    exact hm
  · rw [ite_eq_right himm]
    have hex : ∃ o ∈ objs, o.addr = v := by
      rcases hv with h0 | hodd | hex
      · exact absurd (Or.inl h0) himm
      · exact absurd (Or.inr hodd) himm
      · exact hex
    rcases hex with ⟨o, ho, hoa⟩
    have hnodup : (objs.map LcnfObj.addr).Nodup := lcnfHeap_nodup_addrs hm
    obtain ⟨i, hi, heq, hheap⟩ := lcnfHeap_focus_obj ho
    have hm' : (lcnfObjMem o ⋆
        (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1)) ⋆ R)) m := by
      rw [hheap] at hm
      framecalc [-FC.cell64_eq_bytes, -FC.region_open]
    refine ⟨o, lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1)) ⋆ R,
      hoa, hwf o ho, hm', fun m' hm'' => ?_⟩
    have hm1 : (lcnfHeap (objs.set i (o.withRc (incRcVal o.rc))) ⋆ R) m' :=
      lcnfHeap_set_focus hi (by framecalc [-FC.cell64_eq_bytes, -FC.region_open])
    have hincEq : incObjList v objs = objs.set i (o.withRc (incRcVal o.rc)) := by
      have hsub := list_map_addr_eq_set hnodup hi (fun _ => True)
        (fun x => x.withRc (incRcVal x.rc)) trivial
      unfold incObjList
      rw [ite_eq_right himm, ← hoa, ← heq]
      simpa using hsub
    exact hcont m' (hincEq ▸ hm1)

public theorem l4c_wp_call_r2_dec_obj {Γ : Env} (hdec : Γ.Has "r2_dec_obj" r2DecObjSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    (rt o : BitVec 64) {st : RtC0State} {objs : List LcnfObj}
    (hwf : ∀ x ∈ objs, x.Wf)
    (hpre : ¬ (o = 0#64 ∨ o &&& 1#64 ≠ 0#64) →
      ∃ obj ∈ objs, obj.addr = o ∧
        (obj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound o objs))
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hm : (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m)
    (hcont : ∀ st' objs' m', st'.PreservesMeta st → st'.rem = st.rem →
      DecObjRel o objs objs' → (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "r2_dec_obj" [i64, i64] []
      (Arg.var rt, Arg.var o, ()) k) m := by
  apply @wp_call_of_spec _ _ _ _ _ _ [i64, i64] []
  apply hdec
  dsimp only [r2DecObjSpec, vals, Arg.val_var]
  by_cases himm : o = 0#64 ∨ o &&& 1#64 ≠ 0#64
  · rw [ite_eq_left himm]
    exact hcont st objs m (RtC0State.PreservesMeta.refl st) rfl (by simp [DecObjRel, himm]) hm
  · rw [ite_eq_right himm]
    exact ⟨st, objs, R, hpre himm, hwf, hm, fun st' objs' m' hpr hrem hdecR hm' =>
      hcont st' objs' m' hpr hrem hdecR hm'⟩

public theorem lcnfObjHeader_and_mask (o : LcnfObj) :
    (o.header &&& 4294967295#64) = BitVec.ofNat 64 o.rc.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [LcnfObj.header, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat]
  have hmask : Nat.testBit 4294967295 i = decide (i < 32) := by
    have hpow : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
    rw [hpow, Nat.testBit_two_pow_sub_one]
  rw [hmask]
  by_cases hi32 : i < 32
  · have hi48 : i < 48 := by omega
    have hi56 : i < 56 := by omega
    simp [hi32, hi48, hi56, hi]
  · have hlt : o.rc.toNat < 2 ^ 32 := o.rc.isLt
    have htb : Nat.testBit o.rc.toNat i = false := Nat.testBit_lt_two_pow (by
      calc o.rc.toNat < 2 ^ 32 := hlt
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi32, htb]

public theorem lcnfObjHeader_add_nat (o : LcnfObj) (hwf : o.Wf) (d : Nat)
    (hle : o.rc.toNat + d ≤ 2147483647) :
    o.header + BitVec.ofNat 64 d = (o.withRc (o.rc + BitVec.ofNat 32 d)).header ∧
      0 ≤ (o.rc + BitVec.ofNat 32 d).toInt := by
  induction d generalizing o with
  | zero =>
    have hz64 : BitVec.ofNat 64 0 = 0#64 := rfl
    have hz32 : BitVec.ofNat 32 0 = 0#32 := rfl
    rw [hz64, hz32, BitVec.add_zero, BitVec.add_zero]
    have heq : o.withRc o.rc = o := by cases o; rfl
    rw [heq]
    exact ⟨rfl, hwf.2.2.1⟩
  | succ d ih =>
    obtain ⟨hd, hnonneg⟩ := ih o hwf (by omega)
    let o1 := o.withRc (o.rc + BitVec.ofNat 32 d)
    have ho1Wf : o1.Wf := lcnfObj_withRc_wf hwf hnonneg
    have ho1RcLt : o1.rc.toNat < 2147483647 := by
      have ⟨hrcLt, _⟩ := bv32_toNat_of_nonneg o.rc hwf.2.2.1
      simp only [o1, LcnfObj.withRc, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have ho1IntLt : o1.rc.toInt < 2147483647 := by
      rw [(bv32_toNat_of_nonneg o1.rc hnonneg).2]
      exact Int.ofNat_lt.mpr ho1RcLt
    have hadd1 := lcnfObjHeader_add1 o1 ho1Wf ho1IntLt
    have hsucc64 : BitVec.ofNat 64 (d + 1) = BitVec.ofNat 64 d + 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsucc32 : BitVec.ofNat 32 (d + 1) = BitVec.ofNat 32 d + 1#32 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hdrEq : o.header + BitVec.ofNat 64 (d + 1) =
        (o.withRc (o.rc + BitVec.ofNat 32 (d + 1))).header := by
      rw [hsucc64, ← BitVec.add_assoc, hd]
      change o1.header + 1#64 = _
      rw [hadd1, hsucc32, ← BitVec.add_assoc]
      rfl
    have hnonneg' : 0 ≤ (o.rc + BitVec.ofNat 32 (d + 1)).toInt := by
      have heq32 : o.rc + BitVec.ofNat 32 (d + 1) = o1.rc + 1#32 := by
        rw [hsucc32, ← BitVec.add_assoc]; rfl
      rw [heq32]
      apply bv32_nonneg_of_toNat_lt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact ⟨hdrEq, hnonneg'⟩

public theorem addRcObjList_of_rc_zero {objs : List LcnfObj}
    (hnodup : (objs.map LcnfObj.addr).Nodup) {v : BitVec 64} {o : LcnfObj}
    (ho : o ∈ objs) (hoa : o.addr = v) (hrc0 : o.rc = 0#32) (d : Nat) :
    addRcObjList v d objs = objs := by
  unfold addRcObjList
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < objs.length := hj2
    simp only [List.getElem_map]
    by_cases hc : objs[j].addr = v ∧ objs[j].rc ≠ 0#32
    · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ho
      have hij : j = i := by
        by_cases hijEq : j = i
        · exact hijEq
        · have hdiff := list_pairwise_ne_getElem hnodup
            (i := j) (j := i) (by simp; exact hj) (by simp; exact hi) hijEq
          simp only [List.getElem_map] at hdiff
          exact absurd (hc.1.trans (heq ▸ hoa).symm) hdiff
      have hrc : objs[j].rc = 0#32 := by cases hij; rw [heq, hrc0]
      exact absurd hrc hc.2
    · rw [ite_eq_right hc]

public theorem addRcObjList_eq_set {objs : List LcnfObj}
    (hnodup : (objs.map LcnfObj.addr).Nodup) {i : Nat} (hi : i < objs.length)
    (hrc : objs[i].rc ≠ 0#32) (d : Nat) :
    addRcObjList objs[i].addr d objs =
      objs.set i (objs[i].withRc (objs[i].rc + BitVec.ofNat 32 d)) :=
  list_map_addr_eq_set hnodup hi (fun o => o.rc ≠ 0#32)
    (fun o => o.withRc (o.rc + BitVec.ofNat 32 d)) hrc

public theorem bv64_slack_toNat {rc : BitVec 32} (hrc : rc.toNat < 2147483648) :
    (2147483647#64 - BitVec.ofNat 64 rc.toNat).toNat = 2147483647 - rc.toNat := by
  have hle : BitVec.ofNat 64 rc.toNat ≤ 2147483647#64 := by
    rw [BitVec.le_def, bv64_toNat_ofNat_lt (by omega)]
    change rc.toNat ≤ (2147483647#64).toNat
    have hmax : (2147483647#64).toNat = 2147483647 := rfl
    omega
  rw [BitVec.toNat_sub_of_le hle, show (2147483647#64).toNat = 2147483647 from rfl,
    bv64_toNat_ofNat_lt (by omega)]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
