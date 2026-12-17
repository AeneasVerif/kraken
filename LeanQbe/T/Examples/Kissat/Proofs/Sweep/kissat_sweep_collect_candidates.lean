/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_sweep_collect_candidates`
(`Proofs.Sweep.kissat_sweep_collect_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open LeanQbe.T.Examples.Kissat.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

/-! ## 1. Heap Views, Arithmetic & List-Slice Permutation Helpers -/

private theorem cc_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hge : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.not_lt.mp hge)

private theorem cc_sub_add_lt {a d c : Nat} (ha : a < c) (hd : 0 < d) : c - (a + d) < c - a := by
  by_cases hle : a + d ≤ c
  · exact sweep_sub_lt_sub (Nat.lt_add_of_pos_right hd) hle
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)]; exact Nat.sub_pos_of_lt ha

private theorem cc_shl1_toNat {w : BitVec 32} {n arrLen : Nat} (hw : w.toNat < n)
    (hn : n ≤ arrLen) (harr : arrLen < 2 ^ 30) : (w <<< (1 : Nat)).toNat = 2 * w.toNat :=
  Common.bv32_shl1_nat_toNat (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le hw (Nat.le_trans hn (Nat.le_of_lt harr))) Nat.zero_lt_two) (by decide))

private theorem cc_add_bv32_toNat {a b : BitVec 32} {arrLen : Nat} (ha : a.toNat ≤ arrLen)
    (hb : b.toNat ≤ 2 * arrLen) (harr : arrLen < 2 ^ 30) : (a + b).toNat = a.toNat + b.toNat :=
  Common.bv32_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb)
    (Nat.lt_trans (Nat.add_lt_add harr (Nat.mul_lt_mul_of_pos_left harr Nat.zero_lt_two))
      (by decide)))

private abbrev ccHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (fl wsrt ws1 ws2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
  array (t := i32) h.wsort wsrt ⋆ array (t := i32) h.work_stk1 ws1 ⋆
  array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
  array (t := i32) h.glue_used vs.glue_used ⋆ R

private theorem ccHeap_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs ⋆ R) m) :
    ccHeap hp h vs vs.flags vs.wsort vs.work_stk1 vs.work_stk2 R m := by
  dsimp only [ccHeap]; unfold sweepCollectCandsArrs ArrSet at hm
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp, sep_emp] at hm; fperm hm

private theorem ccHeap_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs
      ((((vs.set .flags fl).set .wsort wsrt).set .work_stk1 ws1).set .work_stk2 ws2) ⋆ R) m := by
  dsimp only [ccHeap] at hm
  simp only [sweepCollectCandsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm hm

private theorem ccHeap_to_occ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.wsort wsrt ⋆ array (t := i32) h.work_stk1 ws1 ⋆
       array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by
  dsimp only [ccHeap] at hm; fperm hm

private theorem ccHeap_to_ms {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort wsrt ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by
  dsimp only [ccHeap] at hm; fperm hm

private theorem ccHeap_of_ms {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort wsrt ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m) :
    ccHeap hp h vs fl wsrt ws1 ws2 R m := by
  dsimp only [ccHeap]; fperm hm

private def CandOk (h : FullHdr) (vs : ArrVals) (x : BitVec 32) : Prop :=
  let v := x.toNat
  v < h.cur_vars.toNat ∧
  vs.tarjan_reach[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
  vs.tarjan_reach[h.cur_vars.toNat + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
  vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v

private def FlagsMaskOk (mv : Nat) (fl0 fl : List (BitVec 32)) : Prop :=
  ∀ v < mv, (fl[v]?.getD 0#32 &&& ~~~swpFlSweep) = (fl0[v]?.getD 0#32 &&& ~~~swpFlSweep)

private theorem flagsMaskOk_clear {mv v : Nat} {fl0 fl : List (BitVec 32)}
    (hfl : FlagsMaskOk mv fl0 fl) (hv : v < fl.length) :
    FlagsMaskOk mv fl0 (fl.set v ((fl[v]'hv) &&& ~~~swpFlSweep)) := by
  intro i hi
  by_cases hiv : i = v
  · subst hiv
    rw [List.getElem?_set_self hv, Option.getD_some, BitVec.and_assoc, BitVec.and_self]
    have h0 := hfl i hi
    rwa [List.getElem?_eq_getElem hv, Option.getD_some] at h0
  · rw [List.getElem?_set_ne (Ne.symm hiv)]; exact hfl i hi

private noncomputable def listSlice {α : Type _} (xs : List α) (a b : Nat) : List α :=
  (xs.drop a).take (b - a)

private theorem listSlice_empty {α : Type _} (xs : List α) (a : Nat) :
    listSlice xs a a = [] := by
  simp [listSlice]

private theorem take_eq_take_append_slice {α : Type _} (xs : List α) {a b : Nat} (hab : a ≤ b) :
    xs.take b = xs.take a ++ listSlice xs a b := by
  rw [← List.take_append_drop a (xs.take b), List.take_take, Nat.min_eq_left hab, List.drop_take]
  rfl

private theorem listSlice_append_slice {α : Type _} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    listSlice xs a c = listSlice xs a b ++ listSlice xs b c := by
  have hcb : c - a - (b - a) = c - b := by rw [← Nat.sub_add_eq, Nat.add_sub_of_le hab]
  unfold listSlice
  rw [take_eq_take_append_slice (xs.drop a) (Nat.sub_le_sub_right hbc a)]
  unfold listSlice; rw [List.drop_drop, Nat.add_sub_of_le hab, hcb]

private theorem listSlice_append_one {α : Type _} {xs : List α} {a i : Nat}
    (ha : a ≤ i) (hi : i < xs.length) :
    listSlice xs a (i + 1) = listSlice xs a i ++ [xs[i]'hi] := by
  rw [listSlice_append_slice xs ha (Nat.le_succ i)]
  unfold listSlice
  rw [show i + 1 - i = 1 from Nat.add_sub_cancel_left i 1, List.drop_eq_getElem_cons hi]; rfl

private theorem listSlice_set_ge {α : Type _} {xs : List α} {a b i : Nat} {x : α} (hbi : b ≤ i) :
    listSlice (xs.set i x) a b = listSlice xs a b := by
  apply List.ext_getElem?; intro k; simp only [listSlice, List.getElem?_take, List.getElem?_drop]
  split
  · next hk =>
    by_cases hab : a ≤ b
    · have hlt : a + k < b := Nat.add_sub_of_le hab ▸ Nat.add_lt_add_left hk a
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hbi))]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hab)] at hk
      exact absurd hk (Nat.not_lt_zero _)
  · rfl

private theorem listSlice_set_at_end {α : Type _} {xs : List α} {a i : Nat} {x : α}
    (ha : a ≤ i) (hi : i < xs.length) :
    listSlice (xs.set i x) a (i + 1) = listSlice xs a i ++ [x] := by
  have hi' : i < (xs.set i x).length := by simp [hi]
  rw [listSlice_append_one ha hi', listSlice_set_ge (Nat.le_refl i), List.getElem_set_self]

private theorem take_set_ge {α : Type _} {xs : List α} {a i : Nat} {x : α} (hai : a ≤ i) :
    (xs.set i x).take a = xs.take a := by
  apply List.ext_getElem?; intro k; simp only [List.getElem?_take]
  split
  · next hk => rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hai))]
  · rfl

private theorem perm_merge_left {α : Type _} {A B C : List α} {x : α}
    (hp : A.Perm (B ++ C)) : (A ++ [x]).Perm ((B ++ [x]) ++ C) := by
  refine (hp.append_right [x]).trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left B List.perm_append_comm

private theorem perm_merge_right {α : Type _} {A B C : List α} {x : α}
    (hp : A.Perm (B ++ C)) : (A ++ [x]).Perm (B ++ (C ++ [x])) := by
  rw [← List.append_assoc]; exact hp.append_right [x]

private theorem candOk_of_perm {h : FullHdr} {vs : ArrVals} {xs base : List (BitVec 32)} {n : Nat}
    (hn : n ≤ xs.length) (hp : (xs.take n).Perm base)
    (hok : ∀ x ∈ base, CandOk h vs x) :
    (∀ i < n, (xs[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
    (∀ i < n,
      let v := (xs[i]?.getD 0#32).toNat
      vs.tarjan_reach[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      vs.tarjan_reach[h.cur_vars.toNat + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v) := by
  have hmem : ∀ i < n, CandOk h vs (xs[i]?.getD 0#32) := fun i hi => by
    have hlt : i < xs.length := Nat.lt_of_lt_of_le hi hn
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hi' : i < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hi
    have hin : xs[i]'hlt ∈ xs.take n := List.getElem_take (h := hi') ▸ List.getElem_mem hi'
    exact hok _ (hp.subset hin)
  exact ⟨fun i hi => (hmem i hi).1, fun i hi => (hmem i hi).2⟩

private theorem nodup_of_perm {xs base : List (BitVec 32)} {n : Nat}
    (hn : n ≤ xs.length) (hp : (xs.take n).Perm base) (hnd : base.Nodup) :
    ∀ i < n, ∀ j < n, i ≠ j → xs[i]? ≠ xs[j]? := by
  have hnd' : (xs.take n).Nodup := hp.nodup_iff.mpr hnd
  intro i hi j hj hij hEq
  have hi' : i < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hi
  have hj' : j < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hj
  have hne := Lib.KissatBvKit.list_nodup_getElem_ne hnd' hi' hj' hij
  simp only [List.getElem_take] at hne
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hn),
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hn)] at hEq
  exact hne (Option.some.inj hEq)

/-! ## 2. Extracted Bottom-Up Merge Sort Proof (`cc_mergesort_wp`) -/

private noncomputable abbrev msA64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i32]) :=
  Expr.let_ (Op.mk (OpCode.add i64) (a, b, ())) k
private noncomputable abbrev msM64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [i32]) :=
  Expr.let_ (Op.mk (OpCode.mul i64) (a, b, ())) k
private noncomputable abbrev msZ32 (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [i32]) :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (a, ())) k
private noncomputable abbrev msA32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i32]) :=
  Expr.let_ (Op.mk (OpCode.add i32) (a, b, ())) k
private noncomputable abbrev msShl32
    (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [i32]) :=
  Expr.let_ (Op.mk (OpCode.shl i32) (a, b, ())) k
private noncomputable abbrev msC32 (op : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [.bool] → Expr Val Cont [i32]) :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp op i32 .bool (by decide), args := (a, b, ()) } k
private noncomputable abbrev msC64 (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [.bool] → Expr Val Cont [i32]) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 .bool (by decide), args := (a, b, ()) } k

private noncomputable def msDrainLoopAst (candsPtr tmpPtr : BitVec 64)
    (bound idx0 oi0 : BitVec 32) (kDone : Val i32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32]]) (fun JsD => Blocks.cons (fun pd =>
    msC32 .ult (Arg.var pd.1) (Arg.var bound) fun p11 =>
    Expr.jnz (Arg.var p11.1)
      (msZ32 (Arg.var pd.2.1) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      msA64 (Arg.var tmpPtr) (Arg.var p.1) fun p =>
      msZ32 (Arg.var pd.1) fun p12 => msM64 (Arg.var p12.1) (Arg.imm 4) fun p12 =>
      msA64 (Arg.var candsPtr) (Arg.var p12.1) fun p12 =>
      Expr.load i32 (Arg.var p12.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p.1)
        (msA32 (Arg.var pd.1) (Arg.imm 1) fun p13 =>
        msA32 (Arg.var pd.2.1) (Arg.imm 1) fun p14 =>
        Expr.jump JsD.1 (Arg.var p13.1, Arg.var p14.1, ())))
      (kDone pd.2.1)) Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.var idx0, Arg.var oi0, ())

private noncomputable def msMergeIterAst (candsPtr degPtr tmpPtr : BitVec 64)
    (li ri oi : BitVec 32) (JsM : Cont [i32, i32, i32]) : Expr Val Cont [i32] :=
  msZ32 (Arg.var li) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  msA64 (Arg.var candsPtr) (Arg.var p.1) fun p =>
  Expr.load i32 (Arg.var p.1) fun lv =>
  msZ32 (Arg.var ri) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  msA64 (Arg.var candsPtr) (Arg.var p.1) fun p =>
  Expr.load i32 (Arg.var p.1) fun rv =>
  Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
    msA32 (Arg.var oi) (Arg.imm 1) fun p1 =>
    Expr.jump JsM (Arg.var p.1, Arg.var p.2.1, Arg.var p1.1, ())) Blocks.nil)
    fun JsStep =>
  msZ32 (Arg.var lv) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  msA64 (Arg.var degPtr) (Arg.var p.1) fun p =>
  Expr.load i32 (Arg.var p.1) fun dl =>
  msZ32 (Arg.var rv) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
  msA64 (Arg.var degPtr) (Arg.var p.1) fun p =>
  Expr.load i32 (Arg.var p.1) fun dr =>
  msC32 .ule (Arg.var dl) (Arg.var dr) fun p =>
  Expr.jnz (Arg.var p.1)
    (msZ32 (Arg.var oi) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    msA64 (Arg.var tmpPtr) (Arg.var p.1) fun p =>
    Expr.store (Arg.var lv) (Arg.var p.1)
      (msA32 (Arg.var li) (Arg.imm 1) fun p =>
      Expr.jump JsStep.1 (Arg.var p.1, Arg.var ri, ())))
    (msZ32 (Arg.var oi) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    msA64 (Arg.var tmpPtr) (Arg.var p.1) fun p =>
    Expr.store (Arg.var rv) (Arg.var p.1)
      (msA32 (Arg.var ri) (Arg.imm 1) fun p =>
      Expr.jump JsStep.1 (Arg.var li, Arg.var p.1, ())))

private noncomputable def msMergeLoopAst (candsPtr degPtr tmpPtr : BitVec 64)
    (lo mid hi : BitVec 32) (kAfterDrain : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32]]) (fun JsM => Blocks.cons (fun pm =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      msDrainLoopAst candsPtr tmpPtr mid pm.1 pm.2.2.1 fun oi1 =>
        msDrainLoopAst candsPtr tmpPtr hi pm.2.1 oi1 fun _ => kAfterDrain)
      Blocks.nil) fun JsEx =>
    msC32 .ult (Arg.var pm.1) (Arg.var mid) fun p =>
    Expr.jnz (Arg.var p.1)
      (msC32 .ult (Arg.var pm.2.1) (Arg.var hi) fun p =>
      Expr.jnz (Arg.var p.1)
        (msMergeIterAst candsPtr degPtr tmpPtr pm.1 pm.2.1 pm.2.2.1 JsM.1)
        (Expr.jump JsEx.1 ()))
      (Expr.jump JsEx.1 ())) Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.var lo, Arg.var mid, Arg.var lo, ())

private noncomputable def msCopyLoopAst (candsPtr tmpPtr : BitVec 64) (nc : BitVec 32)
    (kAfterCopy : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]]) (fun JsC => Blocks.cons (fun pc =>
    msC32 .ult (Arg.var pc.1) (Arg.var nc) fun p5 =>
    Expr.jnz (Arg.var p5.1)
      (msZ32 (Arg.var pc.1) fun p => msM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      msA64 (Arg.var candsPtr) (Arg.var p.1) fun p =>
      msZ32 (Arg.var pc.1) fun p6 => msM64 (Arg.var p6.1) (Arg.imm 4) fun p7 =>
      msA64 (Arg.var tmpPtr) (Arg.var p7.1) fun p8 =>
      Expr.load i32 (Arg.var p8.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p.1)
        (msA32 (Arg.var pc.1) (Arg.imm 1) fun p => Expr.jump JsC.1 (Arg.var p.1, ())))
      kAfterCopy) Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.imm 0, ())

private noncomputable def msLoLoopAst (candsPtr degPtr tmpPtr : BitVec 64) (nc w : BitVec 32)
    (JsW : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]]) (fun JsLo => Blocks.cons (fun plo =>
    msC32 .ult (Arg.var plo.1) (Arg.var nc) fun p3 =>
    Expr.jnz (Arg.var p3.1)
      (msA32 (Arg.var plo.1) (Arg.var w) fun p4 =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pmid =>
        msA32 (Arg.var pmid.1) (Arg.var w) fun p6 =>
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun phi =>
          msMergeLoopAst candsPtr degPtr tmpPtr plo.1 pmid.1 phi.1
            (msShl32 (Arg.var w) (Arg.imm 1) fun p =>
             msA32 (Arg.var plo.1) (Arg.var p.1) fun p =>
             Expr.jump JsLo.1 (Arg.var p.1, ()))) Blocks.nil)
          fun Js =>
          msC32 .ugt (Arg.var p6.1) (Arg.var nc) fun p =>
          Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.var nc, ()))
            (Expr.jump Js.1 (Arg.var p6.1, ()))) Blocks.nil) fun Js =>
        msC32 .ugt (Arg.var p4.1) (Arg.var nc) fun p =>
        Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.var nc, ()))
          (Expr.jump Js.1 (Arg.var p4.1, ())))
      (msCopyLoopAst candsPtr tmpPtr nc
        (msShl32 (Arg.var w) (Arg.imm 1) fun p =>
         Expr.jump JsW (Arg.var p.1, ())))) Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.imm 0, ())

private noncomputable def ccMergeSortAst (candsPtr degPtr tmpPtr : BitVec 64) (nc : BitVec 32) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]]) (fun JsW => Blocks.cons (fun pw =>
    msC32 .ult (Arg.var pw.1) (Arg.var nc) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (msLoLoopAst candsPtr degPtr tmpPtr nc pw.1 JsW.1)
      (Expr.ret (Arg.var nc, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 1, ())

private c0_subexpr_slice! ccProlSlice from kissat_sweep_collect_candidates_body at [] cut
  [kCollect at [to_jnz, jnzF, to_group, body 0, to_group]]

private c0_subexpr! ccAfterProlSub from kissat_sweep_collect_candidates_body at
  [to_jnz, jnzF, to_group, body 0, to_group]

private c0_subexpr! ccIterBodySub from ccAfterProlSub at
  [to_group, body 0, to_jnz, jnzT]

private c0_subexpr_slice! ccIterPreOccSlice from ccIterBodySub at [] cut
  [kOcc at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
            to_group, body 0, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]

private c0_subexpr! ccIterOccSub from ccIterBodySub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, body 0, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr_slice! ccIterOccSlice from ccIterOccSub at [] cut
  [kPostOcc at [to_call "kissat_count_occurrences", callSkip,
                to_call "kissat_count_occurrences", callSkip]]

private c0_subexpr! ccIterPostOccSub from ccIterOccSub at
  [to_call "kissat_count_occurrences", callSkip,
   to_call "kissat_count_occurrences", callSkip]

private noncomputable def ccPostAst (candsPtr degPtr tmpPtr : BitVec 64) (nc : BitVec 32) :
    Expr Val Cont [i32] :=
  msC32 .ult (Arg.var nc) (Arg.imm 2) fun p =>
    Expr.jnz (Arg.var p.1) (Expr.ret (Arg.var nc, ())) (ccMergeSortAst candsPtr degPtr tmpPtr nc)

private noncomputable def ccIterPostOccAst (max_occ pCands pDeg pFl : Val i64) (nc : Val i32)
    (v : Val i64) (JsIn : Tup Cont [[i32, i64]]) (dp dn : Val i64) : Expr Val Cont [i32] :=
  ccIterPostOccSub max_occ pCands pDeg pFl nc v JsIn dp dn

private noncomputable def ccIterOccAst (hp max_occ pCands pDeg pFl : Val i64) (nc : Val i32)
    (v : Val i64) (JsIn : Tup Cont [[i32, i64]]) : Expr Val Cont [i32] :=
  ccIterOccSlice hp max_occ v fun dp dn => ccIterPostOccAst max_occ pCands pDeg pFl nc v JsIn dp dn

private noncomputable def ccCollectIterAst (hp max_occ pGu : Val i64) (inc_flag : Val .bool)
    (pPrev pNext pCands pDeg pFl pVal : Val i64) (JsL : Tup Cont [[i32, i64]]) (nc : Val i32)
    (v : Val i64) : Expr Val Cont [i32] :=
  ccIterPreOccSlice pGu inc_flag pPrev pNext pFl pVal JsL nc v fun JsIn =>
    ccIterOccAst hp max_occ pCands pDeg pFl nc v JsIn

private noncomputable def ccCollectLoopAst (hp cv pGu max_occ : Val i64) (inc_flag : Val .bool)
    (pPrev pNext pCands pDeg pTmp pFl pVal : Val i64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]]) (fun JsL => Blocks.cons (fun pv =>
    msC64 .ult (Arg.var pv.2.1) (Arg.var cv) fun p =>
      Expr.jnz (Arg.var p.1)
        (ccCollectIterAst hp max_occ pGu inc_flag pPrev pNext pCands pDeg pFl pVal JsL pv.1 pv.2.1)
        (ccPostAst pCands pDeg pTmp pv.1)) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, ())

private noncomputable def ccTopAst (hp : Val i64) : Expr Val Cont [i32] :=
  ccProlSlice hp fun cv pGu max_occ inc_flag pPrev pNext pCands pDeg pTmp pFl pVal =>
    ccCollectLoopAst hp cv pGu max_occ inc_flag pPrev pNext pCands pDeg pTmp pFl pVal

private theorem ccTopAst_eq (hp : Val i64) :
    kissat_sweep_collect_candidates_body Val Cont (hp, ()) = ccTopAst hp := rfl

attribute [irreducible] msDrainLoopAst msMergeIterAst msMergeLoopAst msCopyLoopAst msLoLoopAst
  ccMergeSortAst ccPostAst ccIterPostOccAst ccIterOccAst ccCollectIterAst ccCollectLoopAst ccTopAst

private def MsInv (candsPtr degPtr tmpPtr : BitVec 64)
    (cands deg tmp0 : List (BitVec 32)) (R : Mem 64 → Prop) (arrLen : Nat)
    (lo mid hi li ri oi : BitVec 32) (tmp : List (BitVec 32)) (m : Mem 64) : Prop :=
  (lo.toNat ≤ li.toNat ∧ li.toNat ≤ mid.toNat ∧ mid.toNat ≤ ri.toNat ∧ ri.toNat ≤ hi.toNat) ∧
  (oi.toNat + mid.toNat = li.toNat + ri.toNat ∧
    tmp.length = arrLen ∧ tmp.take lo.toNat = tmp0.take lo.toNat) ∧
  (listSlice tmp lo.toNat oi.toNat).Perm
    (listSlice cands lo.toNat li.toNat ++ listSlice cands mid.toNat ri.toNat) ∧
  (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
    array (t := i32) tmpPtr tmp ⋆ R) m

private theorem MsInv.lo_le_oi {cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m}
    (hm : MsInv cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m) : lo.toNat ≤ oi.toNat :=
  Nat.le_of_add_le_add_right (hm.2.1.1.symm ▸ Nat.add_le_add hm.1.1 hm.1.2.2.1)

private theorem MsInv.oi_lt_hi_left {cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m}
    (hm : MsInv cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hli : li.toNat < mid.toNat) : oi.toNat < hi.toNat :=
  Nat.lt_of_add_lt_add_right
    (hm.2.1.1.symm ▸ Nat.add_comm mid.toNat hi.toNat ▸ Nat.add_lt_add_of_lt_of_le hli hm.1.2.2.2)

private theorem MsInv.oi_lt_hi_right {cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m}
    (hm : MsInv cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hri : ri.toNat < hi.toNat) : oi.toNat < hi.toNat :=
  Nat.lt_of_add_lt_add_right
    (hm.2.1.1.symm ▸ Nat.add_comm mid.toNat hi.toNat ▸ Nat.add_lt_add_of_le_of_lt hm.1.2.1 hri)

private theorem MsInv.li_inb {cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m}
    (hm : MsInv cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hli : li.toNat < mid.toNat) (hhi : hi.toNat ≤ arrLen) (hcL : cands.length = arrLen) :
    li.toNat < cands.length :=
  hcL.symm ▸ Nat.lt_of_lt_of_le hli (Nat.le_trans (Nat.le_trans hm.1.2.2.1 hm.1.2.2.2) hhi)

private theorem MsInv.ri_inb {cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m}
    (_hm : MsInv cP dP tP cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hri : ri.toNat < hi.toNat) (hhi : hi.toNat ≤ arrLen) (hcL : cands.length = arrLen) :
    ri.toNat < cands.length :=
  hcL.symm ▸ Nat.lt_of_lt_of_le hri hhi

private theorem msInv_step_left {candsPtr degPtr tmpPtr : BitVec 64}
    {cands deg tmp0 tmp tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {arrLen : Nat}
    {lo mid hi li ri oi : BitVec 32} {m m' : Mem 64}
    (hm : MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hli : li.toNat < mid.toNat) (hhi_bd : hi.toNat ≤ arrLen) (hcL : cands.length = arrLen)
    (hset : tmp' = tmp.set oi.toNat (cands[li.toNat]'(hm.li_inb hli hhi_bd hcL)))
    (hm' : (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmp' ⋆ R) m') :
    MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi (li + 1#32) ri (oi + 1#32)
      tmp' m' := by
  have hoi_hi := hm.oi_lt_hi_left hli
  have hoi1 := sweep_bv32_add1_of_lt hoi_hi; have hli1 := sweep_bv32_add1_of_lt hli
  refine ⟨⟨hli1 ▸ Nat.le_succ_of_le hm.1.1, hli1 ▸ hli, hm.1.2.2.1, hm.1.2.2.2⟩,
    ⟨by rw [hoi1, hli1, Nat.succ_add, Nat.succ_add, hm.2.1.1],
     by rw [hset, List.length_set]; exact hm.2.1.2.1,
     by rw [hset, take_set_ge hm.lo_le_oi]; exact hm.2.1.2.2⟩, ?_, hm'⟩
  rw [hset, hoi1, hli1,
    listSlice_set_at_end hm.lo_le_oi (hm.2.1.2.1.symm ▸ Nat.lt_of_lt_of_le hoi_hi hhi_bd),
    listSlice_append_one hm.1.1 (hm.li_inb hli hhi_bd hcL)]
  exact perm_merge_left hm.2.2.1

private theorem msInv_step_right {candsPtr degPtr tmpPtr : BitVec 64}
    {cands deg tmp0 tmp tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {arrLen : Nat}
    {lo mid hi li ri oi : BitVec 32} {m m' : Mem 64}
    (hm : MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hri : ri.toNat < hi.toNat) (hhi_bd : hi.toNat ≤ arrLen) (hcL : cands.length = arrLen)
    (hset : tmp' = tmp.set oi.toNat (cands[ri.toNat]'(hm.ri_inb hri hhi_bd hcL)))
    (hm' : (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmp' ⋆ R) m') :
    MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li (ri + 1#32) (oi + 1#32)
      tmp' m' := by
  have hoi_hi := hm.oi_lt_hi_right hri
  have hoi1 := sweep_bv32_add1_of_lt hoi_hi; have hri1 := sweep_bv32_add1_of_lt hri
  refine ⟨⟨hm.1.1, hm.1.2.1, hri1 ▸ Nat.le_succ_of_le hm.1.2.2.1, hri1 ▸ hri⟩,
    ⟨by rw [hoi1, hri1, Nat.succ_add, ← Nat.add_assoc, hm.2.1.1],
     by rw [hset, List.length_set]; exact hm.2.1.2.1,
     by rw [hset, take_set_ge hm.lo_le_oi]; exact hm.2.1.2.2⟩, ?_, hm'⟩
  rw [hset, hoi1, hri1,
    listSlice_set_at_end hm.lo_le_oi (hm.2.1.2.1.symm ▸ Nat.lt_of_lt_of_le hoi_hi hhi_bd),
    listSlice_append_one hm.1.2.2.1 (hm.ri_inb hri hhi_bd hcL)]
  exact perm_merge_right hm.2.2.1

private theorem msInv_finish_lo {candsPtr degPtr tmpPtr : BitVec 64}
    {cands deg tmp0 tmp : List (BitVec 32)} {R : Mem 64 → Prop} {arrLen : Nat}
    {lo mid hi li ri oi : BitVec 32} {m : Mem 64}
    (hm : MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hli : li.toNat = mid.toNat) (hri : ri.toNat = hi.toNat)
    (hlo_mid : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat)
    (hpermLo : (tmp0.take lo.toNat).Perm (cands.take lo.toNat)) :
    (tmp.take hi.toNat).Perm (cands.take hi.toNat) := by
  have hoi : oi.toNat = hi.toNat :=
    Nat.add_right_cancel (by rw [hm.2.1.1, hli, hri, Nat.add_comm])
  have hp := hm.2.2.1
  rw [hli, hri, hoi, ← listSlice_append_slice cands hlo_mid hmid_hi] at hp
  have hlo_hi := Nat.le_trans hlo_mid hmid_hi
  rw [take_eq_take_append_slice tmp hlo_hi, take_eq_take_append_slice cands hlo_hi, hm.2.1.2.2]
  exact hpermLo.append hp

private theorem ms_drain_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr tmpPtr : BitVec 64} {cands tmp0 : List (BitVec 32)}
    (R1 : Mem 64 → Prop) {arrLen : Nat} {bound idx0 oi0 : BitVec 32} {m0 : Mem 64}
    {kDone : Val i32 → Expr Val Cont [i32]}
    {Inv : BitVec 32 → BitVec 32 → List (BitVec 32) → Mem 64 → Prop}
    (hbnd : bound.toNat ≤ arrLen) (hcW : cands.length = arrLen)
    (hinit : Inv idx0 oi0 tmp0 m0)
    (hinv_props : ∀ idx oi tmp m, Inv idx oi tmp m →
      idx.toNat ≤ bound.toNat ∧ tmp.length = arrLen ∧
      (idx.toNat < bound.toNat → oi.toNat < arrLen) ∧
      (array (t := i32) candsPtr cands ⋆ array (t := i32) tmpPtr tmp ⋆ R1) m)
    (hinv_step : ∀ idx oi tmp tmp' m m_s, Inv idx oi tmp m →
      ∀ hlt : idx.toNat < bound.toNat,
        tmp' = tmp.set oi.toNat (cands[idx.toNat]'(hcW.symm ▸ Nat.lt_of_lt_of_le hlt hbnd)) →
        (array (t := i32) candsPtr cands ⋆ array (t := i32) tmpPtr tmp' ⋆ R1) m_s →
        Inv (idx + 1#32) (oi + 1#32) tmp' m_s)
    (hdone : ∀ idx oi tmp m, Inv idx oi tmp m → idx.toNat = bound.toNat →
      wp Γ Q X (kDone oi) m) :
    wp Γ Q X (msDrainLoopAst candsPtr tmpPtr bound idx0 oi0 kDone) m0 := by
  unfold msDrainLoopAst
  refine wp_while_state (ts := [i32, i32])
    (α := BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => bound.toNat - s.1.toNat)
    (fun (idx, oi, tmp) m => Inv idx oi tmp m) ?_ ?_
  · intro _ hJd
    sym => fsteps_nogrp; ftactic => exact hJd (idx0, oi0, tmp0) m0 hinit
  · rintro _ ⟨idx, oi, tmp⟩ m hI hJd
    rw [Blocks.get_here]; dsimp only
    obtain ⟨hidx_le, htmp_len, hoi_bd, hm⟩ := hinv_props idx oi tmp m hI
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : idx.toNat < bound.toNat := by assumption
          have hidx_inb : idx.toNat < cands.length := hcW.symm ▸ Nat.lt_of_lt_of_le hlt hbnd
          have hoi_inb : oi.toNat < tmp.length := htmp_len.symm ▸ hoi_bd hlt
          have hidx1 := sweep_bv32_add1_of_lt hlt
          rename_i m_s tmp' tmp'_eq _ hm_s
          exact hJd (idx + 1#32, oi + 1#32, tmp') m_s
            (by dsimp only; rw [hidx1]; exact cc_sub_add_lt hlt Nat.zero_lt_one)
            (hinv_step idx oi tmp tmp' m m_s hI hlt tmp'_eq (by fperm hm_s))
      · ftactic =>
          exact hdone idx oi tmp m hI (cc_eq_of_le_not_lt hidx_le (by assumption))

private theorem ms_merge_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64}
    {candsW deg tmpLo tmpM : List (BitVec 32)} {R : Mem 64 → Prop}
    {arrLen : Nat} {lo mid hi li ri oi : BitVec 32} {mm : Mem 64}
    {JsM : Cont [i32, i32, i32]}
    (hhi_le : hi.toNat ≤ arrLen) (hcW : candsW.length = arrLen) (hdL : deg.length = arrLen)
    (hli_lt : li.toNat < mid.toNat) (hri_lt : ri.toNat < hi.toNat)
    (hM : MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li ri oi tmpM mm)
    (hlv_lt : (candsW[li.toNat]'(hM.li_inb hli_lt hhi_le hcW)).toNat < arrLen)
    (hrv_lt : (candsW[ri.toNat]'(hM.ri_inb hri_lt hhi_le hcW)).toNat < arrLen)
    (hJm : ∀ (li' ri' : BitVec 32) (tmp' : List (BitVec 32)) (m' : Mem 64),
      (mid.toNat - li'.toNat) + (hi.toNat - ri'.toNat) <
        (mid.toNat - li.toNat) + (hi.toNat - ri.toNat) →
      MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li' ri' (oi + 1#32)
        tmp' m' →
      JsM (li', ri', oi + 1#32, ()) m') :
    wp Γ Q X (msMergeIterAst candsPtr degPtr tmpPtr li ri oi JsM) mm := by
  unfold msMergeIterAst
  have htM := hM.2.1.2.1; have hmM := hM.2.2.2
  have hli_inb := hM.li_inb hli_lt hhi_le hcW; have hri_inb := hM.ri_inb hri_lt hhi_le hcW
  have hlv_inb : (candsW[li.toNat]'hli_inb).toNat < deg.length := hdL.symm ▸ hlv_lt
  have hrv_inb : (candsW[ri.toNat]'hri_inb).toNat < deg.length := hdL.symm ▸ hrv_lt
  have hoi_lt : oi.toNat < tmpM.length :=
    htM.symm ▸ Nat.lt_of_lt_of_le (hM.oi_lt_hi_left hli_lt) hhi_le
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state (ts := [i32, i32])
      (α := BitVec 32 × BitVec 32 × List (BitVec 32))
      (fun s => (s.1, s.2.1, ()))
      (fun (li', ri', tmp') m' =>
        (mid.toNat - li'.toNat) + (hi.toNat - ri'.toNat) <
          (mid.toNat - li.toNat) + (hi.toNat - ri.toNat) ∧
        MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li' ri' (oi + 1#32)
          tmp' m') ?_ ?_
    · rintro _ ⟨li', ri', tmp'⟩ m' ⟨hdec, hM'⟩
      rw [Blocks.get_here]; dsimp only
      sym => fsteps_nogrp; ftactic => exact hJm li' ri' tmp' m' hdec hM'
    · intro _ hJstep
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i m_s tmp' tmp'_eq _ hm_s
            have hli1 := sweep_bv32_add1_of_lt hli_lt
            exact hJstep (li + 1#32, ri, tmp') m_s
              ⟨by rw [hli1]; exact Nat.add_lt_add_right (cc_sub_add_lt hli_lt Nat.zero_lt_one) _,
               msInv_step_left hM hli_lt hhi_le hcW tmp'_eq (by fperm hm_s)⟩
        · ftactic =>
            rename_i m_s tmp' tmp'_eq _ hm_s
            have hri1 := sweep_bv32_add1_of_lt hri_lt
            exact hJstep (li, ri + 1#32, tmp') m_s
              ⟨by rw [hri1]; exact Nat.add_lt_add_left (cc_sub_add_lt hri_lt Nat.zero_lt_one) _,
               msInv_step_right hM hri_lt hhi_le hcW tmp'_eq (by fperm hm_s)⟩

private theorem ms_merge_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64}
    {candsW deg tmpLo : List (BitVec 32)} {R : Mem 64 → Prop}
    {arrLen : Nat} {nc lo mid hi : BitVec 32} {mlo : Mem 64}
    {kAfterDrain : Expr Val Cont [i32]}
    (hnc_le : nc.toNat ≤ arrLen)
    (hcW : candsW.length = arrLen) (hdL : deg.length = arrLen) (htLo : tmpLo.length = arrLen)
    (hlo_mid : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat) (hhi_nc : hi.toNat ≤ nc.toNat)
    (hbdW : ∀ (i : Nat) (hi : i < nc.toNat),
      (candsW[i]'(hcW.symm ▸ Nat.lt_of_lt_of_le hi hnc_le)).toNat < arrLen)
    (hpermLo : (tmpLo.take lo.toNat).Perm (candsW.take lo.toNat))
    (hmLo : (array (t := i32) candsPtr candsW ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmpLo ⋆ R) mlo)
    (hDone : ∀ (tmpR : List (BitVec 32)) (mr1 : Mem 64),
      tmpR.length = arrLen →
      (tmpR.take hi.toNat).Perm (candsW.take hi.toNat) →
      (array (t := i32) candsPtr candsW ⋆ array (t := i32) degPtr deg ⋆
        array (t := i32) tmpPtr tmpR ⋆ R) mr1 →
      wp Γ Q X kAfterDrain mr1) :
    wp Γ Q X (msMergeLoopAst candsPtr degPtr tmpPtr lo mid hi kAfterDrain) mlo := by
  unfold msMergeLoopAst
  have hhi_le := Nat.le_trans hhi_nc hnc_le
  have hmid_le := Nat.le_trans hmid_hi hhi_le
  refine wp_while_state (ts := [i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => (mid.toNat - s.1.toNat) + (hi.toNat - s.2.1.toNat))
    (fun (li, ri, oi, tmpM) mm =>
      MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li ri oi tmpM mm) ?_ ?_
  · intro _ hJm
    sym => fsteps_nogrp; ftactic =>
      exact hJm (lo, mid, lo, tmpLo) mlo
        ⟨⟨Nat.le_refl _, hlo_mid, Nat.le_refl _, hmid_hi⟩, ⟨rfl, htLo, rfl⟩,
         by simp [listSlice_empty], hmLo⟩
  · rintro _ ⟨li, ri, oi, tmpM⟩ mm hM hJm
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state0 (α := Unit) (fun _ me => me = mm) ?_ ?_
    · rintro _ ⟨⟩ me hme; subst me; rw [Blocks.get_here]
      refine ms_drain_loop_wp (array (t := i32) degPtr deg ⋆ R)
        (Inv := fun li1 oi1 tmpL ml' =>
          MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li1 ri oi1 tmpL ml')
        hmid_le hcW hM
        (fun _ _ _ _ hL => ⟨hL.1.2.1, hL.2.1.2.1,
          fun hlt => Nat.lt_of_lt_of_le (hL.oi_lt_hi_left hlt) hhi_le, by fperm hL.2.2.2⟩)
        (fun _ _ _ _ _ _ hL hlt hset hm_s =>
          msInv_step_left hL hlt hhi_le hcW hset (by fperm hm_s)) ?_
      intro li1 oi1 tmpL ml1 hL hli1_eq
      refine ms_drain_loop_wp (array (t := i32) degPtr deg ⋆ R)
        (Inv := fun ri1 oi2 tmpR mr' =>
          MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li1 ri1 oi2 tmpR mr')
        hhi_le hcW hL
        (fun _ _ _ _ hR => ⟨hR.1.2.2.2, hR.2.1.2.1,
          fun hlt => Nat.lt_of_lt_of_le (hR.oi_lt_hi_right hlt) hhi_le, by fperm hR.2.2.2⟩)
        (fun _ _ _ _ _ _ hR hlt hset hm_s =>
          msInv_step_right hR hlt hhi_le hcW hset (by fperm hm_s)) ?_
      intro ri1 _ tmpR mr1 hR hri1_eq
      exact hDone tmpR mr1 hR.2.1.2.1
        (msInv_finish_lo hR hli1_eq hri1_eq hlo_mid hmid_hi hpermLo) hR.2.2.2
    · intro _ hJex
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hli_lt : li.toNat < mid.toNat := by assumption
            have hri_lt : ri.toNat < hi.toNat := by assumption
            exact ms_merge_iter_wp hhi_le hcW hdL hli_lt hri_lt hM
              (hbdW li.toNat (Nat.lt_of_lt_of_le hli_lt (Nat.le_trans hmid_hi hhi_nc)))
              (hbdW ri.toNat (Nat.lt_of_lt_of_le hri_lt hhi_nc))
              fun li' ri' tmp' m' hdec hM' => hJm (li', ri', oi + 1#32, tmp') m' hdec hM'
        · ftactic => exact hJex () mm rfl
        · ftactic => exact hJex () mm rfl

private theorem ms_copy_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr tmpPtr : BitVec 64} {nc : BitVec 32}
    {candsW tmpLo : List (BitVec 32)} (R1 : Mem 64 → Prop) {arrLen : Nat} {mlo : Mem 64}
    {kAfterCopy : Expr Val Cont [i32]}
    (hnc_le : nc.toNat ≤ arrLen) (hcW : candsW.length = arrLen) (htLo : tmpLo.length = arrLen)
    (hmLo : (array (t := i32) candsPtr candsW ⋆ array (t := i32) tmpPtr tmpLo ⋆ R1) mlo)
    (hDone : ∀ (candsC : List (BitVec 32)) (mc : Mem 64),
      candsC.length = arrLen → candsC.take nc.toNat = tmpLo.take nc.toNat →
      (array (t := i32) candsPtr candsC ⋆ array (t := i32) tmpPtr tmpLo ⋆ R1) mc →
      wp Γ Q X kAfterCopy mc) :
    wp Γ Q X (msCopyLoopAst candsPtr tmpPtr nc kAfterCopy) mlo := by
  unfold msCopyLoopAst
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun s => s.1) (fun s => nc.toNat - s.1.toNat)
    (fun (ci, candsC) mc =>
      ci.toNat ≤ nc.toNat ∧ candsC.length = arrLen ∧
      candsC.take ci.toNat = tmpLo.take ci.toNat ∧
      (array (t := i32) candsPtr candsC ⋆ array (t := i32) tmpPtr tmpLo ⋆ R1) mc) ?_ ?_
  · intro _ hJc
    sym => fsteps_nogrp; ftactic =>
      exact hJc (0#32, candsW) mlo ⟨Nat.zero_le _, hcW, by simp, hmLo⟩
  · rintro _ ⟨ci, candsC⟩ mc ⟨hci_le, hcC, htakeC, hmC⟩ hJc
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci.toNat < nc.toNat := by assumption
          have hci_arr : ci.toNat < arrLen := Nat.lt_of_lt_of_le hci_lt hnc_le
          have hci_tmp : ci.toNat < tmpLo.length := htLo.symm ▸ hci_arr
          have hci_cnd : ci.toNat < candsC.length := hcC.symm ▸ hci_arr
          have hci1 := sweep_bv32_add1_of_lt hci_lt
          rename_i m_c cands' cands'_eq cands'_h hm_c
          refine hJc (ci + 1#32, cands') m_c
            (by dsimp only; rw [hci1]; exact cc_sub_add_lt hci_lt Nat.zero_lt_one)
            ⟨hci1 ▸ hci_lt, cands'_h.trans hcC, ?_, by fperm hm_c⟩
          rw [cands'_eq, hci1, Lib.KissatBvKit.list_take_succ_set_eq hci_cnd, htakeC]
          have h1 := listSlice_append_one (xs := tmpLo) (Nat.zero_le ci.toNat) hci_tmp
          simp only [listSlice, List.drop_zero, Nat.sub_zero] at h1
          exact h1.symm
      · ftactic =>
          rw [cc_eq_of_le_not_lt hci_le (by assumption)] at htakeC
          exact hDone candsC mc hcC htakeC hmC

private theorem ms_clamp_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {a w nc : BitVec 32} {arrLen : Nat} {mlo : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (ha_nc : a.toNat ≤ nc.toNat) (hw_lt : w.toNat < nc.toNat)
    (hnc_le : nc.toNat ≤ arrLen) (harr30 : arrLen < 2 ^ 30)
    (hk : ∀ c : BitVec 32, a.toNat ≤ c.toNat → c.toNat ≤ nc.toNat →
      c.toNat = min (a.toNat + w.toNat) nc.toNat → wp Γ Q X (k (c, ())) mlo) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        msC32 .ugt (Arg.var (a + w, ()).1) (Arg.var nc) fun p =>
        Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.var nc, ()))
          (Expr.jump Js.1 (Arg.var (a + w, ()).1, ()))) mlo := by
  have haw := cc_add_bv32_toNat (Nat.le_trans ha_nc hnc_le)
    (Nat.le_trans (Nat.le_of_lt hw_lt) (Nat.le_trans hnc_le
      (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))) harr30
  refine wp_join_state1 (fun c : BitVec 32 => c)
    (fun c mj => mj = mlo ∧ a.toNat ≤ c.toNat ∧ c.toNat ≤ nc.toNat ∧
      c.toNat = min (a.toNat + w.toNat) nc.toNat)
    (fun _ c mj ⟨hmj, h1, h2, h3⟩ => by subst mj; rw [Blocks.get_here]; exact hk c h1 h2 h3) ?_
  intro _ _; sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : nc.toNat < (a + w).toNat := by assumption
        exact ⟨rfl, ha_nc, Nat.le_refl _, (Nat.min_eq_right (Nat.le_of_lt (haw ▸ hgt))).symm⟩
    · ftactic =>
        have hle : a.toNat + w.toNat ≤ nc.toNat := haw ▸ Nat.not_lt.mp (by assumption)
        exact ⟨rfl, haw ▸ Nat.le_add_right _ _, haw ▸ hle, haw.trans (Nat.min_eq_left hle).symm⟩

private theorem ms_lo_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64} {nc w : BitVec 32}
    {candsW deg tmpW : List (BitVec 32)} {arrLen : Nat} {R : Mem 64 → Prop} {mw : Mem 64}
    {JsW : Cont [i32]}
    (hw1 : 1 ≤ w.toNat) (hw_lt : w.toNat < nc.toNat) (hnc_le : nc.toNat ≤ arrLen)
    (harr30 : arrLen < 2 ^ 30)
    (hcW : candsW.length = arrLen) (hdL : deg.length = arrLen) (htW : tmpW.length = arrLen)
    (hbdW : ∀ (i : Nat) (hi : i < nc.toNat),
      (candsW[i]'(hcW.symm ▸ Nat.lt_of_lt_of_le hi hnc_le)).toNat < arrLen)
    (hmW : (array (t := i32) candsPtr candsW ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmpW ⋆ R) mw)
    (hDone : ∀ (tmpLo candsC : List (BitVec 32)) (mc : Mem 64),
      tmpLo.length = arrLen → candsC.length = arrLen →
      (candsC.take nc.toNat).Perm (candsW.take nc.toNat) →
      (array (t := i32) candsPtr candsC ⋆ array (t := i32) degPtr deg ⋆
        array (t := i32) tmpPtr tmpLo ⋆ R) mc →
      JsW (w <<< (1 : Nat), ()) mc) :
    wp Γ Q X (msLoLoopAst candsPtr degPtr tmpPtr nc w JsW) mw := by
  unfold msLoLoopAst
  have hw2_eq := cc_shl1_toNat hw_lt hnc_le harr30
  have hw2_pos : 0 < 2 * w.toNat := Nat.mul_pos Nat.zero_lt_two hw1
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun s => s.1) (fun s => nc.toNat - s.1.toNat)
    (fun (lo, tmpLo) mlo =>
      lo.toNat < nc.toNat + 2 * w.toNat ∧ tmpLo.length = arrLen ∧
      (tmpLo.take (min lo.toNat nc.toNat)).Perm (candsW.take (min lo.toNat nc.toNat)) ∧
      (array (t := i32) candsPtr candsW ⋆ array (t := i32) degPtr deg ⋆
        array (t := i32) tmpPtr tmpLo ⋆ R) mlo) ?_ ?_
  · intro _ hJlo
    sym => fsteps_nogrp; ftactic =>
      exact hJlo (0#32, tmpW) mw ⟨Nat.add_pos_right _ hw2_pos, htW, by simp, hmW⟩
  · rintro _ ⟨lo, tmpLo⟩ mlo ⟨_hlo_bd, htLo, hpermLo, hmLo⟩ hJlo
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlo_lt : lo.toNat < nc.toNat := by assumption
          rw [Nat.min_eq_left (Nat.le_of_lt hlo_lt)] at hpermLo
          refine ms_clamp_wp (Nat.le_of_lt hlo_lt) hw_lt hnc_le harr30
            fun mid hlo_mid hmid_nc hmid_eq => ?_
          dsimp only
          sym => fsteps_nogrp; ftactic =>
            refine ms_clamp_wp hmid_nc hw_lt hnc_le harr30
              fun hi hmid_hi hhi_nc hhi_eq => ?_
            dsimp only
            have hhi_min : hi.toNat = min (lo.toNat + 2 * w.toNat) nc.toNat := by
              rw [hhi_eq, hmid_eq, Nat.two_mul, ← Nat.add_assoc]
              by_cases hmw : lo.toNat + w.toNat ≤ nc.toNat
              · rw [Nat.min_eq_left hmw]
              · have hgt := Nat.le_of_not_le hmw
                rw [Nat.min_eq_right hgt,
                  Nat.min_eq_right (Nat.le_trans hgt (Nat.le_add_right _ _)),
                  Nat.min_eq_right (Nat.le_add_right _ _)]
            refine ms_merge_loop_wp hnc_le hcW hdL htLo hlo_mid hmid_hi hhi_nc
              hbdW hpermLo hmLo fun tmpR mr1 htR hpermHi hmR1 => ?_
            have hlo_n : (lo + (w <<< (1 : Nat))).toNat = lo.toNat + 2 * w.toNat :=
              (cc_add_bv32_toNat (Nat.le_trans (Nat.le_of_lt hlo_lt) hnc_le)
                (hw2_eq ▸ Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt hw_lt) hnc_le))
                harr30).trans (congrArg (lo.toNat + ·) hw2_eq)
            sym => fsteps_nogrp; ftactic =>
              exact hJlo (lo + (w <<< (1 : Nat)), tmpR) mr1
                (by dsimp only; rw [hlo_n]; exact cc_sub_add_lt hlo_lt hw2_pos)
                ⟨hlo_n ▸ Nat.add_lt_add_right hlo_lt _, htR,
                 by rwa [hlo_n, ← hhi_min], hmR1⟩
      · ftactic =>
          have hlo_ge : nc.toNat ≤ lo.toNat := Nat.not_lt.mp (by assumption)
          rw [Nat.min_eq_right hlo_ge] at hpermLo
          refine ms_copy_loop_wp (array (t := i32) degPtr deg ⋆ R) hnc_le hcW htLo
            (by fperm hmLo) fun candsC mc hcC htakeC hmC => ?_
          sym => fsteps_nogrp; ftactic =>
            exact hDone tmpLo candsC mc htLo hcC (by rwa [htakeC]) (by fperm hmC)

private theorem cc_mergesort_wp (Γ : Env) {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64} {nc : BitVec 32}
    {cands0 deg tmp0 : List (BitVec 32)} {arrLen : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hnc2 : 2 ≤ nc.toNat) (hnc_le : nc.toNat ≤ arrLen) (harr30 : arrLen < 2 ^ 30)
    (hcL0 : cands0.length = arrLen) (hdL : deg.length = arrLen) (htL0 : tmp0.length = arrLen)
    (hbd0 : ∀ x ∈ cands0.take nc.toNat, x.toNat < arrLen)
    (hm0 : (array (t := i32) candsPtr cands0 ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmp0 ⋆ R) m0)
    (hK : ∀ (cands' tmp' : List (BitVec 32)) (m' : Mem 64),
      cands'.length = arrLen → tmp'.length = arrLen →
      (cands'.take nc.toNat).Perm (cands0.take nc.toNat) →
      (array (t := i32) candsPtr cands' ⋆ array (t := i32) degPtr deg ⋆
        array (t := i32) tmpPtr tmp' ⋆ R) m' → Q (nc, ()) m') :
    wp Γ Q X (ccMergeSortAst candsPtr degPtr tmpPtr nc) m0 := by
  let base := cands0.take nc.toNat
  unfold ccMergeSortAst
  refine wp_while_state1 (t := i32)
    (α := BitVec 32 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => nc.toNat - s.1.toNat)
    (fun (w, tmp, cands) mw =>
      1 ≤ w.toNat ∧ w.toNat < 2 * nc.toNat ∧ tmp.length = arrLen ∧ cands.length = arrLen ∧
      (cands.take nc.toNat).Perm base ∧
      (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
        array (t := i32) tmpPtr tmp ⋆ R) mw) ?_ ?_
  · intro _ hJw
    sym => fsteps_nogrp; ftactic =>
      exact hJw (1#32, tmp0, cands0) m0
        ⟨by decide, Nat.lt_of_lt_of_le (by decide : 1 < 4)
          (Nat.mul_le_mul_left 2 hnc2), htL0, hcL0, List.Perm.refl _, hm0⟩
  · rintro _ ⟨w, tmpW, candsW⟩ mw ⟨hw1, _hw_bd, htW, hcW, hpermW, hmW⟩ hJw
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hw_lt : w.toNat < nc.toNat := by assumption
          have hw2_eq := cc_shl1_toNat hw_lt hnc_le harr30
          have hbdW : ∀ (i : Nat) (hi : i < nc.toNat),
              (candsW[i]'(hcW.symm ▸ Nat.lt_of_lt_of_le hi hnc_le)).toNat < arrLen :=
            fun i hi => by
              have hi' : i < (candsW.take nc.toNat).length := by
                rw [List.length_take_of_le (hcW.symm ▸ hnc_le)]; exact hi
              have hmem : candsW[i]'(hcW.symm ▸ Nat.lt_of_lt_of_le hi hnc_le) ∈
                  candsW.take nc.toNat :=
                List.getElem_take (h := hi') ▸ List.getElem_mem hi'
              exact hbd0 _ (hpermW.subset hmem)
          exact ms_lo_loop_wp hw1 hw_lt hnc_le harr30 hcW hdL htW hbdW hmW
            fun tmpLo candsC mc htLo hcC hpermLo hmC =>
              hJw (w <<< (1 : Nat), tmpLo, candsC) mc
                (by dsimp only; rw [hw2_eq, Nat.two_mul]; exact cc_sub_add_lt hw_lt hw1)
                ⟨hw2_eq ▸ Nat.le_trans hw1 (Nat.le_mul_of_pos_left _ Nat.zero_lt_two),
                 hw2_eq ▸ Nat.mul_lt_mul_of_pos_left hw_lt Nat.zero_lt_two,
                 htLo, hcC, hpermLo.trans hpermW, hmC⟩
      · ftactic => exact hK candsW tmpW mw hcW htW hpermW hmW

/-! ## 3. Collection Invariant, Occurrence Helper & Top-Level WP -/

private def CollectInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (nc : BitVec 32) (v : Nat)
    (fl ws1 ws2 : List (BitVec 32)) (m : Mem 64) : Prop :=
  (nc.toNat ≤ v ∧ v ≤ h.cur_vars.toNat) ∧
  (fl.length = h.max_vars.toNat ∧ ws1.length = 2 * h.max_vars.toNat ∧
    ws2.length = 2 * h.max_vars.toNat) ∧
  (FlagsMaskOk h.max_vars.toNat vs.flags fl ∧ (∀ x ∈ ws1.take nc.toNat, x.toNat < v) ∧
    (ws1.take nc.toNat).Nodup) ∧
  (∀ x ∈ ws1.take nc.toNat, CandOk h vs x) ∧
  ccHeap hp h vs fl vs.wsort ws1 ws2 R m

private theorem collectInv_noop {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : Nat} {fl ws1 ws2 : List (BitVec 32)} {m : Mem 64}
    (hc : CollectInv hp h vs R nc v fl ws1 ws2 m) (hv : v < h.cur_vars.toNat) :
    CollectInv hp h vs R nc (v + 1) fl ws1 ws2 m :=
  ⟨⟨Nat.le_succ_of_le hc.1.1, hv⟩, hc.2.1,
   ⟨hc.2.2.1.1, fun x hx => Nat.lt_succ_of_lt (hc.2.2.1.2.1 x hx), hc.2.2.1.2.2⟩,
   hc.2.2.2.1, hc.2.2.2.2⟩

private theorem collectInv_clear_fl {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : Nat} {fl fl' ws1 ws2 : List (BitVec 32)}
    {m m' : Mem 64} (hc : CollectInv hp h vs R nc v fl ws1 ws2 m)
    (hv : v < h.cur_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hfl_eq : fl' = fl.set v ((fl[v]'(hc.2.1.1.symm ▸ Nat.lt_of_lt_of_le hv hcv_le)) &&&
      ~~~swpFlSweep))
    (hm' : ccHeap hp h vs fl' vs.wsort ws1 ws2 R m') :
    CollectInv hp h vs R nc (v + 1) fl' ws1 ws2 m' :=
  have hv_fl : v < fl.length := hc.2.1.1.symm ▸ Nat.lt_of_lt_of_le hv hcv_le
  ⟨⟨Nat.le_succ_of_le hc.1.1, hv⟩,
   ⟨by rw [hfl_eq, List.length_set]; exact hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2⟩,
   ⟨by rw [hfl_eq]; exact flagsMaskOk_clear hc.2.2.1.1 hv_fl,
    fun x hx => Nat.lt_succ_of_lt (hc.2.2.1.2.1 x hx), hc.2.2.1.2.2⟩, hc.2.2.2.1, hm'⟩

private theorem collectInv_push {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : BitVec 64}
    {fl ws1 ws1' ws2 ws2' : List (BitVec 32)} {m m' : Mem 64}
    (hc : CollectInv hp h vs R nc v.toNat fl ws1 ws2 m)
    (hv : v.toNat < h.cur_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hprev : vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hnext : vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hfirst : vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v.toNat)
    (hws1_eq : ws1' = ws1.set nc.toNat (v.setWidth 32))
    (hws2_len : ws2'.length = 2 * h.max_vars.toNat)
    (hm' : ccHeap hp h vs fl vs.wsort ws1' ws2' R m') :
    CollectInv hp h vs R (nc + 1#32) (v.toNat + 1) fl ws1' ws2' m' := by
  have hv_mv := Nat.lt_of_lt_of_le hv hcv_le; have hnc_mv := Nat.lt_of_le_of_lt hc.1.1 hv_mv
  have hnc_lt : nc.toNat < ws1.length := hc.2.1.2.1.symm ▸ sweep_lt_2mul hnc_mv
  have hnc1 := sweep_bv32_add1_db hnc_mv (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
    (sweep_lt30_of_db hmv)
  have hv32 : (v.setWidth 32).toNat = v.toNat :=
    Common.bv64_setWidth32_toNat (Nat.lt_trans (sweep_lt31_of_db hv_mv hmv) (by decide))
  have htake : ws1'.take (nc + 1#32).toNat = ws1.take nc.toNat ++ [v.setWidth 32] := by
    rw [hws1_eq, hnc1]; exact Lib.KissatBvKit.list_take_succ_set_eq hnc_lt
  have hnotmem : v.setWidth 32 ∉ ws1.take nc.toNat := fun hmem =>
    Nat.lt_irrefl v.toNat (hv32 ▸ hc.2.2.1.2.1 _ hmem)
  refine ⟨⟨hnc1 ▸ Nat.add_le_add_right hc.1.1 1, hv⟩,
    ⟨hc.2.1.1, by rw [hws1_eq, List.length_set]; exact hc.2.1.2.1, hws2_len⟩,
    ⟨hc.2.2.1.1, ?_, ?_⟩, ?_, hm'⟩
  · intro x hx; rw [htake, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.lt_succ_of_lt (hc.2.2.1.2.1 x hx)
    · exact hv32 ▸ Nat.lt_succ_self _
  · rw [htake, List.nodup_append]
    refine ⟨hc.2.2.1.2.2, by simp, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnotmem ha
  · intro x hx; rw [htake, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc.2.2.2.1 x hx
    · exact ⟨hv32 ▸ hv, by simpa [hv32] using hprev, by simpa [hv32] using hnext,
        by simpa [hv32] using hfirst⟩

private theorem cc_occCountOk {h : FullHdr} {vs : ArrVals}
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepCollectCandsArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    OccCountOk vs.watch_vec vs.watch_stk lit :=
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  { wvec_lt := hwv_len ▸
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hb.dense.max_vars_lt (by decide)) (by decide)
    wstk_lt := hws_len ▸ Nat.lt_trans hb.dense.wcap_lt (by decide)
    lit_in := hwv_len ▸ sweep_2l1_lt hlit hb.dense.cur_vars_le
    slice_le := hws_len ▸ Nat.le_trans (hlay.bounds lit.toNat hlit) hb.dense.wlen_le }

private theorem cc_call_occ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {lit : BitVec 32} {cap : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepCollectCandsArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_count_occurrences"
        (Arg.var hp, Arg.var lit, Arg.var cap, ()) k) m :=
  wp_call_of_spec _ k
    (hOcc (hp, lit, cap, ()) m (fun r m' => wp Γ Q X (k r) m') X
      ⟨h, vs.watch_vec, vs.watch_stk, _,
       cc_occCountOk hb hlen hlay hlit, ccHeap_to_occ hm, fun r => hk r⟩)

private theorem cc_finish_q {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 base : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {nc : BitVec 32} {Q : Post [i32]}
    (hQ : ∀ (nc : BitVec 32) (fl' wsrt' ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
      let vs' :=
        (((vs.set .flags fl').set .wsort wsrt').set .work_stk1 ws1').set .work_stk2 ws2'
      fl'.length = h.max_vars.toNat → wsrt'.length = 2 * h.max_vars.toNat →
      ws1'.length = 2 * h.max_vars.toNat → ws2'.length = 2 * h.max_vars.toNat →
      (∀ v < h.max_vars.toNat,
        (fl'[v]?.getD 0#32 &&& ~~~swpFlSweep) = (vs.flags[v]?.getD 0#32 &&& ~~~swpFlSweep)) →
      nc.toNat ≤ h.cur_vars.toNat →
      (∀ i < nc.toNat, (ws1'[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
      (∀ i < nc.toNat, ∀ j < nc.toNat, i ≠ j → ws1'[i]? ≠ ws1'[j]?) →
      (∀ i < nc.toNat,
        let v := (ws1'[i]?.getD 0#32).toNat
        vs.tarjan_reach[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        vs.tarjan_reach[h.cur_vars.toNat + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v) →
      (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs' ⋆ R) m' →
      Q (nc, ()) m')
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hflL : fl.length = h.max_vars.toNat)
    (hwsrtL : wsrt.length = 2 * h.max_vars.toNat) (hws1L : ws1.length = 2 * h.max_vars.toNat)
    (hws2L : ws2.length = 2 * h.max_vars.toNat) (hflM : FlagsMaskOk h.max_vars.toNat vs.flags fl)
    (hnc : nc.toNat ≤ h.cur_vars.toNat) (hperm : (ws1.take nc.toNat).Perm base)
    (hnd : base.Nodup) (hok : ∀ x ∈ base, CandOk h vs x) (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    Q (nc, ()) m := by
  have hnc_ws1 : nc.toNat ≤ ws1.length :=
    hws1L.symm ▸ Nat.le_trans hnc (Nat.le_trans hcv_le (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))
  rcases candOk_of_perm hnc_ws1 hperm hok with ⟨hbd, hun⟩
  exact hQ nc fl wsrt ws1 ws2 m hflL hwsrtL hws1L hws2L hflM hnc hbd
    (nodup_of_perm hnc_ws1 hperm hnd) hun (ccHeap_to_arrSet hm)

private theorem cc_prol_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {gu : List (BitVec 32)} (R1 : Mem 64 → Prop) {m : Mem 64}
    {kCollect : Val i64 → Val i64 → Val i64 → Val .bool → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Expr Val Cont [i32]}
    (hgu_len : gu.length = 64)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ R1) m)
    (hRet0 : Q (0#32, ()) m)
    (hk : ∀ (max_occ : BitVec 64) (inc_flag : Bool),
      0 < h.cur_vars.toNat →
      wp Γ Q X
        (kCollect h.cur_vars h.glue_used max_occ inc_flag h.tarjan_reach
          (h.tarjan_reach + h.cur_vars * 4#64) h.work_stk1 h.work_stk2 h.wsort h.flags h.values)
        m) :
    wp Γ Q X (ccProlSlice hp kCollect) m := by
  dsimp only [ccProlSlice]
  sym =>
    fsteps_nogrp
    ftactic =>
      have hcv_ne : h.cur_vars ≠ 0#64 := by assumption
      have hcv_pos : 0 < h.cur_vars.toNat :=
        Nat.pos_of_ne_zero fun hz => hcv_ne (BitVec.eq_of_toNat_eq hz)
      refine wp_join_state1 (fun comp : BitVec 32 => comp) (fun _ mj => mj = m)
        (fun _ _ mj hmj => by
          subst hmj; rw [Blocks.get_here]; dsimp only
          sym => fsteps_nogrp; ftactic => exact hk _ _ hcv_pos)
        (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))

private theorem cc_iter_post_occ_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {max_occ pCands pDeg pFl : BitVec 64} {nc : BitVec 32} {v dp dn : BitVec 64}
    {fl ws1 ws2 : List (BitVec 32)} (R2 : Mem 64 → Prop) {ml : Mem 64}
    {JsIn : Cont [i32, i64]}
    (hv_fl : v.toNat < fl.length)
    (hv_ws2 : v.toNat < ws2.length)
    (hnc_ws1 : nc.toNat < ws1.length)
    (hml : (array (t := i32) pFl fl ⋆ array (t := i32) pCands ws1 ⋆
      array (t := i32) pDeg ws2 ⋆ R2) ml)
    (hClear : ∀ fl' m_fl,
      fl' = fl.set v.toNat ((fl[v.toNat]'hv_fl) &&& ~~~swpFlSweep) →
      (array (t := i32) pFl fl' ⋆ array (t := i32) pCands ws1 ⋆
        array (t := i32) pDeg ws2 ⋆ R2) m_fl →
      JsIn (nc, v, ()) m_fl)
    (hPush : ∀ ws1' ws2' m_up,
      ws1' = ws1.set nc.toNat (v.setWidth 32) →
      ws2'.length = ws2.length →
      (array (t := i32) pFl fl ⋆ array (t := i32) pCands ws1' ⋆
        array (t := i32) pDeg ws2' ⋆ R2) m_up →
      JsIn (nc + 1#32, v, ()) m_up) :
    wp Γ Q X (ccIterPostOccAst max_occ pCands pDeg pFl nc v (JsIn, ()) dp dn) ml := by
  unfold ccIterPostOccAst; dsimp only [ccIterPostOccSub]
  refine wp_join_state (ts := [i32])
    (α := BitVec 32) (fun x => (x, ())) (fun nc' mj3 => JsIn (nc', v, ()) mj3)
    (fun _ _ _ h => by rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic => exact h)
    ?_
  intro _ _
  refine wp_join_state0 (α := Unit) (fun _ mj3 => mj3 = ml)
    (fun _ ⟨⟩ mj3 hmj3 => by
      subst mj3; rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_fl fl' fl'_eq _ hm_fl
          exact hClear fl' m_fl fl'_eq (by fperm hm_fl))
    ?_
  intro _ hJfl
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state1 (fun d32 : BitVec 32 => d32) (fun _ mj3 => mj3 = ml)
          (fun _ d32 mj3 hmj3 => by
            subst mj3; rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ ws2' _ ws2'_h _ m_up ws1' ws1'_eq _ hm_up
                exact hPush ws1' ws2' m_up ws1'_eq ws2'_h (by fperm hm_up))
          (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
    · ftactic => exact hJfl () ml rfl
    · ftactic => exact hJfl () ml rfl
    · ftactic => exact hJfl () ml rfl
    · ftactic => exact hJfl () ml rfl

private theorem cc_iter_pre_occ_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {pGu pPrev pNext pFl pVal : BitVec 64} {inc_flag : Bool}
    {nc : BitVec 32} {v : BitVec 64}
    {fl trc_tk trc_dr gu : List (BitVec 32)} {vals : List (BitVec 8)}
    (R1 : Mem 64 → Prop) {ml : Mem 64} {JsL : Cont [i32, i64]}
    {kOcc : Tup Cont [[i32, i64]] → Expr Val Cont [i32]}
    (hv_fl : v.toNat < fl.length)
    (hv2_val : 2 * v.toNat < vals.length)
    (hv2_64 : 2 * v.toNat < 2 ^ 64)
    (hv_tk : v.toNat < trc_tk.length)
    (hv_dr : v.toNat < trc_dr.length)
    (hgu_len : gu.length = 64)
    (hml : (array (t := i32) pFl fl ⋆ array (t := i8) pVal vals ⋆
      array (t := i32) pPrev trc_tk ⋆ array (t := i32) pNext trc_dr ⋆
      array (t := i32) pGu gu ⋆ R1) ml)
    (hNoop : JsL (nc, v + 1#64, ()) ml)
    (hOccGo : ∀ JsIn : Cont [i32, i64],
      trc_tk[v.toNat]'hv_tk = 0xFFFFFFFF#32 →
      trc_dr[v.toNat]'hv_dr = 0xFFFFFFFF#32 →
      gu[6]'(hgu_len.symm ▸ (by decide : 6 < 64)) ≠ v.setWidth 32 →
      (∀ nc' m', (nc' = nc ∨ nc' = nc + 1#32) → JsL (nc', v + 1#64, ()) m' →
        JsIn (nc', v, ()) m') →
      wp Γ Q X (kOcc (JsIn, ())) ml) :
    wp Γ Q X (ccIterPreOccSlice pGu inc_flag pPrev pNext pFl pVal (JsL, ()) nc v kOcc) ml := by
  dsimp only [ccIterPreOccSlice]
  have hv_shl : (v <<< (1 : Nat)).toNat = 2 * v.toNat := Common.bv64_shl1_nat_toNat hv2_64
  have hv_val_inb : (v <<< (1 : Nat)).toNat < vals.length := hv_shl ▸ hv2_val
  have hgu6 : 6 < gu.length := hgu_len.symm ▸ (by decide : 6 < 64)
  refine wp_join_state (ts := [i32, i64])
    (α := BitVec 32) (fun nc' => (nc', v, ()))
    (fun nc' mj' => JsL (nc', v + 1#64, ()) mj')
    (fun _ _ _ h => by rw [Blocks.get_here]; dsimp only; sym => fsteps_nogrp; ftactic => exact h)
    ?_
  intro JsIn hJin
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (α := Unit) (fun _ mj' => mj' = ml)
        (fun _ ⟨⟩ mj' hmj' => by
          subst mj'; rw [Blocks.get_here]
          refine wp_join_state0 (α := Unit) (fun _ mj2 => mj2 = ml)
            (fun _ ⟨⟩ mj2 hmj2 => by subst mj2; rw [Blocks.get_here]; sym => fsteps_nogrp) ?_
          intro _ hJskip
          sym =>
            fsteps_nogrp
            · ftactic => exact hJskip () ml rfl
            · ftactic => exact hJskip () ml rfl
            · ftactic => exact hJskip () ml rfl
            · ftactic =>
                exact hOccGo JsIn (by assumption) (by assumption) (by assumption)
                  (fun nc' m' _ h => hJin nc' m' h)) ?_
      intro _ hJinc
      sym =>
        fsteps_nogrp
        · ftactic => exact hJinc () ml rfl
        · ftactic => exact hJinc () ml rfl

private theorem cc_collect_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    {hp max_occ : BitVec 64} {inc_flag : Bool} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : BitVec 64}
    {fl ws1 ws2 : List (BitVec 32)} {ml : Mem 64} {JsL : Cont [i32, i64]}
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepCollectCandsArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hv_lt : v.toNat < h.cur_vars.toNat)
    (hcL : CollectInv hp h vs R nc v.toNat fl ws1 ws2 ml)
    (hNext : ∀ nc' fl' ws1' ws2' mj',
      CollectInv hp h vs R nc' (v.toNat + 1) fl' ws1' ws2' mj' →
      JsL (nc', v + 1#64, ()) mj') :
    wp Γ Q X
      (ccCollectIterAst hp max_occ h.glue_used inc_flag h.tarjan_reach
        (h.tarjan_reach + h.cur_vars * 4#64) h.work_stk1 h.work_stk2 h.flags h.values
        (JsL, ()) nc v) ml := by
  unfold ccCollectIterAst
  have hmv := hb.dense.max_vars_lt
  have hcv_le := hb.dense.cur_vars_le
  have hv_mv := Nat.lt_of_lt_of_le hv_lt hcv_le
  have hv30 := Nat.lt_trans hv_mv (sweep_lt30_of_db hmv)
  have hva_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hflL := hcL.2.1.1; have hws1L := hcL.2.1.2.1; have hws2L := hcL.2.1.2.2
  have hmL := hcL.2.2.2.2
  have hcv_trc : h.cur_vars.toNat ≤ vs.tarjan_reach.length :=
    htrc_len.symm ▸ Nat.le_trans hcv_le (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
  have htk_len : (vs.tarjan_reach.take h.cur_vars.toNat).length = h.cur_vars.toNat :=
    List.length_take_of_le hcv_trc
  have hdr_len : (vs.tarjan_reach.drop h.cur_vars.toNat).length =
      2 * h.max_vars.toNat - h.cur_vars.toNat := by rw [List.length_drop, htrc_len]
  have hm_pre : (array (t := i32) h.flags fl ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tarjan_reach (vs.tarjan_reach.take h.cur_vars.toNat) ⋆
      array (t := i32) (h.tarjan_reach + h.cur_vars * 4#64)
        (vs.tarjan_reach.drop h.cur_vars.toNat) ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R)) ml := by
    have hm1 := hmL; dsimp only [ccHeap] at hm1
    rw [Lib.SortKit.array_i32_split_at h.tarjan_reach vs.tarjan_reach h.cur_vars.toNat hcv_trc,
      ← sweep_addr_u64 h.tarjan_reach h.cur_vars rfl] at hm1
    fperm hm1
  refine cc_iter_pre_occ_wp _ (hflL.symm ▸ hv_mv)
    (hva_len.symm ▸ Nat.mul_lt_mul_of_pos_left hv_mv Nat.zero_lt_two)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv30 Nat.zero_lt_two) (by decide))
    (htk_len.symm ▸ hv_lt)
    (hdr_len.symm ▸ Nat.lt_sub_of_add_lt
      (Nat.add_comm h.cur_vars.toNat v.toNat ▸ sweep_add_lt_2mul hcv_le hv_mv)) hgu_len
    hm_pre (hNext nc fl ws1 ws2 ml (collectInv_noop hcL hv_lt)) ?_
  clear hm_pre
  intro JsIn htk_ff hdr_ff hgu6_ne hJin
  have hprev : vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem_take] at htk_ff
    rw [List.getElem?_eq_getElem (htrc_len.symm ▸ sweep_lt_2mul hv_mv), Option.getD_some]
    exact htk_ff
  have hnext : vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem_drop] at hdr_ff
    rw [List.getElem?_eq_getElem (htrc_len.symm ▸ sweep_add_lt_2mul hcv_le hv_mv),
      Option.getD_some]
    exact hdr_ff
  have hfirst : vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v.toNat := by
    rw [show swpGuFirst = 6 from rfl,
      List.getElem?_eq_getElem (hgu_len.symm ▸ (by decide : 6 < 64)), Option.getD_some,
      ← Common.bv64_trunc32_eq_ofNat (Nat.lt_trans hv30 (by decide))]
    exact hgu6_ne
  have hlit0 : ((v <<< (1 : Nat)).setWidth 32).toNat < 2 * h.cur_vars.toNat :=
    (Common.bv32_lit_even hv30).symm ▸ Nat.mul_lt_mul_of_pos_left hv_lt Nat.zero_lt_two
  have hlit1 : (((v <<< (1 : Nat) ||| 1#64)).setWidth 32).toNat < 2 * h.cur_vars.toNat := by
    have hor := Common.bv64_shl1_or1_toNat (Nat.lt_trans hv30 (by decide))
    rw [Common.bv64_setWidth32_toNat (hor ▸ Nat.lt_trans
      (sweep_2mul_lt_of_lt hv30 1 (by decide)) (by decide)), hor]
    exact sweep_2mul_lt_of_lt hv_lt 1 (by decide)
  unfold ccIterOccAst; dsimp only [ccIterOccSlice]
  sym => fsteps_nogrp; ftactic =>
    refine cc_call_occ hOcc hb hlen hlay hlit0 hmL fun dp => ?_
    sym => fsteps_nogrp; ftactic =>
      refine cc_call_occ hOcc hb hlen hlay hlit1 hmL fun dn => ?_
      exact cc_iter_post_occ_wp _ (hflL.symm ▸ hv_mv) (hws2L.symm ▸ sweep_lt_2mul hv_mv)
        (hws1L.symm ▸ sweep_lt_2mul (Nat.lt_of_le_of_lt hcL.1.1 hv_mv))
        (by fperm [ccHeap] hmL)
        (fun fl' m_fl hfl_eq hm_fl =>
          hJin nc m_fl (Or.inl rfl) (hNext nc fl' ws1 ws2 m_fl
            (collectInv_clear_fl hcL hv_lt hcv_le hfl_eq (by fperm [ccHeap] hm_fl))))
        (fun ws1' ws2' m_up hws1_eq hws2_eq hm_up =>
          hJin (nc + 1#32) m_up (Or.inr rfl) (hNext (nc + 1#32) fl ws1' ws2' m_up
            (collectInv_push hcL hv_lt hcv_le hmv hprev hnext hfirst hws1_eq
              (hws2_eq.trans hws2L) (by fperm [ccHeap] hm_up))))

/-- FrameCalc WP soundness proof for `kissat_sweep_collect_candidates`. -/
public theorem kissat_sweep_collect_candidates_wp (Γ : Env)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) :
    ∀ args m Q X, sweepCollectCandsSpec args m Q X →
      Func.wp Γ kissat_sweep_collect_candidates_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm0, hQ⟩
  have hmv := hb.dense.max_vars_lt
  have hcv_le := hb.dense.cur_vars_le
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwsrt_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hm := ccHeap_of_arrSet hm0
  clear hm0
  refine func_wp_eq (ccTopAst_eq hp) ?_
  unfold ccTopAst
  refine cc_prol_wp _ hgu_len (by fperm [ccHeap] hm)
    (cc_finish_q (base := []) hQ hcv_le hfl_len hwsrt_len hws1_len hws2_len
      (fun _ _ => rfl) (Nat.zero_le _) (by simp) List.nodup_nil (by simp) hm) ?_
  intro max_occ inc_flag _hcv_pos
  unfold ccCollectLoopAst
  let Inv1 := fun (st : BitVec 32 × BitVec 64 ×
      List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) (ml : Mem 64) =>
    CollectInv hp h vs R st.1 st.2.1.toNat st.2.2.1 st.2.2.2.1 st.2.2.2.2 ml
  refine wp_while_state (ts := [i32, i64])
    (fun st => (st.1, st.2.1, ()))
    (fun st => h.cur_vars.toNat - st.2.1.toNat) Inv1 ?_ ?_
  · intro _ hJ
    sym => fsteps_nogrp; ftactic =>
      exact hJ (0#32, 0#64, vs.flags, vs.work_stk1, vs.work_stk2) m
        ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, ⟨hfl_len, hws1_len, hws2_len⟩,
         ⟨fun _ _ => rfl, by simp, List.nodup_nil⟩, by simp, hm⟩
  · rintro _ ⟨nc, v, fl, ws1, ws2⟩ ml hcL hJ
    rw [Blocks.get_here]; dsimp only
    dsimp only [Inv1] at hcL hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := sweep_bv64_add1_of_lt hv_lt
          exact cc_collect_iter_wp hOcc hb hlen hlay hv_lt hcL
            fun nc' fl' ws1' ws2' mj' hc' =>
              hJ (nc', v + 1#64, fl', ws1', ws2') mj'
                (by dsimp only; rw [hv1]; exact cc_sub_add_lt hv_lt Nat.zero_lt_one)
                (by dsimp only [Inv1]; rw [hv1]; exact hc')
      · ftactic =>
          have hflL := hcL.2.1.1; have hws1L := hcL.2.1.2.1; have hws2L := hcL.2.1.2.2
          have hmL := hcL.2.2.2.2
          have hnc_cur : nc.toNat ≤ h.cur_vars.toNat := Nat.le_trans hcL.1.1 hcL.1.2
          unfold ccPostAst
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact cc_finish_q (base := ws1.take nc.toNat) hQ hcv_le hflL hwsrt_len
                  hws1L hws2L hcL.2.2.1.1 hnc_cur (List.Perm.refl _) hcL.2.2.1.2.2 hcL.2.2.2.1 hmL
            · ftactic =>
                have hnc_ge2 : 2 ≤ nc.toNat := Nat.not_lt.mp (by assumption)
                have h2mv_le := Nat.le_trans hcv_le (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
                refine cc_mergesort_wp Γ (arrLen := 2 * h.max_vars.toNat) hnc_ge2
                  (Nat.le_trans hnc_cur h2mv_le)
                  ((by decide : 2 * (2 * dimacsBound) = 2 ^ 30) ▸
                    Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two)
                  hws1L hws2L hwsrt_len
                  (fun x hx => Nat.lt_of_lt_of_le (hcL.2.2.2.1 x hx).1 h2mv_le)
                  (ccHeap_to_ms hmL) ?_
                intro ws1' wsrt' m' hws1' hwsrt' hperm' hm'
                exact cc_finish_q hQ hcv_le hflL hwsrt' hws1' hws2L hcL.2.2.1.1 hnc_cur
                  hperm' hcL.2.2.1.2.2 hcL.2.2.2.1 (ccHeap_of_ms hm')

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
