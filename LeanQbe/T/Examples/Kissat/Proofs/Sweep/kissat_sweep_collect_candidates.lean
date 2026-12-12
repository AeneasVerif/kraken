/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_collect_candidates
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_count_occurrences
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_sweep_collect_candidates`
(`Proofs.Sweep.kissat_sweep_collect_candidates`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep

/-! ## 1. Heap Views, BitVec & List-Slice Permutation Helpers -/

private abbrev ccHeap (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (fl wsrt ws1 ws2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
  array (t := i8) h.values vs.values ⋆
  array (t := i32) h.flags fl ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆
  array (t := i32) h.watch_stk vs.watch_stk ⋆
  array (t := i32) h.wsort wsrt ⋆
  array (t := i32) h.work_stk1 ws1 ⋆
  array (t := i32) h.work_stk2 ws2 ⋆
  array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
  array (t := i32) h.glue_used vs.glue_used ⋆
  R

private theorem ccHeap_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs ⋆ R) m) :
    ccHeap hp h vs vs.flags vs.wsort vs.work_stk1 vs.work_stk2 R m := by
  dsimp only [ccHeap]
  unfold sweepCollectCandsArrs ArrSet at hm
  simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrset_simp, sep_emp, sep_assoc] at hm
  exact sep_cast hm (by ac_rfl)

private theorem ccHeap_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs
      ((((vs.set .flags fl).set .wsort wsrt).set .work_stk1 ws1).set .work_stk2 ws2) ⋆ R) m := by
  dsimp only [ccHeap] at hm
  simp only [sweepCollectCandsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  exact sep_cast hm (by ac_rfl)

private theorem ccHeap_to_occ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.wsort wsrt ⋆ array (t := i32) h.work_stk1 ws1 ⋆
       array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by
  dsimp only [ccHeap] at hm
  exact sep_cast hm (by ac_rfl)

private theorem ccHeap_to_ms {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort wsrt ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m := by
  dsimp only [ccHeap] at hm
  exact sep_cast hm (by ac_rfl)

private theorem ccHeap_of_ms {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl wsrt ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort wsrt ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags fl ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆ R)) m) :
    ccHeap hp h vs fl wsrt ws1 ws2 R m := by
  dsimp only [ccHeap]
  exact sep_cast hm (by ac_rfl)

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
    rw [List.getElem?_set_self hv, Option.getD_some]
    have h0 := hfl i hi
    rw [List.getElem?_eq_getElem hv, Option.getD_some] at h0
    rw [BitVec.and_assoc, BitVec.and_self]
    exact h0
  · rw [List.getElem?_set_ne (Ne.symm hiv)]
    exact hfl i hi

private theorem bv32_add1_toNat {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega

private theorem bv32_shl1_toNat {x : BitVec 32} (hx : 2 * x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega

private theorem bv64_shl1_or1_toNat {v : BitVec 64} (hv : 2 * v.toNat + 1 < 2 ^ 64) :
    (v <<< (1 : Nat) ||| 1#64).toNat = 2 * v.toNat + 1 := by
  have hsh : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_or, hsh]; change (2 * v.toNat ||| 1) = 2 * v.toNat + 1
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : (2 * v.toNat + 1) / 2 = v.toNat := by omega
    have h2 : (2 * v.toNat) / 2 = v.toNat := by omega
    simp [Nat.testBit_succ, h1, h2]

private theorem bv32_add_toNat {x y : BitVec 32} (hxy : x.toNat + y.toNat < 2 ^ 32) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hxy

private noncomputable def listSlice {α : Type _} (xs : List α) (a b : Nat) : List α :=
  (xs.drop a).take (b - a)

private theorem listSlice_empty {α : Type _} (xs : List α) (a : Nat) :
    listSlice xs a a = [] := by
  simp [listSlice]

private theorem listSlice_append_one {α : Type _} {xs : List α} {a i : Nat}
    (ha : a ≤ i) (hi : i < xs.length) :
    listSlice xs a (i + 1) = listSlice xs a i ++ [xs[i]'hi] := by
  unfold listSlice
  have hsub : i + 1 - a = (i - a) + 1 := by omega
  rw [hsub, List.take_add_one]
  have hget : (xs.drop a)[i - a]? = some (xs[i]'hi) := by
    rw [List.getElem?_drop, show a + (i - a) = i by omega, List.getElem?_eq_getElem hi]
  rw [hget]
  simp

private theorem listSlice_set_ge {α : Type _} {xs : List α} {a b i : Nat} {x : α}
    (hbi : b ≤ i) :
    listSlice (xs.set i x) a b = listSlice xs a b := by
  apply List.ext_getElem?
  intro k
  simp only [listSlice, List.getElem?_take, List.getElem?_drop]
  split
  · next hk => rw [List.getElem?_set_ne (by omega)]
  · rfl

private theorem listSlice_set_at_end {α : Type _} {xs : List α} {a i : Nat} {x : α}
    (ha : a ≤ i) (hi : i < xs.length) :
    listSlice (xs.set i x) a (i + 1) = listSlice xs a i ++ [x] := by
  have hi' : i < (xs.set i x).length := by simp [hi]
  rw [listSlice_append_one ha hi', listSlice_set_ge (Nat.le_refl i), List.getElem_set_self]

private theorem take_set_ge {α : Type _} {xs : List α} {a i : Nat} {x : α}
    (hai : a ≤ i) :
    (xs.set i x).take a = xs.take a := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take]
  split
  · next hk => rw [List.getElem?_set_ne (by omega)]
  · rfl

private theorem take_set_at_end {α : Type _} {xs : List α} {i : Nat} {x : α}
    (hi : i < xs.length) :
    (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  simpa [listSlice] using listSlice_set_at_end (a := 0) (Nat.zero_le i) hi (x := x)

private theorem take_eq_take_append_slice {α : Type _} (xs : List α) {a b : Nat} (hab : a ≤ b) :
    xs.take b = xs.take a ++ listSlice xs a b := by
  unfold listSlice
  apply List.ext_getElem?
  intro k
  by_cases hka : k < (xs.take a).length
  · rw [List.getElem?_append_left hka, List.getElem?_take_of_lt (by
      have := List.length_take_le a xs; omega), List.getElem?_take_of_lt (by
      have := List.length_take_le a xs; omega)]
  · rw [List.getElem?_append_right (Nat.not_lt.mp hka)]
    by_cases hla : a ≤ xs.length
    · have hlen : (xs.take a).length = a := List.length_take_of_le hla
      rw [hlen] at hka ⊢
      simp only [List.getElem?_take, List.getElem?_drop]
      by_cases hkb : k < b
      · have h1 : k - a < b - a := by omega
        simp [hkb, h1, show a + (k - a) = k by omega]
      · have h1 : ¬ (k - a < b - a) := by omega
        simp [hkb, h1]
    · have hlen : (xs.take a).length = xs.length := by rw [List.take_of_length_le (by omega)]
      rw [hlen] at hka ⊢
      have hge : xs.length ≤ k := Nat.not_lt.mp hka
      simp only [List.getElem?_take, List.getElem?_drop]
      by_cases hkb : k < b
      · rw [ite_eq_left hkb, List.getElem?_eq_none (by omega)]
        by_cases h1 : k - xs.length < b - a
        · rw [ite_eq_left h1, List.getElem?_eq_none (by omega)]
        · rw [ite_eq_right h1]
      · rw [ite_eq_right hkb]
        by_cases h1 : k - xs.length < b - a
        · rw [ite_eq_left h1, List.getElem?_eq_none (by omega)]
        · rw [ite_eq_right h1]

private theorem listSlice_append_slice {α : Type _} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    listSlice xs a c = listSlice xs a b ++ listSlice xs b c := by
  unfold listSlice
  have h := take_eq_take_append_slice (xs.drop a) (a := b - a) (b := c - a) (by omega)
  rw [h]; congr 1; unfold listSlice
  rw [List.drop_drop, show a + (b - a) = b by omega, show c - a - (b - a) = c - b by omega]

private theorem perm_merge_left {α : Type _} {A B C : List α} {x : α}
    (hp : A.Perm (B ++ C)) : (A ++ [x]).Perm ((B ++ [x]) ++ C) := by
  refine (hp.append_right [x]).trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left B (List.perm_append_comm)

private theorem perm_merge_right {α : Type _} {A B C : List α} {x : α}
    (hp : A.Perm (B ++ C)) : (A ++ [x]).Perm (B ++ (C ++ [x])) := by
  rw [← List.append_assoc]
  exact hp.append_right [x]

private theorem list_nodup_getElem_ne {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      i ≠ j → xs[i]'hi ≠ xs[j]'hj
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq ▸ List.getElem_mem _)
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => fun heq => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hnd heq
    exact hnd.1 (heq.symm ▸ List.getElem_mem _)
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hne => by
    simp only [List.nodup_cons] at hnd
    exact list_nodup_getElem_ne hnd.2 (by simp at hi; exact hi) (by simp at hj; exact hj) (by omega)
  | _ :: _, _, 0, 0, _, _, hne => absurd rfl hne

private theorem candOk_of_perm {h : FullHdr} {vs : ArrVals} {xs base : List (BitVec 32)} {n : Nat}
    (hn : n ≤ xs.length) (hp : (xs.take n).Perm base)
    (hok : ∀ x ∈ base, CandOk h vs x) :
    (∀ i < n, (xs[i]?.getD 0#32).toNat < h.cur_vars.toNat) ∧
    (∀ i < n,
      let v := (xs[i]?.getD 0#32).toNat
      vs.tarjan_reach[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      vs.tarjan_reach[h.cur_vars.toNat + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v) := by
  have hmem : ∀ i < n, CandOk h vs (xs[i]?.getD 0#32) := by
    intro i hi
    have hlt : i < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hin : xs[i]'hlt ∈ xs.take n := by
      have hi' : i < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hi
      have heq : (xs.take n)[i]'hi' = xs[i]'hlt := List.getElem_take
      rw [← heq]; exact List.getElem_mem hi'
    exact hok _ (hp.subset hin)
  exact ⟨fun i hi => (hmem i hi).1, fun i hi => (hmem i hi).2⟩

private theorem nodup_of_perm {xs base : List (BitVec 32)} {n : Nat}
    (hn : n ≤ xs.length) (hp : (xs.take n).Perm base) (hnd : base.Nodup) :
    ∀ i < n, ∀ j < n, i ≠ j → xs[i]? ≠ xs[j]? := by
  have hnd' : (xs.take n).Nodup := hp.nodup_iff.mpr hnd
  intro i hi j hj hij hEq
  have hi' : i < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hi
  have hj' : j < (xs.take n).length := by rw [List.length_take_of_le hn]; exact hj
  have hne := list_nodup_getElem_ne hnd' hi' hj' hij
  simp only [List.getElem_take] at hne
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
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
    Expr.jnz (Arg.var p.1) (Expr.ret (Arg.var nc, ()))
      (ccMergeSortAst candsPtr degPtr tmpPtr nc)

private noncomputable def ccIterPostOccAst
    (max_occ pCands pDeg pFl : Val i64) (nc : Val i32) (v : Val i64)
    (JsIn : Tup Cont [[i32, i64]]) (dp dn : Val i64) : Expr Val Cont [i32] :=
  ccIterPostOccSub max_occ pCands pDeg pFl nc v JsIn dp dn

private noncomputable def ccIterOccAst
    (hp max_occ pCands pDeg pFl : Val i64) (nc : Val i32) (v : Val i64)
    (JsIn : Tup Cont [[i32, i64]]) : Expr Val Cont [i32] :=
  ccIterOccSlice hp max_occ v fun dp dn =>
    ccIterPostOccAst max_occ pCands pDeg pFl nc v JsIn dp dn

private noncomputable def ccCollectIterAst
    (hp max_occ pGu : Val i64) (inc_flag : Val .bool)
    (pPrev pNext pCands pDeg pFl pVal : Val i64)
    (JsL : Tup Cont [[i32, i64]]) (nc : Val i32) (v : Val i64) : Expr Val Cont [i32] :=
  ccIterPreOccSlice pGu inc_flag pPrev pNext pFl pVal JsL nc v fun JsIn =>
    ccIterOccAst hp max_occ pCands pDeg pFl nc v JsIn

private noncomputable def ccCollectLoopAst
    (hp cv pGu max_occ : Val i64) (inc_flag : Val .bool)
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

set_option maxRecDepth 8192 in
private theorem ccTopAst_eq (hp : Val i64) :
    kissat_sweep_collect_candidates_body Val Cont (hp, ()) = ccTopAst hp :=
  rfl

attribute [irreducible] msDrainLoopAst msMergeIterAst msMergeLoopAst msCopyLoopAst msLoLoopAst
  ccMergeSortAst ccPostAst ccIterPostOccAst ccIterOccAst ccCollectIterAst ccCollectLoopAst ccTopAst

private structure MsInv (candsPtr degPtr tmpPtr : BitVec 64)
    (cands deg tmp0 : List (BitVec 32)) (R : Mem 64 → Prop) (arrLen : Nat)
    (lo mid hi li ri oi : BitVec 32) (tmp : List (BitVec 32)) (m : Mem 64) : Prop where
  li_lo : lo.toNat ≤ li.toNat
  li_mid : li.toNat ≤ mid.toNat
  ri_mid : mid.toNat ≤ ri.toNat
  ri_hi : ri.toNat ≤ hi.toNat
  oi_eq : oi.toNat = lo.toNat + (li.toNat - lo.toNat) + (ri.toNat - mid.toNat)
  tmp_len : tmp.length = arrLen
  pre_eq : tmp.take lo.toNat = tmp0.take lo.toNat
  perm : (listSlice tmp lo.toNat oi.toNat).Perm
    (listSlice cands lo.toNat li.toNat ++ listSlice cands mid.toNat ri.toNat)
  heap : (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
    array (t := i32) tmpPtr tmp ⋆ R) m

private theorem msInv_step_left {candsPtr degPtr tmpPtr : BitVec 64}
    {cands deg tmp0 tmp tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {arrLen : Nat}
    {lo mid hi li ri oi : BitVec 32} {m m' : Mem 64}
    (hm : MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hli : li.toNat < mid.toNat) (hhi_bd : hi.toNat ≤ arrLen) (harr31 : arrLen < 2 ^ 31)
    (hcL : cands.length = arrLen)
    (hset : tmp' = tmp.set oi.toNat (cands[li.toNat]'(by
      have := hm.ri_mid; have := hm.ri_hi; omega)))
    (hm' : (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmp' ⋆ R) m') :
    MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi (li + 1#32) ri (oi + 1#32)
      tmp' m' := by
  have h1 := hm.li_lo; have h2 := hm.li_mid; have h3 := hm.ri_mid
  have h4 := hm.ri_hi; have h5 := hm.oi_eq; have h6 := hm.tmp_len
  have hoi1 := bv32_add1_toNat (x := oi) (by omega)
  have hli1 := bv32_add1_toNat (x := li) (by omega)
  refine ⟨by omega, by omega, h3, h4, by omega,
    by rw [hset, List.length_set]; exact h6,
    by rw [hset, take_set_ge (by omega)]; exact hm.pre_eq, ?_, hm'⟩
  rw [hset, hoi1, hli1, listSlice_set_at_end (by omega) (by omega),
    listSlice_append_one h1 (by omega)]
  exact perm_merge_left hm.perm

private theorem msInv_step_right {candsPtr degPtr tmpPtr : BitVec 64}
    {cands deg tmp0 tmp tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {arrLen : Nat}
    {lo mid hi li ri oi : BitVec 32} {m m' : Mem 64}
    (hm : MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hri : ri.toNat < hi.toNat) (hhi_bd : hi.toNat ≤ arrLen) (harr31 : arrLen < 2 ^ 31)
    (hcL : cands.length = arrLen)
    (hset : tmp' = tmp.set oi.toNat (cands[ri.toNat]'(by omega)))
    (hm' : (array (t := i32) candsPtr cands ⋆ array (t := i32) degPtr deg ⋆
      array (t := i32) tmpPtr tmp' ⋆ R) m') :
    MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li (ri + 1#32) (oi + 1#32)
      tmp' m' := by
  have h1 := hm.li_lo; have h2 := hm.li_mid; have h3 := hm.ri_mid
  have h4 := hm.ri_hi; have h5 := hm.oi_eq; have h6 := hm.tmp_len
  have _ := harr31
  have hoi1 := bv32_add1_toNat (x := oi) (by omega)
  have hri1 := bv32_add1_toNat (x := ri) (by omega)
  refine ⟨h1, h2, by omega, by omega, by omega,
    by rw [hset, List.length_set]; exact h6,
    by rw [hset, take_set_ge (by omega)]; exact hm.pre_eq, ?_, hm'⟩
  rw [hset, hoi1, hri1, listSlice_set_at_end (by omega) (by omega),
    listSlice_append_one h3 (by omega)]
  exact perm_merge_right hm.perm

private theorem msInv_finish_lo {candsPtr degPtr tmpPtr : BitVec 64}
    {cands deg tmp0 tmp : List (BitVec 32)} {R : Mem 64 → Prop} {arrLen : Nat}
    {lo mid hi li ri oi : BitVec 32} {m : Mem 64}
    (hm : MsInv candsPtr degPtr tmpPtr cands deg tmp0 R arrLen lo mid hi li ri oi tmp m)
    (hli : li.toNat = mid.toNat) (hri : ri.toNat = hi.toNat)
    (hlo_mid : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat)
    (hpermLo : (tmp0.take lo.toNat).Perm (cands.take lo.toNat)) :
    (tmp.take hi.toNat).Perm (cands.take hi.toNat) := by
  have hoi : oi.toNat = hi.toNat := by have := hm.oi_eq; omega
  have hp := hm.perm
  rw [hli, hri, hoi, ← listSlice_append_slice cands hlo_mid hmid_hi] at hp
  rw [take_eq_take_append_slice tmp (a := lo.toNat) (by omega),
    take_eq_take_append_slice cands (a := lo.toNat) (by omega), hm.pre_eq]
  exact hpermLo.append hp

private theorem ms_drain_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr tmpPtr : BitVec 64} {cands tmp0 : List (BitVec 32)}
    (R1 : Mem 64 → Prop) {arrLen : Nat} {bound idx0 oi0 : BitVec 32} {m0 : Mem 64}
    {kDone : Val i32 → Expr Val Cont [i32]}
    {Inv : BitVec 32 → BitVec 32 → List (BitVec 32) → Mem 64 → Prop}
    (harr31 : arrLen < 2 ^ 31) (hbnd : bound.toNat ≤ arrLen) (hcW : cands.length = arrLen)
    (hinit : Inv idx0 oi0 tmp0 m0)
    (hinv_props : ∀ idx oi tmp m, Inv idx oi tmp m →
      idx.toNat ≤ bound.toNat ∧ tmp.length = arrLen ∧
      (idx.toNat < bound.toNat → oi.toNat < arrLen) ∧
      (array (t := i32) candsPtr cands ⋆ array (t := i32) tmpPtr tmp ⋆ R1) m)
    (hinv_step : ∀ idx oi tmp tmp' m m_s, Inv idx oi tmp m →
      ∀ hlt : idx.toNat < bound.toNat,
        tmp' = tmp.set oi.toNat (cands[idx.toNat]'(by omega)) →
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
          have hoi_inb : oi.toNat < tmp.length := by rw [htmp_len]; exact hoi_bd hlt
          have hidx1 := bv32_add1_toNat (x := idx) (by omega)
          rename_i m_s tmp' tmp'_eq _ hm_s
          exact hJd (idx + 1#32, oi + 1#32, tmp') m_s (by dsimp only; omega)
            (hinv_step idx oi tmp tmp' m m_s hI hlt tmp'_eq (sep_cast hm_s (by ac_rfl)))
      · ftactic =>
          have hge : ¬(idx.toNat < bound.toNat) := by assumption
          exact hdone idx oi tmp m hI (by omega)

private theorem ms_merge_iter_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64}
    {candsW deg tmpLo tmpM : List (BitVec 32)} {R : Mem 64 → Prop}
    {arrLen : Nat} {lo mid hi li ri oi : BitVec 32} {mm : Mem 64}
    {JsM : Cont [i32, i32, i32]}
    (harr30 : arrLen < 2 ^ 30) (hhi_le : hi.toNat ≤ arrLen)
    (hcW : candsW.length = arrLen) (hdL : deg.length = arrLen)
    (hli_lt : li.toNat < mid.toNat) (hri_lt : ri.toNat < hi.toNat)
    (hM : MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li ri oi tmpM mm)
    (hlv_lt : (candsW[li.toNat]'(by have := hM.ri_mid; have := hM.ri_hi; omega)).toNat < arrLen)
    (hrv_lt : (candsW[ri.toNat]'(by omega)).toNat < arrLen)
    (hJm : ∀ (li' ri' : BitVec 32) (tmp' : List (BitVec 32)) (m' : Mem 64),
      (mid.toNat - li'.toNat) + (hi.toNat - ri'.toNat) <
        (mid.toNat - li.toNat) + (hi.toNat - ri.toNat) →
      MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li' ri' (oi + 1#32)
        tmp' m' →
      JsM (li', ri', oi + 1#32, ()) m') :
    wp Γ Q X (msMergeIterAst candsPtr degPtr tmpPtr li ri oi JsM) mm := by
  unfold msMergeIterAst
  have htM := hM.tmp_len; have hmM := hM.heap
  have hoi_lt : oi.toNat < tmpM.length := by
    have := hM.li_lo; have := hM.ri_mid; have := hM.oi_eq; omega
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
            have hli1 := bv32_add1_toNat (x := li) (by omega)
            exact hJstep (li + 1#32, ri, tmp') m_s
              ⟨by omega, msInv_step_left hM hli_lt (by omega) (by omega) hcW tmp'_eq
                (sep_cast hm_s (by ac_rfl))⟩
        · ftactic =>
            rename_i m_s tmp' tmp'_eq _ hm_s
            have hri1 := bv32_add1_toNat (x := ri) (by omega)
            exact hJstep (li, ri + 1#32, tmp') m_s
              ⟨by omega, msInv_step_right hM hri_lt (by omega) (by omega) hcW tmp'_eq
                (sep_cast hm_s (by ac_rfl))⟩

private theorem ms_perm_deg_out (C D T R : Mem 64 → Prop) :
    (C ⋆ D ⋆ T ⋆ R) = (C ⋆ T ⋆ (D ⋆ R)) := by ac_rfl

private theorem ms_perm_deg_in (C T D R : Mem 64 → Prop) :
    (C ⋆ T ⋆ (D ⋆ R)) = (C ⋆ D ⋆ T ⋆ R) := by ac_rfl

private theorem ms_merge_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64}
    {candsW deg tmpLo : List (BitVec 32)} {R : Mem 64 → Prop}
    {arrLen : Nat} {nc lo mid hi : BitVec 32} {mlo : Mem 64}
    {kAfterDrain : Expr Val Cont [i32]}
    (harr30 : arrLen < 2 ^ 30) (hnc_le : nc.toNat ≤ arrLen)
    (hcW : candsW.length = arrLen) (hdL : deg.length = arrLen) (htLo : tmpLo.length = arrLen)
    (hlo_mid : lo.toNat ≤ mid.toNat) (hmid_hi : mid.toNat ≤ hi.toNat) (hhi_nc : hi.toNat ≤ nc.toNat)
    (hbdW : ∀ (i : Nat) (_ : i < nc.toNat), (candsW[i]'(by omega)).toNat < arrLen)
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
  refine wp_while_state (ts := [i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => (mid.toNat - s.1.toNat) + (hi.toNat - s.2.1.toNat))
    (fun (li, ri, oi, tmpM) mm =>
      MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li ri oi tmpM mm) ?_ ?_
  · intro _ hJm
    sym => fsteps_nogrp; ftactic =>
      exact hJm (lo, mid, lo, tmpLo) mlo
        ⟨Nat.le_refl _, hlo_mid, Nat.le_refl _, hmid_hi, by omega, htLo, rfl,
         by simp [listSlice_empty], hmLo⟩
  · rintro _ ⟨li, ri, oi, tmpM⟩ mm hM hJm
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state0 (α := Unit) (fun _ me => me = mm) ?_ ?_
    · rintro _ ⟨⟩ me hme; subst me; rw [Blocks.get_here]
      refine ms_drain_loop_wp (array (t := i32) degPtr deg ⋆ R)
        (Inv := fun li1 oi1 tmpL ml' =>
          MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li1 ri oi1 tmpL ml')
        (by omega) (by omega) hcW hM
        (fun li1 oi1 tmpL ml' hL => ⟨hL.li_mid, hL.tmp_len,
          fun _ => by
            have := hL.li_lo; have := hL.ri_mid; have := hL.ri_hi; have := hL.oi_eq; omega,
          sep_cast hL.heap (ms_perm_deg_out _ _ _ _)⟩)
        (fun li1 oi1 tmpL tmp' ml1 m_s hL hlt hset hm_s =>
          msInv_step_left hL hlt (by omega) (by omega) hcW hset
            (sep_cast hm_s (ms_perm_deg_in _ _ _ _))) ?_
      intro li1 oi1 tmpL ml1 hL hli1_eq
      refine ms_drain_loop_wp (array (t := i32) degPtr deg ⋆ R)
        (Inv := fun ri1 oi2 tmpR mr' =>
          MsInv candsPtr degPtr tmpPtr candsW deg tmpLo R arrLen lo mid hi li1 ri1 oi2 tmpR mr')
        (by omega) (by omega) hcW hL
        (fun ri1 oi2 tmpR mr' hR => ⟨hR.ri_hi, hR.tmp_len,
          fun _ => by
            have := hR.li_lo; have := hR.li_mid; have := hR.ri_mid; have := hR.oi_eq; omega,
          sep_cast hR.heap (ms_perm_deg_out _ _ _ _)⟩)
        (fun ri1 oi2 tmpR tmp' mr1 m_s hR hlt hset hm_s =>
          msInv_step_right hR hlt (by omega) (by omega) hcW hset
            (sep_cast hm_s (ms_perm_deg_in _ _ _ _))) ?_
      intro ri1 _ tmpR mr1 hR hri1_eq
      exact hDone tmpR mr1 hR.tmp_len
        (msInv_finish_lo hR hli1_eq hri1_eq hlo_mid hmid_hi hpermLo) hR.heap
    · intro _ hJex
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hli_lt : li.toNat < mid.toNat := by assumption
            have hri_lt : ri.toNat < hi.toNat := by assumption
            exact ms_merge_iter_wp harr30 (by omega) hcW hdL hli_lt hri_lt hM
              (hbdW li.toNat (by omega)) (hbdW ri.toNat (by omega))
              fun li' ri' tmp' m' hdec hM' => hJm (li', ri', oi + 1#32, tmp') m' hdec hM'
        · ftactic => exact hJex () mm rfl
        · ftactic => exact hJex () mm rfl

private theorem ms_copy_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr tmpPtr : BitVec 64} {nc : BitVec 32}
    {candsW tmpLo : List (BitVec 32)} (R1 : Mem 64 → Prop) {arrLen : Nat} {mlo : Mem 64}
    {kAfterCopy : Expr Val Cont [i32]}
    (_harr30 : arrLen < 2 ^ 30) (hnc_le : nc.toNat ≤ arrLen)
    (hcW : candsW.length = arrLen) (htLo : tmpLo.length = arrLen)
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
          have hci1 := bv32_add1_toNat (x := ci) (by omega)
          rename_i m_c cands' cands'_eq cands'_h hm_c
          refine hJc (ci + 1#32, cands') m_c (by dsimp only; omega)
            ⟨by omega, by rw [cands'_h]; exact hcC, ?_, sep_cast hm_c (by ac_rfl)⟩
          rw [cands'_eq, hci1, take_set_at_end (by omega), htakeC]
          have h1 := listSlice_append_one (xs := tmpLo) (a := 0) (i := ci.toNat)
            (Nat.zero_le _) (by omega)
          simp only [listSlice, List.drop_zero, Nat.sub_zero] at h1
          exact h1.symm
      · ftactic =>
          have hci_eq : ci.toNat = nc.toNat := by
            have h1 : ¬ (ci.toNat < nc.toNat) := by assumption
            omega
          rw [hci_eq] at htakeC
          exact hDone candsC mc hcC htakeC hmC

private theorem ms_lo_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {candsPtr degPtr tmpPtr : BitVec 64} {nc w : BitVec 32}
    {candsW deg tmpW : List (BitVec 32)} {arrLen : Nat} {R : Mem 64 → Prop} {mw : Mem 64}
    {JsW : Cont [i32]}
    (hw1 : 1 ≤ w.toNat) (hw_lt : w.toNat < nc.toNat) (hnc_le : nc.toNat ≤ arrLen)
    (harr30 : arrLen < 2 ^ 30)
    (hcW : candsW.length = arrLen) (hdL : deg.length = arrLen) (htW : tmpW.length = arrLen)
    (hbdW : ∀ (i : Nat) (_ : i < nc.toNat), (candsW[i]'(by omega)).toNat < arrLen)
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
  have hw2_eq : (w <<< (1 : Nat)).toNat = 2 * w.toNat := bv32_shl1_toNat (by omega)
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun s => s.1) (fun s => nc.toNat - s.1.toNat)
    (fun (lo, tmpLo) mlo =>
      lo.toNat < nc.toNat + 2 * w.toNat ∧ tmpLo.length = arrLen ∧
      (tmpLo.take (min lo.toNat nc.toNat)).Perm (candsW.take (min lo.toNat nc.toNat)) ∧
      (array (t := i32) candsPtr candsW ⋆ array (t := i32) degPtr deg ⋆
        array (t := i32) tmpPtr tmpLo ⋆ R) mlo) ?_ ?_
  · intro _ hJlo
    sym => fsteps_nogrp; ftactic =>
      exact hJlo (0#32, tmpW) mw ⟨by simp; omega, htW, by simp, hmW⟩
  · rintro _ ⟨lo, tmpLo⟩ mlo ⟨hlo_bd, htLo, hpermLo, hmLo⟩ hJlo
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlo_lt : lo.toNat < nc.toNat := by assumption
          rw [show min lo.toNat nc.toNat = lo.toNat by omega] at hpermLo
          refine wp_join_state1 (fun mid : BitVec 32 => mid)
            (fun mid mj1 => mj1 = mlo ∧ lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ nc.toNat ∧
              mid.toNat = min (lo.toNat + w.toNat) nc.toNat) ?_ ?_
          · rintro _ mid mj1 ⟨hmj1, hlo_mid, hmid_nc, hmid_eq⟩
            subst mj1; rw [Blocks.get_here]; dsimp only
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (fun hi : BitVec 32 => hi)
                (fun hi mj2 => mj2 = mlo ∧ mid.toNat ≤ hi.toNat ∧ hi.toNat ≤ nc.toNat ∧
                  hi.toNat = min (lo.toNat + 2 * w.toNat) nc.toNat) ?_ ?_
              · rintro _ hi mj2 ⟨hmj2, hmid_hi, hhi_nc, hhi_eq⟩
                subst mj2; rw [Blocks.get_here]; dsimp only
                refine ms_merge_loop_wp harr30 hnc_le hcW hdL htLo hlo_mid hmid_hi hhi_nc
                  hbdW hpermLo hmLo fun tmpR mr1 htR hpermHi hmR1 => ?_
                have hlo_n : (lo + (w <<< (1 : Nat))).toNat = lo.toNat + 2 * w.toNat := by
                  rw [bv32_add_toNat (by omega), hw2_eq]
                have hmin_n : min (lo + (w <<< (1 : Nat))).toNat nc.toNat = hi.toNat := by omega
                sym => fsteps_nogrp; ftactic =>
                  exact hJlo (lo + (w <<< (1 : Nat)), tmpR) mr1 (by dsimp only; omega)
                    ⟨by omega, htR, by rwa [hmin_n], hmR1⟩
              · intro _ _
                have hmw := bv32_add_toNat (x := mid) (y := w) (by omega)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, by omega, Nat.le_refl _, by omega⟩
                  · ftactic => exact ⟨rfl, by omega, by omega, by omega⟩
          · intro _ _
            have hlw := bv32_add_toNat (x := lo) (y := w) (by omega)
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, by omega, Nat.le_refl _, by omega⟩
              · ftactic => exact ⟨rfl, by omega, by omega, by omega⟩
      · ftactic =>
          have hlo_ge : nc.toNat ≤ lo.toNat := by
            have h1 : ¬ (lo.toNat < nc.toNat) := by assumption
            omega
          rw [show min lo.toNat nc.toNat = nc.toNat by omega] at hpermLo
          refine ms_copy_loop_wp (array (t := i32) degPtr deg ⋆ R) harr30 hnc_le hcW htLo
            (sep_cast hmLo (ms_perm_deg_out _ _ _ _)) fun candsC mc hcC htakeC hmC => ?_
          sym => fsteps_nogrp; ftactic =>
            exact hDone tmpLo candsC mc htLo hcC (by rwa [htakeC])
              (sep_cast hmC (ms_perm_deg_in _ _ _ _))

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
      exact hJw (1#32, tmp0, cands0) m0 ⟨by simp, by simp; omega, htL0, hcL0, List.Perm.refl _, hm0⟩
  · rintro _ ⟨w, tmpW, candsW⟩ mw ⟨hw1, hw_bd, htW, hcW, hpermW, hmW⟩ hJw
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hw_lt : w.toNat < nc.toNat := by assumption
          have hw2_eq : (w <<< (1 : Nat)).toNat = 2 * w.toNat := bv32_shl1_toNat (by omega)
          have hbdW : ∀ (i : Nat) (hi : i < nc.toNat), (candsW[i]'(by omega)).toNat < arrLen :=
            fun i hi => by
              have hi' : i < (candsW.take nc.toNat).length := by
                rw [List.length_take_of_le (by omega)]; exact hi
              have hmem : candsW[i]'(by omega) ∈ candsW.take nc.toNat := by
                rw [← List.getElem_take (xs := candsW) (j := nc.toNat) (i := i) (h := hi')]
                exact List.getElem_mem hi'
              exact hbd0 _ (hpermW.subset hmem)
          exact ms_lo_loop_wp hw1 hw_lt hnc_le harr30 hcW hdL htW hbdW hmW
            fun tmpLo candsC mc htLo hcC hpermLo hmC =>
              hJw (w <<< (1 : Nat), tmpLo, candsC) mc
                (by dsimp only; rw [hw2_eq]; omega)
                ⟨by rw [hw2_eq]; omega, by rw [hw2_eq]; omega, htLo, hcC,
                 hpermLo.trans hpermW, hmC⟩
      · ftactic => exact hK candsW tmpW mw hcW htW hpermW hmW

/-! ## 3. Collection Invariant, Occurrence Helper & Top-Level WP -/

private structure CollectInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (nc : BitVec 32) (v : Nat)
    (fl ws1 ws2 : List (BitVec 32)) (m : Mem 64) : Prop where
  nc_le : nc.toNat ≤ v
  v_le : v ≤ h.cur_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  ws2_len : ws2.length = 2 * h.max_vars.toNat
  fl_mask : FlagsMaskOk h.max_vars.toNat vs.flags fl
  lt_v : ∀ x ∈ ws1.take nc.toNat, x.toNat < v
  nodup : (ws1.take nc.toNat).Nodup
  cand_ok : ∀ x ∈ ws1.take nc.toNat, CandOk h vs x
  heap : ccHeap hp h vs fl vs.wsort ws1 ws2 R m

private theorem collectInv_noop {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : Nat} {fl ws1 ws2 : List (BitVec 32)} {m : Mem 64}
    (hc : CollectInv hp h vs R nc v fl ws1 ws2 m) (hv : v < h.cur_vars.toNat) :
    CollectInv hp h vs R nc (v + 1) fl ws1 ws2 m :=
  ⟨by have := hc.nc_le; omega, by omega, hc.fl_len, hc.ws1_len, hc.ws2_len, hc.fl_mask,
   fun x hx => Nat.lt_succ_of_lt (hc.lt_v x hx), hc.nodup, hc.cand_ok, hc.heap⟩

private theorem collectInv_clear_fl {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : Nat} {fl fl' ws1 ws2 : List (BitVec 32)}
    {m m' : Mem 64} (hc : CollectInv hp h vs R nc v fl ws1 ws2 m)
    (hv : v < h.cur_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hfl_eq : fl' = fl.set v ((fl[v]'(by rw [hc.fl_len]; omega)) &&& ~~~swpFlSweep))
    (hm' : ccHeap hp h vs fl' vs.wsort ws1 ws2 R m') :
    CollectInv hp h vs R nc (v + 1) fl' ws1 ws2 m' :=
  ⟨by have := hc.nc_le; omega, by omega, by rw [hfl_eq, List.length_set]; exact hc.fl_len,
   hc.ws1_len, hc.ws2_len,
   by rw [hfl_eq]; exact flagsMaskOk_clear hc.fl_mask (by rw [hc.fl_len]; omega),
   fun x hx => Nat.lt_succ_of_lt (hc.lt_v x hx), hc.nodup, hc.cand_ok, hm'⟩

private theorem collectInv_push {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nc : BitVec 32} {v : BitVec 64}
    {fl ws1 ws1' ws2 ws2' : List (BitVec 32)} {m m' : Mem 64}
    (hc : CollectInv hp h vs R nc v.toNat fl ws1 ws2 m)
    (hv : v.toNat < h.cur_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28)
    (hprev : vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hnext : vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hfirst : vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v.toNat)
    (hws1_eq : ws1' = ws1.set nc.toNat (v.setWidth 32))
    (hws2_len : ws2'.length = 2 * h.max_vars.toNat)
    (hm' : ccHeap hp h vs fl vs.wsort ws1' ws2' R m') :
    CollectInv hp h vs R (nc + 1#32) (v.toNat + 1) fl ws1' ws2' m' := by
  have hnc_le := hc.nc_le
  have hnc_lt : nc.toNat < ws1.length := by rw [hc.ws1_len]; omega
  have hnc1 := bv32_add1_toNat (x := nc) (by omega)
  have hv32 : (v.setWidth 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have htake : ws1'.take (nc + 1#32).toNat = ws1.take nc.toNat ++ [v.setWidth 32] := by
    rw [hws1_eq, hnc1]; exact take_set_at_end hnc_lt
  have hnotmem : v.setWidth 32 ∉ ws1.take nc.toNat := fun hmem => by
    have := hc.lt_v _ hmem; omega
  refine ⟨by omega, by omega, hc.fl_len,
    by rw [hws1_eq, List.length_set]; exact hc.ws1_len, hws2_len, hc.fl_mask, ?_, ?_, ?_, hm'⟩
  · intro x hx
    rw [htake, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.lt_succ_of_lt (hc.lt_v x hx)
    · omega
  · rw [htake, List.nodup_append]
    refine ⟨hc.nodup, by simp, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnotmem ha
  · intro x hx
    rw [htake, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc.cand_ok x hx
    · exact ⟨by omega, by simpa [hv32] using hprev, by simpa [hv32] using hnext,
        by simpa [hv32] using hfirst⟩

private theorem cc_occCountOk {h : FullHdr} {vs : ArrVals}
    (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepCollectCandsArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    OccCountOk vs.watch_vec vs.watch_stk lit := by
  have hmv := hb.dense.max_vars_lt
  have hwc := hb.dense.wcap_lt
  have hcv := hb.dense.cur_vars_le
  have hwl := hb.dense.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  unfold dimacsBound at hmv hwc
  exact
    { wvec_lt := by omega
      wstk_lt := by omega
      lit_in := by omega
      slice_le := by have := hlay.bounds lit.toNat hlit; omega }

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

private theorem cc_split_trc {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hn : n ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take n) ⋆
       array (t := i32) (a + BitVec.ofNat 64 (n * 4)) (xs.drop n)) := by
  have htake : (xs.take n).length = n := List.length_take_of_le hn
  conv => lhs; rw [← List.take_append_drop n xs]
  rw [array_append, htake, show i32.bytes * n = n * 4 by change 4 * n = n * 4; omega]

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
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hflL : fl.length = h.max_vars.toNat)
    (hwsrtL : wsrt.length = 2 * h.max_vars.toNat)
    (hws1L : ws1.length = 2 * h.max_vars.toNat)
    (hws2L : ws2.length = 2 * h.max_vars.toNat)
    (hflM : FlagsMaskOk h.max_vars.toNat vs.flags fl)
    (hnc : nc.toNat ≤ h.cur_vars.toNat)
    (hperm : (ws1.take nc.toNat).Perm base)
    (hnd : base.Nodup)
    (hok : ∀ x ∈ base, CandOk h vs x)
    (hm : ccHeap hp h vs fl wsrt ws1 ws2 R m) :
    Q (nc, ()) m := by
  have hnc_ws1 : nc.toNat ≤ ws1.length := by omega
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

private theorem cc_perm_post_occ (H V F WV WS WR W1 W2 TR GU R : Mem 64 → Prop) :
    (H ⋆ V ⋆ F ⋆ WV ⋆ WS ⋆ WR ⋆ W1 ⋆ W2 ⋆ TR ⋆ GU ⋆ R) =
      (F ⋆ W1 ⋆ W2 ⋆ (H ⋆ V ⋆ WV ⋆ WS ⋆ WR ⋆ TR ⋆ GU ⋆ R)) := by ac_rfl

private theorem cc_perm_post_occ_back (F W1 W2 H V WV WS WR TR GU R : Mem 64 → Prop) :
    (F ⋆ W1 ⋆ W2 ⋆ (H ⋆ V ⋆ WV ⋆ WS ⋆ WR ⋆ TR ⋆ GU ⋆ R)) =
      (H ⋆ V ⋆ F ⋆ WV ⋆ WS ⋆ WR ⋆ W1 ⋆ W2 ⋆ TR ⋆ GU ⋆ R) := by ac_rfl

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
          exact hClear fl' m_fl fl'_eq (sep_cast hm_fl (by simp only [sep_assoc])))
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
                exact hPush ws1' ws2' m_up ws1'_eq ws2'_h (sep_cast hm_up (by ac_rfl)))
          (fun _ _ => by sym => (fsteps_nogrp; all_goals exact rfl))
    · ftactic => exact hJfl () ml rfl
    · ftactic => exact hJfl () ml rfl
    · ftactic => exact hJfl () ml rfl
    · ftactic => exact hJfl () ml rfl

private theorem cc_perm_pre_occ (H V F WV WS WR W1 W2 TP TN GU R : Mem 64 → Prop) :
    (H ⋆ V ⋆ F ⋆ WV ⋆ WS ⋆ WR ⋆ W1 ⋆ W2 ⋆ (TP ⋆ TN) ⋆ GU ⋆ R) =
      (F ⋆ V ⋆ TP ⋆ TN ⋆ GU ⋆ (H ⋆ WV ⋆ WS ⋆ WR ⋆ W1 ⋆ W2 ⋆ R)) := by ac_rfl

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
      gu[6]'(by omega) ≠ v.setWidth 32 →
      (∀ nc' m', (nc' = nc ∨ nc' = nc + 1#32) → JsL (nc', v + 1#64, ()) m' →
        JsIn (nc', v, ()) m') →
      wp Γ Q X (kOcc (JsIn, ())) ml) :
    wp Γ Q X (ccIterPreOccSlice pGu inc_flag pPrev pNext pFl pVal (JsL, ()) nc v kOcc) ml := by
  dsimp only [ccIterPreOccSlice]
  have hv_shl : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hv_val_inb : (v <<< (1 : Nat)).toNat < vals.length := by rw [hv_shl]; exact hv2_val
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
  unfold dimacsBound at hmv
  have hva_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hflL := hcL.fl_len; have hws1L := hcL.ws1_len; have hws2L := hcL.ws2_len
  have hnc_le := hcL.nc_le; have hmL := hcL.heap
  have htk_len : (vs.tarjan_reach.take h.cur_vars.toNat).length = h.cur_vars.toNat :=
    List.length_take_of_le (by omega)
  have hdr_len : (vs.tarjan_reach.drop h.cur_vars.toNat).length =
      2 * h.max_vars.toNat - h.cur_vars.toNat := by rw [List.length_drop, htrc_len]
  have htrc_split := cc_split_trc (a := h.tarjan_reach) (xs := vs.tarjan_reach)
    (n := h.cur_vars.toNat) (by omega)
  have htrc_ptr : h.tarjan_reach + h.cur_vars * 4#64 =
      h.tarjan_reach + BitVec.ofNat 64 (h.cur_vars.toNat * 4) := by congr 1
  have hm_pre : (array (t := i32) h.flags fl ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tarjan_reach (vs.tarjan_reach.take h.cur_vars.toNat) ⋆
      array (t := i32) (h.tarjan_reach + h.cur_vars * 4#64)
        (vs.tarjan_reach.drop h.cur_vars.toNat) ⋆
      array (t := i32) h.glue_used vs.glue_used ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R)) ml := by
    have hm1 := hmL; dsimp only [ccHeap] at hm1
    rw [htrc_split, ← htrc_ptr] at hm1
    exact sep_cast hm1 (cc_perm_pre_occ _ _ _ _ _ _ _ _ _ _ _ _)
  refine cc_iter_pre_occ_wp _ (by omega) (by omega) (by omega) (by omega) (by omega) hgu_len
    hm_pre (hNext nc fl ws1 ws2 ml (collectInv_noop hcL hv_lt)) ?_
  clear hm_pre
  intro JsIn htk_ff hdr_ff hgu6_ne hJin
  have hprev : vs.tarjan_reach[v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem_take] at htk_ff
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact htk_ff
  have hnext : vs.tarjan_reach[h.cur_vars.toNat + v.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    rw [List.getElem_drop] at hdr_ff
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hdr_ff
  have hfirst : vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v.toNat := by
    rw [show swpGuFirst = 6 from rfl, List.getElem?_eq_getElem (by omega), Option.getD_some]
    intro heq; apply hgu6_ne; rw [heq]; apply BitVec.eq_of_toNat_eq; simp
  have hlit0 : ((v <<< (1 : Nat)).setWidth 32).toNat < 2 * h.cur_vars.toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hlit1 : (((v <<< (1 : Nat) ||| 1#64)).setWidth 32).toNat < 2 * h.cur_vars.toNat := by
    rw [BitVec.toNat_setWidth, bv64_shl1_or1_toNat (by omega)]; omega
  unfold ccIterOccAst; dsimp only [ccIterOccSlice]
  sym => fsteps_nogrp; ftactic =>
    refine cc_call_occ hOcc hb hlen hlay hlit0 hmL fun dp => ?_
    sym => fsteps_nogrp; ftactic =>
      refine cc_call_occ hOcc hb hlen hlay hlit1 hmL fun dn => ?_
      exact cc_iter_post_occ_wp _ (by omega) (by omega) (by omega)
        (sep_cast hmL (cc_perm_post_occ _ _ _ _ _ _ _ _ _ _ _))
        (fun fl' m_fl hfl_eq hm_fl =>
          hJin nc m_fl (Or.inl rfl) (hNext nc fl' ws1 ws2 m_fl
            (collectInv_clear_fl hcL hv_lt hcv_le hfl_eq
              (sep_cast hm_fl (cc_perm_post_occ_back _ _ _ _ _ _ _ _ _ _ _)))))
        (fun ws1' ws2' m_up hws1_eq hws2_eq hm_up =>
          hJin (nc + 1#32) m_up (Or.inr rfl) (hNext (nc + 1#32) fl ws1' ws2' m_up
            (collectInv_push hcL hv_lt hcv_le hmv hprev hnext hfirst hws1_eq
              (hws2_eq.trans hws2L)
              (sep_cast hm_up (cc_perm_post_occ_back _ _ _ _ _ _ _ _ _ _ _)))))

private theorem cc_perm_prol (H V F WV WS WR W1 W2 TR GU R : Mem 64 → Prop) :
    (H ⋆ V ⋆ F ⋆ WV ⋆ WS ⋆ WR ⋆ W1 ⋆ W2 ⋆ TR ⋆ GU ⋆ R) =
      (H ⋆ GU ⋆ (V ⋆ F ⋆ WV ⋆ WS ⋆ WR ⋆ W1 ⋆ W2 ⋆ TR ⋆ R)) := by ac_rfl

/-- FrameCalc WP soundness proof for `kissat_sweep_collect_candidates`. -/
public theorem kissat_sweep_collect_candidates_wp (Γ : Env)
    (hOcc : Γ.Has "kissat_count_occurrences" countOccurrencesSpec) :
    ∀ args m Q X, sweepCollectCandsSpec args m Q X →
      Func.wp Γ kissat_sweep_collect_candidates_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hlay, hm0, hQ⟩
  have hmv := hb.dense.max_vars_lt
  have hcv_le := hb.dense.cur_vars_le
  unfold dimacsBound at hmv
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwsrt_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hm := ccHeap_of_arrSet hm0
  clear hm0
  refine func_wp_eq (ccTopAst_eq hp) ?_
  unfold ccTopAst
  refine cc_prol_wp _ hgu_len (sep_cast hm (cc_perm_prol _ _ _ _ _ _ _ _ _ _ _))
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
        ⟨Nat.zero_le _, Nat.zero_le _, hfl_len, hws1_len, hws2_len,
         fun _ _ => rfl, by simp, List.nodup_nil, by simp, hm⟩
  · rintro _ ⟨nc, v, fl, ws1, ws2⟩ ml hcL hJ
    rw [Blocks.get_here]; dsimp only
    dsimp only [Inv1] at hcL hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat (by omega)
          exact cc_collect_iter_wp hOcc hb hlen hlay hv_lt hcL
            fun nc' fl' ws1' ws2' mj' hc' =>
              hJ (nc', v + 1#64, fl', ws1', ws2') mj'
                (by dsimp only; omega) (by dsimp only [Inv1]; rw [hv1]; exact hc')
      · ftactic =>
          have hflL := hcL.fl_len; have hws1L := hcL.ws1_len; have hws2L := hcL.ws2_len
          have hmL := hcL.heap
          have hnc_cur : nc.toNat ≤ h.cur_vars.toNat := by
            have := hcL.nc_le; have := hcL.v_le; omega
          unfold ccPostAst
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact cc_finish_q (base := ws1.take nc.toNat) hQ hcv_le hflL hwsrt_len
                  hws1L hws2L hcL.fl_mask hnc_cur (List.Perm.refl _) hcL.nodup hcL.cand_ok hmL
            · ftactic =>
                have hnc_ge2 : 2 ≤ nc.toNat := by
                  have h1 : ¬ (nc.toNat < (2#32).toNat) := by assumption
                  simpa using h1
                refine cc_mergesort_wp Γ (arrLen := 2 * h.max_vars.toNat) hnc_ge2 (by omega)
                  (by omega) hws1L hws2L hwsrt_len
                  (fun x hx => by have := (hcL.cand_ok x hx).1; omega)
                  (ccHeap_to_ms hmL) ?_
                intro ws1' wsrt' m' hws1' hwsrt' hperm' hm'
                exact cc_finish_q hQ hcv_le hflL hwsrt' hws1' hws2L hcL.fl_mask hnc_cur
                  hperm' hcL.nodup hcL.cand_ok (ccHeap_of_ms hm')

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
