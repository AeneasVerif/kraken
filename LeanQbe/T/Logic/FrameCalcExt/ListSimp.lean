/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import Lean.Elab.Tactic

/-!
# Compact `List.getD`/`getElem?`/`set` Simplifier & Common Index Lemmas (`FrameCalcExt.ListSimp`)

Provides:
1. Compact `getD`/`getElem?`/`set` bridge lemmas (`getD_eq_getElem`, `getD_set_eq`, `getD_set_ne`,
   `getElem?_set_of_lt`, `getElem_eq_getD`).
2. Common Kissat/C0 `BitVec` index/mask/shift helpers (`bv32_ofNat_toNat`, `bv64_ofNat_toNat`,
   `bv64_add1_toNat`, `bv32_ushr1_toNat`, `bv32_xor1_toNat`, `bv64_setWidth32_toNat`,
   `bv64_mul4_div4`, `bv64_mul4_mod4`).
3. `flist` tactic (`by` mode and `sym =>` mode) normalizing `List.getElem?`/`Option.getD`/`set`
   chains and discharging `i < xs.length` / `i ≠ j` side-conditions via `assumption | omega |
   wnf_omega`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

@[scoped grind =] theorem getD_eq_getElem {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length)
    (d : α) :
    xs[i]?.getD d = xs[i] := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

theorem getElem_eq_getD {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs[i] = xs[i]?.getD d :=
  (getD_eq_getElem xs hi d).symm

@[scoped grind =] theorem getElem?_set_of_lt {α : Type _} (xs : List α) {i : Nat} (v : α)
    (hi : i < xs.length) :
    (xs.set i v)[i]? = some v :=
  List.getElem?_set_self hi

@[scoped grind =] theorem getD_set_eq {α : Type _} (xs : List α) {i : Nat} (v d : α)
    (hi : i < xs.length) :
    (xs.set i v)[i]?.getD d = v := by
  rw [List.getElem?_set_self hi, Option.getD_some]

@[scoped grind =] theorem getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) :
    (xs.set i v)[j]?.getD d = xs[j]?.getD d := by
  rw [List.getElem?_set_ne hne]

@[scoped grind =] theorem getElem?_take_of_lt {α : Type _} (xs : List α) {n i : Nat}
    (hi : i < n) :
    (xs.take n)[i]? = xs[i]? := by
  simp [hi]

@[scoped grind =] theorem getElem?_replicate_of_lt {α : Type _} {n i : Nat} (a : α)
    (hi : i < n) :
    (List.replicate n a)[i]? = some a := by
  simp [hi]

@[scoped grind =] theorem getD_take_eq {α : Type _} (xs : List α) {n i : Nat} (d : α)
    (hi : i < n) :
    (xs.take n)[i]?.getD d = xs[i]?.getD d := by
  rw [getElem?_take_of_lt xs hi]

@[scoped grind =] theorem getD_drop_eq {α : Type _} (xs : List α) (k i : Nat) (d : α) :
    (xs.drop k)[i]?.getD d = xs[k + i]?.getD d := by
  rw [List.getElem?_drop]

@[scoped grind =] theorem getD_append_left {α : Type _} (xs ys : List α) {i : Nat} (d : α)
    (hi : i < xs.length) :
    (xs ++ ys)[i]?.getD d = xs[i]?.getD d := by
  rw [List.getElem?_append_left hi]

@[scoped grind =] theorem getD_append_right {α : Type _} (xs ys : List α) {i : Nat} (d : α)
    (hi : xs.length ≤ i) :
    (xs ++ ys)[i]?.getD d = ys[i - xs.length]?.getD d := by
  rw [List.getElem?_append_right hi]

@[scoped grind =] theorem getD_replicate_eq {α : Type _} {n i : Nat} (a d : α) (hi : i < n) :
    (List.replicate n a)[i]?.getD d = a := by
  rw [getElem?_replicate_of_lt a hi, Option.getD_some]

@[scoped grind =] theorem getD_list_eq_getElem?_getD {α : Type _} (xs : List α) (i : Nat)
    (d : α) :
    xs.getD i d = xs[i]?.getD d :=
  List.getD_eq_getElem?_getD

theorem bv32_ofNat_toNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem bv32_ushr1_toNat (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; rfl

theorem bv64_setWidth32_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem bv64_mul4_div4 {i : BitVec 64} (h : 4 * i.toNat < 2 ^ 64) :
    (i * 4#64).toNat / 4 = i.toNat := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h,
    Nat.mul_div_right _ (by decide)]

theorem bv64_mul4_mod4 {i : BitVec 64} (h : 4 * i.toNat < 2 ^ 64) :
    (i * 4#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h,
    Nat.mul_mod_right]

/-- Discharger for `flist` (`assumption | omega | wnf_omega`) after simplifying list lengths. -/
macro "flistDisch" : tactic =>
  `(tactic| (
    try simp only [List.length_set, List.length_take, List.length_drop,
      List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.lt_min] at *
    first | assumption | omega | wnf_omega))

/-- Simplify `List.getElem?`/`Option.getD`/`List.set` chains, discharging index/length side
conditions via `assumption | omega | wnf_omega`. -/
syntax (name := tacFlist) "flist" (ppSpace Lean.Parser.Tactic.location)? : tactic

/-- Run `flist` inside a `sym =>` session without tearing down the E-graph. -/
macro "flist" loc:(Lean.Parser.Tactic.location)? : grind =>
  `(grind| ftactic => flist $[$loc]?)

end

meta section

open Lean Elab Tactic

@[tactic tacFlist] public def evalFlist : Tactic := fun stx => do
  let `(tactic| flist $[$loc?]?) := stx | throwUnsupportedSyntax
  focus do
    match loc? with
    | none =>
      evalTactic (← `(tactic|
        try simp (discharger := flistDisch) only [
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem, List.getElem?_eq_none,
          Option.getD_some, Option.getD_none,
          List.getElem?_set_self, List.getElem?_set_ne,
          List.getElem_set_self, List.getElem_set_ne,
          List.getElem_take, List.getElem_drop,
          List.getElem_append_left, List.getElem_append_right,
          List.getElem?_append_left, List.getElem?_append_right,
          List.getElem_replicate,
          List.length_set, List.length_take, List.length_drop,
          List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          LeanQbe.T.FC.getD_drop,
          LeanQbe.T.FC.StdList.list_getD_eq_getElem,
          LeanQbe.T.FC.StdList.list_getD_of_length_le,
          LeanQbe.T.FC.StdList.list_getD_set_self,
          LeanQbe.T.FC.StdList.list_getD_set_ne,
          LeanQbe.T.FC.StdList.list_getD_take_eq,
          LeanQbe.T.FC.StdList.list_getD_drop_eq,
          LeanQbe.T.FC.StdList.list_getD_append_left,
          LeanQbe.T.FC.StdList.list_getD_append_right,
          LeanQbe.T.FC.Ext.getD_eq_getElem,
          LeanQbe.T.FC.Ext.getD_set_eq,
          LeanQbe.T.FC.Ext.getD_set_ne,
          LeanQbe.T.FC.Ext.getElem?_set_of_lt,
          LeanQbe.T.FC.Ext.getElem?_take_of_lt,
          LeanQbe.T.FC.Ext.getElem?_replicate_of_lt,
          LeanQbe.T.FC.Ext.getD_take_eq,
          LeanQbe.T.FC.Ext.getD_drop_eq,
          LeanQbe.T.FC.Ext.getD_append_left,
          LeanQbe.T.FC.Ext.getD_append_right,
          LeanQbe.T.FC.Ext.getD_replicate_eq
        ]))
    | some loc =>
      let locHyp : TSyntax `Lean.Parser.Tactic.location := ⟨loc⟩
      evalTactic (← `(tactic|
        try simp (discharger := flistDisch) only [
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem, List.getElem?_eq_none,
          Option.getD_some, Option.getD_none,
          List.getElem?_set_self, List.getElem?_set_ne,
          List.getElem_set_self, List.getElem_set_ne,
          List.getElem_take, List.getElem_drop,
          List.getElem_append_left, List.getElem_append_right,
          List.getElem?_append_left, List.getElem?_append_right,
          List.getElem_replicate,
          List.length_set, List.length_take, List.length_drop,
          List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          LeanQbe.T.FC.getD_drop,
          LeanQbe.T.FC.StdList.list_getD_eq_getElem,
          LeanQbe.T.FC.StdList.list_getD_of_length_le,
          LeanQbe.T.FC.StdList.list_getD_set_self,
          LeanQbe.T.FC.StdList.list_getD_set_ne,
          LeanQbe.T.FC.StdList.list_getD_take_eq,
          LeanQbe.T.FC.StdList.list_getD_drop_eq,
          LeanQbe.T.FC.StdList.list_getD_append_left,
          LeanQbe.T.FC.StdList.list_getD_append_right,
          LeanQbe.T.FC.Ext.getD_eq_getElem,
          LeanQbe.T.FC.Ext.getD_set_eq,
          LeanQbe.T.FC.Ext.getD_set_ne,
          LeanQbe.T.FC.Ext.getElem?_set_of_lt,
          LeanQbe.T.FC.Ext.getElem?_take_of_lt,
          LeanQbe.T.FC.Ext.getElem?_replicate_of_lt,
          LeanQbe.T.FC.Ext.getD_take_eq,
          LeanQbe.T.FC.Ext.getD_drop_eq,
          LeanQbe.T.FC.Ext.getD_append_left,
          LeanQbe.T.FC.Ext.getD_append_right,
          LeanQbe.T.FC.Ext.getD_replicate_eq
        ] $locHyp))
    evalTactic (← `(tactic| try simp only [and_self, true_and, and_true]; try wnf_omega))

end

end LeanQbe.T.FC.Ext
