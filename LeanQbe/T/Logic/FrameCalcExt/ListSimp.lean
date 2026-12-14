/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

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

attribute [scoped grind =]
  Option.getD_some Option.getD_none
  List.length_set List.length_drop List.length_append List.length_replicate
  List.length_cons List.length_nil

@[scoped grind =] theorem length_take_eq_ite {α : Type _} (xs : List α) (n : Nat) :
    (xs.take n).length = if n ≤ xs.length then n else xs.length := by
  rw [List.length_take]; split <;> omega

@[scoped grind =] theorem getElem?_eq_none_of_le {α : Type _} (xs : List α) {i : Nat}
    (hi : xs.length ≤ i) :
    xs[i]? = none :=
  List.getElem?_eq_none hi

@[scoped grind =] theorem getElem?_set_ne_of_ne {α : Type _} (xs : List α) {i j : Nat} (v : α)
    (hne : i ≠ j) :
    (xs.set i v)[j]? = xs[j]? :=
  List.getElem?_set_ne hne

@[scoped grind =] theorem getElem?_take_of_ge {α : Type _} (xs : List α) {n i : Nat}
    (hi : n ≤ i) :
    (xs.take n)[i]? = none :=
  List.getElem?_eq_none (by simp only [List.length_take]; omega)

@[scoped grind =] theorem getElem?_drop_eq {α : Type _} (xs : List α) (k i : Nat) :
    (xs.drop k)[i]? = xs[k + i]? :=
  List.getElem?_drop

@[scoped grind =] theorem getElem?_append_left_of_lt {α : Type _} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? :=
  List.getElem?_append_left hi

@[scoped grind =] theorem getElem?_append_right_of_le {α : Type _} (xs ys : List α) {i : Nat}
    (hi : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? :=
  List.getElem?_append_right hi

@[scoped grind =] theorem getElem?_replicate_of_ge {α : Type _} {n i : Nat} (a : α)
    (hi : n ≤ i) :
    (List.replicate n a)[i]? = none := by
  simp [hi]

@[scoped grind =] theorem getD_of_length_le {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : xs.length ≤ i) :
    xs[i]?.getD d = d := by
  rw [List.getElem?_eq_none hi]; rfl

@[scoped grind =] theorem getD_take_of_ge {α : Type _} (xs : List α) {n i : Nat} (d : α)
    (hi : n ≤ i) :
    (xs.take n)[i]?.getD d = d := by
  rw [getElem?_take_of_ge xs hi]; rfl

@[scoped grind =] theorem getD_replicate_of_ge {α : Type _} {n i : Nat} (a d : α)
    (hi : n ≤ i) :
    (List.replicate n a)[i]?.getD d = d := by
  rw [getElem?_replicate_of_ge a hi]; rfl

@[scoped grind →] theorem lt_length_of_getElem?_eq_some {α : Type _} {xs : List α} {i : Nat}
    {v : α} (h : xs[i]? = some v) :
    i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

@[scoped grind →] theorem getElem_eq_of_getElem?_eq_some {α : Type _} {xs : List α} {i : Nat}
    {v : α} (h : xs[i]? = some v) (hi : i < xs.length) :
    xs[i] = v := by
  rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h

@[scoped grind =] theorem set_set_same {α : Type _} (xs : List α) (i : Nat) (v w : α) :
    (xs.set i v).set i w = xs.set i w :=
  List.set_set v

theorem set_comm_of_ne {α : Type _} (xs : List α) {i j : Nat} (v w : α) (hne : i ≠ j) :
    (xs.set i v).set j w = (xs.set j w).set i v :=
  List.set_comm _ _ hne

/-! ### Prefix/Suffix & Slice-Preservation Lemmas (`List` & `Array`) -/

@[scoped grind =] theorem take_set_of_le {α : Type _} (xs : List α) {k i : Nat} (v : α)
    (h : k ≤ i) :
    (xs.set i v).take k = xs.take k :=
  List.take_set_of_le h

@[scoped grind =] theorem drop_set_of_lt {α : Type _} (xs : List α) {k i : Nat} (v : α)
    (h : i < k) :
    (xs.set i v).drop k = xs.drop k :=
  List.drop_set_of_lt h

@[scoped grind =] theorem take_append_of_le {α : Type _} (xs ys : List α) {k : Nat}
    (h : k ≤ xs.length) :
    (xs ++ ys).take k = xs.take k :=
  List.take_append_of_le_length h

@[scoped grind =] theorem drop_append_of_le {α : Type _} (xs ys : List α) {k : Nat}
    (h : xs.length ≤ k) :
    (xs ++ ys).drop k = ys.drop (k - xs.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

@[scoped grind =] theorem take_slice_replace_of_le {α : Type _} (xs ys : List α)
    {lo len k : Nat} (hk : k ≤ lo) (hlo : lo ≤ xs.length) :
    (xs.take lo ++ ys ++ xs.drop (lo + len)).take k = xs.take k := by
  have hlen : k ≤ (xs.take lo).length := by rw [List.length_take]; omega
  rw [List.append_assoc, List.take_append_of_le_length hlen, List.take_take, Nat.min_eq_left hk]

@[scoped grind =] theorem drop_slice_replace_of_le {α : Type _} (xs ys : List α)
    {lo len k : Nat} (hlo : lo ≤ xs.length) (hy : ys.length = len) (hk : lo + len ≤ k) :
    (xs.take lo ++ ys ++ xs.drop (lo + len)).drop k = xs.drop k := by
  have hlen : (xs.take lo ++ ys).length = lo + len := by
    rw [List.length_append, List.length_take_of_le hlo, hy]
  rw [drop_append_of_le _ _ (by omega), hlen, List.drop_drop,
    show lo + len + (k - (lo + len)) = k by omega]

theorem take_eq_of_forall_getElem? {α : Type _} {xs ys : List α} {k : Nat}
    (h : ∀ i < k, xs[i]? = ys[i]?) :
    xs.take k = ys.take k := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < k
  · simp [hi, h i hi]
  · rw [getElem?_take_of_ge _ (by omega), getElem?_take_of_ge _ (by omega)]

theorem drop_eq_of_forall_getElem? {α : Type _} {xs ys : List α} {k : Nat}
    (h : ∀ i, k ≤ i → xs[i]? = ys[i]?) :
    xs.drop k = ys.drop k := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_drop, List.getElem?_drop, h (k + i) (Nat.le_add_right k i)]

theorem slice_eq_of_forall_getElem? {α : Type _} {xs ys : List α} {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → xs[i]? = ys[i]?) :
    (xs.drop lo).take (hi - lo) = (ys.drop lo).take (hi - lo) := by
  refine take_eq_of_forall_getElem? fun i hlt => ?_
  rw [List.getElem?_drop, List.getElem?_drop]
  exact h (lo + i) (Nat.le_add_right lo i) (by omega)

theorem list_eq_of_take_drop {α : Type _} {xs ys : List α} (k : Nat)
    (ht : xs.take k = ys.take k) (hd : xs.drop k = ys.drop k) :
    xs = ys := by
  rw [← List.take_append_drop k xs, ← List.take_append_drop k ys, ht, hd]

theorem list_eq_of_slice_agree {α : Type _} {xs ys : List α} (lo len : Nat)
    (hpre : xs.take lo = ys.take lo)
    (hmid : (xs.drop lo).take len = (ys.drop lo).take len)
    (hsuf : xs.drop (lo + len) = ys.drop (lo + len)) :
    xs = ys := by
  refine list_eq_of_take_drop lo hpre ?_
  refine list_eq_of_take_drop len hmid ?_
  simpa only [List.drop_drop] using hsuf

@[scoped grind =] theorem array_toList_set {α : Type _} (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) :
    (a.set i v hi).toList = a.toList.set i v :=
  Array.toList_set a i v hi

@[scoped grind =] theorem array_toList_setIfInBounds {α : Type _} (a : Array α) (i : Nat)
    (v : α) :
    (a.setIfInBounds i v).toList = a.toList.set i v :=
  Array.toList_setIfInBounds

@[scoped grind =] theorem array_toList_extract {α : Type _} (a : Array α) (lo hi : Nat) :
    (a.extract lo hi).toList = (a.toList.drop lo).take (hi - lo) := by
  rw [Array.toList_extract, List.extract_eq_take_drop]

@[scoped grind =] theorem array_size_set_eq {α : Type _} (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) :
    (a.set i v hi).size = a.size :=
  Array.size_set hi

@[scoped grind =] theorem array_size_setIfInBounds_eq {α : Type _} (a : Array α) (i : Nat)
    (v : α) :
    (a.setIfInBounds i v).size = a.size :=
  Array.size_setIfInBounds

theorem array_eq_of_toList_eq {α : Type _} {a b : Array α} (h : a.toList = b.toList) :
    a = b :=
  Array.ext' h

@[scoped grind =] theorem array_extract_set_of_le {α : Type _} (a : Array α) {i lo hi : Nat}
    (v : α) (hlt : i < a.size) (h : hi ≤ i) :
    (a.set i v hlt).extract lo hi = a.extract lo hi := by
  apply Array.ext'
  rw [array_toList_extract, array_toList_extract, array_toList_set]
  refine slice_eq_of_forall_getElem? fun j _ hj => ?_
  exact List.getElem?_set_ne (by omega)

@[scoped grind =] theorem array_extract_set_of_lt {α : Type _} (a : Array α) {i lo hi : Nat}
    (v : α) (hlt : i < a.size) (h : i < lo) :
    (a.set i v hlt).extract lo hi = a.extract lo hi := by
  apply Array.ext'
  rw [array_toList_extract, array_toList_extract, array_toList_set, drop_set_of_lt _ _ h]

@[scoped grind =] theorem array_extract_setIfInBounds_of_le {α : Type _} (a : Array α)
    {i lo hi : Nat} (v : α) (h : hi ≤ i) :
    (a.setIfInBounds i v).extract lo hi = a.extract lo hi := by
  apply Array.ext'
  rw [array_toList_extract, array_toList_extract, array_toList_setIfInBounds]
  refine slice_eq_of_forall_getElem? fun j _ hj => ?_
  exact List.getElem?_set_ne (by omega)

@[scoped grind =] theorem array_extract_setIfInBounds_of_lt {α : Type _} (a : Array α)
    {i lo hi : Nat} (v : α) (h : i < lo) :
    (a.setIfInBounds i v).extract lo hi = a.extract lo hi := by
  apply Array.ext'
  rw [array_toList_extract, array_toList_extract, array_toList_setIfInBounds,
    drop_set_of_lt _ _ h]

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

/-- Discharger for `flist`: closes index/length side conditions via Tier-1 intervals / `assumption`,
FVar-relevance-filtered `omega` (excluding spatial hypotheses), or `wnf_omega`. -/
syntax (name := tacFlistDisch) "flistDisch" : tactic

/-- Simplify `List.getElem?`/`Option.getD`/`List.set` chains, discharging index/length side
conditions via `flistDisch`. -/
syntax (name := tacFlist) "flist" (ppSpace Lean.Parser.Tactic.location)? : tactic

/-- Run `flist` inside a `sym =>` session without tearing down the E-graph. -/
macro "flist" loc:(Lean.Parser.Tactic.location)? : grind =>
  `(grind| ftactic => flist $[$loc]?)

end

meta section

open Lean Meta Elab Tactic

private def exprHasCompoundListLenOrMin (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => n == ``Min.min || n == ``Nat.min ||
      n == ``List.set || n == ``List.take || n == ``List.drop ||
      n == ``List.append || n == ``HAppend.hAppend ||
      n == ``List.replicate || n == ``List.cons || n == ``List.nil
    | _ => false).isSome &&
  (e.find? fun t => match t with
    | .const n _ => n == ``List.length || n == ``Min.min || n == ``Nat.min
    | _ => false).isSome

private def listLenSimpConsts : List Name := [
  ``List.length_set, ``List.length_take, ``List.length_drop, ``List.length_append,
  ``List.length_replicate, ``List.length_cons, ``List.length_nil, ``Nat.lt_min
]

private def flistSimpConsts : List Name := [
  ``List.getD_eq_getElem?_getD, ``List.getElem?_eq_getElem, ``List.getElem?_eq_none,
  ``Option.getD_some, ``Option.getD_none, ``List.getElem?_set_self, ``List.getElem?_set_ne,
  ``List.getElem_set_self, ``List.getElem_set_ne, ``List.getElem_take, ``List.getElem_drop,
  ``List.getElem_append_left, ``List.getElem_append_right, ``List.getElem?_append_left,
  ``List.getElem?_append_right, ``List.getElem_replicate, ``List.length_set,
  ``List.length_take, ``List.length_drop, ``List.length_append, ``List.length_replicate,
  ``List.length_cons, ``List.length_nil, ``LeanQbe.T.FC.getD_drop,
  ``LeanQbe.T.FC.StdList.list_getD_eq_getElem, ``LeanQbe.T.FC.StdList.list_getD_of_length_le,
  ``LeanQbe.T.FC.StdList.list_getD_set_self, ``LeanQbe.T.FC.StdList.list_getD_set_ne,
  ``LeanQbe.T.FC.StdList.list_getD_take_eq, ``LeanQbe.T.FC.StdList.list_getD_drop_eq,
  ``LeanQbe.T.FC.StdList.list_getD_append_left, ``LeanQbe.T.FC.StdList.list_getD_append_right,
  ``LeanQbe.T.FC.Ext.getD_eq_getElem, ``LeanQbe.T.FC.Ext.getD_set_eq,
  ``LeanQbe.T.FC.Ext.getD_set_ne, ``LeanQbe.T.FC.Ext.getElem?_set_of_lt,
  ``LeanQbe.T.FC.Ext.getElem?_take_of_lt, ``LeanQbe.T.FC.Ext.getElem?_replicate_of_lt,
  ``LeanQbe.T.FC.Ext.getD_take_eq, ``LeanQbe.T.FC.Ext.getD_drop_eq,
  ``LeanQbe.T.FC.Ext.getD_append_left, ``LeanQbe.T.FC.Ext.getD_append_right,
  ``LeanQbe.T.FC.Ext.getD_replicate_eq, ``LeanQbe.T.FC.Ext.getD_of_length_le,
  ``LeanQbe.T.FC.Ext.getElem?_take_of_ge, ``LeanQbe.T.FC.Ext.getElem?_drop_eq,
  ``LeanQbe.T.FC.Ext.getElem?_replicate_of_ge, ``LeanQbe.T.FC.Ext.take_set_of_le,
  ``LeanQbe.T.FC.Ext.drop_set_of_lt, ``LeanQbe.T.FC.Ext.take_slice_replace_of_le,
  ``LeanQbe.T.FC.Ext.drop_slice_replace_of_le
]

private def runSimpOnly (consts : List Name) (fvars : Array FVarId) (simpTarget : Bool)
    (disch? : Option Simp.Discharge := none) : TacticM Unit := do
  let g ← getMainGoal
  let thms ← (Elab.Tactic.simpOnlyBuiltins ++ consts).foldlM (·.addConst ·) ({} : SimpTheorems)
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  try
    match ← g.withContext (simpGoal g ctx #[← Simp.getSimprocs] (discharge? := disch?)
        (simplifyTarget := simpTarget) (fvarIdsToSimp := fvars)) with
    | (none, _) => replaceMainGoal []
    | (some (_, g'), _) => replaceMainGoal [g']
  catch _ => pure ()

private def runSimpOnlyLoc (consts : List Name) (loc : Location)
    (disch? : Option Simp.Discharge := none) : TacticM Unit := do
  let (fvs, tgt) ← match loc with
    | .wildcard => pure (← (← getMainGoal).getNondepPropHyps, true)
    | .targets hs t => pure (← getFVarIds hs, t)
  runSimpOnly consts fvs tgt disch?

private def runWnfOmega : TacticM Unit :=
  FC.Wnf.evalTacWnfOmega (mkNode ``FC.Wnf.tacWnfOmega #[mkAtom "wnf_omega", mkNullNode])

private def runFlistDisch : TacticM Unit := do
  let g0 ← getMainGoal
  if ← FC.Wnf.tryCloseGoalTier1 g0 then replaceMainGoal []; return
  if exprHasCompoundListLenOrMin (← instantiateMVars (← g0.getType)) then
    runSimpOnly listLenSimpConsts #[] true
    if (← getGoals).isEmpty then return
  let saved ← saveState
  try FC.Wnf.runOmegaWithBounds (← getMainGoal); replaceMainGoal []; return
  catch _ => restoreState saved
  let g1 ← getMainGoal
  let (lenHyps, anyNeedsWnf) ← g1.withContext do
    let mut hs : Array FVarId := #[]
    let mut wnf := FC.Wnf.exprNeedsWnfNorm (← instantiateMVars (← g1.getType))
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      let hasLen := !d.userName.hasMacroScopes && exprHasCompoundListLenOrMin ty
      let hasWnf := FC.Wnf.exprNeedsWnfNorm ty
      if (!hasLen && !hasWnf) || (← FC.isSpatialHyp ty) || (← FC.Wnf.isWpOrJoinHyp ty) then
        continue
      if hasLen then hs := hs.push d.fvarId
      if hasWnf then wnf := true
    return (hs, wnf)
  if !lenHyps.isEmpty then
    runSimpOnly listLenSimpConsts lenHyps false
    if (← getGoals).isEmpty then return
    if !anyNeedsWnf then FC.Wnf.runOmegaWithBounds (← getMainGoal); replaceMainGoal []; return
  if anyNeedsWnf then runWnfOmega
  else throwError "flistDisch: failed to discharge side condition"

@[tactic tacFlistDisch] public def evalFlistDisch : Tactic := fun _ => runFlistDisch

@[tactic tacFlist] public def evalFlist : Tactic := fun stx => do
  let loc := expandOptLocation stx[1]
  let touchesTarget := match loc with | .wildcard => true | .targets _ t => t
  focus do
    let dRef ← IO.mkRef (← getThe Term.State)
    let tCtx ← readThe Term.Context
    let disch : Simp.Discharge := fun e => do
      let mvar ← mkFreshExprSyntheticOpaqueMVar e `simp.discharger
      let s ← dRef.get
      let run? : TermElabM (Option Lean.Expr) := try
        Term.withoutModifyingElabMetaStateWithInfo do
          Term.withSynthesize (postpone := .no) do
            unless (← Tactic.run mvar.mvarId! runFlistDisch).isEmpty do failure
          let res ← instantiateMVars mvar
          return if res.hasExprMVar then none else some res
      catch _ => return none
      let (res?, s') ← liftM (m := MetaM) <| Term.TermElabM.run run? tCtx s
      dRef.set s'
      return res?
    try runSimpOnlyLoc flistSimpConsts loc (some disch)
    finally set (← dRef.get)
    if (← getGoals).isEmpty then return
    let cleanLoc := if touchesTarget then Location.targets #[] true else loc
    runSimpOnlyLoc [``and_self, ``true_and, ``and_true] cleanLoc
    if touchesTarget && !(← getGoals).isEmpty then
      try runWnfOmega catch _ => pure ()

end

end LeanQbe.T.FC.Ext
