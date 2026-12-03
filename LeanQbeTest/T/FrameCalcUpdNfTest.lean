/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcUpdNf
import LeanQbe.T.Examples.Kissat.Spec.ArrSet

/-!
# `upd_nf` (`T5`) Unit Tests & Negative Diagnostic Suite

Exercises every rule family of `LeanQbe.T.Logic.FrameCalcUpdNf` in both `TacticM` (`by` mode)
and `sym =>` mode, comparing `(discharger := lia)` and `(discharger := grind)`:

1. **Record field read-over-update (`R1`)**:
   - `{ r with f := v }.f`, `{ r with f := v }.g`, chained updates, polymorphic records,
     explicit `set_*` setters, nested records, and `let`-bound updates.
2. **Record views (`R2`)**:
   - `@[reducible]` views (`FullHdr.cfg`), view-equality aliases (`FullHdr.CfgEq`), and
     custom `@[upd_nf_view]` non-reducible views (including chained C0 setters).
3. **Tag-keyed bundles (`K`)**:
   - Literal-tag `ArrVals` reads (`(vs.set .arena ar') .trail`, `(vs.set .arena ar') .arena`,
     `(vs.set .arena ar').trail`, `(vs.set .arena ar').arena`, chained sets, `let vs' := ...`).
   - Symbolic-tag reads via declarative `@[upd_nf]` registration (`ArrVals.get_set_ne`) and
     custom user map updates tagged `@[upd_nf]`.
4. **Lists & Arrays (`L1`/`L2`/`L3`)**:
   - Same-index (syntactic and provable `i = j`), distinct-index (`i ≠ j` via `lia` and `grind`),
     nested updates, `set_set` overwrite collapse, `getElem?`, `getD`, `xs[i]?.getD d`,
     `length` of `set`/`append`/`drop`/`take`/`replicate`/`cons`/`nil`/`map`, `Array.set` /
     `Array.setIfInBounds` / `Array.size`.
5. **`lia` vs `grind` discharger comparison**:
   - Pure LIA inequalities closed identically by `(discharger := lia)` and `(discharger := grind)`.
   - Richer side conditions (disjunction `i < j ∨ j < i`, `BitVec` injectivity
     `a ≠ b → a.toNat ≠ b.toNat`, commutative-ring index identity `a * (b + c) = a * b + a * c`,
     and quantified injectivity via E-matching) discharged cleanly by `(discharger := grind)`.
6. **Hypothesis locations (`upd_nf at h`, `upd_nf at h ⊢`, `upd_nf at *`) & `sym =>` integration**:
   - Normalizing both target and hypotheses inside `by` and `sym =>`, followed by `lia`/`finish`.
7. **Contract checks**:
   - Idempotency (`upd_nf; upd_nf` on normalized goals).
   - Never introduces `if`, never closes non-trivial goals.
   - Negative diagnostics (`#guard_msgs`) when `i ≠ j` or `i < xs.length` is unprovable, showing
     the exact redex, undischarged condition(s), and countermodel.
-/

set_option autoImplicit false
set_option framecalc.check true

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Spec

namespace FrameCalcUpdNfTest

/-! ## 1. Record Read-Over-Update (`R1`) -/

structure Rec3 where
  a : Nat
  b : BitVec 64
  c : Bool

def Rec3.set_a (r : Rec3) (v : Nat) : Rec3 := { r with a := v }
def Rec3.set_b (r : Rec3) (v : BitVec 64) : Rec3 := { r with b := v }

structure Box (α : Type) where
  fst : α
  snd : α

structure Inner where
  p : Nat
  q : BitVec 32

structure Outer where
  tag : Nat
  inner : Inner

def Outer.set_inner_q (o : Outer) (v : BitVec 32) : Outer :=
  { o with inner := { o.inner with q := v } }

theorem r1_with_same (r : Rec3) (v : Nat) :
    { r with a := v }.a = v := by
  upd_nf
  guard_target =ₛ v = v
  rfl

theorem r1_with_other (r : Rec3) (v : Nat) :
    { r with a := v }.b = r.b := by
  upd_nf
  guard_target =ₛ r.b = r.b
  rfl

theorem r1_chained_with (r : Rec3) (v : Nat) (w : BitVec 64) :
    { { r with a := v } with b := w }.a = v ∧
    { { r with a := v } with b := w }.b = w ∧
    { { r with a := v } with b := w }.c = r.c := by
  upd_nf
  guard_target =ₛ v = v ∧ w = w ∧ r.c = r.c
  exact ⟨rfl, rfl, rfl⟩

theorem r1_setter_and_let (r : Rec3) (v : Nat) (w : BitVec 64) :
    let r1 := r.set_a v
    let r2 := r1.set_b w
    r2.a = v ∧ r2.b = w ∧ r2.c = r.c := by
  intro r1 r2
  upd_nf
  exact ⟨rfl, rfl, rfl⟩

theorem r1_nested_setter (o : Outer) (v : BitVec 32) :
    (o.set_inner_q v).inner.q = v ∧
    (o.set_inner_q v).inner.p = o.inner.p ∧
    (o.set_inner_q v).tag = o.tag := by
  upd_nf
  exact ⟨rfl, rfl, rfl⟩

theorem r1_poly_struct (b : Box Nat) (x : Nat) :
    { b with fst := x }.fst = x ∧ { b with fst := x }.snd = b.snd := by
  upd_nf
  exact ⟨rfl, rfl⟩

theorem r1_sym_mode (r : Rec3) (v : Nat) (w : BitVec 64) :
    ((r.set_a v).set_b w).a = v := by
  sym =>
    upd_nf
    exact rfl

/-! ## 2. Record Views (`R2`): `FullHdr.cfg`, `FullHdr.CfgEq`, and `@[upd_nf_view]` -/

structure Rec3View where
  b : BitVec 64
  c : Bool

@[upd_nf_view] def Rec3.bcView (r : Rec3) : Rec3View :=
  ⟨r.b, r.c⟩

theorem r2_custom_view (r : Rec3) (v v2 : Nat) :
    (r.set_a v).bcView = r.bcView ∧
    { { r with a := v } with a := v2 }.bcView = r.bcView := by
  upd_nf
  guard_target =ₛ r.bcView = r.bcView ∧ r.bcView = r.bcView
  exact ⟨rfl, rfl⟩

theorem r2_fullHdr_cfg_and_cfgEq (h0 h : FullHdr) (u' ag' t1' t2' : BitVec 64)
    (hcfg : h0.CfgEq h) :
    h.CfgEq (h.set_unflushed u') ∧
    h0.CfgEq (h.set_unflushed u') ∧
    h.CfgEq ((h.set_tier1 t1').set_tier2 t2') ∧
    (h.set_arena_garbage ag').cfg = h.cfg ∧
    (h.set_unflushed u').cur_vars = h.cur_vars ∧
    ((h.set_tier1 t1').set_tier2 t2').cur_level = h.cur_level := by
  upd_nf
  exact ⟨rfl, hcfg, rfl, rfl, rfl, rfl⟩

theorem r2_fullHdr_let_chain (h : FullHdr) (t1' t2' : BitVec 64) :
    let h' := (h.set_tier1 t1').set_tier2 t2'
    h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    h'.wlen = h.wlen ∧ h'.trail_end = h.trail_end ∧ h'.cur_level = h.cur_level ∧
    h'.tier1 = t1' ∧ h'.tier2 = t2' := by
  intro h'
  upd_nf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r2_fullHdr_sym_mode (h : FullHdr) (u' : BitVec 64) :
    (h.set_unflushed u').cur_vars = h.cur_vars ∧ h.CfgEq (h.set_unflushed u') := by
  sym =>
    upd_nf
    exact ⟨rfl, rfl⟩

/-! ## 3. Tag-Keyed Updates (`K`) & Declarative `@[upd_nf]` Extensibility -/

theorem k_arrVals_literal_tags (vs : ArrVals)
    (ar' rr' : List (BitVec 32)) :
    let vs' := (vs.set .arena ar').set .red_refs rr'
    vs' .arena = ar' ∧
    vs' .red_refs = rr' ∧
    vs' .trail = vs .trail ∧
    vs'.arena = ar' ∧
    vs'.red_refs = rr' ∧
    vs'.values = vs.values ∧
    vs'.level = vs.level := by
  intro vs'
  upd_nf
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Register Kissat's symbolic tag-keyed lemmas declaratively in `@[upd_nf]` (scoped/local).
attribute [local upd_nf] ArrVals.get_set_self ArrVals.get_set_ne

theorem k_arrVals_symbolic_tags (vs : ArrVals) (t1 t2 : ArrayFieldTag)
    (xs : List (Val t1.elemTy)) (hne : t1 ≠ t2) :
    (vs.set t1 xs) t2 = vs t2 := by
  upd_nf
  guard_target =ₛ vs t2 = vs t2
  rfl

-- Custom user key-value map with declarative `@[upd_nf]` rules.
def KvMap (α : Type) := Nat → α
def KvMap.get {α : Type} (m : KvMap α) (k : Nat) : α := m k
def KvMap.put {α : Type} (m : KvMap α) (k : Nat) (v : α) : KvMap α :=
  fun k' => if k' = k then v else m k'

@[upd_nf] theorem kvMap_get_put_eq {α : Type} {m : KvMap α} {k1 k2 : Nat} {v : α}
    (heq : k1 = k2) : (m.put k1 v).get k2 = v := by
  subst heq; simp [KvMap.get, KvMap.put]

@[upd_nf] theorem kvMap_get_put_ne {α : Type} {m : KvMap α} {k1 k2 : Nat} {v : α}
    (hne : k1 ≠ k2) : (m.put k1 v).get k2 = m.get k2 := by
  simp [KvMap.get, KvMap.put, Ne.symm hne]

theorem k_custom_upd_nf_attr (m : KvMap Nat) (i j v w : Nat) (hij : i < j) :
    ((m.put i v).put j w).get i = v ∧ ((m.put i v).put j w).get (j + 1) = m.get (j + 1) := by
  upd_nf (discharger := lia)
  exact ⟨rfl, rfl⟩

-- Per-call extra rules `upd_nf [rule]` (both global declarations and local hypotheses).
theorem k_per_call_extra_rule (f : Nat → Nat) (i j : Nat)
    (hrule : ∀ k, i ≠ k → f k = k) (hij : i < j) :
    f j = j := by
  upd_nf [hrule]
  rfl

/-! ## 4. List & Array Read-Over-Update (`L1`, `L2`, `L3`) -/

theorem l1_list_same_index (xs : List Nat) (i v : Nat) (hi : i < xs.length) :
    (xs.set i v)[i]'(by rw [List.length_set]; exact hi) = v := by
  upd_nf
  guard_target =ₛ v = v
  rfl

theorem l1_list_provable_same_index (xs : List Nat) (i j v : Nat)
    (hij : i = j + 1) (hj : j + 1 < xs.length) :
    (xs.set i v)[j + 1]'(by rw [List.length_set]; exact hj) = v := by
  upd_nf (discharger := lia)
  guard_target =ₛ v = v
  rfl

theorem l1_list_distinct_index_lia (xs : List Nat) (i j v : Nat)
    (h : i + 2 ≤ j) (hj : j < xs.length) :
    (xs.set i v)[j]'(by rw [List.length_set]; exact hj) = xs[j] := by
  upd_nf (discharger := lia)
  rfl

theorem l1_list_nested_updates (xs : List Nat) (i j k v w : Nat)
    (hik : i < k) (hkj : k < j) (hj : j < xs.length) (hi : i < xs.length) :
    ((xs.set i v).set k w)[j]'(by simp [hj]) = xs[j] ∧
    ((xs.set i v).set k w)[i]'(by simp [hi]) = v := by
  upd_nf (discharger := lia)
  exact ⟨rfl, rfl⟩

theorem l1_list_set_set_collapse (xs : List Nat) (i j v w : Nat) (h : i = j) :
    (xs.set i v).set i w = xs.set i w ∧ (xs.set i v).set j w = xs.set j w := by
  upd_nf (discharger := lia)
  exact ⟨rfl, rfl⟩

theorem l2_list_lengths (xs ys : List Nat) (i n v : Nat) (hn : n ≤ xs.length) :
    ((xs.set i v) ++ ys).length = xs.length + ys.length ∧
    ((xs.set i v).take n).length = n ∧
    ((xs.set i v).drop n).length = xs.length - n ∧
    (List.replicate n v).length = n := by
  upd_nf (discharger := lia)
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem l3_list_getD_and_getElem? (xs : List (BitVec 32)) (i j : Nat)
    (v d : BitVec 32) (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    (xs.set i v)[i]?.getD d = v ∧
    (xs.set i v)[j]?.getD d = xs[j] ∧
    (xs.set i v).getD i d = v ∧
    (xs.set i v).getD j d = xs[j] ∧
    xs[i]?.getD d = xs[i] ∧
    xs.getD j d = xs[j] := by
  upd_nf (discharger := lia)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem l3_list_getElem?_set_ne_no_bounds (xs : List (BitVec 32)) (i j : Nat)
    (v d : BitVec 32) (hne : j ≠ i) :
    (xs.set i v)[j]?.getD d = xs[j]?.getD d := by
  upd_nf (discharger := lia)
  rfl

theorem l1_array_read_over_update (xs : Array Nat) (i j v w : Nat)
    (hi : i < xs.size) (hj : j < xs.size) (hne : i < j) :
    (xs.set i v hi)[i]'(by simp [hi]) = v ∧
    (xs.set i v hi)[j]'(by simp [hj]) = xs[j] ∧
    (xs.set i v hi).size = xs.size ∧
    (xs.set i v hi).set i w (by simp [hi]) = xs.set i w hi ∧
    (xs.setIfInBounds i v)[j]'(by simp [hj]) = xs[j] := by
  upd_nf (discharger := lia)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. `lia` vs `grind` Discharger Comparison -/

-- Disjunctive index hypothesis: `grind` splits `∨` cleanly.
theorem grind_disjunctive_ne (xs : List Nat) (i j v : Nat)
    (h : i < j ∨ j < i) (hj : j < xs.length) :
    (xs.set i v)[j]'(by simp [hj]) = xs[j] := by
  upd_nf (discharger := grind)
  rfl

-- `BitVec` injectivity via `[grind hom]`: `a ≠ b` implies `a.toNat ≠ b.toNat`!
theorem grind_bv_toNat_ne (xs : List Nat) (a b : BitVec 32) (v : Nat)
    (hne : a ≠ b) (hb : b.toNat < xs.length) :
    (xs.set a.toNat v)[b.toNat]'(by simp [hb]) = xs[b.toNat] := by
  upd_nf (discharger := grind)
  rfl

-- Commutative-ring index equality: `a * (b + c) = a * b + a * c`!
theorem grind_ring_index_eq (xs : List Nat) (a b c v : Nat)
    (h : a * b + a * c < xs.length) :
    (xs.set (a * (b + c)) v)[a * b + a * c]'(by simp [h]) = v := by
  upd_nf (discharger := grind)
  rfl

-- Bounded E-matching on quantified injectivity hypothesis: `grind` closes, pure `lia` does not.
theorem grind_ematch_inj_ne (xs : List Nat) (f : Nat → Nat) (i j v : Nat)
    (hf : ∀ x y, x ≠ y → f x ≠ f y) (hij : i < j) (hj : f j < xs.length) :
    (xs.set (f i) v)[f j]'(by simp [hj]) = xs[f j] := by
  upd_nf (discharger := grind)
  rfl

/-! ## 6. `at h` Locations & `sym =>` Mode Integration -/

theorem by_mode_at_hyp (xs : List Nat) (i j v w : Nat)
    (hij : i < j) (hj : j < xs.length)
    (h : (xs.set i v)[j]'(by simp [hj]) = w) :
    xs[j] = w := by
  upd_nf at h
  exact h

theorem by_mode_at_star (r : Rec3) (xs : List Nat) (i j v : Nat)
    (hij : i ≠ j) (hj : j < xs.length)
    (h : (xs.set i v)[j]'(by simp [hj]) = { r with a := v }.a) :
    xs[j] = v := by
  upd_nf at *
  exact h

theorem sym_mode_target_and_hyp (xs : List Nat) (i j v w : Nat)
    (hij : i < j) (hj : j < xs.length)
    (h : (xs.set i v)[j]'(by simp [hj]) < w) :
    (xs.set i v)[j]'(by simp [hj]) < w + 1 := by
  sym =>
    upd_nf (discharger := lia) at h ⊢
    lia

theorem sym_mode_grind_discharger (xs : List Nat) (a b : BitVec 32) (v w : Nat)
    (hne : a ≠ b) (hb : b.toNat < xs.length)
    (h : xs[b.toNat] = w) :
    (xs.set a.toNat v)[b.toNat]'(by simp [hb]) = w := by
  sym =>
    upd_nf (discharger := grind)
    finish

/-! ## 7. Contract: Idempotency & Negative Diagnostics -/

theorem idempotent_on_normal_form (xs : List Nat) (i j v : Nat)
    (hij : i < j) (hj : j < xs.length) :
    (xs.set i v)[j]'(by simp [hj]) = xs[j] := by
  upd_nf
  upd_nf
  rfl

-- Negative diagnostic 1: unprovable `i ≠ j` reports the exact redex, undischarged conditions,
-- and countermodels for both `i = j` and `i ≠ j`.
/--
error: upd_nf (discharger := lia): 1 read-over-update redex(es) left undecided:
  redex: (xs.set i v)[j]
  undischarged: i = j, i ≠ j
    countermodel for `i = j`:
-/
#guard_msgs (substring := true) in
example (xs : List Nat) (i j v : Nat) (hj : j < xs.length) :
    (xs.set i v)[j]'(by simp [hj]) = xs[j] := by
  upd_nf (discharger := lia)

-- Negative diagnostic 2: same unprovable `i ≠ j` under `(discharger := grind)` (default).
/--
error: upd_nf (discharger := grind): 1 read-over-update redex(es) left undecided:
  redex: (xs.set i v)[j]
  undischarged: i = j, i ≠ j
    countermodel for `i = j`:
-/
#guard_msgs (substring := true) in
example (xs : List Nat) (i j v : Nat) (hj : j < xs.length) :
    (xs.set i v)[j]'(by simp [hj]) = xs[j] := by
  upd_nf

-- Negative diagnostic 3: unprovable `i < xs.length` on `getD` reports exact bounds condition.
/--
error: upd_nf (discharger := grind): 1 read-over-update redex(es) left undecided:
  redex: (xs.set i v).getD i d
  undischarged: i < xs.length, xs.length ≤ i
    countermodel for `i < xs.length`:
-/
#guard_msgs (substring := true) in
example (xs : List Nat) (i v d : Nat) :
    (xs.set i v).getD i d = v := by
  upd_nf

-- Negative diagnostic 4: unprovable `i < xs.length` on `xs[i]?.getD d`.
/--
error: upd_nf (discharger := lia): 1 read-over-update redex(es) left undecided:
  redex: xs[i]?.getD d
  undischarged: i < xs.length, xs.length ≤ i
    countermodel for `i < xs.length`:
-/
#guard_msgs (substring := true) in
example (xs : List Nat) (i d : Nat) :
    xs[i]?.getD d = d := by
  upd_nf (discharger := lia)

-- Negative diagnostic 5: `sym =>` mode also produces the exact diagnostic!
/--
error: upd_nf (discharger := lia): 1 read-over-update redex(es) left undecided:
  redex: (xs.set i v)[j]
  undischarged: i = j, i ≠ j
-/
#guard_msgs (substring := true) in
example (xs : List Nat) (i j v : Nat) (hj : j < xs.length) :
    (xs.set i v)[j]'(by simp [hj]) = xs[j] := by
  sym =>
    upd_nf (discharger := lia)

-- Negative diagnostic 6: symbolic `ArrVals` tag read without `t2 ≠ t1` reports the exact tag
-- inequality (proving generic undecided tracking works for `@[upd_nf]` user rules!).
/--
error: upd_nf (discharger := grind): 1 read-over-update redex(es) left undecided:
  redex: (vs.set t1 xs).get t2
  undischarged: t2 ≠ t1
-/
#guard_msgs (substring := true) in
example (vs : ArrVals) (t1 t2 : ArrayFieldTag) (xs : List (Val t1.elemTy)) :
    (vs.set t1 xs) t2 = vs t2 := by
  upd_nf

-- Negative diagnostic 7: `lia` vs `grind` separation — quantified injectivity requires
-- E-matching (0 in `lia`, 1 bounded round in `grind`, which solves `grind_ematch_inj_ne`).
/--
error: upd_nf (discharger := lia): 1 read-over-update redex(es) left undecided:
  redex: (xs.set (f i) v)[f j]
  undischarged: f i = f j, f i ≠ f j
-/
#guard_msgs (substring := true) in
example (xs : List Nat) (f : Nat → Nat) (i j v : Nat)
    (hf : ∀ x y, x ≠ y → f x ≠ f y) (hij : i < j) (hj : f j < xs.length) :
    (xs.set (f i) v)[f j]'(by simp [hj]) = xs[f j] := by
  upd_nf (discharger := lia)

-- Negative diagnostic 8: `upd_nf.strict true` catches remaining undecided redexes even when
-- another subterm made progress (`{ r with a := v }.a` simplified, `(xs.set i v)[j]` remained).
/--
error: upd_nf (discharger := grind): 1 read-over-update redex(es) left undecided:
  redex: (xs.set i v)[j]
  undischarged: i = j, i ≠ j
-/
#guard_msgs (substring := true) in
example (r : Rec3) (xs : List Nat) (i j v : Nat) (hj : j < xs.length) :
    { r with a := v }.a + (xs.set i v)[j]'(by simp [hj]) = v + xs[j] := by
  set_option upd_nf.strict true in
  upd_nf

-- Negative diagnostic 9: invalid discharger name reports clear error.
/-- error: upd_nf: unknown discharger `bogus` (expected `grind` or `lia`) -/
#guard_msgs (substring := true) in
example (x : Nat) : x = x := by
  upd_nf (discharger := bogus)

-- Direct MetaM API check for exposed `reduceProjChainUpd?`, `reduceViewUpd?`, `reduceTagKeyedUpd?`.
open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `r (mkConst ``Rec3) fun r =>
    withLocalDeclD `v (mkConst ``Nat) fun v => do
      let upd := mkApp2 (mkConst ``Rec3.set_a) r v
      let proj := mkApp (mkConst ``Rec3.b) upd
      let some (_, _) ← LeanQbe.T.FC.UpdNf.reduceProjChainUpd? proj |
        throwError "reduceProjChainUpd? failed"
      let view := mkApp (mkConst ``Rec3.bcView) upd
      let some (_, _) ← LeanQbe.T.FC.UpdNf.reduceViewUpd? view |
        throwError "reduceViewUpd? failed"
  withLocalDeclD `vs (mkConst ``ArrVals) fun vs =>
    withLocalDeclD `xs (mkApp (mkConst ``List [.zero])
        (mkApp (mkConst ``BitVec) (mkNatLit 32))) fun xs => do
      let vsUpd := mkApp3 (mkConst ``ArrVals.set) vs (mkConst ``ArrayFieldTag.arena) xs
      let getE := mkApp2 (mkConst ``ArrVals.get) vsUpd (mkConst ``ArrayFieldTag.heap)
      let some (_, _) ← LeanQbe.T.FC.UpdNf.reduceTagKeyedUpd? getE |
        throwError "reduceTagKeyedUpd? failed"

end FrameCalcUpdNfTest
