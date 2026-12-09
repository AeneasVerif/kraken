/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Dag.View
import Init.Omega

/-!
# Full `PROB ‖ CERT` Combined DAG Typing & `DagWf` Decomposition (`Cpc.Dag.Typing`)

Typing predicates and complete structural inversion theorems over `DagView` (`PROB ‖ CERT`),
connecting `Wire.DagWf d.prob d.cert` (and `Wire.Prob.Wf p`) to per-sort, per-symbol,
per-node, and per-step invariants:

1. Unified well-formedness predicates (`DagView.Wf`, `DagView.validateTables?`,
   `DagView.StrictBinders`, `DagView.FullWf`, `DagView.QuantifierFree`).
2. Table-level inversion theorems for `resolveSortTable?`, `resolvePoolSorts?`,
   `resolveSymTable?`, `validateNodeTable?`, and `validateCertStepsLoop`.
3. Exact correspondence between validated tables `(allSorts, allSyms, allNodes)` and
   `DagView` accessors (`d.resolvedSorts`, `d.sig.funs`, `d.nodeSort`, `d.natLitAt?`),
   full `PROB` closure (`DagView.prob_closure_of_probWf`), `SmtLib2.Sig.wf`, and
   `Bool`-sorted `asserts` / `lemmas` / `CERT.STEP` conclusions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Dag

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. Combined `DagView` Well-Formedness & Binder Predicates -/

/-- Computable Boolean decision procedure for combined `PROB ‖ CERT` `DagWf`. -/
def DagView.checkWf (d : DagView) : Bool :=
  checkDagWf d.prob d.cert

/-- Combined `PROB ‖ CERT` Ruling 2 well-formedness predicate (`Wire.DagWf d.prob d.cert`). -/
def DagView.Wf (d : DagView) : Prop :=
  DagWf d.prob d.cert

/-- Validate the combined `PROB ‖ CERT` sort, symbol, and node tables, returning
`(allSorts, allSyms, allNodes)` on success. -/
def DagView.validateTables? (d : DagView) :
    Option (Array SmtSort × Array (SymKind × FunSig) × Array ValidNodeInfo) := do
  if !d.cert.wellFramedB then
    none
  else do
    let (pSorts, pSyms, pNodes) ← validateProbTables? d.prob
    let allSorts ← resolveSortTable? d.cert.sortsX.toList pSorts
    let allSyms  ← resolveSymTable? d.cert.poolX allSorts d.cert.symsX.toList pSyms
    let allNodes ← validateNodeTable? d.cert.poolX d.cert.litsX allSorts allSyms
                     d.cert.nodesX.toList pNodes
    some (allSorts, allSyms, allNodes)

/-- Check that a `.varSym` `.symRef` node uses the same `SortId` as its symbol declaration. -/
def strictVarRefB (d : DagView) (r : NodeRec) : Bool :=
  if r.ar == .symRef then
    match d.symRec? r.a0.toNat with
    | some sym => if sym.kind == .varSym then sym.retSort == r.sortId else true
    | none => true
  else
    true

/-- Computable check that every `.varSym` `.symRef` node in `d` uses canonical `sym.retSort`. -/
def DagView.strictBindersB (d : DagView) : Bool :=
  d.prob.nodes.toList.all (strictVarRefB d) && d.cert.nodesX.toList.all (strictVarRefB d)

/-- Proposition stating every `.varSym` `.symRef` node in `d` agrees syntactically on `SortId`. -/
def DagView.StrictBinders (d : DagView) : Prop :=
  d.strictBindersB = true

/-- Computable check that `d` is both `DagWf` and `StrictBinders`. -/
def DagView.checkFullWf (d : DagView) : Bool :=
  d.checkWf && d.strictBindersB

/-- Full well-formedness (`DagWf ∧ StrictBinders`), guaranteeing zero-fallback evaluation
including on quantified `forallOp`/`existsOp` nodes. -/
def DagView.FullWf (d : DagView) : Prop :=
  d.Wf ∧ d.StrictBinders

/-- Mode-parameterized Pass-1 well-formedness check (`qfBasic` vs `fullDtQuant`). -/
def DagView.checkWfMode (mode : WfMode) (d : DagView) : Bool :=
  checkDagWfMode mode d.prob d.cert

/-- Mode-parameterized full well-formedness (`checkDagWfMode mode ∧ StrictBinders`). -/
def DagView.FullWfMode (mode : WfMode) (d : DagView) : Prop :=
  checkDagWfMode mode d.prob d.cert = true ∧ d.StrictBinders

/-- True iff `NodeRec` `r` is not a binder operator (`forallOp`/`existsOp`/`lambdaOp`). -/
def isNonBinderRecB (r : NodeRec) : Bool :=
  r.op != NodeOp.forallOp.toUInt16 &&
  r.op != NodeOp.existsOp.toUInt16 &&
  r.op != NodeOp.lambdaOp.toUInt16

/-- Computable check that `d` contains no binder nodes (`forallOp`/`existsOp`/`lambdaOp`). -/
def DagView.isQuantifierFreeB (d : DagView) : Bool :=
  d.prob.nodes.toList.all isNonBinderRecB && d.cert.nodesX.toList.all isNonBinderRecB

/-- Proposition stating `d` contains no quantifier/binder nodes. -/
def DagView.QuantifierFree (d : DagView) : Prop :=
  d.isQuantifierFreeB = true

end

public section

instance DagView.instDecidableWf (d : DagView) : Decidable d.Wf :=
  instDecidableDagWf d.prob d.cert

instance DagView.instDecidableStrictBinders (d : DagView) : Decidable d.StrictBinders :=
  inferInstanceAs (Decidable (d.strictBindersB = true))

instance DagView.instDecidableFullWf (d : DagView) : Decidable d.FullWf :=
  inferInstanceAs (Decidable (d.Wf ∧ d.StrictBinders))

instance DagView.instDecidableFullWfMode (mode : WfMode) (d : DagView) :
    Decidable (d.FullWfMode mode) :=
  inferInstanceAs (Decidable (checkDagWfMode mode d.prob d.cert = true ∧ d.StrictBinders))

instance DagView.instDecidableQuantifierFree (d : DagView) : Decidable d.QuantifierFree :=
  inferInstanceAs (Decidable (d.isQuantifierFreeB = true))

/-- True iff `SmtSort` contains no Phase-3 `.dt` constructor. -/
def sortNoDtB : SmtSort → Bool
  | .bool      => true
  | .int       => true
  | .real      => true
  | .bv _      => true
  | .array i e => sortNoDtB i && sortNoDtB e
  | .usort _   => true
  | .seq e     => sortNoDtB e
  | .char      => true
  | .regLan    => true
  | .dt _      => false

end

/-! ## 2. Helper Lemmas on `ArrayPrefix`, `SmtSort`, and `Wire` Validators (`<= std3`) -/

private theorem ite_false_elim {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem ite_none_elim {P : Prop} [Decidable P] {α : Type} {x : Option α} {y : α}
    (h : (if P then none else x) = some y) : ¬ P ∧ x = some y := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem ite_some_elim {P : Prop} [Decidable P] {α : Type} {a y : α}
    (h : (if P then some a else none) = some y) : P ∧ a = y := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; cases h

private theorem dite_none_elim {P : Prop} [Decidable P] {α : Type} {f : P → Option α} {y : α}
    (h : (if hp : P then f hp else none) = some y) : ∃ hp : P, f hp = some y := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; cases h

private theorem dite_false_elim {P : Prop} [Decidable P] {f : P → Bool}
    (h : (if hp : P then f hp else false) = true) : ∃ hp : P, f hp = true := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; cases h

private def checkNodeOpRange (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let c := UInt16.ofNat (base + k)
    (match NodeOp.ofUInt16? c with | none => true | some op => op.toUInt16 == c) &&
      checkNodeOpRange base k

private theorem checkNodeOpRange_spec (base : Nat) :
    ∀ n, checkNodeOpRange base n = true → ∀ k < n,
      let c := UInt16.ofNat (base + k)
      (match NodeOp.ofUInt16? c with | none => true | some op => op.toUInt16 == c) = true
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, h, k, hk => by
    dsimp only [checkNodeOpRange] at h
    rw [Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact checkNodeOpRange_spec base n h.2 k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn)

private theorem dite_ne_none {P : Prop} [inst : Decidable P] {α : Type}
    {t : P → Option α} {e : Option α} (hnp : ¬ P) (he : e = none) :
    dite P t (fun _ => e) = none := by
  cases inst with
  | isTrue hp => exact (hnp hp).elim
  | isFalse _ => exact he

private theorem u16_ne_of_le {c k : UInt16} (hle : 214 ≤ c.toNat) (hk : k.toNat < 214) :
    ¬ (c = k) := by
  intro heq; subst heq; exact Nat.not_lt.mpr hle hk

public theorem arrayPrefix_getElem {α : Type} {a b : Array α} (hp : ArrayPrefix a b)
    {i : Nat} (hi : i < a.size) :
    b[i]'(Nat.lt_of_lt_of_le hi hp.1) = a[i] := by
  have hib : i < b.size := Nat.lt_of_lt_of_le hi hp.1
  exact Option.some.inj ((Array.getElem?_eq_getElem hib).symm.trans (hp.2 i hi))

public theorem arityCode_beq_iff (a b : ArityCode) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

public theorem symKind_beq_iff (a b : SymKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

public theorem toUInt16_of_nodeOpOfUInt16? {w : UInt16} {op : NodeOp}
    (h : NodeOp.ofUInt16? w = some op) : op.toUInt16 = w := by
  have hchk (base n : Nat) (hok : checkNodeOpRange base n = true)
      (hlo : base ≤ w.toNat) (hhi : w.toNat < base + n) : op.toUInt16 = w := by
    have hk := checkNodeOpRange_spec base n hok (w.toNat - base) (by omega)
    dsimp only at hk
    rw [show base + (w.toNat - base) = w.toNat by omega, UInt16.ofNat_toNat, h] at hk
    exact beq_iff_eq.mp hk
  by_cases h1 : w.toNat < 64
  · exact hchk 0 64 rfl (Nat.zero_le _) h1
  · by_cases h2 : w.toNat < 128
    · exact hchk 64 64 rfl (by omega) h2
    · by_cases h3 : w.toNat < 192
      · exact hchk 128 64 rfl (by omega) h3
      · by_cases h4 : w.toNat < 214
        · exact hchk 192 22 rfl (by omega) h4
        · have hnone : NodeOp.ofUInt16? w = none := by
            have hle : 214 ≤ w.toNat := Nat.le_of_not_lt h4
            unfold NodeOp.ofUInt16? NodeOp.ofUInt16?.match_1; dsimp only
            repeat refine dite_ne_none (u16_ne_of_le hle (by decide)) ?_
            rfl
          rw [hnone] at h; cases h

public theorem DagView.checkWf_iff (d : DagView) : d.checkWf = true ↔ d.Wf :=
  Iff.rfl

public theorem DagView.checkFullWf_iff (d : DagView) : d.checkFullWf = true ↔ d.FullWf := by
  dsimp only [checkFullWf, FullWf, StrictBinders]
  rw [Bool.and_eq_true, checkWf_iff]

public theorem DagView.ofProb_wf_iff (p : Prob) : (DagView.ofProb p).Wf ↔ p.Wf := by
  dsimp only [DagView.Wf, DagWf, checkDagWf, DagView.ofProb, Prob.Wf, Prob.checkWf]
  have hcf : emptyCert.wellFramedB = true := emptyCert_wellFramed
  rw [hcf, Bool.not_true, ite_eq_right Bool.false_ne_true]
  cases hvp : validateProbTables? p with
  | none => exact Iff.rfl
  | some triple =>
    rcases triple with ⟨pSorts, pSyms, pNodes⟩
    have hs0 : emptyCert.sortsX.toList = [] := rfl
    have hsy0 : emptyCert.symsX.toList = [] := rfl
    have hn0 : emptyCert.nodesX.toList = [] := rfl
    have hst0 : emptyCert.steps.toList = [] := rfl
    rw [hs0, hsy0, hn0, hst0]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### Sort Table Inversion (`resolveSortRec?`, `resolveSortTable?`, `maxUsortBound`) -/

public theorem resolveSortRec?_wireWf_noDt {acc : Array SmtSort} {r : SortRec} {s : SmtSort}
    (hacc : ∀ i (hi : i < acc.size), acc[i].wireWfB = true ∧ sortNoDtB acc[i] = true)
    (hres : resolveSortRec? acc r = some s) :
    s.wireWfB = true ∧ sortNoDtB s = true := by
  unfold resolveSortRec? at hres
  rcases ite_none_elim hres with ⟨_, hres⟩
  cases hk : r.kind with
  | bool | int | real | char =>
    rw [hk] at hres; dsimp only at hres
    rcases (ite_some_elim hres).2 with rfl
    exact ⟨rfl, rfl⟩
  | bv =>
    rw [hk] at hres; dsimp only at hres
    rcases ite_some_elim hres with ⟨hcond, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    refine ⟨?_, rfl⟩
    dsimp only [SmtSort.wireWfB, SmtSort.maxWireBvWidth]
    have hlt : r.a.toNat < 2 ^ 28 := by dsimp only [maxBvWidth] at hcond; exact hcond.1.2
    exact decide_eq_true ⟨by omega, hlt⟩
  | array =>
    rw [hk] at hres; dsimp only at hres
    rcases dite_none_elim hres with ⟨h1, hres⟩
    rcases dite_none_elim hres with ⟨h2, hres⟩
    rcases Option.some.inj hres with rfl
    rcases hacc r.a.toNat h1 with ⟨hw1, hd1⟩
    rcases hacc r.b.toNat h2 with ⟨hw2, hd2⟩
    dsimp only [SmtSort.wireWfB, sortNoDtB]
    rw [hw1, hw2, hd1, hd2]
    exact ⟨rfl, rfl⟩
  | usort =>
    rw [hk] at hres; dsimp only at hres
    rcases (ite_some_elim hres).2 with rfl
    exact ⟨rfl, rfl⟩
  | seq =>
    rw [hk] at hres; dsimp only at hres
    rcases dite_none_elim hres with ⟨h1, hres⟩
    rcases (ite_some_elim hres).2 with rfl
    rcases hacc r.a.toNat h1 with ⟨hw1, hd1⟩
    dsimp only [SmtSort.wireWfB, sortNoDtB]
    rw [hw1, hd1]
    exact ⟨rfl, rfl⟩
  | reglan | dt =>
    rw [hk] at hres; cases hres

public theorem resolveSortTable?_inv (rs : List SortRec) :
    ∀ (acc out : Array SmtSort),
      resolveSortTable? rs acc = some out →
      out = resolveSortsTotal rs acc ∧
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      ((∀ i (hi : i < acc.size), acc[i].wireWfB = true ∧ sortNoDtB acc[i] = true) →
        ∀ i (hi : i < out.size), out[i].wireWfB = true ∧ sortNoDtB out[i] = true) ∧
      (∀ k (hk : k < rs.length),
        ∃ (pref : Array SmtSort) (s : SmtSort),
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some s ∧
          resolveSortRec? pref rs[k] = some s) := by
  induction rs with
  | nil =>
    intro acc out h
    dsimp only [resolveSortTable?] at h
    rcases Option.some.inj h with rfl
    refine ⟨rfl, arrayPrefix_refl acc, by simp, id, fun k hk => by simp at hk⟩
  | cons r rs ih =>
    intro acc out h
    dsimp only [resolveSortTable?] at h
    cases hrec : resolveSortRec? acc r with
    | none => rw [hrec] at h; cases h
    | some s =>
      rw [hrec] at h; dsimp only at h
      rcases ih (acc.push s) out h with ⟨heq, hpfx, hsz, hwf, hstep⟩
      have htot : resolveSortRecTotal acc r = s := by
        dsimp only [resolveSortRecTotal]; rw [hrec]; rfl
      have houtEq : out = resolveSortsTotal (r :: rs) acc := by
        dsimp only [resolveSortsTotal]; rwa [htot]
      have hsz' : out.size = acc.size + (r :: rs).length := by
        simpa [Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hsz
      refine ⟨houtEq, arrayPrefix_trans (arrayPrefix_push acc s) hpfx, hsz', ?_, ?_⟩
      · intro haccWf
        apply hwf
        intro i hi
        rw [Array.size_push] at hi
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt]
          exact haccWf i hlt
        · have heqi : i = acc.size := by omega
          subst heqi
          rw [Array.getElem_push_eq]
          exact resolveSortRec?_wireWf_noDt haccWf hrec
      · intro k hk
        cases k with
        | zero =>
          have hltP : acc.size < (acc.push s).size := by simp
          have hget : out[acc.size + 0]? = some s := by
            have h1 := hpfx.2 acc.size hltP
            simpa [Array.getElem_push_eq] using h1
          exact ⟨acc, s, by omega, arrayPrefix_trans (arrayPrefix_push acc s) hpfx, hget, hrec⟩
        | succ k' =>
          have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
          rcases hstep k' hk' with ⟨pref, s', hpsz, hppfx, hget', hprec⟩
          have hidx : (acc.push s).size + k' = acc.size + (k' + 1) := by
            simp [Array.size_push]; omega
          exact ⟨pref, s', by omega, hppfx, by rwa [← hidx], hprec⟩

private theorem foldl_max_ge_init (xs : List SmtSort) (init : Nat) :
    init ≤ xs.foldl (fun acc s => max acc (sortUsortBound s)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (sortUsortBound x)) (ih _)

private theorem foldl_max_ge_mem (xs : List SmtSort) (init : Nat) :
    ∀ s ∈ xs, sortUsortBound s ≤ xs.foldl (fun acc s => max acc (sortUsortBound s)) init := by
  induction xs generalizing init with
  | nil => intro _ hs; simp at hs
  | cons x xs ih =>
    intro s hs
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init (sortUsortBound s)) (foldl_max_ge_init xs _)
    · exact ih _ s hmem

public theorem sortUsortBound_le_maxUsortBound {sorts : List SmtSort} {s : SmtSort}
    (hs : s ∈ sorts) :
    sortUsortBound s ≤ maxUsortBound sorts :=
  foldl_max_ge_mem sorts 0 s hs

public theorem sortInScope_of_bound_noDt (usorts : Nat) (funs : List FunSig) :
    ∀ s : SmtSort, sortUsortBound s ≤ usorts → sortNoDtB s = true →
      Sig.sortInScope { usorts, dts := 0, funs } s
  | .bool, _, _ => trivial
  | .int, _, _ => trivial
  | .real, _, _ => trivial
  | .bv _, _, _ => trivial
  | .array i e, hb, hnd => by
      dsimp only [sortUsortBound] at hb
      dsimp only [sortNoDtB] at hnd
      rw [Bool.and_eq_true] at hnd
      exact ⟨sortInScope_of_bound_noDt usorts funs i (Nat.le_trans (Nat.le_max_left _ _) hb) hnd.1,
             sortInScope_of_bound_noDt usorts funs e (Nat.le_trans (Nat.le_max_right _ _) hb) hnd.2⟩
  | .usort id, hb, _ => by
      dsimp only [sortUsortBound] at hb
      change id < usorts
      omega
  | .seq e, hb, hnd => by
      dsimp only [sortUsortBound] at hb
      dsimp only [sortNoDtB] at hnd
      exact sortInScope_of_bound_noDt usorts funs e hb hnd
  | .char, _, _ => trivial
  | .regLan, _, _ => trivial
  | .dt _, _, hnd => by cases hnd

/-! ### Pool Sort & Symbol Table Inversion (`resolvePoolSorts?`, `resolveSymTable?`) -/

public theorem resolvePoolSorts?_spec (localPool : Array UInt32) (sorts : Array SmtSort) :
    ∀ (k off : Nat) (ss : List SmtSort),
      resolvePoolSorts? localPool sorts off k = some ss →
      ss.length = k ∧
      (∀ s ∈ ss, ∃ sid, ∃ hs : sid < sorts.size, s = sorts[sid]) ∧
      ss = (List.range k).map fun j =>
        (sorts[((localPool[off + j]?).getD 0).toNat]?).getD .bool := by
  intro k
  induction k with
  | zero =>
    intro off ss h
    dsimp only [resolvePoolSorts?] at h
    rcases Option.some.inj h with rfl
    exact ⟨rfl, fun _ hs => by simp at hs, rfl⟩
  | succ k ih =>
    intro off ss h
    dsimp only [resolvePoolSorts?] at h
    rcases dite_none_elim h with ⟨h1, h⟩
    rcases dite_none_elim h with ⟨h2, h⟩
    cases hrest : resolvePoolSorts? localPool sorts (off + 1) k with
    | none => rw [hrest] at h; cases h
    | some rest =>
      rw [hrest] at h; dsimp only at h
      rcases Option.some.inj h with rfl
      rcases ih (off + 1) rest hrest with ⟨hlen, hmem, hmap⟩
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hsr
        · exact ⟨localPool[off].toNat, h2, rfl⟩
        · exact hmem s hsr
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · simp [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2]
        · rw [hmap]
          apply List.map_congr_left
          intro j _
          have hidx : off + (j + 1) = (off + 1) + j := by omega
          simp [Function.comp, hidx]

public theorem resolveSymRec?_inv {localPool : Array UInt32} {sorts : Array SmtSort}
    {acc : Array (SymKind × FunSig)} {r : SymRec} {entry : SymKind × FunSig}
    (h : resolveSymRec? localPool sorts acc r = some entry) :
    r.self.toNat = acc.size ∧
    SymRec.arityValid r.arity = true ∧
    (r.kind = .funSym ∨ (r.kind = .varSym ∧ r.arity = 0)) ∧
    r.retSort.toNat < sorts.size ∧
    r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size ∧
    entry.1 = r.kind ∧
    entry.2.args.length = r.arity.toNat ∧
    (∀ s ∈ entry.2.args, ∃ sid, ∃ hs : sid < sorts.size, s = sorts[sid]) ∧
    entry.2.args = ((List.range r.arity.toNat).map fun j =>
      (sorts[((localPool[r.argPoolOff.toNat + j]?).getD 0).toNat]?).getD .bool) ∧
    (∀ hret : r.retSort.toNat < sorts.size, entry.2.ret = sorts[r.retSort.toNat]) := by
  unfold resolveSymRec? at h
  rcases ite_none_elim h with ⟨hbad1, h⟩
  rcases ite_none_elim h with ⟨hbad2, h⟩
  rcases dite_none_elim h with ⟨hret, h⟩
  by_cases hlim : r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size
  · rw [ite_eq_left hlim] at h
    cases hps : resolvePoolSorts? localPool sorts r.argPoolOff.toNat r.arity.toNat with
    | none => rw [hps] at h; cases h
    | some argSorts =>
      rw [hps] at h; dsimp only at h
      rcases Option.some.inj h with rfl
      rcases resolvePoolSorts?_spec localPool sorts r.arity.toNat
        r.argPoolOff.toNat argSorts hps with ⟨hlen, hmem, hmap⟩
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
        Classical.not_not, Bool.not_eq_false] at hbad1
      have hkind : r.kind = .funSym ∨ (r.kind = .varSym ∧ r.arity = 0) := by
        cases hk : r.kind with
        | funSym => exact Or.inl rfl
        | varSym =>
          right
          refine ⟨rfl, ?_⟩
          by_cases ha : r.arity == 0
          · exact beq_iff_eq.mp ha
          · exfalso
            rw [hk] at hbad2
            have hne1 : (SymKind.varSym == .funSym) = false := rfl
            have hne2 : (SymKind.varSym == .varSym) = true := rfl
            have haF : (r.arity == 0) = false := Bool.eq_false_iff.mpr ha
            rw [hne1, hne2, haF] at hbad2
            exact hbad2 rfl
        | ctorSym =>
          exfalso; rw [hk] at hbad2; exact hbad2 rfl
        | selSym =>
          exfalso; rw [hk] at hbad2; exact hbad2 rfl
      exact ⟨hbad1.1, hbad1.2, hkind, hret, hlim, rfl, hlen, hmem, hmap, fun _ => rfl⟩
  · rw [ite_eq_right hlim] at h; cases h

public theorem resolveSymTable?_inv (localPool : Array UInt32) (sorts : Array SmtSort)
    (rs : List SymRec) :
    ∀ (acc out : Array (SymKind × FunSig)),
      resolveSymTable? localPool sorts rs acc = some out →
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      (∀ k (hk : k < rs.length),
        ∃ (pref : Array (SymKind × FunSig)) (entry : SymKind × FunSig),
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some entry ∧
          resolveSymRec? localPool sorts pref rs[k] = some entry) := by
  induction rs with
  | nil =>
    intro acc out h
    dsimp only [resolveSymTable?] at h
    rcases Option.some.inj h with rfl
    exact ⟨arrayPrefix_refl acc, by simp, fun k hk => by simp at hk⟩
  | cons r rs ih =>
    intro acc out h
    dsimp only [resolveSymTable?] at h
    cases hrec : resolveSymRec? localPool sorts acc r with
    | none => rw [hrec] at h; cases h
    | some entry =>
      rw [hrec] at h; dsimp only at h
      rcases ih (acc.push entry) out h with ⟨hpfx, hsz, hstep⟩
      have hsz' : out.size = acc.size + (r :: rs).length := by
        simpa [Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hsz
      refine ⟨arrayPrefix_trans (arrayPrefix_push acc entry) hpfx, hsz', ?_⟩
      intro k hk
      cases k with
      | zero =>
        have hltP : acc.size < (acc.push entry).size := by simp
        have hget : out[acc.size + 0]? = some entry := by
          have h1 := hpfx.2 acc.size hltP
          simpa [Array.getElem_push_eq] using h1
        exact ⟨acc, entry, by omega, arrayPrefix_trans (arrayPrefix_push acc entry) hpfx,
          hget, hrec⟩
      | succ k' =>
        have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
        rcases hstep k' hk' with ⟨pref, entry', hpsz, hppfx, hget', hprec⟩
        have hidx : (acc.push entry).size + k' = acc.size + (k' + 1) := by
          simp [Array.size_push]; omega
        exact ⟨pref, entry', by omega, hppfx, by rwa [← hidx], hprec⟩

/-! ### Node Table & Step Stream Inversion (`validateNodeRec?`, `validateNodeTable?`) -/

public theorem validateNodeRec?_inv {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {acc : Array ValidNodeInfo} {r : NodeRec} {info : ValidNodeInfo}
    (h : validateNodeRec? localPool localLits sorts syms acc r = some info) :
    r.sortId.toNat < sorts.size ∧
    (∃ op : NodeOp, NodeOp.ofUInt16? r.op = some op) ∧
    (∀ hs : r.sortId.toNat < sorts.size, info.sort = sorts[r.sortId.toNat]) ∧
    (∀ hs : r.sortId.toNat < sorts.size,
      info.natLit? =
        (if r.ar != .literal || r.op != NodeOp.intPos.toUInt16 then none
         else if sorts[r.sortId.toNat] != .int || r.a0.toNat + r.a1.toNat > localLits.size then none
         else match extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
           | some limbs => if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none
           | none => none)) ∧
    (r.ar = .symRef → r.a0.toNat < syms.size) ∧
    (r.ar = .symApp → r.a0.toNat < localPool.size ∧
      (∀ ho : r.a0.toNat < localPool.size, localPool[r.a0.toNat].toNat < syms.size)) ∧
    (∀ vid, info.varSymId? = some vid →
      r.ar = .symRef ∧ r.op = NodeOp.symRef.toUInt16 ∧ r.a1 = 0 ∧ r.a0.toNat = vid ∧
      vid < syms.size ∧
      (∀ hv : vid < syms.size, (syms[vid]).1 = .varSym ∧ (syms[vid]).2.args = [] ∧
        (syms[vid]).2.ret = info.sort)) := by
  unfold validateNodeRec? at h
  rcases dite_none_elim h with ⟨hSort, h⟩
  dsimp only [bind, Option.bind] at h
  cases hop : NodeOp.ofUInt16? r.op with
  | none => rw [hop] at h; cases h
  | some op =>
    rw [hop] at h; dsimp only at h
    have hopEq : op.toUInt16 = r.op := toUInt16_of_nodeOpOfUInt16? hop
    cases har : r.ar with
    | symRef =>
      rw [har] at h; dsimp only at h
      rcases ite_none_elim h with ⟨hbad, h⟩
      rcases dite_none_elim h with ⟨hSym, h⟩
      rcases ite_some_elim h with ⟨hok, rfl⟩
      have hopSym : op = .symRef := by
        cases op <;> first | rfl | exact (hbad rfl).elim
      have ha1 : r.a1 = 0 := by
        by_cases h1 : r.a1 == 0
        · exact beq_iff_eq.mp h1
        · exfalso
          have hne : (r.a1 != 0) = true := by simp [bne, h1]
          exact hbad (by simp [hne])
      have hrop : r.op = NodeOp.symRef.toUInt16 := by rw [← hopEq, hopSym]
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hok
      refine ⟨hSort, ⟨op, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => hSym,
        fun hc => (by cases hc), ?_⟩
      intro vid hv
      dsimp only at hv
      rcases ite_some_elim hv with ⟨hvk, rfl⟩
      exact ⟨rfl, hrop, ha1, rfl, hSym, fun _ => ⟨(symKind_beq_iff _ _).mp hvk, hok.1, hok.2⟩⟩
    | symApp =>
      rw [har] at h; dsimp only at h
      rcases ite_none_elim h with ⟨_, h⟩
      rcases dite_none_elim h with ⟨hOff, h⟩
      rcases dite_none_elim h with ⟨hSym, h⟩
      rcases ite_none_elim h with ⟨_, h⟩
      cases hex : extractPoolChildren? localPool acc.size (r.a0.toNat + 1) (r.a1.toNat - 1) with
      | none => rw [hex] at h; cases h
      | some argIds =>
        rw [hex] at h; dsimp only at h
        rcases (ite_some_elim h).2 with rfl
        exact ⟨hSort, ⟨op, rfl⟩, fun _ => rfl, fun _ => rfl,
          fun hc => (by cases hc), fun _ => ⟨hOff, fun _ => hSym⟩, fun _ hv => (by cases hv)⟩
    | literal =>
      rw [har] at h; dsimp only at h
      rcases ite_none_elim h with ⟨hlim, h⟩
      cases hex : extractLitLimbs? localLits r.a0.toNat r.a1.toNat with
      | none => rw [hex] at h; cases h
      | some limbs =>
        rw [hex] at h; dsimp only at h
        cases op with
        | intPos =>
          dsimp only at h
          rcases ite_some_elim h with ⟨hok, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          refine ⟨hSort, ⟨.intPos, rfl⟩, fun _ => hok.1.symm, fun _ => ?_,
            fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩
          have hrop : r.op = NodeOp.intPos.toUInt16 := hopEq.symm
          have hlimF : decide (r.a0.toNat + r.a1.toNat > localLits.size) = false :=
            decide_eq_false hlim
          rw [hrop, hok.1]
          simp [hlimF, hok.2]; rfl
        | intNeg =>
          dsimp only at h
          rcases ite_some_elim h with ⟨hok, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          have hrop : r.op = NodeOp.intNeg.toUInt16 := hopEq.symm
          refine ⟨hSort, ⟨.intNeg, rfl⟩, fun _ => hok.1.1.symm, fun _ => ?_,
            fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩
          rw [hrop]; rfl
        | realLit =>
          dsimp only at h
          rcases ite_some_elim h with ⟨hok, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          have hrop : r.op = NodeOp.realLit.toUInt16 := hopEq.symm
          refine ⟨hSort, ⟨.realLit, rfl⟩, fun _ => hok.1.symm, fun _ => ?_,
            fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩
          rw [hrop]; rfl
        | bvLit =>
          dsimp only at h
          cases hs : sorts[r.sortId.toNat] with
          | bv w =>
            rw [hs] at h; dsimp only at h
            rcases (ite_some_elim h).2 with rfl
            have hrop : r.op = NodeOp.bvLit.toUInt16 := hopEq.symm
            refine ⟨hSort, ⟨.bvLit, rfl⟩, fun _ => hs.symm, fun _ => ?_,
              fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩
            rw [hrop]; rfl
          | bool | int | real | array _ _ | usort _ | seq _ | char | regLan | dt _ =>
            rw [hs] at h; cases h
        | strLit =>
          dsimp only at h
          rcases ite_some_elim h with ⟨hok, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          have hrop : r.op = NodeOp.strLit.toUInt16 := hopEq.symm
          refine ⟨hSort, ⟨.strLit, rfl⟩, fun _ => hok.1.symm, fun _ => ?_,
            fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩
          rw [hrop]; rfl
        | _ => cases h
    | inline0 | inline1 | inline2 =>
      rw [har] at h; dsimp only at h
      rcases ite_none_elim h with ⟨_, h⟩
      rcases (ite_some_elim h).2 with rfl
      exact ⟨hSort, ⟨op, rfl⟩, fun _ => rfl, fun _ => rfl,
        fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩
    | pooled =>
      rw [har] at h; dsimp only at h
      rcases ite_none_elim h with ⟨_, h⟩
      cases hex : extractPoolChildren? localPool acc.size r.a0.toNat r.a1.toNat with
      | none => rw [hex] at h; cases h
      | some cs =>
        rw [hex] at h; dsimp only at h
        rcases (ite_some_elim h).2 with rfl
        exact ⟨hSort, ⟨op, rfl⟩, fun _ => rfl, fun _ => rfl,
          fun hc => (by cases hc), fun hc => (by cases hc), fun _ hv => (by cases hv)⟩

public theorem validateNodeTable?_inv (localPool : Array UInt32) (localLits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (rs : List NodeRec) :
    ∀ (acc out : Array ValidNodeInfo),
      validateNodeTable? localPool localLits sorts syms rs acc = some out →
      ArrayPrefix acc out ∧
      out.size = acc.size + rs.length ∧
      (∀ k (hk : k < rs.length),
        ∃ (pref : Array ValidNodeInfo) (info : ValidNodeInfo),
          pref.size = acc.size + k ∧
          ArrayPrefix pref out ∧
          out[acc.size + k]? = some info ∧
          validateNodeRec? localPool localLits sorts syms pref rs[k] = some info) := by
  induction rs with
  | nil =>
    intro acc out h
    dsimp only [validateNodeTable?] at h
    rcases Option.some.inj h with rfl
    exact ⟨arrayPrefix_refl acc, by simp, fun k hk => by simp at hk⟩
  | cons r rs ih =>
    intro acc out h
    dsimp only [validateNodeTable?] at h
    cases hrec : validateNodeRec? localPool localLits sorts syms acc r with
    | none => rw [hrec] at h; cases h
    | some info =>
      rw [hrec] at h; dsimp only at h
      rcases ih (acc.push info) out h with ⟨hpfx, hsz, hstep⟩
      have hsz' : out.size = acc.size + (r :: rs).length := by
        simpa [Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hsz
      refine ⟨arrayPrefix_trans (arrayPrefix_push acc info) hpfx, hsz', ?_⟩
      intro k hk
      cases k with
      | zero =>
        have hltP : acc.size < (acc.push info).size := by simp
        have hget : out[acc.size + 0]? = some info := by
          have h1 := hpfx.2 acc.size hltP
          simpa [Array.getElem_push_eq] using h1
        exact ⟨acc, info, by omega, arrayPrefix_trans (arrayPrefix_push acc info) hpfx,
          hget, hrec⟩
      | succ k' =>
        have hk' : k' < rs.length := Nat.lt_of_succ_lt_succ hk
        rcases hstep k' hk' with ⟨pref, info', hpsz, hppfx, hget', hprec⟩
        have hidx : (acc.push info).size + k' = acc.size + (k' + 1) := by
          simp [Array.size_push]; omega
        exact ⟨pref, info', by omega, hppfx, by rwa [← hidx], hprec⟩

public theorem allBoolNodeIdsB_spec {nodeInfos : Array ValidNodeInfo} {ids : List TermId}
    (h : allBoolNodeIdsB nodeInfos ids = true) :
    ∀ tid ∈ ids, ∃ hlt : tid.toNat < nodeInfos.size, nodeInfos[tid.toNat].sort = .bool := by
  intro tid hmem
  have h1 := List.all_eq_true.mp h tid hmem
  rcases dite_false_elim h1 with ⟨hlt, h1⟩
  exact ⟨hlt, beq_iff_eq.mp h1⟩

private theorem validateCertStepsLoop_cons_eq (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
    (facts : Array (Option TermId)) (scopes : List (Nat × TermId))
    (s : StepRec) (rest : List StepRec) :
    validateCertStepsLoop p c allNodes stepIdx facts scopes (s :: rest) =
      match StepOp.ofUInt16? s.header.opc with
      | none => false
      | some opc =>
        if s.header.flags != stepFlagNone then false
        else if !s.frameValidB then false
        else if hConcl : s.header.concl.toNat < allNodes.size then
          if allNodes[s.header.concl.toNat].sort != .bool then false
          else
            let premsOk := s.prems.toList.all fun pf =>
              pf.toNat < stepIdx &&
              match facts[pf.toNat]? with
              | some (some _) => true
              | _ => false
            if !premsOk then false
            else
              let concl := s.header.concl
              match opc with
              | .assume =>
                if !scopes.isEmpty || s.prems.size != 0 || s.args.size != 1 then false
                else
                  let slot := s.args[0]!.toNat
                  if hSlot : slot < p.asserts.size then
                    p.asserts[slot] == concl &&
                    validateCertStepsLoop p c allNodes (stepIdx + 1)
                      (facts.push (some concl)) scopes rest
                  else false
              | .lemma =>
                if s.prems.size != 0 || s.args.size != 1 then false
                else
                  let slot := s.args[0]!.toNat
                  if hSlot : slot < p.lemmas.size then
                    p.lemmas[slot] == concl &&
                    validateCertStepsLoop p c allNodes (stepIdx + 1)
                      (facts.push (some concl)) scopes rest
                  else false
              | .push =>
                if s.prems.size != 0 || s.args.size != 0 then false
                else
                  let scopes' := (stepIdx, concl) :: scopes
                  scopes'.length ≤ c.header.maxDepth.toNat &&
                  validateCertStepsLoop p c allNodes (stepIdx + 1)
                    (facts.push (some concl)) scopes' rest
              | .pop =>
                match scopes with
                | [] => false
                | (pushIdx, asmTid) :: scopesTail =>
                  if s.prems.size != 1 || s.args.size != 0 then false
                  else
                    let bodyFact := s.prems[0]!.toNat
                    match facts[bodyFact]? with
                    | some (some bodyTid) =>
                      isImpliesNodeB p c concl asmTid bodyTid &&
                      let cleared := clearPoppedFacts facts pushIdx
                      validateCertStepsLoop p c allNodes (stepIdx + 1)
                        (cleared.push (some concl)) scopesTail rest
                    | _ => false
              | _ =>
                validateCertStepsLoop p c allNodes (stepIdx + 1)
                  (facts.push (some concl)) scopes rest
        else false := rfl

public theorem validateCertStepsLoop_concl_bool (p : Prob) (c : Cert)
    (allNodes : Array ValidNodeInfo) :
    ∀ (steps : List StepRec) (stepIdx : Nat) (facts : Array (Option TermId))
      (scopes : List (Nat × TermId)),
      validateCertStepsLoop p c allNodes stepIdx facts scopes steps = true →
      ∀ s ∈ steps,
        (StepOp.ofUInt16? s.header.opc).isSome = true ∧
        s.header.flags = stepFlagNone ∧
        s.frameValidB = true ∧
        ∃ hlt : s.header.concl.toNat < allNodes.size,
          allNodes[s.header.concl.toNat].sort = .bool := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ hs; simp at hs
  | cons s rest ih =>
    intro stepIdx facts scopes h t ht
    rw [validateCertStepsLoop_cons_eq] at h
    cases hopc : StepOp.ofUInt16? s.header.opc with
    | none => rw [hopc] at h; cases h
    | some opc =>
      rw [hopc] at h; dsimp only at h
      rcases ite_false_elim h with ⟨hfl, h⟩
      rcases ite_false_elim h with ⟨hfr, h⟩
      rcases dite_false_elim h with ⟨hConcl, h⟩
      rcases ite_false_elim h with ⟨hbool, h⟩
      rcases ite_false_elim h with ⟨_, h⟩
      rcases List.mem_cons.mp ht with hts | hmem
      · subst hts
        have hflEq : t.header.flags = stepFlagNone := by simpa [bne_iff_ne] using hfl
        have hfrEq : t.frameValidB = true := by simpa using hfr
        have hboolEq : allNodes[t.header.concl.toNat].sort = .bool := by
          simpa [bne_iff_ne] using hbool
        exact ⟨by simp [hopc], hflEq, hfrEq, hConcl, hboolEq⟩
      · cases opc with
        | assume =>
          dsimp only at h
          rcases ite_false_elim h with ⟨_, h⟩
          rcases dite_false_elim h with ⟨_, h⟩
          rw [Bool.and_eq_true] at h
          exact ih _ _ _ h.2 t hmem
        | lemma =>
          dsimp only at h
          rcases ite_false_elim h with ⟨_, h⟩
          rcases dite_false_elim h with ⟨_, h⟩
          rw [Bool.and_eq_true] at h
          exact ih _ _ _ h.2 t hmem
        | push =>
          dsimp only at h
          rcases ite_false_elim h with ⟨_, h⟩
          rw [Bool.and_eq_true] at h
          exact ih _ _ _ h.2 t hmem
        | pop =>
          dsimp only at h
          cases scopes with
          | nil => cases h
          | cons sc scopesTail =>
            rcases sc with ⟨pushIdx, asmTid⟩
            dsimp only at h
            rcases ite_false_elim h with ⟨_, h⟩
            cases hbf : facts[s.prems[0]!.toNat]? with
            | none => rw [hbf] at h; cases h
            | some opt =>
              rw [hbf] at h
              cases opt with
              | none => cases h
              | some bodyTid =>
                dsimp only at h
                rw [Bool.and_eq_true] at h
                exact ih _ _ _ h.2 t hmem
        | _ =>
          exact ih _ _ _ h t hmem

/-! ## 3. Master `DagView.Wf` & `Prob.Wf` Decomposition Theorems (`<= std3`) -/

/-- Exact equivalence between `DagView.Wf` and `validateTables?` + `validateCertStepsLoop`. -/
public theorem DagView.wf_iff_validateTables (d : DagView) :
    d.Wf ↔
      ∃ allSorts allSyms allNodes,
        d.validateTables? = some (allSorts, allSyms, allNodes) ∧
        validateCertStepsLoop d.prob d.cert allNodes 0 #[] [] d.cert.steps.toList = true := by
  dsimp only [DagView.Wf, DagWf, checkDagWf, DagView.validateTables?]
  cases hc : d.cert.wellFramedB with
  | false =>
    change false = true ↔ _
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, hvt, _⟩
      change (if (!false) = true then none else _) = some _ at hvt
      cases hvt
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    cases hvp : validateProbTables? d.prob with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, hvt, _⟩; cases hvt
    | some pt =>
      rcases pt with ⟨pSorts, pSyms, pNodes⟩
      dsimp only
      cases hs : resolveSortTable? d.cert.sortsX.toList pSorts with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, hvt, _⟩; cases hvt
      | some allSorts =>
        dsimp only
        cases hsy : resolveSymTable? d.cert.poolX allSorts d.cert.symsX.toList pSyms with
        | none =>
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, hvt, _⟩; cases hvt
        | some allSyms =>
          dsimp only
          cases hn : validateNodeTable? d.cert.poolX d.cert.litsX allSorts allSyms
              d.cert.nodesX.toList pNodes with
          | none =>
            constructor
            · intro h; cases h
            · rintro ⟨_, _, _, hvt, _⟩; cases hvt
          | some allNodes =>
            dsimp only
            constructor
            · intro h; exact ⟨allSorts, allSyms, allNodes, rfl, h⟩
            · rintro ⟨_, _, _, heq, h⟩
              rcases Option.some.inj heq with heq1
              rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
              rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
              exact h

/-- Decompose `validateProbTables? p = some (pSorts, pSyms, pNodes)` into exact table facts. -/
public theorem validateProbTables?_inv {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (h : validateProbTables? p = some (pSorts, pSyms, pNodes)) :
    p.WellFramed ∧
    p.header.nDt = 0 ∧
    pSorts = p.resolvedSorts ∧
    pSorts.size = p.sorts.size ∧
    pSyms.size = p.syms.size ∧
    pNodes.size = p.nodes.size ∧
    resolveSortTable? p.sorts.toList #[] = some pSorts ∧
    resolveSymTable? p.pool pSorts p.syms.toList #[] = some pSyms ∧
    validateNodeTable? p.pool p.lits pSorts pSyms p.nodes.toList #[] = some pNodes ∧
    allBoolNodeIdsB pNodes p.asserts.toList = true ∧
    allBoolNodeIdsB pNodes p.lemmas.toList = true := by
  unfold validateProbTables? at h
  rcases ite_none_elim h with ⟨hbad, h⟩
  dsimp only [bind, Option.bind] at h
  cases hs : resolveSortTable? p.sorts.toList #[] with
  | none => rw [hs] at h; cases h
  | some ps =>
    rw [hs] at h; dsimp only at h
    cases hsy : resolveSymTable? p.pool ps p.syms.toList #[] with
    | none => rw [hsy] at h; cases h
    | some psy =>
      rw [hsy] at h; dsimp only at h
      cases hn : validateNodeTable? p.pool p.lits ps psy p.nodes.toList #[] with
      | none => rw [hn] at h; cases h
      | some pn =>
        rw [hn] at h; dsimp only at h
        rcases ite_some_elim h with ⟨hbl, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
          Bool.not_eq_false, Classical.not_not] at hbad
        rw [Bool.and_eq_true] at hbl
        rcases resolveSortTable?_inv p.sorts.toList #[] ps hs with ⟨hseq, _, hssz, _, _⟩
        rcases resolveSymTable?_inv p.pool ps p.syms.toList #[] psy hsy with ⟨_, hsysz, _⟩
        rcases validateNodeTable?_inv p.pool p.lits ps psy p.nodes.toList #[] pn hn with
          ⟨_, hnsz, _⟩
        exact ⟨hbad.1, hbad.2, hseq, by simpa using hssz, by simpa using hsysz,
          by simpa using hnsz, rfl, hsy, hn, hbl.1, hbl.2⟩

/-- Complete structural inversion of `DagView.validateTables?`. -/
public theorem DagView.validateTables?_inv {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (h : d.validateTables? = some (allSorts, allSyms, allNodes)) :
    d.cert.WellFramed ∧
    ∃ pSorts pSyms pNodes,
      validateProbTables? d.prob = some (pSorts, pSyms, pNodes) ∧
      resolveSortTable? d.cert.sortsX.toList pSorts = some allSorts ∧
      resolveSymTable? d.cert.poolX allSorts d.cert.symsX.toList pSyms = some allSyms ∧
      validateNodeTable? d.cert.poolX d.cert.litsX allSorts allSyms
        d.cert.nodesX.toList pNodes = some allNodes ∧
      allSorts = d.resolvedSorts ∧
      allSorts.size = d.nSorts ∧
      allSyms.size = d.nSyms ∧
      allNodes.size = d.nNodes ∧
      ArrayPrefix pSorts allSorts ∧
      ArrayPrefix pSyms allSyms ∧
      ArrayPrefix pNodes allNodes := by
  unfold validateTables? at h
  rcases ite_none_elim h with ⟨hc, h⟩
  dsimp only [bind, Option.bind] at h
  cases hvp : validateProbTables? d.prob with
  | none => rw [hvp] at h; cases h
  | some pt =>
    rcases pt with ⟨pSorts, pSyms, pNodes⟩
    rw [hvp] at h; dsimp only at h
    cases hs : resolveSortTable? d.cert.sortsX.toList pSorts with
    | none => rw [hs] at h; cases h
    | some aSorts =>
      rw [hs] at h; dsimp only at h
      cases hsy : resolveSymTable? d.cert.poolX aSorts d.cert.symsX.toList pSyms with
      | none => rw [hsy] at h; cases h
      | some aSyms =>
        rw [hsy] at h; dsimp only at h
        cases hn : validateNodeTable? d.cert.poolX d.cert.litsX aSorts aSyms
            d.cert.nodesX.toList pNodes with
        | none => rw [hn] at h; cases h
        | some aNodes =>
          rw [hn] at h; dsimp only at h
          have heq := Option.some.inj h
          rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          have hcw : d.cert.WellFramed := by simpa [Cert.WellFramed] using hc
          rcases validateProbTables?_inv hvp with
            ⟨_, _, hpSortsEq, hpSortsSz, hpSymsSz, hpNodesSz, _, _, _, _, _⟩
          rcases resolveSortTable?_inv d.cert.sortsX.toList pSorts aSorts hs with
            ⟨haSortsEq, hpfxS, haSortsSz, _, _⟩
          rcases resolveSymTable?_inv d.cert.poolX aSorts d.cert.symsX.toList pSyms aSyms hsy
            with ⟨hpfxSy, haSymsSz, _⟩
          rcases validateNodeTable?_inv d.cert.poolX d.cert.litsX aSorts aSyms
            d.cert.nodesX.toList pNodes aNodes hn with ⟨hpfxN, haNodesSz, _⟩
          have hresEq : aSorts = d.resolvedSorts := by
            rw [haSortsEq, hpSortsEq]; rfl
          refine ⟨hcw, pSorts, pSyms, pNodes, rfl, hs, hsy, hn, hresEq, ?_, ?_, ?_,
            hpfxS, hpfxSy, hpfxN⟩
          · rw [haSortsSz, hpSortsSz, Array.length_toList]; rfl
          · rw [haSymsSz, hpSymsSz, Array.length_toList]; rfl
          · rw [haNodesSz, hpNodesSz, Array.length_toList]; rfl

/-- Every sort in a well-formed `PROB ‖ CERT` DAG satisfies `SmtSort.wireWfB`, `SmtSort.wf`,
and `sortNoDtB`. -/
public theorem DagView.sort_wf_of_validateTables {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (h : d.validateTables? = some (allSorts, allSyms, allNodes))
    {sid : Nat} (hsid : sid < d.nSorts) :
    (d.sortOf sid).wireWfB = true ∧ (d.sortOf sid).wf ∧ sortNoDtB (d.sortOf sid) = true := by
  rcases d.validateTables?_inv h with
    ⟨_, pSorts, pSyms, pNodes, hvp, hs, _, _, hresEq, hszS, _, _, _, _, _⟩
  rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, hpS, _, _, _, _⟩
  have hpWf : ∀ i (hi : i < pSorts.size), pSorts[i].wireWfB = true ∧ sortNoDtB pSorts[i] = true :=
    (resolveSortTable?_inv d.prob.sorts.toList #[] pSorts hpS).2.2.2.1 (fun _ hi => by simp at hi)
  have haWf := (resolveSortTable?_inv d.cert.sortsX.toList pSorts allSorts hs).2.2.2.1 hpWf
  have hlt : sid < allSorts.size := by omega
  rcases haWf sid hlt with ⟨hw, hnd⟩
  have hsortEq : d.sortOf sid = allSorts[sid] := by
    rw [d.sortOf_eq_getElem hsid]
    simp [hresEq]
  rw [hsortEq]
  exact ⟨hw, SmtSort.wf_of_wireWfB hw, hnd⟩

public theorem DagView.sort_wf_of_wf {d : DagView} (hwf : d.Wf)
    {sid : Nat} (hsid : sid < d.nSorts) :
    (d.sortOf sid).wireWfB = true ∧ (d.sortOf sid).wf ∧ sortNoDtB (d.sortOf sid) = true := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨_, _, _, hvt, _⟩
  exact d.sort_wf_of_validateTables hvt hsid

/-- Exact correspondence between validated `allSyms` entries and `d.symRec?` / `d.sig.funs`. -/
public theorem DagView.allSyms_spec {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (h : d.validateTables? = some (allSorts, allSyms, allNodes))
    {symId : Nat} (hsym : symId < d.nSyms) :
    ∃ r : SymRec,
      d.symRec? symId = some r ∧
      r.self.toNat = symId ∧
      (r.kind = .funSym ∨ (r.kind = .varSym ∧ r.arity = 0)) ∧
      allSyms[symId]? = some (r.kind, d.symFunSig symId) ∧
      (d.symFunSig symId).args.length = r.arity.toNat ∧
      (d.symFunSig symId).ret = d.sortOf r.retSort.toNat ∧
      (d.symFunSig symId).wf ∧
      (∀ s ∈ (d.symFunSig symId).args, d.sig.sortInScope s) ∧
      d.sig.sortInScope (d.symFunSig symId).ret := by
  rcases d.validateTables?_inv h with
    ⟨_, pSorts, pSyms, pNodes, hvp, _, hsyC, _, hresEq, hszS, hszSy, _, hpfxS, hpfxSy, _⟩
  rcases validateProbTables?_inv hvp with
    ⟨_, _, hpSortsEq, hpSortsSz, hpSymsSz, _, _, hsyP, _, _, _⟩
  have hScopeOfSid : ∀ sid (hs : sid < d.nSorts),
      (d.sortOf sid).wf ∧ d.sig.sortInScope (d.sortOf sid) := by
    intro sid hs
    rcases d.sort_wf_of_validateTables h hs with ⟨_, hwf, hnd⟩
    have hmem : d.sortOf sid ∈ d.resolvedSorts.toList := by
      rw [d.sortOf_eq_getElem hs]
      exact Array.getElem_mem_toList (by rw [d.resolvedSorts_size]; exact hs)
    have hbd := sortUsortBound_le_maxUsortBound hmem
    exact ⟨hwf, sortInScope_of_bound_noDt _ _ _ hbd hnd⟩
  by_cases hp : symId < d.prob.syms.size
  · have hsymEq : d.symFunSig symId = d.prob.symFunSig d.prob.syms[symId] := by
      dsimp only [symFunSig]; exact dite_eq_left hp
    have hstep := (resolveSymTable?_inv d.prob.pool pSorts d.prob.syms.toList #[] pSyms hsyP).2.2
      symId (by simpa using hp)
    rcases hstep with ⟨pref, entry, hpsz, _, hgetP, hrec⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hrec
    rcases resolveSymRec?_inv hrec with
      ⟨hself, _, hkind, hret, _, hk1, hlen, hargMem, hargsMap, hretEq⟩
    have hretV := hretEq hret
    have hgetAll : allSyms[symId]? = some entry := by
      have h1 := hpfxSy.2 symId (by omega)
      have h2 : pSyms[symId]'(by omega) = entry :=
        Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
      rwa [h2] at h1
    have hfunEq : entry.2 = d.prob.symFunSig d.prob.syms[symId] := by
      rcases entry with ⟨k, ⟨args, ret⟩⟩
      dsimp only at hargsMap hretV
      unfold Prob.symFunSig
      dsimp only
      have hret' : d.prob.syms[symId].retSort.toNat < d.prob.resolvedSorts.size := by
        rw [← hpSortsEq]; exact hret
      have hargs' : args = (List.range d.prob.syms[symId].arity.toNat).map (fun j =>
          (d.prob.resolvedSorts[((d.prob.pool[d.prob.syms[symId].argPoolOff.toNat + j]?).getD
            0).toNat]?).getD .bool) := by
        simpa [hpSortsEq] using hargsMap
      have hret'' : ret = (d.prob.resolvedSorts[d.prob.syms[symId].retSort.toNat]?).getD .bool := by
        rw [hretV, Array.getElem?_eq_getElem hret']; simp [hpSortsEq]
      rw [hargs', hret'']
    have hretSortP : d.prob.syms[symId].retSort.toNat < d.prob.sorts.size := by omega
    have hretAll : d.prob.syms[symId].retSort.toNat < d.nSorts := by unfold nSorts; omega
    have hretD : (d.symFunSig symId).ret = d.sortOf d.prob.syms[symId].retSort.toNat := by
      rw [hsymEq, ← hfunEq, hretV, d.sortOf_prob hretSortP]
      have hret' : d.prob.syms[symId].retSort.toNat < d.prob.resolvedSorts.size := by
        rw [← hpSortsEq]; exact hret
      dsimp only [Prob.sortOf]
      rw [Array.getElem?_eq_getElem hret']
      simp [hpSortsEq]
    refine ⟨d.prob.syms[symId], d.symRec?_prob hp, by omega, hkind, ?_, ?_, hretD, ?_, ?_, ?_⟩
    · rw [hgetAll]
      congr 1
      cases entry with
      | mk k fs =>
        dsimp only at hk1 hfunEq
        rw [hsymEq, hk1, hfunEq]
    · rw [hsymEq, ← hfunEq]; exact hlen
    · refine ⟨fun s hs => ?_, ?_⟩
      · rw [hsymEq, ← hfunEq] at hs
        rcases hargMem s hs with ⟨sid, hsidP, rfl⟩
        have hsidD : sid < d.nSorts := by unfold nSorts; omega
        have hEqS : pSorts[sid] = d.sortOf sid := by
          rw [d.sortOf_prob (by omega), Prob.sortOf, ← hpSortsEq, Array.getElem?_eq_getElem hsidP]
          rfl
        rw [hEqS]; exact (hScopeOfSid sid hsidD).1
      · rw [hretD]; exact (hScopeOfSid _ hretAll).1
    · intro s hs
      rw [hsymEq, ← hfunEq] at hs
      rcases hargMem s hs with ⟨sid, hsidP, rfl⟩
      have hsidD : sid < d.nSorts := by unfold nSorts; omega
      have hEqS : pSorts[sid] = d.sortOf sid := by
        rw [d.sortOf_prob (by omega), Prob.sortOf, ← hpSortsEq, Array.getElem?_eq_getElem hsidP]
        rfl
      rw [hEqS]; exact (hScopeOfSid sid hsidD).2
    · rw [hretD]; exact (hScopeOfSid _ hretAll).2
  · have hge : d.prob.syms.size ≤ symId := Nat.le_of_not_lt hp
    have hk : symId - d.prob.syms.size < d.cert.symsX.size := by unfold nSyms at hsym; omega
    have hsymEq : d.symFunSig symId = d.certSymFunSig d.cert.symsX[symId - d.prob.syms.size] := by
      dsimp only [symFunSig]; rw [dite_eq_right hp, dite_eq_left hk]
    have hstep :=
      (resolveSymTable?_inv d.cert.poolX allSorts d.cert.symsX.toList pSyms allSyms hsyC).2.2
      (symId - d.prob.syms.size) (by simpa using hk)
    rcases hstep with ⟨pref, entry, hpsz, _, hgetC, hrec⟩
    simp only [Array.getElem_toList] at hrec
    have hidxEq : pSyms.size + (symId - d.prob.syms.size) = symId := by omega
    rw [hidxEq] at hgetC
    rcases resolveSymRec?_inv hrec with
      ⟨hself, _, hkind, hret, _, hk1, hlen, hargMem, hargsMap, hretEq⟩
    have hretV := hretEq hret
    have hfunEq : entry.2 = d.certSymFunSig d.cert.symsX[symId - d.prob.syms.size] := by
      rcases entry with ⟨kd, ⟨args, ret⟩⟩
      dsimp only at hargsMap hretV
      unfold certSymFunSig
      dsimp only
      have hret' : d.cert.symsX[symId - d.prob.syms.size].retSort.toNat < d.resolvedSorts.size := by
        rw [← hresEq]; exact hret
      have hargs' : args = (List.range d.cert.symsX[symId - d.prob.syms.size].arity.toNat).map
          (fun j => (d.resolvedSorts[((d.cert.poolX[
            d.cert.symsX[symId - d.prob.syms.size].argPoolOff.toNat + j]?).getD 0).toNat]?).getD
            .bool) := by
        simpa [hresEq] using hargsMap
      have hret'' : ret = (d.resolvedSorts[
          d.cert.symsX[symId - d.prob.syms.size].retSort.toNat]?).getD .bool := by
        rw [hretV, Array.getElem?_eq_getElem hret']; simp [hresEq]
      rw [hargs', hret'']
    have hretAll : d.cert.symsX[symId - d.prob.syms.size].retSort.toNat < d.nSorts := by omega
    have hretD : (d.symFunSig symId).ret =
        d.sortOf d.cert.symsX[symId - d.prob.syms.size].retSort.toNat := by
      rw [hsymEq, ← hfunEq, hretV, d.sortOf_eq_getElem hretAll]
      simp [hresEq]
    refine ⟨d.cert.symsX[symId - d.prob.syms.size], d.symRec?_cert hge hsym,
      by omega, hkind, ?_, ?_, hretD, ?_, ?_, ?_⟩
    · rw [hgetC]
      congr 1
      cases entry with
      | mk kd fs =>
        dsimp only at hk1 hfunEq
        rw [hsymEq, hk1, hfunEq]
    · rw [hsymEq, ← hfunEq]; exact hlen
    · refine ⟨fun s hs => ?_, ?_⟩
      · rw [hsymEq, ← hfunEq] at hs
        rcases hargMem s hs with ⟨sid, hsidA, rfl⟩
        have hsidD : sid < d.nSorts := by omega
        have hEqS : allSorts[sid] = d.sortOf sid := by
          rw [d.sortOf_eq_getElem hsidD]; simp [hresEq]
        rw [hEqS]; exact (hScopeOfSid sid hsidD).1
      · rw [hretD]; exact (hScopeOfSid _ hretAll).1
    · intro s hs
      rw [hsymEq, ← hfunEq] at hs
      rcases hargMem s hs with ⟨sid, hsidA, rfl⟩
      have hsidD : sid < d.nSorts := by omega
      have hEqS : allSorts[sid] = d.sortOf sid := by
        rw [d.sortOf_eq_getElem hsidD]; simp [hresEq]
      rw [hEqS]; exact (hScopeOfSid sid hsidD).2
    · rw [hretD]; exact (hScopeOfSid _ hretAll).2

/-- Every well-formed `DagView` induces a well-formed `SmtLib2.Sig` (`d.sig.wf`). -/
public theorem DagView.sig_wf_of_wf {d : DagView} (hwf : d.Wf) : d.sig.wf := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  intro f hf
  rcases List.getElem_of_mem hf with ⟨k, hk, rfl⟩
  have hkSyms : k < d.nSyms := by rw [← d.sig_funs_length]; exact hk
  have hget : d.sig.funs[k] = d.symFunSig k := by
    simpa using d.sig_funs_get_eq_symFunSig hkSyms
  rw [hget]
  rcases d.allSyms_spec hvt hkSyms with ⟨_, _, _, _, _, _, _, hfwf, hargsIn, hretIn⟩
  exact ⟨hfwf, hargsIn, hretIn⟩

/-- Per-node inversion on `validateTables?`: exposes the exact `validateNodeRec?` witness
for every node `nid < d.nNodes`, together with `info.sort = d.nodeSort nid` and
`info.natLit? = d.natLitAt? nid`. -/
public theorem DagView.allNodes_node_spec {d : DagView} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (h : d.validateTables? = some (allSorts, allSyms, allNodes))
    {nid : Nat} (hnid : nid < d.nNodes) :
    ∃ (r : NodeRec) (info : ValidNodeInfo),
      d.nodeRec? nid = some r ∧
      allNodes[nid]? = some info ∧
      info.sort = d.nodeSort nid ∧
      info.natLit? = d.natLitAt? nid ∧
      (∃ pref : Array ValidNodeInfo,
        pref.size = nid ∧
        ArrayPrefix pref allNodes ∧
        (if nid < d.prob.nodes.size then
          ∃ pSorts pSyms,
            pSorts = d.prob.resolvedSorts ∧
            ArrayPrefix pSyms allSyms ∧
            pSyms.size = d.prob.syms.size ∧
            validateNodeRec? d.prob.pool d.prob.lits pSorts pSyms pref r = some info
        else
          validateNodeRec? d.cert.poolX d.cert.litsX allSorts allSyms pref r = some info)) := by
  rcases d.validateTables?_inv h with
    ⟨_, pSorts, pSyms, pNodes, hvp, _, _, hnC, hresEq, hszS, _, hszN, _, hpfxSy, hpfxN⟩
  rcases validateProbTables?_inv hvp with
    ⟨_, _, hpSortsEq, hpSortsSz, hpSymsSz, hpNodesSz, _, _, hnP, _, _⟩
  by_cases hp : nid < d.prob.nodes.size
  · have hstep := (validateNodeTable?_inv d.prob.pool d.prob.lits pSorts pSyms
      d.prob.nodes.toList #[] pNodes hnP).2.2 nid (by simpa using hp)
    rcases hstep with ⟨pref, info, hpsz, hppfx, hgetP, hrec⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hrec
    have hgetAll : allNodes[nid]? = some info := by
      have h1 := hpfxN.2 nid (by omega)
      have h2 : pNodes[nid]'(by omega) = info :=
        Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
      rwa [h2] at h1
    rcases validateNodeRec?_inv hrec with ⟨hsortLt, _, hsortEq, hnatEq, _, _, _⟩
    have hsortLtP : d.prob.nodes[nid].sortId.toNat < d.prob.sorts.size := by omega
    have hsortAll : pSorts[d.prob.nodes[nid].sortId.toNat] = d.nodeSort nid := by
      rw [d.nodeSort_prob_of_sortId_lt hp hsortLtP]
      unfold Prob.nodeSort Prob.sortOf
      rw [Array.getElem?_eq_getElem hp]
      dsimp only
      rw [← hpSortsEq, Array.getElem?_eq_getElem hsortLt]
      rfl
    have hnatAll : info.natLit? = d.natLitAt? nid := by
      rw [hnatEq hsortLt]
      unfold DagView.natLitAt?
      rw [d.nodeRec?_prob hp, d.litsForNode_prob hp]
      dsimp only [bind, Option.bind]
      have hds : d.sortOf d.prob.nodes[nid].sortId.toNat =
          pSorts[d.prob.nodes[nid].sortId.toNat] := by
        rw [d.sortOf_prob hsortLtP]
        unfold Prob.sortOf
        rw [← hpSortsEq, Array.getElem?_eq_getElem hsortLt]
        rfl
      rw [hds]
      cases (d.prob.nodes[nid].ar != .literal || d.prob.nodes[nid].op != NodeOp.intPos.toUInt16)
      · cases (pSorts[d.prob.nodes[nid].sortId.toNat] != .int ||
            decide (d.prob.nodes[nid].a0.toNat + d.prob.nodes[nid].a1.toNat > d.prob.lits.size))
        · cases extractLitLimbs? d.prob.lits d.prob.nodes[nid].a0.toNat
              d.prob.nodes[nid].a1.toNat <;> rfl
        · rfl
      · rfl
    refine ⟨d.prob.nodes[nid], info, d.nodeRec?_prob hp, hgetAll,
      by rw [hsortEq hsortLt, hsortAll], hnatAll, pref, hpsz, arrayPrefix_trans hppfx hpfxN, ?_⟩
    rw [ite_eq_left hp]
    exact ⟨pSorts, pSyms, hpSortsEq, hpfxSy, hpSymsSz, hrec⟩
  · have hge : d.prob.nodes.size ≤ nid := Nat.le_of_not_lt hp
    have hk : nid - d.prob.nodes.size < d.cert.nodesX.size := by unfold nNodes at hnid; omega
    have hstep := (validateNodeTable?_inv d.cert.poolX d.cert.litsX allSorts allSyms
      d.cert.nodesX.toList pNodes allNodes hnC).2.2 (nid - d.prob.nodes.size) (by simpa using hk)
    rcases hstep with ⟨pref, info, hpsz, hppfx, hgetC, hrec⟩
    simp only [Array.getElem_toList] at hrec
    have hidxEq : pNodes.size + (nid - d.prob.nodes.size) = nid := by omega
    rw [hidxEq] at hgetC
    rcases validateNodeRec?_inv hrec with ⟨hsortLt, _, hsortEq, hnatEq, _, _, _⟩
    have hsortLtN : d.cert.nodesX[nid - d.prob.nodes.size].sortId.toNat < d.nSorts := by omega
    have hsortD :
        allSorts[d.cert.nodesX[nid - d.prob.nodes.size].sortId.toNat] = d.nodeSort nid := by
      unfold DagView.nodeSort
      rw [d.nodeRec?_cert hge hnid]
      dsimp only
      rw [d.sortOf_eq_getElem hsortLtN]
      simp [hresEq]
    have hnatD : info.natLit? = d.natLitAt? nid := by
      rw [hnatEq hsortLt]
      unfold DagView.natLitAt?
      rw [d.nodeRec?_cert hge hnid, d.litsForNode_cert hge]
      dsimp only [bind, Option.bind]
      have hds : d.sortOf d.cert.nodesX[nid - d.prob.nodes.size].sortId.toNat =
          allSorts[d.cert.nodesX[nid - d.prob.nodes.size].sortId.toNat] := by
        rw [d.sortOf_eq_getElem hsortLtN]; simp [hresEq]
      rw [hds]
      cases (d.cert.nodesX[nid - d.prob.nodes.size].ar != .literal ||
          d.cert.nodesX[nid - d.prob.nodes.size].op != NodeOp.intPos.toUInt16)
      · cases (allSorts[d.cert.nodesX[nid - d.prob.nodes.size].sortId.toNat] != .int ||
            decide (d.cert.nodesX[nid - d.prob.nodes.size].a0.toNat +
              d.cert.nodesX[nid - d.prob.nodes.size].a1.toNat > d.cert.litsX.size))
        · cases extractLitLimbs? d.cert.litsX
              d.cert.nodesX[nid - d.prob.nodes.size].a0.toNat
              d.cert.nodesX[nid - d.prob.nodes.size].a1.toNat <;> rfl
        · rfl
      · rfl
    refine ⟨d.cert.nodesX[nid - d.prob.nodes.size], info, d.nodeRec?_cert hge hnid, hgetC,
      by rw [hsortEq hsortLt, hsortD], hnatD, pref, by omega, hppfx, ?_⟩
    rw [ite_eq_right hp]
    exact hrec

/-- `PROB` closure theorem: under `d.prob.Wf` alone, every `PROB` node references only `PROB`
sorts and `PROB` symbols, so `d.nodeSort`, `d.natLitAt?`, and `d.varBinderAt?` agree identically
with `d.prob.nodeSort`, `d.prob.natLitAt?`, and `d.prob.varBinderAt?`. -/
public theorem DagView.prob_closure_of_probWf {d : DagView} (hpwf : d.prob.Wf)
    {nid : Nat} (hn : nid < d.prob.nodes.size) :
    d.prob.nodes[nid].sortId.toNat < d.prob.sorts.size ∧
    (d.prob.nodes[nid].ar = .symRef → d.prob.nodes[nid].a0.toNat < d.prob.syms.size) ∧
    (d.prob.nodes[nid].ar = .symApp →
      d.prob.nodes[nid].a0.toNat < d.prob.pool.size ∧
      ∀ ho : d.prob.nodes[nid].a0.toNat < d.prob.pool.size,
        d.prob.pool[d.prob.nodes[nid].a0.toNat].toNat < d.prob.syms.size) ∧
    d.nodeSort nid = d.prob.nodeSort nid ∧
    d.natLitAt? nid = d.prob.natLitAt? nid ∧
    d.varBinderAt? nid = d.prob.varBinderAt? nid := by
  unfold Prob.Wf Prob.checkWf at hpwf
  cases hvp : validateProbTables? d.prob with
  | none => rw [hvp] at hpwf; cases hpwf
  | some pt =>
    rcases pt with ⟨pSorts, pSyms, pNodes⟩
    rcases validateProbTables?_inv hvp with
      ⟨_, _, _, hpSortsSz, hpSymsSz, _, _, _, hnP, _, _⟩
    have hstep := (validateNodeTable?_inv d.prob.pool d.prob.lits pSorts pSyms
      d.prob.nodes.toList #[] pNodes hnP).2.2 nid (by simpa using hn)
    rcases hstep with ⟨pref, info, _, _, _, hrec⟩
    simp only [Array.getElem_toList] at hrec
    rcases validateNodeRec?_inv hrec with ⟨hsortLt, _, _, _, hsymRef, hsymApp, _⟩
    have hsortP : d.prob.nodes[nid].sortId.toNat < d.prob.sorts.size := by omega
    have hsrP : d.prob.nodes[nid].ar = .symRef → d.prob.nodes[nid].a0.toNat < d.prob.syms.size :=
      fun har => by have := hsymRef har; omega
    have hsaP : d.prob.nodes[nid].ar = .symApp →
        d.prob.nodes[nid].a0.toNat < d.prob.pool.size ∧
        ∀ ho : d.prob.nodes[nid].a0.toNat < d.prob.pool.size,
          d.prob.pool[d.prob.nodes[nid].a0.toNat].toNat < d.prob.syms.size := by
      intro har
      rcases hsymApp har with ⟨ho, hsy⟩
      exact ⟨ho, fun ho' => by have := hsy ho'; omega⟩
    exact ⟨hsortP, hsrP, hsaP,
      d.nodeSort_prob_of_sortId_lt hn hsortP,
      d.natLitAt?_prob_of_sortId_lt hn hsortP,
      d.varBinderAt?_prob_of_bounds hn hsortP hsrP⟩

/-- Every `PROB.ASSERT` id in a well-formed DAG is an in-bounds `Bool`-sorted `PROB` node. -/
public theorem DagView.asserts_bool_of_wf {d : DagView} (hwf : d.Wf)
    {tid : TermId} (htid : tid ∈ d.prob.asserts.toList) :
    tid.toNat < d.prob.nodes.size ∧ tid.toNat < d.nNodes ∧ d.nodeSort tid.toNat = .bool := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases d.validateTables?_inv hvt with
    ⟨_, pSorts, pSyms, pNodes, hvp, _, _, _, _, _, _, _, _, _, hpfxN⟩
  rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, hpNodesSz, _, _, _, hass, _⟩
  rcases allBoolNodeIdsB_spec hass tid htid with ⟨hltP, hboolP⟩
  have hltProb : tid.toNat < d.prob.nodes.size := by omega
  have hltAll : tid.toNat < d.nNodes := by unfold nNodes; omega
  rcases d.allNodes_node_spec hvt hltAll with ⟨_, info, _, hgetAll, hsortEq, _, _⟩
  have hget := hpfxN.2 tid.toNat hltP
  have hinfoEq : info = pNodes[tid.toNat] := Option.some.inj (hgetAll.symm.trans hget)
  refine ⟨hltProb, hltAll, ?_⟩
  rw [← hsortEq, hinfoEq, hboolP]

/-- Every `PROB.LEMMA` id in a well-formed DAG is an in-bounds `Bool`-sorted `PROB` node. -/
public theorem DagView.lemmas_bool_of_wf {d : DagView} (hwf : d.Wf)
    {tid : TermId} (htid : tid ∈ d.prob.lemmas.toList) :
    tid.toNat < d.prob.nodes.size ∧ tid.toNat < d.nNodes ∧ d.nodeSort tid.toNat = .bool := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, _⟩
  rcases d.validateTables?_inv hvt with
    ⟨_, pSorts, pSyms, pNodes, hvp, _, _, _, _, _, _, _, _, _, hpfxN⟩
  rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, hpNodesSz, _, _, _, _, hlem⟩
  rcases allBoolNodeIdsB_spec hlem tid htid with ⟨hltP, hboolP⟩
  have hltProb : tid.toNat < d.prob.nodes.size := by omega
  have hltAll : tid.toNat < d.nNodes := by unfold nNodes; omega
  rcases d.allNodes_node_spec hvt hltAll with ⟨_, info, _, hgetAll, hsortEq, _, _⟩
  have hget := hpfxN.2 tid.toNat hltP
  have hinfoEq : info = pNodes[tid.toNat] := Option.some.inj (hgetAll.symm.trans hget)
  refine ⟨hltProb, hltAll, ?_⟩
  rw [← hsortEq, hinfoEq, hboolP]

/-- Every `CERT.STEP` conclusion in a well-formed DAG is an in-bounds `Bool`-sorted node. -/
public theorem DagView.step_concl_bool_of_wf {d : DagView} (hwf : d.Wf)
    {s : StepRec} (hs : s ∈ d.cert.steps.toList) :
    s.header.concl.toNat < d.nNodes ∧ d.nodeSort s.header.concl.toNat = .bool := by
  rcases d.wf_iff_validateTables.mp hwf with ⟨allSorts, allSyms, allNodes, hvt, hsteps⟩
  rcases d.validateTables?_inv hvt with ⟨_, _, _, _, _, _, _, _, _, _, _, hszN, _⟩
  rcases validateCertStepsLoop_concl_bool d.prob d.cert allNodes
      d.cert.steps.toList 0 #[] [] hsteps s hs with ⟨_, _, _, hlt, hbool⟩
  have hltN : s.header.concl.toNat < d.nNodes := by omega
  rcases d.allNodes_node_spec hvt hltN with ⟨_, info, _, hgetAll, hsortEq, _, _⟩
  have hinfoEq : info = allNodes[s.header.concl.toNat] :=
    Option.some.inj (hgetAll.symm.trans (Array.getElem?_eq_getElem hlt))
  exact ⟨hltN, by rw [← hsortEq, hinfoEq, hbool]⟩

private theorem nodeRec?_mem {d : DagView} {nid : Nat} {r : NodeRec}
    (hr : d.nodeRec? nid = some r) :
    r ∈ d.prob.nodes.toList ∨ r ∈ d.cert.nodesX.toList := by
  unfold DagView.nodeRec? at hr
  by_cases h1 : nid < d.prob.nodes.size
  · rw [dite_eq_left h1] at hr; cases hr; exact Or.inl (Array.getElem_mem_toList h1)
  · rw [dite_eq_right h1] at hr
    rcases dite_none_elim hr with ⟨h2, hr⟩
    cases hr; exact Or.inr (Array.getElem_mem_toList h2)

/-- Under `d.StrictBinders`, every `.varSym` `.symRef` node has `sym.retSort = r.sortId`. -/
public theorem DagView.strictBinders_node {d : DagView} (hsb : d.StrictBinders)
    {nid : Nat} {r : NodeRec} (hr : d.nodeRec? nid = some r)
    (har : r.ar = .symRef) {sym : SymRec} (hsym : d.symRec? r.a0.toNat = some sym)
    (hvk : sym.kind = .varSym) :
    sym.retSort = r.sortId := by
  unfold StrictBinders strictBindersB at hsb
  simp only [Bool.and_eq_true, List.all_eq_true] at hsb
  have hmem : strictVarRefB d r = true := by
    rcases nodeRec?_mem hr with h1 | h2
    · exact hsb.1 _ h1
    · exact hsb.2 _ h2
  unfold strictVarRefB at hmem
  have harB : (r.ar == .symRef) = true := (arityCode_beq_iff _ _).mpr har
  have hvkB : (sym.kind == .varSym) = true := (symKind_beq_iff _ _).mpr hvk
  rw [ite_eq_left harB, hsym] at hmem
  dsimp only at hmem
  rw [ite_eq_left hvkB] at hmem
  exact beq_iff_eq.mp hmem

/-- Under `d.QuantifierFree`, no node in `d` has a binder opcode. -/
public theorem DagView.quantifierFree_nodeOp {d : DagView} (hqf : d.QuantifierFree)
    {nid : Nat} {op : NodeOp} (hop : d.nodeOp? nid = some op) :
    isBinderNodeOp op = false := by
  unfold QuantifierFree isQuantifierFreeB at hqf
  simp only [Bool.and_eq_true, List.all_eq_true] at hqf
  unfold nodeOp? at hop
  dsimp only [bind, Option.bind] at hop
  cases hr : d.nodeRec? nid with
  | none => rw [hr] at hop; cases hop
  | some r =>
    rw [hr] at hop; dsimp only at hop
    have hnb : isNonBinderRecB r = true := by
      rcases nodeRec?_mem hr with h1 | h2
      · exact hqf.1 _ h1
      · exact hqf.2 _ h2
    unfold isNonBinderRecB at hnb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnb
    have hopEq : op.toUInt16 = r.op := toUInt16_of_nodeOpOfUInt16? hop
    cases op with
    | forallOp => exact (hnb.1.1 hopEq.symm).elim
    | existsOp => exact (hnb.1.2 hopEq.symm).elim
    | lambdaOp => exact (hnb.2 hopEq.symm).elim
    | _ => rfl

/-- `DagView.FullWf` is definitionally equivalent to `DagView.FullWfMode .qfBasic`. -/
public theorem DagView.fullWf_iff_fullWfMode_qfBasic (d : DagView) :
    d.FullWf ↔ d.FullWfMode .qfBasic :=
  Iff.rfl

end LeanQbe.T.Examples.Cpc.Dag
