/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Shared Pure-Lean AIG, `RevAig`, & `RadixTree` Structural Hashing Core (`CircuitLib.AigStrash`)

Consolidates pure-Lean smart-AND gate simplification (`0`/`1`/idempotence/contradiction/canonical
`l ≤ r` literal ordering), hint-guided and deterministic `Bitblast.Ref.Aig` strashing, bounded
`BlastAigWf` checked gate constructors (`mkAndChecked` .. `mkIteChecked`), `O(log N)`
`RadixTree`-backed `treeMkAnd`, and `O(1)`-cons `RevAig` gate constructors into one shared `<= std3`
module (`0` C0/WP/Proof/Solver imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.CircuitLib.AigStrash

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq.AigGrind
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind

/-! ## 1. Canonical Smart-AND Simplification Algebra & Hint/Table Strashing -/

/-- Maximum supported AIGER `M` (`< 2^26 - 1` so `M + 1 < 0x04000000` and `2*M+1 < 2^32`). -/
@[expose] public def aigerMaxM : Nat := 0x03FFFFFE

/-- Outcome of pure smart-AND literal simplification + canonical `(l ≤ r)` operand ordering. -/
public inductive SmartAndRes where
  | constLit (out : UInt32)
  | gate (l r : UInt32)
  deriving DecidableEq, Repr

/-- Pure smart-AND simplifier shared across `Aig`, `RevAig`, and `RadixTree` strashers:
handles `0`-annihilation, `1`-identity, idempotence, complement contradiction, and canonical
`l ≤ r` literal ordering. -/
@[expose] public def smartAndClassify (lhs rhs : UInt32) : SmartAndRes :=
  if lhs == 0 || rhs == 0 then .constLit 0
  else if lhs == 1 then .constLit rhs
  else if rhs == 1 then .constLit lhs
  else if lhs == rhs then .constLit lhs
  else if lhs == (rhs ^^^ 1) then .constLit 0
  else if lhs > rhs then .gate rhs lhs
  else .gate lhs rhs

/-- Master algebraic soundness, node-bound, and sorted-operand theorem for `smartAndClassify`. -/
public theorem smartAndClassify_spec (g : Aig) (lhs rhs : UInt32) :
    match smartAndClassify lhs rhs with
    | .constLit out =>
      ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
        (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
        (out >>> 1).toNat < g.A + 1 + g.nodes.size) ∧
      (∀ ρ, g.evalLit ρ out = (g.evalLit ρ lhs && g.evalLit ρ rhs))
    | .gate l r =>
      l.toNat ≤ r.toNat ∧
      ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
        (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
        (l >>> 1).toNat < g.A + 1 + g.nodes.size ∧
        (r >>> 1).toNat < g.A + 1 + g.nodes.size) ∧
      (∀ ρ, (g.evalLit ρ l && g.evalLit ρ r) = (g.evalLit ρ lhs && g.evalLit ρ rhs)) := by
  unfold smartAndClassify
  cases h0 : (lhs == 0 || rhs == 0)
  · cases h1l : (lhs == 1)
    · cases h1r : (rhs == 1)
      · cases heq : (lhs == rhs)
        · cases hcomp : (lhs == (rhs ^^^ 1))
          · by_cases hgt : lhs > rhs
            · rw [ite_eq_left hgt]
              exact ⟨Nat.le_of_lt hgt, fun hl hr => ⟨hr, hl⟩, fun _ => Bool.and_comm _ _⟩
            · rw [ite_eq_right hgt]
              have hnot : ¬ rhs.toNat < lhs.toNat := hgt
              exact ⟨by omega, fun hl hr => ⟨hl, hr⟩, fun _ => rfl⟩
          · refine ⟨fun _ _ => Nat.zero_lt_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _)),
              fun ρ => ?_⟩
            rw [beq_iff_eq.mp hcomp, Aig.evalLit_zero, Aig.evalLit_xor_one]
            cases g.evalLit ρ rhs <;> rfl
        · exact ⟨fun hl _ => hl, fun ρ => by rw [beq_iff_eq.mp heq, Bool.and_self]⟩
      · exact ⟨fun hl _ => hl, fun ρ => by rw [beq_iff_eq.mp h1r, Aig.evalLit_one, Bool.and_true]⟩
    · exact ⟨fun _ hr => hr, fun ρ => by rw [beq_iff_eq.mp h1l, Aig.evalLit_one, Bool.true_and]⟩
  · refine ⟨fun _ _ => Nat.zero_lt_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _)), fun ρ => ?_⟩
    rw [Aig.evalLit_zero]
    rcases Bool.or_eq_true _ _ |>.mp h0 with h1 | h2
    · rw [beq_iff_eq.mp h1, Aig.evalLit_zero]; rfl
    · rw [beq_iff_eq.mp h2, Aig.evalLit_zero, Bool.and_false]

/-- Check whether `hint` is an existing AND gate in `g` with canonical operands `(l, r)`. -/
@[expose] public def checkStrashHint (g : Aig) (l r : UInt32) (hint : Nat) : Bool :=
  if h : g.A < hint ∧ hint - (g.A + 1) < g.nodes.size then
    let gate := g.nodes[hint - (g.A + 1)]'h.2
    gate.1 == l && gate.2 == r
  else
    false

/-- Pure constant-folding / strash AND constructor matching `cec_mk_and` in C0. -/
@[expose] public def aigMkAnd (g : Aig) (lhs rhs : UInt32)
    (hint : Option Nat := none) : Aig × UInt32 :=
  if lhs == 0 || rhs == 0 then (g, 0)
  else if lhs == 1 then (g, rhs)
  else if rhs == 1 then (g, lhs)
  else if lhs == rhs then (g, lhs)
  else if lhs == (rhs ^^^ 1) then (g, 0)
  else
    let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
    match hint with
    | some idx =>
      if checkStrashHint g l r idx then (g, UInt32.ofNat (2 * idx))
      else g.pushNode l r
    | none => g.pushNode l r

/-- Pure AIG XOR built from `aigMkAnd` (without strash hints). -/
@[expose] public def aigXor (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nab) := aigMkAnd g a b
  let (g2, naNb) := aigMkAnd g1 (a ^^^ 1) (b ^^^ 1)
  aigMkAnd g2 (nab ^^^ 1) (naNb ^^^ 1)

/-- Pure AIG OR built from `aigMkAnd` (without strash hints). -/
@[expose] public def aigOr (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nand) := aigMkAnd g (a ^^^ 1) (b ^^^ 1)
  (g1, nand ^^^ 1)

/-- Find an existing gate `(l, r)` in `g` to match C0 hash-table strash lookup deterministically. -/
@[expose] public def findStrashGate (g : Aig) (l r : UInt32) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | rem + 1, i =>
      if h : i < g.nodes.size then
        let gate := g.nodes[i]'h
        if gate.1 == l && gate.2 == r then some (g.A + 1 + i)
        else go rem (i + 1)
      else
        none
  go g.nodes.size 0

/-- Deterministic strash AND constructor using `findStrashGate` as hint. -/
@[expose] public def aigMkAndStrash (g : Aig) (lhs rhs : UInt32) : Aig × UInt32 :=
  let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
  aigMkAnd g lhs rhs (findStrashGate g l r)

/-- Deterministic strash XOR built from `aigMkAndStrash`. -/
@[expose] public def aigXorStrash (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nab) := aigMkAndStrash g a b
  let (g2, naNb) := aigMkAndStrash g1 (a ^^^ 1) (b ^^^ 1)
  aigMkAndStrash g2 (nab ^^^ 1) (naNb ^^^ 1)

/-- Deterministic strash OR built from `aigMkAndStrash`. -/
@[expose] public def aigOrStrash (g : Aig) (a b : UInt32) : Aig × UInt32 :=
  let (g1, nand) := aigMkAndStrash g (a ^^^ 1) (b ^^^ 1)
  (g1, nand ^^^ 1)

/-- Map an original literal `l` through working-AIG substitution table `subst : Array UInt32`. -/
@[expose] public def substLit (subst : Array UInt32) (l : UInt32) : UInt32 :=
  (subst.getD (l >>> 1).toNat 0) ^^^ (l &&& 1)

/-! ## 2. Soundness Lemmas for `aigMkAnd`, `aigOr`, `aigXor`, & `substLit` -/

private theorem aigMkAnd_eq_classify (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    aigMkAnd g lhs rhs hint =
      match smartAndClassify lhs rhs with
      | .constLit out => (g, out)
      | .gate l r =>
        match hint with
        | some idx =>
          if checkStrashHint g l r idx then (g, UInt32.ofNat (2 * idx))
          else g.pushNode l r
        | none => g.pushNode l r := by
  unfold aigMkAnd smartAndClassify
  cases (lhs == 0 || rhs == 0) <;> try rfl
  cases (lhs == 1) <;> try rfl
  cases (rhs == 1) <;> try rfl
  cases (lhs == rhs) <;> try rfl
  cases (lhs == (rhs ^^^ 1)) <;> try rfl
  by_cases hgt : lhs > rhs
  · rw [ite_eq_left hgt, ite_eq_left hgt]; rfl
  · rw [ite_eq_right hgt, ite_eq_right hgt]; rfl

private theorem aigMkAnd_push_case (g : Aig) (l r : UInt32) (hint : Option Nat) :
    let res : Aig × UInt32 :=
      match hint with
      | some idx =>
        if checkStrashHint g l r idx then (g, UInt32.ofNat (2 * idx))
        else g.pushNode l r
      | none => g.pushNode l r
    g ≤ res.1 ∧
    (g.Wf → (l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    ((l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ l && g.evalLit ρ r)) := by
  have hpush :
      g ≤ (g.pushNode l r).1 ∧
      (g.Wf → (l >>> 1).toNat < g.A + 1 + g.nodes.size →
        (r >>> 1).toNat < g.A + 1 + g.nodes.size → (g.pushNode l r).1.Wf) ∧
      (g.pushNode l r).1.nodes.size ≤ g.nodes.size + 1 ∧
      ((l >>> 1).toNat < g.A + 1 + g.nodes.size →
        (r >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        ((g.pushNode l r).2 >>> 1).toNat <
          (g.pushNode l r).1.A + 1 + (g.pushNode l r).1.nodes.size) ∧
      (g.Wf → ∀ ρ : Nat → Bool,
        (l >>> 1).toNat < g.A + 1 + g.nodes.size →
        (r >>> 1).toNat < g.A + 1 + g.nodes.size →
        2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
        (g.pushNode l r).1.evalLit ρ (g.pushNode l r).2 = (g.evalLit ρ l && g.evalLit ρ r)) :=
    ⟨Aig.pushNode_extends g l r,
     fun hw hl hr => Aig.pushNode_wf hw hl hr,
     by rw [aig_pushNode_nodes_size]; exact Nat.le_refl _,
     fun _ _ hb => by
       rw [aig_pushNode_out_lsr1 g l r hb, aig_pushNode_A, aig_pushNode_nodes_size]
       exact Nat.lt_succ_self _,
     fun hw ρ hl hr hb => Aig.pushNode_evalLit hw ρ hl hr hb⟩
  cases hint with
  | none => exact hpush
  | some idx =>
    dsimp only
    cases hchk : checkStrashHint g l r idx
    · exact hpush
    · rw [ite_eq_left rfl]
      unfold checkStrashHint at hchk
      by_cases hlt : g.A < idx ∧ idx - (g.A + 1) < g.nodes.size
      · rw [dite_eq_left hlt] at hchk
        obtain ⟨hl_eq, hr_eq⟩ := Bool.and_eq_true _ _ |>.mp hchk
        refine ⟨Aig.extends_rfl g, fun hw _ _ => hw, Nat.le_succ _,
          fun _ _ hbd => ?_, fun hw ρ _ _ hbd => ?_⟩
        · have hidx : idx < g.A + 1 + g.nodes.size := by omega
          rw [u32_ofNat_two_mul_lsr1 idx (by omega)]; exact hidx
        · have hidx : idx < g.A + 1 + g.nodes.size := by omega
          rw [evalNode_ofNat2_eq g ρ idx (by omega),
            show idx = g.A + 1 + (idx - (g.A + 1)) by omega,
            Aig.evalNode_gate hw ρ hlt.2, beq_iff_eq.mp hl_eq, beq_iff_eq.mp hr_eq]
      · rw [dite_eq_right hlt] at hchk; cases hchk

public section

theorem substLit_lsr1 (subst : Array UInt32) (l : UInt32) :
    (substLit subst l >>> 1).toNat = ((subst.getD (l >>> 1).toNat 0) >>> 1).toNat := by
  unfold substLit; rw [u32_xor_and1_lsr1]

theorem aigMkAnd_props (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    let res := aigMkAnd g lhs rhs hint
    g ≤ res.1 ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (g.Wf → (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs)) := by
  dsimp only
  rw [aigMkAnd_eq_classify]
  have hspec := smartAndClassify_spec g lhs rhs
  cases hcl : smartAndClassify lhs rhs with
  | constLit out =>
    rw [hcl] at hspec
    exact ⟨Aig.extends_rfl g, Nat.le_succ _, fun hw _ _ => hw,
      fun hl hr _ => hspec.1 hl hr, fun _ ρ _ _ _ => hspec.2 ρ⟩
  | gate l r =>
    rw [hcl] at hspec
    have hp := aigMkAnd_push_case g l r hint
    dsimp only at hp
    exact ⟨hp.1, hp.2.2.1,
      fun hw hl hr => hp.2.1 hw (hspec.2.1 hl hr).1 (hspec.2.1 hl hr).2,
      fun hl hr hbd => hp.2.2.2.1 (hspec.2.1 hl hr).1 (hspec.2.1 hl hr).2 hbd,
      fun hw ρ hl hr hbd =>
        (hp.2.2.2.2 hw ρ (hspec.2.1 hl hr).1 (hspec.2.1 hl hr).2 hbd).trans (hspec.2.2 ρ)⟩

theorem aigMkAnd_sorted {g : Aig}
    (hsorted : ∀ i (hi : i < g.nodes.size), g.nodes[i].1.toNat ≤ g.nodes[i].2.toNat)
    (lhs rhs : UInt32) (hint : Option Nat) :
    ∀ i (hi : i < (aigMkAnd g lhs rhs hint).1.nodes.size),
      (aigMkAnd g lhs rhs hint).1.nodes[i].1.toNat ≤
        (aigMkAnd g lhs rhs hint).1.nodes[i].2.toNat := by
  rw [aigMkAnd_eq_classify]
  have hspec := smartAndClassify_spec g lhs rhs
  cases hcl : smartAndClassify lhs rhs with
  | constLit _ => exact hsorted
  | gate l r =>
    rw [hcl] at hspec
    have hpush : ∀ i (hi : i < (g.pushNode l r).1.nodes.size),
        (g.pushNode l r).1.nodes[i].1.toNat ≤ (g.pushNode l r).1.nodes[i].2.toNat := by
      intro i hi
      simp only [Aig.pushNode, Array.size_push] at hi
      by_cases hlt : i < g.nodes.size
      · simp only [Aig.pushNode, Array.getElem_push_lt hlt]; exact hsorted i hlt
      · obtain rfl : i = g.nodes.size := by omega
        simp only [Aig.pushNode, Array.getElem_push_eq]; exact hspec.1
    cases hint with
    | none => exact hpush
    | some idx =>
      dsimp only
      by_cases hchk : checkStrashHint g l r idx = true
      · simp only [hchk, ↓reduceIte]; exact hsorted
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte]; exact hpush

theorem aigMkAnd_extends (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    g ≤ (aigMkAnd g lhs rhs hint).1 := (aigMkAnd_props g lhs rhs hint).1

theorem aigMkAnd_A (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    (aigMkAnd g lhs rhs hint).1.A = g.A := ((aigMkAnd_extends g lhs rhs hint).1).symm

theorem aigMkAnd_size_le (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    (aigMkAnd g lhs rhs hint).1.nodes.size ≤ g.nodes.size + 1 :=
  (aigMkAnd_props g lhs rhs hint).2.1

theorem aigMkAnd_wf {g : Aig} (hwf : g.Wf) {lhs rhs : UInt32} (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (aigMkAnd g lhs rhs hint).1.Wf :=
  (aigMkAnd_props g lhs rhs hint).2.2.1 hwf hl hr

theorem aigMkAnd_bound {g : Aig} {lhs rhs : UInt32} (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    ((aigMkAnd g lhs rhs hint).2 >>> 1).toNat <
      (aigMkAnd g lhs rhs hint).1.A + 1 + (aigMkAnd g lhs rhs hint).1.nodes.size :=
  (aigMkAnd_props g lhs rhs hint).2.2.2.1 hl hr hbound

theorem aigMkAnd_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {lhs rhs : UInt32}
    (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    (aigMkAnd g lhs rhs hint).1.evalLit ρ (aigMkAnd g lhs rhs hint).2 =
      (g.evalLit ρ lhs && g.evalLit ρ rhs) :=
  (aigMkAnd_props g lhs rhs hint).2.2.2.2 hwf ρ hl hr hbound

theorem aigMkAndStrash_props (g : Aig) (lhs rhs : UInt32) :
    let res := aigMkAndStrash g lhs rhs
    g ≤ res.1 ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (g.Wf → (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs)) :=
  aigMkAnd_props g lhs rhs _

end

attribute [scoped grind =]
  substLit_lsr1
  aigMkAnd_A
  aigMkAnd_evalLit

attribute [scoped grind .]
  aigMkAnd_extends
  aigMkAnd_size_le
  aigMkAnd_wf
  aigMkAnd_bound

scoped grind_pattern aigMkAnd_extends => aigMkAnd g lhs rhs hint
scoped grind_pattern aigMkAnd_size_le => aigMkAnd g lhs rhs hint
scoped grind_pattern aigMkAnd_wf => aigMkAnd g lhs rhs hint
scoped grind_pattern aigMkAnd_bound => aigMkAnd g lhs rhs hint

open scoped LeanQbe.T.Examples.CircuitLib.AigStrash

public section

theorem aigXor_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigXor g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) := by
  dsimp only [aigXor]; aig_step_grind

theorem aigXorStrash_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigXorStrash g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) := by
  dsimp only [aigXorStrash, aigMkAndStrash]; aig_step_grind

theorem aigOr_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigOr g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) := by
  unfold aigOr; dsimp only; aig_step_grind

theorem aigOrStrash_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigOrStrash g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) := by
  unfold aigOrStrash aigMkAndStrash; dsimp only; aig_step_grind

theorem aigOr_extends (g : Aig) (a b : UInt32) : g ≤ (aigOr g a b).1 :=
  aigMkAnd_extends g (a ^^^ 1) (b ^^^ 1) none

theorem aigOr_A (g : Aig) (a b : UInt32) : (aigOr g a b).1.A = g.A :=
  aigMkAnd_A g (a ^^^ 1) (b ^^^ 1) none

theorem aigOr_size_le (g : Aig) (a b : UInt32) : (aigOr g a b).1.nodes.size ≤ g.nodes.size + 1 :=
  aigMkAnd_size_le g (a ^^^ 1) (b ^^^ 1) none

theorem aigOr_wf {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size) : (aigOr g a b).1.Wf :=
  aigMkAnd_wf hwf none (by aig_step_grind) (by aig_step_grind)

theorem aigOr_bound {g : Aig} {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    ((aigOr g a b).2 >>> 1).toNat < (aigOr g a b).1.A + 1 + (aigOr g a b).1.nodes.size := by
  unfold aigOr; dsimp only; aig_step_grind

theorem aigOr_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    (aigOr g a b).1.evalLit ρ (aigOr g a b).2 = (g.evalLit ρ a || g.evalLit ρ b) :=
  (aigOr_ok hwf ρ ha hb hbd).2.2.2.2

theorem aigXor_extends (g : Aig) (a b : UInt32) : g ≤ (aigXor g a b).1 := by
  dsimp only [aigXor]; aig_step_grind

theorem aigXor_A (g : Aig) (a b : UInt32) : (aigXor g a b).1.A = g.A :=
  ((aigXor_extends g a b).1).symm

theorem aigXor_size_le (g : Aig) (a b : UInt32) : (aigXor g a b).1.nodes.size ≤ g.nodes.size + 3 :=
  by dsimp only [aigXor]; aig_step_grind

theorem aigXor_wf {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) : (aigXor g a b).1.Wf :=
  (aigXor_ok hwf (fun _ => false) ha hb hbd).2.1

theorem aigXor_bound {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    ((aigXor g a b).2 >>> 1).toNat < (aigXor g a b).1.A + 1 + (aigXor g a b).1.nodes.size :=
  (aigXor_ok hwf (fun _ => false) ha hb hbd).2.2.2.1

theorem aigXor_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    (aigXor g a b).1.evalLit ρ (aigXor g a b).2 = (g.evalLit ρ a != g.evalLit ρ b) :=
  (aigXor_ok hwf ρ ha hb hbd).2.2.2.2

end

attribute [scoped grind =]
  aigOr_A
  aigOr_evalLit
  aigXor_A
  aigXor_evalLit

attribute [scoped grind .]
  aigOr_extends
  aigOr_size_le
  aigOr_wf
  aigOr_bound
  aigXor_extends
  aigXor_size_le
  aigXor_wf
  aigXor_bound

scoped grind_pattern aigOr_extends => aigOr g a b
scoped grind_pattern aigOr_size_le => aigOr g a b
scoped grind_pattern aigOr_wf => aigOr g a b
scoped grind_pattern aigOr_bound => aigOr g a b
scoped grind_pattern aigXor_extends => aigXor g a b
scoped grind_pattern aigXor_size_le => aigXor g a b
scoped grind_pattern aigXor_wf => aigXor g a b
scoped grind_pattern aigXor_bound => aigXor g a b

open scoped LeanQbe.T.Examples.CircuitLib.AigStrash

/-! ## 3. `BlastAigWf`, `LitWf`, & Checked Smart-Gate Primitives -/

/-- Structural well-formedness for an `Aig` suitable for both `CEC2` and `AigerSeq` emission:
topologically valid, canonical sorted gate operands (`l ≤ r`), and within `aigerMaxM`. -/
public structure BlastAigWf (g : Aig) : Prop where
  wf : g.Wf
  sorted : ∀ i (hi : i < g.nodes.size), g.nodes[i].1.toNat ≤ g.nodes[i].2.toNat
  len_le : g.A + 1 + g.nodes.size ≤ aigerMaxM

/-- Literal node index is strictly within `g`. -/
@[expose, local grind =] public def LitWf (g : Aig) (l : UInt32) : Prop :=
  (l >>> 1).toNat < g.A + 1 + g.nodes.size

/-- Checked canonical AND constructor (`l ≤ r`) enforcing `< aigerMaxM`. -/
@[expose] public def mkAndChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match Nat.blt (g.A + 1 + g.nodes.size) aigerMaxM with
  | true => some (aigMkAnd g a b none)
  | false => none

/-- Checked OR constructor (`!(!a && !b)`). -/
@[expose] public def mkOrChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match mkAndChecked g (a ^^^ 1) (b ^^^ 1) with
  | some (g1, n) => some (g1, n ^^^ 1)
  | none => none

/-- Checked XOR constructor (`!(a && b) && !(!a && !b)`). -/
@[expose] public def mkXorChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match mkAndChecked g a b with
  | none => none
  | some (g1, p1) =>
    match mkAndChecked g1 (a ^^^ 1) (b ^^^ 1) with
    | none => none
    | some (g2, p2) => mkAndChecked g2 (p1 ^^^ 1) (p2 ^^^ 1)

/-- Checked XNOR / BEQ constructor (`!(a ^^ b)`). -/
@[expose] public def mkBeqChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match mkXorChecked g a b with
  | some (g1, x) => some (g1, x ^^^ 1)
  | none => none

/-- Checked 2:1 MUX / ITE constructor (`(c && t) || (!c && f)`). -/
@[expose] public def mkIteChecked (g : Aig) (c t f : UInt32) : Option (Aig × UInt32) :=
  match mkAndChecked g c t with
  | none => none
  | some (g1, p1) =>
    match mkAndChecked g1 (c ^^^ 1) f with
    | none => none
    | some (g2, p2) => mkOrChecked g2 p1 p2

public section

@[scoped grind .] theorem LitWf.zero (g : Aig) : LitWf g 0 := by aig_step_grind

@[scoped grind .] theorem LitWf.one (g : Aig) : LitWf g 1 := by aig_step_grind

@[scoped grind .] theorem LitWf.xor1 {g : Aig} {l : UInt32} (hl : LitWf g l) :
    LitWf g (l ^^^ 1) := by aig_step_grind

@[scoped grind .] theorem LitWf.extend {g g' : Aig} {l : UInt32} (hext : g ≤ g') (hl : LitWf g l) :
    LitWf g' l := by aig_step_grind

theorem mkAndChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkAndChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a && g.evalLit ρ b)) := by
  unfold mkAndChecked at hm
  rcases hltb : Nat.blt (g.A + 1 + g.nodes.size) aigerMaxM with _ | _
  · simp [hltb] at hm
  · simp only [hltb, Option.some.injEq] at hm
    have hlt : g.A + 1 + g.nodes.size < aigerMaxM := Nat.blt_eq.mp hltb
    have h32 : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 := by unfold aigerMaxM at hlt; omega
    have hp := aigMkAnd_props g a b none
    have h1 : g' = (aigMkAnd g a b none).1 := (congrArg Prod.fst hm).symm
    have h2 : out = (aigMkAnd g a b none).2 := (congrArg Prod.snd hm).symm
    subst h1 h2
    have hA_eq : (aigMkAnd g a b none).1.A = g.A := hp.1.1.symm
    have hsz_le := hp.2.1
    exact ⟨hp.1,
      { wf := hp.2.2.1 hg.wf ha hb
        sorted := aigMkAnd_sorted hg.sorted a b none
        len_le := by omega },
      hp.2.2.2.1 ha hb h32,
      fun ρ => hp.2.2.2.2 hg.wf ρ ha hb h32⟩

theorem mkOrChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkOrChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a || g.evalLit ρ b)) := by
  unfold mkOrChecked at hm
  rcases h1 : mkAndChecked g (a ^^^ 1) (b ^^^ 1) with _ | ⟨g1, n⟩; · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
  obtain ⟨hext, hwf1, hn, hev⟩ := mkAndChecked_ok hg ha.xor1 hb.xor1 h1
  exact ⟨hext, hwf1, hn.xor1, fun ρ => by have := hev ρ; aig_step_grind⟩

theorem mkXorChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkXorChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a ^^ g.evalLit ρ b)) := by
  unfold mkXorChecked at hm
  rcases h1 : mkAndChecked g a b with _ | ⟨g1, p1⟩; · simp [h1] at hm
  simp only [h1] at hm
  obtain ⟨he1, hwf1, hp1, hev1⟩ := mkAndChecked_ok hg ha hb h1
  rcases h2 : mkAndChecked g1 (a ^^^ 1) (b ^^^ 1) with _ | ⟨g2, p2⟩; · simp [h2] at hm
  simp only [h2] at hm
  obtain ⟨he2, hwf2, hp2, hev2⟩ :=
    mkAndChecked_ok hwf1 (ha.extend he1).xor1 (hb.extend he1).xor1 h2
  obtain ⟨he3, hwf3, hout, hev3⟩ :=
    mkAndChecked_ok hwf2 (hp1.extend he2).xor1 hp2.xor1 hm
  exact ⟨by aig_step_grind, hwf3, hout, fun ρ => by
    have := hev1 ρ; have := hev2 ρ; have := hev3 ρ; aig_step_grind⟩

theorem mkBeqChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkBeqChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a == g.evalLit ρ b)) := by
  unfold mkBeqChecked at hm
  rcases h1 : mkXorChecked g a b with _ | ⟨g1, x⟩; · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
  obtain ⟨he1, hwf1, hx, hev1⟩ := mkXorChecked_ok hg ha hb h1
  exact ⟨he1, hwf1, hx.xor1, fun ρ => by have := hev1 ρ; aig_step_grind⟩

theorem mkIteChecked_ok {g g' : Aig} {c t f out : UInt32}
    (hg : BlastAigWf g) (hc : LitWf g c) (ht : LitWf g t) (hf : LitWf g f)
    (hm : mkIteChecked g c t f = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = if g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f) := by
  unfold mkIteChecked at hm
  rcases h1 : mkAndChecked g c t with _ | ⟨g1, p1⟩; · simp [h1] at hm
  simp only [h1] at hm
  obtain ⟨he1, hwf1, hp1, hev1⟩ := mkAndChecked_ok hg hc ht h1
  rcases h2 : mkAndChecked g1 (c ^^^ 1) f with _ | ⟨g2, p2⟩; · simp [h2] at hm
  simp only [h2] at hm
  obtain ⟨he2, hwf2, hp2, hev2⟩ := mkAndChecked_ok hwf1 (hc.extend he1).xor1 (hf.extend he1) h2
  obtain ⟨he3, hwf3, hout, hev3⟩ := mkOrChecked_ok hwf2 (hp1.extend he2) hp2 hm
  exact ⟨by aig_step_grind, hwf3, hout, fun ρ => by
    have := hev1 ρ; have := hev2 ρ; have := hev3 ρ; aig_step_grind⟩

end

/-! ## 4. `O(1)`-Cons `RevAig` Smart-Gate Mirror -/

/-- Reversed-list AIG builder (`O(1)` cons per AND gate in Lean's kernel reducer). -/
public structure RevAig where
  nPi : Nat
  nGates : Nat
  gatesRev : List (UInt32 × UInt32)

/-- Convert a `RevAig` to a canonical `Bitblast.Ref.Aig`. -/
@[expose] public def RevAig.toAig (r : RevAig) : Aig where
  A := r.nPi
  nodes := r.gatesRev.reverse.toArray

/-- Convert a canonical `Bitblast.Ref.Aig` to a `RevAig`. -/
@[expose] public def RevAig.ofAig (g : Aig) : RevAig where
  nPi := g.A
  nGates := g.nodes.size
  gatesRev := g.nodes.toList.reverse

/-- Checked canonical AND constructor on `RevAig` mirroring `mkAndChecked`. -/
@[expose] public def revMkAndChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match Nat.blt (r.nPi + 1 + r.nGates) aigerMaxM with
  | false => none
  | true =>
    match smartAndClassify a b with
    | .constLit out => some (r, out)
    | .gate l r' =>
      let lit := UInt32.ofNat (2 * (r.nPi + 1 + r.nGates))
      some ({ r with nGates := r.nGates + 1, gatesRev := (l, r') :: r.gatesRev }, lit)

@[expose] public def revMkOrChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match revMkAndChecked r (a ^^^ 1) (b ^^^ 1) with
  | some (r1, n) => some (r1, n ^^^ 1)
  | none => none

@[expose] public def revMkXorChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match revMkAndChecked r a b with
  | none => none
  | some (r1, p1) =>
    match revMkAndChecked r1 (a ^^^ 1) (b ^^^ 1) with
    | none => none
    | some (r2, p2) => revMkAndChecked r2 (p1 ^^^ 1) (p2 ^^^ 1)

@[expose] public def revMkBeqChecked (r : RevAig) (a b : UInt32) : Option (RevAig × UInt32) :=
  match revMkXorChecked r a b with
  | some (r1, x) => some (r1, x ^^^ 1)
  | none => none

@[expose] public def revMkIteChecked (r : RevAig) (c t f : UInt32) : Option (RevAig × UInt32) :=
  match revMkAndChecked r c t with
  | none => none
  | some (r1, p1) =>
    match revMkAndChecked r1 (c ^^^ 1) f with
    | none => none
    | some (r2, p2) => revMkOrChecked r2 p1 p2

public theorem RevAig.ofAig_props (g : Aig) :
    (RevAig.ofAig g).gatesRev.length = (RevAig.ofAig g).nGates ∧
    (RevAig.ofAig g).toAig = g := by
  cases g; simp [RevAig.ofAig, RevAig.toAig]

public theorem revMkAndChecked_toAig {r r' : RevAig} {a b out : UInt32}
    (hlen : r.gatesRev.length = r.nGates)
    (h : revMkAndChecked r a b = some (r', out)) :
    r'.gatesRev.length = r'.nGates ∧ mkAndChecked r.toAig a b = some (r'.toAig, out) := by
  unfold revMkAndChecked at h
  unfold mkAndChecked
  rw [aigMkAnd_eq_classify, show r.toAig.A = r.nPi from rfl,
    show r.toAig.nodes.size = r.nGates by simp [RevAig.toAig, hlen]]
  cases hlt : Nat.blt (r.nPi + 1 + r.nGates) aigerMaxM <;> simp only [hlt] at h ⊢
  · cases h
  · cases hcl : smartAndClassify a b <;> rw [hcl] at h <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩
    · exact ⟨hlen, rfl⟩
    · simp [Aig.pushNode, RevAig.toAig, hlen]

end LeanQbe.T.Examples.CircuitLib.AigStrash
