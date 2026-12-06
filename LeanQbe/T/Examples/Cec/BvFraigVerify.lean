/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.BvAigBridge

/-!
# Zero-Custom-Axiom `RadixTree` Kernel FRAIG Verifier (`Cec.BvFraigVerify`, Readiness R13 / `P1-01`)

Proves `verifyCecFraig_sound`, `unsat_of_verifyBvpFraig`, and `unsat_of_verifyBvpCec` (`<= std3`,
`0` custom solver axioms!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (RadixTree BinTree u32Bound)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

private theorem nat_beq_false_fraig {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hc) h

/-! ## 1. Zero-Custom-Axiom `RadixTree` Kernel FRAIG Verifier (`verifyCecFraig`) -/

/-- Guidance step for the `RadixTree`-backed kernel FRAIG + DPLL / RUP checker (`0` `Array`s,
`0` `WellFounded.fix`). -/
inductive FraigStep where
  | strash (count : Nat) (hints : List Nat)
  | equivSat (target : Nat) (refLit : UInt32) (cone : List Nat)
  | equivRup (target : Nat) (refLit : UInt32) (cone : List Nat)
      (rupLemmas : List (List (Nat × Bool)))
  | outputSat (cone : List Nat)
  | outputRup (cone : List Nat) (rupLemmas : List (List (Nat × Bool)))
  deriving Repr, DecidableEq

/-- Pure unit-propagation refuter (`0` branching) for RUP/LRAT/DRAT clause checking. -/
def upRefuteClauses : Nat → List (List (Nat × Bool)) → Bool
  | 0, cs => cs.any List.isEmpty
  | fuel + 1, cs =>
    if cs.any List.isEmpty then true
    else
      match findUnitClause cs with
      | some (v, val) => upRefuteClauses fuel (assignClauses v val cs)
      | none => false

/-- Assume every literal `(v, val)` in `lem` is false (`v ↦ !val`) across `cs`. -/
def assumeFalseLits : List (List (Nat × Bool)) → List (Nat × Bool) → List (List (Nat × Bool))
  | cs, [] => cs
  | cs, (v, val) :: rest => assumeFalseLits (assignClauses v (!val) cs) rest

/-- Verify a RUP/DRAT/LRAT sequence of learned clauses ending in empty-clause conflict. -/
def rupRefuteClauses (propFuel : Nat) :
    List (List (Nat × Bool)) → List (List (Nat × Bool)) → Bool
  | cs, [] => cs.any List.isEmpty
  | cs, lem :: rest =>
    upRefuteClauses propFuel (assumeFalseLits cs lem) &&
      rupRefuteClauses propFuel (lem :: cs) rest

/-- Kernel-fast `RadixTree` FRAIG state (`0` `Array` allocations). -/
structure FraigState where
  nPi : Nat
  newCount : Nat
  newGates : BinTree (UInt32 × UInt32)
  subst : BinTree UInt32
  cur : Nat
  outOk : Bool

/-- Populate `BinTree (UInt32 × UInt32)` from `orig.nodes.toList` in one structural pass. -/
def buildOrigGatesGo (base : Nat) :
    Nat → List (UInt32 × UInt32) → BinTree (UInt32 × UInt32) → BinTree (UInt32 × UInt32)
  | _, [], tree => tree
  | idx, g :: gs, tree => buildOrigGatesGo base (idx + 1) gs (tree.insert (base + idx) g)

/-- Lookup substituted literal for original node `nd` (`0 ↦ 0`, `1..nPi ↦ 2*nd`). -/
def fraigSubstNode (nPi : Nat) (subst : BinTree UInt32) (nd : Nat) : UInt32 :=
  match Nat.beq nd 0 with
  | true => 0
  | false =>
    match Nat.blt nPi nd with
    | false => UInt32.ofNat (2 * nd)
    | true =>
      match subst.get? nd with
      | some l => l
      | none => 0

/-- Substitute polarity onto `fraigSubstNode`. -/
def fraigSubstLit (nPi : Nat) (subst : BinTree UInt32) (l : UInt32) : UInt32 :=
  fraigSubstNode nPi subst (l >>> 1).toNat ^^^ (l &&& 1)

/-- `O(log N)` constant-folding + hint-checked AND gate insertion on `(newGates, newCount)`. -/
def fraigMkAnd (nPi newCount : Nat) (newGates : BinTree (UInt32 × UInt32))
    (lhs rhs : UInt32) (hint : Nat) :
    Option (BinTree (UInt32 × UInt32) × Nat × UInt32) :=
  if lhs == 0 || rhs == 0 then some (newGates, newCount, 0)
  else if lhs == 1 then some (newGates, newCount, rhs)
  else if rhs == 1 then some (newGates, newCount, lhs)
  else if lhs == rhs then some (newGates, newCount, lhs)
  else if lhs == (rhs ^^^ 1) then some (newGates, newCount, 0)
  else
    let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
    if Nat.blt nPi hint && Nat.blt hint (nPi + 1 + newCount) then
      match newGates.get? hint with
      | some (gl, gr) =>
        if gl == l && gr == r then
          some (newGates, newCount, UInt32.ofNat (2 * hint))
        else
          let nid := nPi + 1 + newCount
          match Nat.blt nid aigerMaxM with
          | true => some (newGates.insert nid (l, r), newCount + 1, UInt32.ofNat (2 * nid))
          | false => none
      | none =>
        let nid := nPi + 1 + newCount
        match Nat.blt nid aigerMaxM with
        | true => some (newGates.insert nid (l, r), newCount + 1, UInt32.ofNat (2 * nid))
        | false => none
    else
      let nid := nPi + 1 + newCount
      match Nat.blt nid aigerMaxM with
      | true => some (newGates.insert nid (l, r), newCount + 1, UInt32.ofNat (2 * nid))
      | false => none

/-- Structurally recursive strash sweep over `count` original gates using optional `hints`. -/
def fraigStrashGo (origGates : BinTree (UInt32 × UInt32)) (origLen : Nat) :
    Nat → List Nat → FraigState → Option FraigState
  | 0, _, st => some st
  | count + 1, hints, st =>
    match Nat.blt st.cur origLen with
    | false => none
    | true =>
      match origGates.get? st.cur with
      | none => none
      | some (g0, g1) =>
        let s0 := fraigSubstLit st.nPi st.subst g0
        let s1 := fraigSubstLit st.nPi st.subst g1
        let (h, restHints) := match hints with | x :: xs => (x, xs) | [] => (0, [])
        match fraigMkAnd st.nPi st.newCount st.newGates s0 s1 h with
        | none => none
        | some (ng', nc', outLit) =>
          let st' : FraigState := {
            st with
            newCount := nc'
            newGates := ng'
            subst := st.subst.insert st.cur outLit
            cur := st.cur + 1
          }
          fraigStrashGo origGates origLen count restHints st'

/-- Clause literal `(node, polarityTrue)` asserting `evalLit l = true`. -/
def fraigPosLit (l : UInt32) : Nat × Bool :=
  ((l >>> 1).toNat, (l &&& 1) == 0)

/-- Clause literal `(node, polarityFalse)` asserting `evalLit l = false`. -/
def fraigNegLit (l : UInt32) : Nat × Bool :=
  ((l >>> 1).toNat, (l &&& 1) != 0)

/-- Build Tseitin clauses directly on AIG node IDs for `cone : List Nat` (plus `[(0, false)]`). -/
def fraigConeClauses (nPi newCount : Nat) (newGates : BinTree (UInt32 × UInt32)) :
    List Nat → Option (List (List (Nat × Bool)))
  | [] => some [[(0, false)]]
  | nd :: rest =>
    match Nat.blt nPi nd && Nat.blt nd (nPi + 1 + newCount) with
    | false => none
    | true =>
      match newGates.get? nd, fraigConeClauses nPi newCount newGates rest with
      | some (l0, l1), some cs =>
        let c1 := [(nd, false), fraigPosLit l0]
        let c2 := [(nd, false), fraigPosLit l1]
        let c3 := [(nd, true), fraigNegLit l0, fraigNegLit l1]
        some (c1 :: c2 :: c3 :: cs)
      | _, _ => none

/-- Fold miter XOR-OR disjunction over `outs` on `(newGates, newCount)`. -/
def fraigFoldMiterOuts (nPi : Nat) :
    BinTree (UInt32 × UInt32) → Nat → BinTree UInt32 → UInt32 →
    List (UInt32 × UInt32) → Option (BinTree (UInt32 × UInt32) × Nat × UInt32)
  | ng, nc, _, acc, [] => some (ng, nc, acc)
  | ng, nc, subst, acc, (ol, or_) :: rest =>
    let sl := fraigSubstLit nPi subst ol
    let sr := fraigSubstLit nPi subst or_
    match fraigMkAnd nPi nc ng sl sr 0 with
    | none => none
    | some (ng1, nc1, p1) =>
      match fraigMkAnd nPi nc1 ng1 (sl ^^^ 1) (sr ^^^ 1) 0 with
      | none => none
      | some (ng2, nc2, p2) =>
        match fraigMkAnd nPi nc2 ng2 (p1 ^^^ 1) (p2 ^^^ 1) 0 with
        | none => none
        | some (ng3, nc3, xLit) =>
          match fraigMkAnd nPi nc3 ng3 (acc ^^^ 1) (xLit ^^^ 1) 0 with
          | none => none
          | some (ng4, nc4, nOr) =>
            fraigFoldMiterOuts nPi ng4 nc4 subst (nOr ^^^ 1) rest

/-- Execute one `FraigStep` on `st`. -/
def execFraigStep (fuel origLen : Nat) (origGates : BinTree (UInt32 × UInt32))
    (outs : List (UInt32 × UInt32)) (st : FraigState) : FraigStep → Option FraigState
  | .strash count hints =>
    if st.outOk then none
    else fraigStrashGo origGates origLen count hints st
  | .equivSat target refLit cone =>
    if st.outOk then none
    else
      let newLen := st.nPi + 1 + st.newCount
      match Nat.blt st.nPi target && Nat.blt target st.cur &&
            Nat.blt (refLit >>> 1).toNat newLen with
      | false => none
      | true =>
        let tLit := fraigSubstNode st.nPi st.subst target
        if tLit == refLit then
          some { st with subst := st.subst.insert target refLit }
        else
          match fraigConeClauses st.nPi st.newCount st.newGates cone with
          | none => none
          | some cs =>
            let xorCs := [fraigPosLit tLit, fraigPosLit refLit] ::
              [fraigNegLit tLit, fraigNegLit refLit] :: cs
            if dpllRefuteClauses fuel xorCs then
              some { st with subst := st.subst.insert target refLit }
            else
              none
  | .equivRup target refLit cone rupLemmas =>
    if st.outOk then none
    else
      let newLen := st.nPi + 1 + st.newCount
      match Nat.blt st.nPi target && Nat.blt target st.cur &&
            Nat.blt (refLit >>> 1).toNat newLen with
      | false => none
      | true =>
        let tLit := fraigSubstNode st.nPi st.subst target
        if tLit == refLit then
          some { st with subst := st.subst.insert target refLit }
        else
          match fraigConeClauses st.nPi st.newCount st.newGates cone with
          | none => none
          | some cs =>
            let xorCs := [fraigPosLit tLit, fraigPosLit refLit] ::
              [fraigNegLit tLit, fraigNegLit refLit] :: cs
            if rupRefuteClauses fuel xorCs rupLemmas then
              some { st with subst := st.subst.insert target refLit }
            else
              none
  | .outputSat cone =>
    if st.outOk || !Nat.beq st.cur origLen then none
    else
      match fraigFoldMiterOuts st.nPi st.newGates st.newCount st.subst 0 outs with
      | none => none
      | some (ng', nc', root) =>
        if root == 0 then
          some { st with newGates := ng', newCount := nc', outOk := true }
        else
          match fraigConeClauses st.nPi nc' ng' cone with
          | none => none
          | some cs =>
            if dpllRefuteClauses fuel ([fraigPosLit root] :: cs) then
              some { st with newGates := ng', newCount := nc', outOk := true }
            else
              none
  | .outputRup cone rupLemmas =>
    if st.outOk || !Nat.beq st.cur origLen then none
    else
      match fraigFoldMiterOuts st.nPi st.newGates st.newCount st.subst 0 outs with
      | none => none
      | some (ng', nc', root) =>
        if root == 0 then
          some { st with newGates := ng', newCount := nc', outOk := true }
        else
          match fraigConeClauses st.nPi nc' ng' cone with
          | none => none
          | some cs =>
            if rupRefuteClauses fuel ([fraigPosLit root] :: cs) rupLemmas then
              some { st with newGates := ng', newCount := nc', outOk := true }
            else
              none

/-- Execute a list of `FraigStep`s sequentially. -/
def execFraigSteps (fuel origLen : Nat) (origGates : BinTree (UInt32 × UInt32))
    (outs : List (UInt32 × UInt32)) (st : FraigState) : List FraigStep → Option FraigState
  | [] => some st
  | step :: rest =>
    match execFraigStep fuel origLen origGates outs st step with
    | none => none
    | some st' => execFraigSteps fuel origLen origGates outs st' rest

/-- Pure `RadixTree` kernel verifier for `(prob : CecProb)` + `(steps : List FraigStep)`. -/
def verifyCecFraig (fuel : Nat) (prob : CecProb) (steps : List FraigStep) : Bool :=
  let origLen := prob.orig.A + 1 + prob.orig.nodes.size
  let origGates := buildOrigGatesGo (prob.orig.A + 1) 0 prob.orig.nodes.toList .empty
  let st0 : FraigState := {
    nPi := prob.orig.A
    newCount := 0
    newGates := .empty
    subst := .empty
    cur := prob.orig.A + 1
    outOk := false
  }
  match execFraigSteps fuel origLen origGates prob.outs st0 steps with
  | some st' => st'.outOk
  | none => false

/-- End-to-end zero-custom-axiom kernel `BVP1` + FRAIG verifier (`<= std3`). -/
def verifyBvpFraig (fuel : Nat) (ws : List Nat) (steps : List FraigStep) : Bool :=
  match blastWordsToCecProb ws with
  | none => false
  | some prob => verifyCecFraig fuel prob steps

private theorem buildOrigGatesGo_get (base : Nat) :
    ∀ (idx : Nat) (gs : List (UInt32 × UInt32)) (tree : BinTree (UInt32 × UInt32)),
      base + idx + gs.length < u32Bound →
      (∀ k < idx, ∀ p, tree.get? (base + k) = some p →
        (buildOrigGatesGo base idx gs tree).get? (base + k) = some p) ∧
      (∀ j (hj : j < gs.length),
        (buildOrigGatesGo base idx gs tree).get? (base + (idx + j)) = some gs[j])
  | idx, [], tree, _ =>
    ⟨fun _ _ _ h => h, fun _ hj => by simp at hj⟩
  | idx, g :: gs, tree, hbd => by
    dsimp only [buildOrigGatesGo]
    simp only [List.length_cons] at hbd
    have hbi32 : base + idx < u32Bound := by omega
    obtain ⟨hprev, htail⟩ := buildOrigGatesGo_get base (idx + 1) gs
      (tree.insert (base + idx) g) (by omega)
    refine ⟨fun k hk p hp => ?_, fun j hj => ?_⟩
    · apply hprev k (by omega) p
      rw [radixGet_insert_ne tree g hbi32 (by omega) (by omega)]
      exact hp
    · cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        exact hprev idx (Nat.lt_succ_self idx) g (radixGet_insert_same tree g hbi32)
      | succ j' =>
        simp only [List.length_cons] at hj
        have hstep := htail j' (by omega)
        rw [show idx + 1 + j' = idx + (j' + 1) by omega] at hstep
        simpa using hstep

private structure TreeGatesRel (nPi newCount : Nat)
    (newGates : BinTree (UInt32 × UInt32)) (g : Aig) : Prop where
  wf : g.Wf
  atoms_eq : g.A = nPi
  sz_eq : g.nodes.size = newCount
  len_le : nPi + 1 + newCount ≤ cecMaxNodes
  get_ok : ∀ i (hi : i < g.nodes.size), newGates.get? (nPi + 1 + i) = some g.nodes[i]

private theorem fraigMkAnd_ok {nPi nc nc' : Nat}
    {ng ng' : BinTree (UInt32 × UInt32)} {g : Aig} {lhs rhs out : UInt32} {hint : Nat}
    (hrel : TreeGatesRel nPi nc ng g)
    (hl : LitWf g lhs) (hr : LitWf g rhs)
    (hm : fraigMkAnd nPi nc ng lhs rhs hint = some (ng', nc', out)) :
    ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' out ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ lhs && g.evalLit ρ rhs) := by
  have hpush : ∀ (l r : UInt32),
      LitWf g l → LitWf g r →
      (match Nat.blt (nPi + 1 + nc) aigerMaxM with
        | true => some (ng.insert (nPi + 1 + nc) (l, r), nc + 1,
            UInt32.ofNat (2 * (nPi + 1 + nc)))
        | false => none) = some (ng', nc', out) →
      ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' out ∧
        ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ l && g.evalLit ρ r) := by
    intro l r hlw hrw hp
    rcases hltb : Nat.blt (nPi + 1 + nc) aigerMaxM with _ | _
    · rw [hltb] at hp; simp at hp
    rw [hltb] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    have hlt : nPi + 1 + nc < aigerMaxM := Nat.blt_eq.mp hltb
    have hnid32 : nPi + 1 + nc < u32Bound := by unfold aigerMaxM u32Bound at *; omega
    have h2_32 : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 := by
      rw [hrel.atoms_eq, hrel.sz_eq]; unfold aigerMaxM at hlt; omega
    let gp := g.pushNode l r
    have hgp2 : gp.2 = UInt32.ofNat (2 * (nPi + 1 + nc)) := by
      simp [gp, Aig.pushNode, hrel.atoms_eq, hrel.sz_eq]
    refine ⟨gp.1, Aig.pushNode_extends g l r, {
      wf := Aig.pushNode_wf hrel.wf hlw hrw
      atoms_eq := hrel.atoms_eq
      sz_eq := by simp [gp, Aig.pushNode, hrel.sz_eq]
      len_le := by unfold aigerMaxM cecMaxNodes at *; omega
      get_ok := fun i hi => by
        simp only [gp, Aig.pushNode, Array.size_push] at hi
        by_cases hi_lt : i < g.nodes.size
        · simp only [gp, Aig.pushNode, Array.getElem_push_lt hi_lt]
          rw [radixGet_insert_ne ng _ hnid32 (by rw [← hrel.sz_eq] at hnid32; omega)
            (by rw [← hrel.sz_eq]; omega)]
          exact hrel.get_ok i hi_lt
        · have hieq : i = g.nodes.size := by omega
          subst hieq
          simp only [gp, Aig.pushNode, Array.getElem_push_eq]
          rw [hrel.sz_eq]
          exact radixGet_insert_same ng (l, r) hnid32
    }, ?_, fun ρ => ?_⟩
    · unfold LitWf
      have hto : (UInt32.ofNat (2 * (nPi + 1 + nc))).toNat = 2 * (nPi + 1 + nc) := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by unfold aigerMaxM at hlt; omega)]
      rw [UInt32.toNat_shiftRight, hto, show (1 : UInt32).toNat = 1 from rfl,
        show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      simp [gp, Aig.pushNode, hrel.atoms_eq, hrel.sz_eq]
    · rw [← hgp2]
      exact Aig.pushNode_evalLit hrel.wf ρ hlw hrw h2_32
  unfold fraigMkAnd at hm
  by_cases h0 : (lhs == 0 || rhs == 0) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    refine ⟨g, Aig.extends_rfl g, hrel, LitWf.zero g, fun ρ => ?_⟩
    rw [Aig.evalLit_zero]
    rcases Bool.or_eq_true _ _ |>.mp h0 with h1 | h2
    · rw [beq_iff_eq.mp h1, Aig.evalLit_zero]; rfl
    · rw [beq_iff_eq.mp h2, Aig.evalLit_zero]; simp
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases h1l : (lhs == 1) = true
    · simp only [h1l, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      exact ⟨g, Aig.extends_rfl g, hrel, hr,
        fun ρ => by rw [beq_iff_eq.mp h1l, Aig.evalLit_one, Bool.true_and]⟩
    · simp only [h1l, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases h1r : (rhs == 1) = true
      · simp only [h1r, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        exact ⟨g, Aig.extends_rfl g, hrel, hl,
          fun ρ => by rw [beq_iff_eq.mp h1r, Aig.evalLit_one, Bool.and_true]⟩
      · simp only [h1r, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases heq : (lhs == rhs) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨g, Aig.extends_rfl g, hrel, hl,
            fun ρ => by rw [beq_iff_eq.mp heq, Bool.and_self]⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases hcomp : (lhs == (rhs ^^^ 1)) = true
          · simp only [hcomp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            refine ⟨g, Aig.extends_rfl g, hrel, LitWf.zero g, fun ρ => ?_⟩
            rw [beq_iff_eq.mp hcomp, Aig.evalLit_zero, Aig.evalLit_xor_one]
            cases g.evalLit ρ rhs <;> rfl
          · simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hm
            let l := if lhs > rhs then rhs else lhs
            let r := if lhs > rhs then lhs else rhs
            have hlw : LitWf g l := by by_cases hgt : lhs > rhs <;> simp [l, hgt, hl, hr]
            have hrw : LitWf g r := by by_cases hgt : lhs > rhs <;> simp [r, hgt, hl, hr]
            have hcomm : ∀ ρ, (g.evalLit ρ l && g.evalLit ρ r) =
                (g.evalLit ρ lhs && g.evalLit ρ rhs) := by
              intro ρ; dsimp only [l, r]; split
              · exact Bool.and_comm _ _
              · rfl
            have hpair_eq : (if lhs > rhs then (rhs, lhs) else (lhs, rhs)) = (l, r) := by
              dsimp only [l, r]; split <;> rfl
            rw [hpair_eq] at hm; dsimp only at hm
            suffices hlr : ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' out ∧
                ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ l && g.evalLit ρ r) by
              obtain ⟨g', he', hr', ho', hev'⟩ := hlr
              exact ⟨g', he', hr', ho', fun ρ => (hev' ρ).trans (hcomm ρ)⟩
            by_cases hhb : (Nat.blt nPi hint && Nat.blt hint (nPi + 1 + nc)) = true
            · simp only [hhb, ↓reduceIte] at hm
              simp only [Bool.and_eq_true] at hhb
              have hh1 : nPi < hint := Nat.blt_eq.mp hhb.1
              have hh2 : hint < nPi + 1 + nc := Nat.blt_eq.mp hhb.2
              have hi_lt : hint - (nPi + 1) < g.nodes.size := by rw [hrel.sz_eq]; omega
              have hget_h := hrel.get_ok (hint - (nPi + 1)) hi_lt
              rw [show nPi + 1 + (hint - (nPi + 1)) = hint by omega] at hget_h
              rw [hget_h] at hm; dsimp only at hm
              by_cases hglr : (g.nodes[hint - (nPi + 1)].1 == l &&
                  g.nodes[hint - (nPi + 1)].2 == r) = true
              · simp only [hglr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hglr
                have h2h : 2 * hint < 2 ^ 32 := by
                  have := hrel.len_le; unfold cecMaxNodes at this; omega
                refine ⟨g, Aig.extends_rfl g, hrel, ?_, fun ρ => ?_⟩
                · unfold LitWf
                  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2h,
                    show (1 : UInt32).toNat = 1 from rfl, show 1 % 32 = 1 from rfl,
                    Nat.shiftRight_eq_div_pow, Nat.pow_one, hrel.atoms_eq, hrel.sz_eq]
                  omega
                · rw [evalNode_ofNat2_eq h2h]
                  have hh_eq : hint = g.A + 1 + (hint - (nPi + 1)) := by
                    rw [hrel.atoms_eq]; omega
                  rw [hh_eq, Aig.evalNode_gate hrel.wf ρ hi_lt, hglr.1, hglr.2]
              · simp only [hglr, Bool.false_eq_true, ↓reduceIte] at hm
                exact hpush l r hlw hrw hm
            · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hm
              exact hpush l r hlw hrw hm

private theorem posLit_eval_iff (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    (g.evalNode ρ (fraigPosLit l).1 = (fraigPosLit l).2) ↔ g.evalLit ρ l = true := by
  unfold fraigPosLit Aig.evalLit
  dsimp only []
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
  · have ha : (l &&& 1) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h0]
    rw [ha]; cases g.evalNode ρ (l >>> 1).toNat <;> decide
  · have ha : (l &&& 1) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h1]
    rw [ha]; cases g.evalNode ρ (l >>> 1).toNat <;> decide

private theorem negLit_eval_iff (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    (g.evalNode ρ (fraigNegLit l).1 = (fraigNegLit l).2) ↔ g.evalLit ρ l = false := by
  unfold fraigNegLit Aig.evalLit
  dsimp only []
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
  · have ha : (l &&& 1) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h0]
    rw [ha]; cases g.evalNode ρ (l >>> 1).toNat <;> decide
  · have ha : (l &&& 1) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h1]
    rw [ha]; cases g.evalNode ρ (l >>> 1).toNat <;> decide

private theorem fraigConeClauses_sat {nPi nc : Nat} {ng : BinTree (UInt32 × UInt32)} {g : Aig}
    (hrel : TreeGatesRel nPi nc ng g) :
    ∀ (cone : List Nat) {cs : List (List (Nat × Bool))},
      fraigConeClauses nPi nc ng cone = some cs →
      ∀ (ρ : Nat → Bool) (cl : List (Nat × Bool)), cl ∈ cs →
        ∃ lit ∈ cl, g.evalNode ρ lit.1 = lit.2
  | [], cs, hc, ρ, cl, hmem => by
    simp only [fraigConeClauses, Option.some.injEq] at hc; subst hc
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ⟨(0, false), List.mem_singleton.mpr rfl, Aig.evalNode_zero g ρ⟩
  | nd :: rest, cs, hc, ρ, cl, hmem => by
    unfold fraigConeClauses at hc
    rcases hbd : (Nat.blt nPi nd && Nat.blt nd (nPi + 1 + nc)) with _ | _
    · rw [hbd] at hc; simp at hc
    rw [hbd] at hc; dsimp only at hc
    simp only [Bool.and_eq_true] at hbd
    have hnd1 : nPi < nd := Nat.blt_eq.mp hbd.1
    have hnd2 : nd < nPi + 1 + nc := Nat.blt_eq.mp hbd.2
    have hi_lt : nd - (nPi + 1) < g.nodes.size := by rw [hrel.sz_eq]; omega
    have hget := hrel.get_ok (nd - (nPi + 1)) hi_lt
    rw [show nPi + 1 + (nd - (nPi + 1)) = nd by omega] at hget
    rw [hget] at hc
    rcases hrest : fraigConeClauses nPi nc ng rest with _ | csRest
    · rw [hrest] at hc; simp at hc
    rw [hrest] at hc
    simp only [Option.some.injEq] at hc; subst hc
    have hgate_ev : g.evalNode ρ nd =
        (g.evalLit ρ g.nodes[nd - (nPi + 1)].1 && g.evalLit ρ g.nodes[nd - (nPi + 1)].2) := by
      have hnd_eq : nd = g.A + 1 + (nd - (nPi + 1)) := by rw [hrel.atoms_eq]; omega
      conv => lhs; rw [hnd_eq]
      exact Aig.evalNode_gate hrel.wf ρ hi_lt
    rcases List.mem_cons.mp hmem with rfl | h1
    · by_cases hb0 : g.evalLit ρ g.nodes[nd - (nPi + 1)].1 = true
      · exact ⟨fraigPosLit g.nodes[nd - (nPi + 1)].1, by simp,
          (posLit_eval_iff g ρ _).mpr hb0⟩
      · have hb0f := Bool.eq_false_iff.mpr hb0
        exact ⟨(nd, false), by simp, by rw [hgate_ev, hb0f, Bool.false_and]⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · by_cases hb1 : g.evalLit ρ g.nodes[nd - (nPi + 1)].2 = true
        · exact ⟨fraigPosLit g.nodes[nd - (nPi + 1)].2, by simp,
            (posLit_eval_iff g ρ _).mpr hb1⟩
        · have hb1f := Bool.eq_false_iff.mpr hb1
          exact ⟨(nd, false), by simp, by rw [hgate_ev, hb1f, Bool.and_false]⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · cases hb0 : g.evalLit ρ g.nodes[nd - (nPi + 1)].1
          · exact ⟨fraigNegLit g.nodes[nd - (nPi + 1)].1, by simp,
              (negLit_eval_iff g ρ _).mpr hb0⟩
          · cases hb1 : g.evalLit ρ g.nodes[nd - (nPi + 1)].2
            · exact ⟨fraigNegLit g.nodes[nd - (nPi + 1)].2, by simp,
                (negLit_eval_iff g ρ _).mpr hb1⟩
            · exact ⟨(nd, true), by simp, by rw [hgate_ev, hb0, hb1]; rfl⟩
        · exact fraigConeClauses_sat hrel rest hrest ρ cl h3

private theorem dpllRefute_unsat {fuel : Nat} {cs : List (List (Nat × Bool))}
    (href : dpllRefuteClauses fuel cs = true)
    (α : Nat → Bool) (hsat : ∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2) : False := by
  let cnf : Std.Sat.CNF Nat :=
    ⟨(cs.map Std.Sat.CNF.Clause.ofLiterals).toArray⟩
  have hcnf_ev : cnf.eval α = false := refuteLocalCnf_sound fuel cnf (by
    unfold refuteLocalCnf
    have hmap : (cnf.clauses.toList.map Std.Sat.CNF.Clause.literals) = cs := by
      simp [cnf, List.map_map, Function.comp_def, Std.Sat.CNF.Clause.literals_ofLiterals]
    rwa [hmap]) α
  have hcnf_sat : cnf.Sat α := by
    rw [Std.Sat.CNF.sat_iff_all_mem_sat]
    intro cl hcl
    have hmem : cl ∈ cs.map Std.Sat.CNF.Clause.ofLiterals := by
      simpa [cnf] using Std.Sat.CNF.Internal.mem_iff.mp hcl
    obtain ⟨lits, hlits, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨l, hl, hev⟩ := hsat lits hlits
    rw [Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
    exact ⟨l, Std.Sat.CNF.Clause.mem_literals_iff.mp
      (by simpa [Std.Sat.CNF.Clause.literals_ofLiterals] using hl), hev⟩
  have htrue : cnf.eval α = true := hcnf_sat
  rw [htrue] at hcnf_ev; cases hcnf_ev

private theorem upRefuteClauses_imp_dpll :
    ∀ (fuel : Nat) (cs : List (List (Nat × Bool))),
      upRefuteClauses fuel cs = true → dpllRefuteClauses fuel cs = true
  | 0, cs, h => h
  | fuel + 1, cs, h => by
    unfold upRefuteClauses at h
    unfold dpllRefuteClauses
    by_cases hem : cs.any List.isEmpty = true
    · simp [hem]
    · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rcases hu : findUnitClause cs with _ | ⟨v, val⟩
      · rw [hu] at h; cases h
      · rw [hu] at h; exact upRefuteClauses_imp_dpll fuel (assignClauses v val cs) h

private theorem assignClauses_sat_fraig {α : Nat → Bool} {v : Nat} {val : Bool}
    {cs : List (List (Nat × Bool))} (hα : α v = val)
    (hsat : ∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2) :
    ∀ cl' ∈ assignClauses v val cs, ∃ l ∈ cl', α l.1 = l.2 := by
  intro cl' hmem
  obtain ⟨cl, hcl, has⟩ := List.mem_filterMap.mp hmem
  unfold assignClause at has
  split at has
  · simp at has
  · simp only [Option.some.injEq] at has; subst has
    obtain ⟨l, hl, hev⟩ := hsat cl hcl
    refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hev⟩
    cases hv : (l.1 == v)
    · simp
    · have hveq : l.1 = v := beq_iff_eq.mp hv
      subst hveq; rw [hα] at hev; subst hev; simp

private theorem assumeFalseLits_sat {α : Nat → Bool} :
    ∀ (lem : List (Nat × Bool)) (cs : List (List (Nat × Bool))),
      (∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2) →
      (∀ l ∈ lem, α l.1 = !l.2) →
      ∀ cl' ∈ assumeFalseLits cs lem, ∃ l ∈ cl', α l.1 = l.2
  | [], _cs, hcs, _ => hcs
  | (v, val) :: rest, cs, hcs, hlem =>
    assumeFalseLits_sat rest (assignClauses v (!val) cs)
      (assignClauses_sat_fraig (hlem (v, val) (List.mem_cons_self ..)) hcs)
      (fun l hl => hlem l (List.mem_cons_of_mem _ hl))

private theorem rupRefute_unsat {propFuel : Nat} :
    ∀ (lemmas cs : List (List (Nat × Bool))),
      rupRefuteClauses propFuel cs lemmas = true →
      ∀ (α : Nat → Bool), (∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2) → False
  | [], _cs, href, α, hsat =>
    dpllRefute_unsat (fuel := 0) href α hsat
  | lem :: rest, cs, href, α, hsat => by
    unfold rupRefuteClauses at href
    simp only [Bool.and_eq_true] at href
    have hlem_sat : ∃ l ∈ lem, α l.1 = l.2 := by
      by_cases hex : ∃ l ∈ lem, α l.1 = l.2
      · exact hex
      · exfalso
        have hall_false : ∀ l ∈ lem, α l.1 = !l.2 := by
          intro l hl
          cases hb : α l.1 <;> cases hl2 : l.2
          · exact absurd ⟨l, hl, hb.trans hl2.symm⟩ hex
          · rfl
          · rfl
          · exact absurd ⟨l, hl, hb.trans hl2.symm⟩ hex
        exact dpllRefute_unsat (upRefuteClauses_imp_dpll propFuel _ href.1) α
          (assumeFalseLits_sat lem cs hsat hall_false)
    exact rupRefute_unsat rest (lem :: cs) href.2 α fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact hlem_sat
      · exact hsat cl hmem

private structure FraigInv (prob : CecProb) (st : FraigState) : Prop where
  nPi_eq : st.nPi = prob.orig.A
  cur_ge : prob.orig.A + 1 ≤ st.cur
  cur_le : st.cur ≤ prob.orig.A + 1 + prob.orig.nodes.size
  out_sound : st.outOk = true → MiterEquiv prob.toMiter
  has_g : ∃ g : Aig,
    TreeGatesRel st.nPi st.newCount st.newGates g ∧
    (∀ nd < st.cur, LitWf g (fraigSubstNode st.nPi st.subst nd)) ∧
    (∀ nd < st.cur, ∀ ρ,
      g.evalLit ρ (fraigSubstNode st.nPi st.subst nd) = prob.orig.evalNode ρ nd)

private theorem fraigSubstLit_ok {prob : CecProb} {st : FraigState} {g : Aig}
    (hbd : ∀ nd < st.cur, LitWf g (fraigSubstNode st.nPi st.subst nd))
    (hev : ∀ nd < st.cur, ∀ ρ,
      g.evalLit ρ (fraigSubstNode st.nPi st.subst nd) = prob.orig.evalNode ρ nd)
    {l : UInt32} (hl : (l >>> 1).toNat < st.cur) :
    LitWf g (fraigSubstLit st.nPi st.subst l) ∧
    ∀ ρ, g.evalLit ρ (fraigSubstLit st.nPi st.subst l) = prob.orig.evalLit ρ l := by
  unfold fraigSubstLit
  have hnd := hbd (l >>> 1).toNat hl
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
  · have ha : (l &&& 1) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 0
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h0]
    rw [ha, UInt32.xor_zero]
    refine ⟨hnd, fun ρ => ?_⟩
    rw [hev _ hl ρ]; unfold Aig.evalLit; rw [ha]; simp
  · have ha : (l &&& 1) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (l &&& (1 : UInt32)).toNat = 1
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, h1]
    rw [ha]
    refine ⟨hnd.xor1, fun ρ => ?_⟩
    rw [Aig.evalLit_xor_one, hev _ hl ρ]; unfold Aig.evalLit; rw [ha]
    cases prob.orig.evalNode ρ (l >>> 1).toNat <;> decide

private theorem fraigStrashGo_ok {prob : CecProb} (hp : ProbWf prob)
    {origGates : BinTree (UInt32 × UInt32)}
    (horig : ∀ i (hi : i < prob.orig.nodes.size),
      origGates.get? (prob.orig.A + 1 + i) = some prob.orig.nodes[i]) :
    ∀ (count : Nat) (hints : List Nat) {st st' : FraigState},
      st.outOk = false →
      FraigInv prob st →
      fraigStrashGo origGates (prob.orig.A + 1 + prob.orig.nodes.size) count hints st =
        some st' →
      FraigInv prob st'
  | 0, _, st, st', _, hinv, hm => by
    simp only [fraigStrashGo, Option.some.injEq] at hm; subst hm; exact hinv
  | count + 1, hints, st, st', houtF, hinv, hm => by
    unfold fraigStrashGo at hm
    rcases hltb : Nat.blt st.cur (prob.orig.A + 1 + prob.orig.nodes.size) with _ | _
    · rw [hltb] at hm; simp at hm
    rw [hltb] at hm; dsimp only at hm
    have hlt : st.cur < prob.orig.A + 1 + prob.orig.nodes.size := Nat.blt_eq.mp hltb
    have hcur_ge := hinv.cur_ge
    have hi_lt : st.cur - (prob.orig.A + 1) < prob.orig.nodes.size := by omega
    have hget := horig (st.cur - (prob.orig.A + 1)) hi_lt
    rw [show prob.orig.A + 1 + (st.cur - (prob.orig.A + 1)) = st.cur by omega] at hget
    rw [hget] at hm; dsimp only at hm
    obtain ⟨g, hg_rel, hsub_bd, hsub_ev⟩ := hinv.has_g
    have hwf_i := hp.orig_wf (st.cur - (prob.orig.A + 1)) hi_lt
    have hl0_lt : (prob.orig.nodes[st.cur - (prob.orig.A + 1)].1 >>> 1).toNat < st.cur := by omega
    have hl1_lt : (prob.orig.nodes[st.cur - (prob.orig.A + 1)].2 >>> 1).toNat < st.cur := by omega
    obtain ⟨hs0_wf, hs0_ev⟩ := fraigSubstLit_ok hsub_bd hsub_ev hl0_lt
    obtain ⟨hs1_wf, hs1_ev⟩ := fraigSubstLit_ok hsub_bd hsub_ev hl1_lt
    let hHint := (match hints with | x :: xs => (x, xs) | [] => (0, [])).1
    let restHints := (match hints with | x :: xs => (x, xs) | [] => (0, [])).2
    rcases hmk : fraigMkAnd st.nPi st.newCount st.newGates
        (fraigSubstLit st.nPi st.subst prob.orig.nodes[st.cur - (prob.orig.A + 1)].1)
        (fraigSubstLit st.nPi st.subst prob.orig.nodes[st.cur - (prob.orig.A + 1)].2)
        hHint with _ | ⟨ng', nc', outLit⟩
    · rw [hmk] at hm; simp at hm
    rw [hmk] at hm; dsimp only at hm
    obtain ⟨g1, he1, hg1_rel, hout_wf, hout_ev⟩ := fraigMkAnd_ok hg_rel hs0_wf hs1_wf hmk
    have hcur32 : st.cur < u32Bound := by
      have := hp.orig_bd; unfold cecMaxNodes u32Bound at *; omega
    let stNext : FraigState := {
      st with
      newCount := nc'
      newGates := ng'
      subst := st.subst.insert st.cur outLit
      cur := st.cur + 1
    }
    refine fraigStrashGo_ok hp horig count restHints (st := stNext) houtF ?_ hm
    refine {
      nPi_eq := hinv.nPi_eq
      cur_ge := by dsimp only [stNext]; omega
      cur_le := by dsimp only [stNext]; omega
      out_sound := fun ht => by dsimp only [stNext] at ht; rw [houtF] at ht; cases ht
      has_g := ⟨g1, hg1_rel, ?_, ?_⟩
    }
    · intro nd hnd
      dsimp only [stNext] at hnd ⊢
      by_cases hne : nd = st.cur
      · subst nd
        unfold fraigSubstNode
        have h0f : Nat.beq st.cur 0 = false := nat_beq_false_fraig (by omega)
        have hgt : Nat.blt st.nPi st.cur = true := Nat.blt_eq.mpr (by rw [hinv.nPi_eq]; omega)
        rw [h0f, hgt]; dsimp only []
        rw [radixGet_insert_same st.subst outLit hcur32]
        exact hout_wf
      · have hnd_lt : nd < st.cur := by omega
        have hnd32 : nd < u32Bound := by omega
        have heq_sub : fraigSubstNode st.nPi (st.subst.insert st.cur outLit) nd =
            fraigSubstNode st.nPi st.subst nd := by
          unfold fraigSubstNode
          cases Nat.beq nd 0
          · cases Nat.blt st.nPi nd
            · rfl
            · dsimp only
              rw [radixGet_insert_ne st.subst outLit hcur32 hnd32 (Ne.symm hne)]
          · rfl
        rw [heq_sub]
        exact (hsub_bd nd hnd_lt).extend he1
    · intro nd hnd ρ
      dsimp only [stNext] at hnd ⊢
      by_cases hne : nd = st.cur
      · subst nd
        unfold fraigSubstNode
        have h0f : Nat.beq st.cur 0 = false := nat_beq_false_fraig (by omega)
        have hgt : Nat.blt st.nPi st.cur = true := Nat.blt_eq.mpr (by rw [hinv.nPi_eq]; omega)
        rw [h0f, hgt]; dsimp only []
        rw [radixGet_insert_same st.subst outLit hcur32]; dsimp only []
        rw [hout_ev ρ, hs0_ev ρ, hs1_ev ρ]
        have hcur_eq : st.cur = prob.orig.A + 1 + (st.cur - (prob.orig.A + 1)) := by omega
        conv => rhs; rw [hcur_eq]
        exact (Aig.evalNode_gate hp.orig_wf ρ hi_lt).symm
      · have hnd_lt : nd < st.cur := by omega
        have hnd32 : nd < u32Bound := by omega
        have heq_sub : fraigSubstNode st.nPi (st.subst.insert st.cur outLit) nd =
            fraigSubstNode st.nPi st.subst nd := by
          unfold fraigSubstNode
          cases Nat.beq nd 0
          · cases Nat.blt st.nPi nd
            · rfl
            · dsimp only
              rw [radixGet_insert_ne st.subst outLit hcur32 hnd32 (Ne.symm hne)]
          · rfl
        rw [heq_sub, Aig.evalLit_extend_node he1 (hsub_bd nd hnd_lt)]
        exact hsub_ev nd hnd_lt ρ

private theorem fraigFoldMiterOuts_ok {prob : CecProb} {nPi : Nat}
    {subst : BinTree UInt32} {g0 : Aig}
    (hnPi : nPi = prob.orig.A)
    (hsub_bd : ∀ nd < prob.orig.A + 1 + prob.orig.nodes.size,
      LitWf g0 (fraigSubstNode nPi subst nd))
    (hsub_ev : ∀ nd < prob.orig.A + 1 + prob.orig.nodes.size, ∀ ρ,
      g0.evalLit ρ (fraigSubstNode nPi subst nd) = prob.orig.evalNode ρ nd) :
    ∀ (outs : List (UInt32 × UInt32)) {ng ng' : BinTree (UInt32 × UInt32)}
      {nc nc' : Nat} {g : Aig} {acc root : UInt32},
      g0 ≤ g →
      TreeGatesRel nPi nc ng g →
      LitWf g acc →
      (∀ q ∈ outs, (q.1 >>> 1).toNat < prob.orig.A + 1 + prob.orig.nodes.size ∧
        (q.2 >>> 1).toNat < prob.orig.A + 1 + prob.orig.nodes.size) →
      fraigFoldMiterOuts nPi ng nc subst acc outs = some (ng', nc', root) →
      ∃ g' : Aig, g ≤ g' ∧ TreeGatesRel nPi nc' ng' g' ∧ LitWf g' root ∧
        ∀ ρ, g'.evalLit ρ root =
          (g.evalLit ρ acc ||
            outs.any fun q => prob.orig.evalLit ρ q.1 != prob.orig.evalLit ρ q.2)
  | [], ng, ng', nc, nc', g, acc, root, _, hrel, hacc, _, hm => by
    simp only [fraigFoldMiterOuts, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact ⟨g, Aig.extends_rfl g, hrel, hacc, fun ρ => by simp⟩
  | (ol, or_) :: rest, ng, ng', nc, nc', g, acc, root, he0, hrel, hacc, houts, hm => by
    have hq0 := houts (ol, or_) (List.mem_cons_self ..)
    have hrest_bd : ∀ q ∈ rest, (q.1 >>> 1).toNat < prob.orig.A + 1 + prob.orig.nodes.size ∧
        (q.2 >>> 1).toNat < prob.orig.A + 1 + prob.orig.nodes.size :=
      fun q hq => houts q (List.mem_cons_of_mem _ hq)
    obtain ⟨hsl_wf, hsl_ev⟩ := fraigSubstLit_ok (st := ⟨nPi, 0, .empty, subst,
      prob.orig.A + 1 + prob.orig.nodes.size, false⟩) hsub_bd hsub_ev hq0.1
    obtain ⟨hsr_wf, hsr_ev⟩ := fraigSubstLit_ok (st := ⟨nPi, 0, .empty, subst,
      prob.orig.A + 1 + prob.orig.nodes.size, false⟩) hsub_bd hsub_ev hq0.2
    dsimp only at hsl_wf hsl_ev hsr_wf hsr_ev
    unfold fraigFoldMiterOuts at hm
    dsimp only [] at hm
    let sl := fraigSubstLit nPi subst ol
    let sr := fraigSubstLit nPi subst or_
    rcases h1 : fraigMkAnd nPi nc ng sl sr 0 with _ | ⟨ng1, nc1, p1⟩; · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨g1, he1, hr1, hp1, hev1⟩ :=
      fraigMkAnd_ok hrel (hsl_wf.extend he0) (hsr_wf.extend he0) h1
    have he01 := Aig.extends_trans he0 he1
    rcases h2 : fraigMkAnd nPi nc1 ng1 (sl ^^^ 1) (sr ^^^ 1) 0 with _ | ⟨ng2, nc2, p2⟩
    · rw [h2] at hm; simp at hm
    rw [h2] at hm; dsimp only at hm
    obtain ⟨g2, he2, hr2, hp2, hev2⟩ :=
      fraigMkAnd_ok hr1 (hsl_wf.extend he01).xor1 (hsr_wf.extend he01).xor1 h2
    rcases h3 : fraigMkAnd nPi nc2 ng2 (p1 ^^^ 1) (p2 ^^^ 1) 0 with _ | ⟨ng3, nc3, xLit⟩
    · rw [h3] at hm; simp at hm
    rw [h3] at hm; dsimp only at hm
    obtain ⟨g3, he3, hr3, hx, hev3⟩ :=
      fraigMkAnd_ok hr2 (hp1.extend he2).xor1 hp2.xor1 h3
    have he13 := Aig.extends_trans he1 (Aig.extends_trans he2 he3)
    rcases h4 : fraigMkAnd nPi nc3 ng3 (acc ^^^ 1) (xLit ^^^ 1) 0 with _ | ⟨ng4, nc4, nOr⟩
    · rw [h4] at hm; simp at hm
    rw [h4] at hm; dsimp only at hm
    obtain ⟨g4, he4, hr4, hnOr, hev4⟩ :=
      fraigMkAnd_ok hr3 (hacc.extend he13).xor1 hx.xor1 h4
    have he14 := Aig.extends_trans he13 he4
    obtain ⟨g', he5, hr', hroot, hev5⟩ := fraigFoldMiterOuts_ok hnPi hsub_bd hsub_ev rest
      (Aig.extends_trans he0 he14) hr4 hnOr.xor1 hrest_bd hm
    refine ⟨g', Aig.extends_trans he14 he5, hr', hroot, fun ρ => ?_⟩
    rw [hev5 ρ, Aig.evalLit_xor_one, hev4 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
      Aig.evalLit_extend_node he13 hacc, hev3 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
      Aig.evalLit_extend_node he2 hp1, hev1 ρ, hev2 ρ,
      Aig.evalLit_xor_one, Aig.evalLit_xor_one,
      Aig.evalLit_extend_node he01 hsl_wf, Aig.evalLit_extend_node he01 hsr_wf,
      Aig.evalLit_extend_node he0 hsl_wf, Aig.evalLit_extend_node he0 hsr_wf,
      hsl_ev ρ, hsr_ev ρ, List.any_cons, ← Bool.or_assoc]
    congr 1
    cases g.evalLit ρ acc <;> cases prob.orig.evalLit ρ ol <;>
      cases prob.orig.evalLit ρ or_ <;> rfl

private theorem execEquivCore_ok {prob : CecProb} (hp : ProbWf prob)
    {refuteFn : List (List (Nat × Bool)) → Bool}
    (hrefute_sound : ∀ {cs : List (List (Nat × Bool))},
      refuteFn cs = true → ∀ (α : Nat → Bool), (∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2) → False)
    {st st' : FraigState} {target : Nat} {refLit : UInt32} {cone : List Nat}
    (hinv : FraigInv prob st)
    (hm : (if st.outOk then none
      else
        let newLen := st.nPi + 1 + st.newCount
        match Nat.blt st.nPi target && Nat.blt target st.cur &&
              Nat.blt (refLit >>> 1).toNat newLen with
        | false => none
        | true =>
          let tLit := fraigSubstNode st.nPi st.subst target
          if tLit == refLit then
            some { st with subst := st.subst.insert target refLit }
          else
            match fraigConeClauses st.nPi st.newCount st.newGates cone with
            | none => none
            | some cs =>
              let xorCs := [fraigPosLit tLit, fraigPosLit refLit] ::
                [fraigNegLit tLit, fraigNegLit refLit] :: cs
              if refuteFn xorCs then
                some { st with subst := st.subst.insert target refLit }
              else
                none) = some st') :
    FraigInv prob st' := by
  by_cases hout : st.outOk = true
  · rw [ite_eq_left hout] at hm; cases hm
  · rw [ite_eq_right hout] at hm
    dsimp only [] at hm
    have houtF := Bool.eq_false_iff.mpr hout
    rcases hbd : (Nat.blt st.nPi target && Nat.blt target st.cur &&
        Nat.blt (refLit >>> 1).toNat (st.nPi + 1 + st.newCount)) with _ | _
    · rw [hbd] at hm; cases hm
    rw [hbd] at hm; dsimp only [] at hm
    simp only [Bool.and_eq_true] at hbd
    have ht_gt : st.nPi < target := Nat.blt_eq.mp hbd.1.1
    have ht_lt : target < st.cur := Nat.blt_eq.mp hbd.1.2
    have href_lt : (refLit >>> 1).toNat < st.nPi + 1 + st.newCount := Nat.blt_eq.mp hbd.2
    obtain ⟨g, hg_rel, hsub_bd, hsub_ev⟩ := hinv.has_g
    have href_wf : LitWf g refLit := by
      unfold LitWf; rwa [hg_rel.atoms_eq, hg_rel.sz_eq]
    have ht32 : target < u32Bound := by
      have := hinv.cur_le; have := hp.orig_bd; unfold cecMaxNodes u32Bound at *; omega
    have hupd : st' = { st with subst := st.subst.insert target refLit } →
        (∀ ρ, g.evalLit ρ (fraigSubstNode st.nPi st.subst target) = g.evalLit ρ refLit) →
        FraigInv prob st' := by
      intro hst heq_ev
      subst hst
      refine {
        nPi_eq := hinv.nPi_eq
        cur_ge := hinv.cur_ge
        cur_le := hinv.cur_le
        out_sound := fun ht => by dsimp only at ht; rw [houtF] at ht; cases ht
        has_g := ⟨g, hg_rel, ?_, ?_⟩
      }
      · intro nd hnd
        dsimp only at hnd ⊢
        by_cases hne : nd = target
        · subst nd
          unfold fraigSubstNode
          rw [nat_beq_false_fraig (by omega), Nat.blt_eq.mpr ht_gt]; dsimp only []
          rw [radixGet_insert_same st.subst refLit ht32]
          exact href_wf
        · have hnd32 : nd < u32Bound := by
            have := hinv.cur_le; have := hp.orig_bd; unfold cecMaxNodes u32Bound at *; omega
          have heq_sub : fraigSubstNode st.nPi (st.subst.insert target refLit) nd =
              fraigSubstNode st.nPi st.subst nd := by
            unfold fraigSubstNode
            cases Nat.beq nd 0
            · cases Nat.blt st.nPi nd
              · rfl
              · dsimp only
                rw [radixGet_insert_ne st.subst refLit ht32 hnd32 (Ne.symm hne)]
            · rfl
          rw [heq_sub]; exact hsub_bd nd hnd
      · intro nd hnd ρ
        dsimp only at hnd ⊢
        by_cases hne : nd = target
        · subst nd
          unfold fraigSubstNode
          rw [nat_beq_false_fraig (by omega), Nat.blt_eq.mpr ht_gt]; dsimp only []
          rw [radixGet_insert_same st.subst refLit ht32]; dsimp only []
          rw [← heq_ev ρ, hsub_ev target ht_lt ρ]
        · have hnd32 : nd < u32Bound := by
            have := hinv.cur_le; have := hp.orig_bd; unfold cecMaxNodes u32Bound at *; omega
          have heq_sub : fraigSubstNode st.nPi (st.subst.insert target refLit) nd =
              fraigSubstNode st.nPi st.subst nd := by
            unfold fraigSubstNode
            cases Nat.beq nd 0
            · cases Nat.blt st.nPi nd
              · rfl
              · dsimp only
                rw [radixGet_insert_ne st.subst refLit ht32 hnd32 (Ne.symm hne)]
            · rfl
          rw [heq_sub]; exact hsub_ev nd hnd ρ
    by_cases heq_tr : (fraigSubstNode st.nPi st.subst target == refLit) = true
    · rw [ite_eq_left heq_tr] at hm; injection hm with hm_eq
      exact hupd hm_eq.symm (fun _ => by rw [beq_iff_eq.mp heq_tr])
    · rw [ite_eq_right heq_tr] at hm
      rcases hcs : fraigConeClauses st.nPi st.newCount st.newGates cone with _ | cs
      · rw [hcs] at hm; cases hm
      rw [hcs] at hm; dsimp only [] at hm
      split at hm
      · next href =>
        injection hm with hm_eq
        refine hupd hm_eq.symm fun ρ => ?_
        by_cases hdiff : g.evalLit ρ (fraigSubstNode st.nPi st.subst target) =
            g.evalLit ρ refLit
        · exact hdiff
        · exfalso
          refine hrefute_sound href (g.evalNode ρ) ?_
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | h1
          · cases hb1 : g.evalLit ρ (fraigSubstNode st.nPi st.subst target)
            · cases hb2 : g.evalLit ρ refLit
              · exact absurd (hb1.trans hb2.symm) hdiff
              · exact ⟨fraigPosLit refLit, by simp, (posLit_eval_iff g ρ _).mpr hb2⟩
            · exact ⟨fraigPosLit (fraigSubstNode st.nPi st.subst target), by simp,
                (posLit_eval_iff g ρ _).mpr hb1⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · cases hb1 : g.evalLit ρ (fraigSubstNode st.nPi st.subst target)
              · exact ⟨fraigNegLit (fraigSubstNode st.nPi st.subst target), by simp,
                  (negLit_eval_iff g ρ _).mpr hb1⟩
              · cases hb2 : g.evalLit ρ refLit
                · exact ⟨fraigNegLit refLit, by simp, (negLit_eval_iff g ρ _).mpr hb2⟩
                · exact absurd (hb1.trans hb2.symm) hdiff
            · exact fraigConeClauses_sat hg_rel cone hcs ρ cl h2
      · cases hm

private theorem execOutputCore_ok {prob : CecProb} (hp : ProbWf prob)
    {refuteFn : List (List (Nat × Bool)) → Bool}
    (hrefute_sound : ∀ {cs : List (List (Nat × Bool))},
      refuteFn cs = true → ∀ (α : Nat → Bool), (∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2) → False)
    {st st' : FraigState} {cone : List Nat}
    (hinv : FraigInv prob st)
    (hm : (if st.outOk || !Nat.beq st.cur (prob.orig.A + 1 + prob.orig.nodes.size) then none
      else
        match fraigFoldMiterOuts st.nPi st.newGates st.newCount st.subst 0 prob.outs with
        | none => none
        | some (ng', nc', root) =>
          if root == 0 then
            some { st with newGates := ng', newCount := nc', outOk := true }
          else
            match fraigConeClauses st.nPi nc' ng' cone with
            | none => none
            | some cs =>
              if refuteFn ([fraigPosLit root] :: cs) then
                some { st with newGates := ng', newCount := nc', outOk := true }
              else
                none) = some st') :
    FraigInv prob st' := by
  by_cases hbad : (st.outOk || !Nat.beq st.cur (prob.orig.A + 1 + prob.orig.nodes.size)) = true
  · rw [ite_eq_left hbad] at hm; cases hm
  · rw [ite_eq_right hbad] at hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hbad
    have hcur_eq : st.cur = prob.orig.A + 1 + prob.orig.nodes.size := by
      cases hq : Nat.beq st.cur (prob.orig.A + 1 + prob.orig.nodes.size)
      · exact absurd hq hbad.2
      · exact Nat.beq_eq.mp hq
    obtain ⟨g, hg_rel, hsub_bd, hsub_ev⟩ := hinv.has_g
    rw [hcur_eq] at hsub_bd hsub_ev
    rcases hfm : fraigFoldMiterOuts st.nPi st.newGates st.newCount st.subst 0 prob.outs
        with _ | ⟨ng', nc', root⟩
    · rw [hfm] at hm; cases hm
    rw [hfm] at hm; dsimp only [] at hm
    obtain ⟨g', he', hg'_rel, hroot_wf, hroot_ev⟩ :=
      fraigFoldMiterOuts_ok hinv.nPi_eq hsub_bd hsub_ev prob.outs
        (Aig.extends_rfl g) hg_rel (LitWf.zero g) hp.outs_bd hfm
    have hclose : st' = { st with newGates := ng', newCount := nc', outOk := true } →
        (∀ ρ, g'.evalLit ρ root = false) → FraigInv prob st' := by
      intro hst hr0
      subst hst
      refine {
        nPi_eq := hinv.nPi_eq
        cur_ge := hinv.cur_ge
        cur_le := hinv.cur_le
        out_sound := fun _ ρ q hq => ?_
        has_g := ⟨g', hg'_rel,
          fun nd hnd => (hsub_bd nd (hcur_eq ▸ hnd)).extend he',
          fun nd hnd ρ => by
            rw [Aig.evalLit_extend_node he' (hsub_bd nd (hcur_eq ▸ hnd))]
            exact hsub_ev nd (hcur_eq ▸ hnd) ρ⟩
      }
      have hr := hr0 ρ
      rw [hroot_ev ρ, Aig.evalLit_zero, Bool.false_or] at hr
      have hqf := List.any_eq_false.mp hr q hq
      simpa [CecProb.toMiter, bne] using hqf
    by_cases hr0 : (root == 0) = true
    · rw [ite_eq_left hr0] at hm; injection hm with hm_eq
      exact hclose hm_eq.symm (fun ρ => by rw [beq_iff_eq.mp hr0, Aig.evalLit_zero])
    · rw [ite_eq_right hr0] at hm
      rcases hcs : fraigConeClauses st.nPi nc' ng' cone with _ | cs
      · rw [hcs] at hm; cases hm
      rw [hcs] at hm; dsimp only [] at hm
      split at hm
      · next href =>
        injection hm with hm_eq
        refine hclose hm_eq.symm fun ρ => ?_
        cases hrb : g'.evalLit ρ root
        · rfl
        · exfalso
          refine hrefute_sound href (g'.evalNode ρ) ?_
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact ⟨fraigPosLit root, by simp, (posLit_eval_iff g' ρ root).mpr hrb⟩
          · exact fraigConeClauses_sat hg'_rel cone hcs ρ cl hrest
      · cases hm

private theorem execFraigStep_ok {prob : CecProb} (hp : ProbWf prob) {fuel : Nat}
    {origGates : BinTree (UInt32 × UInt32)}
    (horig : ∀ i (hi : i < prob.orig.nodes.size),
      origGates.get? (prob.orig.A + 1 + i) = some prob.orig.nodes[i])
    {st st' : FraigState} {step : FraigStep}
    (hinv : FraigInv prob st)
    (hm : execFraigStep fuel (prob.orig.A + 1 + prob.orig.nodes.size) origGates
      prob.outs st step = some st') :
    FraigInv prob st' := by
  cases step with
  | strash count hints =>
    dsimp only [execFraigStep] at hm
    by_cases hout : st.outOk = true
    · rw [ite_eq_left hout] at hm; cases hm
    · rw [ite_eq_right hout] at hm
      exact fraigStrashGo_ok hp horig count hints (Bool.eq_false_iff.mpr hout) hinv hm
  | equivSat target refLit cone =>
    exact execEquivCore_ok hp (fun h => dpllRefute_unsat h) hinv hm
  | equivRup target refLit cone rupLemmas =>
    exact execEquivCore_ok hp (fun h => rupRefute_unsat rupLemmas _ h) hinv hm
  | outputSat cone =>
    exact execOutputCore_ok hp (fun h => dpllRefute_unsat h) hinv hm
  | outputRup cone rupLemmas =>
    exact execOutputCore_ok hp (fun h => rupRefute_unsat rupLemmas _ h) hinv hm

private theorem execFraigSteps_ok {prob : CecProb} (hp : ProbWf prob) {fuel : Nat}
    {origGates : BinTree (UInt32 × UInt32)}
    (horig : ∀ i (hi : i < prob.orig.nodes.size),
      origGates.get? (prob.orig.A + 1 + i) = some prob.orig.nodes[i]) :
    ∀ (steps : List FraigStep) {st st' : FraigState},
      FraigInv prob st →
      execFraigSteps fuel (prob.orig.A + 1 + prob.orig.nodes.size) origGates
        prob.outs st steps = some st' →
      FraigInv prob st'
  | [], _, _, hinv, hm => by
    simp only [execFraigSteps, Option.some.injEq] at hm; subst hm; exact hinv
  | step :: rest, st, st', hinv, hm => by
    unfold execFraigSteps at hm
    rcases h1 : execFraigStep fuel (prob.orig.A + 1 + prob.orig.nodes.size) origGates
        prob.outs st step with _ | st1
    · rw [h1] at hm; simp at hm
    rw [h1] at hm
    exact execFraigSteps_ok hp horig rest (execFraigStep_ok hp horig hinv h1) hm

/-- Soundness of `verifyCecFraig` (`<= std3`, `0` custom axioms). -/
theorem verifyCecFraig_sound {fuel : Nat} {prob : CecProb} {steps : List FraigStep}
    (hp : ProbWf prob) (hver : verifyCecFraig fuel prob steps = true) :
    MiterEquiv prob.toMiter := by
  unfold verifyCecFraig at hver
  dsimp only at hver
  let origGates := buildOrigGatesGo (prob.orig.A + 1) 0 prob.orig.nodes.toList .empty
  have horig_bd : prob.orig.A + 1 + 0 + prob.orig.nodes.toList.length < u32Bound := by
    rw [Array.length_toList]
    have := hp.orig_bd; unfold cecMaxNodes u32Bound at *; omega
  have horig : ∀ i (hi : i < prob.orig.nodes.size),
      origGates.get? (prob.orig.A + 1 + i) = some prob.orig.nodes[i] := by
    intro i hi
    have h := (buildOrigGatesGo_get (prob.orig.A + 1) 0 prob.orig.nodes.toList .empty
      horig_bd).2 i (by simpa using hi)
    simpa [origGates] using h
  let g0 : Aig := { A := prob.orig.A, nodes := #[] }
  have hinv0 : FraigInv prob {
      nPi := prob.orig.A, newCount := 0, newGates := .empty,
      subst := .empty, cur := prob.orig.A + 1, outOk := false } := {
    nPi_eq := rfl
    cur_ge := Nat.le_refl _
    cur_le := by dsimp only; omega
    out_sound := fun hf => by cases hf
    has_g := ⟨g0, {
      wf := fun _ hi => by simp [g0] at hi
      atoms_eq := rfl
      sz_eq := rfl
      len_le := by
        dsimp only []
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) hp.orig_bd)
      get_ok := fun _ hi => by simp [g0] at hi
    }, ?_, ?_⟩
  }
  · rcases hex : execFraigSteps fuel (prob.orig.A + 1 + prob.orig.nodes.size) origGates
        prob.outs _ steps with _ | st'
    · rw [hex] at hver; cases hver
    rw [hex] at hver
    exact (execFraigSteps_ok hp horig steps hinv0 hex).out_sound hver
  · intro nd hnd
    dsimp only at hnd ⊢
    unfold fraigSubstNode
    by_cases h0 : nd = 0
    · subst h0; exact LitWf.zero g0
    · rw [nat_beq_false_fraig h0]
      have hn : ¬ prob.orig.A < nd := by omega
      have hblt : Nat.blt prob.orig.A nd = false := by
        cases hc : Nat.blt prob.orig.A nd
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) hn
      rw [hblt]; dsimp only
      have h2 : 2 * nd < 2 ^ 32 := by
        have := hp.orig_bd; unfold cecMaxNodes at this; omega
      unfold LitWf
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2,
        show (1 : UInt32).toNat = 1 from rfl, show 1 % 32 = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
      dsimp only [g0]; omega
  · intro nd hnd ρ
    dsimp only at hnd ⊢
    unfold fraigSubstNode
    by_cases h0 : nd = 0
    · subst h0; dsimp only
      rw [Aig.evalLit_zero, Aig.evalNode_zero]
    · rw [nat_beq_false_fraig h0]
      have hn : ¬ prob.orig.A < nd := by omega
      have hblt : Nat.blt prob.orig.A nd = false := by
        cases hc : Nat.blt prob.orig.A nd
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) hn
      rw [hblt]; dsimp only
      have h2 : 2 * nd < 2 ^ 32 := by
        have := hp.orig_bd; unfold cecMaxNodes at this; omega
      rw [evalNode_ofNat2_eq h2, Aig.evalNode_atom g0 ρ (by omega) (by dsimp only [g0]; omega),
        Aig.evalNode_atom prob.orig ρ (by omega) (by omega)]

/-- Top-level zero-custom-axiom kernel reflection theorem (`<= std3`):
`verifyBvpFraig fuel ws steps = true` + `BVProg.parseWords ws = some e` implies `e.Unsat`! -/
theorem unsat_of_verifyBvpFraig (fuel : Nat) (ws : List Nat) (steps : List FraigStep)
    (e : BVLogicalExpr)
    (hver : verifyBvpFraig fuel ws steps = true)
    (hparse : BVProg.parseWords ws = some e) :
    e.Unsat := by
  unfold verifyBvpFraig at hver
  rcases hb : blastWordsToCecProb ws with _ | prob
  · rw [hb] at hver; cases hver
  rw [hb] at hver
  obtain ⟨hpwf, hunsat⟩ := blastWordsToCecProb_sound hparse hb
  exact hunsat (verifyCecFraig_sound hpwf hver)

/-- Direct byte-level `cecCheckWith` + `refuteLocalCnf` verifier (`<= std3`). -/
def verifyBvpCec (fuel : Nat) (ws : List Nat) (hintsBytes : List UInt8) : Bool :=
  match blastWordsToCecProb ws with
  | none => false
  | some p =>
    cecCheckWith (refuteLocalCnf fuel) (fun _ _ _ => false)
      (encodeCecProbOf p) hintsBytes == cecAccept

/-- Top-level zero-custom-axiom byte-level `CEC2`/`CEH2` reflection theorem (`<= std3`). -/
theorem unsat_of_verifyBvpCec (fuel : Nat) (ws : List Nat) (hintsBytes : List UInt8)
    (e : BVLogicalExpr)
    (hver : verifyBvpCec fuel ws hintsBytes = true)
    (hparse : BVProg.parseWords ws = some e) :
    e.Unsat := by
  unfold verifyBvpCec at hver
  rcases hb : blastWordsToCecProb ws with _ | p
  · rw [hb] at hver; cases hver
  rw [hb] at hver
  have hacc : cecCheckWith (refuteLocalCnf fuel) (fun _ _ _ => false)
      (encodeCecProbOf p) hintsBytes = cecAccept := beq_iff_eq.mp hver
  obtain ⟨p', hp', _, hmeq⟩ :=
    cecCheckWith_accept_sound (refuteLocalCnf_sound fuel) falseCutArtOracle_sound hacc
  exact unsat_of_bvp_cec_prob ws e p hparse hb ⟨p', hp', hmeq⟩

/-- Observation proposition minted by `_leanqbe.cec_check.ax` when verified `cec_check_bytes`
accepts `encodeCecProbOf p` for `blastWordsToCecProb ws = some p`. -/
def BvpCecAccepted (ws : List Nat) : Prop :=
  ∃ p, blastWordsToCecProb ws = some p ∧
    ∃ p', parseCecProb (encodeCecProbOf p) = some p' ∧ MiterEquiv p'.toMiter

/-- Close `e.Unsat` from `BvpCecAccepted ws` and `BVProg.parseWords ws = some e` (`<= std3`). -/
theorem unsat_of_bvpCecAccepted (ws : List Nat) (e : BVLogicalExpr)
    (hcec : BvpCecAccepted ws) (hparse : BVProg.parseWords ws = some e) :
    e.Unsat :=
  unsat_of_bvp_cec_words ws e hcec hparse

/-- Shared `T2a` observation proposition minted by `_leanqbe.arisca_check.ax` when verified
`arisca_check_bytes` accepts `encodeAigerSeq gSeq` (`SPEC_MITER = 2#32`). -/
def BvpAriscaMiterAccepted (ws : List Nat) : Prop :=
  ∃ gSeq : AigerSeq, blastWordsToAigerMiter ws = some gSeq ∧
    ∃ ga : LeanQbe.T.Examples.Arisca.Aig,
      LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq gSeq).map UInt8.toNat) = some ga ∧
      LeanQbe.T.Examples.Arisca.Spec.ariscaCircuitProp 2#32 ga

/-- Close `e.Unsat` from `BvpAriscaMiterAccepted ws` and `BVProg.parseWords ws = some e`
(`<= std3`). -/
theorem unsat_of_bvpAriscaMiterAccepted (ws : List Nat) (e : BVLogicalExpr)
    (har : BvpAriscaMiterAccepted ws) (hparse : BVProg.parseWords ws = some e) :
    e.Unsat :=
  unsat_of_bvp_arisca_words ws e har hparse

end
end LeanQbe.T.Examples.Cec
