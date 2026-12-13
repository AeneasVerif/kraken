/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Std.Internal.Sat.CNF
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Model.Strash
import LeanQbe.T.Examples.Cec.Model.ConeTseitin
import LeanQbe.T.Examples.Cec.Model.Checker
import LeanQbe.T.Native.Std3Guard
meta import Std.Internal.Sat.CNF
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.Cec.Ref.Miter
meta import LeanQbe.T.Examples.Cec.Ref.Wire
meta import LeanQbe.T.Examples.Cec.Model.Strash
meta import LeanQbe.T.Examples.Cec.Model.ConeTseitin
meta import LeanQbe.T.Examples.Cec.Model.Checker
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Unit Tests & Axiom Audits for CEC v2 Stage M1a (`Cec.Ref.*` + `Cec.Model.*`)

Exercises:
1. Verified computable small-domain SAT (`smallCnfUnsat`) & cut-equivalence (`smallArtCheck`)
   oracles (`<= std3`), plus `trivialUnsatOracle` (`false`) for Tier-0 syntactic rules.
2. `CEC2` / `CEH2` parser round-trips and negative wire-format rejections (`ret = 0`).
3. Working-AIG `S0` (`s0Idem`, `s0ConstZero`, `s0StrashComm`, empty-hints) and `S1` (`s1Absorb`,
   `s1AssocEq` `flags=0` & `flags=1`, `s1AbsorbOut` non-zero miter root, `s1ArtCut` semantic
   cut rewrite, dirty `nodeToLocal` reuse without clearing).
4. Negative checks (bad cone ID, unsorted cone, out-of-order target, duplicate ART targets,
   non-equivalent miter, invalid CEX PI vector) and verified `ret = 10` CEX tests.
5. `#print axioms` verification (`<= std3`, `0` unsafe / `sorryAx`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecModelTest

open Std.Internal.Sat
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model

/-! ## 1. Verified Computable Small-Domain Test Oracles -/

private def assignOfMask (m v : Nat) : Bool :=
  (m / 2 ^ v) % 2 == 1

private def maskOf : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, α => (if α 0 then 1 else 0) + 2 * maskOf k (fun i => α (i + 1))

private theorem maskOf_lt (n : Nat) (α : Nat → Bool) : maskOf n α < 2 ^ n := by
  induction n generalizing α with
  | zero => simp [maskOf]
  | succ k ih =>
    have hk := ih (fun i => α (i + 1))
    rw [Nat.pow_succ']
    unfold maskOf
    cases α 0 <;> simp <;> omega

private theorem assignOfMask_maskOf (n : Nat) (α : Nat → Bool) (v : Nat) (hv : v < n) :
    assignOfMask (maskOf n α) v = α v := by
  induction n generalizing α v with
  | zero => cases hv
  | succ k ih =>
    cases v with
    | zero =>
      unfold assignOfMask maskOf
      simp only [Nat.pow_zero, Nat.div_one]
      cases α 0 <;> simp
    | succ w =>
      have hw : w < k := Nat.lt_of_succ_lt_succ hv
      unfold assignOfMask maskOf
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : ((if α 0 = true then 1 else 0) +
          2 * maskOf k (fun i => α (i + 1))) / 2 = maskOf k (fun i => α (i + 1)) := by
        cases α 0 <;> simp <;> omega
      rw [hdiv]
      exact ih (fun i => α (i + 1)) w hw

def clauseLitBoundOk (maxVars : Nat) (cl : CNF.Clause Nat) : Bool :=
  cl.atoms.all fun v => v < maxVars

def clauseEvalBool (α : Nat → Bool) (cl : CNF.Clause Nat) : Bool :=
  cl.literals.any fun lit => α lit.1 == lit.2

def cnfEvalBool (α : Nat → Bool) (c : CNF Nat) : Bool :=
  c.clauses.all (clauseEvalBool α)

/-- Exact brute-force CNF UNSAT checker up to `maxVars` variables (for small unit tests). -/
def smallCnfUnsat (maxVars : Nat) (c : CNF Nat) : Bool :=
  c.clauses.all (clauseLitBoundOk maxVars) &&
  (List.range (2 ^ maxVars)).all fun m => !(cnfEvalBool (assignOfMask m) c)

private theorem clauseEvalBool_sound (α : Nat → Bool) (cl : CNF.Clause Nat)
    (hsat : cl.Sat α) : clauseEvalBool α cl = true := by
  rw [CNF.Clause.sat_iff_exists_mem_eq] at hsat
  obtain ⟨lit, hmem, heq⟩ := hsat
  unfold clauseEvalBool
  exact List.any_eq_true.mpr ⟨lit, CNF.Clause.mem_literals_iff.mpr hmem, by simp [heq]⟩

private theorem cnfEvalBool_sound (α : Nat → Bool) (c : CNF Nat) (hsat : c.Sat α) :
    cnfEvalBool α c = true := by
  rw [CNF.sat_iff_all_mem_sat] at hsat
  unfold cnfEvalBool
  rw [Array.all_eq_true]
  intro i hi
  exact clauseEvalBool_sound α c.clauses[i]
    (hsat c.clauses[i] (CNF.Internal.mem_iff.mpr (Array.getElem_mem hi)))

private theorem clause_sat_agree (maxVars : Nat) (α β : Nat → Bool) (cl : CNF.Clause Nat)
    (hbd : clauseLitBoundOk maxVars cl = true)
    (hagree : ∀ v < maxVars, β v = α v) : cl.Sat α → cl.Sat β := by
  rw [CNF.Clause.sat_iff_exists_mem_eq, CNF.Clause.sat_iff_exists_mem_eq]
  rintro ⟨lit, hmem, heq⟩
  obtain ⟨i, hi, he⟩ := CNF.Clause.Internal.mem_iff_exists_getElem.mp hmem
  unfold clauseLitBoundOk at hbd
  rw [Array.all_eq_true] at hbd
  have hlt : lit.1 < maxVars := by
    have hbi := hbd i hi
    simp only [decide_eq_true_eq] at hbi
    rw [← he]
    exact hbi
  exact ⟨lit, hmem, by rw [hagree lit.1 hlt, heq]⟩

theorem smallCnfUnsat_sound (maxVars : Nat) : SatOracleSound (smallCnfUnsat maxVars) := by
  intro c h
  unfold smallCnfUnsat at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have h1 := Array.all_eq_true.mp h.1
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  let m := maskOf maxVars α
  have hm_lt : m < 2 ^ maxVars := maskOf_lt maxVars α
  have hagree : ∀ v < maxVars, assignOfMask m v = α v := assignOfMask_maskOf maxVars α
  have hsat_m : c.Sat (assignOfMask m) := by
    rw [CNF.sat_iff_all_mem_sat] at hsat ⊢
    intro cl hcl
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (CNF.Internal.mem_iff.mp hcl)
    exact clause_sat_agree maxVars α (assignOfMask m) c.clauses[i] (h1 i hi) hagree
      (hsat c.clauses[i] (CNF.Internal.mem_iff.mpr (Array.getElem_mem hi)))
  have hev : cnfEvalBool (assignOfMask m) c = true := cnfEvalBool_sound (assignOfMask m) c hsat_m
  have hfalse : cnfEvalBool (assignOfMask m) c = false := h.2 m hm_lt
  rw [hev] at hfalse
  cases hfalse

private def trivialUnsatOracle : SatOracle := fun _ => false

private theorem trivialUnsatOracle_sound : SatOracleSound trivialUnsatOracle :=
  fun _ h => by simp [trivialUnsatOracle] at h

private theorem aigEvalNode_agree (g : Aig) (hwf : g.Wf) (ρ₁ ρ₂ : Nat → Bool)
    (hρ : ∀ i ≤ g.A, ρ₁ i = ρ₂ i) :
    ∀ n < g.A + 1 + g.nodes.size, g.evalNode ρ₁ n = g.evalNode ρ₂ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [Aig.evalNode_zero, Aig.evalNode_zero]
    · by_cases ha : n ≤ g.A
      · rw [Aig.evalNode_atom g ρ₁ (by omega) ha, Aig.evalNode_atom g ρ₂ (by omega) ha, hρ n ha]
      · have hgt : g.A < n := Nat.lt_of_not_le ha
        have hidx : n - (g.A + 1) < g.nodes.size := by omega
        have hg := hwf (n - (g.A + 1)) hidx
        have h1 := ih (g.nodes[n - (g.A + 1)].1 >>> 1).toNat (by omega) (by omega)
        have h2 := ih (g.nodes[n - (g.A + 1)].2 >>> 1).toNat (by omega) (by omega)
        have hne : n = g.A + 1 + (n - (g.A + 1)) := by omega
        rw [hne, Aig.evalNode_gate hwf ρ₁ hidx, Aig.evalNode_gate hwf ρ₂ hidx]
        unfold Aig.evalLit
        rw [h1, h2]

private theorem aigEvalLit_agree (g : Aig) (hwf : g.Wf) (ρ₁ ρ₂ : Nat → Bool)
    (hρ : ∀ i ≤ g.A, ρ₁ i = ρ₂ i) {l : UInt32} (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    g.evalLit ρ₁ l = g.evalLit ρ₂ l := by
  unfold Aig.evalLit
  rw [aigEvalNode_agree g hwf ρ₁ ρ₂ hρ (l >>> 1).toNat hl]

def cutPairsMatchVals (vals : Array Bool) : List UInt32 → List UInt32 → Bool
  | [], [] => true
  | l :: ls, r :: rs =>
    (Aig.evalLitIn vals l == Aig.evalLitIn vals r) && cutPairsMatchVals vals ls rs
  | _, _ => false

/-- Exact semantic cut-cone oracle for `g.A ≤ maxAtoms` (for testing `EQUIV_ART_CUT`). -/
def smallArtCheck (maxAtoms : Nat) : CutArtOracle :=
  fun g lhs rhs =>
    (g.A ≤ maxAtoms) &&
    (lhs.length == rhs.length) &&
    (List.range (2 ^ (g.A + 1))).all fun m =>
      cutPairsMatchVals (g.evalNodes (assignOfMask m)) lhs rhs

private theorem cutPairsMatchVals_sound (g : Aig) (ρ : Nat → Bool) (lhs rhs : List UInt32)
    (hlen : lhs.length = rhs.length)
    (h : cutPairsMatchVals (g.evalNodes ρ) lhs rhs = true) :
    ∀ j (hj : j < lhs.length), g.evalLit ρ lhs[j] = g.evalLit ρ (rhs[j]'(hlen ▸ hj)) := by
  induction lhs generalizing rhs with
  | nil => intro j hj; cases hj
  | cons l ls ih =>
    cases rhs with
    | nil => simp at hlen
    | cons r rs =>
      unfold cutPairsMatchVals at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro j hj
      cases j with
      | zero => exact h.1
      | succ k => exact ih rs hlen h.2 k (Nat.lt_of_succ_lt_succ hj)

theorem smallArtCheck_sound (maxAtoms : Nat) : CutArtOracleSound (smallArtCheck maxAtoms) := by
  intro g hwf lhs rhs _ hlen _ hlb hrb hok j hj ρ
  unfold smallArtCheck at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  let m := maskOf (g.A + 1) ρ
  have hm_lt : m < 2 ^ (g.A + 1) := maskOf_lt (g.A + 1) ρ
  have hagree : ∀ i ≤ g.A, assignOfMask m i = ρ i := fun i hi =>
    assignOfMask_maskOf (g.A + 1) ρ i (Nat.lt_succ_of_le hi)
  have hmatch := cutPairsMatchVals_sound g (assignOfMask m) lhs rhs hlen (hok.2 m hm_lt) j hj
  have hl_mem := List.getElem_mem hj
  have hr_mem := List.getElem_mem (hlen ▸ hj)
  rw [← aigEvalLit_agree g hwf (assignOfMask m) ρ hagree (hlb _ hl_mem),
    ← aigEvalLit_agree g hwf (assignOfMask m) ρ hagree (hrb _ hr_mem)]
  exact hmatch

/-! ## 2. Wire Format & Fixture Definitions -/

private def sat8 : SatOracle := smallCnfUnsat 8
private def art6 : CutArtOracle := smallArtCheck 6

private theorem sat8_sound : SatOracleSound sat8 := smallCnfUnsat_sound 8
private theorem art6_sound : CutArtOracleSound art6 := smallArtCheck_sound 6

-- `S0`: `(x ∧ x)` vs `x`
private def s0IdemProb : List UInt8 :=
  encodeCecProb 1 [(2, 2)] [(4, 2)]

-- `S0`: `(x ∧ ¬x)` vs `false`
private def s0ConstZeroProb : List UInt8 :=
  encodeCecProb 1 [(2, 3)] [(4, 0)]

-- `S0`: `(a ∧ b)` vs `(b ∧ a)`
private def s0StrashCommProb : List UInt8 :=
  encodeCecProb 2 [(2, 4), (4, 2)] [(6, 8)]

-- `S1`: `a ∧ (a ∨ b)` vs `a` (`nPi = 2`, gate 3 = `¬a ∧ ¬b`, gate 4 = `a ∧ ¬gate3`)
private def s1AbsorbProb : List UInt8 :=
  encodeCecProb 2 [(3, 5), (2, 7)] [(8, 2)]

-- `S1`: `(a ∧ b) ∧ c` vs `a ∧ (b ∧ c)` (`nPi = 3`, gates 4..7)
private def s1AssocProb : List UInt8 :=
  encodeCecProb 3 [(2, 4), (8, 6), (4, 6), (2, 12)] [(10, 14)]

-- Non-equivalent: `a ∧ b` vs `a` (`nPi = 2`, gate 3 = `a ∧ b`)
private def s1NonEquivProb : List UInt8 :=
  encodeCecProb 2 [(2, 4)] [(6, 2)]

-- Multi-PI non-equivalent: `(a ∧ b) ∧ c` vs `a ∨ b`
private def s1MultiPiNonEquivProb : List UInt8 :=
  encodeCecProb 3 [(2, 4), (8, 6), (3, 5)] [(10, 13)]

/-! ## 3. Unit Tests (`#guard`) -/

-- Wire round-trips (`CEC2` + `CEH2`)
#guard (parseCecProb s0IdemProb).isSome == true
#guard (parseCecProb s1AssocProb).map (fun p => (p.orig.A, p.orig.nodes.size, p.outs)) ==
  some (3, 4, [(10, 14)])
#guard parseCecHints (encodeCecHints [.strash 8, .equivSat 7 10 0 [4, 5, 6, 7], .outputSat []]) ==
  some [.strash 8, .equivSat 7 10 0 [4, 5, 6, 7], .outputSat []]
#guard parseCecHints (encodeCecHints [
    .strash 8,
    .equivArtCut [14] [10] [1, 2, 3] [4, 5, 6, 7] [7],
    .outputSat [],
    .cexPi #[1, 2]
  ]) == some [
    .strash 8,
    .equivArtCut [14] [10] [1, 2, 3] [4, 5, 6, 7] [7],
    .outputSat [],
    .cexPi #[1, 2]
  ]

-- Negative wire format rejections (`cecReject = 0`)
#guard (parseCecProb []).isNone == true
#guard cecCheckWith trivialUnsatOracle art6 [] [] == cecReject
#guard cecCheckWith trivialUnsatOracle art6 (u32sLE [0x11223344, 2, 1, 0, 1, 2, 2]) [] == cecReject
#guard cecCheckWith trivialUnsatOracle art6 (u32sLE [cec2Magic.toNat, 1, 1, 0, 1, 2, 2]) [] ==
  cecReject
#guard cecCheckWith trivialUnsatOracle art6 (s0IdemProb.take (s0IdemProb.length - 1)) [] ==
  cecReject
#guard cecCheckWith trivialUnsatOracle art6 (s0IdemProb ++ [0]) [] == cecReject
#guard cecCheckWith trivialUnsatOracle art6 (encodeCecProb 1 [] []) [] == cecReject
#guard cecCheckWith trivialUnsatOracle art6 (encodeCecProb 1 [(4, 2)] [(2, 2)]) [] == cecReject
#guard cecCheckWith trivialUnsatOracle art6 (encodeCecProb 1 [(2, 2)] [(6, 2)]) [] == cecReject
#guard parseCecHints (u32sLE [0xdeadbeef, 0]) == none
#guard parseCecHints (encodeCecHints [.strash 3] ++ [0]) == none
#guard parseCecHints (u32sLE [ceh2Magic.toNat, 1, 99, 4, 0]) == none
#guard parseCecHints (u32sLE [ceh2Magic.toNat, 1, cecOpStrash.toNat, 8, 3, 0]) == none

-- Positive `S0` tests (empty hints + Tier-0 `trivialUnsatOracle`)
#guard cecCheckWith trivialUnsatOracle art6 s0IdemProb [] == cecAccept
#guard cecCheckWith trivialUnsatOracle art6 s0IdemProb
  (encodeCecHints [.strash 3, .outputSat []]) == cecAccept
#guard cecCheckWith trivialUnsatOracle art6 s0ConstZeroProb [] == cecAccept
#guard cecCheckWith trivialUnsatOracle art6 s0StrashCommProb [] == cecAccept

-- Positive `S1` tests (working-AIG `equivSat` flags=0/1, non-zero `outputSat`, empty hints, ART)
private def s1AbsorbHints : List UInt8 :=
  encodeCecHints [.strash 5, .equivSat 4 2 0 [3, 4], .outputSat []]

private def s1AbsorbOutHints : List UInt8 :=
  encodeCecHints [.strash 5, .outputSat [3, 4, 5, 6, 7]]

private def s1AssocEqFlags0Hints : List UInt8 :=
  encodeCecHints [.strash 8, .equivSat 7 10 0 [4, 5, 6, 7], .outputSat []]

private def s1AssocEqFlags1Hints : List UInt8 :=
  encodeCecHints [.strash 8, .equivSat 7 10 1 [4, 5, 6, 7], .outputSat []]

private def s1AssocArtHints : List UInt8 :=
  encodeCecHints [
    .strash 8,
    .equivArtCut [14] [10] [1, 2, 3] [4, 5, 6, 7] [7],
    .outputSat []
  ]

#guard cecCheckWith sat8 art6 s1AbsorbProb s1AbsorbHints == cecAccept
#guard cecCheckWith sat8 art6 s1AbsorbProb s1AbsorbOutHints == cecAccept
#guard cecCheckWith sat8 art6 s1AbsorbProb [] == cecAccept
#guard cecCheckWith sat8 art6 s1AssocProb s1AssocEqFlags0Hints == cecAccept
#guard cecCheckWith sat8 art6 s1AssocProb s1AssocEqFlags1Hints == cecAccept
#guard cecCheckWith trivialUnsatOracle art6 s1AssocProb s1AssocArtHints == cecAccept

-- Incremental strash + `equivSat` interleaved with strash
private def s1InterleavedHints : List UInt8 :=
  encodeCecHints [
    .strash 5,
    .equivSat 4 2 0 [3, 4],
    .outputSat []
  ]

#guard cecCheckWith sat8 art6 s1AbsorbProb s1InterleavedHints == cecAccept

-- Negative semantic & soundness checks (`cecReject = 0`)
#guard cecCheckWith sat8 art6 s1NonEquivProb [] == cecReject
#guard cecCheckWith sat8 art6 s1NonEquivProb
  (encodeCecHints [.strash 4, .outputSat [3, 4, 5, 6]]) == cecReject
#guard cecCheckWith sat8 art6 s1AbsorbProb
  (encodeCecHints [.strash 5, .equivSat 4 2 0 [3, 4, 99], .outputSat []]) == cecReject
#guard cecCheckWith sat8 art6 s1AbsorbProb
  (encodeCecHints [.strash 5, .equivSat 4 2 0 [4, 3], .outputSat []]) == cecReject
#guard cecCheckWith sat8 art6 s1AbsorbProb
  (encodeCecHints [.strash 4, .equivSat 4 2 0 [3, 4], .strash 5, .outputSat []]) == cecReject
#guard cecCheckWith sat8 art6 s1AssocProb (encodeCecHints [
    .strash 8,
    .equivArtCut [14, 14] [10, 10] [] [] [7, 7],
    .outputSat []
  ]) == cecReject

-- Verified `ret = 10` counterexample tests (`cexPi`) & bad-CEX rejections (`0`)
#guard cecCheckWith trivialUnsatOracle art6 s1NonEquivProb
  (encodeCecHints [.cexPi #[1]]) == cecSat
#guard cecCheckWith trivialUnsatOracle art6 s1NonEquivProb
  (encodeCecHints [.strash 4, .cexPi #[1]]) == cecSat
#guard cecCheckWith trivialUnsatOracle art6 s1MultiPiNonEquivProb
  (encodeCecHints [.cexPi #[1]]) == cecSat
#guard cecCheckWith trivialUnsatOracle art6 s1NonEquivProb
  (encodeCecHints [.cexPi #[0]]) == cecReject
#guard cecCheckWith trivialUnsatOracle art6 s1NonEquivProb
  (encodeCecHints [.cexPi #[3]]) == cecReject
#guard cecCheckWith trivialUnsatOracle art6 s1AbsorbProb
  (encodeCecHints [.cexPi #[1]]) == cecReject

-- Dirty `nodeToLocal` array reuse across queries (no zeroing!) & DIMACS output sanity
private def absorbWorkAig : Aig :=
  { A := 2, nodes := #[(3, 5), (2, 7)] }

private def dirtyMapGarbage : Array Nat :=
  Array.replicate 16 999

#guard match checkConeEquivSat sat8 absorbWorkAig dirtyMapGarbage [3, 4] 8 2 with
  | none => false
  | some dm1 =>
    (checkConeEquivSat sat8 absorbWorkAig dm1 [3, 4] 8 2).isSome

#guard
  let st := mapEquivCone absorbWorkAig dirtyMapGarbage [3, 4] 8 2
  let cnf := equivDimacsCnf absorbWorkAig st.nodeToLocal [3, 4] 8 2
  cnf.clauses.size == 8 && !(LeanQbe.T.Examples.LratBytes.encodeDimacs cnf).isEmpty

-- All 8 `Ceh2Op` constructors round-trip through `parseCecHints` and `parseCecHintsFast`
#guard
  let ops : List Ceh2Op := [
    .strash 8,
    .equivSat 7 10 1 [4, 5, 6],
    .equivArtCut [14] [10] [1, 2] [4, 5] [7],
    .outputSat [4, 5, 6],
    .cexPi #[1, 2, 3],
    .equivSim 7 10 0 [1, 2] [4, 5],
    .reStrash [3, 4, 5],
    .equivArtCutAux 1 [14] [10] [1] [4] [2, 4] [2, 4] [7]
  ]
  let bytes := encodeCecHints ops
  parseCecHints bytes == some ops && parseCecHintsFast bytes == some ops

/-! ## 4. `O(N)` 100k-Byte Wire Parsing Regression Test (`ByteArray`-Backed `*Fast`) -/

#eval show IO Unit from do
  -- Bounded-buffer runtime parity between `List` spec decoders and `ByteArray`-backed `*Fast`
  -- decoders (full equality is kernel-proven by `parseCecProb_csimp` / `parseCecHints_csimp`)
  let smallGates : List (Nat × Nat) := List.replicate 256 (2, 4)
  let smallOutLit : Nat := 2 * (2 + 256)
  let smallProbBytes : List UInt8 := encodeCecProb 2 smallGates [(smallOutLit, smallOutLit)]
  match parseCecProb smallProbBytes, parseCecProbFast smallProbBytes with
  | some pSpec, some pFast =>
    if pSpec.orig.A != pFast.orig.A || pSpec.orig.nodes != pFast.orig.nodes ||
        pSpec.outs != pFast.outs then
      throw <| IO.userError "bounded parseCecProb != parseCecProbFast"
  | _, _ => throw <| IO.userError "bounded parseCecProb or parseCecProbFast returned none"

  let smallOpsMany : List Ceh2Op := (List.range 256).map fun i => .strash (i + 3)
  let smallHintsManyBytes : List UInt8 := encodeCecHints smallOpsMany
  if parseCecHints smallHintsManyBytes != some smallOpsMany ||
      parseCecHintsFast smallHintsManyBytes != some smallOpsMany then
    throw <| IO.userError "bounded multi-record parseCecHints != parseCecHintsFast"

  let smallOpsBig : List Ceh2Op := [.outputSat (List.range 512)]
  let smallHintsBigBytes : List UInt8 := encodeCecHints smallOpsBig
  if parseCecHints smallHintsBigBytes != some smallOpsBig ||
      parseCecHintsFast smallHintsBigBytes != some smallOpsBig then
    throw <| IO.userError "bounded large-payload parseCecHints != parseCecHintsFast"

  -- Synthetic 100,028-byte `CEC2` problem buffer (12,500 topological AND gates)
  let nGates : Nat := 12500
  let gates : List (Nat × Nat) := List.replicate nGates (2, 4)
  let outLit : Nat := 2 * (2 + nGates)
  let probBytes : List UInt8 := encodeCecProb 2 gates [(outLit, outLit)]
  if probBytes.length < 100000 then
    throw <| IO.userError s!"expected >= 100000 CEC2 bytes, got {probBytes.length}"
  let mut resProbFast : Option CecProb := none
  let t0f ← IO.monoNanosNow
  for _ in [0:1] do
    resProbFast := parseCecProbFast probBytes
  let t1f ← IO.monoNanosNow
  let probFastMs := (t1f - t0f).toFloat / 1000000.0
  match resProbFast with
  | some pFast =>
    if pFast.orig.A != 2 || pFast.orig.nodes.size != nGates ||
        pFast.outs != [(UInt32.ofNat outLit, UInt32.ofNat outLit)] then
      throw <| IO.userError "100k-byte parseCecProbFast decoded unexpected structure"
  | none => throw <| IO.userError "100k-byte parseCecProbFast returned none"

  -- Synthetic 102,008-byte multi-record `CEH2` hints buffer (8,500 `.strash` records)
  let nOps : Nat := 8500
  let opsMany : List Ceh2Op := (List.range nOps).map fun i => .strash (i + 3)
  let hintsManyBytes : List UInt8 := encodeCecHints opsMany
  if hintsManyBytes.length < 100000 then
    throw <| IO.userError
      s!"expected >= 100000 multi-op CEH2 bytes, got {hintsManyBytes.length}"
  let mut resMany : Option (List Ceh2Op) := none
  let t2 ← IO.monoNanosNow
  for _ in [0:1] do
    resMany := parseCecHintsFast hintsManyBytes
  let t3 ← IO.monoNanosNow
  let manyMs := (t3 - t2).toFloat / 1000000.0
  if resMany != some opsMany then
    throw <| IO.userError "100k-byte multi-record parseCecHintsFast mismatch"

  -- Synthetic 100,020-byte single-record `CEH2` hints buffer (25,000-entry `.outputSat` cone)
  let coneBig : List Nat := List.range 25000
  let opsBig : List Ceh2Op := [.outputSat coneBig]
  let hintsBigBytes : List UInt8 := encodeCecHints opsBig
  if hintsBigBytes.length < 100000 then
    throw <| IO.userError
      s!"expected >= 100000 single-op CEH2 bytes, got {hintsBigBytes.length}"
  let mut resBig : Option (List Ceh2Op) := none
  let t4 ← IO.monoNanosNow
  for _ in [0:1] do
    resBig := parseCecHintsFast hintsBigBytes
  let t5 ← IO.monoNanosNow
  let bigMs := (t5 - t4).toFloat / 1000000.0
  if resBig != some opsBig then
    throw <| IO.userError "100k-byte large-payload parseCecHintsFast mismatch"

  -- Guard against O(N^2) regression (O(N) finishes in ~40-130ms in VM; O(N^2) takes seconds)
  let maxMs : Float := 1000.0
  if probFastMs > maxMs || manyMs > maxMs || bigMs > maxMs then
    throw <| IO.userError <|
      s!"100k-byte wire regression: fast={probFastMs}ms many={manyMs}ms big={bigMs}ms"
  IO.println s!"CecModelTest 100k-byte wire O(N) PASS: CEC2({probBytes.length}B)={probFastMs}ms, \
    CEH2-many({hintsManyBytes.length}B)={manyMs}ms, \
    CEH2-big({hintsBigBytes.length}B)={bigMs}ms"

/-! ## 5. `#print axioms` & `#assert_std3` Audit (`<= std3`, `0` unsafe / `sorryAx`) -/

#assert_std3 LeanQbe.T.Examples.Cec.Model.rd32LEBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.rd32ListBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.rdNatListBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseGatesBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseOutPairsBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCecProbBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCeh2PayloadBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCeh2OpsAuxBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCecHintsBA_eq
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCecProb_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCecHints_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.rd32List_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.rdNatList_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseGates_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseOutPairs_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCeh2OpsAux_csimp
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCecProb_wf
#assert_std3 LeanQbe.T.Examples.Cec.Model.cecCheckWith_domain
#assert_std3 LeanQbe.T.Examples.Cec.Model.cecCheckWith_accept_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.cecCheckWith_sat_sound
#assert_std3 smallCnfUnsat_sound
#assert_std3 smallArtCheck_sound
#assert_std3 trivialUnsatOracle_sound

#assert_std3 LeanQbe.T.Examples.Cec.Model.strashStep_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.strashRange_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.substUpdate_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.substUpdateList_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.foldMiterXor_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.mapEquivCone_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.mapOutputCone_ok
#assert_std3 LeanQbe.T.Examples.Cec.Model.equivLocalCnf0_unsat_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.miterLocalCnf0_unsat_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.equivDimacsCnf_unsat_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.miterDimacsCnf_unsat_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.validDimacs_equivDimacsCnf
#assert_std3 LeanQbe.T.Examples.Cec.Model.validDimacs_miterDimacsCnf
#assert_std3 LeanQbe.T.Examples.Cec.Model.parseCecProb_wf
#assert_std3 LeanQbe.T.Examples.Cec.Model.checkConeEquivSat_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.checkConeOutputSat_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.cecCheckWith_domain
#assert_std3 LeanQbe.T.Examples.Cec.Model.cecCheckWith_accept_sound
#assert_std3 LeanQbe.T.Examples.Cec.Model.cecCheckWith_sat_sound
#assert_std3 smallCnfUnsat_sound
#assert_std3 smallArtCheck_sound
#assert_std3 trivialUnsatOracle_sound

end LeanQbeTest.T.CecModelTest
