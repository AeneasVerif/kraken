/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Model.Strash
public import LeanQbe.T.Examples.Cec.Model.Checker
public import LeanQbe.T.Examples.Cec.Seq.Aiger

/-!
# Verified Local-Cone DPLL `SatOracle` & Checked AIG Bit-Vector Operators (`Cec.BvAigOps`)

Pure `<= std3` (`0` C0/WP/Proof imports, `0` `@[irreducible]` `HashMap` caches) building blocks
for `Cec.BvAigBridge`:
1. **`refuteLocalCnf` (`SatOracle`)**: fuel-bounded unit-propagating DPLL/RUP refuter over
   `Std.Sat.CNF Nat` with `refuteLocalCnf_sound : SatOracleSound (refuteLocalCnf fuel)`.
2. **`BlastAigWf` & Checked Gate Primitives**: `mkAndChecked`, `mkOrChecked`, `mkXorChecked`,
   `mkBeqChecked`, `mkIteChecked` maintaining `g.Wf`, sorted gate operands (`l ≤ r`), and
   `g.A + 1 + g.nodes.size ≤ aigerMaxM` automatically.
3. **Complete Verified Bit-Vector AIG Operators**: all bitwise, shift/rotate, arithmetic
   (`add`, `sub`/`ult`, `mul`, `udiv`, `umod`), and bit-counting (`clz`, `cpop`) circuits over
   `Bitblast.Ref.Aig` matching `Std.Tactic.BVDecide.BVExpr` semantics bit-for-bit.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec

open Std.Sat
open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Verified Fuel-Bounded Unit-Propagating DPLL `SatOracle` (`refuteLocalCnf`) -/

/-- Simplify a literal-list clause under assignment `v ↦ val`:
returns `none` if satisfied (`(v, val) ∈ cl`), else removes falsified literals `(v, !val)`. -/
def assignClause (v : Nat) (val : Bool) (cl : List (Nat × Bool)) :
    Option (List (Nat × Bool)) :=
  if cl.any (fun l => l.1 == v && l.2 == val) then
    none
  else
    some (cl.filter fun l => !(l.1 == v && l.2 == !val))

/-- Propagate `v ↦ val` across a list of clauses. -/
def assignClauses (v : Nat) (val : Bool) (cs : List (List (Nat × Bool))) :
    List (List (Nat × Bool)) :=
  cs.filterMap (assignClause v val)

/-- Find the first unit clause `[lit]` in `cs`, if any. -/
def findUnitClause : List (List (Nat × Bool)) → Option (Nat × Bool)
  | [] => none
  | [lit] :: _ => some lit
  | _ :: rest => findUnitClause rest

/-- Fuel-bounded unit-propagating DPLL refuter returning `true` only when `cs` is UNSAT. -/
def dpllRefuteClauses : Nat → List (List (Nat × Bool)) → Bool
  | 0, cs => cs.any List.isEmpty
  | fuel + 1, cs =>
    if cs.any List.isEmpty then
      true
    else
      match findUnitClause cs with
      | some (v, val) => dpllRefuteClauses fuel (assignClauses v val cs)
      | none =>
        match cs with
        | [] => false
        | [] :: _ => true
        | ((v, _) :: _) :: _ =>
          dpllRefuteClauses fuel (assignClauses v true cs) &&
            dpllRefuteClauses fuel (assignClauses v false cs)

/-- Pure kernel-reducible `SatOracle` for `Cec.Model.Checker.cecCheckWith`. -/
def refuteLocalCnf (fuel : Nat) (cnf : CNF Nat) : Bool :=
  dpllRefuteClauses fuel (cnf.clauses.toList.map CNF.Clause.literals)

private def ClausesSat (α : Nat → Bool) (cs : List (List (Nat × Bool))) : Prop :=
  ∀ cl ∈ cs, ∃ l ∈ cl, α l.1 = l.2

private theorem assignClause_sat {α : Nat → Bool} {v : Nat} {val : Bool}
    {cl cl' : List (Nat × Bool)} (hα : α v = val)
    (hcl : ∃ l ∈ cl, α l.1 = l.2) (has : assignClause v val cl = some cl') :
    ∃ l ∈ cl', α l.1 = l.2 := by
  unfold assignClause at has
  split at has
  · simp at has
  · simp only [Option.some.injEq] at has
    subst has
    obtain ⟨l, hl, hev⟩ := hcl
    refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hev⟩
    cases hv : (l.1 == v)
    · simp
    · have hveq : l.1 = v := beq_iff_eq.mp hv
      subst hveq
      rw [hα] at hev
      subst hev
      simp

private theorem assignClauses_sat {α : Nat → Bool} {v : Nat} {val : Bool}
    {cs : List (List (Nat × Bool))} (hα : α v = val) (hcs : ClausesSat α cs) :
    ClausesSat α (assignClauses v val cs) := by
  intro cl' hmem
  obtain ⟨cl, hcl, has⟩ := List.mem_filterMap.mp hmem
  exact assignClause_sat hα (hcs cl hcl) has

private theorem findUnitClause_sat {α : Nat → Bool} {cs : List (List (Nat × Bool))}
    {v : Nat} {val : Bool} (hcs : ClausesSat α cs)
    (hu : findUnitClause cs = some (v, val)) : α v = val := by
  induction cs with
  | nil => simp [findUnitClause] at hu
  | cons cl rest ih =>
    rcases cl with _ | ⟨l0, _ | ⟨l1, tl⟩⟩
    · exact ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hu
    · simp only [findUnitClause, Option.some.injEq] at hu
      subst hu
      obtain ⟨l, hl, hev⟩ := hcs [(v, val)] (List.mem_cons_self ..)
      simp only [List.mem_singleton] at hl
      subst hl
      exact hev
    · exact ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hu

private theorem not_clausesSat_of_any_empty {α : Nat → Bool} {cs : List (List (Nat × Bool))}
    (he : cs.any List.isEmpty = true) (hcs : ClausesSat α cs) : False := by
  obtain ⟨cl, hcl, hem⟩ := List.any_eq_true.mp he
  have hnil : cl = [] := List.isEmpty_iff.mp hem
  subst hnil
  obtain ⟨_, hmem, _⟩ := hcs [] hcl
  cases hmem

private theorem dpllRefuteClauses_sound :
    ∀ (fuel : Nat) (cs : List (List (Nat × Bool))) (α : Nat → Bool),
      dpllRefuteClauses fuel cs = true → ¬ ClausesSat α cs
  | 0, cs, α, h, hsat => not_clausesSat_of_any_empty h hsat
  | fuel + 1, cs, α, h, hsat => by
    unfold dpllRefuteClauses at h
    by_cases hem : cs.any List.isEmpty = true
    · exact not_clausesSat_of_any_empty hem hsat
    · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
      rcases hu : findUnitClause cs with _ | ⟨v, val⟩
      · simp only [hu] at h
        rcases cs with _ | ⟨cl0, rest⟩
        · simp at h
        · rcases cl0 with _ | ⟨⟨v, b0⟩, tl⟩
          · obtain ⟨_, hmem, _⟩ := hsat [] (List.mem_cons_self ..)
            cases hmem
          · simp only [Bool.and_eq_true] at h
            cases hα : α v
            · exact dpllRefuteClauses_sound fuel (assignClauses v false (((v, b0) :: tl) :: rest))
                α h.2 (assignClauses_sat hα hsat)
            · exact dpllRefuteClauses_sound fuel (assignClauses v true (((v, b0) :: tl) :: rest))
                α h.1 (assignClauses_sat hα hsat)
      · simp only [hu] at h
        have hα := findUnitClause_sat hsat hu
        exact dpllRefuteClauses_sound fuel (assignClauses v val cs) α h
          (assignClauses_sat hα hsat)

/-- `refuteLocalCnf fuel` is a sound `SatOracle` (`<= std3`) for every `fuel : Nat`. -/
theorem refuteLocalCnf_sound (fuel : Nat) : SatOracleSound (refuteLocalCnf fuel) := by
  intro cnf href α
  by_cases hsat : CNF.eval α cnf = true
  · exfalso
    have hsat' : CNF.Sat α cnf := hsat
    apply dpllRefuteClauses_sound fuel (cnf.clauses.toList.map CNF.Clause.literals) α href
    intro lits hlits
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hlits
    have hcl_mem : cl ∈ cnf := CNF.Internal.mem_iff.mpr (Array.mem_toList_iff.mp hcl)
    have hcl_sat := (CNF.sat_iff_all_mem_sat.mp hsat') cl hcl_mem
    obtain ⟨lit, hlit, hev⟩ := CNF.Clause.sat_iff_exists_mem_eq.mp hcl_sat
    exact ⟨lit, CNF.Clause.mem_literals_iff.mpr hlit, hev⟩
  · exact Bool.eq_false_iff.mpr hsat

/-- Trivial empty `CutArtOracle` (`false`) is unconditionally `CutArtOracleSound`. -/
theorem falseCutArtOracle_sound : CutArtOracleSound (fun _ _ _ => false) := by
  intro _ _ _ _ _ _ _ _ _ hf
  simp at hf

/-! ## 2. `BlastAigWf`, `LitWf`, `VecWf`, `VecEval`, & Checked Gate Primitives -/

/-- Structural well-formedness for an `Aig` suitable for both `CEC2` and `AigerSeq` emission:
topologically valid, canonical sorted gate operands (`l ≤ r`), and within `aigerMaxM`. -/
structure BlastAigWf (g : Aig) : Prop where
  wf : g.Wf
  sorted : ∀ i (hi : i < g.nodes.size), g.nodes[i].1.toNat ≤ g.nodes[i].2.toNat
  len_le : g.A + 1 + g.nodes.size ≤ aigerMaxM

/-- Literal node index is strictly within `g`. -/
def LitWf (g : Aig) (l : UInt32) : Prop :=
  (l >>> 1).toNat < g.A + 1 + g.nodes.size

/-- Vector of `w` literals in `g` is structurally well-formed. -/
structure VecWf (g : Aig) (w : Nat) (lits : Array UInt32) : Prop where
  sz : lits.size = w
  bd : ∀ j, j < w → LitWf g (lits.getD j 0)

/-- Vector `lits` evaluates bit-for-bit to `v : BitVec w` under atom valuation `ρ`. -/
def VecEval {w : Nat} (g : Aig) (ρ : Nat → Bool) (lits : Array UInt32) (v : BitVec w) : Prop :=
  ∀ j (_hj : j < w), g.evalLit ρ (lits.getD j 0) = v.getLsbD j

theorem LitWf.zero (g : Aig) : LitWf g 0 := by
  unfold LitWf; simp; omega

theorem LitWf.one (g : Aig) : LitWf g 1 := by
  unfold LitWf; simp; omega

theorem LitWf.xor1 {g : Aig} {l : UInt32} (hl : LitWf g l) : LitWf g (l ^^^ 1) := by
  unfold LitWf at hl ⊢
  rwa [u32_lsr1_xor1]

theorem LitWf.extend {g g' : Aig} {l : UInt32} (hext : g ≤ g') (hl : LitWf g l) : LitWf g' l := by
  unfold LitWf at hl ⊢
  have h1 := hext.1; have h2 := hext.2.1; omega

theorem VecWf.extend {g g' : Aig} {w : Nat} {lits : Array UInt32}
    (hext : g ≤ g') (hv : VecWf g w lits) : VecWf g' w lits :=
  ⟨hv.sz, fun j hj => hv.bd j hj |>.extend hext⟩

theorem VecEval.extend {w : Nat} {g g' : Aig} {ρ : Nat → Bool} {lits : Array UInt32} {v : BitVec w}
    (hext : g ≤ g') (hwf : VecWf g w lits) (hev : VecEval g ρ lits v) :
    VecEval g' ρ lits v := by
  intro j hj
  rw [Aig.evalLit_extend_node hext (hwf.bd j hj)]
  exact hev j hj

/-- Checked canonical AND constructor (`l ≤ r`) enforcing `< aigerMaxM`. -/
def mkAndChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match Nat.blt (g.A + 1 + g.nodes.size) aigerMaxM with
  | true => some (aigMkAnd g a b none)
  | false => none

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
    have hsorted : ∀ i (hi : i < (aigMkAnd g a b none).1.nodes.size),
        (aigMkAnd g a b none).1.nodes[i].1.toNat ≤ (aigMkAnd g a b none).1.nodes[i].2.toNat := by
      unfold aigMkAnd
      split
      · exact hg.sorted
      · split
        · exact hg.sorted
        · split
          · exact hg.sorted
          · split
            · exact hg.sorted
            · split
              · exact hg.sorted
              · by_cases hgt : a > b
                · simp only [hgt, ↓reduceIte, Aig.pushNode]
                  intro i hi
                  simp only [Array.size_push] at hi
                  by_cases hi_lt : i < g.nodes.size
                  · simp only [Array.getElem_push_lt hi_lt]; exact hg.sorted i hi_lt
                  · have heq : i = g.nodes.size := by omega
                    subst heq; simp only [Array.getElem_push_eq]
                    exact Nat.le_of_lt hgt
                · simp only [hgt, ↓reduceIte, Aig.pushNode]
                  intro i hi
                  simp only [Array.size_push] at hi
                  by_cases hi_lt : i < g.nodes.size
                  · simp only [Array.getElem_push_lt hi_lt]; exact hg.sorted i hi_lt
                  · have heq : i = g.nodes.size := by omega
                    subst heq; simp only [Array.getElem_push_eq]
                    have hnot : ¬ b.toNat < a.toNat := hgt
                    omega
    have hA_eq : (aigMkAnd g a b none).1.A = g.A := hp.1.1.symm
    have hsz_le := hp.2.1
    exact ⟨hp.1,
      { wf := hp.2.2.1 hg.wf ha hb
        sorted := hsorted
        len_le := by omega },
      hp.2.2.2.1 ha hb h32,
      fun ρ => hp.2.2.2.2 hg.wf ρ ha hb h32⟩

/-- Checked OR constructor (`!(!a && !b)`). -/
def mkOrChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match mkAndChecked g (a ^^^ 1) (b ^^^ 1) with
  | some (g1, n) => some (g1, n ^^^ 1)
  | none => none

theorem mkOrChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkOrChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a || g.evalLit ρ b)) := by
  unfold mkOrChecked at hm
  rcases h1 : mkAndChecked g (a ^^^ 1) (b ^^^ 1) with _ | ⟨g1, n⟩
  · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  obtain ⟨hext, hwf1, hn, hev⟩ := mkAndChecked_ok hg ha.xor1 hb.xor1 h1
  refine ⟨hext, hwf1, hn.xor1, fun ρ => ?_⟩
  rw [Aig.evalLit_xor_one, hev ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

/-- Checked XOR constructor (`!(a && b) && !(!a && !b)`). -/
def mkXorChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match mkAndChecked g a b with
  | none => none
  | some (g1, p1) =>
    match mkAndChecked g1 (a ^^^ 1) (b ^^^ 1) with
    | none => none
    | some (g2, p2) => mkAndChecked g2 (p1 ^^^ 1) (p2 ^^^ 1)

theorem mkXorChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkXorChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a ^^ g.evalLit ρ b)) := by
  unfold mkXorChecked at hm
  rcases h1 : mkAndChecked g a b with _ | ⟨g1, p1⟩
  · simp [h1] at hm
  simp only [h1] at hm
  obtain ⟨he1, hwf1, hp1, hev1⟩ := mkAndChecked_ok hg ha hb h1
  rcases h2 : mkAndChecked g1 (a ^^^ 1) (b ^^^ 1) with _ | ⟨g2, p2⟩
  · simp [h2] at hm
  simp only [h2] at hm
  obtain ⟨he2, hwf2, hp2, hev2⟩ :=
    mkAndChecked_ok hwf1 (ha.extend he1).xor1 (hb.extend he1).xor1 h2
  obtain ⟨he3, hwf3, hout, hev3⟩ :=
    mkAndChecked_ok hwf2 (hp1.extend he2).xor1 hp2.xor1 hm
  refine ⟨Aig.extends_trans he1 (Aig.extends_trans he2 he3), hwf3, hout, fun ρ => ?_⟩
  rw [hev3 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node he2 hp1, hev1 ρ, hev2 ρ,
    Aig.evalLit_xor_one, Aig.evalLit_xor_one,
    Aig.evalLit_extend_node he1 ha, Aig.evalLit_extend_node he1 hb]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

/-- Checked XNOR / BEQ constructor (`!(a ^^ b)`). -/
def mkBeqChecked (g : Aig) (a b : UInt32) : Option (Aig × UInt32) :=
  match mkXorChecked g a b with
  | some (g1, x) => some (g1, x ^^^ 1)
  | none => none

theorem mkBeqChecked_ok {g g' : Aig} {a b out : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b)
    (hm : mkBeqChecked g a b = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a == g.evalLit ρ b)) := by
  unfold mkBeqChecked at hm
  rcases h1 : mkXorChecked g a b with _ | ⟨g1, x⟩
  · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  obtain ⟨he1, hwf1, hx, hev1⟩ := mkXorChecked_ok hg ha hb h1
  refine ⟨he1, hwf1, hx.xor1, fun ρ => ?_⟩
  rw [Aig.evalLit_xor_one, hev1 ρ]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

/-- Checked 2:1 MUX / ITE constructor (`(c && t) || (!c && f)`). -/
def mkIteChecked (g : Aig) (c t f : UInt32) : Option (Aig × UInt32) :=
  match mkAndChecked g c t with
  | none => none
  | some (g1, p1) =>
    match mkAndChecked g1 (c ^^^ 1) f with
    | none => none
    | some (g2, p2) => mkOrChecked g2 p1 p2

theorem mkIteChecked_ok {g g' : Aig} {c t f out : UInt32}
    (hg : BlastAigWf g) (hc : LitWf g c) (ht : LitWf g t) (hf : LitWf g f)
    (hm : mkIteChecked g c t f = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    (∀ ρ, g'.evalLit ρ out = if g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f) := by
  unfold mkIteChecked at hm
  rcases h1 : mkAndChecked g c t with _ | ⟨g1, p1⟩
  · simp [h1] at hm
  simp only [h1] at hm
  obtain ⟨he1, hwf1, hp1, hev1⟩ := mkAndChecked_ok hg hc ht h1
  rcases h2 : mkAndChecked g1 (c ^^^ 1) f with _ | ⟨g2, p2⟩
  · simp [h2] at hm
  simp only [h2] at hm
  obtain ⟨he2, hwf2, hp2, hev2⟩ := mkAndChecked_ok hwf1 (hc.extend he1).xor1 (hf.extend he1) h2
  obtain ⟨he3, hwf3, hout, hev3⟩ := mkOrChecked_ok hwf2 (hp1.extend he2) hp2 hm
  refine ⟨Aig.extends_trans he1 (Aig.extends_trans he2 he3), hwf3, hout, fun ρ => ?_⟩
  rw [hev3 ρ, Aig.evalLit_extend_node he2 hp1, hev1 ρ, hev2 ρ,
    Aig.evalLit_xor_one, Aig.evalLit_extend_node he1 hc, Aig.evalLit_extend_node he1 hf]
  cases g.evalLit ρ c <;> cases g.evalLit ρ t <;> cases g.evalLit ρ f <;> rfl

/-! ## 3. Zero-Gate Pure Wire Operators (`const`, `extract`, `not`, `append`, `replicate`,
    `rotateLeft`, `rotateRight`, `sshiftRight`, `reverse`) -/

private theorem array_ofFn_getD_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α)
    {j : Nat} (hj : j < n) :
    (Array.ofFn f).getD j d = f ⟨j, hj⟩ := by
  have hsz : j < (Array.ofFn f).size := by simp [hj]
  change (if h : j < (Array.ofFn f).size then (Array.ofFn f)[j] else d) = _
  simp only [hsz, ↓reduceDIte, Array.getElem_ofFn]

private theorem array_push_getD_loc (acc : Array UInt32) (bit : UInt32) {idx i : Nat}
    (hsz : acc.size = idx) (hi : i < idx + 1) :
    (acc.push bit).getD i 0 = if i < idx then acc.getD i 0 else bit := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases hlt : i < idx
  · have hne : i ≠ acc.size := by omega
    simp [hne, Array.getD_eq_getD_getElem?, hlt]
  · have heq : acc.size = i := by omega
    simp [heq, hlt]

/-- Constant `BitVec w` literal vector (`0` or `1` per bit). -/
def blastConstVec (w : Nat) (v : BitVec w) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if v.getLsbD j.val then 1 else 0

theorem blastConstVec_ok (g : Aig) (w : Nat) (v : BitVec w) :
    VecWf g w (blastConstVec w v) ∧ ∀ ρ, VecEval g ρ (blastConstVec w v) v := by
  refine ⟨⟨by simp [blastConstVec], fun j hj => ?_⟩, fun ρ j hj => ?_⟩
  · unfold blastConstVec
    rw [array_ofFn_getD_lt _ _ hj]
    cases v.getLsbD j <;> simp [LitWf.zero, LitWf.one]
  · unfold blastConstVec
    rw [array_ofFn_getD_lt _ _ hj]
    cases v.getLsbD j <;> simp

/-- Bit-slice extraction `BitVec.extractLsb' start len`. -/
def blastExtractVec (start len : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin len =>
    if start + j.val < src.size then src.getD (start + j.val) 0 else 0

theorem blastExtractVec_ok {g : Aig} {aw : Nat} {src : Array UInt32} (start len : Nat)
    (hs : VecWf g aw src) :
    VecWf g len (blastExtractVec start len src) ∧
    ∀ ρ (v : BitVec aw), VecEval g ρ src v →
      VecEval g ρ (blastExtractVec start len src) (BitVec.extractLsb' start len v) := by
  refine ⟨⟨by simp [blastExtractVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastExtractVec
    rw [array_ofFn_getD_lt _ _ hj, hs.sz]
    split
    · exact hs.bd (start + j) (by assumption)
    · exact LitWf.zero g
  · unfold blastExtractVec
    rw [array_ofFn_getD_lt _ _ hj, hs.sz, BitVec.getLsbD_extractLsb', decide_eq_true hj,
      Bool.true_and]
    dsimp only
    split
    · next hlt => exact hev (start + j) hlt
    · next hge => rw [BitVec.getLsbD_of_ge v _ (by omega)]; exact Aig.evalLit_zero g ρ

/-- Bitwise complement `~~~v` (`l ^^^ 1` per bit). -/
def blastNotVec (w : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => src.getD j.val 0 ^^^ 1

theorem blastNotVec_ok {g : Aig} {w : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (blastNotVec w src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v → VecEval g ρ (blastNotVec w src) (~~~v) := by
  refine ⟨⟨by simp [blastNotVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastNotVec; rw [array_ofFn_getD_lt _ _ hj]; exact (hs.bd j hj).xor1
  · unfold blastNotVec; rw [array_ofFn_getD_lt _ _ hj, Aig.evalLit_xor_one, hev j hj,
      BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]

/-- Concatenation `lhs ++ rhs` (`rhs` is low `rw` bits, `lhs` is high `lw` bits). -/
def blastAppendVec (lw rw : Nat) (lhs rhs : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin (lw + rw) =>
    if j.val < rw then rhs.getD j.val 0 else lhs.getD (j.val - rw) 0

theorem blastAppendVec_ok {g : Aig} {lw rw : Nat} {lhs rhs : Array UInt32}
    (hl : VecWf g lw lhs) (hr : VecWf g rw rhs) :
    VecWf g (lw + rw) (blastAppendVec lw rw lhs rhs) ∧
    ∀ ρ (vl : BitVec lw) (vr : BitVec rw),
      VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g ρ (blastAppendVec lw rw lhs rhs) (vl ++ vr) := by
  refine ⟨⟨by simp [blastAppendVec], fun j hj => ?_⟩, fun ρ vl vr hevl hevr j hj => ?_⟩
  · unfold blastAppendVec; rw [array_ofFn_getD_lt _ _ hj]
    split
    · exact hr.bd j (by assumption)
    · exact hl.bd (j - rw) (by omega)
  · unfold blastAppendVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_append]
    split
    · next hlt => exact hevr j hlt
    · next hge => exact hevl (j - rw) (by omega)

/-- Replication `BitVec.replicate n v` (`ew * n` bits). -/
def blastReplicateVec (ew n : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin (ew * n) =>
    if ew == 0 then 0 else src.getD (j.val % ew) 0

theorem blastReplicateVec_ok {g : Aig} {ew n : Nat} {src : Array UInt32} (hs : VecWf g ew src) :
    VecWf g (ew * n) (blastReplicateVec ew n src) ∧
    ∀ ρ (v : BitVec ew), VecEval g ρ src v →
      VecEval g ρ (blastReplicateVec ew n src) (BitVec.replicate n v) := by
  have hpos : ∀ j < ew * n, 0 < ew := fun j hj => by
    rcases Nat.eq_zero_or_pos ew with rfl | hp; · simp at hj
    · exact hp
  refine ⟨⟨by simp [blastReplicateVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastReplicateVec; rw [array_ofFn_getD_lt _ _ hj]
    have hp := hpos j hj
    have hne : (ew == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact hs.bd (j % ew) (Nat.mod_lt _ hp)
  · unfold blastReplicateVec; rw [array_ofFn_getD_lt _ _ hj]
    have hp := hpos j hj
    have hne : (ew == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hev (j % ew) (Nat.mod_lt _ hp), BitVec.getLsbD_replicate, decide_eq_true hj, Bool.true_and]

/-- Rotate left `v.rotateLeft n`. -/
def blastRotLVec (w n : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w =>
    let r := n % w
    src.getD (if j.val < r then w - r + j.val else j.val - r) 0

theorem blastRotLVec_ok {g : Aig} {w n : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (blastRotLVec w n src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastRotLVec w n src) (v.rotateLeft n) := by
  refine ⟨⟨by simp [blastRotLVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastRotLVec; rw [array_ofFn_getD_lt _ _ hj]
    exact hs.bd _ (by dsimp only; split <;> omega)
  · unfold blastRotLVec; rw [array_ofFn_getD_lt _ _ hj]
    rw [hev _ (by dsimp only; split <;> omega), BitVec.getLsbD_rotateLeft]
    dsimp only; split <;> simp [hj]

/-- Rotate right `v.rotateRight n`. -/
def blastRotRVec (w n : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w =>
    let r := n % w
    src.getD (if j.val < w - r then r + j.val else j.val - (w - r)) 0

theorem blastRotRVec_ok {g : Aig} {w n : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (blastRotRVec w n src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastRotRVec w n src) (v.rotateRight n) := by
  refine ⟨⟨by simp [blastRotRVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastRotRVec; rw [array_ofFn_getD_lt _ _ hj]
    have hmod : n % w < w := Nat.mod_lt _ (by omega)
    exact hs.bd _ (by dsimp only; split <;> omega)
  · unfold blastRotRVec; rw [array_ofFn_getD_lt _ _ hj]
    have hmod : n % w < w := Nat.mod_lt _ (by omega)
    rw [hev _ (by dsimp only; split <;> omega), BitVec.getLsbD_rotateRight]
    dsimp only; split <;> simp [hj]

/-- Constant arithmetic shift right `v.sshiftRight n`. -/
def blastAshrCVec (w n : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w =>
    src.getD (if n + j.val < w then n + j.val else w - 1) 0

theorem blastAshrCVec_ok {g : Aig} {w n : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (blastAshrCVec w n src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastAshrCVec w n src) (v.sshiftRight n) := by
  refine ⟨⟨by simp [blastAshrCVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastAshrCVec; rw [array_ofFn_getD_lt _ _ hj]
    exact hs.bd _ (by split <;> omega)
  · unfold blastAshrCVec; rw [array_ofFn_getD_lt _ _ hj]
    rw [hev _ (by split <;> omega), BitVec.getLsbD_sshiftRight,
      decide_eq_false (by omega), Bool.not_false, Bool.true_and, BitVec.msb_eq_getLsbD_last]
    split <;> rfl

/-- Bit reversal `v.reverse`. -/
def blastReverseVec (w : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => src.getD (w - 1 - j.val) 0

theorem blastReverseVec_ok {g : Aig} {w : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (blastReverseVec w src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v → VecEval g ρ (blastReverseVec w src) v.reverse := by
  refine ⟨⟨by simp [blastReverseVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold blastReverseVec; rw [array_ofFn_getD_lt _ _ hj]; exact hs.bd _ (by omega)
  · unfold blastReverseVec; rw [array_ofFn_getD_lt _ _ hj, hev _ (by omega),
      BitVec.getLsbD_reverse, BitVec.getMsbD, decide_eq_true hj, Bool.true_and]

/-! ## 4. Pointwise Gate Zippers (`and`, `or`, `xor`, `mux`) & Equality (`eq`) -/

/-- Generic structurally recursive pointwise binary gate zipper over `rem` bits from `idx`. -/
def blastZipWithGo (step : Aig → UInt32 → UInt32 → Option (Aig × UInt32))
    (lhs rhs : Array UInt32) : Nat → Nat → Aig → Array UInt32 → Option (Aig × Array UInt32)
  | 0, _, g, acc => some (g, acc)
  | rem + 1, idx, g, acc =>
    match step g (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => none
    | some (g1, bit) => blastZipWithGo step lhs rhs rem (idx + 1) g1 (acc.push bit)

private theorem blastZipWithGo_ok
    {step : Aig → UInt32 → UInt32 → Option (Aig × UInt32)}
    {opB : Bool → Bool → Bool}
    (hstep : ∀ {g g' : Aig} {a b out : UInt32},
      BlastAigWf g → LitWf g a → LitWf g b → step g a b = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
      (∀ ρ, g'.evalLit ρ out = opB (g.evalLit ρ a) (g.evalLit ρ b)))
    {w : Nat} {lhs rhs : Array UInt32} :
    ∀ (rem idx : Nat) (g g' : Aig) (acc out : Array UInt32),
      idx + rem = w →
      acc.size = idx →
      BlastAigWf g →
      VecWf g w lhs →
      VecWf g w rhs →
      (∀ i < idx, LitWf g (acc.getD i 0)) →
      (∀ i < idx, ∀ ρ, g.evalLit ρ (acc.getD i 0) =
        opB (g.evalLit ρ (lhs.getD i 0)) (g.evalLit ρ (rhs.getD i 0))) →
      blastZipWithGo step lhs rhs rem idx g acc = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
      (∀ j < w, ∀ ρ, g'.evalLit ρ (out.getD j 0) =
        opB (g.evalLit ρ (lhs.getD j 0)) (g.evalLit ρ (rhs.getD j 0)))
  | 0, idx, g, g', acc, out, hsum, hsz, hg, _, _, hacc_wf, hacc_ev, hm => by
    have heq : idx = w := by omega
    subst heq
    simp only [blastZipWithGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, ⟨hsz, hacc_wf⟩, hacc_ev⟩
  | rem + 1, idx, g, g', acc, out, hsum, hsz, hg, hl, hr, hacc_wf, hacc_ev, hm => by
    have hlt : idx < w := by omega
    dsimp only [blastZipWithGo] at hm
    rcases hs : step g (lhs.getD idx 0) (rhs.getD idx 0) with _ | ⟨g1, bit⟩
    · rw [hs] at hm; simp at hm
    rw [hs] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hbit, hev1⟩ := hstep hg (hl.bd idx hlt) (hr.bd idx hlt) hs
    obtain ⟨he2, hg', hout_wf, hout_ev⟩ := blastZipWithGo_ok hstep rem (idx + 1) g1 g'
      (acc.push bit) out (by omega) (by simp [hsz]) hg1 (hl.extend he1) (hr.extend he1)
      (fun i hi => by
        rw [array_push_getD_loc acc bit hsz hi]
        split
        · exact (hacc_wf i (by assumption)).extend he1
        · exact hbit)
      (fun i hi ρ => by
        rw [array_push_getD_loc acc bit hsz hi]
        split
        · next hi_lt =>
          rw [Aig.evalLit_extend_node he1 (hacc_wf i hi_lt), hacc_ev i hi_lt ρ,
            Aig.evalLit_extend_node he1 (hl.bd i (by omega)),
            Aig.evalLit_extend_node he1 (hr.bd i (by omega))]
        · next hi_ge =>
          have hieq : i = idx := by omega
          rw [hieq, hev1 ρ, Aig.evalLit_extend_node he1 (hl.bd idx hlt),
            Aig.evalLit_extend_node he1 (hr.bd idx hlt)])
      hm
    refine ⟨Aig.extends_trans he1 he2, hg', hout_wf, fun j hj ρ => ?_⟩
    rw [hout_ev j hj ρ, Aig.evalLit_extend_node he1 (hl.bd j hj),
      Aig.evalLit_extend_node he1 (hr.bd j hj)]

/-- Pointwise bitwise AND (`lhs &&& rhs`). -/
def blastAndVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  blastZipWithGo mkAndChecked lhs rhs w 0 g #[]

theorem blastAndVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastAndVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl &&& vr) := by
  obtain ⟨he, hg', hw', hev⟩ := blastZipWithGo_ok mkAndChecked_ok w 0 g g' #[] out
    (Nat.zero_add w) rfl hg hl hr (fun _ h => by omega) (fun _ h => by omega) hm
  refine ⟨he, hg', hw', fun ρ vl vr hvl hvr j hj => ?_⟩
  rw [hev j hj ρ, hvl j hj, hvr j hj, BitVec.getLsbD_and]

/-- Pointwise bitwise OR (`lhs ||| rhs`). -/
def blastOrVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  blastZipWithGo mkOrChecked lhs rhs w 0 g #[]

theorem blastOrVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastOrVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl ||| vr) := by
  obtain ⟨he, hg', hw', hev⟩ := blastZipWithGo_ok mkOrChecked_ok w 0 g g' #[] out
    (Nat.zero_add w) rfl hg hl hr (fun _ h => by omega) (fun _ h => by omega) hm
  refine ⟨he, hg', hw', fun ρ vl vr hvl hvr j hj => ?_⟩
  rw [hev j hj ρ, hvl j hj, hvr j hj, BitVec.getLsbD_or]

/-- Pointwise bitwise XOR (`lhs ^^^ rhs`). -/
def blastXorVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  blastZipWithGo mkXorChecked lhs rhs w 0 g #[]

theorem blastXorVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastXorVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl ^^^ vr) := by
  obtain ⟨he, hg', hw', hev⟩ := blastZipWithGo_ok mkXorChecked_ok w 0 g g' #[] out
    (Nat.zero_add w) rfl hg hl hr (fun _ h => by omega) (fun _ h => by omega) hm
  refine ⟨he, hg', hw', fun ρ vl vr hvl hvr j hj => ?_⟩
  rw [hev j hj ρ, hvl j hj, hvr j hj, BitVec.getLsbD_xor]

/-- Pointwise 2:1 vector multiplexer `if cond then tVec else fVec`. -/
def blastMuxVec (g : Aig) (w : Nat) (cond : UInt32) (tVec fVec : Array UInt32) :
    Option (Aig × Array UInt32) :=
  blastZipWithGo (fun gCur t f => mkIteChecked gCur cond t f) tVec fVec w 0 g #[]

private theorem blastMuxGo_ok {w : Nat} {cond : UInt32} {tVec fVec : Array UInt32} :
    ∀ (rem idx : Nat) (g0 g g' : Aig) (acc out : Array UInt32),
      idx + rem = w →
      acc.size = idx →
      g0 ≤ g →
      BlastAigWf g →
      LitWf g0 cond →
      VecWf g0 w tVec →
      VecWf g0 w fVec →
      (∀ i < idx, LitWf g (acc.getD i 0)) →
      (∀ i < idx, ∀ ρ, g.evalLit ρ (acc.getD i 0) =
        if g0.evalLit ρ cond then g0.evalLit ρ (tVec.getD i 0) else g0.evalLit ρ (fVec.getD i 0)) →
      blastZipWithGo (fun gCur t f => mkIteChecked gCur cond t f) tVec fVec rem idx g acc =
        some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
      (∀ j < w, ∀ ρ, g'.evalLit ρ (out.getD j 0) =
        if g0.evalLit ρ cond then g0.evalLit ρ (tVec.getD j 0) else g0.evalLit ρ (fVec.getD j 0))
  | 0, idx, _, g, g', acc, out, hsum, hsz, _, hg, _, _, _, hacc_wf, hacc_ev, hm => by
    have heq : idx = w := by omega
    subst heq
    simp only [blastZipWithGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, ⟨hsz, hacc_wf⟩, hacc_ev⟩
  | rem + 1, idx, g0, g, g', acc, out, hsum, hsz, he0, hg, hc, ht, hf, hacc_wf, hacc_ev, hm => by
    have hlt : idx < w := by omega
    dsimp only [blastZipWithGo] at hm
    rcases hs : mkIteChecked g cond (tVec.getD idx 0) (fVec.getD idx 0) with _ | ⟨g1, bit⟩
    · rw [hs] at hm; simp at hm
    rw [hs] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hbit, hev1⟩ :=
      mkIteChecked_ok hg (hc.extend he0) ((ht.bd idx hlt).extend he0)
        ((hf.bd idx hlt).extend he0) hs
    obtain ⟨he2, hg', hout_wf, hout_ev⟩ :=
      blastMuxGo_ok rem (idx + 1) g0 g1 g' (acc.push bit) out (by omega) (by simp [hsz])
        (Aig.extends_trans he0 he1) hg1 hc ht hf
        (fun i hi => by
          rw [array_push_getD_loc acc bit hsz hi]
          split
          · exact (hacc_wf i (by assumption)).extend he1
          · exact hbit)
        (fun i hi ρ => by
          rw [array_push_getD_loc acc bit hsz hi]
          split
          · next hi_lt =>
            rw [Aig.evalLit_extend_node he1 (hacc_wf i hi_lt), hacc_ev i hi_lt ρ]
          · next hi_ge =>
            have hieq : i = idx := by omega
            rw [hieq, hev1 ρ, Aig.evalLit_extend_node he0 hc,
              Aig.evalLit_extend_node he0 (ht.bd idx hlt),
              Aig.evalLit_extend_node he0 (hf.bd idx hlt)])
        hm
    exact ⟨Aig.extends_trans he1 he2, hg', hout_wf, hout_ev⟩

theorem blastMuxVec_ok {g g' : Aig} {w : Nat} {cond : UInt32} {tVec fVec out : Array UInt32}
    (hg : BlastAigWf g) (hc : LitWf g cond) (ht : VecWf g w tVec) (hf : VecWf g w fVec)
    (hm : blastMuxVec g w cond tVec fVec = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vt vf : BitVec w), VecEval g ρ tVec vt → VecEval g ρ fVec vf →
      VecEval g' ρ out (if g.evalLit ρ cond then vt else vf) := by
  obtain ⟨he, hg', hw', hev⟩ := blastMuxGo_ok w 0 g g g' #[] out (Nat.zero_add w) rfl
    (Aig.extends_rfl g) hg hc ht hf (fun _ h => by omega) (fun _ h => by omega) hm
  refine ⟨he, hg', hw', fun ρ vt vf hvt hvf j hj => ?_⟩
  rw [hev j hj ρ, hvt j hj, hvf j hj]
  cases g.evalLit ρ cond <;> rfl

/-- Bit-vector equality predicate (`lhs == rhs`). -/
def blastEqGo (lhs rhs : Array UInt32) : Nat → Nat → Aig → UInt32 → Option (Aig × UInt32)
  | 0, _, g, acc => some (g, acc)
  | rem + 1, idx, g, acc =>
    match mkBeqChecked g (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => none
    | some (g1, eqBit) =>
      match mkAndChecked g1 acc eqBit with
      | none => none
      | some (g2, acc') => blastEqGo lhs rhs rem (idx + 1) g2 acc'

def blastEqVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × UInt32) :=
  blastEqGo lhs rhs w 0 g 1

private theorem blastEqGo_ok {w : Nat} {lhs rhs : Array UInt32} :
    ∀ (rem idx : Nat) (g0 g g' : Aig) (acc out : UInt32),
      idx + rem = w →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 w lhs →
      VecWf g0 w rhs →
      LitWf g acc →
      blastEqGo lhs rhs rem idx g acc = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
      ∀ ρ (vl vr : BitVec w), VecEval g0 ρ lhs vl → VecEval g0 ρ rhs vr →
        (g.evalLit ρ acc = decide (∀ i < idx, vl.getLsbD i = vr.getLsbD i)) →
        g'.evalLit ρ out = decide (∀ i < w, vl.getLsbD i = vr.getLsbD i)
  | 0, idx, _, g, g', acc, out, hsum, _, hg, _, _, hacc, hm => by
    have heq : idx = w := by omega
    subst heq
    simp only [blastEqGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hacc, fun _ _ _ _ _ hev => hev⟩
  | rem + 1, idx, g0, g, g', acc, out, hsum, he0, hg, hl, hr, hacc, hm => by
    have hlt : idx < w := by omega
    dsimp only [blastEqGo] at hm
    rcases h1 : mkBeqChecked g (lhs.getD idx 0) (rhs.getD idx 0) with _ | ⟨g1, eqBit⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, heqBit, hev1⟩ :=
      mkBeqChecked_ok hg ((hl.bd idx hlt).extend he0) ((hr.bd idx hlt).extend he0) h1
    rcases h2 : mkAndChecked g1 acc eqBit with _ | ⟨g2, acc'⟩
    · simp [h2] at hm
    simp only [h2] at hm
    obtain ⟨he2, hg2, hacc', hev2⟩ := mkAndChecked_ok hg1 (hacc.extend he1) heqBit h2
    obtain ⟨he3, hg', hout, hev3⟩ := blastEqGo_ok rem (idx + 1) g0 g2 g' acc' out (by omega)
      (Aig.extends_trans he0 (Aig.extends_trans he1 he2)) hg2 hl hr hacc' hm
    refine ⟨Aig.extends_trans he1 (Aig.extends_trans he2 he3), hg', hout,
      fun ρ vl vr hvl hvr hinv => ?_⟩
    apply hev3 ρ vl vr hvl hvr
    rw [hev2 ρ, Aig.evalLit_extend_node he1 hacc, hinv, hev1 ρ,
      Aig.evalLit_extend_node he0 (hl.bd idx hlt), Aig.evalLit_extend_node he0 (hr.bd idx hlt),
      hvl idx hlt, hvr idx hlt]
    have hiff : (∀ i < idx + 1, vl.getLsbD i = vr.getLsbD i) ↔
        (∀ i < idx, vl.getLsbD i = vr.getLsbD i) ∧ vl.getLsbD idx = vr.getLsbD idx := by
      constructor
      · intro hall; exact ⟨fun i hi => hall i (by omega), hall idx (by omega)⟩
      · rintro ⟨h1', h2'⟩ i hi
        by_cases hi_lt : i < idx
        · exact h1' i hi_lt
        · have : i = idx := by omega
          subst this; exact h2'
    by_cases hp : ∀ i < idx, vl.getLsbD i = vr.getLsbD i <;>
      by_cases hb : vl.getLsbD idx = vr.getLsbD idx <;>
      simp [hiff, hp, hb]

theorem blastEqVec_ok {g g' : Aig} {w : Nat} {lhs rhs : Array UInt32} {out : UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastEqVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      g'.evalLit ρ out = (vl == vr) := by
  obtain ⟨he, hg', hout, hev⟩ := blastEqGo_ok w 0 g g g' 1 out (Nat.zero_add w)
    (Aig.extends_rfl g) hg hl hr (LitWf.one g) hm
  refine ⟨he, hg', hout, fun ρ vl vr hvl hvr => ?_⟩
  rw [hev ρ vl vr hvl hvr (by simp)]
  by_cases heq : vl = vr
  · subst heq; simp
  · have hne : ¬ (∀ i < w, vl.getLsbD i = vr.getLsbD i) :=
      fun hall => heq (BitVec.eq_of_getLsbD_eq hall)
    simp [heq, hne]

/-! ## 5. Ripple-Carry Adder (`add`), Subtractor + Borrow (`ult`), `mul`, `udiv`/`umod`,
    `clz`, `cpop`, and Variable Shifts (`shl`, `ushr`, `ashr`) -/

/-- One full-adder stage returning `(g', sumBit, carryOut)`. -/
def blastFullAdder (g : Aig) (a b cin : UInt32) : Option (Aig × UInt32 × UInt32) :=
  match mkXorChecked g a b with
  | none => none
  | some (g1, axb) =>
    match mkXorChecked g1 axb cin with
    | none => none
    | some (g2, sumBit) =>
      match mkAndChecked g2 a b with
      | none => none
      | some (g3, ab) =>
        match mkAndChecked g3 axb cin with
        | none => none
        | some (g4, axbCin) =>
          match mkOrChecked g4 ab axbCin with
          | none => none
          | some (g5, cout) => some (g5, sumBit, cout)

private theorem blastFullAdder_ok {g g' : Aig} {a b cin sumBit cout : UInt32}
    (hg : BlastAigWf g) (ha : LitWf g a) (hb : LitWf g b) (hc : LitWf g cin)
    (hm : blastFullAdder g a b cin = some (g', sumBit, cout)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' sumBit ∧ LitWf g' cout ∧
    ∀ ρ, g'.evalLit ρ sumBit = ((g.evalLit ρ a ^^ g.evalLit ρ b) ^^ g.evalLit ρ cin) ∧
      g'.evalLit ρ cout = Bool.atLeastTwo (g.evalLit ρ a) (g.evalLit ρ b) (g.evalLit ρ cin) := by
  unfold blastFullAdder at hm
  rcases h1 : mkXorChecked g a b with _ | ⟨g1, axb⟩; · simp [h1] at hm
  simp only [h1] at hm
  obtain ⟨he1, hg1, haxb, hev1⟩ := mkXorChecked_ok hg ha hb h1
  rcases h2 : mkXorChecked g1 axb cin with _ | ⟨g2, s0⟩; · simp [h2] at hm
  simp only [h2] at hm
  obtain ⟨he2, hg2, hs0, hev2⟩ := mkXorChecked_ok hg1 haxb (hc.extend he1) h2
  rcases h3 : mkAndChecked g2 a b with _ | ⟨g3, ab⟩; · simp [h3] at hm
  simp only [h3] at hm
  have he12 := Aig.extends_trans he1 he2
  obtain ⟨he3, hg3, hab, hev3⟩ := mkAndChecked_ok hg2 (ha.extend he12) (hb.extend he12) h3
  have he23 := Aig.extends_trans he2 he3
  have he13 := Aig.extends_trans he1 he23
  rcases h4 : mkAndChecked g3 axb cin with _ | ⟨g4, axbCin⟩; · simp [h4] at hm
  simp only [h4] at hm
  obtain ⟨he4, hg4, haxbCin, hev4⟩ := mkAndChecked_ok hg3 (haxb.extend he23) (hc.extend he13) h4
  rcases h5 : mkOrChecked g4 ab axbCin with _ | ⟨g5, c0⟩; · simp [h5] at hm
  simp only [h5, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩
  obtain ⟨he5, hg5, hc0, hev5⟩ := mkOrChecked_ok hg4 (hab.extend he4) haxbCin h5
  have he35 := Aig.extends_trans he3 (Aig.extends_trans he4 he5)
  refine ⟨Aig.extends_trans he12 he35, hg5, hs0.extend he35, hc0, fun ρ => ?_⟩
  have hs_ev : g5.evalLit ρ s0 = ((g.evalLit ρ a ^^ g.evalLit ρ b) ^^ g.evalLit ρ cin) := by
    rw [Aig.evalLit_extend_node he35 hs0, hev2 ρ, Aig.evalLit_extend_node he1 hc, hev1 ρ]
  have hc_ev : g5.evalLit ρ c0 =
      Bool.atLeastTwo (g.evalLit ρ a) (g.evalLit ρ b) (g.evalLit ρ cin) := by
    rw [hev5 ρ, Aig.evalLit_extend_node he4 hab, hev3 ρ, hev4 ρ,
      Aig.evalLit_extend_node he23 haxb, hev1 ρ,
      Aig.evalLit_extend_node he12 ha, Aig.evalLit_extend_node he12 hb,
      Aig.evalLit_extend_node he13 hc]
    cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> cases g.evalLit ρ cin <;> rfl
  exact ⟨hs_ev, hc_ev⟩

/-- Ripple-carry `lhs + rhs + cin` returning `(g', sumVec, cout)`. -/
def blastAddCarryGo (lhs rhs : Array UInt32) :
    Nat → Nat → Aig → UInt32 → Array UInt32 → Option (Aig × Array UInt32 × UInt32)
  | 0, _, g, carry, acc => some (g, acc, carry)
  | rem + 1, idx, g, carry, acc =>
    match blastFullAdder g (lhs.getD idx 0) (rhs.getD idx 0) carry with
    | none => none
    | some (g1, sBit, cout) => blastAddCarryGo lhs rhs rem (idx + 1) g1 cout (acc.push sBit)

private theorem bv_carry_zero_loc {w : Nat} (a b : BitVec w) (c : Bool) :
    BitVec.carry 0 a b c = c := by
  cases c <;> simp [BitVec.carry, Nat.mod_one]

private theorem blastAddCarryGo_ok {w : Nat} {lhs rhs : Array UInt32} (cinBool : Bool) :
    ∀ (rem idx : Nat) (g0 g g' : Aig) (carry cout : UInt32) (acc out : Array UInt32),
      idx + rem = w →
      acc.size = idx →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 w lhs →
      VecWf g0 w rhs →
      LitWf g carry →
      (∀ i < idx, LitWf g (acc.getD i 0)) →
      blastAddCarryGo lhs rhs rem idx g carry acc = some (g', out, cout) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧ LitWf g' cout ∧
      ∀ ρ (vl vr : BitVec w), VecEval g0 ρ lhs vl → VecEval g0 ρ rhs vr →
        g.evalLit ρ carry = BitVec.carry idx vl vr cinBool →
        (∀ i (_hi : i < idx), g.evalLit ρ (acc.getD i 0) =
          (vl + vr + BitVec.setWidth w (BitVec.ofBool cinBool)).getLsbD i) →
        g'.evalLit ρ cout = BitVec.carry w vl vr cinBool ∧
        VecEval g' ρ out (vl + vr + BitVec.setWidth w (BitVec.ofBool cinBool))
  | 0, idx, _, g, g', carry, cout, acc, out, hsum, hsz, _, hg, _, _, hc, hacc_wf, hm => by
    have heq : idx = w := by omega
    subst heq
    simp only [blastAddCarryGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, ⟨hsz, hacc_wf⟩, hc, fun _ _ _ _ _ hc_ev hs_ev => ⟨hc_ev, hs_ev⟩⟩
  | rem + 1, idx, g0, g, g', carry, cout, acc, out,
      hsum, hsz, he0, hg, hl, hr, hc, hacc_wf, hm => by
    have hlt : idx < w := by omega
    dsimp only [blastAddCarryGo] at hm
    rcases hf : blastFullAdder g (lhs.getD idx 0) (rhs.getD idx 0) carry with _ | ⟨g1, sBit, c1⟩
    · rw [hf] at hm; simp at hm
    rw [hf] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hsBit, hc1, hev1⟩ :=
      blastFullAdder_ok hg ((hl.bd idx hlt).extend he0) ((hr.bd idx hlt).extend he0) hc hf
    obtain ⟨he2, hg', hout_wf, hcout, hev2⟩ :=
      blastAddCarryGo_ok cinBool rem (idx + 1) g0 g1 g' c1 cout (acc.push sBit) out
        (by omega) (by simp [hsz]) (Aig.extends_trans he0 he1) hg1 hl hr hc1
        (fun i hi => by
          rw [array_push_getD_loc acc sBit hsz hi]
          split
          · exact (hacc_wf i (by assumption)).extend he1
          · exact hsBit)
        hm
    refine ⟨Aig.extends_trans he1 he2, hg', hout_wf, hcout,
      fun ρ vl vr hvl hvr hc_ev hs_ev => ?_⟩
    apply hev2 ρ vl vr hvl hvr
    · rw [(hev1 ρ).2, Aig.evalLit_extend_node he0 (hl.bd idx hlt),
        Aig.evalLit_extend_node he0 (hr.bd idx hlt), hvl idx hlt, hvr idx hlt, hc_ev,
        BitVec.carry_succ]
    · intro i hi
      rw [array_push_getD_loc acc sBit hsz hi]
      split
      · next hi_lt =>
        rw [Aig.evalLit_extend_node he1 (hacc_wf i hi_lt), hs_ev i hi_lt]
      · next hi_ge =>
        have hieq : i = idx := by omega
        rw [hieq, (hev1 ρ).1, Aig.evalLit_extend_node he0 (hl.bd idx hlt),
          Aig.evalLit_extend_node he0 (hr.bd idx hlt), hvl idx hlt, hvr idx hlt, hc_ev,
          BitVec.getLsbD_add_add_bool hlt, Bool.xor_assoc]

/-- Checked `w`-bit addition `lhs + rhs`. -/
def blastAddVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  match blastAddCarryGo lhs rhs w 0 g 0 #[] with
  | some (g', sumVec, _) => some (g', sumVec)
  | none => none

theorem blastAddVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastAddVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl + vr) := by
  unfold blastAddVec at hm
  rcases h1 : blastAddCarryGo lhs rhs w 0 g 0 #[] with _ | ⟨g1, sumVec, cout⟩
  · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  obtain ⟨he, hg', hw', _, hev⟩ := blastAddCarryGo_ok false w 0 g g g1 0 cout #[] sumVec
    (Nat.zero_add w) rfl (Aig.extends_rfl g) hg hl hr (LitWf.zero g) (fun _ h => by omega) h1
  refine ⟨he, hg', hw', fun ρ vl vr hvl hvr => ?_⟩
  have h0 : vl + vr + BitVec.setWidth w (BitVec.ofBool false) = vl + vr := by simp
  have hs := (hev ρ vl vr hvl hvr (by rw [bv_carry_zero_loc]; simp) (fun _ h => by omega)).2
  rwa [h0] at hs

/-- Checked `w`-bit subtraction + unsigned borrow `(lhs - rhs, lhs.ult rhs)`. -/
def blastSubBorrow (g : Aig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (Aig × Array UInt32 × UInt32) :=
  match blastAddCarryGo lhs (blastNotVec w rhs) w 0 g 1 #[] with
  | some (g', diffVec, cout) => some (g', diffVec, cout ^^^ 1)
  | none => none

theorem blastSubBorrow_ok {g g' : Aig} {w : Nat} {lhs rhs diff : Array UInt32} {ultLit : UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastSubBorrow g w lhs rhs = some (g', diff, ultLit)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w diff ∧ LitWf g' ultLit ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ diff (vl - vr) ∧ g'.evalLit ρ ultLit = vl.ult vr := by
  unfold blastSubBorrow at hm
  rcases h1 : blastAddCarryGo lhs (blastNotVec w rhs) w 0 g 1 #[] with _ | ⟨g1, dVec, cout⟩
  · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩
  obtain ⟨hnot_wf, hnot_ev⟩ := blastNotVec_ok hr
  obtain ⟨he, hg', hw', hcout, hev⟩ :=
    blastAddCarryGo_ok true w 0 g g g1 1 cout #[] dVec (Nat.zero_add w) rfl
      (Aig.extends_rfl g) hg hl hnot_wf (LitWf.one g) (fun _ h => by omega) h1
  refine ⟨he, hg', hw', hcout.xor1, fun ρ vl vr hvl hvr => ?_⟩
  obtain ⟨hcout_ev, hsum_ev⟩ :=
    hev ρ vl (~~~vr) hvl (hnot_ev ρ vr hvr) (by rw [bv_carry_zero_loc]; simp) (fun _ h => by omega)
  have hsub_eq : vl + ~~~vr + BitVec.setWidth w (BitVec.ofBool true) = vl - vr := by
    have hw1 : BitVec.setWidth w (BitVec.ofBool true) = 1#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hw1, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rw [hsub_eq] at hsum_ev
  refine ⟨hsum_ev, ?_⟩
  rw [Aig.evalLit_xor_one, hcout_ev, BitVec.ult_eq_not_carry]

/-- Checked unsigned less-than predicate (`lhs.ult rhs`). -/
def blastUltVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × UInt32) :=
  match blastSubBorrow g w lhs rhs with
  | some (g', _, ultLit) => some (g', ultLit)
  | none => none

theorem blastUltVec_ok {g g' : Aig} {w : Nat} {lhs rhs : Array UInt32} {out : UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastUltVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      g'.evalLit ρ out = vl.ult vr := by
  unfold blastUltVec at hm
  rcases h1 : blastSubBorrow g w lhs rhs with _ | ⟨g1, diff, u⟩
  · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  obtain ⟨he, hg', _, hu, hev⟩ := blastSubBorrow_ok hg hl hr h1
  exact ⟨he, hg', hu, fun ρ vl vr hvl hvr => (hev ρ vl vr hvl hvr).2⟩

/-- Pure wire left-shift by constant `s : Nat` (`v <<< s`). -/
def constShlVec (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if s ≤ j.val then src.getD (j.val - s) 0 else 0

private theorem constShlVec_ok {g : Aig} {w s : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (constShlVec w s src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v → VecEval g ρ (constShlVec w s src) (v <<< s) := by
  refine ⟨⟨by simp [constShlVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold constShlVec; rw [array_ofFn_getD_lt _ _ hj]
    split
    · exact hs.bd (j - s) (by omega)
    · exact LitWf.zero g
  · unfold constShlVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_shiftLeft,
      decide_eq_true hj, Bool.true_and]
    by_cases hle : s ≤ j
    · simp only [hle, ↓reduceIte, decide_eq_false (show ¬ j < s by omega), Bool.not_false,
        Bool.true_and, hev (j - s) (by omega)]
    · simp [hle, Nat.lt_of_not_le hle]

/-- Pure wire logical right-shift by constant `s : Nat` (`v >>> s`). -/
def constUshrVec (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if j.val + s < w then src.getD (j.val + s) 0 else 0

private theorem constUshrVec_ok {g : Aig} {w s : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (constUshrVec w s src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v → VecEval g ρ (constUshrVec w s src) (v >>> s) := by
  refine ⟨⟨by simp [constUshrVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold constUshrVec; rw [array_ofFn_getD_lt _ _ hj]
    split
    · exact hs.bd (j + s) (by omega)
    · exact LitWf.zero g
  · unfold constUshrVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_ushiftRight,
      Nat.add_comm s j]
    dsimp only
    split
    · next hlt => exact hev (j + s) hlt
    · next hge => rw [BitVec.getLsbD_of_ge v _ (by omega)]; exact Aig.evalLit_zero g ρ

/-- Pure wire arithmetic right-shift by constant `s : Nat` (`v.sshiftRight s`). -/
def constAshrVec (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w =>
    src.getD (if j.val + s < w then j.val + s else w - 1) 0

private theorem constAshrVec_ok {g : Aig} {w s : Nat} {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (constAshrVec w s src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (constAshrVec w s src) (v.sshiftRight s) := by
  refine ⟨⟨by simp [constAshrVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold constAshrVec; rw [array_ofFn_getD_lt _ _ hj]
    exact hs.bd _ (by split <;> omega)
  · unfold constAshrVec; rw [array_ofFn_getD_lt _ _ hj, hev _ (by split <;> omega),
      BitVec.getLsbD_sshiftRight, decide_eq_false (by omega), Bool.not_false, Bool.true_and,
      BitVec.msb_eq_getLsbD_last, Nat.add_comm s j]
    split <;> rfl

/-- Checked `w`-bit shift-and-add multiplication (`lhs * rhs`). -/
def blastMulGo (w : Nat) (lhs rhs : Array UInt32) :
    Nat → Nat → Aig → Array UInt32 → Option (Aig × Array UInt32)
  | 0, _, g, acc => some (g, acc)
  | rem + 1, k, g, acc =>
    let shifted := constShlVec w (k + 1) lhs
    let zeros := blastConstVec w 0#w
    match blastMuxVec g w (rhs.getD (k + 1) 0) shifted zeros with
    | none => none
    | some (g1, term) =>
      match blastAddVec g1 w acc term with
      | none => none
      | some (g2, acc') => blastMulGo w lhs rhs rem (k + 1) g2 acc'

def blastMulVec (g : Aig) (w : Nat) (lhs rhs : Array UInt32) : Option (Aig × Array UInt32) :=
  if w == 0 then
    some (g, #[])
  else
    let zeros := blastConstVec w 0#w
    match blastMuxVec g w (rhs.getD 0 0) lhs zeros with
    | none => none
    | some (g1, acc0) => blastMulGo w lhs rhs (w - 1) 0 g1 acc0

private theorem blastMulGo_ok {w : Nat} {lhs rhs : Array UInt32} (hw : 0 < w) :
    ∀ (rem k : Nat) (g0 g g' : Aig) (acc out : Array UInt32),
      k + 1 + rem = w →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 w lhs →
      VecWf g0 w rhs →
      VecWf g w acc →
      blastMulGo w lhs rhs rem k g acc = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
      ∀ ρ (vl vr : BitVec w), VecEval g0 ρ lhs vl → VecEval g0 ρ rhs vr →
        VecEval g ρ acc (vl.mulRec vr k) →
        VecEval g' ρ out (vl.mulRec vr (w - 1))
  | 0, k, _, g, g', acc, out, hsum, _, hg, _, _, hacc, hm => by
    have heq : k = w - 1 := by omega
    subst heq
    simp only [blastMulGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hacc, fun _ _ _ _ _ hev => hev⟩
  | rem + 1, k, g0, g, g', acc, out, hsum, he0, hg, hl, hr, hacc, hm => by
    have hk1_lt : k + 1 < w := by omega
    dsimp only [blastMulGo] at hm
    obtain ⟨hsh_wf, hsh_ev⟩ := constShlVec_ok (s := k + 1) (hl.extend he0)
    obtain ⟨hz_wf, hz_ev⟩ := blastConstVec_ok g w 0#w
    rcases h1 : blastMuxVec g w (rhs.getD (k + 1) 0) (constShlVec w (k + 1) lhs)
        (blastConstVec w 0#w) with _ | ⟨g1, term⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hterm, hev1⟩ :=
      blastMuxVec_ok hg ((hr.bd (k + 1) hk1_lt).extend he0) hsh_wf hz_wf h1
    rcases h2 : blastAddVec g1 w acc term with _ | ⟨g2, acc'⟩
    · simp [h2] at hm
    simp only [h2] at hm
    obtain ⟨he2, hg2, hacc', hev2⟩ := blastAddVec_ok hg1 (hacc.extend he1) hterm h2
    obtain ⟨he3, hg', hout, hev3⟩ := blastMulGo_ok hw rem (k + 1) g0 g2 g' acc' out (by omega)
      (Aig.extends_trans he0 (Aig.extends_trans he1 he2)) hg2 hl hr hacc' hm
    refine ⟨Aig.extends_trans he1 (Aig.extends_trans he2 he3), hg', hout,
      fun ρ vl vr hvl hvr hacc_ev => ?_⟩
    apply hev3 ρ vl vr hvl hvr
    have hstep : vl.mulRec vr (k + 1) =
        vl.mulRec vr k + (if vr.getLsbD (k + 1) then vl <<< (k + 1) else 0#w) := by
      rw [BitVec.mulRec_succ_eq]; rfl
    rw [hstep]
    have hterm_ev := hev1 ρ (vl <<< (k + 1)) 0#w (hsh_ev ρ vl (hvl.extend he0 hl)) (hz_ev ρ)
    rw [Aig.evalLit_extend_node he0 (hr.bd (k + 1) hk1_lt), hvr (k + 1) hk1_lt] at hterm_ev
    exact hev2 ρ _ _ (hacc_ev.extend he1 hacc) hterm_ev

theorem blastMulVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastMulVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl * vr) := by
  dsimp only [blastMulVec] at hm
  by_cases hw0 : w == 0
  · have h0 : w = 0 := beq_iff_eq.mp hw0
    subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, ⟨rfl, fun _ h => by omega⟩, fun _ _ _ _ _ _ h => by omega⟩
  · have hw_pos : 0 < w := by simp only [beq_iff_eq] at hw0; omega
    simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hz_wf, hz_ev⟩ := blastConstVec_ok g w 0#w
    rcases h1 : blastMuxVec g w (rhs.getD 0 0) lhs (blastConstVec w 0#w) with _ | ⟨g1, acc0⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hacc0, hev1⟩ := blastMuxVec_ok hg (hr.bd 0 hw_pos) hl hz_wf h1
    obtain ⟨he2, hg', hout, hev2⟩ := blastMulGo_ok hw_pos (w - 1) 0 g g1 g' acc0 out (by omega)
      he1 hg1 hl hr hacc0 hm
    refine ⟨Aig.extends_trans he1 he2, hg', hout, fun ρ vl vr hvl hvr => ?_⟩
    have hmul_eq : vl * vr = vl.mulRec vr (w - 1) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_mul]
      have hw1 : w = (w - 1) + 1 := by omega
      have hrec : vl.mulRec vr w = vl.mulRec vr ((w - 1) + 1) := congrArg (vl.mulRec vr) hw1
      rw [hrec, BitVec.mulRec_succ_eq, BitVec.getLsbD_of_ge vr _ (by omega)]
      simp
    rw [hmul_eq]
    apply hev2 ρ vl vr hvl hvr
    have hm0 := hev1 ρ vl 0#w hvl (hz_ev ρ)
    have h0eq : (0#w : BitVec w) = 0 := rfl
    rw [hvr 0 hw_pos, h0eq, ← BitVec.mulRec_zero_eq] at hm0
    exact hm0

/-- Pure wire `v.shiftConcat bit` (`#[bit] ++ v[0 .. w-1)`). -/
def shiftConcatVec (w : Nat) (src : Array UInt32) (bit : UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if j.val == 0 then bit else src.getD (j.val - 1) 0

private theorem shiftConcatVec_ok {g : Aig} {w : Nat} {src : Array UInt32} {bit : UInt32}
    (hs : VecWf g w src) (hb : LitWf g bit) :
    VecWf g w (shiftConcatVec w src bit) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (shiftConcatVec w src bit) (v.shiftConcat (g.evalLit ρ bit)) := by
  refine ⟨⟨by simp [shiftConcatVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold shiftConcatVec; rw [array_ofFn_getD_lt _ _ hj]
    cases j with
    | zero => exact hb
    | succ k => exact hs.bd k (by omega)
  · unfold shiftConcatVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_shiftConcat]
    dsimp only
    cases j with
    | zero => simp [hj]
    | succ k =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        decide_eq_true hj, Bool.true_and]
      exact hev k (by omega)

/-- Restoring division/modulo recurrence `BitVec.divRec` (`0 .. w`). -/
def blastDivModGo (w : Nat) (nVec dVec : Array UInt32) :
    Nat → Nat → Aig → Array UInt32 → Array UInt32 → Option (Aig × Array UInt32 × Array UInt32)
  | 0, _, g, qVec, rVec => some (g, qVec, rVec)
  | rem + 1, k, g, qVec, rVec =>
    let rPrime := shiftConcatVec w rVec (nVec.getD (w - 1 - k) 0)
    match blastSubBorrow g w rPrime dVec with
    | none => none
    | some (g1, diff, borrow) =>
      match blastMuxVec g1 w borrow rPrime diff with
      | none => none
      | some (g2, rNext) =>
        let qNext := shiftConcatVec w qVec (borrow ^^^ 1)
        blastDivModGo w nVec dVec rem (k + 1) g2 qNext rNext

/-- Checked unsigned division & remainder `(n / d, n % d)` (with `d == 0 ↦ (0, n)`). -/
def blastDivModVec (g : Aig) (w : Nat) (nVec dVec : Array UInt32) :
    Option (Aig × Array UInt32 × Array UInt32) :=
  let zeros := blastConstVec w 0#w
  match blastDivModGo w nVec dVec w 0 g zeros zeros with
  | none => none
  | some (g1, qRaw, rRaw) =>
    match blastEqVec g1 w dVec zeros with
    | none => none
    | some (g2, dZero) =>
      match blastMuxVec g2 w dZero zeros qRaw with
      | none => none
      | some (g3, qOut) =>
        match blastMuxVec g3 w dZero nVec rRaw with
        | none => none
        | some (g4, rOut) => some (g4, qOut, rOut)

private theorem divRec_succ_right_loc {w : Nat} (k : Nat) (qr : BitVec.DivModArgs w)
    (st : BitVec.DivModState w) :
    BitVec.divRec (k + 1) qr st = BitVec.divSubtractShift qr (BitVec.divRec k qr st) := by
  induction k generalizing st with
  | zero => simp [BitVec.divRec]
  | succ k ih => rw [BitVec.divRec_succ', ih, ← BitVec.divRec_succ']

private theorem divRec_wn_loc {w : Nat} (k : Nat) (hk : k ≤ w) (qr : BitVec.DivModArgs w) :
    (BitVec.divRec k qr (BitVec.DivModState.init w)).wn = w - k := by
  induction k with
  | zero => simp [BitVec.divRec, BitVec.DivModState.init]
  | succ k ih =>
    rw [divRec_succ_right_loc]
    simp [BitVec.divSubtractShift, ih (Nat.le_of_succ_le hk)]
    split <;> simp <;> omega

private theorem divRec_step_loc {w : Nat} (k : Nat) (hk : k < w) (vn vd : BitVec w) :
    let st := BitVec.divRec k { n := vn, d := vd } (BitVec.DivModState.init w)
    let st' := BitVec.divRec (k + 1) { n := vn, d := vd } (BitVec.DivModState.init w)
    let rPrime := st.r.shiftConcat (vn.getLsbD (w - 1 - k))
    let borrow := rPrime.ult vd
    st'.r = (if borrow then rPrime else rPrime - vd) ∧
    st'.q = st.q.shiftConcat (!borrow) := by
  intro st st' rPrime borrow
  have hwn : st.wn = w - k := divRec_wn_loc k (Nat.le_of_lt hk) { n := vn, d := vd }
  have hsub : w - k - 1 = w - 1 - k := by omega
  have hlt_eq : rPrime.ult vd = decide (rPrime < vd) := by
    rw [BitVec.ult]; simp [BitVec.lt_def]
  have hrec : st' = BitVec.divSubtractShift { n := vn, d := vd } st :=
    divRec_succ_right_loc k { n := vn, d := vd } (BitVec.DivModState.init w)
  rw [hrec]
  dsimp [BitVec.divSubtractShift]
  rw [hwn, hsub]
  by_cases hlt : rPrime < vd
  · have hb : borrow = true := by simp [borrow, hlt_eq, hlt]
    simp [hlt, hb, rPrime]
  · have hb : borrow = false := by simp [borrow, hlt_eq, hlt]
    simp [hlt, hb, rPrime]

private theorem blastDivModGo_ok {w : Nat} {nVec dVec : Array UInt32} :
    ∀ (rem k : Nat) (g0 g g' : Aig) (qVec rVec qOut rOut : Array UInt32),
      k + rem = w →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 w nVec →
      VecWf g0 w dVec →
      VecWf g w qVec →
      VecWf g w rVec →
      blastDivModGo w nVec dVec rem k g qVec rVec = some (g', qOut, rOut) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w qOut ∧ VecWf g' w rOut ∧
      ∀ ρ (vn vd : BitVec w), VecEval g0 ρ nVec vn → VecEval g0 ρ dVec vd →
        VecEval g ρ qVec (BitVec.divRec k { n := vn, d := vd } (BitVec.DivModState.init w)).q →
        VecEval g ρ rVec (BitVec.divRec k { n := vn, d := vd } (BitVec.DivModState.init w)).r →
        VecEval g' ρ qOut (BitVec.divRec w { n := vn, d := vd } (BitVec.DivModState.init w)).q ∧
        VecEval g' ρ rOut (BitVec.divRec w { n := vn, d := vd } (BitVec.DivModState.init w)).r
  | 0, k, _, g, g', qVec, rVec, qOut, rOut, hsum, _, hg, _, _, hq, hr, hm => by
    have heq : k = w := by omega
    subst heq
    simp only [blastDivModGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hq, hr, fun _ _ _ _ _ hqe hre => ⟨hqe, hre⟩⟩
  | rem + 1, k, g0, g, g', qVec, rVec, qOut, rOut, hsum, he0, hg, hn, hd, hq, hr, hm => by
    have hk_lt : k < w := by omega
    have hbit_lt : w - 1 - k < w := by omega
    dsimp only [blastDivModGo] at hm
    obtain ⟨hrp_wf, hrp_ev⟩ := shiftConcatVec_ok hr ((hn.bd (w - 1 - k) hbit_lt).extend he0)
    rcases h1 : blastSubBorrow g w (shiftConcatVec w rVec (nVec.getD (w - 1 - k) 0)) dVec
        with _ | ⟨g1, diff, borrow⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hdiff, hbor, hev1⟩ := blastSubBorrow_ok hg hrp_wf (hd.extend he0) h1
    rcases h2 : blastMuxVec g1 w borrow (shiftConcatVec w rVec (nVec.getD (w - 1 - k) 0)) diff
        with _ | ⟨g2, rNext⟩
    · rw [h2] at hm; simp at hm
    rw [h2] at hm; dsimp only at hm
    obtain ⟨he2, hg2, hrNext, hev2⟩ := blastMuxVec_ok hg1 hbor (hrp_wf.extend he1) hdiff h2
    have he12 := Aig.extends_trans he1 he2
    obtain ⟨hqNext_wf, hqNext_ev⟩ := shiftConcatVec_ok (hq.extend he12) (hbor.extend he2).xor1
    obtain ⟨he3, hg', hqOut, hrOut, hev3⟩ :=
      blastDivModGo_ok rem (k + 1) g0 g2 g'
        (shiftConcatVec w qVec (borrow ^^^ 1)) rNext qOut rOut
        (by omega) (Aig.extends_trans he0 he12) hg2 hn hd hqNext_wf hrNext hm
    refine ⟨Aig.extends_trans he12 he3, hg', hqOut, hrOut,
      fun ρ vn vd hvn hvd hq_ev hr_ev => ?_⟩
    apply hev3 ρ vn vd hvn hvd
    · obtain ⟨_, hq_step⟩ := divRec_step_loc k hk_lt vn vd
      rw [hq_step]
      have hnb : g2.evalLit ρ (borrow ^^^ 1) =
          !(((BitVec.divRec k { n := vn, d := vd } (BitVec.DivModState.init w)).r.shiftConcat
            (vn.getLsbD (w - 1 - k))).ult vd) := by
        rw [Aig.evalLit_xor_one, Aig.evalLit_extend_node he2 hbor]
        have hrp := hrp_ev ρ _ hr_ev
        rw [Aig.evalLit_extend_node he0 (hn.bd (w - 1 - k) hbit_lt),
          hvn (w - 1 - k) hbit_lt] at hrp
        rw [(hev1 ρ _ vd hrp (hvd.extend he0 hd)).2]
      rw [← hnb]
      exact hqNext_ev ρ _ (hq_ev.extend he12 hq)
    · obtain ⟨hr_step, _⟩ := divRec_step_loc k hk_lt vn vd
      rw [hr_step]
      have hrp := hrp_ev ρ _ hr_ev
      rw [Aig.evalLit_extend_node he0 (hn.bd (w - 1 - k) hbit_lt),
        hvn (w - 1 - k) hbit_lt] at hrp
      obtain ⟨hd_ev, hb_ev⟩ := hev1 ρ _ vd hrp (hvd.extend he0 hd)
      have hmux := hev2 ρ _ _ (hrp.extend he1 hrp_wf) hd_ev
      rwa [hb_ev] at hmux

theorem blastDivModVec_ok {g g' : Aig} {w : Nat} {nVec dVec qOut rOut : Array UInt32}
    (hg : BlastAigWf g) (hn : VecWf g w nVec) (hd : VecWf g w dVec)
    (hm : blastDivModVec g w nVec dVec = some (g', qOut, rOut)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w qOut ∧ VecWf g' w rOut ∧
    ∀ ρ (vn vd : BitVec w), VecEval g ρ nVec vn → VecEval g ρ dVec vd →
      VecEval g' ρ qOut (vn / vd) ∧ VecEval g' ρ rOut (vn % vd) := by
  unfold blastDivModVec at hm
  obtain ⟨hz_wf, hz_ev⟩ := blastConstVec_ok g w 0#w
  rcases h1 : blastDivModGo w nVec dVec w 0 g (blastConstVec w 0#w) (blastConstVec w 0#w)
      with _ | ⟨g1, qRaw, rRaw⟩
  · simp [h1] at hm
  simp only [h1] at hm
  obtain ⟨he1, hg1, hqRaw, hrRaw, hev1⟩ := blastDivModGo_ok w 0 g g g1
    (blastConstVec w 0#w) (blastConstVec w 0#w) qRaw rRaw (Nat.zero_add w)
    (Aig.extends_rfl g) hg hn hd hz_wf hz_wf h1
  rcases h2 : blastEqVec g1 w dVec (blastConstVec w 0#w) with _ | ⟨g2, dZero⟩
  · simp [h2] at hm
  simp only [h2] at hm
  obtain ⟨he2, hg2, hdZero, hev2⟩ := blastEqVec_ok hg1 (hd.extend he1) (hz_wf.extend he1) h2
  rcases h3 : blastMuxVec g2 w dZero (blastConstVec w 0#w) qRaw with _ | ⟨g3, qRes⟩
  · simp [h3] at hm
  simp only [h3] at hm
  have he12 := Aig.extends_trans he1 he2
  obtain ⟨he3, hg3, hqRes, hev3⟩ :=
    blastMuxVec_ok hg2 hdZero (hz_wf.extend he12) (hqRaw.extend he2) h3
  have he13 := Aig.extends_trans he12 he3
  have he23 := Aig.extends_trans he2 he3
  rcases h4 : blastMuxVec g3 w dZero nVec rRaw with _ | ⟨g4, rRes⟩
  · simp [h4] at hm
  simp only [h4, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩
  obtain ⟨he4, hg4, hrRes, hev4⟩ :=
    blastMuxVec_ok hg3 (hdZero.extend he3) (hn.extend he13) (hrRaw.extend he23) h4
  refine ⟨Aig.extends_trans he13 he4, hg4, hqRes.extend he4, hrRes,
    fun ρ vn vd hvn hvd => ?_⟩
  obtain ⟨hq_raw_ev, hr_raw_ev⟩ := hev1 ρ vn vd hvn hvd (hz_ev ρ) (hz_ev ρ)
  have hd0_ev : g2.evalLit ρ dZero = (vd == 0#w) :=
    hev2 ρ vd 0#w (hvd.extend he1 hd) ((hz_ev ρ).extend he1 hz_wf)
  have hq_mux := hev3 ρ 0#w _ ((hz_ev ρ).extend he12 hz_wf) (hq_raw_ev.extend he2 hqRaw)
  rw [hd0_ev] at hq_mux
  have hr_mux := hev4 ρ vn _ (hvn.extend he13 hn) (hr_raw_ev.extend he23 hrRaw)
  rw [Aig.evalLit_extend_node he3 hdZero, hd0_ev] at hr_mux
  have hudiv_eq : vn / vd = if (vd == 0#w) then 0#w else
      (BitVec.divRec w { n := vn, d := vd } (BitVec.DivModState.init w)).q := by
    by_cases hd0 : vd = 0#w
    · subst hd0; simp [BitVec.udiv_zero]
    · simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_udiv]
      · simp [hi]
      · rw [BitVec.lt_def]
        exact Nat.pos_of_ne_zero fun h => hd0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have humod_eq : vn % vd = if (vd == 0#w) then vn else
      (BitVec.divRec w { n := vn, d := vd } (BitVec.DivModState.init w)).r := by
    by_cases hd0 : vd = 0#w
    · subst hd0; simp [BitVec.umod_zero]
    · simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_umod]; simp [hi, hd0]
  rw [← hudiv_eq] at hq_mux
  rw [← humod_eq] at hr_mux
  exact ⟨hq_mux.extend he4 hqRes, hr_mux⟩

/-- Count leading zeros (`v.clz`). -/
def blastClzGo (w : Nat) (src : Array UInt32) :
    Nat → Nat → Aig → Array UInt32 → Option (Aig × Array UInt32)
  | 0, _, g, acc => some (g, acc)
  | rem + 1, k, g, acc =>
    let kVec := blastConstVec w (BitVec.ofNat w (w - 1 - k))
    match blastMuxVec g w (src.getD k 0) kVec acc with
    | none => none
    | some (g1, acc') => blastClzGo w src rem (k + 1) g1 acc'

def blastClzVec (g : Aig) (w : Nat) (src : Array UInt32) : Option (Aig × Array UInt32) :=
  blastClzGo w src w 0 g (blastConstVec w (BitVec.ofNat w w))

private def clzRecLoc {w : Nat} (v : BitVec w) : Nat → BitVec w
  | 0 => BitVec.ofNat w w
  | k + 1 => if v.getLsbD k then BitVec.ofNat w (w - 1 - k) else clzRecLoc v k

private theorem clzRecLoc_eq {w : Nat} (v : BitVec w) :
    ∀ k, clzRecLoc v (k + 1) = v.clzAuxRec k
  | 0 => by rw [BitVec.clzAuxRec_zero, clzRecLoc, clzRecLoc]; simp
  | k + 1 => by rw [BitVec.clzAuxRec_succ, clzRecLoc, clzRecLoc_eq v k]

private theorem blastClzGo_ok {w : Nat} {src : Array UInt32} :
    ∀ (rem k : Nat) (g0 g g' : Aig) (acc out : Array UInt32),
      k + rem = w →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 w src →
      VecWf g w acc →
      blastClzGo w src rem k g acc = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
      ∀ ρ (v : BitVec w), VecEval g0 ρ src v →
        VecEval g ρ acc (clzRecLoc v k) →
        VecEval g' ρ out (clzRecLoc v w)
  | 0, k, _, g, g', acc, out, hsum, _, hg, _, hacc, hm => by
    have heq : k = w := by omega
    subst heq
    simp only [blastClzGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hacc, fun _ _ _ hev => hev⟩
  | rem + 1, k, g0, g, g', acc, out, hsum, he0, hg, hs, hacc, hm => by
    have hk_lt : k < w := by omega
    dsimp only [blastClzGo] at hm
    obtain ⟨hk_wf, hk_ev⟩ := blastConstVec_ok g w (BitVec.ofNat w (w - 1 - k))
    rcases h1 : blastMuxVec g w (src.getD k 0) (blastConstVec w (BitVec.ofNat w (w - 1 - k))) acc
        with _ | ⟨g1, acc'⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hacc', hev1⟩ :=
      blastMuxVec_ok hg ((hs.bd k hk_lt).extend he0) hk_wf hacc h1
    obtain ⟨he2, hg', hout, hev2⟩ := blastClzGo_ok rem (k + 1) g0 g1 g' acc' out (by omega)
      (Aig.extends_trans he0 he1) hg1 hs hacc' hm
    refine ⟨Aig.extends_trans he1 he2, hg', hout, fun ρ v hv hacc_ev => ?_⟩
    apply hev2 ρ v hv
    have hm1 := hev1 ρ _ _ (hk_ev ρ) hacc_ev
    rw [Aig.evalLit_extend_node he0 (hs.bd k hk_lt), hv k hk_lt] at hm1
    exact hm1

theorem blastClzVec_ok {g g' : Aig} {w : Nat} {src out : Array UInt32}
    (hg : BlastAigWf g) (hs : VecWf g w src)
    (hm : blastClzVec g w src = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v → VecEval g' ρ out v.clz := by
  obtain ⟨hw0_wf, hw0_ev⟩ := blastConstVec_ok g w (BitVec.ofNat w w)
  obtain ⟨he, hg', hout, hev⟩ := blastClzGo_ok w 0 g g g'
    (blastConstVec w (BitVec.ofNat w w)) out (Nat.zero_add w) (Aig.extends_rfl g) hg hs hw0_wf hm
  refine ⟨he, hg', hout, fun ρ v hv => ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · intro _ hj; omega
  · have hclz_eq : clzRecLoc v w = v.clz := by
      rw [BitVec.clz_eq_clzAuxRec]
      have hw1 : w = (w - 1) + 1 := by omega
      rw [congrArg (clzRecLoc v) hw1, clzRecLoc_eq]
    rw [← hclz_eq]
    exact hev ρ v hv (hw0_ev ρ)

/-- Zero-extended single-bit `w`-bit literal vector (`#[bit, 0, ..., 0]`). -/
def oneBitVec (w : Nat) (bit : UInt32) : Array UInt32 :=
  Array.ofFn fun j : Fin w => if j.val == 0 then bit else 0

private theorem oneBitVec_ok {g : Aig} {w : Nat} {bit : UInt32} (hb : LitWf g bit) :
    VecWf g w (oneBitVec w bit) ∧
    ∀ ρ, VecEval g ρ (oneBitVec w bit) (BitVec.ofNat w (g.evalLit ρ bit).toNat) := by
  refine ⟨⟨by simp [oneBitVec], fun j hj => ?_⟩, fun ρ j hj => ?_⟩
  · unfold oneBitVec; rw [array_ofFn_getD_lt _ _ hj]
    cases j with | zero => exact hb | succ _ => exact LitWf.zero g
  · unfold oneBitVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_ofNat,
      decide_eq_true hj, Bool.true_and]
    dsimp only
    cases j with
    | zero =>
      cases hb_ev : g.evalLit ρ bit <;> simp [hb_ev]
    | succ k =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte, Aig.evalLit_zero]
      cases hb_ev : g.evalLit ρ bit
      · simp
      · have hpow : 1 < 2 ^ (k + 1) :=
          Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) 2)
        simp [Nat.testBit_lt_two_pow hpow]

/-- Population count (`v.cpop`). -/
def blastCpopGo (w : Nat) (src : Array UInt32) :
    Nat → Nat → Aig → Array UInt32 → Option (Aig × Array UInt32)
  | 0, _, g, acc => some (g, acc)
  | rem + 1, k, g, acc =>
    match blastAddVec g w acc (oneBitVec w (src.getD k 0)) with
    | none => none
    | some (g1, acc') => blastCpopGo w src rem (k + 1) g1 acc'

def blastCpopVec (g : Aig) (w : Nat) (src : Array UInt32) : Option (Aig × Array UInt32) :=
  blastCpopGo w src w 0 g (blastConstVec w 0#w)

private def cpopSumLoc {w : Nat} (v : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | k + 1 => cpopSumLoc v k + BitVec.ofNat w (v.getLsbD k).toNat

private theorem cpopSumLoc_eq_cpop {w : Nat} (v : BitVec w) : cpopSumLoc v w = v.cpop := by
  have hgen : ∀ (m acc : Nat),
      cpopSumLoc v m + BitVec.ofNat w acc = BitVec.ofNat w (v.cpopNatRec m acc) := by
    intro m
    induction m with
    | zero => intro acc; simp [cpopSumLoc]
    | succ m ih =>
      intro acc
      rw [cpopSumLoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_comm (v.getLsbD m).toNat acc, ih, BitVec.cpopNatRec_succ]
  have h0 := hgen w 0
  simp only [BitVec.add_zero] at h0
  exact h0

private theorem blastCpopGo_ok {w : Nat} {src : Array UInt32} :
    ∀ (rem k : Nat) (g0 g g' : Aig) (acc out : Array UInt32),
      k + rem = w →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 w src →
      VecWf g w acc →
      blastCpopGo w src rem k g acc = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
      ∀ ρ (v : BitVec w), VecEval g0 ρ src v →
        VecEval g ρ acc (cpopSumLoc v k) →
        VecEval g' ρ out (cpopSumLoc v w)
  | 0, k, _, g, g', acc, out, hsum, _, hg, _, hacc, hm => by
    have heq : k = w := by omega
    subst heq
    simp only [blastCpopGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hacc, fun _ _ _ hev => hev⟩
  | rem + 1, k, g0, g, g', acc, out, hsum, he0, hg, hs, hacc, hm => by
    have hk_lt : k < w := by omega
    dsimp only [blastCpopGo] at hm
    obtain ⟨hob_wf, hob_ev⟩ := oneBitVec_ok (w := w) ((hs.bd k hk_lt).extend he0)
    rcases h1 : blastAddVec g w acc (oneBitVec w (src.getD k 0)) with _ | ⟨g1, acc'⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hacc', hev1⟩ := blastAddVec_ok hg hacc hob_wf h1
    obtain ⟨he2, hg', hout, hev2⟩ := blastCpopGo_ok rem (k + 1) g0 g1 g' acc' out (by omega)
      (Aig.extends_trans he0 he1) hg1 hs hacc' hm
    refine ⟨Aig.extends_trans he1 he2, hg', hout, fun ρ v hv hacc_ev => ?_⟩
    apply hev2 ρ v hv
    have hob := hob_ev ρ
    rw [Aig.evalLit_extend_node he0 (hs.bd k hk_lt), hv k hk_lt] at hob
    exact hev1 ρ _ _ hacc_ev hob

theorem blastCpopVec_ok {g g' : Aig} {w : Nat} {src out : Array UInt32}
    (hg : BlastAigWf g) (hs : VecWf g w src)
    (hm : blastCpopVec g w src = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v → VecEval g' ρ out v.cpop := by
  obtain ⟨hz_wf, hz_ev⟩ := blastConstVec_ok g w 0#w
  obtain ⟨he, hg', hout, hev⟩ := blastCpopGo_ok w 0 g g g' (blastConstVec w 0#w) out
    (Nat.zero_add w) (Aig.extends_rfl g) hg hs hz_wf hm
  refine ⟨he, hg', hout, fun ρ v hv => ?_⟩
  rw [← cpopSumLoc_eq_cpop v]
  exact hev ρ v hv (hz_ev ρ)

/-- Shift flavor (`shl`, `ushr`, `ashr`). -/
inductive ShiftKind where
  | shl | ushr | ashr
  deriving DecidableEq

/-- Semantic `Nat`-amount shift for `ShiftKind`. -/
def evalShiftNat {w : Nat} (kind : ShiftKind) (v : BitVec w) (s : Nat) : BitVec w :=
  match kind with
  | .shl => v <<< s
  | .ushr => v >>> s
  | .ashr => v.sshiftRight s

/-- Pure wire constant-`s` shift for `ShiftKind`. -/
def constShiftKind (kind : ShiftKind) (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  match kind with
  | .shl => constShlVec w s src
  | .ushr => constUshrVec w s src
  | .ashr => constAshrVec w s src

private theorem constShiftKind_ok {g : Aig} (kind : ShiftKind) {w s : Nat} {src : Array UInt32}
    (hs : VecWf g w src) :
    VecWf g w (constShiftKind kind w s src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (constShiftKind kind w s src) (evalShiftNat kind v s) := by
  cases kind with
  | shl => exact constShlVec_ok hs
  | ushr => exact constUshrVec_ok hs
  | ashr => exact constAshrVec_ok hs

private theorem evalShiftNat_zero {w : Nat} (kind : ShiftKind) (v : BitVec w) :
    evalShiftNat kind v 0 = v := by
  cases kind <;> simp [evalShiftNat]

private theorem evalShiftNat_add {w : Nat} (kind : ShiftKind) (v : BitVec w) (a b : Nat) :
    evalShiftNat kind (evalShiftNat kind v a) b = evalShiftNat kind v (a + b) := by
  cases kind with
  | shl => simp [evalShiftNat, BitVec.shiftLeft_add]
  | ushr =>
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [evalShiftNat, BitVec.getLsbD_ushiftRight]
    congr 1; omega
  | ashr => simp [evalShiftNat, BitVec.sshiftRight_add]

private theorem nat_mod_two_pow_succ_loc (n p : Nat) :
    n % 2 ^ (p + 1) = n % 2 ^ p + if n.testBit p then 2 ^ p else 0 := by
  have h := Nat.div_add_mod (n % 2 ^ (p + 1)) (2 ^ p)
  have hmod : (n % 2 ^ (p + 1)) % 2 ^ p = n % 2 ^ p :=
    Nat.mod_mod_of_dvd n (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _)
  have hdiv : n % 2 ^ (p + 1) / 2 ^ p = (n / 2 ^ p) % 2 := by
    have hq : n = n % 2 ^ (p + 1) + 2 ^ p * (2 * (n / 2 ^ (p + 1))) := by
      have h0 := (Nat.mod_add_div n (2 ^ (p + 1))).symm
      rw [Nat.pow_succ, Nat.mul_assoc] at h0; exact h0
    have h1 : n / 2 ^ p = n % 2 ^ (p + 1) / 2 ^ p + 2 * (n / 2 ^ (p + 1)) := by
      conv => lhs; rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have hlt : n % 2 ^ (p + 1) / 2 ^ p < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), ← Nat.pow_succ']
      exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt2 : (n / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (n / 2 ^ p) % 2 = 1
  · simp only [h1, decide_true, ↓reduceIte]
    rw [hmod, hdiv, h1] at h; omega
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h0 : (n / 2 ^ p) % 2 = 0 := by omega
    rw [hmod, hdiv, h0] at h; omega

/-- Uniform barrel shifter over `nw` stages (`0 .. nw - 1`). -/
def blastVarShiftGo (kind : ShiftKind) (w : Nat) (rhs : Array UInt32) :
    Nat → Nat → Aig → Array UInt32 → Option (Aig × Array UInt32)
  | 0, _, g, cur => some (g, cur)
  | rem + 1, p, g, cur =>
    let shifted := constShiftKind kind w (2 ^ p) cur
    match blastMuxVec g w (rhs.getD p 0) shifted cur with
    | none => none
    | some (g1, cur') => blastVarShiftGo kind w rhs rem (p + 1) g1 cur'

def blastVarShiftVec (kind : ShiftKind) (g : Aig) (w nw : Nat) (lhs rhs : Array UInt32) :
    Option (Aig × Array UInt32) :=
  blastVarShiftGo kind w rhs nw 0 g lhs

private theorem blastVarShiftGo_ok (kind : ShiftKind) {w nw : Nat} {rhs : Array UInt32} :
    ∀ (rem p : Nat) (g0 g g' : Aig) (cur out : Array UInt32),
      p + rem = nw →
      g0 ≤ g →
      BlastAigWf g →
      VecWf g0 nw rhs →
      VecWf g w cur →
      blastVarShiftGo kind w rhs rem p g cur = some (g', out) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
      ∀ ρ (vl : BitVec w) (vr : BitVec nw), VecEval g0 ρ rhs vr →
        VecEval g ρ cur (evalShiftNat kind vl (vr.toNat % 2 ^ p)) →
        VecEval g' ρ out (evalShiftNat kind vl (vr.toNat % 2 ^ nw))
  | 0, p, _, g, g', cur, out, hsum, _, hg, _, hcur, hm => by
    have heq : p = nw := by omega
    subst heq
    simp only [blastVarShiftGo, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hcur, fun _ _ _ _ hev => hev⟩
  | rem + 1, p, g0, g, g', cur, out, hsum, he0, hg, hr, hcur, hm => by
    have hp_lt : p < nw := by omega
    dsimp only [blastVarShiftGo] at hm
    obtain ⟨hsh_wf, hsh_ev⟩ := constShiftKind_ok kind (s := 2 ^ p) hcur
    rcases h1 : blastMuxVec g w (rhs.getD p 0) (constShiftKind kind w (2 ^ p) cur) cur
        with _ | ⟨g1, cur'⟩
    · rw [h1] at hm; simp at hm
    rw [h1] at hm; dsimp only at hm
    obtain ⟨he1, hg1, hcur', hev1⟩ :=
      blastMuxVec_ok hg ((hr.bd p hp_lt).extend he0) hsh_wf hcur h1
    obtain ⟨he2, hg', hout, hev2⟩ := blastVarShiftGo_ok kind rem (p + 1) g0 g1 g' cur' out
      (by omega) (Aig.extends_trans he0 he1) hg1 hr hcur' hm
    refine ⟨Aig.extends_trans he1 he2, hg', hout, fun ρ vl vr hvr hcur_ev => ?_⟩
    apply hev2 ρ vl vr hvr
    have hm1 := hev1 ρ _ _ (hsh_ev ρ _ hcur_ev) hcur_ev
    rw [Aig.evalLit_extend_node he0 (hr.bd p hp_lt), hvr p hp_lt,
      evalShiftNat_add] at hm1
    have hbit : vr.getLsbD p = vr.toNat.testBit p := by
      rw [BitVec.getLsbD_eq_getElem hp_lt, BitVec.getElem_eq_testBit_toNat]
    have hsplit := nat_mod_two_pow_succ_loc vr.toNat p
    rw [← hbit] at hsplit
    rw [hsplit]
    cases htb : vr.getLsbD p <;> simp [htb] at hm1 ⊢ <;> exact hm1

theorem blastVarShiftVec_ok (kind : ShiftKind) {g g' : Aig} {w nw : Nat}
    {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g nw rhs)
    (hm : blastVarShiftVec kind g w nw lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl : BitVec w) (vr : BitVec nw), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (match kind with
        | .shl => vl <<< vr
        | .ushr => vl >>> vr
        | .ashr => BitVec.sshiftRight' vl vr) := by
  obtain ⟨he, hg', hout, hev⟩ := blastVarShiftGo_ok kind nw 0 g g g' lhs out (Nat.zero_add nw)
    (Aig.extends_rfl g) hg hr hl hm
  refine ⟨he, hg', hout, fun ρ vl vr hvl hvr => ?_⟩
  have h0 : evalShiftNat kind vl (vr.toNat % 2 ^ 0) = vl := by
    simp [Nat.pow_zero, Nat.mod_one, evalShiftNat_zero]
  have hfin := hev ρ vl vr hvr (by rwa [h0])
  rw [Nat.mod_eq_of_lt vr.isLt] at hfin
  cases kind with
  | shl => rw [BitVec.shiftLeft_eq']; exact hfin
  | ushr => rw [BitVec.ushiftRight_eq']; exact hfin
  | ashr => exact hfin

end
end LeanQbe.T.Examples.Cec
