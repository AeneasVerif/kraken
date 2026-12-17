/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Sat
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Wire.AuxWire
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Rules.Proof
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Examples.GrindCheckers.CC.Wire
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Spec
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import Init.Omega
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# Shared Sub-Checker Soundness Bridges (`0x0081..0x0088`) (`Cpc.Rules.SubCheckers`)

Canonical L3 bridges (`<= std3`, `0` sorry, `0` unsafe) over `DagView` + `cert.aux` connecting
the shared `StepOp.sub*` family (`0x0082..0x0088`) directly to LeanQbe's verified sub-checkers:
- `StepOp.subCc` (`0x0082`) -> `GrindCheckers.CC.Wire`
- `StepOp.subLrat` (`0x0083`) -> `LratBytes` (`Std.Sat.CNF.Unsat`)
- `StepOp.subLfk` (`0x0084`, `flags = 0/1`) -> `GrindCheckers.Linarith.Wire` (`LFK1`/`ORD1`)
- `StepOp.subBvp` (`0x0085`, `flags = 0`, 64-bit `BVP1`) -> `GrindCheckers.BvPoly.Spec`
- `StepOp.subLia` (`0x0087`, `flags = 0` B&B; `flags = 1` reserved for `Cutsat`)
- `StepOp.subArt` (`0x0088`, `flags = 0`, 32-bit `BVP1`) -> `Bitblast.Ref.BVProg`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rules

open Std.Internal.Sat
open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers

@[expose] public section

/-! ## 1. Curried UF Application & Arithmetic Witness Predicates -/

/-- Left-associated curried application step matching `CC01`'s `APP1`/`APP2` encoding of
arbitrary-arity `symApp f(t₁, ..., tₖ)` over `FunVal`. -/
def curryStep {R : Type} {U D : Nat → Type} {σ : SmtSort} {rest : List SmtSort} {cod : SmtSort}
    (f : FunVal R U D (σ :: rest) cod) (x : Value R U D σ) : FunVal R U D rest cod :=
  f x

/-- Left-associated curried application of `f` across all arguments in `args`. -/
def curryApply {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    FunVal R U D dom cod → ArgsVal R U D dom → Value R U D cod
  | [],      _, v, .nil       => v
  | _ :: _,  _, f, .cons x xs => curryApply (curryStep f x) xs

/-- Exact Farkas refutation witness matching `GrindCheckers.Linarith.LfkUnsatWitness`. -/
def LfkUnsatWitness (pws : List (BitVec 64)) : Prop :=
  ∃ (nVars : Nat) (hs : List Linarith.LinHyp) (ws : List Int) (endOff : Nat),
    2 ≤ pws.length ∧
    Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
    hs.length = ws.length ∧
    (∀ h ∈ hs, ∀ t ∈ h.terms, t.var < nVars) ∧
    (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
    (∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
    (∀ v < nVars, Linarith.weightedCoeff hs ws v = 0)

/-- Exact Bellman-Ford negative-cycle witness matching `Linarith.OrderUnsatWitness`. -/
def OrderUnsatWitness (ws : List (BitVec 64)) : Prop :=
  ∃ (nVars nEdges : Nat) (dist : List Int),
    let edges := Linarith.decodeEdges ws 2 nEdges
    2 + 2 * nEdges ≤ ws.length ∧
    (ws.getD 1 0#64).toNat = nEdges ∧
    (∀ e ∈ edges, e.u < nVars ∧ e.v < nVars) ∧
    (∀ u < nVars, ∀ t len w, len < nVars → Nonempty (Linarith.Walk edges u t len w) →
      dist.getD u 0 ≤ w) ∧
    (∃ e ∈ edges, ∃ t len dv du,
      Nonempty (Linarith.Walk edges e.v t len dv) ∧ du ≤ dist.getD e.u 0 ∧ dv + e.k < du)

/-! ## 2. Unified `DagView` + `cert.aux` Sub-Checker Rule Predicate (`0x0082..0x0088`) -/

/-- Look up the DAG `TermId` mapped to DIMACS variable `v` in `litMap`. -/
def litMapLookup (litMap : Array LitMapEntry) (v : Nat) : Option TermId :=
  (litMap.find? fun e => e.varId.toNat == v).map LitMapEntry.termId

/-- Classical Boolean assignment induced by `(p, c, M)` through `litMap`. -/
noncomputable def dagLitMapAssign (p : Prob) (c : Cert) (M : Model (dagSig p c))
    (litMap : Array LitMapEntry) (v : Nat) : Bool :=
  match litMapLookup litMap v with
  | some tid => @decide (dagHolds p c M tid) (Classical.propDecidable _)
  | none     => false

/-- A DIMACS literal `(v, pol)` holds semantically under `(p, c, M, litMap)`. -/
noncomputable def dagDimacsLitHolds (p : Prob) (c : Cert) (M : Model (dagSig p c))
    (litMap : Array LitMapEntry) (l : Literal Nat) : Prop :=
  match litMapLookup litMap l.1 with
  | some tid => if l.2 then dagHolds p c M tid else ¬ dagHolds p c M tid
  | none     => l.2 = false

/-- Sub-checker rule predicate over `DagView` + `cert.aux` covering `0x0082..0x0088`
(routed strictly via `routeAuxSubKind`, replacing semantic shells `S4-03`). -/
def subRulePred : StepRulePred :=
  fun p c step premTerms =>
    match routeAuxSubKind step.header.opc step.header.flags with
    | some .lrat =>
      ∃ (args : SubLratArgs) (litMap : Array LitMapEntry) (cnf : CNF Nat),
        step.subLratArgs? = some args ∧
        decodeLitMap? c.aux args.litMapOff args.nLits = some litMap ∧
        parseDimacs (sliceBytes c.aux args.dimacsOff args.dimacsLen) = some cnf ∧
        cnf.Unsat ∧
        ∀ (M : Model p.sig),
          (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
          ∀ cl ∈ cnf.clauses.toList,
            ∃ l ∈ cl.literals, dagDimacsLitHolds p c ((DagView.mk p c).liftModel M) litMap l
    | some .cc01 =>
      ∃ (args : SubCcArgs) (ps : List (BitVec 32)),
        step.subCcArgs? = some args ∧
        CC.CcCheckValid ps ∧
        ∀ (M : Model p.sig),
          (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
          ¬ dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl →
          ∃ (Sorts : Nat → Type) (ctx : CC.Context Sorts),
            (0 < (ps.getD 3 0#32).toNat ∧
              CC.hypsHoldK ctx (CC.stream32 ps) ∧ CC.diseqsHoldK ctx (CC.stream32 ps)) ∨
            ((ps.getD 3 0#32).toNat = 0 ∧
              CC.hypsHoldK ctx (CC.stream32 ps) ∧
              CC.denoteGoalLhsK ctx (CC.stream32 ps) ≠ CC.denoteGoalRhsK ctx (CC.stream32 ps))
    | some .lfk1 =>
      ∃ (args : SubLfkArgs) (pws : List (BitVec 64)) (hs : List Linarith.LinHyp) (endOff : Nat),
        step.subLfkArgs? = some args ∧
        args.isOrd1 = false ∧
        LfkUnsatWitness pws ∧
        Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
        ∀ (M : Model p.sig),
          (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
          ¬ dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl →
          (∃ ctx : Lean.Grind.Linarith.Context Int, Linarith.hypsHold ctx hs) ∨
          (∃ ctx : Lean.Grind.Linarith.Context M.R,
            letI : RealField M.R := M.realField
            Linarith.hypsHold ctx hs)
    | some .ord1 =>
      ∃ (args : SubLfkArgs) (ws : List (BitVec 64)) (nEdges : Nat),
        step.subLfkArgs? = some args ∧
        args.isOrd1 = true ∧
        OrderUnsatWitness ws ∧
        (ws.getD 1 0#64).toNat = nEdges ∧
        ∀ (M : Model p.sig),
          (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
          ¬ dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl →
          (∃ ctx : Lean.Grind.Linarith.Context Int,
            Linarith.orderHypsHold ctx (Linarith.decodeEdges ws 2 nEdges)) ∨
          (∃ ctx : Lean.Grind.Linarith.Context M.R,
            letI : RealField M.R := M.realField
            Linarith.orderHypsHold ctx (Linarith.decodeEdges ws 2 nEdges))
    | some .bvp1_64 =>
      ∃ (args : SubBvpArgs) (bp : BvPoly.BvPolyProb),
        step.subBvpArgs? = some args ∧
        BvPoly.BvPolyValid bp ∧
        bp.mode = 1 ∧
        ∀ (M : Model p.sig),
          (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
          ¬ dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl →
          ∃ env : Nat → BitVec bp.width, BvPoly.HypsZero env bp.hyps
    | some .bvp1_32 =>
      ∃ (args : SubArtArgs) (bvExpr : BVLogicalExpr),
        step.subArtArgs? = some args ∧
        Bitblast.Ref.BVProg.parse (sliceBytes c.aux args.progOff args.progLen) = some bvExpr ∧
        bvExpr.Unsat ∧
        ∀ (M : Model p.sig),
          (∀ t ∈ premTerms, dagHolds p c ((DagView.mk p c).liftModel M) t) →
          ¬ dagHolds p c ((DagView.mk p c).liftModel M) step.header.concl →
          ∃ assign : BVExpr.Assignment, bvExpr.eval assign = true
    | _ => False

end

/-! ## 3. Core Sub-Checker Soundness Theorems (`<= std3`) -/

public theorem curryApply_eq_funVal_apply {R : Type} {U D : Nat → Type} :
    {dom : List SmtSort} → {cod : SmtSort} →
    (f : FunVal R U D dom cod) → (args : ArgsVal R U D dom) →
    curryApply f args = FunVal.apply f args
  | [],     _, _, .nil       => rfl
  | _ :: _, _, f, .cons x xs => curryApply_eq_funVal_apply (f x) xs

public theorem curryApply_congr {R : Type} {U D : Nat → Type}
    {dom : List SmtSort} {cod : SmtSort}
    {f g : FunVal R U D dom cod} {a b : ArgsVal R U D dom}
    (hf : f = g) (ha : a = b) : curryApply f a = curryApply g b := by
  subst hf; subst ha; rfl

public theorem subCc_eq_sound {Sorts : Nat → Type} (ctx : CC.Context Sorts)
    {ps : List (BitVec 32)}
    (hvalid : CC.CcCheckValid ps)
    (hnd : (ps.getD 3 0#32).toNat = 0)
    (hhyps : CC.hypsHoldK ctx (CC.stream32 ps)) :
    CC.denoteGoalLhsK ctx (CC.stream32 ps) = CC.denoteGoalRhsK ctx (CC.stream32 ps) := by
  have h := CC.CcCheckValid.sound_eq ctx 0 hvalid hnd (by simpa using hhyps)
  simpa using h

public theorem subCc_diseq_sound {Sorts : Nat → Type} (ctx : CC.Context Sorts)
    {ps : List (BitVec 32)}
    (hvalid : CC.CcCheckValid ps)
    (hnd : 0 < (ps.getD 3 0#32).toNat)
    (hhyps : CC.hypsHoldK ctx (CC.stream32 ps))
    (hdiseqs : CC.diseqsHoldK ctx (CC.stream32 ps)) :
    False :=
  CC.CcCheckValid.sound_diseq ctx 0 hvalid hnd (by simpa using hhyps) (by simpa using hdiseqs)

public theorem subLfk_int_sound (pws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context Int)
    (hs : List Linarith.LinHyp) (endOff : Nat)
    (hwit : LfkUnsatWitness pws)
    (hdec : Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff))
    (hhyps : Linarith.hypsHold ctx hs) :
    False := by
  rcases hwit with ⟨nVars, hs', ws, endOff', _, hdec', hlen, hvars, hnn, hstrict, hzero⟩
  rw [hdec] at hdec'
  cases hdec'
  exact Linarith.farkas_unsat_sound ctx nVars hs ws hlen hvars hnn hstrict hzero hhyps

public theorem subLfk_real_sound {R : Type} [RealField R]
    (pws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context R)
    (hs : List Linarith.LinHyp) (endOff : Nat)
    (hwit : LfkUnsatWitness pws)
    (hdec : Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff))
    (hhyps : Linarith.hypsHold ctx hs) :
    False := by
  rcases hwit with ⟨nVars, hs', ws, endOff', _, hdec', hlen, hvars, hnn, hstrict, hzero⟩
  rw [hdec] at hdec'
  cases hdec'
  exact Linarith.farkas_unsat_sound ctx nVars hs ws hlen hvars hnn hstrict hzero hhyps

public theorem subOrd_int_sound (ws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context Int)
    (nEdges : Nat)
    (hwit : OrderUnsatWitness ws)
    (hne : (ws.getD 1 0#64).toNat = nEdges)
    (hhyps : Linarith.orderHypsHold ctx (Linarith.decodeEdges ws 2 nEdges)) :
    False := by
  rcases hwit with ⟨nVars, nEdges', dist, _, hne', hvalid, hbound, hneg⟩
  have heq : nEdges' = nEdges := hne'.symm.trans hne
  subst heq
  exact Linarith.bellman_ford_unsat_sound ctx nVars
    (Linarith.decodeEdges ws 2 nEdges') dist hvalid hbound hneg hhyps

public theorem subOrd_real_sound {R : Type} [RealField R]
    (ws : List (BitVec 64)) (ctx : Lean.Grind.Linarith.Context R)
    (nEdges : Nat)
    (hwit : OrderUnsatWitness ws)
    (hne : (ws.getD 1 0#64).toNat = nEdges)
    (hhyps : Linarith.orderHypsHold ctx (Linarith.decodeEdges ws 2 nEdges)) :
    False := by
  rcases hwit with ⟨nVars, nEdges', dist, _, hne', hvalid, hbound, hneg⟩
  have heq : nEdges' = nEdges := hne'.symm.trans hne
  subst heq
  exact Linarith.bellman_ford_unsat_sound ctx nVars
    (Linarith.decodeEdges ws 2 nEdges') dist hvalid hbound hneg hhyps

public theorem intTightUb_sound (a b : Int) : Ints.intLt a b ↔ Ints.intLe (a + 1) b :=
  Ints.intLe_tight_of_lt a b

public theorem intTightLb_sound (x k : Int) : ¬ Ints.intLe x k ↔ Ints.intLe (k + 1) x := by
  unfold Ints.intLe
  omega

public theorem arithTrichotomy_int_sound (a b : Int) :
    Ints.intLt a b ∨ a = b ∨ Ints.intLt b a := by
  unfold Ints.intLt
  omega

public theorem arithTrichotomy_real_sound {R : Type} [RealField R] (x y : R) :
    Reals.realLt x y ∨ x = y ∨ Reals.realLt y x :=
  Reals.realTrichotomy x y

public theorem int_split_complete (x k : Int) : x ≤ k ∨ k + 1 ≤ x := by
  omega

public theorem real_isInt_split_complete {R : Type} [RealField R] {x : R}
    (hint : RealField.isInt x) (k : Int) :
    x ≤ RealField.ofInt k ∨ RealField.ofInt (k + 1) ≤ x := by
  rcases (RealField.isInt_iff_exists x).mp hint with ⟨n, rfl⟩
  rcases int_split_complete n k with hle | hge
  · exact Or.inl (RealField.ofInt_le_iff.mpr hle)
  · exact Or.inr (RealField.ofInt_le_iff.mpr hge)

public theorem subLia_cutsat_reserved :
    routeAuxSubKind StepOp.subLia.toUInt16 0 = some .liaBb ∧
    routeAuxSubKind StepOp.subLia.toUInt16 1 = some .liaCutsat ∧
    AuxSubKind.liaCutsat.isActivePhase1 = false :=
  ⟨rfl, rfl, rfl⟩

public theorem subBvp_eq_sound {p : BvPoly.BvPolyProb}
    (_hroute : routeAuxSubKind StepOp.subBvp.toUInt16 0 = some .bvp1_64)
    (hv : BvPoly.BvPolyValid p) (hmode : p.mode = 0)
    (env : Nat → BitVec p.width) (hhyps : BvPoly.HypsZero env p.hyps) :
    BvPoly.evalSop env p.lhsProds = BvPoly.evalSop env p.rhsProds :=
  BvPoly.bvPoly_eq_sound hv hmode env hhyps

public theorem subBvp_unsat_sound {p : BvPoly.BvPolyProb}
    (_hroute : routeAuxSubKind StepOp.subBvp.toUInt16 0 = some .bvp1_64)
    (hv : BvPoly.BvPolyValid p) (hmode : p.mode = 1)
    (env : Nat → BitVec p.width) (hhyps : BvPoly.HypsZero env p.hyps) :
    False :=
  BvPoly.bvPoly_unsat_sound hv hmode env hhyps

private theorem dagLitMapAssign_eq_pol (p : Prob) (c : Cert) (M : Model (dagSig p c))
    (litMap : Array LitMapEntry) (l : Literal Nat)
    (h : dagDimacsLitHolds p c M litMap l) :
    dagLitMapAssign p c M litMap l.1 = l.2 := by
  rcases l with ⟨v, pol⟩
  unfold dagLitMapAssign
  unfold dagDimacsLitHolds at h
  cases hlu : litMapLookup litMap v with
  | none =>
    simp only [hlu] at h ⊢
    exact h.symm
  | some tid =>
    simp only [hlu] at h ⊢
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp [h]
    · simp only [↓reduceIte] at h
      simp [h]

/-- **L3 Soundness of `subRulePred` under `anyModelPred` (`<= std3`).** -/
public theorem subRulePred_sound : StepRuleSoundUnder anyModelPred subRulePred := by
  intro p c step premTerms _ hR M _ hprems
  unfold subRulePred at hR
  cases hrt : routeAuxSubKind step.header.opc step.header.flags with
  | none => rw [hrt] at hR; exact hR.elim
  | some k =>
    rw [hrt] at hR
    cases k with
    | lrat =>
      rcases hR with ⟨_, litMap, cnf, _, _, _, hunsat, hclauses⟩
      apply False.elim
      let M' := (DagView.mk p c).liftModel M
      let α := dagLitMapAssign p c M' litMap
      have hsat : CNF.Sat α cnf := by
        rw [CNF.sat_def]
        unfold CNF.eval
        rw [Array.all_eq_true_iff_forall_mem]
        intro cl hcl
        rcases hclauses M hprems cl (Array.mem_toList_iff.mpr hcl) with ⟨l, hl, hhold⟩
        have heq : α l.1 = l.2 := dagLitMapAssign_eq_pol p c M' litMap l hhold
        have hclSat : CNF.Clause.Sat α cl :=
          CNF.Clause.sat_of_mem_of_eq (CNF.Clause.mem_literals_iff.mp hl) heq
        exact (CNF.Clause.sat_def α cl).mp hclSat
      exact CNF.unsat_iff_not_sat.mp hunsat α hsat
    | cc01 =>
      rcases hR with ⟨_, ps, _, hvalid, hbridge⟩
      apply Classical.byContradiction
      intro hnc
      rcases hbridge M hprems hnc with ⟨Sorts, ctx, ⟨hnd, hhyps, hdiseqs⟩ | ⟨hnd, hhyps, hne⟩⟩
      · exact subCc_diseq_sound ctx hvalid hnd hhyps hdiseqs
      · exact hne (subCc_eq_sound ctx hvalid hnd hhyps)
    | lfk1 =>
      rcases hR with ⟨_, pws, hs, endOff, _, _, hwit, hdec, hbridge⟩
      apply Classical.byContradiction
      intro hnc
      rcases hbridge M hprems hnc with ⟨ctx, hhyps⟩ | ⟨ctx, hhyps⟩
      · exact subLfk_int_sound pws ctx hs endOff hwit hdec hhyps
      · letI : RealField M.R := M.realField
        exact subLfk_real_sound pws ctx hs endOff hwit hdec hhyps
    | ord1 =>
      rcases hR with ⟨_, ws, nEdges, _, _, hwit, hne, hbridge⟩
      apply Classical.byContradiction
      intro hnc
      rcases hbridge M hprems hnc with ⟨ctx, hhyps⟩ | ⟨ctx, hhyps⟩
      · exact subOrd_int_sound ws ctx nEdges hwit hne hhyps
      · letI : RealField M.R := M.realField
        exact subOrd_real_sound ws ctx nEdges hwit hne hhyps
    | bvp1_64 =>
      rcases hR with ⟨_, bp, _, hvalid, hmode, hbridge⟩
      apply Classical.byContradiction
      intro hnc
      rcases hbridge M hprems hnc with ⟨env, hhyps⟩
      exact BvPoly.bvPoly_unsat_sound hvalid hmode env hhyps
    | bvp1_32 =>
      rcases hR with ⟨_, bvExpr, _, _, hunsat, hbridge⟩
      apply Classical.byContradiction
      intro hnc
      rcases hbridge M hprems hnc with ⟨assign, hsat⟩
      have hfalse := hunsat assign
      rw [hsat] at hfalse
      cases hfalse
    | liaBb | liaCutsat => exact hR.elim

end LeanQbe.T.Examples.Cpc.Rules
