/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesBridges
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesArrayBridges
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrpLia
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega

/-!
# Shared Sub-Checker & End-to-End `Unsat` / `UnsatDt` Soundness Bridges (`SubBridges`)

Completes the `<= std3` semantic soundness bridges over `SubEvalBundle` (`d : DagView`,
`PROB ‖ CERT.NODEX`) for the remaining sub-checker families:
- `RawSubBvpStepOk` (`0x0085`, 64-bit `BVP1`)
- `RawSubLratStepOk` (`0x0083`, `LRAT`)
- `RawSubAcStepOk` (`0x0081`, Mode 0 `AC01`)
- `RawSubCrpStepOk` (`0x0086`, `CRP1` `Bv64` & `Int`/`Real`)

Then assembles full mode-parameterized step soundness (`rawSubDispatchStepOk_sound`,
`rawSubDispatchStepOk_soundDt`, `rawPhase1CoreRuleOk_sound`, `rawCheckCoreRuleOk_soundDt`) and
end-to-end replay unsatisfiability (`unsat_of_rawProofOk_phase1 : p.Unsat`,
`unsatDt_of_rawProofOkExt : p.UnsatDt`), plus top-level C0 byte-entry corollaries for
`cpc_check_phase1_core_bytes` and `cpc_check_sundance_core_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.Sat
open Lean.Grind
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
open scoped LeanQbe.T.FC

/-! ## 1. Shared Equality/Disequality Header Unwrapper (`BVP1` & `CRP1`) -/

private theorem wrapped_eq_holds_inv {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hctx : PureDagEvalCtx d tm ev holds)
    {tid eqTid : Nat} {isNeg : Bool} {wantOp : UInt16} {nr : NodeRec}
    (hhdr : (isNeg = false ∧ eqTid = tid ∧ wantOp = NodeOp.eq.toUInt16) ∨
      (isNeg = true ∧
        ((∃ inner, subUnwrapNot? d tid = some inner ∧ inner ≠ noneId ∧
            eqTid = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
         (subUnwrapNot? d tid = none ∧ eqTid = tid ∧ wantOp = NodeOp.distinct.toUInt16))))
    (hnr : d.nodeRec? eqTid = some nr) (har : nr.ar = .inline2) (hop : nr.op = wantOp) :
    ((isNeg = false ∧ holds tid) ∨ (isNeg = true ∧ ¬ holds tid) →
      ev nr.a0.toNat = ev nr.a1.toNat) ∧
    ((isNeg = true ∧ holds tid) ∨ (isNeg = false ∧ ¬ holds tid) →
      ev nr.a0.toNat ≠ ev nr.a1.toNat) := by
  constructor
  · intro hpol
    rcases hhdr with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, ⟨inner, hun, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
    · have hH : holds eqTid := by rcases hpol with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases h
      exact (pureDag_holds_eq_any hctx hnr har hop).2.2.2.mp hH
    · have hNH : ¬ holds tid := by rcases hpol with ⟨h, _⟩ | ⟨_, h⟩; cases h; exact h
      have hnot := (pureDag_unwrapNot_holds hctx hun).2.2.2.2
      have hIn : holds inner.toNat := Classical.not_not.mp fun hn => hNH (hnot.mpr hn)
      exact (pureDag_holds_eq_any hctx hnr har hop).2.2.2.mp hIn
    · have hNH : ¬ holds eqTid := by rcases hpol with ⟨h, _⟩ | ⟨_, h⟩; cases h; exact h
      have hdist := (pureDag_holds_distinct_any hctx hnr har hop).2.2.2
      exact Classical.not_not.mp fun hne => hNH (hdist.mpr hne)
  · intro hpol
    rcases hhdr with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, ⟨inner, hun, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
    · have hNH : ¬ holds eqTid := by rcases hpol with ⟨h, _⟩ | ⟨_, h⟩; cases h; exact h
      exact fun heq => hNH ((pureDag_holds_eq_any hctx hnr har hop).2.2.2.mpr heq)
    · have hH : holds tid := by rcases hpol with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases h
      have hnot := (pureDag_unwrapNot_holds hctx hun).2.2.2.2
      exact fun heq => (hnot.mp hH) ((pureDag_holds_eq_any hctx hnr har hop).2.2.2.mpr heq)
    · have hH : holds eqTid := by rcases hpol with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases h
      exact (pureDag_holds_distinct_any hctx hnr har hop).2.2.2.mp hH

/-! ## 2. `BVP1` (`RawSubBvpStepOk`, `0x0085`) Soundness over `SubEvalBundle` -/

public theorem subBundle_rawSubBvp_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubBvpStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  rcases hOk with ⟨_, bp, vmapTids, _, hValid, _, _, hHypsJust, hModeGoal⟩
  let w := bp.width
  let bval : Nat → BitVec w := fun i => (castDynVal? (.bv w) (ev i)).getD 0#w
  let env : Nat → BitVec w := fun v => bval (vmapTids.getD v 0).toNat
  have hBvHom : IsBvHom d w bval := hB.bvHom w
  have hHz : BvPoly.HypsZero env bp.hyps := by
    intro poly hMem
    have stepHyp {tid : Nat} {isNeg : Bool}
        (hAt : DagAtomImpliesBvpHyp d w vmapTids isNeg tid poly)
        (hpol : (isNeg = false ∧ holds tid) ∨ (isNeg = true ∧ ¬ holds tid)) :
        evalPoly env poly = 0#w := by
      rcases hAt with ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har, hop, hs0, hs1, hPoly⟩
      have hevEq := (wrapped_eq_holds_inv hB.ctx hhdr hnr har hop).1 hpol
      have hc01 : nr.a0.toNat < eqTid ∧ nr.a1.toNat < eqTid := by
        rcases hhdr with ⟨_, _, rfl⟩ | ⟨_, ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩
        · exact ⟨(pureDag_holds_eq_any hB.ctx hnr har hop).1,
            (pureDag_holds_eq_any hB.ctx hnr har hop).2.1⟩
        · exact ⟨(pureDag_holds_eq_any hB.ctx hnr har hop).1,
            (pureDag_holds_eq_any hB.ctx hnr har hop).2.1⟩
        · exact ⟨(pureDag_holds_distinct_any hB.ctx hnr har hop).1,
            (pureDag_holds_distinct_any hB.ctx hnr har hop).2.1⟩
      have hbvEq : bval nr.a0.toNat = bval nr.a1.toNat :=
        (pureDag_ev_eq_typed_iff hB.ctx (Nat.lt_trans hc01.1 heqLt)
          (Nat.lt_trans hc01.2 heqLt) hs0 hs1 0#w).mp hevEq
      rcases hPoly with h01 | h10
      · rw [← h01 bval hBvHom, hbvEq, BitVec.sub_self]
      · rw [← h10 bval hBvHom, hbvEq, BitVec.sub_self]
    rcases hB.clauseJust (hHypsJust poly hMem) hPrems hNotConcl with
      ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact stepHyp hm (Or.inl ⟨rfl, hH⟩)
    · exact stepHyp hm (Or.inr ⟨rfl, hNH⟩)
  rcases hModeGoal with hMode1 | ⟨hMode0, hGoalJust⟩
  · exact BvPoly.bvPoly_unsat_sound hValid hMode1 env hHz
  · have hSopEq := BvPoly.bvPoly_eq_sound hValid hMode0 env hHz
    have stepGoal {tid : Nat} {isNeg : Bool}
        (hAt : DagAtomMatchesBvpGoal d w vmapTids isNeg tid bp)
        (hpol : (isNeg = true ∧ holds tid) ∨ (isNeg = false ∧ ¬ holds tid)) : False := by
      rcases hAt with ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har, hop, hs0, hs1, hGoal⟩
      have hevNe := (wrapped_eq_holds_inv hB.ctx hhdr hnr har hop).2 hpol
      have hc01 : nr.a0.toNat < eqTid ∧ nr.a1.toNat < eqTid := by
        rcases hhdr with ⟨_, _, rfl⟩ | ⟨_, ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩
        · exact ⟨(pureDag_holds_eq_any hB.ctx hnr har hop).1,
            (pureDag_holds_eq_any hB.ctx hnr har hop).2.1⟩
        · exact ⟨(pureDag_holds_eq_any hB.ctx hnr har hop).1,
            (pureDag_holds_eq_any hB.ctx hnr har hop).2.1⟩
        · exact ⟨(pureDag_holds_distinct_any hB.ctx hnr har hop).1,
            (pureDag_holds_distinct_any hB.ctx hnr har hop).2.1⟩
      have hbvNe : bval nr.a0.toNat ≠ bval nr.a1.toNat := fun hEq =>
        hevNe ((pureDag_ev_eq_typed_iff hB.ctx (Nat.lt_trans hc01.1 heqLt)
          (Nat.lt_trans hc01.2 heqLt) hs0 hs1 0#w).mpr hEq)
      rcases hGoal with h01 | h10
      · rcases h01 bval hBvHom with ⟨hL, hR⟩; exact hbvNe (hL.trans (hSopEq.trans hR.symm))
      · rcases h10 bval hBvHom with ⟨hL, hR⟩; exact hbvNe (hR.trans (hSopEq.symm.trans hL.symm))
    rcases hB.clauseJust hGoalJust hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
    · exact stepGoal hm (Or.inl ⟨rfl, hH⟩)
    · exact stepGoal hm (Or.inr ⟨rfl, hNH⟩)

/-! ## 3. `LRAT` (`RawSubLratStepOk`, `0x0083`) Soundness over `SubEvalBundle` -/

private theorem litMap_toList_find?_of_mem {d : DagView} {litMap : Array LitMapEntry}
    (hValid : RawLitMapValid d litMap) {e : LitMapEntry} (hMem : e ∈ litMap.toList) :
    litMap.toList.find? (fun x => x.varId.toNat == e.varId.toNat) = some e := by
  cases hf : litMap.toList.find? (fun x => x.varId.toNat == e.varId.toNat) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp hf e hMem) (beq_self_eq_true e.varId.toNat))
  | some e' =>
    have hMem' := List.mem_of_find?_eq_some hf
    have hvidNat : e'.varId.toNat = e.varId.toNat :=
      beq_iff_eq.mp
        (List.find?_some (p := fun x : LitMapEntry => x.varId.toNat == e.varId.toNat) hf)
    have hvid : e'.varId = e.varId := UInt32.toNat_inj.mp hvidNat
    rcases List.mem_iff_getElem.mp hMem' with ⟨a, ha, haEq⟩
    rcases List.mem_iff_getElem.mp hMem with ⟨b, hb, hbEq⟩
    have haSz : a < litMap.size := by simpa using ha
    have hbSz : b < litMap.size := by simpa using hb
    have haGet : litMap[a]? = some e' := by
      rw [Array.getElem?_eq_getElem haSz]; exact congrArg some haEq
    have hbGet : litMap[b]? = some e := by
      rw [Array.getElem?_eq_getElem hbSz]; exact congrArg some hbEq
    by_cases hab : a < b
    · exact absurd hvid (hValid.2 a b hab hbSz e' e haGet hbGet)
    · by_cases hba : b < a
      · exact absurd hvid.symm (hValid.2 b a hba haSz e e' hbGet haGet)
      · have heqIdx : a = b := by omega
        subst heqIdx
        exact hbGet.symm.trans haGet |>.symm

public theorem subBundle_rawSubLrat_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubLratStepOk d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  cases d with | mk p c =>
  let d : DagView := { prob := p, cert := c }
  rcases hOk with ⟨_, litMap, cnf, _, _, hMapValid, _, hUnsat, hClauses⟩
  let α (v : Nat) : Bool :=
    match litMap.toList.find? (fun e => e.varId.toNat == v) with
    | some e => @decide (holds e.termId.toNat) (Classical.propDecidable _)
    | none => false
  have hLitSat {lits : List (Literal Nat)} {tid : Nat}
      (hIn : DagLitInDimacsClause d litMap lits tid) (hH : holds tid) :
      ∃ l ∈ lits, α l.1 = l.2 := by
    rcases hIn with ⟨e, heMem, ⟨hlPos, htidEq⟩ | ⟨hlNeg, inner, hun, _, htidEq⟩⟩
    · refine ⟨(e.varId.toNat, true), hlPos, ?_⟩
      dsimp only [α]
      rw [litMap_toList_find?_of_mem hMapValid heMem]; dsimp only; rw [htidEq]
      exact @decide_eq_true _ (Classical.propDecidable _) hH
    · refine ⟨(e.varId.toNat, false), hlNeg, ?_⟩
      dsimp only [α]
      rw [litMap_toList_find?_of_mem hMapValid heMem]; dsimp only; rw [htidEq]
      have hnot := (pureDag_unwrapNot_holds hB.ctx hun).2.2.2.2
      exact @decide_eq_false _ (Classical.propDecidable _) (hnot.mp hH)
  have hEntailsSat {lits : List (Literal Nat)} :
      ∀ {tid : Nat}, DagFormulaEntailsClause d litMap lits tid → holds tid →
        ∃ l ∈ lits, α l.1 = l.2 := by
    intro tid hEnt
    induction hEnt with
    | lit _ hIn => exact hLitSat hIn
    | @orPooled tid nr _ hRec hOp hAr hAll =>
      intro hH
      rcases (pureDag_holds_pooled_or hB.ctx hRec hAr hOp).2.2.2.mp hH with ⟨k, hk, ck, hck, hckH⟩
      rcases hAll k hk with ⟨dk, hdk, _, hdkIn⟩
      rw [hck, Option.some.injEq] at hdk; subst hdk
      exact hLitSat hdkIn hckH
    | @orInline2 tid nr _ hRec hOp hAr _ hA0 _ ih =>
      intro hH
      have hor := (pureDag_holds_binBool hB.ctx (Or.inr (Or.inl ⟨rfl, rfl⟩))
        hRec hAr hOp).2.2.2.2.2.2
      rcases hor.mp hH with h0 | h1
      · exact hLitSat hA0 h0
      · exact ih h1
    | @andInline2Left tid nr _ hRec hOp hAr _ hA0 =>
      intro hH
      have hand := (pureDag_holds_binBool hB.ctx (Or.inl ⟨rfl, rfl⟩) hRec hAr hOp).2.2.2.2.2.2
      exact hLitSat hA0 (hand.mp hH).1
    | @andInline2Right tid nr _ hRec hOp hAr _ hA1 =>
      intro hH
      have hand := (pureDag_holds_binBool hB.ctx (Or.inl ⟨rfl, rfl⟩) hRec hAr hOp).2.2.2.2.2.2
      exact hLitSat hA1 (hand.mp hH).2
    | @andPooled tid nr k ck _ hRec hOp hAr hk hPool _ hCk =>
      intro hH
      have hand := (pureDag_holds_pooled_and hB.ctx hRec hAr hOp).2.2.2
      exact hLitSat hCk (hand.mp hH k hk ck hPool)
  have hSat : CNF.Sat α cnf := by
    rw [CNF.sat_def]; unfold CNF.eval; rw [Array.all_eq_true_iff_forall_mem]
    intro cl hcl
    rcases hClauses cl (Array.mem_toList_iff.mpr hcl) with ⟨ftid, hftMem, hEnt⟩
    rcases hEntailsSat hEnt (hPrems ftid hftMem) with ⟨l, hlMem, hlEq⟩
    exact (CNF.Clause.sat_def α cl).mp
      (CNF.Clause.sat_of_mem_of_eq (CNF.Clause.mem_literals_iff.mp hlMem) hlEq)
  exact False.elim (CNF.unsat_iff_not_sat.mp hUnsat α hSat)

/-! ## 4. `AC01` (`RawSubAcStepOk`, `0x0081`) Soundness over `SubEvalBundle` -/

private theorem acFlags_lt4_no_id {acFlags : Nat} (hlt : acFlags < 4) :
    acFlags &&& 4 = 0 := by
  have hc : acFlags = 0 ∨ acFlags = 1 ∨ acFlags = 2 ∨ acFlags = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

private theorem acAlgOk_comm_idem {α : Type} (ctx : Lean.Grind.AC.Context α) {acFlags : Nat}
    (hlt : acFlags < 4) (hA : Std.Associative ctx.op) (hC : Std.Commutative ctx.op)
    (hI : Std.IdempotentOp ctx.op) : AC.AcAlgOk ctx acFlags :=
  ⟨hA, fun _ => hC, fun _ => hI, fun h4 => absurd (acFlags_lt4_no_id hlt) h4⟩

private theorem acAlgOk_comm_noIdem {α : Type} (ctx : Lean.Grind.AC.Context α) {acFlags : Nat}
    (hlt : acFlags < 4) (hno2 : acFlags &&& 2 = 0) (hA : Std.Associative ctx.op)
    (hC : Std.Commutative ctx.op) : AC.AcAlgOk ctx acFlags :=
  ⟨hA, fun _ => hC, fun h2 => absurd hno2 h2, fun h4 => absurd (acFlags_lt4_no_id hlt) h4⟩

private theorem ac_goal_streams_eq {α : Type} (ctx : Lean.Grind.AC.Context α)
    {ps : List (BitVec 32)}
    (hLen : ps.length = 6 + (ps.getD 4 0#32).toNat +
      (ps.getD (5 + (ps.getD 4 0#32).toNat) 0#32).toNat) :
    let nToks0 := (ps.getD 4 0#32).toNat
    let nToks1 := (ps.getD (5 + nToks0) 0#32).toNat
    let toks0 := (ps.drop 5).take nToks0
    let toks1 := (ps.drop (6 + nToks0)).take nToks1
    ∃ extra0 extra1 : Nat,
      AC.probFlagsK (AC.stream32 ps) = (ps.getD 2 0#32).toNat ∧
      AC.denoteGoalLhsK ctx (AC.stream32 ps) =
        AC.rpnLoopK ctx toks0.length (AC.stream32 toks0 + 2 ^ (32 * toks0.length) * extra0) [] ∧
      AC.denoteGoalRhsK ctx (AC.stream32 ps) =
        AC.rpnLoopK ctx toks1.length (AC.stream32 toks1 + 2 ^ (32 * toks1.length) * extra1) [] := by
  intro nToks0 nToks1 toks0 toks1
  have hLen' : ps.length = 6 + nToks0 + nToks1 := hLen
  have h4Lt : 4 < ps.length := by omega
  have h5Lt : 5 + nToks0 < ps.length := by omega
  let w0 := ps[4]'h4Lt
  let w1 := ps[5 + nToks0]'h5Lt
  have hw0Nat : w0.toNat = nToks0 := by
    dsimp only [w0, nToks0]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4Lt, Option.getD_some]
  have hw1Nat : w1.toNat = nToks1 := by
    dsimp only [w1, nToks1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h5Lt, Option.getD_some]
  have htoks0Len : toks0.length = nToks0 := by
    simp only [toks0, List.length_take, List.length_drop]; omega
  have htoks1Len : toks1.length = nToks1 := by
    simp only [toks1, List.length_take, List.length_drop]; omega
  have htoks1Eq : toks1 = ps.drop (6 + nToks0) := by
    dsimp only [toks1]
    exact List.take_of_length_le (by simp only [List.length_drop]; omega)
  have hdrop4 : ps.drop 4 = (w0 :: toks0) ++ (w1 :: toks1) := by
    rw [List.drop_eq_getElem_cons h4Lt]
    simp only [List.cons_append, List.cons.injEq, true_and, w0]
    have htd := List.take_append_drop nToks0 (ps.drop 5)
    rw [List.drop_drop, List.drop_eq_getElem_cons h5Lt,
      show 5 + nToks0 + 1 = 6 + nToks0 by omega, ← htoks1Eq] at htd
    exact htd.symm
  have hbody : AC.probBodyK (AC.stream32 ps) = AC.stream32 ((w0 :: toks0) ++ (w1 :: toks1)) := by
    have hsh := AC.shiftRight_stream32_add ps 0 4 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hsh
    unfold AC.probBodyK; rw [show (128 : Nat) = 32 * 4 from rfl, hsh, hdrop4]
  have hflags : AC.probFlagsK (AC.stream32 ps) = (ps.getD 2 0#32).toNat := by
    have hw := AC.w32_shiftRight_stream32 ps 0 2 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hw
    unfold AC.probFlagsK
    rw [show (64 : Nat) = 32 * 2 from rfl, hw, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 2 < ps.length), Option.getD_some]
  have hskip : AC.skipExprAtK (AC.probBodyK (AC.stream32 ps)) = AC.stream32 (w1 :: toks1) := by
    have hsk := AC.skipExprAtK_stream32 w0 toks0 (w1 :: toks1) 0 (hw0Nat.trans htoks0Len.symm)
    simp only [Nat.mul_zero, Nat.add_zero] at hsk
    rw [hbody, hsk]
  refine ⟨AC.stream32 (w1 :: toks1), 0, hflags, ?_, ?_⟩
  · unfold AC.denoteGoalLhsK AC.denoteExprAtK
    rw [hbody, List.cons_append, AC.stream32, AC.w32_add_mul32 _ _ w0.isLt,
      AC.drop32_add_mul32 _ _ w0.isLt, hw0Nat, ← htoks0Len, AC.stream32_append]
  · unfold AC.denoteGoalRhsK AC.denoteExprAtK
    rw [hskip, AC.stream32, AC.w32_add_mul32 _ _ w1.isLt, AC.drop32_add_mul32 _ _ w1.isLt,
      hw1Nat, ← htoks1Len, Nat.mul_zero, Nat.add_zero]

private def rarrayOfFnPLiftAux {α : Type} (f : Nat → α) (lo : Nat) :
    Nat → Lean.RArray (PLift α)
  | 0 => .leaf (.up (f lo))
  | n + 1 => .branch (lo + 1) (.leaf (.up (f lo))) (rarrayOfFnPLiftAux f (lo + 1) n)

private def rarrayOfFnPLift {α : Type} (f : Nat → α) (n : Nat) : Lean.RArray (PLift α) :=
  rarrayOfFnPLiftAux f 0 n

private theorem rarrayOfFnPLiftAux_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), lo ≤ i → i ≤ lo + n →
      (rarrayOfFnPLiftAux f lo n).get i = .up (f i)
  | 0, lo, i, hlo, hhi => by
    have : i = lo := by omega
    subst this; rfl
  | n + 1, lo, i, hlo, hhi => by
    unfold rarrayOfFnPLiftAux Lean.RArray.get
    by_cases heq : i = lo
    · subst heq
      have hb : (i + 1).ble i = false := by
        cases h : (i + 1).ble i
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      simp [hb]
    · have hb : (lo + 1).ble i = true := Nat.ble_eq_true_of_le (by omega)
      simp only [hb]
      exact rarrayOfFnPLiftAux_get f n (lo + 1) i (by omega) (by omega)

private theorem rarrayOfFnPLift_get {α : Type} (f : Nat → α) {n i : Nat} (hi : i ≤ n) :
    (rarrayOfFnPLift f n).get i = .up (f i) :=
  rarrayOfFnPLiftAux_get f n 0 i (Nat.zero_le _) (by omega)

public theorem subBundle_rawSubAc_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop} {modeFlags : BitVec 64}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubAcStepOk modeFlags d.prob d.cert step premTerms) :
    holds step.header.concl.toNat := by
  cases d with | mk p c =>
  let d : DagView := { prob := p, cert := c }
  rcases hOk with ⟨_, _, cnr, acOp, ps, vmapTids, hcnr, hcnrAr, hcnrOp, _,
    hOpSort, _, hAcValid, hPsLen, hMatch0, hMatch1⟩
  change acOpSortOkB acOp (ps.getD 2 0#32).toNat (d.nodeSortExt cnr.a0.toNat) modeFlags = true
    at hOpSort
  have hConclLt := nodeRec?_some_lt hcnr
  rcases pureDag_holds_eq_any hB.ctx hcnr hcnrAr hcnrOp with ⟨hc0Lt, hc1Lt, hs01, hConclIff⟩
  have ha0Lt : cnr.a0.toNat < d.nNodes := Nat.lt_trans hc0Lt hConclLt
  have ha1Lt : cnr.a1.toNat < d.nNodes := Nat.lt_trans hc1Lt hConclLt
  let acFlags := (ps.getD 2 0#32).toNat
  let σ := d.nodeSortExt cnr.a0.toNat
  change acOpSortOkB acOp acFlags σ modeFlags = true at hOpSort
  let wantOp := UInt16.ofNat acOp.toNat
  have runAc {α : Type} (bop : α → α → α) (val : Nat → α)
      (hHom : IsAcBinHom d wantOp bop val)
      (hAlg : ∀ ctx : Lean.Grind.AC.Context α, ctx.op = bop → AC.AcAlgOk ctx acFlags)
      (hInj : val cnr.a0.toNat = val cnr.a1.toNat → ev cnr.a0.toNat = ev cnr.a1.toNat) :
      holds step.header.concl.toNat := by
    let ctx : Lean.Grind.AC.Context α :=
      { op := bop
        vars := rarrayOfFnPLift (fun v => val (vmapTids.getD v 0).toNat) vmapTids.length }
    have hVar (v : Nat) (hv : v < vmapTids.length) :
        Lean.Grind.AC.Var.denote ctx v = val (vmapTids.getD v 0).toNat := by
      change ((rarrayOfFnPLift (fun v => val (vmapTids.getD v 0).toNat)
        vmapTids.length).get v).down = _
      rw [rarrayOfFnPLift_get _ (Nat.le_of_lt hv)]
    rcases ac_goal_streams_eq ctx hPsLen with ⟨extra0, extra1, hFlagsK, hLhsK, hRhsK⟩
    have hAlgK : AC.AcAlgOk ctx (AC.probFlagsK (AC.stream32 ps + 2 ^ (32 * ps.length) * 0)) := by
      simp only [Nat.mul_zero, Nat.add_zero, hFlagsK]; exact hAlg ctx rfl
    have hSound := hAcValid.sound (ctx := ctx) 0 hAlgK
    simp only [Nat.mul_zero, Nat.add_zero] at hSound
    rw [hLhsK, hRhsK, hMatch0.2 ctx val hHom hVar extra0,
      hMatch1.2 ctx val hHom hVar extra1] at hSound
    exact hConclIff.mpr (hInj hSound)
  unfold acOpSortOkB at hOpSort
  dsimp only at hOpSort
  by_cases hf4 : acFlags ≥ 4
  · rw [ite_eq_left hf4] at hOpSort; cases hOpSort
  have hfLt4 : acFlags < 4 := Nat.lt_of_not_ge hf4
  rw [ite_eq_right hf4] at hOpSort
  have mkWantOp {op : NodeOp} (ho : acOp.toNat = op.toUInt16.toNat) : wantOp = op.toUInt16 := by
    dsimp only [wantOp]; rw [ho, UInt16.ofNat_toNat]
  let bval : Nat → Bool := fun i => @decide (holds i) (Classical.propDecidable _)
  let ival : Nat → Int := fun i => (castDynVal? .int (ev i)).getD 0
  letI : RealField tm.R := tm.realField
  let rval : Nat → tm.R := fun i => (castDynVal? .real (ev i)).getD 0
  have boolInj (hsB : σ = .bool) (hEq : bval cnr.a0.toNat = bval cnr.a1.toNat) :
      ev cnr.a0.toNat = ev cnr.a1.toNat := by
    have hs0 : d.nodeSortExt cnr.a0.toNat = .bool := hsB
    have hs1 : d.nodeSortExt cnr.a1.toNat = .bool := hs01.symm.trans hsB
    rw [pureDag_ev_bool hB.ctx ha0Lt hs0, pureDag_ev_bool hB.ctx ha1Lt hs1]
    have hiff : holds cnr.a0.toNat ↔ holds cnr.a1.toNat := by
      letI := Classical.propDecidable (holds cnr.a0.toNat)
      letI := Classical.propDecidable (holds cnr.a1.toNat)
      change decide (holds cnr.a0.toNat) = decide (holds cnr.a1.toNat) at hEq
      exact ⟨fun h => of_decide_eq_true (hEq ▸ decide_eq_true h),
        fun h => of_decide_eq_true (hEq.symm ▸ decide_eq_true h)⟩
    exact congrArg (Sigma.mk SmtSort.bool) (propext hiff)
  by_cases h1 : (acOp.toNat == NodeOp.and.toUInt16.toNat ||
      acOp.toNat == NodeOp.or.toUInt16.toNat) = true
  · rw [ite_eq_left h1] at hOpSort
    have hsB : σ = .bool := beq_iff_eq.mp hOpSort
    rcases Bool.or_eq_true_iff.mp h1 with hoB | hoB
    · exact runAc Bool.and bval (mkWantOp (beq_iff_eq.mp hoB) ▸ hB.acBoolAnd)
        (fun ctx h => acAlgOk_comm_idem ctx hfLt4 ⟨by rw [h]; exact Bool.and_assoc⟩
          ⟨by rw [h]; exact Bool.and_comm⟩ ⟨by rw [h]; exact Bool.and_self⟩) (boolInj hsB)
    · exact runAc Bool.or bval (mkWantOp (beq_iff_eq.mp hoB) ▸ hB.acBoolOr)
        (fun ctx h => acAlgOk_comm_idem ctx hfLt4 ⟨by rw [h]; exact Bool.or_assoc⟩
          ⟨by rw [h]; exact Bool.or_comm⟩ ⟨by rw [h]; exact Bool.or_self⟩) (boolInj hsB)
  rw [ite_eq_right h1] at hOpSort
  by_cases h2 : (acOp.toNat == NodeOp.xor.toUInt16.toNat) = true
  · rw [ite_eq_left h2] at hOpSort
    rcases Bool.and_eq_true_iff.mp hOpSort with ⟨hNo2B, hsB⟩
    have ho := beq_iff_eq.mp h2
    exact runAc bne bval (mkWantOp ho ▸ hB.acBoolXor)
      (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 (beq_iff_eq.mp hNo2B)
        ⟨by rw [h]; intro a b c; cases a <;> cases b <;> cases c <;> rfl⟩
        ⟨by rw [h]; intro a b; cases a <;> cases b <;> rfl⟩) (boolInj (beq_iff_eq.mp hsB))
  rw [ite_eq_right h2] at hOpSort
  by_cases h3 : (acOp.toNat == NodeOp.intAdd.toUInt16.toNat ||
      acOp.toNat == NodeOp.intMul.toUInt16.toNat) = true
  · rw [ite_eq_left h3] at hOpSort
    rcases Bool.and_eq_true_iff.mp hOpSort with ⟨hNo2B, hsI⟩
    have hs0 : d.nodeSortExt cnr.a0.toNat = .int := beq_iff_eq.mp hsI
    have intInj := (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0
      (hs01.symm.trans hs0) 0).mpr
    rcases Bool.or_eq_true_iff.mp h3 with hoB | hoB
    · exact runAc (· + ·) ival (mkWantOp (beq_iff_eq.mp hoB) ▸ hB.acIntAdd)
        (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 (beq_iff_eq.mp hNo2B)
          ⟨by rw [h]; exact Int.add_assoc⟩ ⟨by rw [h]; exact Int.add_comm⟩) intInj
    · exact runAc (· * ·) ival (mkWantOp (beq_iff_eq.mp hoB) ▸ hB.acIntMul)
        (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 (beq_iff_eq.mp hNo2B)
          ⟨by rw [h]; exact Int.mul_assoc⟩ ⟨by rw [h]; exact Int.mul_comm⟩) intInj
  rw [ite_eq_right h3] at hOpSort
  by_cases h4 : (acOp.toNat == NodeOp.realAdd.toUInt16.toNat ||
      acOp.toNat == NodeOp.realMul.toUInt16.toNat) = true
  · rw [ite_eq_left h4] at hOpSort
    rcases Bool.and_eq_true_iff.mp hOpSort with ⟨hL, hsR⟩
    rcases Bool.and_eq_true_iff.mp hL with ⟨_, hNo2B⟩
    have hs0 : d.nodeSortExt cnr.a0.toNat = .real := beq_iff_eq.mp hsR
    have realInj := (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0
      (hs01.symm.trans hs0) (0 : tm.R)).mpr
    rcases Bool.or_eq_true_iff.mp h4 with hoB | hoB
    · exact runAc (· + ·) rval (mkWantOp (beq_iff_eq.mp hoB) ▸ hB.acRealAdd)
        (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 (beq_iff_eq.mp hNo2B)
          ⟨by rw [h]; exact AddCommMonoid.add_assoc⟩
          ⟨by rw [h]; exact AddCommMonoid.add_comm⟩) realInj
    · exact runAc (· * ·) rval (mkWantOp (beq_iff_eq.mp hoB) ▸ hB.acRealMul)
        (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 (beq_iff_eq.mp hNo2B)
          ⟨by rw [h]; exact Semiring.mul_assoc⟩
          ⟨by rw [h]; exact CommSemiring.mul_comm⟩) realInj
  rw [ite_eq_right h4] at hOpSort
  by_cases h5 : (acOp.toNat == NodeOp.bvand.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvor.toUInt16.toNat) = true
  · rw [ite_eq_left h5] at hOpSort
    cases hsBv : σ with
    | bv w =>
      have hs0 : d.nodeSortExt cnr.a0.toNat = .bv w := hsBv
      have bvInj := (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hs01.symm.trans hs0) 0#w).mpr
      rcases Bool.or_eq_true_iff.mp h5 with hoB | hoB
      · exact runAc (· &&& ·) _ (mkWantOp (beq_iff_eq.mp hoB) ▸ (hB.acBv w).1)
          (fun ctx h => acAlgOk_comm_idem ctx hfLt4 ⟨by rw [h]; exact BitVec.and_assoc⟩
            ⟨by rw [h]; exact BitVec.and_comm⟩
            ⟨by intro x; rw [h]; exact BitVec.and_self⟩) bvInj
      · exact runAc (· ||| ·) _ (mkWantOp (beq_iff_eq.mp hoB) ▸ (hB.acBv w).2.1)
          (fun ctx h => acAlgOk_comm_idem ctx hfLt4 ⟨by rw [h]; exact BitVec.or_assoc⟩
            ⟨by rw [h]; exact BitVec.or_comm⟩
            ⟨by intro x; rw [h]; exact BitVec.or_self⟩) bvInj
    | _ => rw [hsBv] at hOpSort; cases hOpSort
  rw [ite_eq_right h5] at hOpSort
  by_cases h6 : ((acOp.toNat == NodeOp.bvxor.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvadd.toUInt16.toNat) ||
      acOp.toNat == NodeOp.bvmul.toUInt16.toNat) = true
  · rw [ite_eq_left h6] at hOpSort
    rcases Bool.and_eq_true_iff.mp hOpSort with ⟨hNo2B, hIsBv⟩
    cases hsBv : σ with
    | bv w =>
      have hs0 : d.nodeSortExt cnr.a0.toNat = .bv w := hsBv
      have bvInj := (pureDag_ev_eq_typed_iff hB.ctx ha0Lt ha1Lt hs0 (hs01.symm.trans hs0) 0#w).mpr
      have hNo2 : acFlags &&& 2 = 0 := beq_iff_eq.mp hNo2B
      rcases Bool.or_eq_true_iff.mp h6 with h6L | hoB
      · rcases Bool.or_eq_true_iff.mp h6L with hoB | hoB
        · exact runAc (· ^^^ ·) _ (mkWantOp (beq_iff_eq.mp hoB) ▸ (hB.acBv w).2.2.1)
            (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 hNo2
              ⟨by rw [h]; exact BitVec.xor_assoc⟩ ⟨by rw [h]; exact BitVec.xor_comm⟩) bvInj
        · exact runAc (· + ·) _ (mkWantOp (beq_iff_eq.mp hoB) ▸ (hB.acBv w).2.2.2.1)
            (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 hNo2
              ⟨by rw [h]; exact BitVec.add_assoc⟩ ⟨by rw [h]; exact BitVec.add_comm⟩) bvInj
      · exact runAc (· * ·) _ (mkWantOp (beq_iff_eq.mp hoB) ▸ (hB.acBv w).2.2.2.2)
          (fun ctx h => acAlgOk_comm_noIdem ctx hfLt4 hNo2
            ⟨by rw [h]; exact BitVec.mul_assoc⟩ ⟨by rw [h]; exact BitVec.mul_comm⟩) bvInj
    | _ => rw [hsBv] at hIsBv; cases hIsBv
  · rw [ite_eq_right h6] at hOpSort; cases hOpSort

/-! ## 5. `CRP1` (`RawSubCrpStepOk`, `0x0086`) Soundness over `SubEvalBundle` -/

private theorem crp_wordStream_append (a b : List (BitVec 64)) :
    CommRing.wordStream (a ++ b) =
      CommRing.wordStream a + 2 ^ (64 * a.length) * CommRing.wordStream b := by
  induction a with
  | nil => simp [CommRing.wordStream, Common.streamOf]
  | cons w rest ih =>
    show w.toNat + 2 ^ 64 * CommRing.wordStream (rest ++ b) =
      (w.toNat + 2 ^ 64 * CommRing.wordStream rest) +
        2 ^ (64 * (rest.length + 1)) * CommRing.wordStream b
    rw [ih, show 64 * (rest.length + 1) = 64 + 64 * rest.length by omega,
      Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem crp_block_head_and_skip {α : Type} [Ring α]
    (ctx : Lean.Grind.CommRing.Context α) (b tail : List (BitVec 64)) (hbLt : b.length < 2 ^ 64) :
    let ws := (BitVec.ofNat 64 b.length :: b) ++ tail
    CommRing.denoteHeadExprK ctx (CommRing.wordStream ws) =
      CommRing.denoteExprK ctx b.length
        (CommRing.wordStream b + 2 ^ (64 * b.length) * CommRing.wordStream tail) ∧
    CommRing.skipOneExprK (CommRing.wordStream ws) = CommRing.wordStream tail := by
  intro ws
  have hlenW : (BitVec.ofNat 64 b.length).toNat = b.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbLt]
  have hlow : CommRing.low64 (CommRing.wordStream ws) = b.length := by
    dsimp only [ws]; rw [List.cons_append, CommRing.low64_wordStream_cons, hlenW]
  have hnext : CommRing.next64 (CommRing.wordStream ws) =
      CommRing.wordStream b + 2 ^ (64 * b.length) * CommRing.wordStream tail := by
    dsimp only [ws]; rw [List.cons_append, CommRing.next64_wordStream_cons, crp_wordStream_append]
  refine ⟨by unfold CommRing.denoteHeadExprK; rw [hlow, hnext], ?_⟩
  unfold CommRing.skipOneExprK
  rw [hlow, CommRing.skip64_wordStream]
  have hdrop : ws.drop (b.length + 1) = tail := by
    dsimp only [ws]; rw [List.cons_append, List.drop_succ_cons, List.drop_left]
  rw [hdrop]

private theorem crp_hyps_flatMap {α : Type} [Ring α] (ctx : Lean.Grind.CommRing.Context α) :
    ∀ (hbs : List (List (BitVec 64))) (tail : List (BitVec 64)),
      (∀ hb ∈ hbs, hb.length < 2 ^ 64 ∧
        ∀ extra, CommRing.denoteExprK ctx hb.length
          (CommRing.wordStream hb + 2 ^ (64 * hb.length) * extra) = 0) →
      let stream := CommRing.wordStream
        (hbs.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++ tail)
      CommRing.denoteHypsStreamK ctx hbs.length stream ∧
      CommRing.skipExprsK hbs.length stream = CommRing.wordStream tail
  | [], tail, _ => ⟨trivial, rfl⟩
  | hb :: rest, tail, hall => by
    rcases hall hb List.mem_cons_self with ⟨hbLt, hbZero⟩
    have hrest := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons]
    rcases crp_block_head_and_skip ctx hb
      (rest.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++ tail) hbLt with ⟨hHead, hSkip⟩
    rcases crp_hyps_flatMap ctx rest tail hrest with ⟨hHypsRest, hSkipRest⟩
    refine ⟨?_, ?_⟩
    · show CommRing.denoteHeadExprK ctx _ = 0 ∧
        CommRing.denoteHypsStreamK ctx rest.length (CommRing.skipOneExprK _)
      rw [hHead, hbZero, hSkip]; exact ⟨rfl, hHypsRest⟩
    · show CommRing.skipExprsK rest.length (CommRing.skipOneExprK _) = _
      rw [hSkip]; exact hSkipRest

private theorem crp_zero_tok_denote {α : Type} [Ring α] (ctx : Lean.Grind.CommRing.Context α) :
    CommRing.denoteExprK ctx [1#64].length
      (CommRing.wordStream [1#64] + 2 ^ (64 * [1#64].length) * 0) = 0 :=
  rfl

private theorem list_len_lt_of_flatMap_le {hbs : List (List (BitVec 64))} {bound : Nat}
    (hle : (hbs.flatMap fun b => BitVec.ofNat 64 b.length :: b).length < bound) :
    ∀ hb ∈ hbs, hb.length < bound := by
  induction hbs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at hle
    intro hb hm
    rcases List.mem_cons.mp hm with rfl | htl
    · omega
    · exact ih (by omega) hb htl

public theorem subBundle_rawSubCrp_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop} {modeFlags : BitVec 64}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubCrpStepOk modeFlags d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  apply Classical.byContradiction
  intro hNotConcl
  cases d with | mk p c =>
  let d : DagView := { prob := p, cert := c }
  rcases hOk with ⟨_, prof, pwords, vmapTids, hPw2, hPwLt, hProfValid, _, hModeLe2, _,
    hypBlocks, goal0, goal1, hNhLen, hLayout, hHypsJust⟩
  let crpMode := (pwords.getD 0 0#64 >>> 32).toNat
  let nExprs := (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat
  let nHyps := if crpMode = 0 then 0 else if crpMode = 1 then nExprs - 2 else nExprs
  change crpMode ≤ 2 at hModeLe2
  change hypBlocks.length = nHyps at hNhLen
  change (if crpMode = 2 then
      pwords.drop 2 = hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)
    else
      nExprs = nHyps + 2 ∧
      pwords.drop 2 =
        hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++
          (BitVec.ofNat 64 goal0.length :: goal0) ++
          (BitVec.ofNat 64 goal1.length :: goal1) ∧
      DagClauseJustifies d premTerms step.header.concl
        (fun ft => DagAtomMatchesCrpItem d prof vmapTids true true ft goal0 goal1)
        (fun ct => DagAtomMatchesCrpItem d prof vmapTids false true ct goal0 goal1)) at hLayout
  have hBodyEq : CommRing.probBody (CommRing.wordStream pwords) =
      CommRing.wordStream (pwords.drop 2) :=
    CommRing.skip64_wordStream pwords 2
  have hDropLt : (pwords.drop 2).length < 2 ^ 64 := by simp only [List.length_drop]; omega
  -- Unified algebraic contradiction over `[CommRing α]` given RPN-evaluation bridge `evalRpn`.
  have runCrp {α : Type} [CommRing α] (wantSort : SmtSort)
      (hWantEq : (if prof = 0 then SmtSort.bv 64
        else if prof = 1 then SmtSort.int else SmtSort.real) = wantSort)
      (defV : Value tm.R tm.U tm.D wantSort)
      (val : Nat → α)
      (hValEq : ∀ i < d.nNodes, d.nodeSortExt i = wantSort →
        (ev i = ev i) ∧ (∀ j < d.nNodes, d.nodeSortExt j = wantSort →
          (ev i = ev j ↔ val i = val j)))
      (ctx : Lean.Grind.CommRing.Context α)
      (evalRpn : ∀ {insts t1 t2?}, CrpRpnMatchesDag d prof vmapTids insts t1 t2? →
        ∀ extra, CommRing.denoteExprK ctx insts.length
          (CommRing.wordStream insts + 2 ^ (64 * insts.length) * extra) =
          match t2? with | none => val t1 | some t2 => val t1 - val t2)
      (hSound0 : crpMode = 0 → nExprs = 2 →
        CommRing.denoteLhsK ctx (CommRing.wordStream pwords) =
          CommRing.denoteRhsK ctx (CommRing.wordStream pwords))
      (hSound1 : crpMode = 1 → 2 ≤ nExprs →
        CommRing.denoteHypsK ctx (nExprs - 2) (CommRing.wordStream pwords) →
        CommRing.denoteGoalLhsK ctx (nExprs - 2) (CommRing.wordStream pwords) =
          CommRing.denoteGoalRhsK ctx (nExprs - 2) (CommRing.wordStream pwords))
      (hSound2 : crpMode = 2 →
        CommRing.denoteHypsK ctx nExprs (CommRing.wordStream pwords) → False) : False := by
    let _ := defV
    have hSubSelf (x : α) : x - x = 0 := by
      rw [Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]
    have stepHypItem {hb : List (BitVec 64)} (hJ : DagClauseJustifies d premTerms step.header.concl
        (fun ft => DagAtomMatchesCrpItem d prof vmapTids false false ft hb [])
        (fun ct => DagAtomMatchesCrpItem d prof vmapTids true false ct hb [])) :
        ∀ extra, CommRing.denoteExprK ctx hb.length
          (CommRing.wordStream hb + 2 ^ (64 * hb.length) * extra) = 0 := by
      have stepOne {tid : Nat} {isNeg : Bool}
          (hAt : DagAtomMatchesCrpItem d prof vmapTids isNeg false tid hb [])
          (hpol : (isNeg = false ∧ holds tid) ∨ (isNeg = true ∧ ¬ holds tid)) :
          ∀ extra, CommRing.denoteExprK ctx hb.length
            (CommRing.wordStream hb + 2 ^ (64 * hb.length) * extra) = 0 := by
        rcases hAt with ⟨eqTid, wantOp, nr, hhdr, _, hnr, har, hop, ha0Lt, ha1Lt, hs0, hs1, hM⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hM
        have hevEq := (wrapped_eq_holds_inv hB.ctx hhdr hnr har hop).1 hpol
        have hvalEq : val nr.a0.toNat = val nr.a1.toNat :=
          ((hValEq _ ha0Lt (hs0.trans hWantEq)).2 _ ha1Lt (hs1.trans hWantEq)).mp hevEq
        intro extra
        rcases hM with h1 | h2 | ⟨hZ1, hE0⟩ | ⟨hZ0, hE1⟩
        · rw [evalRpn h1 extra]; dsimp only; rw [hvalEq, hSubSelf]
        · rw [evalRpn h2 extra]; dsimp only; rw [hvalEq, hSubSelf]
        · have hz : val nr.a1.toNat = 0 := by
            have h0 := evalRpn hZ1 0; rw [crp_zero_tok_denote] at h0; exact h0.symm
          rw [evalRpn hE0 extra]; dsimp only; rw [hvalEq, hz]
        · have hz : val nr.a0.toNat = 0 := by
            have h0 := evalRpn hZ0 0; rw [crp_zero_tok_denote] at h0; exact h0.symm
          rw [evalRpn hE1 extra]; dsimp only; rw [← hvalEq, hz]
      rcases hB.clauseJust hJ hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
      · exact stepOne hm (Or.inl ⟨rfl, hH⟩)
      · exact stepOne hm (Or.inr ⟨rfl, hNH⟩)
    by_cases hm2 : crpMode = 2
    · rw [ite_eq_left hm2] at hLayout
      have hneEq : hypBlocks.length = nExprs := by
        have h := hNhLen; dsimp only [nHyps] at h
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h; exact h
      have hHbLt := list_len_lt_of_flatMap_le (bound := 2 ^ 64) (by rw [← hLayout]; exact hDropLt)
      have hHyps := (crp_hyps_flatMap ctx hypBlocks [] fun hb hMem =>
        ⟨hHbLt hb hMem, stepHypItem (hHypsJust hb hMem)⟩).1
      rw [List.append_nil, ← hLayout, ← hBodyEq, hneEq] at hHyps
      exact hSound2 hm2 hHyps
    · rw [ite_eq_right hm2] at hLayout
      rcases hLayout with ⟨hnExprsEq, hDropEq, hGoalJust⟩
      have hFlatLt :
          (hypBlocks.flatMap fun b => BitVec.ofNat 64 b.length :: b).length < 2 ^ 64 := by
        have h1 := congrArg List.length hDropEq
        simp only [List.length_append, List.length_cons] at h1; omega
      have hG0Lt : goal0.length < 2 ^ 64 := by
        have h1 := congrArg List.length hDropEq
        simp only [List.length_append, List.length_cons] at h1; omega
      have hG1Lt : goal1.length < 2 ^ 64 := by
        have h1 := congrArg List.length hDropEq
        simp only [List.length_append, List.length_cons] at h1; omega
      have hHbLt := list_len_lt_of_flatMap_le hFlatLt
      let goalTail := (BitVec.ofNat 64 goal0.length :: goal0) ++
        (BitVec.ofNat 64 goal1.length :: goal1)
      have hDropEq' : pwords.drop 2 =
          hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++ goalTail := by
        simpa [goalTail, List.append_assoc] using hDropEq
      rcases crp_hyps_flatMap ctx hypBlocks goalTail
        (fun hb hMem => ⟨hHbLt hb hMem, stepHypItem (hHypsJust hb hMem)⟩) with ⟨hHypsS, hSkipS⟩
      rw [← hDropEq', ← hBodyEq] at hHypsS hSkipS
      rcases crp_block_head_and_skip ctx goal0 (BitVec.ofNat 64 goal1.length :: goal1) hG0Lt with
        ⟨hG0Head, hG0Skip⟩
      rcases crp_block_head_and_skip ctx goal1 [] hG1Lt with ⟨hG1Head, _⟩
      simp only [List.append_nil] at hG1Head
      have hGoalDenEq :
          CommRing.denoteExprK ctx goal0.length (CommRing.wordStream goal0 +
            2 ^ (64 * goal0.length) * CommRing.wordStream (BitVec.ofNat 64 goal1.length :: goal1)) =
          CommRing.denoteExprK ctx goal1.length
            (CommRing.wordStream goal1 + 2 ^ (64 * goal1.length) * CommRing.wordStream []) := by
        have hm01 : crpMode = 0 ∨ crpMode = 1 := by omega
        rcases hm01 with hm0 | hm1
        · have hnh0 : hypBlocks.length = 0 := by
            have h := hNhLen; dsimp only [nHyps] at h; rw [ite_eq_left hm0] at h; exact h
          have hne2 : nExprs = 2 := by
            have h := hnExprsEq; dsimp only [nHyps] at h; rw [ite_eq_left hm0] at h; omega
          have hEq0 := hSound0 hm0 hne2
          unfold CommRing.denoteLhsK CommRing.denoteRhsK at hEq0
          rw [hnh0] at hSkipS
          change CommRing.probBody (CommRing.wordStream pwords) =
            CommRing.wordStream goalTail at hSkipS
          rw [hSkipS, hG0Head, hG0Skip, hG1Head] at hEq0
          exact hEq0
        · have hnh1 : hypBlocks.length = nExprs - 2 := by
            have h := hNhLen; dsimp only [nHyps] at h
            rw [ite_eq_right (by omega), ite_eq_left hm1] at h; exact h
          have hge2 : 2 ≤ nExprs := by
            have h := hnExprsEq; dsimp only [nHyps] at h
            rw [ite_eq_right (by omega), ite_eq_left hm1] at h; omega
          rw [hnh1] at hHypsS hSkipS
          have hEq1 := hSound1 hm1 hge2 hHypsS
          unfold CommRing.denoteGoalLhsK CommRing.denoteGoalRhsK at hEq1
          rw [hSkipS, hG0Head, hG0Skip, hG1Head] at hEq1
          exact hEq1
      have stepGoalItem {tid : Nat} {isNeg : Bool}
          (hAt : DagAtomMatchesCrpItem d prof vmapTids isNeg true tid goal0 goal1)
          (hpol : (isNeg = true ∧ holds tid) ∨ (isNeg = false ∧ ¬ holds tid)) : False := by
        rcases hAt with ⟨eqTid, wantOp, nr, hhdr, _, hnr, har, hop, ha0Lt, ha1Lt, hs0, hs1, hM⟩
        simp only [↓reduceIte] at hM
        have hevNe := (wrapped_eq_holds_inv hB.ctx hhdr hnr har hop).2 hpol
        have hvalNe : val nr.a0.toNat ≠ val nr.a1.toNat := fun hEq =>
          hevNe (((hValEq _ ha0Lt (hs0.trans hWantEq)).2 _ ha1Lt (hs1.trans hWantEq)).mpr hEq)
        rcases hM with ⟨hM0, hM1⟩ | ⟨hM0, hM1⟩
        · rw [evalRpn hM0 _, evalRpn hM1 _] at hGoalDenEq; exact hvalNe hGoalDenEq
        · rw [evalRpn hM0 _, evalRpn hM1 _] at hGoalDenEq; exact hvalNe hGoalDenEq.symm
      rcases hB.clauseJust hGoalJust hPrems hNotConcl with ⟨ft, _, hm, hH⟩ | ⟨ct, _, hm, hNH⟩
      · exact stepGoalItem hm (Or.inl ⟨rfl, hH⟩)
      · exact stepGoalItem hm (Or.inr ⟨rfl, hNH⟩)
  rcases hProfValid with ⟨_, rfl, hBvValid⟩ | ⟨_, _, hProf12, hIntValid⟩
  · let bval : Nat → BitVec 64 := fun i => (castDynVal? (.bv 64) (ev i)).getD 0#64
    let ctx : Lean.Grind.CommRing.Context (BitVec 64) :=
      rarrayOfFn (fun v => bval (vmapTids.getD v 0).toNat) vmapTids.length
    have hctxV (v : Nat) (hv : v < vmapTids.length) :
        ctx.get v = bval (vmapTids.getD v 0).toNat := rarrayOfFn_get _ (Nat.le_of_lt hv)
    refine runCrp (.bv 64) rfl 0#64 bval
      (fun i hi hsi => ⟨rfl, fun j hj hsj =>
        pureDag_ev_eq_typed_iff hB.ctx hi hj hsi hsj 0#64⟩)
      ctx
      (fun hM extra => by
        have h2 := hM.2; simp only [↓reduceIte] at h2
        exact h2 bval ctx (hB.bvHom 64) hctxV extra)
      (fun hm0 _ => by
        rcases hBvValid.2 with ⟨_, _, hS⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
        · exact hS ctx
        · exact absurd (hm0.symm.trans hm) (by decide)
        · exact absurd (hm0.symm.trans hm) (by decide))
      (fun hm1 _ hH => by
        rcases hBvValid.2 with ⟨hm, _⟩ | ⟨_, _, hS⟩ | ⟨hm, _⟩
        · exact absurd (hm1.symm.trans hm) (by decide)
        · exact hS ctx hH
        · exact absurd (hm1.symm.trans hm) (by decide))
      (fun hm2 hH => by
        rcases hBvValid.2 with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hS⟩
        · exact absurd (hm2.symm.trans hm) (by decide)
        · exact absurd (hm2.symm.trans hm) (by decide)
        · exact hS ctx hH)
  · rcases hProf12 with rfl | ⟨rfl, _⟩
    · let ival : Nat → Int := fun i => (castDynVal? .int (ev i)).getD 0
      let ctx : Lean.Grind.CommRing.Context Int :=
        rarrayOfFn (fun v => ival (vmapTids.getD v 0).toNat) vmapTids.length
      have hctxV (v : Nat) (hv : v < vmapTids.length) :
          ctx.get v = ival (vmapTids.getD v 0).toNat := rarrayOfFn_get _ (Nat.le_of_lt hv)
      refine runCrp .int rfl 0 ival
        (fun i hi hsi => ⟨rfl, fun j hj hsj =>
          pureDag_ev_eq_typed_iff hB.ctx hi hj hsi hsj 0⟩)
        ctx
        (fun hM extra => by
          have h2 := hM.2
          simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at h2
          exact h2 ival ctx hB.intHom hctxV extra)
        (fun hm0 _ => by
          rcases hIntValid.2 with ⟨_, _, hS⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hS ctx
          · exact absurd (hm0.symm.trans hm) (by decide)
          · exact absurd (hm0.symm.trans hm) (by decide))
        (fun hm1 _ hH => by
          rcases hIntValid.2 with ⟨hm, _⟩ | ⟨_, _, hS⟩ | ⟨hm, _⟩
          · exact absurd (hm1.symm.trans hm) (by decide)
          · exact hS ctx hH
          · exact absurd (hm1.symm.trans hm) (by decide))
        (fun hm2 hH => by
          rcases hIntValid.2 with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hS⟩
          · exact absurd (hm2.symm.trans hm) (by decide)
          · exact absurd (hm2.symm.trans hm) (by decide)
          · exact hS ctx hH)
    · letI : RealField tm.R := tm.realField
      haveI : IsCharP tm.R 0 := RealField.isCharZero
      let ival : Nat → Int := fun i => (castDynVal? .int (ev i)).getD 0
      let rval : Nat → tm.R := fun i => (castDynVal? .real (ev i)).getD 0
      let ctx : Lean.Grind.CommRing.Context tm.R :=
        rarrayOfFn (fun v => rval (vmapTids.getD v 0).toNat) vmapTids.length
      have hctxV (v : Nat) (hv : v < vmapTids.length) :
          ctx.get v = rval (vmapTids.getD v 0).toNat := rarrayOfFn_get _ (Nat.le_of_lt hv)
      refine runCrp .real rfl (0 : tm.R) rval
        (fun i hi hsi => ⟨rfl, fun j hj hsj =>
          pureDag_ev_eq_typed_iff hB.ctx hi hj hsi hsj (0 : tm.R)⟩)
        ctx
        (fun hM extra => by
          have h2 := hM.2
          simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide,
            ↓reduceIte] at h2
          exact h2 tm.R ival rval ctx hB.realHom hctxV extra)
        (fun hm0 _ => by
          rcases hIntValid.2 with ⟨_, _, hS⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hS ctx
          · exact absurd (hm0.symm.trans hm) (by decide)
          · exact absurd (hm0.symm.trans hm) (by decide))
        (fun hm1 _ hH => by
          rcases hIntValid.2 with ⟨hm, _⟩ | ⟨_, _, hS⟩ | ⟨hm, _⟩
          · exact absurd (hm1.symm.trans hm) (by decide)
          · exact hS ctx hH
          · exact absurd (hm1.symm.trans hm) (by decide))
        (fun hm2 hH => by
          rcases hIntValid.2 with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, hS⟩
          · exact absurd (hm2.symm.trans hm) (by decide)
          · exact absurd (hm2.symm.trans hm) (by decide)
          · exact hS ctx hH)

/-! ## 6. Unified `RawSubDispatchStepOk` & `RawCheckCoreRuleOk` Soundness -/

public theorem subBundle_rawSubDispatch_sound {d : DagView} {tm : TheoryModel}
    {ev : Nat → DynVal tm.R tm.U tm.D} {holds : Nat → Prop} {modeFlags : BitVec 64}
    (hB : SubEvalBundle d tm ev holds) {step : StepRec} {premTerms : List TermId}
    (hOk : RawSubDispatchStepOk modeFlags d.prob d.cert step premTerms)
    (hPrems : ∀ t ∈ premTerms, holds t.toNat) :
    holds step.header.concl.toNat := by
  rcases hOk with hAc | hCc | hLrat | hLfk | hBvp | hCrp | hBb | hCs | hArt
  · exact subBundle_rawSubAc_sound hB hAc
  · exact subBundle_rawSubCc_sound hB hCc hPrems
  · exact subBundle_rawSubLrat_sound hB hLrat hPrems
  · exact subBundle_rawSubLfk_sound hB hLfk hPrems
  · exact subBundle_rawSubBvp_sound hB hBvp hPrems
  · exact subBundle_rawSubCrp_sound hB hCrp hPrems
  · exact subBundle_rawSubLiaBb_sound hB hBb hPrems
  · exact subBundle_rawSubLiaCutsat_sound hB hCs hPrems
  · exact subBundle_rawSubArt_sound hB hArt hPrems

/-- **`.qfBasic` Soundness of `RawSubDispatchStepOk` (`0x0081..0x0088`) (`<= std3`).** -/
public theorem rawSubDispatchStepOk_sound (modeFlags : BitVec 64) :
    StepRuleSoundUnder anyModelPred (RawSubDispatchStepOk modeFlags) := by
  intro p c step premTerms ⟨allSorts, allSyms, allNodes, hdag⟩ hR M _ hprems
  exact subBundle_rawSubDispatch_sound (subEvalBundle_qfBasic hdag ((DagView.mk p c).liftModel M))
    hR hprems

/-- **`.fullDtQuant` Soundness of `RawSubDispatchStepOk` (`0x0081..0x0088`) (`<= std3`).** -/
public theorem rawSubDispatchStepOk_soundDt (modeFlags : BitVec 64) :
    StepRuleSoundDt (RawSubDispatchStepOk modeFlags) := by
  intro p c allSorts allSyms allNodes step premTerms
  dsimp only
  intro _ _ hvt hsb _ _ _ hR M₀ _ hprems
  exact subBundle_rawSubDispatch_sound
    (subEvalBundle_fullDtQuant hvt hsb ((DagView.mk p c).liftModelExt M₀))
    hR fun t ht => (hprems t ht).2

/-- **Phase-1 Soundness of `RawPhase1CoreRuleOk` (`<= std3`).** -/
public theorem rawPhase1CoreRuleOk_sound :
    StepRuleSoundUnder anyModelPred RawPhase1CoreRuleOk := by
  intro p c step premTerms hwf ⟨hqf, hndt, m, hRule⟩ M hMP hprems
  rcases hRule with ⟨_, hCnf⟩ | hSub | ⟨_, _, hDtQ⟩ | ⟨_, _, hArr⟩
  · exact rawTseitinStepOk_sound p c step premTerms hwf hCnf M hMP hprems
  · exact rawSubDispatchStepOk_sound m p c step premTerms hwf hSub M hMP hprems
  · rcases hwf with ⟨_, _, _, hdag⟩
    exact (not_rawDtQuantStepOk_of_qf_noDt hdag.1 hqf hndt hDtQ).elim
  · exact rawArrayStepOk_sound p c step premTerms hwf hArr M hMP hprems

/-- **Extended `.fullDtQuant` Soundness of `RawCheckCoreRuleOk` (`<= std3`).** -/
public theorem rawCheckCoreRuleOk_soundDt (modeFlags : BitVec 64) :
    StepRuleSoundDt (RawCheckCoreRuleOk modeFlags) := by
  intro p c allSorts allSyms allNodes step premTerms
  dsimp only
  intro hpWf hcWf hvt hsb hdtWf hconclLt hconclBool hR M₀ hdtAx hprems
  rcases hR with ⟨_, hCnf⟩ | hSub | ⟨_, _, hDtQ⟩ | ⟨_, _, hArr⟩
  · exact rawTseitinStepOk_soundDt p c allSorts allSyms allNodes step premTerms
      hpWf hcWf hvt hsb hdtWf hconclLt hconclBool hCnf M₀ hdtAx hprems
  · exact rawSubDispatchStepOk_soundDt modeFlags p c allSorts allSyms allNodes step premTerms
      hpWf hcWf hvt hsb hdtWf hconclLt hconclBool hSub M₀ hdtAx hprems
  · exact rawDtQuantStepOk_soundDt p c allSorts allSyms allNodes step premTerms
      hpWf hcWf hvt hsb hdtWf hconclLt hconclBool hDtQ M₀ hdtAx hprems
  · exact rawArrayStepOk_soundDt p c allSorts allSyms allNodes step premTerms
      hpWf hcWf hvt hsb hdtWf hconclLt hconclBool hArr M₀ hdtAx hprems

/-! ## 7. End-to-End Replay `Unsat` (`Phase 1`) & `UnsatDt` (`Sundance` / `.fullDtQuant`) -/

/-- **End-to-End Phase-1 Unsatisfiability (`<= std3`)**:
any `RawProofOk RawPhase1CoreRuleOk p c` derivation establishes `p.Unsat`. -/
public theorem unsat_of_rawProofOk_phase1 {p : Prob} {c : Cert}
    (h : RawProofOk RawPhase1CoreRuleOk p c) : p.Unsat :=
  fun M hSat =>
    ProofOk_unsatUnder rawPhase1CoreRuleOk_sound (proofOk_of_rawProofOk h) M trivial hSat

private def ScopeStackExtWf : Nat → List (Nat × TermId) → Prop
  | _, [] => True
  | stepIdx, (startStep, _) :: rest => startStep < stepIdx ∧ ScopeStackExtWf startStep rest

private theorem scopeStackExtWf_mono :
    ∀ {idx idx' : Nat} {scs : List (Nat × TermId)},
      ScopeStackExtWf idx scs → idx ≤ idx' → ScopeStackExtWf idx' scs
  | _, _, [], _, _ => trivial
  | _, _, (_, _) :: _, ⟨hLt, hRest⟩, hLe => ⟨Nat.lt_of_lt_of_le hLt hLe, hRest⟩

private def ActiveScopeHypsExt (d : DagView) (M : Model d.sigExt)
    (scs : List (Nat × TermId)) (j : Nat) : Prop :=
  ∀ sc ∈ scs, sc.1 ≤ j → d.holdsTermExt M sc.2

private def AllScopeHypsExt (d : DagView) (M : Model d.sigExt)
    (scs : List (Nat × TermId)) : Prop :=
  ∀ sc ∈ scs, d.holdsTermExt M sc.2

private theorem allScopeHypsExt_of_active {d : DagView} {M : Model d.sigExt} :
    ∀ {idx : Nat} {scs : List (Nat × TermId)},
      ScopeStackExtWf idx scs → ActiveScopeHypsExt d M scs idx → AllScopeHypsExt d M scs
  | _, [], _, _ => fun _ hm => by cases hm
  | idx, sc :: rest, ⟨hLt, hRest⟩, hAct => fun sc' hMem => by
    rcases List.mem_cons.mp hMem with rfl | hTl
    · exact hAct _ List.mem_cons_self (Nat.le_of_lt hLt)
    · exact allScopeHypsExt_of_active (scopeStackExtWf_mono hRest (Nat.le_of_lt hLt))
        (fun s hs hle => hAct s (List.mem_cons_of_mem _ hs) hle) sc' hTl

private def ReplayInvExt (d : DagView) (M : Model d.sigExt)
    (stepIdx : Nat) (facts : Array (Option TermId)) (scopes : List (Nat × TermId)) : Prop :=
  facts.size = stepIdx ∧
  ScopeStackExtWf stepIdx scopes ∧
  ∀ j tid, facts[j]? = some (some tid) →
    tid.toNat < d.nNodes ∧ (ActiveScopeHypsExt d M scopes j → d.holdsTermExt M tid)

private theorem rawResolvePrems?_holdsExt {d : DagView} {M : Model d.sigExt}
    {stepIdx : Nat} {facts : Array (Option TermId)} {scopes : List (Nat × TermId)}
    (hInv : ReplayInvExt d M stepIdx facts scopes) (hAll : AllScopeHypsExt d M scopes) :
    ∀ {prems : List FactId} {tids : List TermId},
      rawResolvePrems? stepIdx facts prems = some tids →
      ∀ t ∈ tids, t.toNat < d.nNodes ∧ d.holdsTermExt M t
  | [], tids, hRes, _, hMem => by
    simp only [rawResolvePrems?, Option.some.injEq] at hRes; subst hRes; cases hMem
  | pf :: rest, tids, hRes, t, hMem => by
    unfold rawResolvePrems? at hRes
    by_cases hpf : pf.toNat < stepIdx; rotate_left; · simp [hpf] at hRes
    simp only [hpf, ↓reduceIte] at hRes
    cases hf : facts[pf.toNat]? with
    | none => rw [hf] at hRes; cases hRes
    | some o =>
      cases o with
      | none => rw [hf] at hRes; cases hRes
      | some tid =>
        rw [hf] at hRes
        cases hr : rawResolvePrems? stepIdx facts rest with
        | none => rw [hr] at hRes; cases hRes
        | some restTids =>
          rw [hr] at hRes; simp only [Option.some.injEq] at hRes; subst hRes
          rcases List.mem_cons.mp hMem with rfl | hTl
          · rcases hInv.2.2 pf.toNat t hf with ⟨hLt, hImp⟩
            exact ⟨hLt, hImp fun sc hsc _ => hAll sc hsc⟩
          · exact rawResolvePrems?_holdsExt hInv hAll hr t hTl

private theorem replayInvExt_push_same {d : DagView} {M : Model d.sigExt}
    {stepIdx : Nat} {facts : Array (Option TermId)} {scopes : List (Nat × TermId)} {concl : TermId}
    (hInv : ReplayInvExt d M stepIdx facts scopes) (hTot : concl.toNat < d.nNodes)
    (hHold : ActiveScopeHypsExt d M scopes stepIdx → d.holdsTermExt M concl) :
    ReplayInvExt d M (stepIdx + 1) (facts.push (some concl)) scopes := by
  rcases hInv with ⟨hSz, hScWf, hFacts⟩
  refine ⟨by simp [hSz], scopeStackExtWf_mono hScWf (Nat.le_succ _), fun j tid hfj => ?_⟩
  by_cases hlt : j < stepIdx
  · simp only [Array.getElem?_push, show j ≠ facts.size by omega, ↓reduceIte] at hfj
    exact hFacts j tid hfj
  · by_cases he : j = facts.size
    · subst he; simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at hfj
      subst hfj; exact ⟨hTot, by simpa [hSz] using hHold⟩
    · simp only [Array.getElem?_push, he, ↓reduceIte] at hfj
      rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj

/-- **End-to-End `.fullDtQuant` Unsatisfiability under `DtModelAxioms` (`<= std3`)**:
any `RawProofOkExt modeFlags (RawCheckCoreRuleOk modeFlags) p c` derivation with
`ModeWf modeFlags = .fullDtQuant` establishes `p.UnsatDt`. -/
public theorem unsatDt_of_rawProofOkExt {modeFlags : BitVec 64} {p : Prob} {c : Cert}
    (hMode : ModeWf modeFlags = .fullDtQuant)
    (h : RawProofOkExt modeFlags (RawCheckCoreRuleOk modeFlags) p c) : p.UnsatDt := by
  rcases h with ⟨allSorts, allSyms, allNodes, idxFin, factsFin, lastTid,
    hpWf, hcWf, hvt, hsb, hdtImp, hSteps, hPos, hLast, hFalse⟩
  rw [hMode] at hvt
  have hdtWf := hdtImp hMode
  let d : DagView := ⟨p, c⟩
  rcases allNodes_full_sort_spec (d := d) hvt with ⟨hNodesSz, hNodeSort⟩
  have hRuleSound := rawCheckCoreRuleOk_soundDt modeFlags
  intro M₀ hdtAx ⟨hAsserts, hLemmas⟩
  let M : Model d.sigExt := d.liftModelExt M₀
  have hProbAgree := (evalNodeExt?_typed hvt hsb hdtWf hdtAx).2.1
  have holdsOfProb {tid : TermId} (hP : tid.toNat < p.nodes.size ∧ p.holdsTermExt M₀ tid) :
      d.holdsTermExt M tid := by
    rcases hP with ⟨hltP, hHoldP⟩
    unfold DagView.holdsTermExt DagView.holdsNodeExt
    unfold Prob.holdsTermExt DagView.holdsTermExt DagView.holdsNodeExt at hHoldP
    rw [hProbAgree tid.toNat hltP VarEnv.empty]
    unfold Prob.evalNodeExt?
    cases hE : (DagView.ofProb p).evalNodeExt? ((DagView.ofProb p).liftModelExt M₀)
        tid.toNat VarEnv.empty <;>
      (rw [hE] at hHoldP; exact hHoldP)
  have stepPres : ∀ {steps : List StepRec} {idx : Nat} {fs : Array (Option TermId)}
      {scs : List (Nat × TermId)},
      ReplayInvExt d M idx fs scs →
      RawStepsOkExt modeFlags (RawCheckCoreRuleOk modeFlags) p c allNodes
        idx fs scs steps idxFin factsFin [] →
      ReplayInvExt d M idxFin factsFin [] := by
    intro steps; induction steps with
    | nil =>
      intro idx fs scs hInv ⟨rfl, rfl, rfl⟩; exact hInv
    | cons step rest ih =>
      intro idx fs scs hInv ⟨fs1, scs1, hStep, hRest⟩
      apply ih _ hRest
      rcases hStep with ⟨_, ⟨hConclLt, hConclS⟩, opc, premTerms, _, _, hRes, hBody⟩
      have hConclTot : step.header.concl.toNat < d.nNodes := hNodesSz ▸ hConclLt
      have hConclBool : d.nodeSortExt step.header.concl.toNat = .bool :=
        (hNodeSort _ hConclLt).symm.trans hConclS
      cases opc with
      | assume =>
        rcases hBody with ⟨_, _, _, ⟨slot, _, hSlotLt, hSlotEq⟩, rfl, rfl⟩
        exact replayInvExt_push_same hInv hConclTot fun _ => by
          rw [← hSlotEq]; exact holdsOfProb (hAsserts _ (Array.mem_toList_iff.mpr
            (Array.getElem_mem hSlotLt)))
      | lemma =>
        rcases hBody with ⟨_, _, ⟨slot, _, hSlotLt, hSlotEq⟩, rfl, rfl⟩
        exact replayInvExt_push_same hInv hConclTot fun _ => by
          rw [← hSlotEq]; exact holdsOfProb (hLemmas _ (Array.mem_toList_iff.mpr
            (Array.getElem_mem hSlotLt)))
      | push =>
        rcases hBody with ⟨_, _, _, _, rfl, rfl⟩
        rcases hInv with ⟨hSz, hScWf, hFacts⟩
        refine ⟨by simp [hSz], ⟨Nat.lt_succ_self idx, hScWf⟩, fun j tid hfj => ?_⟩
        by_cases hlt : j < idx
        · simp only [Array.getElem?_push, show j ≠ fs.size by omega, ↓reduceIte] at hfj
          rcases hFacts j tid hfj with ⟨hTidLt, hHold⟩
          exact ⟨hTidLt, fun hAct => hHold fun sc hm hle =>
            hAct sc (List.mem_cons_of_mem _ hm) hle⟩
        · by_cases he : j = idx
          · subst he; simp only [Array.getElem?_push, hSz, ↓reduceIte, Option.some.injEq] at hfj
            subst hfj
            exact ⟨hConclTot, fun hAct =>
              hAct (j, step.header.concl) List.mem_cons_self (Nat.le_refl _)⟩
          · have hneSz : j ≠ fs.size := by omega
            simp only [Array.getElem?_push, hneSz, ↓reduceIte] at hfj
            rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj
      | pop =>
        rcases hInv with ⟨hSz, hScWf, hFacts⟩
        rcases hBody with ⟨_, pushIdx, hypTid, restSc, bodyTid,
          hScEq, _, _, hPremEq, hImp, hSc1Eq, hPopUpd⟩
        rw [hSc1Eq]
        rcases hPopUpd with ⟨hSz', hNewAt, hKeepLt, hCleared⟩
        rw [hScEq] at hScWf hFacts; rcases hScWf with ⟨hStartLt, hRestWf⟩
        refine ⟨hSz', scopeStackExtWf_mono hRestWf (by omega), fun j tid hfj => ?_⟩
        by_cases hjLt : j < pushIdx
        · rw [hKeepLt j hjLt] at hfj; rcases hFacts j tid hfj with ⟨hTidLt, hHold⟩
          refine ⟨hTidLt, fun hAct => hHold fun sc' hm hle => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hmemRest
          · omega
          · exact hAct sc' hmemRest hle
        · by_cases hjMid : j < idx
          · rw [hCleared j (Nat.le_of_not_lt hjLt) hjMid] at hfj; cases hfj
          · by_cases hjEq : j = idx
            · subst hjEq; rw [hNewAt, Option.some.injEq, Option.some.injEq] at hfj; subst hfj
              refine ⟨hConclTot, fun hAct =>
                holdsTermExt_implies_of hvt hsb M hConclTot hImp fun hAsm => ?_⟩
              have hAllRest := allScopeHypsExt_of_active
                (scopeStackExtWf_mono hRestWf (Nat.le_of_lt hStartLt)) hAct
              have hAllCur : AllScopeHypsExt d M ((pushIdx, hypTid) :: restSc) := fun sc' hm => by
                rcases List.mem_cons.mp hm with rfl | htl
                · exact hAsm
                · exact hAllRest sc' htl
              have hScCurWf : ScopeStackExtWf j ((pushIdx, hypTid) :: restSc) :=
                ⟨hStartLt, hRestWf⟩
              exact (rawResolvePrems?_holdsExt ⟨hSz, hScCurWf, hFacts⟩ hAllCur hRes
                bodyTid (by simp [hPremEq])).2
            · rw [Array.getElem?_eq_none (by omega)] at hfj; cases hfj
      | _ =>
        rcases hBody with ⟨hR, rfl, rfl⟩
        exact replayInvExt_push_same hInv hConclTot fun hAct =>
          hRuleSound p c allSorts allSyms allNodes step premTerms
            hpWf hcWf hvt hsb hdtWf hConclTot hConclBool hR M₀ hdtAx
            (rawResolvePrems?_holdsExt hInv (allScopeHypsExt_of_active hInv.2.1 hAct) hRes)
  have hInit : ReplayInvExt d M 0 #[] [] :=
    ⟨rfl, trivial, fun _ _ hf => by simp at hf⟩
  have hFin := stepPres hInit hSteps
  have hHoldLast : d.holdsTermExt M lastTid :=
    (hFin.2.2 (idxFin - 1) lastTid hLast).2 fun _ hm => by cases hm
  exact holdsTermExt_false_elim hFalse hHoldLast

/-- End-to-end C0 byte-entry soundness for `cpc_check_phase1_core_bytes`: on `r = 1#64`,
`in0` and `cert` decode to `(p, rom, c)` with `p.Wf` and `p.Unsat` (`<= std3`). -/
public theorem cpc_check_phase1_core_bytes_unsat
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hLen0 : in0Len.toNat = in0.length) (hLenC : certLen.toNat = cert.length)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m) :
    Func.wp checkCoreExtEnv Src.SubAcCrpLia.Entry.cpc_check_phase1_core_bytes_body
      (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨ r = 1#64) ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' ∧
        (r = 1#64 → ∃ (p : Prob) (rom : List UInt8) (c : Cert),
          splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧ p.Wf ∧ p.Unsat))
      X := by
  apply Sub.cpc_check_phase1_core_bytes_wp checkCoreExtEnv RawPhase1CoreRuleOk
    (has_cpc_validate_dag (sat_validate_of_local sat_local_checkCoreExtEnv))
    (has_cpc_replay_loop_local sat_local_checkCoreExtEnv)
  refine ⟨in0, cert, F, hLen0, hLenC, hm, fun r m' hr01 hm' hOk => ⟨hr01, hm', fun hr1 => ?_⟩⟩
  rcases hOk hr1 with ⟨p, rom, c, hsp, hdc, hpwf, hraw⟩
  exact ⟨p, rom, c, hsp, hdc, hpwf, unsat_of_rawProofOk_phase1 hraw⟩

/-- End-to-end C0 byte-entry soundness for `cpc_check_sundance_core_bytes`: on `r = 1#64`,
`in0` and `cert` decode to `(p, rom, c)` with `Wire.DtDeclsWf p` and `p.UnsatDt` (`<= std3`). -/
public theorem cpc_check_sundance_core_bytes_unsatDt
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hLen0 : in0Len.toNat = in0.length) (hLenC : certLen.toNat = cert.length)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m) :
    Func.wp checkCoreExtEnv Src.SubAcCrpLia.Entry.cpc_check_sundance_core_bytes_body
      (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨ r = 1#64) ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' ∧
        (r = 1#64 → ∃ (p : Prob) (rom : List UInt8) (c : Cert),
          splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧
          Wire.DtDeclsWf p ∧ p.UnsatDt))
      X := by
  apply Sub.cpc_check_sundance_core_bytes_wp checkCoreExtEnv RawCheckCoreRuleOk
    (Validate.has_cpc_validate_cert_mode (sat_ext_of_local sat_local_checkCoreExtEnv))
    (has_cpc_carve_work (sat_validate_of_local sat_local_checkCoreExtEnv))
    (has_cpc_replay_loop_ext (sat_subAcCrpLia_of_local sat_local_checkCoreExtEnv))
  refine ⟨in0, cert, F, hLen0, hLenC, hm, fun r m' hr01 hm' hOk => ⟨hr01, hm', fun hr1 => ?_⟩⟩
  rcases hOk hr1 with ⟨p, rom, c, hsp, hdc, hdtWf, hraw⟩
  exact ⟨p, rom, c, hsp, hdc, hdtWf, unsatDt_of_rawProofOkExt rfl hraw⟩

/-! ## 8. Compile-Time `#assert_std3` Kernel Axiom Audits -/

#assert_std3 rawSubDispatchStepOk_sound
#assert_std3 rawSubDispatchStepOk_soundDt
#assert_std3 rawArrayStepOk_sound
#assert_std3 rawArrayStepOk_soundDt
#assert_std3 rawPhase1CoreRuleOk_sound
#assert_std3 rawCheckCoreRuleOk_soundDt
#assert_std3 unsat_of_rawProofOk_phase1
#assert_std3 unsatDt_of_rawProofOkExt
#assert_std3 cpc_check_phase1_core_bytes_unsat
#assert_std3 cpc_check_sundance_core_bytes_unsatDt

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
