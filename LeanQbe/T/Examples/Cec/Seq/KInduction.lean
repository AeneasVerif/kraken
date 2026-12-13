/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.AigGrind
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.SubAig
public import LeanQbe.T.Examples.Cec.Seq.KInductionCore

/-!
# Constructive `k`-Step AIG Unrolling Miters & Counterexample Soundness (`Cec.Seq.KInduction`)

Public entry point re-exporting `KInductionCore` (`KIndBase`, `KIndStep`,
`kInduction_implies_traceEquiv`, `kInduction_with_inv`, `GenSimRel`, `genSim_implies_traceEquiv`,
`RetimeGateCut`, `retimeForward_traceEquiv`, `retimeBackward_traceEquiv`) and providing:
- `unrollKBaseMiter` / `unrollKBaseMiterWithInv`, `unrollKStepMiter` / `unrollKStepMiterWithInv`:
  constructive `k`-step AIG unrolling miters.
- `aig_kInduction_implies_traceEquiv`, `aig_kInduction_with_inv`: end-to-end bridges from
  2-valued `MiterEquiv` to unbounded `TraceEquiv`.
- `KIndBaseCex`, `kIndBase_cex_implies_witness`, `kIndBase_cex_implies_notTraceEquiv`:
  counterexample soundness turning a base-case `MiterNonEquiv` into a finite-trace
  divergence witnessing `¬ TraceEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind

local grind_pattern Aig.pushNode_extends => g.pushNode lhs rhs
local grind_pattern appendSubAig_extends => appendSubAig g sub atomLits
local grind_pattern pushGuardedPairs_extends => pushGuardedPairs g guardLit pairs
local grind_pattern Aig.extends_trans => g₁ ≤ g₂, g₂ ≤ g₃

@[expose] public section

/-! ## 1. Constructive `k`-Step Unrolled Base & Step AIG Miters -/

/-- State carried across unrolling steps in `unrollBaseLoop`. -/
structure BaseUnrollState (gold impl : SeqCircuit) where
  aig : Aig
  curG : Fin gold.nReg → UInt32
  curI : Fin impl.nReg → UInt32
  guardLit : UInt32
  rawPairs : List (UInt32 × UInt32)

/-- Recursive `m`-step unrolling loop for the `k`-induction base miter. -/
def unrollBaseLoop {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv))
    (st0 : BaseUnrollState gold impl) : Nat → BaseUnrollState gold impl
  | 0 => st0
  | t + 1 =>
    let prev := unrollBaseLoop caG caI hIn hOut invOpt st0 t
    let emb := embedCircStep caG caI hIn hOut prev.aig prev.guardLit prev.curG prev.curI t
    let outPairs := (List.finRange gold.nOut).map fun j => (emb.outG j, emb.outI j)
    match invOpt with
    | none =>
      { aig := emb.aig, curG := emb.nextG, curI := emb.nextI, guardLit := emb.guardLit,
        rawPairs := prev.rawPairs ++ outPairs }
    | some inv =>
      let resInv := appendSubAig emb.aig inv.aig (stepRelAtomLits gold impl prev.curG prev.curI)
      { aig := resInv.1, curG := emb.nextG, curI := emb.nextI, guardLit := emb.guardLit,
        rawPairs := prev.rawPairs ++ outPairs ++ [(resInv.2 inv.relLit, 1)] }

/-- Helper returning the node count of an optional state-relation AIG (avoids dependent `match`
capture in theorem binders). -/
@[simp] def invNodeCount {gold impl : SeqCircuit} {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) : Nat :=
  match invOpt with
  | none => 0
  | some inv => inv.aig.nodes.size

/-- Node-count upper bound for `unrollKBaseMiter` / `unrollKBaseMiterWithInv`. -/
def kBaseNodeBound {gold impl : SeqCircuit} {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (initAig : StateRelAig gold impl initRel) (k : Nat) (invNodes : Nat := 0) : Nat :=
  gold.nReg + impl.nReg + k * gold.nIn + 1 +
    initAig.aig.nodes.size + k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodes) +
    2 * (k * (gold.nOut + 1))

/-- Constructive `k`-step AIG base miter (for `k` cycles `0 .. k - 1`), optionally
checking an invariant `invOpt`. -/
def unrollKBaseBuild {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat) : CecMiter :=
  let A := gold.nReg + impl.nReg + k * gold.nIn
  let g0 : Aig := { A := A, nodes := #[] }
  let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
  let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
  let resInit := appendSubAig g0 initAig.aig (stepRelAtomLits gold impl curG0 curI0)
  let st0 : BaseUnrollState gold impl :=
    { aig := resInit.1, curG := curG0, curI := curI0,
      guardLit := resInit.2 initAig.relLit, rawPairs := [] }
  let stEnd := unrollBaseLoop caG caI hIn hOut invOpt st0 k
  let (gFin, outs) := pushGuardedPairs stEnd.aig stEnd.guardLit stEnd.rawPairs
  ⟨gFin, outs⟩

/-- Constructive `k`-step AIG base miter without invariant. -/
def unrollKBaseMiter {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (k : Nat) : CecMiter :=
  unrollKBaseBuild caG caI hIn hOut initAig (Inv := fun _ _ => True) none k

/-- Constructive `k`-step AIG base miter with auxiliary invariant `invAig`. -/
def unrollKBaseMiterWithInv {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invAig : StateRelAig gold impl Inv) (k : Nat) : CecMiter :=
  unrollKBaseBuild caG caI hIn hOut initAig (some invAig) k

/-- State carried across unrolling steps in `unrollStepLoop`. -/
structure StepUnrollState (gold impl : SeqCircuit) where
  aig : Aig
  curG : Fin gold.nReg → UInt32
  curI : Fin impl.nReg → UInt32
  guardLit : UInt32

/-- Recursive `m`-step unrolling prefix for the `k`-induction inductive step miter. -/
def unrollStepLoop {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv))
    (st0 : StepUnrollState gold impl) : Nat → StepUnrollState gold impl
  | 0 => st0
  | t + 1 =>
    let prev := unrollStepLoop caG caI hIn hOut invOpt st0 t
    let emb := embedCircStep caG caI hIn hOut prev.aig prev.guardLit prev.curG prev.curI t
    let pEqs := pushConjoinEqs emb.aig emb.guardLit
      (fun j => if h : j < gold.nOut then emb.outG ⟨j, h⟩ else 0)
      (fun j => if h : j < gold.nOut then emb.outI ⟨j, h⟩ else 0)
      gold.nOut
    match invOpt with
    | none =>
      { aig := pEqs.1, curG := emb.nextG, curI := emb.nextI, guardLit := pEqs.2 }
    | some inv =>
      let resInv := appendSubAig pEqs.1 inv.aig (stepRelAtomLits gold impl prev.curG prev.curI)
      let pInv := resInv.1.pushNode pEqs.2 (resInv.2 inv.relLit)
      { aig := pInv.1, curG := emb.nextG, curI := emb.nextI, guardLit := pInv.2 }

/-- Node-count upper bound for `unrollKStepMiter` / `unrollKStepMiterWithInv`. -/
def kStepNodeBound {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl) (k : Nat) (invNodes : Nat := 0) : Nat :=
  gold.nReg + impl.nReg + (k + 1) * gold.nIn + 1 +
    (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodes) +
    k * (4 * gold.nOut + 1) + 2 * (gold.nOut + 1)

/-- Constructive `k`-step AIG inductive step miter (`k` hypothesis cycles `0 .. k - 1`
followed by target cycle `k`), optionally checking an invariant `invOpt`. -/
def unrollKStepBuild {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat) : CecMiter :=
  let A := gold.nReg + impl.nReg + (k + 1) * gold.nIn
  let g0 : Aig := { A := A, nodes := #[] }
  let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
  let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
  let st0 : StepUnrollState gold impl :=
    { aig := g0, curG := curG0, curI := curI0, guardLit := 1 }
  let stK := unrollStepLoop caG caI hIn hOut invOpt st0 k
  let emb := embedCircStep caG caI hIn hOut stK.aig stK.guardLit stK.curG stK.curI k
  let outPairs := (List.finRange gold.nOut).map fun j => (emb.outG j, emb.outI j)
  match invOpt with
  | none =>
    let (gFin, outs) := pushGuardedPairs emb.aig emb.guardLit outPairs
    ⟨gFin, outs⟩
  | some inv =>
    let resInv := appendSubAig emb.aig inv.aig (stepRelAtomLits gold impl stK.curG stK.curI)
    let (gFin, outs) := pushGuardedPairs resInv.1 emb.guardLit
      (outPairs ++ [(resInv.2 inv.relLit, 1)])
    ⟨gFin, outs⟩

/-- Constructive `k`-step AIG inductive step miter without invariant. -/
def unrollKStepMiter {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut) (k : Nat) : CecMiter :=
  unrollKStepBuild caG caI hIn hOut (Inv := fun _ _ => True) none k

/-- Constructive `k`-step AIG inductive step miter with auxiliary invariant `invAig`. -/
def unrollKStepMiterWithInv {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invAig : StateRelAig gold impl Inv) (k : Nat) : CecMiter :=
  unrollKStepBuild caG caI hIn hOut (some invAig) k

/-! ## 2. Semantic Loop Invariants -/

private theorem embedStateRel_spec {gold impl : SeqCircuit}
    {R : Bits gold.nReg → Bits impl.nReg → Prop} (relAig : StateRelAig gold impl R)
    {gPrev g : Aig} (hext : gPrev ≤ g) (hwf : g.Wf)
    {curG : Fin gold.nReg → UInt32} {curI : Fin impl.nReg → UInt32}
    (hCG : ∀ i, (curG i >>> 1).toNat < gPrev.A + 1 + gPrev.nodes.size)
    (hCI : ∀ i, (curI i >>> 1).toNat < gPrev.A + 1 + gPrev.nodes.size)
    (hb : 2 * (g.A + 1 + g.nodes.size + relAig.aig.nodes.size) < 4294967296) :
    let res := appendSubAig g relAig.aig (stepRelAtomLits gold impl curG curI)
    res.1.A = g.A ∧ res.1.nodes.size = g.nodes.size + relAig.aig.nodes.size ∧
    g ≤ res.1 ∧ gPrev ≤ res.1 ∧ res.1.Wf ∧
    (res.2 relAig.relLit >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    ∀ (ρ : Nat → Bool) (sG : Bits gold.nReg) (sI : Bits impl.nReg),
      (∀ i, gPrev.evalLit ρ (curG i) = sG i) →
      (∀ i, gPrev.evalLit ρ (curI i) = sI i) →
      (res.1.evalLit ρ (res.2 relAig.relLit) = true ↔ R sG sI) := by
  have hAtoms : ∀ n, 1 ≤ n → n ≤ relAig.aig.A →
      (stepRelAtomLits gold impl curG curI n >>> 1).toNat < g.A + 1 + g.nodes.size :=
    fun n h1 h2 => stepRelAtomLits_lt gold impl curG curI _
      (fun i => AigGrind.aig_extends_lit_lt hext (hCG i))
      (fun i => AigGrind.aig_extends_lit_lt hext (hCI i)) n h1 (relAig.atoms_ok ▸ h2)
  have hExtRes : g ≤ (appendSubAig g relAig.aig (stepRelAtomLits gold impl curG curI)).1 :=
    appendSubAig_extends _ _ _
  refine ⟨appendSubAig_A _ _ _, appendSubAig_size _ _ _, hExtRes, Aig.extends_trans hext hExtRes,
    appendSubAig_wf hwf relAig.wf hAtoms hb,
    appendSubAig_remap_lt hAtoms hb relAig.relLit_wf, fun ρ sG sI hEvG hEvI => ?_⟩
  rw [show (appendSubAig _ _ _).1.evalLit ρ _ = _ from
    appendSubAig_evalLit hwf relAig.wf ρ hAtoms hb relAig.relLit_wf]
  have hCongr : relAig.aig.evalLit (fun n => if 1 ≤ n ∧ n ≤ relAig.aig.A then
        g.evalLit ρ (stepRelAtomLits gold impl curG curI n) else false) relAig.relLit =
      relAig.aig.evalLit (pairRegEnv sG sI) relAig.relLit := by
    refine evalLit_congr_atoms (fun n h1 h2 => ?_) relAig.relLit
    simp only [h1, h2, and_self, ↓reduceIte]
    exact eval_stepRelAtomLits ρ curG curI sG sI
      (fun i => (Aig.evalLit_extend_node hext (hCG i)).trans (hEvG i))
      (fun i => (Aig.evalLit_extend_node hext (hCI i)).trans (hEvI i))
      n h1 (relAig.atoms_ok ▸ h2)
  rw [hCongr, relAig.rel_ok]

private theorem initRegLits_spec {gold impl : SeqCircuit} {m : Nat}
    (hb : 2 * (gold.nReg + impl.nReg + m * gold.nIn + 1) < 4294967296) :
    let g0 : Aig := { A := gold.nReg + impl.nReg + m * gold.nIn, nodes := #[] }
    let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
    let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
    g0.Wf ∧
    (∀ i, (curG0 i >>> 1).toNat < g0.A + 1 + g0.nodes.size) ∧
    (∀ i, (curI0 i >>> 1).toNat < g0.A + 1 + g0.nodes.size) ∧
    ∀ ρ, (∀ i, g0.evalLit ρ (curG0 i) = (kUnrollDecode gold impl m ρ).1 i) ∧
         (∀ i, g0.evalLit ρ (curI0 i) = (kUnrollDecode gold impl m ρ).2.1 i) :=
  ⟨fun _ hi => by simp at hi,
   fun i => by have := i.isLt; aig_step_grind,
   fun i => by have := i.isLt; aig_step_grind,
   fun ρ => ⟨fun _ => eval_atom_two_mul ρ (by omega) (by dsimp; omega) hb,
             fun _ => eval_atom_two_mul ρ (by omega) (by dsimp; omega) hb⟩⟩

private theorem unrollBaseLoop_spec {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (invOpt : Option (StateRelAig gold impl Inv))
    (k m : Nat) (hm : m ≤ k)
    (hBound : 2 * kBaseNodeBound caG caI initAig k (invNodeCount invOpt) < 4294967296)
    (ρ : Nat → Bool) :
    let A := gold.nReg + impl.nReg + k * gold.nIn
    let g0 : Aig := { A := A, nodes := #[] }
    let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
    let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
    let resInit := appendSubAig g0 initAig.aig (stepRelAtomLits gold impl curG0 curI0)
    let st0 : BaseUnrollState gold impl :=
      { aig := resInit.1, curG := curG0, curI := curI0,
        guardLit := resInit.2 initAig.relLit, rawPairs := [] }
    let st := unrollBaseLoop caG caI hIn hOut invOpt st0 m
    let dec := kUnrollDecode gold impl k ρ
    let trG := padInputs dec.2.2
    let trI := fun t => Bits.cast hIn.symm (trG t)
    st.aig.A = A ∧
    st.aig.nodes.size ≤
      initAig.aig.nodes.size +
        m * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount invOpt) ∧
    st.aig.Wf ∧
    (st.guardLit >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size ∧
    (∀ i, (st.curG i >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size) ∧
    (∀ i, (st.curI i >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size) ∧
    (∀ q ∈ st.rawPairs,
      (q.1 >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size ∧
      (q.2 >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size) ∧
    st.rawPairs.length ≤ m * (gold.nOut + 1) ∧
    (st.aig.evalLit ρ st.guardLit = true ↔
      (gold.initOk dec.1 ∧ impl.initOk dec.2.1 ∧ initRel dec.1 dec.2.1 ∧
       (∀ t, t < m → gold.assume (trG t) (stateAt gold dec.1 trG t) ∧
                    impl.assume (trI t) (stateAt impl dec.2.1 trI t)))) ∧
    (st.aig.evalLit ρ st.guardLit = true →
      (∀ i, st.aig.evalLit ρ (st.curG i) = stateAt gold dec.1 trG m i) ∧
      (∀ i, st.aig.evalLit ρ (st.curI i) = stateAt impl dec.2.1 trI m i)) ∧
    (st.aig.evalLit ρ st.guardLit = true →
      (∀ t (_ht : t < m) (j : Fin gold.nOut), ∃ q ∈ st.rawPairs,
        st.aig.evalLit ρ q.1 = (runTrace gold dec.1 trG t).2 j ∧
        st.aig.evalLit ρ q.2 = Bits.cast hOut (runTrace impl dec.2.1 trI t).2 j) ∧
      (∀ inv, invOpt = some inv → ∀ t, t < m → ∃ q ∈ st.rawPairs,
        (st.aig.evalLit ρ q.1 = true ↔
          Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)) ∧
        st.aig.evalLit ρ q.2 = true) ∧
      (∀ q ∈ st.rawPairs, st.aig.evalLit ρ q.1 ≠ st.aig.evalLit ρ q.2 →
        (∃ t, t < m ∧ ∃ j : Fin gold.nOut,
          Bits.cast hOut (runTrace impl dec.2.1 trI t).2 j ≠ (runTrace gold dec.1 trG t).2 j) ∨
        (∃ inv, invOpt = some inv ∧ ∃ t, t < m ∧
          ¬ Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)))) := by
  intro A g0 curG0 curI0 resInit st0
  dsimp only [kBaseNodeBound] at hBound
  have hb0 : 2 * (A + 1) < 4294967296 := by omega
  rcases initRegLits_spec (gold := gold) (impl := impl) (m := k) hb0 with
    ⟨hwf0, hCurG0, hCurI0, hEv0⟩
  induction m with
  | zero =>
    rcases embedStateRel_spec initAig (Aig.extends_rfl g0) hwf0 hCurG0 hCurI0
      (by simp [g0]; omega) with
      ⟨hAInit, hSzInit, hExt0, _, hWfInit, hGdInit, hEvInit⟩
    dsimp only [unrollBaseLoop, st0]
    have hSz0 : resInit.1.nodes.size = initAig.aig.nodes.size := by
      change (appendSubAig g0 _ _).1.nodes.size = _; rw [hSzInit]; simp [g0]
    refine ⟨hAInit, by rw [hSz0]; omega, hWfInit, hGdInit,
      fun i => AigGrind.aig_extends_lit_lt hExt0 (hCurG0 i),
      fun i => AigGrind.aig_extends_lit_lt hExt0 (hCurI0 i),
      fun _ hq => by simp at hq, by simp, ?_,
      fun _ => ⟨fun i => (Aig.evalLit_extend_node hExt0 (hCurG0 i)).trans ((hEv0 ρ).1 i),
                fun i => (Aig.evalLit_extend_node hExt0 (hCurI0 i)).trans ((hEv0 ρ).2 i)⟩,
      fun _ => ⟨fun _ ht => by omega, fun _ _ _ ht => by omega, fun _ hq => by simp at hq⟩⟩
    rw [hEvInit ρ _ _ (hEv0 ρ).1 (hEv0 ρ).2]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun _ ht => by omega⟩,
           fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩⟩
  | succ t ih =>
    have htLt : t < k := hm
    rcases ih (Nat.le_of_lt htLt) with
      ⟨hAP, hSzP, hWfP, hGdP, hCGP, hCIP, hRawP, hLenP, hEvGdP, hEvStP, hPairsP⟩
    let prev := unrollBaseLoop caG caI hIn hOut invOpt st0 t
    let dec := kUnrollDecode gold impl k ρ
    let trG := padInputs dec.2.2
    let trI := fun u => Bits.cast hIn.symm (trG u)
    let invN := invNodeCount invOpt
    have hMulLe : (t + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) ≤
        k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) :=
      Nat.mul_le_mul_right _ htLt
    have hBStep : 2 * (prev.aig.A + 1 + prev.aig.nodes.size +
        (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN)) < 4294967296 := by
      have hSzP' : prev.aig.nodes.size ≤
          initAig.aig.nodes.size + t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) := hSzP
      rw [Nat.succ_mul] at hMulLe
      dsimp only [invN] at hSzP' hMulLe ⊢; rw [hAP]; omega
    have hInAtomsG : ∀ i : Fin gold.nIn,
        prev.aig.evalLit ρ (UInt32.ofNat
          (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) = trG t i := fun i => by
      rw [eval_unroll_in_atom ρ hAP (by rw [hAP]; exact hb0) t htLt i]
      simp [trG, dec, htLt]
    rcases embedCircStep_spec caG caI hIn hOut hWfP ρ htLt hAP hGdP hCGP hCIP
        (by dsimp only [invN, prev] at hBStep; omega)
        (trG t) (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)
        hInAtomsG (fun hGd i => (hEvStP hGd).1 i) (fun hGd i => (hEvStP hGd).2 i) with
      ⟨hAEmb, hSzEmb, hExtEmb, hWfEmb, hGdEmb, hNGEmb, hNIEmb, hOGEmb, hOIEmb,
       hEvGdEmb, hEvGEmb, hEvIEmb⟩
    let emb := embedCircStep caG caI hIn hOut prev.aig prev.guardLit prev.curG prev.curI t
    have hBInv0 : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + invNodeCount invOpt) < 4294967296 := by
      dsimp only [invN, prev, emb] at hAEmb hSzEmb hBStep ⊢
      rw [hAEmb, hSzEmb]; omega
    let outPairs := (List.finRange gold.nOut).map fun j => (emb.outG j, emb.outI j)
    let stN := unrollBaseLoop caG caI hIn hOut invOpt st0 (t + 1)
    have hEvGdEquiv : emb.aig.evalLit ρ emb.guardLit = true ↔
        (gold.initOk dec.1 ∧ impl.initOk dec.2.1 ∧ initRel dec.1 dec.2.1 ∧
         (∀ u, u < t + 1 → gold.assume (trG u) (stateAt gold dec.1 trG u) ∧
                             impl.assume (trI u) (stateAt impl dec.2.1 trI u))) := by
      rw [hEvGdEmb, hEvGdP]
      exact ⟨fun ⟨⟨h1, h2, h3, hPrev⟩, hAGt, hAIt⟩ => ⟨h1, h2, h3, fun u hu =>
        if hut : u < t then hPrev u hut else (by omega : u = t) ▸ ⟨hAGt, hAIt⟩⟩,
        fun ⟨h1, h2, h3, hAll⟩ =>
          ⟨⟨h1, h2, h3, fun u hu => hAll u (Nat.lt_succ_of_lt hu)⟩, hAll t (Nat.lt_succ_self t)⟩⟩
    have hTail : ∃ extraPairs : List (UInt32 × UInt32),
        stN.aig.A = A ∧
        stN.aig.nodes.size = emb.aig.nodes.size + invN ∧
        emb.aig ≤ stN.aig ∧ stN.aig.Wf ∧
        stN.curG = emb.nextG ∧ stN.curI = emb.nextI ∧ stN.guardLit = emb.guardLit ∧
        stN.rawPairs = (prev.rawPairs ++ outPairs) ++ extraPairs ∧
        extraPairs.length ≤ 1 ∧
        (∀ q ∈ extraPairs,
          (q.1 >>> 1).toNat < stN.aig.A + 1 + stN.aig.nodes.size ∧
          (q.2 >>> 1).toNat < stN.aig.A + 1 + stN.aig.nodes.size) ∧
        (prev.aig.evalLit ρ prev.guardLit = true →
          ∀ inv, invOpt = some inv → ∃ q ∈ extraPairs,
            (stN.aig.evalLit ρ q.1 = true ↔
              Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)) ∧
            stN.aig.evalLit ρ q.2 = true) ∧
        (prev.aig.evalLit ρ prev.guardLit = true →
          ∀ q ∈ extraPairs, stN.aig.evalLit ρ q.1 ≠ stN.aig.evalLit ρ q.2 →
            ∃ inv, invOpt = some inv ∧
              ¬ Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)) := by
      cases invOpt with
      | none =>
        exact ⟨[], hAEmb.trans hAP, rfl, Aig.extends_rfl _, hWfEmb, rfl, rfl, rfl,
          (List.append_nil _).symm, by simp, fun _ h => by simp at h,
          fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
      | some inv =>
        rcases embedStateRel_spec inv hExtEmb hWfEmb hCGP hCIP hBInv0 with
          ⟨hAI, hSzI, hExtI, _, hWfI, hRelLt, hEvI⟩
        refine ⟨[(_, 1)], hAI.trans (hAEmb.trans hAP), hSzI, hExtI, hWfI, rfl, rfl, rfl, rfl,
          by simp, fun q hq => ?_, fun hPrevT inv' hSome => ?_, fun hPrevT q hq hDiff => ?_⟩
        · simp only [List.mem_singleton] at hq; subst hq
          exact ⟨hRelLt, by rw [show ((1 : UInt32) >>> 1).toNat = 0 from rfl]; omega⟩
        · simp only [Option.some.injEq] at hSome; subst hSome
          exact ⟨_, List.mem_cons_self,
            hEvI ρ _ _ (hEvStP hPrevT).1 (hEvStP hPrevT).2, Aig.evalLit_one _ _⟩
        · simp only [List.mem_singleton] at hq; subst hq
          dsimp only [stN, unrollBaseLoop] at hDiff
          rw [Aig.evalLit_one] at hDiff
          exact ⟨inv, rfl, fun hI =>
            hDiff ((hEvI ρ _ _ (hEvStP hPrevT).1 (hEvStP hPrevT).2).mpr hI)⟩
    rcases hTail with ⟨extra, hAN, hSzN, hExtN, hWfN, hCGN, hCIN, hGdN, hPairsEq,
      hExLen, hExWf, hExFwd, hExBwd⟩
    have hExtPN : prev.aig ≤ stN.aig := Aig.extends_trans hExtEmb hExtN
    refine ⟨hAN, ?_, hWfN, hGdN ▸ AigGrind.aig_extends_lit_lt hExtN hGdEmb,
      fun i => hCGN ▸ AigGrind.aig_extends_lit_lt hExtN (hNGEmb i),
      fun i => hCIN ▸ AigGrind.aig_extends_lit_lt hExtN (hNIEmb i),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSzN, hSzEmb, Nat.succ_mul]; dsimp only [invN] at *; omega
    · intro q hq; rw [hPairsEq] at hq
      rcases List.mem_append.mp hq with hq1 | hqEx
      · rcases List.mem_append.mp hq1 with hqP | hqO
        · exact ⟨AigGrind.aig_extends_lit_lt hExtPN (hRawP q hqP).1,
                 AigGrind.aig_extends_lit_lt hExtPN (hRawP q hqP).2⟩
        · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
          exact ⟨AigGrind.aig_extends_lit_lt hExtN (hOGEmb j),
                 AigGrind.aig_extends_lit_lt hExtN (hOIEmb j)⟩
      · exact hExWf q hqEx
    · change prev.rawPairs.length ≤ _ at hLenP
      rw [hPairsEq, List.length_append, List.length_append, List.length_map,
          List.length_finRange, Nat.succ_mul]; omega
    · rw [hGdN, Aig.evalLit_extend_node hExtN hGdEmb]; exact hEvGdEquiv
    · intro hGdTrue
      rw [hGdN, Aig.evalLit_extend_node hExtN hGdEmb] at hGdTrue
      have hPrevTrue := (hEvGdEmb.mp hGdTrue).1
      have hAssT := (hEvGdEquiv.mp hGdTrue).2.2.2 t (Nat.lt_succ_self t)
      exact ⟨fun i => by rw [hCGN, Aig.evalLit_extend_node hExtN (hNGEmb i), stateAt_succ]
                         exact (hEvGEmb hPrevTrue hAssT.1).1 i,
             fun i => by rw [hCIN, Aig.evalLit_extend_node hExtN (hNIEmb i), stateAt_succ]
                         exact (hEvIEmb hPrevTrue hAssT.2).1 i⟩
    · intro hGdTrue
      rw [hGdN, Aig.evalLit_extend_node hExtN hGdEmb] at hGdTrue
      have hPrevTrue := (hEvGdEmb.mp hGdTrue).1
      have hAssT := (hEvGdEquiv.mp hGdTrue).2.2.2 t (Nat.lt_succ_self t)
      have hPairsPrev := hPairsP hPrevTrue
      refine ⟨fun u hu j => ?_, fun inv hSome u hu => ?_, fun q hq hDiff => ?_⟩
      · rw [hPairsEq]
        by_cases hut : u < t
        · rcases hPairsPrev.1 u hut j with ⟨q, hqM, hq1, hq2⟩
          exact ⟨q, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hqM))),
            (Aig.evalLit_extend_node hExtPN (hRawP q hqM).1).trans hq1,
            (Aig.evalLit_extend_node hExtPN (hRawP q hqM).2).trans hq2⟩
        · have : u = t := by omega
          subst this
          exact ⟨(emb.outG j, emb.outI j),
            List.mem_append.mpr (Or.inl (List.mem_append.mpr
              (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))),
            (Aig.evalLit_extend_node hExtN (hOGEmb j)).trans ((hEvGEmb hPrevTrue hAssT.1).2 j),
            (Aig.evalLit_extend_node hExtN (hOIEmb j)).trans ((hEvIEmb hPrevTrue hAssT.2).2 j)⟩
      · rw [hPairsEq]
        by_cases hut : u < t
        · rcases hPairsPrev.2.1 inv hSome u hut with ⟨q, hqM, hq1, hq2⟩
          exact ⟨q, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hqM))),
            by rwa [Aig.evalLit_extend_node hExtPN (hRawP q hqM).1],
            (Aig.evalLit_extend_node hExtPN (hRawP q hqM).2).trans hq2⟩
        · have : u = t := by omega
          subst this
          rcases hExFwd hPrevTrue inv hSome with ⟨q, hqEx, hq1, hq2⟩
          exact ⟨q, List.mem_append.mpr (Or.inr hqEx), hq1, hq2⟩
      · rw [hPairsEq] at hq
        rcases List.mem_append.mp hq with hq1 | hqEx
        · rcases List.mem_append.mp hq1 with hqP | hqO
          · rw [Aig.evalLit_extend_node hExtPN (hRawP q hqP).1,
                Aig.evalLit_extend_node hExtPN (hRawP q hqP).2] at hDiff
            rcases hPairsPrev.2.2 q hqP hDiff with ⟨u, hu, j, hD⟩ | ⟨inv, hSome, u, hu, hNI⟩
            · exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, j, hD⟩
            · exact Or.inr ⟨inv, hSome, u, Nat.lt_succ_of_lt hu, hNI⟩
          · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
            rw [Aig.evalLit_extend_node hExtN (hOGEmb j),
                Aig.evalLit_extend_node hExtN (hOIEmb j),
                (hEvGEmb hPrevTrue hAssT.1).2 j, (hEvIEmb hPrevTrue hAssT.2).2 j] at hDiff
            exact Or.inl ⟨t, Nat.lt_succ_self t, j,
              fun h => hDiff (by simpa [runTrace] using h.symm)⟩
        · rcases hExBwd hPrevTrue q hqEx hDiff with ⟨inv, hSome, hNI⟩
          exact Or.inr ⟨inv, hSome, t, Nat.lt_succ_self t, hNI⟩

private theorem unrollStepLoop_spec {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv))
    (k m : Nat) (hm : m ≤ k)
    (hBound : 2 * kStepNodeBound caG caI k (invNodeCount invOpt) < 4294967296)
    (ρ : Nat → Bool) :
    let A := gold.nReg + impl.nReg + (k + 1) * gold.nIn
    let g0 : Aig := { A := A, nodes := #[] }
    let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
    let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
    let st0 : StepUnrollState gold impl :=
      { aig := g0, curG := curG0, curI := curI0, guardLit := 1 }
    let st := unrollStepLoop caG caI hIn hOut invOpt st0 m
    let dec := kUnrollDecode gold impl (k + 1) ρ
    let trG := padInputs dec.2.2
    let trI := fun t => Bits.cast hIn.symm (trG t)
    st.aig.A = A ∧
    st.aig.nodes.size ≤
      m * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount invOpt +
        4 * gold.nOut + 1) ∧
    st.aig.Wf ∧
    (st.guardLit >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size ∧
    (∀ i, (st.curG i >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size) ∧
    (∀ i, (st.curI i >>> 1).toNat < st.aig.A + 1 + st.aig.nodes.size) ∧
    (st.aig.evalLit ρ st.guardLit = true ↔
      (∀ t, t < m →
        gold.assume (trG t) (stateAt gold dec.1 trG t) ∧
        impl.assume (trI t) (stateAt impl dec.2.1 trI t) ∧
        Bits.cast hOut (runTrace impl dec.2.1 trI t).2 = (runTrace gold dec.1 trG t).2 ∧
        (∀ inv, invOpt = some inv → Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)))) ∧
    (st.aig.evalLit ρ st.guardLit = true →
      (∀ i, st.aig.evalLit ρ (st.curG i) = stateAt gold dec.1 trG m i) ∧
      (∀ i, st.aig.evalLit ρ (st.curI i) = stateAt impl dec.2.1 trI m i)) := by
  intro A g0 curG0 curI0 st0
  dsimp only [kStepNodeBound] at hBound
  have hb0 : 2 * (A + 1) < 4294967296 := by omega
  rcases initRegLits_spec (gold := gold) (impl := impl) (m := k + 1) hb0 with
    ⟨hwf0, hCurG0, hCurI0, hEv0⟩
  induction m with
  | zero =>
    dsimp only [unrollStepLoop, st0]
    exact ⟨rfl, by simp [g0], hwf0,
      by rw [show ((1 : UInt32) >>> 1).toNat = 0 from rfl]; dsimp [g0]; omega,
      hCurG0, hCurI0,
      by rw [Aig.evalLit_one]; exact ⟨fun _ ht => by omega, fun _ => rfl⟩,
      fun _ => hEv0 ρ⟩
  | succ t ih =>
    have htLt : t < k + 1 := Nat.lt_succ_of_le (Nat.le_of_lt hm)
    rcases ih (Nat.le_of_lt hm) with ⟨hAP, hSzP, hWfP, hGdP, hCGP, hCIP, hEvGdP, hEvStP⟩
    let prev := unrollStepLoop caG caI hIn hOut invOpt st0 t
    let dec := kUnrollDecode gold impl (k + 1) ρ
    let trG := padInputs dec.2.2
    let trI := fun u => Bits.cast hIn.symm (trG u)
    let invN := invNodeCount invOpt
    let stepCost := (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) + (4 * gold.nOut + 1)
    have hPrevLe : prev.aig.nodes.size ≤ t * stepCost := by
      dsimp only [stepCost, invN]; rw [Nat.add_assoc _ (4 * gold.nOut) 1] at hSzP; exact hSzP
    have hStepBound : t * stepCost + stepCost ≤
        (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) + k * (4 * gold.nOut + 1) :=
      calc t * stepCost + stepCost
        _ = (t + 1) * stepCost := (Nat.succ_mul t stepCost).symm
        _ ≤ k * stepCost := Nat.mul_le_mul_right stepCost hm
        _ = k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
              k * (4 * gold.nOut + 1) := Nat.mul_add k _ _
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
    have hBStep : 2 * (prev.aig.A + 1 + prev.aig.nodes.size + stepCost) < 4294967296 := by
      have hSum := Nat.le_trans (Nat.add_le_add_right hPrevLe stepCost) hStepBound
      dsimp only [invN, stepCost] at hSum ⊢; rw [hAP]; omega
    have hInAtomsG : ∀ i : Fin gold.nIn,
        prev.aig.evalLit ρ (UInt32.ofNat
          (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) = trG t i := fun i => by
      rw [eval_unroll_in_atom ρ hAP (by rw [hAP]; exact hb0) t htLt i]
      simp [trG, dec, htLt]
    rcases embedCircStep_spec caG caI hIn hOut hWfP ρ htLt hAP hGdP hCGP hCIP
        (by dsimp only [stepCost, prev] at hBStep ⊢; omega)
        (trG t) (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)
        hInAtomsG (fun hGd i => (hEvStP hGd).1 i) (fun hGd i => (hEvStP hGd).2 i) with
      ⟨hAEmb, hSzEmb, hExtEmb, hWfEmb, hGdEmb, hNGEmb, hNIEmb, hOGEmb, hOIEmb,
       hEvGdEmb, hEvGEmb, hEvIEmb⟩
    let emb := embedCircStep caG caI hIn hOut prev.aig prev.guardLit prev.curG prev.curI t
    let lhsFn : Nat → UInt32 := fun j => if h : j < gold.nOut then emb.outG ⟨j, h⟩ else 0
    let rhsFn : Nat → UInt32 := fun j => if h : j < gold.nOut then emb.outI ⟨j, h⟩ else 0
    have hlWf : ∀ j, j < gold.nOut → (lhsFn j >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size :=
      fun j hj => by simp only [lhsFn, hj, ↓reduceDIte]; exact hOGEmb ⟨j, hj⟩
    have hrWf : ∀ j, j < gold.nOut → (rhsFn j >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size :=
      fun j hj => by simp only [rhsFn, hj, ↓reduceDIte]; exact hOIEmb ⟨j, hj⟩
    have hbEqs : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + 4 * gold.nOut) < 4294967296 := by
      dsimp only [stepCost, prev] at hBStep; rw [hAEmb, hSzEmb]; omega
    have hEqsSpec := pushConjoinEqs_spec hWfEmb ρ gold.nOut hGdEmb hlWf hrWf hbEqs
    let pEqs := pushConjoinEqs emb.aig emb.guardLit lhsFn rhsFn gold.nOut
    have hAEqs : pEqs.1.A = A := (pushConjoinEqs_A _ _ _ _ _).trans (hAEmb.trans hAP)
    have hSzEqs : pEqs.1.nodes.size = emb.aig.nodes.size + 4 * gold.nOut :=
      pushConjoinEqs_size _ _ _ _ _
    have hExtEmbEqs : emb.aig ≤ pEqs.1 := pushConjoinEqs_extends _ _ _ _ _
    have hEvEqs : pEqs.1.evalLit ρ pEqs.2 = true ↔
        (prev.aig.evalLit ρ prev.guardLit = true ∧
         gold.assume (trG t) (stateAt gold dec.1 trG t) ∧
         impl.assume (trI t) (stateAt impl dec.2.1 trI t) ∧
         Bits.cast hOut (runTrace impl dec.2.1 trI t).2 = (runTrace gold dec.1 trG t).2) := by
      change pEqs.1.evalLit ρ pEqs.2 = true ↔ _
      rw [hEqsSpec.2.2, hEvGdEmb]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hGdP', hAGt, hAIt⟩, hOutJ⟩
        refine ⟨hGdP', hAGt, hAIt, funext fun j => ?_⟩
        have hjEq : emb.aig.evalLit ρ (emb.outG j) = emb.aig.evalLit ρ (emb.outI j) := by
          simpa only [lhsFn, rhsFn, dite_eq_left j.isLt] using hOutJ j.val j.isLt
        rw [(hEvGEmb hGdP' hAGt).2 j, (hEvIEmb hGdP' hAIt).2 j] at hjEq
        simpa [runTrace] using hjEq.symm
      · rintro ⟨hGdP', hAGt, hAIt, hOutEq⟩
        refine ⟨⟨hGdP', hAGt, hAIt⟩, fun j hj => ?_⟩
        dsimp only [lhsFn, rhsFn]
        rw [dite_eq_left hj, dite_eq_left hj,
            (hEvGEmb hGdP' hAGt).2 ⟨j, hj⟩, (hEvIEmb hGdP' hAIt).2 ⟨j, hj⟩]
        exact (congrFun hOutEq ⟨j, hj⟩).symm
    have hBPeqs : 2 * (pEqs.1.A + 1 + pEqs.1.nodes.size + invNodeCount invOpt) < 4294967296 := by
      dsimp only [stepCost, invN, prev, emb, pEqs] at hAEqs hSzEqs hSzEmb hAP hBStep ⊢
      rw [hAEqs, hSzEqs, hSzEmb]; rw [hAP] at hBStep; omega
    let stN := unrollStepLoop caG caI hIn hOut invOpt st0 (t + 1)
    have hTail : stN.aig.A = A ∧
        stN.aig.nodes.size ≤ pEqs.1.nodes.size + invN + 1 ∧
        emb.aig ≤ stN.aig ∧ stN.aig.Wf ∧
        (stN.guardLit >>> 1).toNat < stN.aig.A + 1 + stN.aig.nodes.size ∧
        stN.curG = emb.nextG ∧ stN.curI = emb.nextI ∧
        (stN.aig.evalLit ρ stN.guardLit = true ↔
          pEqs.1.evalLit ρ pEqs.2 = true ∧
          (∀ inv, invOpt = some inv →
            Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t))) := by
      cases invOpt with
      | none =>
        refine ⟨hAEqs, Nat.le_add_right _ _, hExtEmbEqs, hEqsSpec.1, hEqsSpec.2.1, rfl, rfl, ?_⟩
        change pEqs.1.evalLit ρ pEqs.2 = true ↔ _
        exact ⟨fun h => ⟨h, fun _ hs => by simp at hs⟩, fun h => h.1⟩
      | some inv =>
        rcases embedStateRel_spec inv (Aig.extends_trans hExtEmb hExtEmbEqs) hEqsSpec.1 hCGP hCIP
          hBPeqs with ⟨hAInv, hSzInv, hExtEqsInv, _, hWfInv, hInvLitLt, hEvInv⟩
        let resInv := appendSubAig pEqs.1 inv.aig (stepRelAtomLits gold impl prev.curG prev.curI)
        have hGdEqsLt : (pEqs.2 >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size :=
          AigGrind.aig_extends_lit_lt hExtEqsInv hEqsSpec.2.1
        have hbInv : 2 * (resInv.1.A + 1 + resInv.1.nodes.size) < 4294967296 := by
          dsimp only [invNodeCount] at hBPeqs; rw [hAInv, hSzInv]; omega
        let pInv := resInv.1.pushNode pEqs.2 (resInv.2 inv.relLit)
        have hExtP : resInv.1 ≤ pInv.1 := Aig.pushNode_extends _ _ _
        have hSzPInv : pInv.1.nodes.size = pEqs.1.nodes.size + inv.aig.nodes.size + 1 := by
          dsimp only [pInv, Aig.pushNode]; rw [Array.size_push, hSzInv]
        have hOutPInv : (pInv.2 >>> 1).toNat < pInv.1.A + 1 + pInv.1.nodes.size := by
          have hOut := pushNode_out_lsr1 (lhs := pEqs.2) (rhs := resInv.2 inv.relLit) hbInv
          change (pInv.2 >>> 1).toNat = _ at hOut
          rw [hOut]; dsimp only [pInv, Aig.pushNode]; rw [Array.size_push]; omega
        refine ⟨hAInv.trans hAEqs, Nat.le_of_eq hSzPInv,
          Aig.extends_trans (Aig.extends_trans hExtEmbEqs hExtEqsInv) hExtP,
          Aig.pushNode_wf hWfInv hGdEqsLt hInvLitLt, hOutPInv, rfl, rfl, ?_⟩
        change pInv.1.evalLit ρ pInv.2 = true ↔ _
        rw [Aig.pushNode_evalLit hWfInv ρ hGdEqsLt hInvLitLt hbInv,
            Aig.evalLit_extend_node hExtEqsInv hEqsSpec.2.1, Bool.and_eq_true]
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun inv' hs => ?_⟩,
                fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
        · simp only [Option.some.injEq] at hs; subst hs
          have hPT := (hEvEqs.mp h1).1
          exact (hEvInv ρ _ _ (hEvStP hPT).1 (hEvStP hPT).2).mp h2
        · have hPT := (hEvEqs.mp h1).1
          exact (hEvInv ρ _ _ (hEvStP hPT).1 (hEvStP hPT).2).mpr (h2 inv rfl)
    rcases hTail with ⟨hAN, hSzN, hExtN, hWfN, hGdN, hCGN, hCIN, hEvN⟩
    refine ⟨hAN, ?_, hWfN, hGdN,
      fun i => hCGN ▸ AigGrind.aig_extends_lit_lt hExtN (hNGEmb i),
      fun i => hCIN ▸ AigGrind.aig_extends_lit_lt hExtN (hNIEmb i),
      ?_, ?_⟩
    · dsimp only [stN, invN, stepCost, prev, emb, pEqs] at hPrevLe hSzEqs hSzEmb hSzN ⊢
      rw [hSzEqs, hSzEmb] at hSzN; rw [Nat.succ_mul]; omega
    · rw [hEvN, hEvEqs, hEvGdP]
      exact ⟨fun ⟨⟨hPrev, hAGt, hAIt, hOutT⟩, hInvT⟩ u hu =>
        if hut : u < t then hPrev u hut else (by omega : u = t) ▸ ⟨hAGt, hAIt, hOutT, hInvT⟩,
        fun hAll =>
          let htAll := hAll t (Nat.lt_succ_self t)
          ⟨⟨fun u hu => hAll u (Nat.lt_succ_of_lt hu), htAll.1, htAll.2.1, htAll.2.2.1⟩,
            htAll.2.2.2⟩⟩
    · intro hGdTrue
      have hEqs := hEvEqs.mp (hEvN.mp hGdTrue).1
      exact ⟨fun i => by rw [hCGN, Aig.evalLit_extend_node hExtN (hNGEmb i), stateAt_succ]
                         exact (hEvGEmb hEqs.1 hEqs.2.1).1 i,
             fun i => by rw [hCIN, Aig.evalLit_extend_node hExtN (hNIEmb i), stateAt_succ]
                         exact (hEvIEmb hEqs.1 hEqs.2.2.1).1 i⟩

/-! ## 3. Soundness, Completeness & Counterexample Soundness -/

theorem unrollKBaseBuild_wf {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat)
    (hBound : 2 * kBaseNodeBound caG caI initAig k (invNodeCount invOpt) < 4294967296) :
    (unrollKBaseBuild caG caI hIn hOut initAig invOpt k).orig.Wf := by
  have hSpec := unrollBaseLoop_spec caG caI hIn hOut initAig invOpt k k (Nat.le_refl k)
    hBound (fun _ => false)
  rcases hSpec with ⟨_, _, hWf, hGd, _, _, hRaw, _, _, _, _⟩
  exact pushGuardedPairs_wf hWf hGd hRaw

private theorem unrollKStepBuild_eval {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat)
    (hBound : 2 * kStepNodeBound caG caI k (invNodeCount invOpt) < 4294967296)
    (ρ : Nat → Bool) :
    let m := unrollKStepBuild caG caI hIn hOut invOpt k
    let dec := kUnrollDecode gold impl (k + 1) ρ
    let trG := padInputs dec.2.2
    let trI := fun t => Bits.cast hIn.symm (trG t)
    m.orig.Wf ∧
    ((∀ t, t < k + 1 → gold.assume (trG t) (stateAt gold dec.1 trG t) ∧
                       impl.assume (trI t) (stateAt impl dec.2.1 trI t)) →
     (∀ t, t < k →
       Bits.cast hOut (runTrace impl dec.2.1 trI t).2 = (runTrace gold dec.1 trG t).2 ∧
       (∀ inv, invOpt = some inv → Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t))) →
     (∀ j : Fin gold.nOut, ∃ q ∈ m.outs,
       m.orig.evalLit ρ q.1 = (runTrace gold dec.1 trG k).2 j ∧
       m.orig.evalLit ρ q.2 = Bits.cast hOut (runTrace impl dec.2.1 trI k).2 j) ∧
     (∀ inv, invOpt = some inv → ∃ q ∈ m.outs,
       (m.orig.evalLit ρ q.1 = true ↔
         Inv (stateAt gold dec.1 trG k) (stateAt impl dec.2.1 trI k)) ∧
       m.orig.evalLit ρ q.2 = true)) := by
  let A := gold.nReg + impl.nReg + (k + 1) * gold.nIn
  let g0 : Aig := { A := A, nodes := #[] }
  let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
  let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
  let st0 : StepUnrollState gold impl := { aig := g0, curG := curG0, curI := curI0, guardLit := 1 }
  let stK := unrollStepLoop caG caI hIn hOut invOpt st0 k
  rcases unrollStepLoop_spec caG caI hIn hOut invOpt k k (Nat.le_refl k) hBound ρ with
    ⟨hAK, hSzK, hWfK, hGdK, hCGK, hCIK, hEvGdK, hEvStK⟩
  dsimp only [kStepNodeBound] at hBound
  let invN := invNodeCount invOpt
  let dec := kUnrollDecode gold impl (k + 1) ρ
  let trG := padInputs dec.2.2
  let trI := fun t => Bits.cast hIn.symm (trG t)
  have hArith : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
      (caG.aig.nodes.size + caI.aig.nodes.size + 2) + invN ≤
      (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) + k * (4 * gold.nOut + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
  have hSzK' : stK.aig.nodes.size ≤
      k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) := hSzK
  have hAK' : stK.aig.A = A := hAK
  have hEmbB : 2 * (stK.aig.A + 1 + stK.aig.nodes.size +
      (caG.aig.nodes.size + caI.aig.nodes.size + 2)) < 4294967296 := by
    dsimp only [invN, A] at hSzK' hArith ⊢; rw [hAK']; omega
  have hInK : ∀ i : Fin gold.nIn,
      stK.aig.evalLit ρ (UInt32.ofNat
        (2 * (gold.nReg + impl.nReg + k * gold.nIn + 1 + i.val))) = trG k i := fun i => by
    rw [eval_unroll_in_atom ρ hAK (by rw [hAK]; omega) k (Nat.lt_succ_self k) i]
    simp [trG, dec]
  rcases embedCircStep_spec caG caI hIn hOut hWfK ρ (Nat.lt_succ_self k) hAK
      hGdK hCGK hCIK hEmbB (trG k) (stateAt gold dec.1 trG k) (stateAt impl dec.2.1 trI k)
      hInK (fun hGd i => (hEvStK hGd).1 i) (fun hGd i => (hEvStK hGd).2 i) with
    ⟨hAE, hSzE, hExtE, hWfE, hGdE, _, _, hOGE, hOIE, hEvGdE, hEvGE, hEvIE⟩
  let emb := embedCircStep caG caI hIn hOut stK.aig stK.guardLit stK.curG stK.curI k
  have hBInvK : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + invNodeCount invOpt) < 4294967296 := by
    change emb.aig.A = stK.aig.A at hAE
    change emb.aig.nodes.size = _ at hSzE
    dsimp only [invN, A] at hSzK' hArith ⊢
    rw [hAE, hSzE, hAK']; omega
  let outPairs := (List.finRange gold.nOut).map fun j => (emb.outG j, emb.outI j)
  have hPre : ∃ (gPre : Aig) (pairs : List (UInt32 × UInt32)),
      unrollKStepBuild caG caI hIn hOut invOpt k =
        ⟨(pushGuardedPairs gPre emb.guardLit pairs).1,
         (pushGuardedPairs gPre emb.guardLit pairs).2⟩ ∧
      emb.aig ≤ gPre ∧ gPre.Wf ∧
      gPre.A = A ∧ gPre.nodes.size = emb.aig.nodes.size + invN ∧
      pairs.length ≤ gold.nOut + 1 ∧
      (∀ p ∈ pairs,
        (p.1 >>> 1).toNat < gPre.A + 1 + gPre.nodes.size ∧
        (p.2 >>> 1).toNat < gPre.A + 1 + gPre.nodes.size) ∧
      (∀ j : Fin gold.nOut, (emb.outG j, emb.outI j) ∈ pairs) ∧
      (stK.aig.evalLit ρ stK.guardLit = true →
        ∀ inv, invOpt = some inv → ∃ p ∈ pairs,
          (gPre.evalLit ρ p.1 = true ↔
            Inv (stateAt gold dec.1 trG k) (stateAt impl dec.2.1 trI k)) ∧
          gPre.evalLit ρ p.2 = true) := by
    cases invOpt with
    | none =>
      exact ⟨emb.aig, outPairs, rfl, Aig.extends_rfl _, hWfE, hAE.trans hAK, rfl,
        by simp [outPairs],
        fun p hp => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact ⟨hOGE j, hOIE j⟩,
        fun j => List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
        fun _ _ hs => by simp at hs⟩
    | some inv =>
      rcases embedStateRel_spec inv hExtE hWfE hCGK hCIK hBInvK with
        ⟨hAI, hSzI, hExtI, _, hWfI, hRelLt, hEvI⟩
      refine ⟨_, outPairs ++ [(_, 1)], rfl, hExtI, hWfI, hAI.trans (hAE.trans hAK), hSzI,
        by simp [outPairs], fun p hp => ?_,
        fun j => List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)),
        fun hLT inv' hs => ?_⟩
      · rcases List.mem_append.mp hp with hpO | hpI
        · rcases List.mem_map.mp hpO with ⟨j, _, rfl⟩
          exact ⟨AigGrind.aig_extends_lit_lt hExtI (hOGE j),
                 AigGrind.aig_extends_lit_lt hExtI (hOIE j)⟩
        · simp only [List.mem_singleton] at hpI; subst hpI
          exact ⟨hRelLt, by rw [show ((1 : UInt32) >>> 1).toNat = 0 from rfl]; omega⟩
      · simp only [Option.some.injEq] at hs; subst hs
        exact ⟨_, List.mem_append.mpr (Or.inr List.mem_cons_self),
          hEvI ρ _ _ (hEvStK hLT).1 (hEvStK hLT).2, Aig.evalLit_one _ _⟩
  rcases hPre with ⟨gPre, pairs, hBuildEq, hExtPre, hWfPre, hAPre, hSzPre, hLenPre,
    hPairsWf, hMemOut, hMemInv⟩
  have hGdPre : (emb.guardLit >>> 1).toNat < gPre.A + 1 + gPre.nodes.size :=
    AigGrind.aig_extends_lit_lt hExtPre hGdE
  dsimp only; rw [hBuildEq]
  refine ⟨pushGuardedPairs_wf hWfPre hGdPre hPairsWf, fun hAss hPrev => ?_⟩
  have hLT : stK.aig.evalLit ρ stK.guardLit = true := hEvGdK.mpr fun t ht =>
    ⟨(hAss t (Nat.lt_succ_of_lt ht)).1, (hAss t (Nat.lt_succ_of_lt ht)).2,
     (hPrev t ht).1, (hPrev t ht).2⟩
  have hAssK := hAss k (Nat.lt_succ_self k)
  have hGdTrue : gPre.evalLit ρ emb.guardLit = true :=
    (Aig.evalLit_extend_node hExtPre hGdE).trans (hEvGdE.mpr ⟨hLT, hAssK.1, hAssK.2⟩)
  have hPgp := pushGuardedPairs_spec hWfPre ρ hGdPre hPairsWf (by
    dsimp only [invN, A] at hSzK' hArith hSzPre hAPre ⊢
    rw [hAPre, hSzPre, hSzE]; omega)
  refine ⟨fun j => ?_, fun inv hs => ?_⟩
  · rcases hPgp.1 _ (hMemOut j) with ⟨q, hqM, hq1, hq2⟩
    exact ⟨q, hqM,
      by rw [hq1, hGdTrue, Bool.true_and, Aig.evalLit_extend_node hExtPre (hOGE j),
             (hEvGE hLT hAssK.1).2 j]; rfl,
      by rw [hq2, hGdTrue, Bool.true_and, Aig.evalLit_extend_node hExtPre (hOIE j),
             (hEvIE hLT hAssK.2).2 j]; rfl⟩
  · rcases hMemInv hLT inv hs with ⟨p, hpM, hp1, hp2⟩
    rcases hPgp.1 p hpM with ⟨q, hqM, hq1, hq2⟩
    exact ⟨q, hqM, by rw [hq1, hGdTrue, Bool.true_and]; exact hp1,
      by rw [hq2, hGdTrue, Bool.true_and, hp2]⟩

theorem unrollKStepBuild_wf {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat)
    (hBound : 2 * kStepNodeBound caG caI k (invNodeCount invOpt) < 4294967296) :
    (unrollKStepBuild caG caI hIn hOut invOpt k).orig.Wf :=
  (unrollKStepBuild_eval caG caI hIn hOut invOpt k hBound (fun _ => false)).1

/-- Soundness of `unrollKBaseBuild`: `MiterEquiv` implies `KIndBase`. -/
theorem unrollKBaseBuild_sound {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat)
    (hBound : 2 * kBaseNodeBound caG caI initAig k (invNodeCount invOpt) < 4294967296)
    (hm : MiterEquiv (unrollKBaseBuild caG caI hIn hOut initAig invOpt k)) :
    KIndBase gold impl hIn hOut initRel k
      (fun sG sI => ∀ inv, invOpt = some inv → Inv sG sI) := by
  intro sG0 sI0 inps hIG hII hR0 hAG hAI t
  let ρ := kUnrollEnv sG0 sI0 inps
  have hSpec := unrollBaseLoop_spec caG caI hIn hOut initAig invOpt k k (Nat.le_refl k) hBound ρ
  rw [kUnrollDecode_kUnrollEnv] at hSpec
  rcases hSpec with ⟨hA, hSz, hWf, hGd, _, _, hRaw, hLen, hEvGd, _, hPairs⟩
  have hGdTrue := hEvGd.mpr ⟨hIG, hII, hR0, fun u hu => ⟨hAG ⟨u, hu⟩, hAI ⟨u, hu⟩⟩⟩
  dsimp only [kBaseNodeBound] at hBound
  have hPgp := pushGuardedPairs_spec hWf ρ hGd hRaw (by rw [hA]; omega)
  have hPairSpec := hPairs hGdTrue
  refine ⟨funext fun j => ?_, fun inv hSome => ?_⟩
  · rcases hPairSpec.1 t.val t.isLt j with ⟨p, hpM, hp1, hp2⟩
    rcases hPgp.1 p hpM with ⟨q, hqM, hq1, hq2⟩
    have hEq := hm ρ q hqM
    dsimp only [unrollKBaseBuild] at hEq
    rw [hq1, hq2, hGdTrue, Bool.true_and, Bool.true_and, hp1, hp2] at hEq
    exact hEq.symm
  · rcases hPairSpec.2.1 inv hSome t.val t.isLt with ⟨p, hpM, hp1, hp2⟩
    rcases hPgp.1 p hpM with ⟨q, hqM, hq1, hq2⟩
    have hEq := hm ρ q hqM
    dsimp only [unrollKBaseBuild] at hEq
    rw [hq1, hq2, hGdTrue, Bool.true_and, Bool.true_and, hp2] at hEq
    exact hp1.mp hEq

/-- Soundness of `unrollKStepBuild`: `MiterEquiv` implies `KIndStep`. -/
theorem unrollKStepBuild_sound {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat)
    (hBound : 2 * kStepNodeBound caG caI k (invNodeCount invOpt) < 4294967296)
    (hm : MiterEquiv (unrollKStepBuild caG caI hIn hOut invOpt k)) :
    KIndStep gold impl hIn hOut k
      (fun sG sI => ∀ inv, invOpt = some inv → Inv sG sI) := by
  intro sG sI inps hAG hAI hPrev
  let ρ := kUnrollEnv sG sI inps
  have hEval := (unrollKStepBuild_eval caG caI hIn hOut invOpt k hBound ρ).2
  rw [kUnrollDecode_kUnrollEnv] at hEval
  rcases hEval (fun t ht => ⟨hAG ⟨t, ht⟩, hAI ⟨t, ht⟩⟩)
    (fun t ht => ⟨(hPrev ⟨t, ht⟩).1, (hPrev ⟨t, ht⟩).2⟩) with ⟨hOutK, hInvK⟩
  refine ⟨funext fun j => ?_, fun inv hs => ?_⟩
  · rcases hOutK j with ⟨q, hqM, hq1, hq2⟩
    have hEq := hm ρ q hqM
    rw [hq1, hq2] at hEq; exact hEq.symm
  · rcases hInvK inv hs with ⟨q, hqM, hq1, hq2⟩
    have hEq := hm ρ q hqM
    rw [hq2] at hEq; exact hq1.mp hEq

/-- End-to-end AIG `k`-induction soundness (without invariant): `MiterEquiv` on
`unrollKBaseMiter` and `unrollKStepMiter` implies unbounded `TraceEquiv`. -/
theorem aig_kInduction_implies_traceEquiv {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (k : Nat) (hk : 1 ≤ k)
    (hBoundBase : 2 * kBaseNodeBound caG caI initAig k < 4294967296)
    (hBoundStep : 2 * kStepNodeBound caG caI k < 4294967296)
    (hmBase : MiterEquiv (unrollKBaseMiter caG caI hIn hOut initAig k))
    (hmStep : MiterEquiv (unrollKStepMiter caG caI hIn hOut k)) :
    TraceEquiv gold impl hIn hOut initRel :=
  kInduction_with_inv _ hk
    (unrollKBaseBuild_sound caG caI hIn hOut initAig (Inv := fun _ _ => True) none k
      hBoundBase hmBase)
    (unrollKStepBuild_sound caG caI hIn hOut (Inv := fun _ _ => True) none k
      hBoundStep hmStep)

/-- End-to-end AIG `k`-induction soundness with invariant: `MiterEquiv` on
`unrollKBaseMiterWithInv` and `unrollKStepMiterWithInv` implies unbounded `TraceEquiv`. -/
theorem aig_kInduction_with_inv {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invAig : StateRelAig gold impl Inv)
    (k : Nat) (hk : 1 ≤ k)
    (hBoundBase : 2 * kBaseNodeBound caG caI initAig k invAig.aig.nodes.size < 4294967296)
    (hBoundStep : 2 * kStepNodeBound caG caI k invAig.aig.nodes.size < 4294967296)
    (hmBase : MiterEquiv (unrollKBaseMiterWithInv caG caI hIn hOut initAig invAig k))
    (hmStep : MiterEquiv (unrollKStepMiterWithInv caG caI hIn hOut invAig k)) :
    TraceEquiv gold impl hIn hOut initRel :=
  kInduction_with_inv _ hk
    (unrollKBaseBuild_sound caG caI hIn hOut initAig (some invAig) k hBoundBase hmBase)
    (unrollKStepBuild_sound caG caI hIn hOut (some invAig) k hBoundStep hmStep)

/-- Concrete finite-trace divergence witness extracted from a failed `k`-step base miter. -/
structure KIndBaseCex (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (initRel : Bits gold.nReg → Bits impl.nReg → Prop) (k : Nat) : Type where
  sG0 : Bits gold.nReg
  sI0 : Bits impl.nReg
  inps : Fin k → Bits gold.nIn
  initG : gold.initOk sG0
  initI : impl.initOk sI0
  initRel_ok : initRel sG0 sI0
  assumeG : ∀ t : Fin k,
    gold.assume (padInputs inps t.val) (stateAt gold sG0 (padInputs inps) t.val)
  assumeI : ∀ t : Fin k,
    impl.assume (Bits.cast hIn.symm (padInputs inps t.val))
      (stateAt impl sI0 (fun j => Bits.cast hIn.symm (padInputs inps j)) t.val)
  divStep : Fin k
  divOut : Fin gold.nOut
  div_neq :
    Bits.cast hOut (runTrace impl sI0 (fun j => Bits.cast hIn.symm (padInputs inps j))
      divStep.val).2 divOut ≠
      (runTrace gold sG0 (padInputs inps) divStep.val).2 divOut

/-- Unconditional finite-trace counterexample soundness: any `MiterNonEquiv` on
`unrollKBaseMiter` yields a concrete `KIndBaseCex` witness. -/
theorem kIndBase_cex_implies_witness {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (k : Nat)
    (hBound : 2 * kBaseNodeBound caG caI initAig k < 4294967296)
    (hne : MiterNonEquiv (unrollKBaseMiter caG caI hIn hOut initAig k)) :
    Nonempty (KIndBaseCex gold impl hIn hOut initRel k) := by
  rcases hne with ⟨ρ, q, hqMem, hDiff⟩
  have hSpec := unrollBaseLoop_spec caG caI hIn hOut initAig (Inv := fun _ _ => True) none k k
    (Nat.le_refl k) hBound ρ
  rcases hSpec with ⟨hA, hSz, hWf, hGd, _, _, hRaw, hLen, hEvGd, _, hPairs⟩
  dsimp only [kBaseNodeBound, invNodeCount] at hBound hSz ⊢
  have hPgp := pushGuardedPairs_spec hWf ρ hGd hRaw
    (by have hLen2 := Nat.mul_le_mul_left 2 hLen; rw [hA]; omega)
  rcases hPgp.2 q hqMem with ⟨p, hpMem, hq1, hq2⟩
  dsimp only [unrollKBaseMiter, unrollKBaseBuild] at hDiff
  change _ ≠ _ at hDiff
  rw [hq1, hq2] at hDiff
  have hAndNe : ∀ {b c d : Bool}, (b && c) ≠ (b && d) → b = true := by
    intro b c d h
    cases b with
    | false => exact absurd rfl h
    | true => rfl
  have hGdTrue := hAndNe hDiff
  simp only [hGdTrue, Bool.true_and] at hDiff
  rcases hEvGd.mp hGdTrue with ⟨hIG, hII, hIR, hAss⟩
  rcases (hPairs hGdTrue).2.2 p hpMem hDiff with ⟨t, ht, j, hD⟩ | ⟨_, hSome, _⟩
  · exact ⟨⟨(kUnrollDecode gold impl k ρ).1, (kUnrollDecode gold impl k ρ).2.1,
      (kUnrollDecode gold impl k ρ).2.2, hIG, hII, hIR,
      fun u => (hAss u.val u.isLt).1, fun u => (hAss u.val u.isLt).2,
      ⟨t, ht⟩, j, hD⟩⟩
  · simp at hSome

/-- Deadlock-freedom / suffix-extensibility of circuit assumptions: from any state pair
`(sG, sI)`, at least one input satisfies both `gold.assume` and `impl.assume`. -/
def AssumeExtensible (gold impl : SeqCircuit) (hIn : impl.nIn = gold.nIn) : Prop :=
  ∀ (sG : Bits gold.nReg) (sI : Bits impl.nReg),
    ∃ inp : Bits gold.nIn, gold.assume inp sG ∧ impl.assume (Bits.cast hIn.symm inp) sI

private noncomputable def extStatePair {gold impl : SeqCircuit} {hIn : impl.nIn = gold.nIn}
    (hExt : AssumeExtensible gold impl hIn)
    (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg) {k : Nat} (inps : Fin k → Bits gold.nIn) :
    Nat → Bits gold.nReg × Bits impl.nReg
  | 0 => (sG0, sI0)
  | t + 1 =>
    let p := extStatePair hExt sG0 sI0 inps t
    let inp := if h : t < k then inps ⟨t, h⟩ else Classical.choose (hExt p.1 p.2)
    (gold.nextState inp p.1, impl.nextState (Bits.cast hIn.symm inp) p.2)

private noncomputable def extTrace {gold impl : SeqCircuit} {hIn : impl.nIn = gold.nIn}
    (hExt : AssumeExtensible gold impl hIn)
    (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg) {k : Nat} (inps : Fin k → Bits gold.nIn)
    (t : Nat) : Bits gold.nIn :=
  let p := extStatePair hExt sG0 sI0 inps t
  if h : t < k then inps ⟨t, h⟩ else Classical.choose (hExt p.1 p.2)

private theorem extStatePair_eq {gold impl : SeqCircuit} {hIn : impl.nIn = gold.nIn}
    (hExt : AssumeExtensible gold impl hIn)
    (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg) {k : Nat} (inps : Fin k → Bits gold.nIn)
    (t : Nat) :
    extStatePair hExt sG0 sI0 inps t =
      (stateAt gold sG0 (extTrace hExt sG0 sI0 inps) t,
       stateAt impl sI0 (fun j => Bits.cast hIn.symm (extTrace hExt sG0 sI0 inps j)) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [extStatePair, stateAt_succ, ih, extTrace]

/-- Lift a finite-trace divergence `KIndBaseCex` to `¬ TraceEquiv` whenever assumptions
are extensible beyond step `k`. -/
theorem kIndBaseCex_implies_notTraceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop} {k : Nat}
    (hExt : AssumeExtensible gold impl hIn)
    (cex : KIndBaseCex gold impl hIn hOut initRel k) :
    ¬ TraceEquiv gold impl hIn hOut initRel := by
  intro hTeq
  let tr := extTrace hExt cex.sG0 cex.sI0 cex.inps
  let trI := fun t => Bits.cast hIn.symm (tr t)
  have hPre : ∀ j, j < k → tr j = padInputs cex.inps j := by
    intro j hj
    simp [tr, extTrace, hj, padInputs]
  have hStPre : ∀ j, j ≤ k →
      stateAt gold cex.sG0 tr j = stateAt gold cex.sG0 (padInputs cex.inps) j ∧
      stateAt impl cex.sI0 trI j =
        stateAt impl cex.sI0 (fun u => Bits.cast hIn.symm (padInputs cex.inps u)) j := by
    intro j hj
    refine ⟨stateAt_congr_lt gold cex.sG0 j (fun u hu => hPre u (Nat.lt_of_lt_of_le hu hj)),
            stateAt_congr_lt impl cex.sI0 j (fun u hu => ?_)⟩
    simp [trI, hPre u (Nat.lt_of_lt_of_le hu hj)]
  have hAss : ∀ t, gold.assume (tr t) (stateAt gold cex.sG0 tr t) ∧
      impl.assume (trI t) (stateAt impl cex.sI0 trI t) := fun t => by
    by_cases ht : t < k
    · have hSt := hStPre t (Nat.le_of_lt ht)
      exact ⟨by rw [hPre t ht, hSt.1]; exact cex.assumeG ⟨t, ht⟩,
             by simp only [trI, hPre t ht]; rw [hSt.2]; exact cex.assumeI ⟨t, ht⟩⟩
    · have hSpec := Classical.choose_spec
        (hExt (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).1
              (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).2)
      have hP1 := congrArg Prod.fst (extStatePair_eq hExt cex.sG0 cex.sI0 cex.inps t)
      have hP2 := congrArg Prod.snd (extStatePair_eq hExt cex.sG0 cex.sI0 cex.inps t)
      dsimp only at hP1 hP2
      have hTr : tr t = Classical.choose
          (hExt (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).1
                (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).2) := by
        simp [tr, extTrace, ht]
      exact ⟨by rw [hTr, ← hP1]; exact hSpec.1,
             by dsimp only [trI]; rw [hTr, ← hP2]; exact hSpec.2⟩
  have hEq := hTeq cex.sG0 cex.sI0 cex.initG cex.initI cex.initRel_ok tr
    (fun t => (hAss t).1) (fun t => (hAss t).2) cex.divStep.val
  have hEqJ := congrFun hEq cex.divOut
  have hPreD := hPre cex.divStep.val cex.divStep.isLt
  have hStD := hStPre cex.divStep.val (Nat.le_of_lt cex.divStep.isLt)
  dsimp only [runTrace, Bits.cast] at hEqJ
  have hDiv := cex.div_neq
  dsimp only [runTrace, Bits.cast] at hDiv
  rw [← hStD.1, ← hStD.2, ← hPreD] at hDiv
  exact hDiv hEqJ

/-- Counterexample soundness: any `MiterNonEquiv` on `unrollKBaseMiter` rejects the pair
with a real infinite-trace divergence witnessing `¬ TraceEquiv` (under `AssumeExtensible`). -/
theorem kIndBase_cex_implies_notTraceEquiv {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (k : Nat)
    (hBound : 2 * kBaseNodeBound caG caI initAig k < 4294967296)
    (hExt : AssumeExtensible gold impl hIn)
    (hne : MiterNonEquiv (unrollKBaseMiter caG caI hIn hOut initAig k)) :
    ¬ TraceEquiv gold impl hIn hOut initRel :=
  let ⟨cex⟩ := kIndBase_cex_implies_witness caG caI hIn hOut initAig k hBound hne
  kIndBaseCex_implies_notTraceEquiv hExt cex

/-- Unconstrained specialization of `kIndBase_cex_implies_notTraceEquiv` when both
circuits have trivial (`True`) combinational assumptions. -/
theorem kIndBase_cex_implies_notTraceEquiv_unconstrained {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (hAG : ∀ inp st, gold.assume inp st) (hAI : ∀ inp st, impl.assume inp st)
    {initRel : Bits gold.nReg → Bits impl.nReg → Prop}
    (initAig :
      StateRelAig gold impl (fun sG sI => gold.initOk sG ∧ impl.initOk sI ∧ initRel sG sI))
    (k : Nat)
    (hBound : 2 * kBaseNodeBound caG caI initAig k < 4294967296)
    (hne : MiterNonEquiv (unrollKBaseMiter caG caI hIn hOut initAig k)) :
    ¬ TraceEquiv gold impl hIn hOut initRel :=
  kIndBase_cex_implies_notTraceEquiv caG caI hIn hOut initAig k hBound
    (fun sG sI => ⟨Bits.zero gold.nIn, hAG _ sG, hAI _ sI⟩) hne

end

end LeanQbe.T.Examples.Cec.Seq
