/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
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
  have hwf0 : g0.Wf := fun i hi => by simp [g0] at hi
  have hCurG0 : ∀ i, (curG0 i >>> 1).toNat < g0.A + 1 + g0.nodes.size := fun i => by
    have h := lsr1_u32_two_mul_lt (k := 1 + i.val) (N := A + 1) (by omega) hb0
    dsimp only [curG0, g0]; rw [h]; omega
  have hCurI0 : ∀ i, (curI0 i >>> 1).toNat < g0.A + 1 + g0.nodes.size := fun i => by
    have h := lsr1_u32_two_mul_lt (k := gold.nReg + 1 + i.val) (N := A + 1) (by omega) hb0
    dsimp only [curI0, g0]; rw [h]; omega
  induction m with
  | zero =>
    have hInitAtoms : ∀ n, 1 ≤ n → n ≤ initAig.aig.A →
        (stepRelAtomLits gold impl curG0 curI0 n >>> 1).toNat < g0.A + 1 + g0.nodes.size := by
      intro n h1 h2; rw [initAig.atoms_ok] at h2
      exact stepRelAtomLits_lt gold impl curG0 curI0 (g0.A + 1 + g0.nodes.size)
        hCurG0 hCurI0 n h1 h2
    have hbInit : 2 * (g0.A + 1 + g0.nodes.size + initAig.aig.nodes.size) < 4294967296 := by
      simp only [g0, Array.size_empty]; omega
    have hAInit : resInit.1.A = A := appendSubAig_A _ _ _
    have hSzInit : resInit.1.nodes.size = initAig.aig.nodes.size := by
      simp [resInit, appendSubAig_size, g0]
    have hWfInit : resInit.1.Wf := appendSubAig_wf hwf0 initAig.wf hInitAtoms hbInit
    have hGdInit : (resInit.2 initAig.relLit >>> 1).toNat <
        resInit.1.A + 1 + resInit.1.nodes.size :=
      appendSubAig_remap_lt hInitAtoms hbInit initAig.relLit_wf
    have hExt0 : g0 ≤ resInit.1 := appendSubAig_extends _ _ _
    have hCurG0' : ∀ i, (curG0 i >>> 1).toNat < resInit.1.A + 1 + resInit.1.nodes.size := by
      intro i; rw [hAInit, hSzInit]
      have h1 := hCurG0 i; dsimp only [g0, Array.size_empty, Nat.add_zero] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    have hCurI0' : ∀ i, (curI0 i >>> 1).toNat < resInit.1.A + 1 + resInit.1.nodes.size := by
      intro i; rw [hAInit, hSzInit]
      have h1 := hCurI0 i; dsimp only [g0, Array.size_empty, Nat.add_zero] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    dsimp only [unrollBaseLoop, st0]
    refine ⟨hAInit, by rw [hSzInit]; exact Nat.le_add_right _ _, hWfInit, hGdInit, hCurG0',
      hCurI0', fun _ hq => by simp at hq, by simp, ?_, ?_, ?_⟩
    · have hEv := appendSubAig_evalLit hwf0 initAig.wf ρ hInitAtoms hbInit initAig.relLit_wf
      dsimp only at hEv
      have hCongr : initAig.aig.evalLit (fun n =>
          if 1 ≤ n ∧ n ≤ initAig.aig.A then g0.evalLit ρ (stepRelAtomLits gold impl curG0 curI0 n)
          else false) initAig.relLit =
          initAig.aig.evalLit (pairRegEnv (kUnrollDecode gold impl k ρ).1
            (kUnrollDecode gold impl k ρ).2.1) initAig.relLit := by
        apply evalLit_congr_atoms
        intro n h1 h2
        simp only [h1, h2, and_self, ↓reduceIte]
        rw [initAig.atoms_ok] at h2
        apply eval_stepRelAtomLits ρ curG0 curI0 _ _
          (fun i => eval_atom_two_mul (g := g0) ρ (by omega) (by simp [g0]; omega) hb0)
          (fun i => eval_atom_two_mul (g := g0) ρ (by omega) (by simp [g0]; omega) hb0) n h1 h2
      change resInit.1.evalLit ρ (resInit.2 initAig.relLit) = true ↔ _
      rw [hEv, hCongr, initAig.rel_ok]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun _ ht => by omega⟩,
             fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩⟩
    · intro _
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [Aig.evalLit_extend_node hExt0 (hCurG0 i)]
        exact eval_atom_two_mul (g := g0) ρ (by omega) (by simp [g0]; omega) hb0
      · rw [Aig.evalLit_extend_node hExt0 (hCurI0 i)]
        exact eval_atom_two_mul (g := g0) ρ (by omega) (by simp [g0]; omega) hb0
    · intro _
      refine ⟨fun _ ht => by omega, fun _ _ _ ht => by omega, fun _ hq => by simp at hq⟩
  | succ t ih =>
    have htLt : t < k := hm
    rcases ih (Nat.le_of_lt htLt) with
      ⟨hAP, hSzP, hWfP, hGdP, hCGP, hCIP, hRawP, hLenP, hEvGdP, hEvStP, hPairsP⟩
    let prev := unrollBaseLoop caG caI hIn hOut invOpt st0 t
    let dec := kUnrollDecode gold impl k ρ
    let trG := padInputs dec.2.2
    let trI := fun u => Bits.cast hIn.symm (trG u)
    let invN := invNodeCount invOpt
    have hSzP' : prev.aig.nodes.size ≤
        initAig.aig.nodes.size + t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) :=
      hSzP
    have hMulLe : t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
        (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) ≤
        k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) := by
      calc t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
             (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN)
        _ = (t + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) :=
              (Nat.succ_mul _ _).symm
        _ ≤ k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) :=
              Nat.mul_le_mul_right _ htLt
    have hBStep : 2 * (prev.aig.A + 1 + prev.aig.nodes.size +
        (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN)) < 4294967296 := by
      have hSum : prev.aig.nodes.size + (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) ≤
          initAig.aig.nodes.size + k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) := by
        calc prev.aig.nodes.size + (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN)
          _ ≤ (initAig.aig.nodes.size +
                 t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN)) +
               (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) := Nat.add_le_add_right hSzP' _
          _ = initAig.aig.nodes.size +
               (t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
                 (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN)) := Nat.add_assoc _ _ _
          _ ≤ initAig.aig.nodes.size + k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) :=
                Nat.add_le_add_left hMulLe _
      dsimp only [invN] at hSum ⊢
      rw [hAP]; omega
    have hInAtomsG : ∀ i : Fin gold.nIn,
        prev.aig.evalLit ρ (UInt32.ofNat
          (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) = trG t i := by
      intro i
      rw [eval_unroll_in_atom ρ hAP (by rw [hAP]; exact hb0) t htLt i]
      dsimp only [trG, dec, padInputs]
      simp only [htLt, ↓reduceDIte]
    rcases embedCircStep_spec caG caI hIn hOut hWfP ρ htLt hAP hGdP hCGP hCIP
        (by dsimp only [invN, prev] at hBStep; omega)
        (trG t) (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)
        hInAtomsG (fun hGd i => (hEvStP hGd).1 i) (fun hGd i => (hEvStP hGd).2 i) with
      ⟨hAEmb, hSzEmb, hExtEmb, hWfEmb, hGdEmb, hNGEmb, hNIEmb, hOGEmb, hOIEmb,
       hEvGdEmb, hEvGEmb, hEvIEmb⟩
    let emb := embedCircStep caG caI hIn hOut prev.aig prev.guardLit prev.curG prev.curI t
    have hEvGdEquiv : emb.aig.evalLit ρ emb.guardLit = true ↔
        (gold.initOk dec.1 ∧ impl.initOk dec.2.1 ∧ initRel dec.1 dec.2.1 ∧
         (∀ u, u < t + 1 → gold.assume (trG u) (stateAt gold dec.1 trG u) ∧
                             impl.assume (trI u) (stateAt impl dec.2.1 trI u))) := by
      rw [hEvGdEmb, hEvGdP]
      constructor
      · rintro ⟨⟨h1, h2, h3, hPrev⟩, hAGt, hAIt⟩
        refine ⟨h1, h2, h3, fun u hu => ?_⟩
        by_cases hut : u < t
        · exact hPrev u hut
        · have heq : u = t := by omega
          subst heq
          exact ⟨hAGt, hAIt⟩
      · rintro ⟨h1, h2, h3, hAll⟩
        exact ⟨⟨h1, h2, h3, fun u hu => hAll u (Nat.lt_succ_of_lt hu)⟩, hAll t (Nat.lt_succ_self t)⟩
    cases invOpt with
    | none =>
      dsimp only [unrollBaseLoop]
      refine ⟨hAEmb.trans hAP,
        by rw [hSzEmb, Nat.succ_mul]; dsimp only [invNodeCount] at hSzP ⊢; omega, hWfEmb,
        hGdEmb, hNGEmb, hNIEmb, ?_, ?_, hEvGdEquiv, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hqP | hqO
        · have h0 := hRawP q hqP
          rw [hAEmb, hSzEmb]; omega
        · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
          exact ⟨hOGEmb j, hOIEmb j⟩
      · rw [List.length_append, List.length_map, List.length_finRange]
        have : t * (gold.nOut + 1) + gold.nOut ≤ (t + 1) * (gold.nOut + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      · intro hGdTrue
        have hPrevTrue : prev.aig.evalLit ρ prev.guardLit = true := (hEvGdEmb.mp hGdTrue).1
        have hAssT := (hEvGdEquiv.mp hGdTrue).2.2.2 t (Nat.lt_succ_self t)
        exact ⟨fun i => by rw [stateAt_succ]; exact (hEvGEmb hPrevTrue hAssT.1).1 i,
               fun i => by rw [stateAt_succ]; exact (hEvIEmb hPrevTrue hAssT.2).1 i⟩
      · intro hGdTrue
        have hPrevTrue : prev.aig.evalLit ρ prev.guardLit = true := (hEvGdEmb.mp hGdTrue).1
        have hAssT := (hEvGdEquiv.mp hGdTrue).2.2.2 t (Nat.lt_succ_self t)
        have hPairsPrev := hPairsP hPrevTrue
        refine ⟨fun u hu j => ?_, fun _ hNone => by simp at hNone, fun q hq hDiff => ?_⟩
        · by_cases hut : u < t
          · rcases hPairsPrev.1 u hut j with ⟨q, hqM, hq1, hq2⟩
            have hqWf := hRawP q hqM
            refine ⟨q, List.mem_append.mpr (Or.inl hqM), ?_, ?_⟩
            · rw [Aig.evalLit_extend_node hExtEmb hqWf.1, hq1]
            · rw [Aig.evalLit_extend_node hExtEmb hqWf.2, hq2]
          · have heq : u = t := by omega
            subst heq
            refine ⟨(emb.outG j, emb.outI j),
              List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)), ?_, ?_⟩
            · rw [(hEvGEmb hPrevTrue hAssT.1).2 j]; rfl
            · rw [(hEvIEmb hPrevTrue hAssT.2).2 j]; rfl
        · rcases List.mem_append.mp hq with hqP | hqO
          · have hqWf := hRawP q hqP
            rw [Aig.evalLit_extend_node hExtEmb hqWf.1,
                Aig.evalLit_extend_node hExtEmb hqWf.2] at hDiff
            rcases hPairsPrev.2.2 q hqP hDiff with ⟨u, hu, j, hD⟩ | ⟨inv, hSome, _⟩
            · exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, j, hD⟩
            · simp at hSome
          · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
            rw [(hEvGEmb hPrevTrue hAssT.1).2 j, (hEvIEmb hPrevTrue hAssT.2).2 j] at hDiff
            exact Or.inl ⟨t, Nat.lt_succ_self t, j,
              fun h => hDiff (by simpa [runTrace] using h.symm)⟩
    | some inv =>
      dsimp only [unrollBaseLoop]
      have hAtomsInv : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
          (stepRelAtomLits gold impl prev.curG prev.curI n >>> 1).toNat <
            emb.aig.A + 1 + emb.aig.nodes.size := by
        intro n h1 h2; rw [inv.atoms_ok] at h2
        exact stepRelAtomLits_lt gold impl prev.curG prev.curI
          (emb.aig.A + 1 + emb.aig.nodes.size)
          (fun i => by rw [hAEmb, hSzEmb]; exact Nat.lt_of_lt_of_le (hCGP i) (by omega))
          (fun i => by rw [hAEmb, hSzEmb]; exact Nat.lt_of_lt_of_le (hCIP i) (by omega)) n h1 h2
      let resInv := appendSubAig emb.aig inv.aig (stepRelAtomLits gold impl prev.curG prev.curI)
      have hAInv : resInv.1.A = A := by rw [appendSubAig_A, hAEmb, hAP]
      have hSzInv : resInv.1.nodes.size = emb.aig.nodes.size + inv.aig.nodes.size :=
        appendSubAig_size _ _ _
      have hBInv : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + inv.aig.nodes.size) < 4294967296 := by
        rw [hAEmb, hSzEmb]; dsimp only [invN, invNodeCount, prev] at hBStep; omega
      have hWfInv : resInv.1.Wf := appendSubAig_wf hWfEmb inv.wf hAtomsInv hBInv
      have hExtEmbInv : emb.aig ≤ resInv.1 := appendSubAig_extends _ _ _
      have hExtPInv : prev.aig ≤ resInv.1 := Aig.extends_trans hExtEmb hExtEmbInv
      have hInvLitLt : (resInv.2 inv.relLit >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size :=
        appendSubAig_remap_lt hAtomsInv hBInv inv.relLit_wf
      have hOneLt : ((1 : UInt32) >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
        rw [show ((1 : UInt32) >>> 1).toNat = 0 from by decide]; omega
      have hEvInv : prev.aig.evalLit ρ prev.guardLit = true →
          (resInv.1.evalLit ρ (resInv.2 inv.relLit) = true ↔
            Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)) := by
        intro hPrevTrue
        have hAp := appendSubAig_evalLit hWfEmb inv.wf ρ hAtomsInv hBInv inv.relLit_wf
        dsimp only at hAp
        have hCongr : inv.aig.evalLit (fun n =>
            if 1 ≤ n ∧ n ≤ inv.aig.A then
              emb.aig.evalLit ρ (stepRelAtomLits gold impl prev.curG prev.curI n)
            else false) inv.relLit =
            inv.aig.evalLit (pairRegEnv (stateAt gold dec.1 trG t)
              (stateAt impl dec.2.1 trI t)) inv.relLit := by
          apply evalLit_congr_atoms
          intro n h1 h2
          simp only [h1, h2, and_self, ↓reduceIte]
          rw [inv.atoms_ok] at h2
          exact eval_stepRelAtomLits ρ prev.curG prev.curI _ _
            (fun i => by
              rw [Aig.evalLit_extend_node hExtEmb (hCGP i)]; exact (hEvStP hPrevTrue).1 i)
            (fun i => by
              rw [Aig.evalLit_extend_node hExtEmb (hCIP i)]; exact (hEvStP hPrevTrue).2 i)
            n h1 h2
        change resInv.1.evalLit ρ (resInv.2 inv.relLit) = true ↔ _
        rw [hAp, hCongr, inv.rel_ok]
      refine ⟨hAInv,
        by rw [hSzInv, hSzEmb, Nat.succ_mul]; dsimp only [invNodeCount] at hSzP ⊢; omega, hWfInv,
        by
          rw [hAInv, ← hAP, ← hAEmb, hSzInv]
          exact Nat.lt_of_lt_of_le hGdEmb
            (Nat.add_le_add_left (Nat.le_add_right _ inv.aig.nodes.size) _),
        fun i => by
          rw [hAInv, ← hAP, ← hAEmb, hSzInv]
          exact Nat.lt_of_lt_of_le (hNGEmb i)
            (Nat.add_le_add_left (Nat.le_add_right _ inv.aig.nodes.size) _),
        fun i => by
          rw [hAInv, ← hAP, ← hAEmb, hSzInv]
          exact Nat.lt_of_lt_of_le (hNIEmb i)
            (Nat.add_le_add_left (Nat.le_add_right _ inv.aig.nodes.size) _),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · rcases List.mem_append.mp hq1 with hqP | hqO
          · have h0 := hRawP q hqP
            rw [hAInv, hSzInv, hSzEmb]; rw [hAP] at h0; omega
          · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
            refine ⟨by
                rw [hAInv, ← hAP, ← hAEmb, hSzInv]
                exact Nat.lt_of_lt_of_le (hOGEmb j)
                  (Nat.add_le_add_left (Nat.le_add_right _ inv.aig.nodes.size) _),
              by
                rw [hAInv, ← hAP, ← hAEmb, hSzInv]
                exact Nat.lt_of_lt_of_le (hOIEmb j)
                  (Nat.add_le_add_left (Nat.le_add_right _ inv.aig.nodes.size) _)⟩
        · simp only [List.mem_singleton] at hq2
          subst hq2; exact ⟨hInvLitLt, hOneLt⟩
      · rw [List.length_append, List.length_append, List.length_map, List.length_finRange,
            List.length_singleton]
        have : t * (gold.nOut + 1) + (gold.nOut + 1) = (t + 1) * (gold.nOut + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Aig.evalLit_extend_node hExtEmbInv hGdEmb]; exact hEvGdEquiv
      · intro hGdTrue
        rw [Aig.evalLit_extend_node hExtEmbInv hGdEmb] at hGdTrue
        have hPrevTrue : prev.aig.evalLit ρ prev.guardLit = true := (hEvGdEmb.mp hGdTrue).1
        have hAssT := (hEvGdEquiv.mp hGdTrue).2.2.2 t (Nat.lt_succ_self t)
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [Aig.evalLit_extend_node hExtEmbInv (hNGEmb i), stateAt_succ]
          exact (hEvGEmb hPrevTrue hAssT.1).1 i
        · rw [Aig.evalLit_extend_node hExtEmbInv (hNIEmb i), stateAt_succ]
          exact (hEvIEmb hPrevTrue hAssT.2).1 i
      · intro hGdTrue
        rw [Aig.evalLit_extend_node hExtEmbInv hGdEmb] at hGdTrue
        have hPrevTrue : prev.aig.evalLit ρ prev.guardLit = true := (hEvGdEmb.mp hGdTrue).1
        have hAssT := (hEvGdEquiv.mp hGdTrue).2.2.2 t (Nat.lt_succ_self t)
        have hPairsPrev := hPairsP hPrevTrue
        refine ⟨fun u hu j => ?_, fun inv' hSome u hu => ?_, fun q hq hDiff => ?_⟩
        · by_cases hut : u < t
          · rcases hPairsPrev.1 u hut j with ⟨q, hqM, hq1, hq2⟩
            have hqWf := hRawP q hqM
            refine ⟨q, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hqM))), ?_, ?_⟩
            · rw [Aig.evalLit_extend_node hExtPInv hqWf.1, hq1]
            · rw [Aig.evalLit_extend_node hExtPInv hqWf.2, hq2]
          · have heq : u = t := by omega
            subst heq
            refine ⟨(emb.outG j, emb.outI j),
              List.mem_append.mpr (Or.inl (List.mem_append.mpr
                (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))), ?_, ?_⟩
            · rw [Aig.evalLit_extend_node hExtEmbInv (hOGEmb j),
                  (hEvGEmb hPrevTrue hAssT.1).2 j]; rfl
            · rw [Aig.evalLit_extend_node hExtEmbInv (hOIEmb j),
                  (hEvIEmb hPrevTrue hAssT.2).2 j]; rfl
        · simp only [Option.some.injEq] at hSome
          subst hSome
          by_cases hut : u < t
          · rcases hPairsPrev.2.1 inv rfl u hut with ⟨q, hqM, hq1, hq2⟩
            have hqWf := hRawP q hqM
            refine ⟨q, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hqM))), ?_, ?_⟩
            · rw [Aig.evalLit_extend_node hExtPInv hqWf.1, hq1]
            · rw [Aig.evalLit_extend_node hExtPInv hqWf.2, hq2]
          · have heq : u = t := by omega
            subst heq
            refine ⟨(resInv.2 inv.relLit, 1),
              List.mem_append.mpr (Or.inr List.mem_cons_self), hEvInv hPrevTrue,
              Aig.evalLit_one _ _⟩
        · rcases List.mem_append.mp hq with hq1 | hq2
          · rcases List.mem_append.mp hq1 with hqP | hqO
            · have hqWf := hRawP q hqP
              rw [Aig.evalLit_extend_node hExtPInv hqWf.1,
                  Aig.evalLit_extend_node hExtPInv hqWf.2] at hDiff
              rcases hPairsPrev.2.2 q hqP hDiff with ⟨u, hu, j, hD⟩ | ⟨inv', hSome, u, hu, hNI⟩
              · exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, j, hD⟩
              · exact Or.inr ⟨inv', hSome, u, Nat.lt_succ_of_lt hu, hNI⟩
            · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
              rw [Aig.evalLit_extend_node hExtEmbInv (hOGEmb j),
                  Aig.evalLit_extend_node hExtEmbInv (hOIEmb j),
                  (hEvGEmb hPrevTrue hAssT.1).2 j,
                  (hEvIEmb hPrevTrue hAssT.2).2 j] at hDiff
              exact Or.inl ⟨t, Nat.lt_succ_self t, j,
                fun h => hDiff (by simpa [runTrace] using h.symm)⟩
          · simp only [List.mem_singleton] at hq2
            subst hq2
            rw [Aig.evalLit_one] at hDiff
            have hNot : ¬ Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t) := by
              intro hI; exact hDiff ((hEvInv hPrevTrue).mpr hI)
            exact Or.inr ⟨inv, rfl, t, Nat.lt_succ_self t, hNot⟩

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
  have hwf0 : g0.Wf := fun i hi => by simp [g0] at hi
  have hCurG0 : ∀ i, (curG0 i >>> 1).toNat < g0.A + 1 + g0.nodes.size := fun i => by
    have h := lsr1_u32_two_mul_lt (k := 1 + i.val) (N := A + 1) (by omega) hb0
    dsimp only [curG0, g0]; rw [h]; omega
  have hCurI0 : ∀ i, (curI0 i >>> 1).toNat < g0.A + 1 + g0.nodes.size := fun i => by
    have h := lsr1_u32_two_mul_lt (k := gold.nReg + 1 + i.val) (N := A + 1) (by omega) hb0
    dsimp only [curI0, g0]; rw [h]; omega
  induction m with
  | zero =>
    dsimp only [unrollStepLoop, st0]
    refine ⟨rfl, by simp [g0], hwf0, ?_, hCurG0, hCurI0, ?_, ?_⟩
    · rw [show ((1 : UInt32) >>> 1).toNat = 0 from by decide]; dsimp only [g0]; omega
    · rw [Aig.evalLit_one]
      exact ⟨fun _ ht => by omega, fun _ => rfl⟩
    · intro _
      refine ⟨fun i => eval_atom_two_mul (g := g0) ρ (by omega) (by simp [g0]; omega) hb0,
              fun i => eval_atom_two_mul (g := g0) ρ (by omega) (by simp [g0]; omega) hb0⟩
  | succ t ih =>
    have htLt : t < k + 1 := Nat.lt_succ_of_le (Nat.le_of_lt hm)
    rcases ih (Nat.le_of_lt hm) with
      ⟨hAP, hSzP, hWfP, hGdP, hCGP, hCIP, hEvGdP, hEvStP⟩
    let prev := unrollStepLoop caG caI hIn hOut invOpt st0 t
    let dec := kUnrollDecode gold impl (k + 1) ρ
    let trG := padInputs dec.2.2
    let trI := fun u => Bits.cast hIn.symm (trG u)
    let invN := invNodeCount invOpt
    let stepCost := (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) + (4 * gold.nOut + 1)
    have hPrevLe : prev.aig.nodes.size ≤ t * stepCost := by
      dsimp only [stepCost, invN]
      rw [Nat.add_assoc (caG.aig.nodes.size + caI.aig.nodes.size + 2 + _) (4 * gold.nOut) 1] at hSzP
      exact hSzP
    have hStepBound : t * stepCost + stepCost ≤
        (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
        k * (4 * gold.nOut + 1) := by
      calc t * stepCost + stepCost
        _ = (t + 1) * stepCost := (Nat.succ_mul t stepCost).symm
        _ ≤ k * stepCost := Nat.mul_le_mul_right stepCost hm
        _ = k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) + k * (4 * gold.nOut + 1) := by
              dsimp only [stepCost]; exact Nat.mul_add k _ _
        _ ≤ (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
              k * (4 * gold.nOut + 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
    have hBStep : 2 * (prev.aig.A + 1 + prev.aig.nodes.size + stepCost) < 4294967296 := by
      have hSum := Nat.le_trans (Nat.add_le_add_right hPrevLe stepCost) hStepBound
      dsimp only [invN, stepCost] at hSum ⊢
      rw [hAP]; omega
    have hInAtomsG : ∀ i : Fin gold.nIn,
        prev.aig.evalLit ρ (UInt32.ofNat
          (2 * (gold.nReg + impl.nReg + t * gold.nIn + 1 + i.val))) = trG t i := by
      intro i
      rw [eval_unroll_in_atom ρ hAP (by rw [hAP]; exact hb0) t htLt i]
      dsimp only [trG, dec, padInputs]
      simp only [htLt, ↓reduceDIte]
    have hBEmb : 2 * (prev.aig.A + 1 + prev.aig.nodes.size +
        (caG.aig.nodes.size + caI.aig.nodes.size + 2)) < 4294967296 := by
      dsimp only [stepCost] at hBStep; omega
    rcases embedCircStep_spec caG caI hIn hOut hWfP ρ htLt hAP hGdP hCGP hCIP
        hBEmb (trG t) (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)
        hInAtomsG (fun hGd i => (hEvStP hGd).1 i) (fun hGd i => (hEvStP hGd).2 i) with
      ⟨hAEmb, hSzEmb, hExtEmb, hWfEmb, hGdEmb, hNGEmb, hNIEmb, hOGEmb, hOIEmb,
       hEvGdEmb, hEvGEmb, hEvIEmb⟩
    let emb := embedCircStep caG caI hIn hOut prev.aig prev.guardLit prev.curG prev.curI t
    let lhsFn : Nat → UInt32 := fun j => if h : j < gold.nOut then emb.outG ⟨j, h⟩ else 0
    let rhsFn : Nat → UInt32 := fun j => if h : j < gold.nOut then emb.outI ⟨j, h⟩ else 0
    have hlWf : ∀ j, j < gold.nOut →
        (lhsFn j >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size :=
      fun j hj => by simp only [lhsFn, hj, ↓reduceDIte]; exact hOGEmb ⟨j, hj⟩
    have hrWf : ∀ j, j < gold.nOut →
        (rhsFn j >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size :=
      fun j hj => by simp only [rhsFn, hj, ↓reduceDIte]; exact hOIEmb ⟨j, hj⟩
    have hbEqs : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + 4 * gold.nOut) < 4294967296 := by
      dsimp only [stepCost, prev] at hBStep
      rw [hAEmb, hSzEmb]; omega
    have hEqsSpec := pushConjoinEqs_spec hWfEmb ρ gold.nOut hGdEmb hlWf hrWf hbEqs
    let pEqs := pushConjoinEqs emb.aig emb.guardLit lhsFn rhsFn gold.nOut
    have hAEqs : pEqs.1.A = A := by rw [pushConjoinEqs_A, hAEmb, hAP]
    have hSzEqs : pEqs.1.nodes.size = emb.aig.nodes.size + 4 * gold.nOut :=
      pushConjoinEqs_size _ _ _ _ _
    have hExtEmbEqs : emb.aig ≤ pEqs.1 := pushConjoinEqs_extends _ _ _ _ _
    have hExtPEqs : prev.aig ≤ pEqs.1 := Aig.extends_trans hExtEmb hExtEmbEqs
    have hEvEqs : pEqs.1.evalLit ρ pEqs.2 = true ↔
        (prev.aig.evalLit ρ prev.guardLit = true ∧
         gold.assume (trG t) (stateAt gold dec.1 trG t) ∧
         impl.assume (trI t) (stateAt impl dec.2.1 trI t) ∧
         Bits.cast hOut (runTrace impl dec.2.1 trI t).2 = (runTrace gold dec.1 trG t).2) := by
      change pEqs.1.evalLit ρ pEqs.2 = true ↔ _
      rw [hEqsSpec.2.2, hEvGdEmb]
      constructor
      · rintro ⟨⟨hGdP', hAGt, hAIt⟩, hOutJ⟩
        refine ⟨hGdP', hAGt, hAIt, ?_⟩
        funext j
        have hjEq : emb.aig.evalLit ρ (emb.outG j) = emb.aig.evalLit ρ (emb.outI j) := by
          have hRawJ := hOutJ j.val j.isLt
          simpa only [lhsFn, rhsFn, dite_eq_left j.isLt] using hRawJ
        have h1 : emb.aig.evalLit ρ (emb.outG j) =
            gold.outFn (trG t) (stateAt gold dec.1 trG t) j := (hEvGEmb hGdP' hAGt).2 j
        have h2 : emb.aig.evalLit ρ (emb.outI j) =
            Bits.cast hOut (impl.outFn (Bits.cast hIn.symm (trG t))
              (stateAt impl dec.2.1 trI t)) j := (hEvIEmb hGdP' hAIt).2 j
        rw [h1, h2] at hjEq
        simpa [runTrace] using hjEq.symm
      · rintro ⟨hGdP', hAGt, hAIt, hOutEq⟩
        refine ⟨⟨hGdP', hAGt, hAIt⟩, fun j hj => ?_⟩
        have h1 : emb.aig.evalLit ρ (emb.outG ⟨j, hj⟩) =
            gold.outFn (trG t) (stateAt gold dec.1 trG t) ⟨j, hj⟩ :=
          (hEvGEmb hGdP' hAGt).2 ⟨j, hj⟩
        have h2 : emb.aig.evalLit ρ (emb.outI ⟨j, hj⟩) =
            Bits.cast hOut (impl.outFn (Bits.cast hIn.symm (trG t))
              (stateAt impl dec.2.1 trI t)) ⟨j, hj⟩ :=
          (hEvIEmb hGdP' hAIt).2 ⟨j, hj⟩
        have hEqEmb : emb.aig.evalLit ρ (emb.outG ⟨j, hj⟩) =
            emb.aig.evalLit ρ (emb.outI ⟨j, hj⟩) := by
          rw [h1, h2]
          simpa [runTrace] using (congrFun hOutEq ⟨j, hj⟩).symm
        simpa only [lhsFn, rhsFn, dite_eq_left hj] using hEqEmb
    cases invOpt with
    | none =>
      dsimp only [unrollStepLoop]
      refine ⟨hAEqs,
        by
          let invNone : Option (StateRelAig gold impl Inv) := none
          have h2 : caG.aig.nodes.size + caI.aig.nodes.size + 2 + 4 * gold.nOut ≤
              caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount invNone +
                4 * gold.nOut + 1 := by
            dsimp only [invNodeCount, invNone]; omega
          calc pEqs.1.nodes.size
            _ = (unrollStepLoop caG caI hIn hOut invNone st0 t).aig.nodes.size +
                  (caG.aig.nodes.size + caI.aig.nodes.size + 2 + 4 * gold.nOut) := by
                  dsimp only [invNone]; rw [hSzEqs, hSzEmb]; omega
            _ ≤ t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount invNone +
                    4 * gold.nOut + 1) +
                  (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount invNone +
                    4 * gold.nOut + 1) :=
                  Nat.add_le_add hSzP h2
            _ = (t + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount invNone +
                  4 * gold.nOut + 1) := (Nat.succ_mul _ _).symm,
        hEqsSpec.1, hEqsSpec.2.1,
        fun i => by
          rw [hAEqs, ← hAP, ← hAEmb, hSzEqs]
          exact Nat.lt_of_lt_of_le (hNGEmb i) (Nat.add_le_add_left (Nat.le_add_right _ _) _),
        fun i => by
          rw [hAEqs, ← hAP, ← hAEmb, hSzEqs]
          exact Nat.lt_of_lt_of_le (hNIEmb i) (Nat.add_le_add_left (Nat.le_add_right _ _) _),
        ?_, ?_⟩
      · rw [hEvEqs, hEvGdP]
        constructor
        · rintro ⟨hPrev, hAGt, hAIt, hOutT⟩ u hu
          by_cases hut : u < t
          · exact hPrev u hut
          · have heq : u = t := by omega
            subst heq
            exact ⟨hAGt, hAIt, hOutT, fun _ hSome => by simp at hSome⟩
        · intro hAll
          have htAll := hAll t (Nat.lt_succ_self t)
          exact ⟨fun u hu => hAll u (Nat.lt_succ_of_lt hu), htAll.1, htAll.2.1, htAll.2.2.1⟩
      · intro hGdTrue
        change pEqs.1.evalLit ρ pEqs.2 = true at hGdTrue
        have hEqs := hEvEqs.mp hGdTrue
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [Aig.evalLit_extend_node hExtEmbEqs (hNGEmb i), stateAt_succ]
          exact (hEvGEmb hEqs.1 hEqs.2.1).1 i
        · rw [Aig.evalLit_extend_node hExtEmbEqs (hNIEmb i), stateAt_succ]
          exact (hEvIEmb hEqs.1 hEqs.2.2.1).1 i
    | some inv =>
      dsimp only [unrollStepLoop]
      have hAtomsInv : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
          (stepRelAtomLits gold impl prev.curG prev.curI n >>> 1).toNat <
            pEqs.1.A + 1 + pEqs.1.nodes.size := by
        intro n h1 h2; rw [inv.atoms_ok] at h2
        exact stepRelAtomLits_lt gold impl prev.curG prev.curI (pEqs.1.A + 1 + pEqs.1.nodes.size)
          (fun i => by
            rw [hAEqs, hSzEqs, hSzEmb]; rw [hAP] at hCGP
            exact Nat.lt_of_lt_of_le (hCGP i) (by omega))
          (fun i => by
            rw [hAEqs, hSzEqs, hSzEmb]; rw [hAP] at hCIP
            exact Nat.lt_of_lt_of_le (hCIP i) (by omega))
          n h1 h2
      let resInv := appendSubAig pEqs.1 inv.aig (stepRelAtomLits gold impl prev.curG prev.curI)
      have hAInv : resInv.1.A = A := by rw [appendSubAig_A, hAEqs]
      have hSzInv : resInv.1.nodes.size = pEqs.1.nodes.size + inv.aig.nodes.size :=
        appendSubAig_size _ _ _
      have hBInv : 2 * (pEqs.1.A + 1 + pEqs.1.nodes.size + inv.aig.nodes.size) < 4294967296 := by
        dsimp only [invN, invNodeCount, stepCost, prev] at hBStep
        rw [hAEqs, hSzEqs, hSzEmb]; rw [hAP] at hBStep; omega
      have hWfInv : resInv.1.Wf := appendSubAig_wf hEqsSpec.1 inv.wf hAtomsInv hBInv
      have hExtEqsInv : pEqs.1 ≤ resInv.1 := appendSubAig_extends _ _ _
      have hExtEmbInv : emb.aig ≤ resInv.1 := Aig.extends_trans hExtEmbEqs hExtEqsInv
      have hInvLitLt : (resInv.2 inv.relLit >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size :=
        appendSubAig_remap_lt hAtomsInv hBInv inv.relLit_wf
      have hGdEqsLt : (pEqs.2 >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
        rw [hAInv, ← hAEqs, hSzInv]
        exact Nat.lt_of_lt_of_le hEqsSpec.2.1 (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      let pInv := resInv.1.pushNode pEqs.2 (resInv.2 inv.relLit)
      have hWfPInv : pInv.1.Wf := Aig.pushNode_wf hWfInv hGdEqsLt hInvLitLt
      have hExtInvPInv : resInv.1 ≤ pInv.1 := Aig.pushNode_extends _ _ _
      have hExtEmbPInv : emb.aig ≤ pInv.1 := Aig.extends_trans hExtEmbInv hExtInvPInv
      have hAPInv : pInv.1.A = A := hAInv
      have hSzPInv : pInv.1.nodes.size = resInv.1.nodes.size + 1 := by
        simp only [pInv, Aig.pushNode, Array.size_push]
      have hbInv : 2 * (resInv.1.A + 1 + resInv.1.nodes.size) < 4294967296 := by
        dsimp only [invN, invNodeCount, stepCost, prev] at hBStep
        rw [hAInv, hSzInv, hSzEqs, hSzEmb, ← hAEqs, pushConjoinEqs_A, hAEmb]
        rw [hAP] at hBStep; omega
      have hOutPInv : (pInv.2 >>> 1).toNat < pInv.1.A + 1 + pInv.1.nodes.size := by
        rw [pushNode_out_lsr1 hbInv]
        simp only [pInv, Aig.pushNode, Array.size_push]; omega
      have hEvInv : prev.aig.evalLit ρ prev.guardLit = true →
          (resInv.1.evalLit ρ (resInv.2 inv.relLit) = true ↔
            Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)) := by
        intro hPrevTrue
        have hAp := appendSubAig_evalLit hEqsSpec.1 inv.wf ρ hAtomsInv hBInv inv.relLit_wf
        dsimp only at hAp
        have hCongr : inv.aig.evalLit (fun n =>
            if 1 ≤ n ∧ n ≤ inv.aig.A then
              pEqs.1.evalLit ρ (stepRelAtomLits gold impl prev.curG prev.curI n)
            else false) inv.relLit =
            inv.aig.evalLit (pairRegEnv (stateAt gold dec.1 trG t)
              (stateAt impl dec.2.1 trI t)) inv.relLit := by
          apply evalLit_congr_atoms
          intro n h1 h2
          simp only [h1, h2, and_self, ↓reduceIte]
          rw [inv.atoms_ok] at h2
          exact eval_stepRelAtomLits ρ prev.curG prev.curI _ _
            (fun i => by
              rw [Aig.evalLit_extend_node hExtPEqs (hCGP i)]; exact (hEvStP hPrevTrue).1 i)
            (fun i => by
              rw [Aig.evalLit_extend_node hExtPEqs (hCIP i)]; exact (hEvStP hPrevTrue).2 i)
            n h1 h2
        change resInv.1.evalLit ρ (resInv.2 inv.relLit) = true ↔ _
        rw [hAp, hCongr, inv.rel_ok]
      have hEvPInv : pInv.1.evalLit ρ pInv.2 = true ↔
          (pEqs.1.evalLit ρ pEqs.2 = true ∧
           Inv (stateAt gold dec.1 trG t) (stateAt impl dec.2.1 trI t)) := by
        have hP := Aig.pushNode_evalLit hWfInv ρ hGdEqsLt hInvLitLt hbInv
        change pInv.1.evalLit ρ pInv.2 = true ↔ _
        rw [hP, Aig.evalLit_extend_node hExtEqsInv hEqsSpec.2.1, Bool.and_eq_true]
        constructor
        · rintro ⟨hEqsOk, hInvOk⟩
          have hPrevTrue := (hEvEqs.mp hEqsOk).1
          exact ⟨hEqsOk, (hEvInv hPrevTrue).mp hInvOk⟩
        · rintro ⟨hEqsOk, hInvOk⟩
          have hPrevTrue := (hEvEqs.mp hEqsOk).1
          exact ⟨hEqsOk, (hEvInv hPrevTrue).mpr hInvOk⟩
      refine ⟨hAPInv,
        by
          have h2 : caG.aig.nodes.size + caI.aig.nodes.size + 2 + 4 * gold.nOut +
                inv.aig.nodes.size + 1 ≤
              caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount (some inv) +
                4 * gold.nOut + 1 := by
            dsimp only [invNodeCount]; omega
          calc pInv.1.nodes.size
            _ = (unrollStepLoop caG caI hIn hOut (some inv) st0 t).aig.nodes.size +
                  (caG.aig.nodes.size + caI.aig.nodes.size + 2 + 4 * gold.nOut +
                    inv.aig.nodes.size + 1) := by
                  rw [hSzPInv, hSzInv, hSzEqs, hSzEmb]; omega
            _ ≤ t * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount (some inv) +
                    4 * gold.nOut + 1) +
                  (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invNodeCount (some inv) +
                    4 * gold.nOut + 1) :=
                  Nat.add_le_add hSzP h2
            _ = (t + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 +
                  invNodeCount (some inv) + 4 * gold.nOut + 1) :=
                  (Nat.succ_mul _ _).symm,
        hWfPInv, hOutPInv,
        fun i => by
          rw [hAPInv, ← hAP, ← hAEmb, hSzPInv, hSzInv, hSzEqs]
          exact Nat.lt_of_lt_of_le (hNGEmb i) (Nat.add_le_add_left
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))) _),
        fun i => by
          rw [hAPInv, ← hAP, ← hAEmb, hSzPInv, hSzInv, hSzEqs]
          exact Nat.lt_of_lt_of_le (hNIEmb i) (Nat.add_le_add_left
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))) _),
        ?_, ?_⟩
      · rw [hEvPInv, hEvEqs, hEvGdP]
        constructor
        · rintro ⟨⟨hPrev, hAGt, hAIt, hOutT⟩, hInvT⟩ u hu
          by_cases hut : u < t
          · exact hPrev u hut
          · have heq : u = t := by omega
            subst heq
            exact ⟨hAGt, hAIt, hOutT, fun _ _ => hInvT⟩
        · intro hAll
          have htAll := hAll t (Nat.lt_succ_self t)
          exact ⟨⟨fun u hu => hAll u (Nat.lt_succ_of_lt hu), htAll.1, htAll.2.1, htAll.2.2.1⟩,
            htAll.2.2.2 inv rfl⟩
      · intro hGdTrue
        change pInv.1.evalLit ρ pInv.2 = true at hGdTrue
        have hEqs := hEvEqs.mp (hEvPInv.mp hGdTrue).1
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [Aig.evalLit_extend_node hExtEmbPInv (hNGEmb i), stateAt_succ]
          exact (hEvGEmb hEqs.1 hEqs.2.1).1 i
        · rw [Aig.evalLit_extend_node hExtEmbPInv (hNIEmb i), stateAt_succ]
          exact (hEvIEmb hEqs.1 hEqs.2.2.1).1 i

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

theorem unrollKStepBuild_wf {gold impl : SeqCircuit}
    (caG : CircuitAig gold) (caI : CircuitAig impl)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (invOpt : Option (StateRelAig gold impl Inv)) (k : Nat)
    (hBound : 2 * kStepNodeBound caG caI k (invNodeCount invOpt) < 4294967296) :
    (unrollKStepBuild caG caI hIn hOut invOpt k).orig.Wf := by
  let A := gold.nReg + impl.nReg + (k + 1) * gold.nIn
  let g0 : Aig := { A := A, nodes := #[] }
  let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
  let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
  let st0 : StepUnrollState gold impl := { aig := g0, curG := curG0, curI := curI0, guardLit := 1 }
  let stK := unrollStepLoop caG caI hIn hOut invOpt st0 k
  have hLoop := unrollStepLoop_spec caG caI hIn hOut invOpt k k (Nat.le_refl k)
    hBound (fun _ => false)
  rcases hLoop with ⟨hAK, hSzK, hWfK, hGdK, hCGK, hCIK, _, _⟩
  dsimp only [kStepNodeBound] at hBound
  let invN := invNodeCount invOpt
  have hSzK' : stK.aig.nodes.size ≤
      k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) := hSzK
  have hAK' : stK.aig.A = A := hAK
  have hEmbB : 2 * (stK.aig.A + 1 + stK.aig.nodes.size +
      (caG.aig.nodes.size + caI.aig.nodes.size + 2)) < 4294967296 := by
    have h1 : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
        (caG.aig.nodes.size + caI.aig.nodes.size + 2) ≤
        (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
          k * (4 * gold.nOut + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    dsimp only [invN, A] at hSzK' h1 ⊢
    rw [hAK']; omega
  rcases embedCircStep_spec caG caI hIn hOut hWfK (fun _ => false) (Nat.lt_succ_self k) hAK
      hGdK hCGK hCIK hEmbB (fun _ => false)
      (fun i => stK.aig.evalLit (fun _ => false) (stK.curG i))
      (fun i => stK.aig.evalLit (fun _ => false) (stK.curI i))
      (fun _ => eval_unroll_in_atom (fun _ => false) hAK (by rw [hAK]; omega) k
        (Nat.lt_succ_self k) _)
      (fun _ _ => rfl) (fun _ _ => rfl) with
    ⟨hAE, hSzE, _, hWfE, hGdE, _, _, hOGE, hOIE, _, _, _⟩
  let emb := embedCircStep caG caI hIn hOut stK.aig stK.guardLit stK.curG stK.curI k
  dsimp only [unrollKStepBuild]
  cases invOpt with
  | none =>
    exact pushGuardedPairs_wf hWfE hGdE (fun q hq => by
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; exact ⟨hOGE j, hOIE j⟩)
  | some inv =>
    have hAtomsInv : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
        (stepRelAtomLits gold impl stK.curG stK.curI n >>> 1).toNat <
          emb.aig.A + 1 + emb.aig.nodes.size := by
      intro n h1 h2; rw [inv.atoms_ok] at h2
      exact stepRelAtomLits_lt gold impl stK.curG stK.curI (emb.aig.A + 1 + emb.aig.nodes.size)
        (fun i => by rw [hAE, hSzE]; exact Nat.lt_of_lt_of_le (hCGK i) (by omega))
        (fun i => by rw [hAE, hSzE]; exact Nat.lt_of_lt_of_le (hCIK i) (by omega)) n h1 h2
    have hBInv : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + inv.aig.nodes.size) < 4294967296 := by
      have h1 : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
          (caG.aig.nodes.size + caI.aig.nodes.size + 2) + invN ≤
          (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
            k * (4 * gold.nOut + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      dsimp only [invN, invNodeCount, A] at hSzK h1 hBound ⊢
      rw [hAE, hSzE, hAK]; omega
    let resInv := appendSubAig emb.aig inv.aig (stepRelAtomLits gold impl stK.curG stK.curI)
    have hWfInv : resInv.1.Wf := appendSubAig_wf hWfE inv.wf hAtomsInv hBInv
    have hAInv : resInv.1.A = emb.aig.A := appendSubAig_A _ _ _
    have hSzInv : resInv.1.nodes.size = emb.aig.nodes.size + inv.aig.nodes.size :=
      appendSubAig_size _ _ _
    have hGdInv : (emb.guardLit >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
      rw [hAInv, hSzInv]
      exact Nat.lt_of_lt_of_le hGdE (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    have hRelLt : (resInv.2 inv.relLit >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size :=
      appendSubAig_remap_lt hAtomsInv hBInv inv.relLit_wf
    have hOneLt : ((1 : UInt32) >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
      rw [show ((1 : UInt32) >>> 1).toNat = 0 from by decide]; omega
    exact pushGuardedPairs_wf hWfInv hGdInv (fun q hq => by
      rcases List.mem_append.mp hq with hqO | hqI
      · rcases List.mem_map.mp hqO with ⟨j, _, rfl⟩
        rw [hAInv, hSzInv]
        exact ⟨Nat.lt_of_lt_of_le (hOGE j) (Nat.add_le_add_left (Nat.le_add_right _ _) _),
               Nat.lt_of_lt_of_le (hOIE j) (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      · simp only [List.mem_singleton] at hqI; subst hqI; exact ⟨hRelLt, hOneLt⟩)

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
  have hDec := kUnrollDecode_kUnrollEnv sG0 sI0 inps
  have hSpec := unrollBaseLoop_spec caG caI hIn hOut initAig invOpt k k (Nat.le_refl k) hBound ρ
  rw [hDec] at hSpec
  rcases hSpec with ⟨hA, hSz, hWf, hGd, _, _, hRaw, hLen, hEvGd, _, hPairs⟩
  have hGdTrue : _ := hEvGd.mpr ⟨hIG, hII, hR0, fun u hu =>
    ⟨by simpa using hAG ⟨u, hu⟩, by simpa using hAI ⟨u, hu⟩⟩⟩
  dsimp only [kBaseNodeBound] at hBound
  have hPgp := pushGuardedPairs_spec hWf ρ hGd hRaw
    (by have hLen2 := Nat.mul_le_mul_left 2 hLen; rw [hA]; omega)
  have hPairSpec := hPairs hGdTrue
  refine ⟨?_, ?_⟩
  · funext j
    rcases hPairSpec.1 t.val t.isLt j with ⟨p, hpM, hp1, hp2⟩
    rcases hPgp.1 p hpM with ⟨q, hqM, hq1, hq2⟩
    have hEq := hm ρ q hqM
    dsimp only [unrollKBaseBuild] at hEq
    rw [hq1, hq2, hGdTrue, Bool.true_and, Bool.true_and, hp1, hp2] at hEq
    exact hEq.symm
  · intro inv hSome
    rcases hPairSpec.2.1 inv hSome t.val t.isLt with ⟨p, hpM, hp1, hp2⟩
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
  have hDec := kUnrollDecode_kUnrollEnv sG sI inps
  have hLoop := unrollStepLoop_spec caG caI hIn hOut invOpt k k (Nat.le_refl k) hBound ρ
  rw [hDec] at hLoop
  rcases hLoop with ⟨hAK, hSzK, hWfK, hGdK, hCGK, hCIK, hEvGdK, hEvStK⟩
  dsimp only [kStepNodeBound] at hBound
  let invN := invNodeCount invOpt
  let trG := padInputs inps
  let trI := fun t => Bits.cast hIn.symm (trG t)
  have hLoopTrue : _ := hEvGdK.mpr (fun t ht =>
    ⟨hAG ⟨t, Nat.lt_succ_of_lt ht⟩, hAI ⟨t, Nat.lt_succ_of_lt ht⟩,
     (hPrev ⟨t, ht⟩).1, (hPrev ⟨t, ht⟩).2⟩)
  let A := gold.nReg + impl.nReg + (k + 1) * gold.nIn
  let g0 : Aig := { A := A, nodes := #[] }
  let curG0 : Fin gold.nReg → UInt32 := fun i => UInt32.ofNat (2 * (1 + i.val))
  let curI0 : Fin impl.nReg → UInt32 := fun i => UInt32.ofNat (2 * (gold.nReg + 1 + i.val))
  let st0 : StepUnrollState gold impl := { aig := g0, curG := curG0, curI := curI0, guardLit := 1 }
  let stK := unrollStepLoop caG caI hIn hOut invOpt st0 k
  have hSzK' : stK.aig.nodes.size ≤
      k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) := hSzK
  have hAK' : stK.aig.A = A := hAK
  have hEmbB : 2 * (stK.aig.A + 1 + stK.aig.nodes.size +
      (caG.aig.nodes.size + caI.aig.nodes.size + 2)) < 4294967296 := by
    have h1 : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
        (caG.aig.nodes.size + caI.aig.nodes.size + 2) ≤
        (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
          k * (4 * gold.nOut + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    dsimp only [invN, A] at hSzK' h1 ⊢
    rw [hAK']; omega
  have hInK : ∀ i : Fin gold.nIn,
      stK.aig.evalLit ρ (UInt32.ofNat
        (2 * (gold.nReg + impl.nReg + k * gold.nIn + 1 + i.val))) = trG k i := by
    intro i
    have h := eval_unroll_in_atom ρ hAK (by rw [hAK]; omega) k (Nat.lt_succ_self k) i
    rw [hDec] at h
    dsimp only [trG, padInputs]
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    exact h
  rcases embedCircStep_spec caG caI hIn hOut hWfK ρ (Nat.lt_succ_self k) hAK
      hGdK hCGK hCIK hEmbB (trG k) (stateAt gold sG trG k) (stateAt impl sI trI k)
      hInK (fun hGd i => (hEvStK hGd).1 i) (fun hGd i => (hEvStK hGd).2 i) with
    ⟨hAE, hSzE, hExtE, hWfE, hGdE, _, _, hOGE, hOIE, hEvGdE, hEvGE, hEvIE⟩
  let emb := embedCircStep caG caI hIn hOut stK.aig stK.guardLit stK.curG stK.curI k
  have hAssK : gold.assume (trG k) (stateAt gold sG trG k) ∧
      impl.assume (trI k) (stateAt impl sI trI k) :=
    ⟨hAG ⟨k, Nat.lt_succ_self k⟩, hAI ⟨k, Nat.lt_succ_self k⟩⟩
  have hGdEmbTrue : emb.aig.evalLit ρ emb.guardLit = true :=
    hEvGdE.mpr ⟨hLoopTrue, hAssK.1, hAssK.2⟩
  let outPairs := (List.finRange gold.nOut).map fun j => (emb.outG j, emb.outI j)
  cases invOpt with
  | none =>
    have hRawWf : ∀ p ∈ outPairs,
        (p.1 >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size ∧
        (p.2 >>> 1).toNat < emb.aig.A + 1 + emb.aig.nodes.size := by
      intro p hp; rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact ⟨hOGE j, hOIE j⟩
    have hBoundP : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + 2 * outPairs.length) < 4294967296 := by
      have hLen : outPairs.length = gold.nOut := by simp [outPairs]
      have h1 : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
          (caG.aig.nodes.size + caI.aig.nodes.size + 2) + 2 * gold.nOut ≤
          (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
            k * (4 * gold.nOut + 1) + 2 * (gold.nOut + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      dsimp only [invN, invNodeCount, A] at hSzK h1 hBound ⊢
      rw [hLen, hAE, hSzE, hAK]; omega
    have hPgp := pushGuardedPairs_spec hWfE ρ hGdE hRawWf hBoundP
    refine ⟨?_, fun _ hSome => by simp at hSome⟩
    funext j
    have hMem : (emb.outG j, emb.outI j) ∈ outPairs :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    rcases hPgp.1 _ hMem with ⟨q, hqM, hq1, hq2⟩
    have hEq := hm ρ q hqM
    dsimp only [unrollKStepBuild] at hEq
    rw [hq1, hq2, hGdEmbTrue, Bool.true_and, Bool.true_and,
        (hEvGE hLoopTrue hAssK.1).2 j, (hEvIE hLoopTrue hAssK.2).2 j] at hEq
    simp only [trG, trI, padInputs, Nat.lt_succ_self, ↓reduceDIte, runTrace] at hEq ⊢
    exact hEq.symm
  | some inv =>
    have hAtomsInv : ∀ n, 1 ≤ n → n ≤ inv.aig.A →
        (stepRelAtomLits gold impl stK.curG stK.curI n >>> 1).toNat <
          emb.aig.A + 1 + emb.aig.nodes.size := by
      intro n h1 h2; rw [inv.atoms_ok] at h2
      exact stepRelAtomLits_lt gold impl stK.curG stK.curI (emb.aig.A + 1 + emb.aig.nodes.size)
        (fun i => by rw [hAE, hSzE]; exact Nat.lt_of_lt_of_le (hCGK i) (by omega))
        (fun i => by rw [hAE, hSzE]; exact Nat.lt_of_lt_of_le (hCIK i) (by omega)) n h1 h2
    have hBInv : 2 * (emb.aig.A + 1 + emb.aig.nodes.size + inv.aig.nodes.size) < 4294967296 := by
      have h1 : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
          (caG.aig.nodes.size + caI.aig.nodes.size + 2) + invN ≤
          (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
            k * (4 * gold.nOut + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      dsimp only [invN, invNodeCount, A] at hSzK h1 hBound ⊢
      rw [hAE, hSzE, hAK]; omega
    let resInv := appendSubAig emb.aig inv.aig (stepRelAtomLits gold impl stK.curG stK.curI)
    have hWfInv : resInv.1.Wf := appendSubAig_wf hWfE inv.wf hAtomsInv hBInv
    have hAInv : resInv.1.A = emb.aig.A := appendSubAig_A _ _ _
    have hSzInv : resInv.1.nodes.size = emb.aig.nodes.size + inv.aig.nodes.size :=
      appendSubAig_size _ _ _
    have hExtEInv : emb.aig ≤ resInv.1 := appendSubAig_extends _ _ _
    have hGdInv : (emb.guardLit >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
      rw [hAInv, hSzInv]
      exact Nat.lt_of_lt_of_le hGdE (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    have hRelLt : (resInv.2 inv.relLit >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size :=
      appendSubAig_remap_lt hAtomsInv hBInv inv.relLit_wf
    have hOneLt : ((1 : UInt32) >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
      rw [show ((1 : UInt32) >>> 1).toNat = 0 from by decide]; omega
    let stepPairs : List (UInt32 × UInt32) := outPairs ++ [(resInv.2 inv.relLit, (1 : UInt32))]
    have hRawWf : ∀ p ∈ stepPairs,
        (p.1 >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size ∧
        (p.2 >>> 1).toNat < resInv.1.A + 1 + resInv.1.nodes.size := by
      intro p hp
      rcases List.mem_append.mp hp with hpO | hpI
      · rcases List.mem_map.mp hpO with ⟨j, _, rfl⟩
        rw [hAInv, hSzInv]
        exact ⟨Nat.lt_of_lt_of_le (hOGE j) (Nat.add_le_add_left (Nat.le_add_right _ _) _),
               Nat.lt_of_lt_of_le (hOIE j) (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      · simp only [List.mem_singleton] at hpI; subst hpI; exact ⟨hRelLt, hOneLt⟩
    have hBoundP : 2 * (resInv.1.A + 1 + resInv.1.nodes.size + 2 * stepPairs.length) <
        4294967296 := by
      have hLen : stepPairs.length = gold.nOut + 1 := by
        simp [stepPairs, outPairs]
      have h1 : k * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN + 4 * gold.nOut + 1) +
          (caG.aig.nodes.size + caI.aig.nodes.size + 2) + invN + 2 * (gold.nOut + 1) ≤
          (k + 1) * (caG.aig.nodes.size + caI.aig.nodes.size + 2 + invN) +
            k * (4 * gold.nOut + 1) + 2 * (gold.nOut + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      dsimp only [invN, invNodeCount, A] at hSzK h1 hBound ⊢
      rw [hLen, hAInv, hSzInv, hAE, hSzE, hAK]; omega
    have hPgp := pushGuardedPairs_spec hWfInv ρ hGdInv hRawWf hBoundP
    have hGdInvTrue : resInv.1.evalLit ρ emb.guardLit = true := by
      rw [Aig.evalLit_extend_node hExtEInv hGdE]; exact hGdEmbTrue
    refine ⟨?_, fun inv' hSome => ?_⟩
    · funext j
      have hMem : (emb.outG j, emb.outI j) ∈ stepPairs :=
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      rcases hPgp.1 _ hMem with ⟨q, hqM, hq1, hq2⟩
      have hEq := hm ρ q hqM
      dsimp only [unrollKStepBuild] at hEq
      rw [hq1, hq2, hGdInvTrue, Bool.true_and, Bool.true_and,
          Aig.evalLit_extend_node hExtEInv (hOGE j),
          Aig.evalLit_extend_node hExtEInv (hOIE j),
          (hEvGE hLoopTrue hAssK.1).2 j, (hEvIE hLoopTrue hAssK.2).2 j] at hEq
      simp only [trG, trI, padInputs, Nat.lt_succ_self, ↓reduceDIte, runTrace] at hEq ⊢
      exact hEq.symm
    · simp only [Option.some.injEq] at hSome
      subst hSome
      have hMem : (resInv.2 inv.relLit, (1 : UInt32)) ∈ stepPairs :=
        List.mem_append.mpr (Or.inr List.mem_cons_self)
      rcases hPgp.1 _ hMem with ⟨q, hqM, hq1, hq2⟩
      have hEq := hm ρ q hqM
      dsimp only [unrollKStepBuild] at hEq
      rw [hq1, hq2, hGdInvTrue, Bool.true_and, Bool.true_and, Aig.evalLit_one] at hEq
      have hAp := appendSubAig_evalLit hWfE inv.wf ρ hAtomsInv hBInv inv.relLit_wf
      dsimp only at hAp
      have hCongr : inv.aig.evalLit (fun n =>
          if 1 ≤ n ∧ n ≤ inv.aig.A then
            emb.aig.evalLit ρ (stepRelAtomLits gold impl stK.curG stK.curI n)
          else false) inv.relLit =
          inv.aig.evalLit (pairRegEnv (stateAt gold sG trG k) (stateAt impl sI trI k))
            inv.relLit := by
        apply evalLit_congr_atoms
        intro n h1 h2
        simp only [h1, h2, and_self, ↓reduceIte]
        rw [inv.atoms_ok] at h2
        exact eval_stepRelAtomLits ρ stK.curG stK.curI _ _
          (fun i => by rw [Aig.evalLit_extend_node hExtE (hCGK i)]; exact (hEvStK hLoopTrue).1 i)
          (fun i => by rw [Aig.evalLit_extend_node hExtE (hCIK i)]; exact (hEvStK hLoopTrue).2 i)
          n h1 h2
      change resInv.1.evalLit ρ (resInv.2 inv.relLit) = true at hEq
      rw [hAp, hCongr, inv.rel_ok] at hEq
      exact hEq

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
    intro b c d h; cases b <;> simp_all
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
  have hAG : ∀ t, gold.assume (tr t) (stateAt gold cex.sG0 tr t) := by
    intro t
    by_cases ht : t < k
    · rw [hPre t ht, (hStPre t (Nat.le_of_lt ht)).1]
      exact cex.assumeG ⟨t, ht⟩
    · have hSpec := Classical.choose_spec
        (hExt (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).1
              (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).2)
      have hPair := congrArg Prod.fst (extStatePair_eq hExt cex.sG0 cex.sI0 cex.inps t)
      dsimp only at hPair
      have hTr : tr t = Classical.choose
          (hExt (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).1
                (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).2) := by
        simp [tr, extTrace, ht]
      rw [hTr, ← hPair]
      exact hSpec.1
  have hAI : ∀ t, impl.assume (trI t) (stateAt impl cex.sI0 trI t) := by
    intro t
    by_cases ht : t < k
    · have hTrI : trI t = Bits.cast hIn.symm (padInputs cex.inps t) := by
        simp [trI, hPre t ht]
      rw [hTrI, (hStPre t (Nat.le_of_lt ht)).2]
      exact cex.assumeI ⟨t, ht⟩
    · have hSpec := Classical.choose_spec
        (hExt (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).1
              (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).2)
      have hPair := congrArg Prod.snd (extStatePair_eq hExt cex.sG0 cex.sI0 cex.inps t)
      dsimp only at hPair
      have hTr : tr t = Classical.choose
          (hExt (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).1
                (extStatePair hExt cex.sG0 cex.sI0 cex.inps t).2) := by
        simp [tr, extTrace, ht]
      have hTrI : trI t = Bits.cast hIn.symm (tr t) := rfl
      rw [hTrI, hTr, ← hPair]
      exact hSpec.2
  have hEq := hTeq cex.sG0 cex.sI0 cex.initG cex.initI cex.initRel_ok tr hAG hAI cex.divStep.val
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
