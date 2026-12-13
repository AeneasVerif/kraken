/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Model

/-!
# 1-Step Miter Induction, Compare-Point Sharding & AIG Miter Bridge (`Cec.Seq.StepMiter`)

Pure-Lean theorems reducing infinite-trace sequential equivalence to a 1-step combinational
miter:
- `StepMiterHolds`, `simStep_implies_traceEquiv`, `stepMiter_implies_traceEquiv`:
  1-step equivalence preserving `RegCorr` and inductive invariant `Inv` implies
  cycle-for-cycle `TraceEquiv` on all infinite input traces.
- `shard_equiv_of_all_outputs`, `shard_equiv_of_chunks`, `shard_equiv_of_eval_agree`:
  compare-point sharding lemmas composing per-shard `MiterEquiv` proofs into full
  `MiterEquiv`.
- `AigStepMiter`, `aig_stepMiter_sound`, `aig_stepMiter_implies_traceEquiv`:
  bridge from `Cec.Ref.MiterEquiv` (proved by the verified combinational CEC kernel) to
  `stepMiter_implies_traceEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref

@[expose] public section

/-! ## 1. 1-Step Combinational Miter & Trace-Equivalence Induction -/

/-- 1-step combinational miter condition between `gold` and `impl` relative to state
relation `R` and inductive state invariant `Inv`: for every assumed input and related
state pair, outputs match and next-states preserve both `R` and `Inv`. -/
def StepMiterHolds (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (R Inv : Bits gold.nReg → Bits impl.nReg → Prop) : Prop :=
  ∀ (inp : Bits gold.nIn) (sG : Bits gold.nReg) (sI : Bits impl.nReg),
    let inpI := Bits.cast hIn.symm inp
    gold.assume inp sG →
    impl.assume inpI sI →
    R sG sI →
    Inv sG sI →
    Bits.cast hOut (impl.outFn inpI sI) = gold.outFn inp sG ∧
    R (gold.nextState inp sG) (impl.nextState inpI sI) ∧
    Inv (gold.nextState inp sG) (impl.nextState inpI sI)

/-- Inductive state preservation along any valid trace when `StepMiterHolds` holds. -/
theorem simStep_state_inv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {R Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (hstep : StepMiterHolds gold impl hIn hOut R Inv)
    {sG0 : Bits gold.nReg} {sI0 : Bits impl.nReg}
    (hR0 : R sG0 sI0) (hInv0 : Inv sG0 sI0)
    (tr : Nat → Bits gold.nIn)
    (hAssG : ∀ t, gold.assume (tr t) (stateAt gold sG0 tr t))
    (hAssI : ∀ t, impl.assume (Bits.cast hIn.symm (tr t))
      (stateAt impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t)) :
    ∀ t : Nat,
      R (stateAt gold sG0 tr t) (stateAt impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t) ∧
      Inv (stateAt gold sG0 tr t) (stateAt impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t) := by
  intro t
  induction t with
  | zero => exact ⟨hR0, hInv0⟩
  | succ k ih =>
    have hk := hstep (tr k) (stateAt gold sG0 tr k)
      (stateAt impl sI0 (fun j => Bits.cast hIn.symm (tr j)) k)
      (hAssG k) (hAssI k) ih.1 ih.2
    exact ⟨hk.2.1, hk.2.2⟩

/-- General 1-step simulation theorem: `StepMiterHolds` implies `TraceEquiv` for
`R ∧ Inv` across all infinite input traces. -/
theorem simStep_implies_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {R Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    (hstep : StepMiterHolds gold impl hIn hOut R Inv) :
    TraceEquiv gold impl hIn hOut (fun sG sI => R sG sI ∧ Inv sG sI) := by
  intro sG0 sI0 _ _ hRI0 tr trI hAssG hAssI t
  have hst := simStep_state_inv hstep hRI0.1 hRI0.2 tr hAssG hAssI t
  have hk := hstep (tr t) (stateAt gold sG0 tr t)
    (stateAt impl sI0 trI t)
    (hAssG t) (hAssI t) hst.1 hst.2
  simpa [runTrace] using hk.1

/-- Leaf 1-step equivalence theorem specialized to a `RegCorr` register correspondence
and optional inductive invariant `Inv`. -/
theorem stepMiter_implies_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (rc : RegCorr gold.nReg impl.nReg)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop := fun _ _ => True)
    (hstep : StepMiterHolds gold impl hIn hOut rc.Rel Inv) :
    TraceEquiv gold impl hIn hOut (fun sG sI => rc.Rel sG sI ∧ Inv sG sI) :=
  simStep_implies_traceEquiv hstep

/-- Direct equality form of `stepMiter_implies_traceEquiv` when `gold` and `impl`
have definitionally equal `nIn` and `nOut`. -/
theorem stepMiter_implies_traceEquiv_eq {gold impl : SeqCircuit}
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (rc : RegCorr gold.nReg impl.nReg)
    (hstep : StepMiterHolds gold impl hIn hOut rc.Rel (fun _ _ => True))
    {sG0 : Bits gold.nReg} {sI0 : Bits impl.nReg}
    (hInitG : gold.initOk sG0) (hInitI : impl.initOk sI0)
    (hR0 : rc.Rel sG0 sI0)
    (tr : Nat → Bits gold.nIn)
    (hAssG : ∀ t, gold.assume (tr t) (stateAt gold sG0 tr t))
    (hAssI : ∀ t, impl.assume (Bits.cast hIn.symm (tr t))
      (stateAt impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t))
    (t : Nat) :
    Bits.cast hOut (runTrace impl sI0 (fun k => Bits.cast hIn.symm (tr k)) t).2 =
      (runTrace gold sG0 tr t).2 :=
  stepMiter_implies_traceEquiv rc (fun _ _ => True) hstep sG0 sI0 hInitG hInitI
    ⟨hR0, trivial⟩ tr hAssG hAssI t

/-! ## 2. Compare-Point Sharding Lemmas -/

/-- `MiterEquiv` distributes over list append of compare-point pairs. -/
theorem miterEquiv_append (g : Aig) (o1 o2 : List (UInt32 × UInt32)) :
    MiterEquiv ⟨g, o1 ++ o2⟩ ↔ MiterEquiv ⟨g, o1⟩ ∧ MiterEquiv ⟨g, o2⟩ := by
  constructor
  · intro h
    refine ⟨fun ρ p hp => h ρ p (List.mem_append.mpr (Or.inl hp)),
            fun ρ p hp => h ρ p (List.mem_append.mpr (Or.inr hp))⟩
  · rintro ⟨h1, h2⟩ ρ p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h1 ρ p hp1
    · exact h2 ρ p hp2

/-- `MiterEquiv` distributes over `List.cons`. -/
theorem miterEquiv_cons (g : Aig) (p : UInt32 × UInt32) (os : List (UInt32 × UInt32)) :
    MiterEquiv ⟨g, p :: os⟩ ↔
      (∀ ρ : Nat → Bool, g.evalLit ρ p.1 = g.evalLit ρ p.2) ∧ MiterEquiv ⟨g, os⟩ := by
  constructor
  · intro h
    refine ⟨fun ρ => h ρ p (List.mem_cons_self),
            fun ρ q hq => h ρ q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hos⟩ ρ q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hp ρ
    · exact hos ρ q hmem

/-- Compare-point sharding lemma: if a list of shards shares `m.orig`, covers every
compare point in `m.outs`, and each shard satisfies `MiterEquiv`, then `MiterEquiv m`
holds. -/
theorem shard_equiv_of_all_outputs (m : CecMiter) (shards : List CecMiter)
    (hsame : ∀ s ∈ shards, s.orig = m.orig)
    (hcov : ∀ p ∈ m.outs, ∃ s ∈ shards, p ∈ s.outs)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    MiterEquiv m := by
  intro ρ p hp
  rcases hcov p hp with ⟨s, hs, hps⟩
  have heq := hshards s hs ρ p hps
  rw [hsame s hs] at heq
  exact heq

/-- Sharding lemma specialized to chunks of output pairs over a common AIG `g`. -/
theorem shard_equiv_of_chunks (g : Aig) (outs : List (UInt32 × UInt32))
    (chunks : List (List (UInt32 × UInt32)))
    (hcov : ∀ p ∈ outs, ∃ c ∈ chunks, p ∈ c)
    (hshards : ∀ c ∈ chunks, MiterEquiv ⟨g, c⟩) :
    MiterEquiv ⟨g, outs⟩ := by
  refine shard_equiv_of_all_outputs ⟨g, outs⟩ (chunks.map fun c => ⟨g, c⟩) ?_ ?_ ?_
  · intro s hs
    rcases List.mem_map.mp hs with ⟨c, _, rfl⟩
    rfl
  · intro p hp
    rcases hcov p hp with ⟨c, hc, hpc⟩
    exact ⟨⟨g, c⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, hpc⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
    exact hshards c hc

/-- General sharding lemma allowing per-shard AIGs (e.g. cone-trimmed sub-miters)
whose output literals agree semantically with `m.orig`. -/
theorem shard_equiv_of_eval_agree (m : CecMiter) (shards : List CecMiter)
    (hcov : ∀ p ∈ m.outs, ∃ s ∈ shards, p ∈ s.outs ∧
      ∀ ρ : Nat → Bool, s.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.1 ∧
                        s.orig.evalLit ρ p.2 = m.orig.evalLit ρ p.2)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    MiterEquiv m := by
  intro ρ p hp
  rcases hcov p hp with ⟨s, hs, hps, hagree⟩
  have heq := hshards s hs ρ p hps
  have hag := hagree ρ
  rw [← hag.1, ← hag.2]
  exact heq

/-! ## 3. AIG Step-Miter Bridge (`MiterEquiv → StepMiterHolds → TraceEquiv`) -/

/-- Witness that a miter `m` checks `guardLit → (lhs = rhs)`, either directly as an
unconditional compare point `(lhs, rhs) ∈ m.outs` or via two AND gates `(guardLit, lhs)`
and `(guardLit, rhs)` whose outputs form a compare point in `m.outs`. -/
inductive MiterChecksPair (m : CecMiter) (guardLit lhs rhs : UInt32) : Prop where
  | refl (h : lhs = rhs)
  | direct (h : (lhs, rhs) ∈ m.outs)
  | direct_sym (h : (rhs, lhs) ∈ m.outs)
  | guarded (iL iR : Nat) (litL litR : UInt32)
      (hiL : iL < m.orig.nodes.size) (hiR : iR < m.orig.nodes.size)
      (hL : m.orig.nodes[iL] = (guardLit, lhs))
      (hR : m.orig.nodes[iR] = (guardLit, rhs))
      (hLitL : (litL >>> 1).toNat = m.orig.A + 1 + iL ∧ (litL &&& 1) = 0)
      (hLitR : (litR >>> 1).toNat = m.orig.A + 1 + iR ∧ (litR &&& 1) = 0)
      (hmem : (litL, litR) ∈ m.outs)

private theorem evalLit_of_gate_conj {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool)
    {i : Nat} {lit a b : UInt32} (hi : i < g.nodes.size)
    (hg : g.nodes[i] = (a, b))
    (hlit : (lit >>> 1).toNat = g.A + 1 + i ∧ (lit &&& 1) = 0) :
    g.evalLit ρ lit = (g.evalLit ρ a && g.evalLit ρ b) := by
  unfold Aig.evalLit
  rw [hlit.1, hlit.2]
  have hgate := Aig.evalNode_gate hwf ρ hi
  rw [hg] at hgate
  simp [hgate]
  rfl

/-- Soundness of `MiterChecksPair`: if `MiterEquiv m` and `m.orig.Wf`, then under any
atom assignment `ρ` satisfying `guardLit`, `lhs` and `rhs` evaluate identically. -/
theorem miterChecksPair_sound {m : CecMiter} (hwf : m.orig.Wf) (hm : MiterEquiv m)
    {guardLit lhs rhs : UInt32} (hchk : MiterChecksPair m guardLit lhs rhs)
    {ρ : Nat → Bool} (hguard : m.orig.evalLit ρ guardLit = true) :
    m.orig.evalLit ρ lhs = m.orig.evalLit ρ rhs := by
  cases hchk with
  | refl h => subst h; rfl
  | direct hmem => exact hm ρ (lhs, rhs) hmem
  | direct_sym hmem => exact (hm ρ (rhs, lhs) hmem).symm
  | guarded iL iR litL litR hiL hiR hL hR hLitL hLitR hmem =>
    have heq := hm ρ (litL, litR) hmem
    rw [evalLit_of_gate_conj hwf ρ hiL hL hLitL,
        evalLit_of_gate_conj hwf ρ hiR hR hLitR, hguard] at heq
    simpa using heq

/-- Specification linking a 1-step combinational AIG miter `m : CecMiter` (as verified by
the CEC kernel via `MiterEquiv m`) to two sequential circuits `gold` and `impl` under
register correspondence `rc` and invariant `Inv`. -/
structure AigStepMiter (gold impl : SeqCircuit)
    (hIn : impl.nIn = gold.nIn) (hOut : impl.nOut = gold.nOut)
    (rc : RegCorr gold.nReg impl.nReg)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop)
    (m : CecMiter) : Type where
  origWf : m.orig.Wf
  guardLit : UInt32
  goldOutLits : Fin gold.nOut → UInt32
  implOutLits : Fin impl.nOut → UInt32
  goldNextLits : Fin gold.nReg → UInt32
  implNextLits : Fin impl.nReg → UInt32
  invNextLit : UInt32
  encodeEnv : Bits gold.nIn → Bits gold.nReg → Bits impl.nReg → Nat → Bool
  guard_ok : ∀ inp sG sI,
    gold.assume inp sG → impl.assume (Bits.cast hIn.symm inp) sI →
    rc.Rel sG sI → Inv sG sI →
    m.orig.evalLit (encodeEnv inp sG sI) guardLit = true
  goldOut_ok : ∀ inp sG sI j,
    gold.assume inp sG → impl.assume (Bits.cast hIn.symm inp) sI →
    rc.Rel sG sI → Inv sG sI →
    m.orig.evalLit (encodeEnv inp sG sI) (goldOutLits j) = gold.outFn inp sG j
  implOut_ok : ∀ inp sG sI j,
    gold.assume inp sG → impl.assume (Bits.cast hIn.symm inp) sI →
    rc.Rel sG sI → Inv sG sI →
    m.orig.evalLit (encodeEnv inp sG sI) (implOutLits j) =
      impl.outFn (Bits.cast hIn.symm inp) sI j
  goldNext_ok : ∀ inp sG sI i,
    gold.assume inp sG → impl.assume (Bits.cast hIn.symm inp) sI →
    rc.Rel sG sI → Inv sG sI →
    m.orig.evalLit (encodeEnv inp sG sI) (goldNextLits i) = gold.nextState inp sG i
  implNext_ok : ∀ inp sG sI i,
    gold.assume inp sG → impl.assume (Bits.cast hIn.symm inp) sI →
    rc.Rel sG sI → Inv sG sI →
    m.orig.evalLit (encodeEnv inp sG sI) (implNextLits i) =
      impl.nextState (Bits.cast hIn.symm inp) sI i
  invNext_ok : ∀ inp sG sI,
    gold.assume inp sG → impl.assume (Bits.cast hIn.symm inp) sI →
    rc.Rel sG sI → Inv sG sI →
    m.orig.evalLit (encodeEnv inp sG sI) invNextLit = true →
    Inv (gold.nextState inp sG) (impl.nextState (Bits.cast hIn.symm inp) sI) ∧
    rc.stateInv (gold.nextState inp sG) (impl.nextState (Bits.cast hIn.symm inp) sI)
  out_pairs : ∀ j : Fin gold.nOut,
    MiterChecksPair m guardLit (goldOutLits j) (implOutLits (j.cast hOut.symm))
  reg_pairs : ∀ i : Fin impl.nReg,
    match rc.bitMap i with
    | .goldBit idx inv =>
      MiterChecksPair m guardLit
        (if inv then goldNextLits idx ^^^ 1 else goldNextLits idx) (implNextLits i)
    | .constVal val =>
      MiterChecksPair m guardLit (if val then 1 else 0) (implNextLits i)
    | .free => True
  inv_pair : MiterChecksPair m guardLit invNextLit 1

/-- Any combinational `MiterEquiv m` satisfying `AigStepMiter` discharges
`StepMiterHolds gold impl`. -/
theorem aig_stepMiter_sound {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {rc : RegCorr gold.nReg impl.nReg}
    {Inv : Bits gold.nReg → Bits impl.nReg → Prop}
    {m : CecMiter}
    (haig : AigStepMiter gold impl hIn hOut rc Inv m)
    (hm : MiterEquiv m) :
    StepMiterHolds gold impl hIn hOut rc.Rel Inv := by
  intro inp sG sI inpI hAG hAI hR hInv
  have hguard := haig.guard_ok inp sG sI hAG hAI hR hInv
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · funext j
    have heq := miterChecksPair_sound haig.origWf hm (haig.out_pairs j) hguard
    rw [haig.goldOut_ok inp sG sI j hAG hAI hR hInv,
        haig.implOut_ok inp sG sI _ hAG hAI hR hInv] at heq
    simpa [Bits.cast, inpI] using heq.symm
  · intro i
    have hreg := haig.reg_pairs i
    cases hbm : rc.bitMap i with
    | free => trivial
    | constVal val =>
      rw [hbm] at hreg
      have heq := miterChecksPair_sound haig.origWf hm hreg hguard
      rw [haig.implNext_ok inp sG sI i hAG hAI hR hInv] at heq
      cases val <;> simp at heq <;> simpa [inpI] using heq.symm
    | goldBit idx inv =>
      rw [hbm] at hreg
      have heq := miterChecksPair_sound haig.origWf hm hreg hguard
      rw [haig.implNext_ok inp sG sI i hAG hAI hR hInv] at heq
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_false] at heq ⊢
        rw [haig.goldNext_ok inp sG sI idx hAG hAI hR hInv] at heq
        exact heq.symm
      · simp only [↓reduceIte, Aig.evalLit_xor_one, Bool.bne_true] at heq ⊢
        rw [haig.goldNext_ok inp sG sI idx hAG hAI hR hInv] at heq
        cases hgn : gold.nextState inp sG idx <;> simp [inpI, hgn] at heq ⊢ <;> exact heq
  · have heq := miterChecksPair_sound haig.origWf hm haig.inv_pair hguard
    rw [Aig.evalLit_one] at heq
    exact (haig.invNext_ok inp sG sI hAG hAI hR hInv heq).2
  · have heq := miterChecksPair_sound haig.origWf hm haig.inv_pair hguard
    rw [Aig.evalLit_one] at heq
    exact (haig.invNext_ok inp sG sI hAG hAI hR hInv heq).1

/-- End-to-end AIG bridge: `MiterEquiv m` (as returned by `cec_check_bytes` /
`cecCheckWith_accept_sound`) implies full cycle-for-cycle `TraceEquiv`. -/
theorem aig_stepMiter_implies_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    (rc : RegCorr gold.nReg impl.nReg)
    (Inv : Bits gold.nReg → Bits impl.nReg → Prop)
    {m : CecMiter}
    (haig : AigStepMiter gold impl hIn hOut rc Inv m)
    (hm : MiterEquiv m) :
    TraceEquiv gold impl hIn hOut (fun sG sI => rc.Rel sG sI ∧ Inv sG sI) :=
  stepMiter_implies_traceEquiv rc Inv (aig_stepMiter_sound haig hm)

end

end LeanQbe.T.Examples.Cec.Seq
