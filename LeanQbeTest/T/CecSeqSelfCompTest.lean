/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.Compose
import LeanQbe.T.Examples.Cec.Seq.SelfComp
import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests & Axiom Audits for Self-Composition Noninterference (`Cec.Seq.SelfComp`)

Exercises all core theorems on general-purpose sequential hardware circuits:
1. Constant-time masked filter (`maskedFilter`) with operating-mode constraint `pubAssume`,
   proven `TraceNonInterference` via `selfCompMiter_implies_traceNonInterference` + multi-cycle
   secret-diverging trace witness.
2. Mode-isolated pipeline (`isolatedPipe`) with inductive invariant `Inv` checked jointly as an
   extra compare point, proven `TraceNonInterferenceWithInv` via `selfCompMiter_with_invariant`.
3. Leaky branch/state-update circuit (`leakyBranch`) rejected by a concrete counterexample via
   `selfCompMiter_cex_implies_leak` and `selfCompMiter_cex_to_leak`.
4. Acyclic 2-submodule + glue `HierSystem` proven `TraceNonInterferenceWithInv` compositionally
   via `nonInterference_compose`.
5. Kernel `#print axioms` checks (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecSeqSelfCompTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

section

private theorem fin1_eq (j : Fin 1) : j = 0 := by
  rcases j with ⟨_ | _, hj⟩
  · rfl
  · omega

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ## 1. Constant-Time Masked Filter (`selfCompMiter_implies_traceNonInterference`) -/

/-- Constant-time masked filter:
- Inputs (`3`): `0 = pub_in`, `1 = sec_in`, `2 = mask_disable`.
- Registers (`2`): `0 = pub_acc` (public), `1 = sec_shadow` (secret).
- Outputs (`1`): `0 = obs_out` (observable).
When `mask_disable = false` (`pubAssume`), both `pub_acc'` and `obs_out` are independent
of `sec_in` and `sec_shadow`, while `sec_shadow` evolves freely on secret inputs. -/
abbrev maskedFilter : SeqCircuit where
  nIn := 3
  nOut := 1
  nReg := 2
  nextState := fun inp st => fun i =>
    if i.val = 0 then (st 0 && inp 0) || (inp 2 && inp 1)
    else (st 1 ^^ inp 1)
  outFn := fun inp st => fun _ =>
    (st 0 || inp 0) && !(inp 2 && st 1)

/-- Security partition for `maskedFilter`: `pub_in` and `mask_disable` are public inputs,
`pub_acc` is public state, `obs_out` is observable, and `mask_disable = false` is assumed. -/
abbrev maskedFilterPart : SecPartition maskedFilter where
  pubPI := fun i => i.val != 1
  obsPO := fun _ => true
  pubReg := fun i => i.val == 0
  pubAssume := fun inp _ => inp 2 = false

/-- AIG for `maskedFilter`: atoms `1=pub_in`, `2=sec_in`, `3=mask_disable`, `4=pub_acc`,
`5=sec_shadow` (`A = 5`). -/
abbrev maskedFilterAig : Aig where
  A := 5
  nodes := #[
    -- 0 (node 6, lit 12): pub_acc && pub_in
    (8, 2),
    -- 1 (node 7, lit 14): mask_disable && sec_in
    (6, 4),
    -- 2 (node 8, lit 16): !(pub_acc && pub_in) && !(mask_disable && sec_in) -> lit 17 is next[0]
    (13, 15),
    -- 3 (node 9, lit 18): sec_shadow && !sec_in
    (10, 5),
    -- 4 (node 10, lit 20): !sec_shadow && sec_in
    (11, 4),
    -- 5 (node 11, lit 22): !(sec_shadow && !sec_in) && !(!sec_shadow && sec_in) -> lit 23 is xor
    (19, 21),
    -- 6 (node 12, lit 24): !pub_acc && !pub_in -> lit 25 is (pub_acc || pub_in)
    (9, 3),
    -- 7 (node 13, lit 26): mask_disable && sec_shadow
    (6, 10),
    -- 8 (node 14, lit 28): (pub_acc || pub_in) && !(mask_disable && sec_shadow) -> out[0]
    (25, 27)
  ]

theorem maskedFilterAig_wf : maskedFilterAig.Wf := by
  intro i hi
  change i < 9 at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide +revert
  | _ + 9 => omega

private theorem maskedFilter_atoms (ρ : Nat → Bool) :
    maskedFilterAig.evalNode ρ 1 = ρ 1 ∧
    maskedFilterAig.evalNode ρ 2 = ρ 2 ∧
    maskedFilterAig.evalNode ρ 3 = ρ 3 ∧
    maskedFilterAig.evalNode ρ 4 = ρ 4 ∧
    maskedFilterAig.evalNode ρ 5 = ρ 5 := by
  refine ⟨Aig.evalNode_atom _ _ (by omega) (by decide),
          Aig.evalNode_atom _ _ (by omega) (by decide),
          Aig.evalNode_atom _ _ (by omega) (by decide),
          Aig.evalNode_atom _ _ (by omega) (by decide),
          Aig.evalNode_atom _ _ (by omega) (by decide)⟩

private theorem maskedFilter_eval_17 (ρ : Nat → Bool) :
    maskedFilterAig.evalLit ρ 17 = ((ρ 4 && ρ 1) || (ρ 3 && ρ 2)) := by
  rcases maskedFilter_atoms ρ with ⟨ha1, ha2, ha3, ha4, _⟩
  have hg6 : maskedFilterAig.evalNode ρ 6 =
      (maskedFilterAig.evalLit ρ 8 && maskedFilterAig.evalLit ρ 2) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 0) (by decide)
  have hg7 : maskedFilterAig.evalNode ρ 7 =
      (maskedFilterAig.evalLit ρ 6 && maskedFilterAig.evalLit ρ 4) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 1) (by decide)
  have hg8 : maskedFilterAig.evalNode ρ 8 =
      (maskedFilterAig.evalLit ρ 13 && maskedFilterAig.evalLit ρ 15) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 2) (by decide)
  cases h1 : ρ 1 <;> cases h2 : ρ 2 <;> cases h3 : ρ 3 <;> cases h4 : ρ 4 <;>
    simp [Aig.evalLit, ha1, ha2, ha3, ha4, hg6, hg7, hg8, h1, h2, h3, h4]

private theorem maskedFilter_eval_23 (ρ : Nat → Bool) :
    maskedFilterAig.evalLit ρ 23 = (ρ 5 ^^ ρ 2) := by
  rcases maskedFilter_atoms ρ with ⟨_, ha2, _, _, ha5⟩
  have hg9 : maskedFilterAig.evalNode ρ 9 =
      (maskedFilterAig.evalLit ρ 10 && maskedFilterAig.evalLit ρ 5) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 3) (by decide)
  have hg10 : maskedFilterAig.evalNode ρ 10 =
      (maskedFilterAig.evalLit ρ 11 && maskedFilterAig.evalLit ρ 4) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 4) (by decide)
  have hg11 : maskedFilterAig.evalNode ρ 11 =
      (maskedFilterAig.evalLit ρ 19 && maskedFilterAig.evalLit ρ 21) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 5) (by decide)
  cases h2 : ρ 2 <;> cases h5 : ρ 5 <;>
    simp [Aig.evalLit, ha2, ha5, hg9, hg10, hg11, h2, h5]

private theorem maskedFilter_eval_28 (ρ : Nat → Bool) :
    maskedFilterAig.evalLit ρ 28 = ((ρ 4 || ρ 1) && !(ρ 3 && ρ 5)) := by
  rcases maskedFilter_atoms ρ with ⟨ha1, _, ha3, ha4, ha5⟩
  have hg12 : maskedFilterAig.evalNode ρ 12 =
      (maskedFilterAig.evalLit ρ 9 && maskedFilterAig.evalLit ρ 3) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 6) (by decide)
  have hg13 : maskedFilterAig.evalNode ρ 13 =
      (maskedFilterAig.evalLit ρ 6 && maskedFilterAig.evalLit ρ 10) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 7) (by decide)
  have hg14 : maskedFilterAig.evalNode ρ 14 =
      (maskedFilterAig.evalLit ρ 25 && maskedFilterAig.evalLit ρ 27) :=
    Aig.evalNode_gate maskedFilterAig_wf ρ (i := 8) (by decide)
  cases h1 : ρ 1 <;> cases h3 : ρ 3 <;> cases h4 : ρ 4 <;> cases h5 : ρ 5 <;>
    simp [Aig.evalLit, ha1, ha3, ha4, ha5, hg12, hg13, hg14, h1, h3, h4, h5]

private theorem maskedFilter_eval_7 (ρ : Nat → Bool) :
    maskedFilterAig.evalLit ρ 7 = !(ρ 3) := by
  rcases maskedFilter_atoms ρ with ⟨_, _, ha3, _, _⟩
  simp [Aig.evalLit, ha3]

/-- Verified single-copy `SeqAig` bridge for `maskedFilter`. -/
def maskedFilterSeqAig : SeqAig maskedFilter maskedFilterPart where
  aig := maskedFilterAig
  wf := maskedFilterAig_wf
  atoms_ok := rfl
  outLits := fun _ => 28
  nextLits := fun i => if i.val = 0 then 17 else 23
  assumeLit := 1
  pubAssumeLit := 7
  outLits_wf := fun _ => by decide
  nextLits_wf := fun i => by rcases fin2_cases i with rfl | rfl <;> decide
  assumeLit_wf := by decide
  pubAssumeLit_wf := by decide
  out_ok := fun inp st j _ _ => by
    have hj : j = 0 := fin1_eq j; subst hj
    rw [maskedFilter_eval_28]; rfl
  next_ok := fun inp st i _ _ => by
    rcases fin2_cases i with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte]; rw [maskedFilter_eval_17]; rfl
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]; rw [maskedFilter_eval_23]; rfl
  assume_ok := fun inp st => by rw [Aig.evalLit_one]; exact ⟨fun _ => trivial, fun _ => rfl⟩
  pubAssume_ok := fun inp st => by
    rw [maskedFilter_eval_7]; simp [seqEnv]

private theorem maskedFilter_selfComp_wf :
    (selfCompMiter maskedFilterSeqAig).orig.Wf :=
  selfCompMiter_wf maskedFilterSeqAig (by decide)

private theorem maskedFilter_step :
    SelfCompStepHolds maskedFilter maskedFilterPart (fun _ _ => True) := by
  intro inp0 inp1 s0 s1 hPI hReg _ _ hP0 hP1 _
  have hi0 : inp0 0 = inp1 0 := hPI 0 rfl
  have hs0 : s0 0 = s1 0 := hReg 0 rfl
  have hm0 : inp0 2 = false := hP0
  have hm1 : inp1 2 = false := hP1
  refine ⟨?_, ?_, trivial⟩
  · intro j _; have hj : j = 0 := fin1_eq j; subst hj
    simp [hi0, hs0, hm0, hm1]
  · intro i hi
    rcases fin2_cases i with rfl | rfl
    · simp [hi0, hs0, hm0, hm1]
    · simp at hi

private theorem maskedFilter_miter_equiv :
    MiterEquiv (selfCompMiter maskedFilterSeqAig) :=
  selfCompMiter_complete maskedFilterSeqAig (by decide) maskedFilter_step

/-- Core Theorem 1 applied to `maskedFilter`: unbounded `TraceNonInterference` proved from a
single 2-valued `MiterEquiv` accept on `selfCompMiter`. -/
theorem maskedFilter_traceNonInterference :
    TraceNonInterference maskedFilter maskedFilterPart :=
  selfCompMiter_implies_traceNonInterference maskedFilterSeqAig (by decide)
    maskedFilter_miter_equiv

/-- Non-vacuity witness: two concrete 4-cycle runs where secret inputs diverge while public
inputs (with `mask_disable = false`) agree, verifying `obs_out` matches and `sec_shadow`
genuinely diverges. -/
theorem maskedFilter_nonvacuous_trace :
    let s0A : Bits 2 := fun _ => false
    let s0B : Bits 2 := fun _ => false
    let inA : Nat → Bits 3 := fun t i =>
      if i.val = 0 then (t % 2 == 0) else if i.val = 1 then false else false
    let inB : Nat → Bits 3 := fun t i =>
      if i.val = 0 then (t % 2 == 0) else if i.val = 1 then true else false
    (List.range 4).map (fun t => (runTrace maskedFilter s0A inA t).2 0) =
      (List.range 4).map (fun t => (runTrace maskedFilter s0B inB t).2 0) ∧
    (runTrace maskedFilter s0A inA 1).1 1 ≠ (runTrace maskedFilter s0B inB 1).1 1 := by
  decide

/-! ## 2. Mode-Isolated Pipeline with Inductive Invariant (`selfCompMiter_with_invariant`) -/

/-- Pipeline circuit with a privilege-mode flip-flop `priv`:
- Inputs (`2`): `0 = pub_in`, `1 = sec_in`.
- Registers (`2`): `0 = priv_flag` (public), `1 = acc` (public).
- Outputs (`1`): `0 = obs_out` (observable).
If `priv_flag = true`, secret input `sec_in` leaks into both `acc` and `obs_out`; under the
inductive invariant `Inv s0 s1 := s0 0 = false ∧ s1 0 = false`, it is noninterfering. -/
abbrev isolatedPipe : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 2
  nextState := fun inp st => fun i =>
    if i.val = 0 then st 0
    else (st 0 && inp 1) || (st 1 && inp 0)
  outFn := fun inp st => fun _ =>
    (st 0 && inp 1) || st 1

abbrev isolatedPipePart : SecPartition isolatedPipe where
  pubPI := fun i => i.val == 0
  obsPO := fun _ => true
  pubReg := fun _ => true

abbrev isolatedPipeInv : Bits 2 → Bits 2 → Prop :=
  fun s0 s1 => s0 0 = false ∧ s1 0 = false

abbrev isolatedPipeAig : Aig where
  A := 4
  nodes := #[
    -- 0 (node 5, lit 10): st0 && sec_in
    (6, 4),
    -- 1 (node 6, lit 12): st1 && pub_in
    (8, 2),
    -- 2 (node 7, lit 14): !10 && !12 -> lit 15 is next[1]
    (11, 13),
    -- 3 (node 8, lit 16): !10 && !st1 -> lit 17 is out[0]
    (11, 9)
  ]

theorem isolatedPipeAig_wf : isolatedPipeAig.Wf := by
  intro i hi
  change i < 4 at hi
  match i with
  | 0 | 1 | 2 | 3 => decide +revert
  | _ + 4 => omega

def isolatedPipeSeqAig : SeqAig isolatedPipe isolatedPipePart where
  aig := isolatedPipeAig
  wf := isolatedPipeAig_wf
  atoms_ok := rfl
  outLits := fun _ => 17
  nextLits := fun i => if i.val = 0 then 6 else 15
  assumeLit := 1
  pubAssumeLit := 1
  outLits_wf := fun _ => by decide
  nextLits_wf := fun i => by rcases fin2_cases i with rfl | rfl <;> decide
  assumeLit_wf := by decide
  pubAssumeLit_wf := by decide
  out_ok := fun inp st j _ _ => by
    have hj : j = 0 := fin1_eq j; subst hj
    have ha1 : isolatedPipeAig.evalNode (seqEnv inp st) 1 = inp 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha2 : isolatedPipeAig.evalNode (seqEnv inp st) 2 = inp 1 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha3 : isolatedPipeAig.evalNode (seqEnv inp st) 3 = st 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha4 : isolatedPipeAig.evalNode (seqEnv inp st) 4 = st 1 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have hg5 : isolatedPipeAig.evalNode (seqEnv inp st) 5 =
        (isolatedPipeAig.evalLit (seqEnv inp st) 6 &&
         isolatedPipeAig.evalLit (seqEnv inp st) 4) :=
      Aig.evalNode_gate isolatedPipeAig_wf _ (i := 0) (by decide)
    have hg8 : isolatedPipeAig.evalNode (seqEnv inp st) 8 =
        (isolatedPipeAig.evalLit (seqEnv inp st) 11 &&
         isolatedPipeAig.evalLit (seqEnv inp st) 9) :=
      Aig.evalNode_gate isolatedPipeAig_wf _ (i := 3) (by decide)
    cases h2 : inp 1 <;> cases h3 : st 0 <;> cases h4 : st 1 <;>
      simp [Aig.evalLit, ha2, ha3, ha4, hg5, hg8, h2, h3, h4]
  next_ok := fun inp st i _ _ => by
    have ha1 : isolatedPipeAig.evalNode (seqEnv inp st) 1 = inp 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha2 : isolatedPipeAig.evalNode (seqEnv inp st) 2 = inp 1 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha3 : isolatedPipeAig.evalNode (seqEnv inp st) 3 = st 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha4 : isolatedPipeAig.evalNode (seqEnv inp st) 4 = st 1 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    rcases fin2_cases i with rfl | rfl
    · simp [Aig.evalLit, ha3]
    · have hg5 : isolatedPipeAig.evalNode (seqEnv inp st) 5 =
          (isolatedPipeAig.evalLit (seqEnv inp st) 6 &&
           isolatedPipeAig.evalLit (seqEnv inp st) 4) :=
        Aig.evalNode_gate isolatedPipeAig_wf _ (i := 0) (by decide)
      have hg6 : isolatedPipeAig.evalNode (seqEnv inp st) 6 =
          (isolatedPipeAig.evalLit (seqEnv inp st) 8 &&
           isolatedPipeAig.evalLit (seqEnv inp st) 2) :=
        Aig.evalNode_gate isolatedPipeAig_wf _ (i := 1) (by decide)
      have hg7 : isolatedPipeAig.evalNode (seqEnv inp st) 7 =
          (isolatedPipeAig.evalLit (seqEnv inp st) 11 &&
           isolatedPipeAig.evalLit (seqEnv inp st) 13) :=
        Aig.evalNode_gate isolatedPipeAig_wf _ (i := 2) (by decide)
      cases h1 : inp 0 <;> cases h2 : inp 1 <;> cases h3 : st 0 <;> cases h4 : st 1 <;>
        simp [Aig.evalLit, ha1, ha2, ha3, ha4, hg5, hg6, hg7, h1, h2, h3, h4]
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; exact ⟨fun _ => trivial, fun _ => rfl⟩
  pubAssume_ok := fun _ _ => by rw [Aig.evalLit_one]; exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- Pure-AIG representation of `isolatedPipeInv`: `!s0[0] && !s1[0]`. -/
abbrev isolatedPipeInvAigDef : Aig where
  A := 4
  nodes := #[(3, 7)]

theorem isolatedPipeInvAig_wf : isolatedPipeInvAigDef.Wf := by
  intro i hi; change i < 1 at hi
  match i with
  | 0 => decide +revert
  | _ + 1 => omega

def isolatedPipeInvAig : InvAig isolatedPipe isolatedPipeInv where
  aig := isolatedPipeInvAigDef
  wf := isolatedPipeInvAig_wf
  atoms_ok := rfl
  invLit := 10
  invLit_wf := by decide
  inv_ok := fun s0 s1 => by
    have ha1 : isolatedPipeInvAigDef.evalNode (pairStateEnv s0 s1) 1 = s0 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha3 : isolatedPipeInvAigDef.evalNode (pairStateEnv s0 s1) 3 = s1 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have hg5 : isolatedPipeInvAigDef.evalNode (pairStateEnv s0 s1) 5 =
        (isolatedPipeInvAigDef.evalLit (pairStateEnv s0 s1) 3 &&
         isolatedPipeInvAigDef.evalLit (pairStateEnv s0 s1) 7) :=
      Aig.evalNode_gate isolatedPipeInvAig_wf _ (i := 0) (by decide)
    cases hs0 : s0 0 <;> cases hs1 : s1 0 <;>
      simp [Aig.evalLit, ha1, ha3, hg5, isolatedPipeInv, hs0, hs1]

private theorem isolatedPipe_step :
    SelfCompStepHolds isolatedPipe isolatedPipePart isolatedPipeInv := by
  intro inp0 inp1 s0 s1 hPI hReg _ _ _ _ hInv
  have hi0 : inp0 0 = inp1 0 := hPI 0 rfl
  have hs1 : s0 1 = s1 1 := hReg 1 rfl
  have hz0 : s0 0 = false := hInv.1
  have hz1 : s1 0 = false := hInv.2
  refine ⟨?_, ?_, ⟨by simp [hz0], by simp [hz1]⟩⟩
  · intro j _; have hj : j = 0 := fin1_eq j; subst hj
    simp [hz0, hz1, hs1]
  · intro i _
    rcases fin2_cases i with rfl | rfl
    · simp [hz0, hz1]
    · simp [hz0, hz1, hi0, hs1]

private theorem isolatedPipe_miter_equiv :
    MiterEquiv (selfCompMiterWithInv isolatedPipeSeqAig isolatedPipeInvAig) :=
  selfCompMiterWithInv_complete isolatedPipeSeqAig isolatedPipeInvAig (by decide)
    isolatedPipe_step

/-- Core Theorem 2 applied to `isolatedPipe`: invariant-assisted `TraceNonInterferenceWithInv`
proved from a single `MiterEquiv` accept on `selfCompMiterWithInv`. -/
theorem isolatedPipe_traceNonInterference :
    TraceNonInterferenceWithInv isolatedPipe isolatedPipePart isolatedPipeInv :=
  selfCompMiter_with_invariant isolatedPipeSeqAig isolatedPipeInvAig (by decide)
    isolatedPipe_miter_equiv

/-- Concrete 3-cycle trace witness checking invariant maintenance (`priv_flag = false`) and
output agreement across secret input variation. -/
theorem isolatedPipe_nonvacuous_trace :
    let s0 : Bits 2 := fun i => if i.val = 0 then false else true
    let inA : Nat → Bits 2 := fun _ i => if i.val = 0 then true else false
    let inB : Nat → Bits 2 := fun _ _ => true
    (List.range 3).map (fun t => (runTrace isolatedPipe s0 inA t).2 0) =
      (List.range 3).map (fun t => (runTrace isolatedPipe s0 inB t).2 0) ∧
    (runTrace isolatedPipe s0 inA 2).1 0 = false := by
  decide

/-! ## 3. Leaky Branch/State-Update Rejected by Counterexample (`selfCompMiter_cex_implies_leak`) -/

/-- Leaky sequential circuit:
- Inputs (`2`): `0 = pub_ctrl`, `1 = sec_key`.
- Registers (`1`): `0 = pub_state` (public).
- Outputs (`1`): `0 = obs_branch` (observable).
Directly leaks `sec_key` into `pub_state'` and `obs_branch` whenever `pub_ctrl = true`. -/
abbrev leakyBranch : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp _ => fun _ => inp 0 && inp 1
  outFn := fun inp st => fun _ => st 0 || (inp 0 && inp 1)

abbrev leakyPart : SecPartition leakyBranch where
  pubPI := fun i => i.val == 0
  obsPO := fun _ => true
  pubReg := fun _ => true

abbrev leakyAig : Aig where
  A := 3
  nodes := #[
    -- 0 (node 4, lit 8): pub_ctrl && sec_key (nextState[0])
    (2, 4),
    -- 1 (node 5, lit 10): !pub_state && !8 -> lit 11 is out[0]
    (7, 9)
  ]

theorem leakyAig_wf : leakyAig.Wf := by
  intro i hi; change i < 2 at hi
  match i with
  | 0 | 1 => decide +revert
  | _ + 2 => omega

def leakySeqAig : SeqAig leakyBranch leakyPart where
  aig := leakyAig
  wf := leakyAig_wf
  atoms_ok := rfl
  outLits := fun _ => 11
  nextLits := fun _ => 8
  assumeLit := 1
  pubAssumeLit := 1
  outLits_wf := fun _ => by decide
  nextLits_wf := fun _ => by decide
  assumeLit_wf := by decide
  pubAssumeLit_wf := by decide
  out_ok := fun inp st j _ _ => by
    have hj : j = 0 := fin1_eq j; subst hj
    have ha1 : leakyAig.evalNode (seqEnv inp st) 1 = inp 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha2 : leakyAig.evalNode (seqEnv inp st) 2 = inp 1 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha3 : leakyAig.evalNode (seqEnv inp st) 3 = st 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have hg4 : leakyAig.evalNode (seqEnv inp st) 4 =
        (leakyAig.evalLit (seqEnv inp st) 2 && leakyAig.evalLit (seqEnv inp st) 4) :=
      Aig.evalNode_gate leakyAig_wf _ (i := 0) (by decide)
    have hg5 : leakyAig.evalNode (seqEnv inp st) 5 =
        (leakyAig.evalLit (seqEnv inp st) 7 && leakyAig.evalLit (seqEnv inp st) 9) :=
      Aig.evalNode_gate leakyAig_wf _ (i := 1) (by decide)
    cases h0 : inp 0 <;> cases h1 : inp 1 <;> cases h2 : st 0 <;>
      simp [Aig.evalLit, ha1, ha2, ha3, hg4, hg5, h0, h1, h2]
  next_ok := fun inp st i _ _ => by
    have hi : i = 0 := fin1_eq i; subst hi
    have ha1 : leakyAig.evalNode (seqEnv inp st) 1 = inp 0 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have ha2 : leakyAig.evalNode (seqEnv inp st) 2 = inp 1 :=
      Aig.evalNode_atom _ _ (by omega) (by decide)
    have hg4 : leakyAig.evalNode (seqEnv inp st) 4 =
        (leakyAig.evalLit (seqEnv inp st) 2 && leakyAig.evalLit (seqEnv inp st) 4) :=
      Aig.evalNode_gate leakyAig_wf _ (i := 0) (by decide)
    simp [Aig.evalLit, ha1, ha2, hg4]
  assume_ok := fun _ _ => by rw [Aig.evalLit_one]; exact ⟨fun _ => trivial, fun _ => rfl⟩
  pubAssume_ok := fun _ _ => by rw [Aig.evalLit_one]; exact ⟨fun _ => trivial, fun _ => rfl⟩

private def leakySeed : SelfCompLeak leakyBranch leakyPart (fun _ _ => True) where
  inp0 := fun i => if i.val = 0 then true else false
  inp1 := fun _ => true
  s0 := fun _ => false
  s1 := fun _ => false
  pubPI_agree := fun i hi => by rcases fin2_cases i with rfl | rfl <;> simp_all
  pubReg_agree := fun _ _ => rfl
  assume0 := trivial
  assume1 := trivial
  pubAssume0 := trivial
  pubAssume1 := trivial
  inv_holds := trivial
  leak := .obsOut 0 rfl (by decide)

/-- Concrete counterexample atom assignment encoded from `leakySeed` (`pub_ctrl = true`,
`sec_key0 = false`, `sec_key1 = true`, `pub_state = false`). -/
abbrev leakyCexRho : Nat → Bool :=
  scEncode leakySeed.inp0 leakySeed.inp1 leakySeed.s0 leakySeed.s1

private theorem leakyBranch_miter_wf :
    (selfCompMiter leakySeqAig).orig.Wf :=
  selfCompMiter_wf leakySeqAig (by decide)

theorem leakyBranch_cex :
    MiterCounterexample (selfCompMiter leakySeqAig) leakyCexRho :=
  selfCompMiter_cex_of_leak leakySeqAig (by decide) leakySeed

/-- Core Theorem 3 applied to `leakyBranch`: `MiterNonEquiv` yields a concrete `SelfCompLeak`. -/
theorem leakyBranch_rejected :
    Nonempty (SelfCompLeak leakyBranch leakyPart) :=
  selfCompMiter_cex_implies_leak leakySeqAig (by decide) ⟨leakyCexRho, leakyBranch_cex⟩

/-- Constructive decoded leak witness showing matching `pubPI` and diverging observable
output (`false` vs `true`) under secret variation. -/
def leakyBranch_witness : SelfCompLeak leakyBranch leakyPart (fun _ _ => True) :=
  selfCompMiter_cex_to_leak leakySeqAig (by decide) leakyBranch_cex

theorem leakyBranch_witness_concrete :
    leakyBranch_witness.inp0 0 = leakyBranch_witness.inp1 0 ∧
    leakyBranch_witness.inp0 1 = false ∧
    leakyBranch_witness.inp1 1 = true ∧
    leakyBranch.outFn leakyBranch_witness.inp0 leakyBranch_witness.s0 0 = false ∧
    leakyBranch.outFn leakyBranch_witness.inp1 leakyBranch_witness.s1 0 = true := by
  dsimp only [leakyBranch_witness, selfCompMiter_cex_to_leak, leakyCexRho]
  rw [scDecode_scEncode leakyPart _ _ _ _ leakySeed.pubPI_agree leakySeed.pubReg_agree]
  decide

/-! ## 4. Compositional 2-Module + Glue System (`nonInterference_compose`) -/

abbrev compIface : BlackboxIface := ⟨2, 1⟩

abbrev compIfaces : Fin 2 → BlackboxIface := fun _ => compIface

/-- Noninterfering submodule: inputs `[pub_x, sec_y]`, reg `[st]`, output `[pub_x && st]`. -/
abbrev safeStage : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => inp 0 ^^ st 0
  outFn := fun inp st => fun _ => inp 0 && st 0

abbrev safeStagePart : SecPartition safeStage where
  pubPI := fun i => i.val == 0
  obsPO := fun _ => true
  pubReg := fun _ => true

/-- Top-level glue chaining `stage0 -> stage1 -> out`:
inputs `[pub_in, sec_in]`, reg `[g]`, `subIn 0 = [pub_in, sec_in]`,
`subIn 1 = [subOut 0, sec_in]`, `out = subOut 1 ^^ g`, `g' = pub_in && subOut 1`. -/
abbrev compGlue : GlueCircuit 2 compIfaces where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp _ subOut => fun _ => inp 0 && subOut 1 0
  outFn := fun _ gSt subOut => fun _ => subOut 1 0 ^^ gSt 0
  subInFn := fun inp _ subOut s =>
    if s.val = 0 then inp
    else fun i => if i.val = 0 then subOut 0 0 else inp 1

abbrev compGluePart : GlueSecPartition compGlue where
  pubPI := fun i => i.val == 0
  obsPO := fun _ => true
  pubReg := fun _ => true

abbrev compSubDep : SubDepFn 2 compIfaces :=
  fun _ _ i => i.val == 0

abbrev compGlueDep : GlueDepFn 2 compIfaces :=
  fun s' i s _ => s'.val == 1 && i.val == 0 && s.val == 0

abbrev compRank : Port 2 compIfaces → Nat
  | .subIn ⟨0, _⟩ _ => 0
  | .subOut ⟨0, _⟩ _ => 1
  | .subIn ⟨1, _⟩ _ => 2
  | .subOut ⟨1, _⟩ _ => 3

def compSys : HierSystem 2 compIfaces where
  glue := compGlue
  subs := fun _ => safeStage
  subInOk := fun _ => rfl
  subOutOk := fun _ => rfl
  subDep := compSubDep
  glueDep := compGlueDep
  rank := compRank
  acyclic := by
    intro p1 p2 he
    cases he with
    | sub h =>
      rename_i s j i
      rcases fin2_cases s with rfl | rfl <;> simp [compRank]
    | glue h =>
      rename_i s j s' i
      rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
        simp [compGlueDep] at h <;> simp [compRank]
  subRespects := by
    intro s j inp1 inp2 st hDep
    have hj : j = 0 := fin1_eq j; subst hj
    have h0 := hDep 0 (by simp [compSubDep])
    simp [safeStage, Bits.cast, h0]
  glueRespects := by
    intro s' i inp gSt out1 out2 hDep
    rcases fin2_cases s' with rfl | rfl
    · simp
    · rcases fin2_cases i with rfl | rfl
      · have h0 := hDep 0 0 (by simp [compGlueDep])
        simp [h0]
      · simp

private theorem safeStage_stepNonInterf :
    SelfCompStepHolds safeStage safeStagePart (fun _ _ => True) := by
  intro inp0 inp1 s0 s1 hPI hReg _ _ _ _ _
  have hi0 : inp0 0 = inp1 0 := hPI 0 rfl
  have hs0 : s0 0 = s1 0 := hReg 0 rfl
  refine ⟨?_, ?_, trivial⟩
  · intro j _; have hj : j = 0 := fin1_eq j; subst hj; simp [hi0, hs0]
  · intro i _; have hi : i = 0 := fin1_eq i; subst hi; simp [hi0, hs0]

/-- Core Theorem 4 applied to `compSys`: acyclic composition of noninterfering modules preserves
unbounded `TraceNonInterferenceWithInv` on `composeCircuit compSys`. -/
theorem compSys_traceNonInterference :
    TraceNonInterferenceWithInv (composeCircuit compSys)
      (composeSecPartition compSys compGluePart (fun _ => safeStagePart))
      (ProdStateRel compSys compSys (fun _ _ => True) (fun _ _ _ => True)) := by
  refine nonInterference_compose compSys compGluePart (fun _ => safeStagePart)
    (fun _ i => i.val == 0) (fun _ _ => true)
    (fun _ i => by rcases fin2_cases i with rfl | rfl <;> rfl)
    (fun _ _ => rfl) (fun _ _ => True) (fun _ _ _ => True)
    ?hGlue (fun _ => safeStage_stepNonInterf) ?hMerge
  · dsimp only [compSys]
    intro inp0 inp1 gSt0 gSt1 subOut0 subOut1 hPI hGReg hOut _ _ _ _ _
    have hi0 : inp0 0 = inp1 0 := hPI 0 rfl
    have hg0 : gSt0 0 = gSt1 0 := hGReg 0 rfl
    have ho0 : subOut0 0 0 = subOut1 0 0 := hOut 0 0 rfl
    have ho1 : subOut0 1 0 = subOut1 1 0 := hOut 1 0 rfl
    refine ⟨?_, ?_, trivial, fun s i hi => ?_⟩
    · intro j _; have hj : j = 0 := fin1_eq j; subst hj; simp [ho1, hg0]
    · intro i _; have hi' : i = 0 := fin1_eq i; subst hi'; simp [hi0, ho1]
    · rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
      · exact hi0
      · simp at hi
      · exact ho0
      · simp at hi
  · intro s _ _ _ _ _ _ _ _ _ _
    exact ⟨trivial, trivial⟩

end

/-! ## 5. Axiom Audits (`<= std3`: `propext`, `Classical.choice`, `Quot.sound`) -/

#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiter_implies_traceNonInterference
#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiter_with_invariant
#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiter_cex_implies_leak
#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiterWithInv_cex_implies_leak
#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiter_complete
#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiterWithInv_complete
#assert_std3 LeanQbe.T.Examples.Cec.Seq.selfCompMiter_cex_of_leak
#assert_std3 LeanQbe.T.Examples.Cec.Seq.nonInterference_compose
#assert_std3 maskedFilter_traceNonInterference
#assert_std3 isolatedPipe_traceNonInterference
#assert_std3 leakyBranch_rejected
#assert_std3 compSys_traceNonInterference

end LeanQbeTest.T.CecSeqSelfCompTest
