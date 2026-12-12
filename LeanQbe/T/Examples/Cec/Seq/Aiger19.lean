/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.CircuitLib.Aiger19
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Pure-Lean Binary AIGER 1.9 Safety Semantics & Reset Compatibility (`Cec.Seq.Aiger19`)

Re-exports the canonical binary AIGER 1.9 parser, header/section helpers, conservativity, and
well-formedness theorems (`AigerHdr19`, `parseAigerHdr19`, `parseAiger19`, `Aiger19`, `Aiger19.Wf`,
`parseAiger19_wf`) from `CircuitLib.Aiger19`, and defines:
- Safety reachability semantics: `Aiger19.BadReachableAt`, `Aiger19.SafeUpTo`, `Aiger19.Safe`,
  and constraint-monotonicity theorems (`badReachableAt_mono_cons`, `safeUpTo_mono_cons`,
  `safe_mono_cons`).
- Reset-compatibility predicate `ResetCompat`, `checkResetCompat`, `resetCompat_initRel`,
  `traceEquiv_from_reset`, and `aigPair_stepMiter_implies_traceEquiv_from_reset`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq.AigGrind

export LeanQbe.T.Examples.CircuitLib.Aiger19
  (parseAigerHdrPrefix parseHdr19Tail parseAigerHdr19
   parseLitSecAux parseAiger19
   parseAigerHdr19_of_hdr parseAigerHdr_of_hdr19
   parseAiger19_of_parseAigerSeq parseAigerSeq_of_parseAiger19
   parseAiger19_wf parseAiger19_nFields)

namespace Aiger19

/-- Trusted. 1.9 safety semantics: `c U (c ∧ b)` at step `k` on property `i`. -/
@[expose] public def BadReachableAt (g : Aiger19) (i k : Nat) : Prop :=
  ∃ (h : i < g.badLits.size) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I),
    (g.base.toSeqCircuit).initOk s0 ∧
    (∀ t ≤ k, ∀ c ∈ g.cons.toList,
      g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) c = true) ∧
    g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k) g.badLits[i] = true

/-- Bounded safety: property `i` does not fire within cycles `0 .. k`. -/
@[expose] public def SafeUpTo (g : Aiger19) (i k : Nat) : Prop :=
  ∀ t ≤ k, ¬ g.BadReachableAt i t

/-- Unbounded safety: property `i` never fires on any cycle. -/
@[expose] public def Safe (g : Aiger19) (i : Nat) : Prop :=
  ∀ t, ¬ g.BadReachableAt i t

end Aiger19

/-! ## 1. Constraint Monotonicity & Reset Compatibility (`ResetCompat`) -/

/-- Reset-compatibility condition between gold `g0` and impl `g1` under `rm : RMap`:
- `.goldBit idx inv`: both latches have definite constant resets matching up to `inv`.
- `.constVal v`: impl latch resets to constant `v`.
- `.free`: unconstrained. -/
@[expose] public def ResetCompat (g0 g1 : AigerSeq) (rm : RMap) : Prop :=
  ∀ j < g1.L,
    match rm.entries.getD j .free with
    | .goldBit idx inv =>
      ∃ b : Bool,
        g1.latchReset.getD j .undef = LatchReset.ofBool b ∧
        g0.latchReset.getD idx .undef = LatchReset.ofBool (b ^^ inv)
    | .constVal v =>
      g1.latchReset.getD j .undef = LatchReset.ofBool v
    | .free => True

/-- Computable reset-compatibility checker mirroring C0 `fd19_check_resets`. -/
@[expose] public def checkResetCompat (g0 g1 : AigerSeq) (rm : RMap) : Bool :=
  (List.finRange g1.L).all fun j =>
    match rm.entries.getD j.val .free with
    | .goldBit idx inv =>
      match g1.latchReset.getD j.val .undef, g0.latchReset.getD idx .undef with
      | .zero, r0 => r0 == LatchReset.ofBool inv
      | .one, r0 => r0 == LatchReset.ofBool (!inv)
      | .undef, _ => false
    | .constVal v =>
      g1.latchReset.getD j.val .undef == LatchReset.ofBool v
    | .free => true

private theorem initOk_of_ofBool {g : AigerSeq} {pc : List (Nat × Bool)} {s : Bits g.L}
    (hInit : (g.toSeqCircuit pc).initOk s) {i : Fin g.L} {b : Bool}
    (hb : g.latchReset.getD i.val .undef = LatchReset.ofBool b) :
    s i = b := by
  have hi := hInit i; rw [hb] at hi; cases b <;> simpa [LatchReset.ofBool] using hi

public section

/-- Dropping/weakening constraints in `Aiger19.cons` only enlarges `BadReachableAt`. -/
theorem badReachableAt_mono_cons {g g' : Aiger19}
    (hbase : g'.base = g.base) (hbad : g'.bad = g.bad)
    (hsub : ∀ c ∈ g'.cons.toList, c ∈ g.cons.toList)
    {i k : Nat} (h : g.BadReachableAt i k) :
    g'.BadReachableAt i k := by
  rcases g with ⟨base, bad, cons, justice, fair, nFields⟩
  rcases g' with ⟨base', bad', cons', justice', fair', nFields'⟩
  dsimp only at hbase hbad hsub
  subst hbase hbad
  rcases h with ⟨hi, s0, tr, hinit, hcons, hbadHit⟩
  refine ⟨hi, s0, tr, hinit, fun t ht c hc => hcons t ht c (hsub c hc), hbadHit⟩

/-- Strengthening constraints preserves `SafeUpTo`. -/
theorem safeUpTo_mono_cons {g g' : Aiger19}
    (hbase : g'.base = g.base) (hbad : g'.bad = g.bad)
    (hsub : ∀ c ∈ g'.cons.toList, c ∈ g.cons.toList)
    {i k : Nat} (h : g'.SafeUpTo i k) :
    g.SafeUpTo i k :=
  fun t ht hbadReach => h t ht (badReachableAt_mono_cons hbase hbad hsub hbadReach)

/-- Strengthening constraints preserves `Safe`. -/
theorem safe_mono_cons {g g' : Aiger19}
    (hbase : g'.base = g.base) (hbad : g'.bad = g.bad)
    (hsub : ∀ c ∈ g'.cons.toList, c ∈ g.cons.toList)
    {i : Nat} (h : g'.Safe i) :
    g.Safe i :=
  fun t hbadReach => h t (badReachableAt_mono_cons hbase hbad hsub hbadReach)

theorem checkResetCompat_eq_true_iff (g0 g1 : AigerSeq) (rm : RMap) :
    checkResetCompat g0 g1 rm = true ↔ ResetCompat g0 g1 rm := by
  unfold checkResetCompat ResetCompat; rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hj' := h ⟨j, hj⟩ (List.mem_finRange ⟨j, hj⟩)
    dsimp only at hj' ⊢
    cases hm : rm.entries.getD j .free <;> rw [hm] at hj'
    · next idx inv =>
      cases hr1 : g1.latchReset.getD j .undef <;> rw [hr1] at hj'
      · exact ⟨false, rfl, by simpa [beq_iff_eq] using hj'⟩
      · exact ⟨true, rfl, by simpa [beq_iff_eq] using hj'⟩
      · cases hj'
    · exact beq_iff_eq.mp hj'
    · trivial
  · intro h j _
    have hj := h j.val j.isLt
    cases hm : rm.entries.getD j.val .free <;> rw [hm] at hj
    · rcases hj with ⟨b, hb1, hb0⟩; dsimp only; rw [hb1, hb0]; cases b <;> simp
    · simp [hj]

/-- Reset compatibility implies `(rm.toRegCorr g0.L g1.L hrm).Rel` on any pair of
reset-valid initial states `(sG, sI)`. -/
theorem resetCompat_initRel {g0 g1 : AigerSeq} {rm : RMap}
    (hrm : rm.Wf g0.I g0.L g1.L) (hc : ResetCompat g0 g1 rm)
    {pc : List (Nat × Bool)}
    (sG : Bits g0.L) (sI : Bits g1.L)
    (hG : (g0.toSeqCircuit pc).initOk sG) (hI : (g1.toSeqCircuit pc).initOk sI) :
    (rm.toRegCorr g0.L g1.L hrm).Rel sG sI := by
  refine ⟨fun j => ?_, trivial⟩
  have hcj := hc j.val j.isLt
  have hj_sz : j.val < rm.entries.size := by rw [hrm.entries_sz]; exact j.isLt
  rw [aig_array_getD_eq_getElem hj_sz] at hcj
  dsimp only [RMap.toRegCorr]
  split
  · next _ idx inv hbm =>
    split at hbm <;> simp at hbm
    next idx' inv' hbm' =>
    rcases hbm with ⟨rfl, rfl⟩
    simp only [hbm'] at hcj
    rcases hcj with ⟨b, hb1, hb0⟩
    have hidx : idx' < g0.L := by simpa [hbm'] using hrm.entries_bd j.val hj_sz
    rw [initOk_of_ofBool hI hb1, initOk_of_ofBool (i := ⟨idx', hidx⟩) hG hb0]
    cases b <;> cases inv' <;> rfl
  · next _ val hbm =>
    split at hbm <;> simp at hbm
    next val' hbm' =>
    subst hbm; simp only [hbm'] at hcj; exact initOk_of_ofBool hI hcj
  · trivial

/-- Lift `TraceEquiv` under `rm.toRegCorr` to `TraceEquiv` from arbitrary reset-valid
initial states (`fun _ _ => True`) whenever `ResetCompat g0 g1 rm` holds. -/
theorem traceEquiv_from_reset {g0 g1 : AigerSeq} {rm : RMap}
    (hrm : rm.Wf g0.I g0.L g1.L) (hc : ResetCompat g0 g1 rm)
    {pc : List (Nat × Bool)}
    {hIn : (g1.toSeqCircuit pc).nIn = (g0.toSeqCircuit pc).nIn}
    {hOut : (g1.toSeqCircuit pc).nOut = (g0.toSeqCircuit pc).nOut}
    (hTe : TraceEquiv (g0.toSeqCircuit pc) (g1.toSeqCircuit pc)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) :
    TraceEquiv (g0.toSeqCircuit pc) (g1.toSeqCircuit pc) hIn hOut (fun _ _ => True) := by
  intro sG0 sI0 hG hI _ tr trI hAssG hAssI t
  exact hTe sG0 sI0 hG hI (resetCompat_initRel hrm hc sG0 sI0 hG hI) tr hAssG hAssI t

/-- End-to-end step-miter + reset compatibility theorem: `MiterEquiv p.toMiter` together with
`ResetCompat g0 g1 rm` implies cycle-for-cycle `TraceEquiv` from reset (`fun _ _ => True`)
without assuming matching initial states. -/
theorem aigPair_stepMiter_implies_traceEquiv_from_reset
    {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) (hc : ResetCompat g0 g1 rm)
    {p : CecProb} (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (hm : MiterEquiv p.toMiter) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (fun _ _ => True) :=
  traceEquiv_from_reset hrm hc
    (aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut hm)

end

end LeanQbe.T.Examples.Cec.Seq
