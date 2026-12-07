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
import LeanQbe.T.Native.Std3Guard

/-!
# Unit Tests & Axiom Audits for Pure-Lean Sequential & Compositional CEC (`Cec.Seq.*`)

Exercises:
1. 2-bit sequential counter equivalence via `stepMiter_implies_traceEquiv` with inverted,
   duplicated, and constant-folded register correspondence (`RegCorr`) plus input assumption.
2. AIG 1-step miter + compare-point sharding via `shard_equiv_of_all_outputs` and
   `aig_stepMiter_implies_traceEquiv`.
3. 2-instance + 1-peripheral hierarchical system via `compose_reuse_identical`, proving
   core equivalence once and reusing it across 2 slots with static `core_id` tie-offs.
4. Kernel-checked multi-cycle trace witnesses (`0` vacuity) and `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecSeqModelTest

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

section

private theorem fin1_eq (j : Fin 1) : j = 0 := by
  rcases j with ⟨_ | _, hj⟩
  · rfl
  · omega

/-! ## 1. Toy 2-Bit Sequential Counter (`stepMiter_implies_traceEquiv`) -/

/-- Golden 2-bit up-counter: inputs `[en, scan_en]`, state `[b0, b1]`, output `[b0 && b1]`.
Assumes `scan_en = false`. -/
abbrev counterGold : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 2
  assume := fun inp _ => inp 1 = false
  nextState := fun inp st =>
    let en := inp 0
    let b0 := st 0
    let b1 := st 1
    fun i => if i.val = 0 then (b0 ^^ en) else (b1 ^^ (b0 && en))
  outFn := fun _ st => fun _ => st 0 && st 1

/-- Transformed 2-bit counter: 4 flops `[q0, q1_inv, q0_dup, scan_ff]` where `q1_inv = !b1`,
`q0_dup = b0`, and `scan_ff = false` when `scan_en = false`. -/
abbrev counterImpl : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 4
  assume := fun inp _ => inp 1 = false
  nextState := fun inp st =>
    let en := inp 0
    let scanEn := inp 1
    let q0 := st 0
    let q1Inv := st 1
    let q0Dup := st 2
    fun i =>
      if scanEn then false
      else if i.val = 0 then (q0 ^^ en)
      else if i.val = 1 then !((!q1Inv) ^^ (q0 && en))
      else if i.val = 2 then (q0Dup ^^ en)
      else false
  outFn := fun _ st => fun _ => st 2 && !(st 1)

/-- Register correspondence pairing `counterGold` (2 bits) and `counterImpl` (4 bits)
via direct, inverted, duplicated, and constant mappings. -/
abbrev counterCorr : RegCorr 2 4 where
  bitMap i :=
    match i.val with
    | 0 => .goldBit 0 false
    | 1 => .goldBit 1 true
    | 2 => .goldBit 0 false
    | _ => .constVal false

theorem counter_stepMiter :
    StepMiterHolds counterGold counterImpl rfl rfl counterCorr.Rel (fun _ _ => True) := by
  intro inp sG sI inpI hAG _ hR _
  have hScan : inp 1 = false := hAG
  have h0 : sI 0 = sG 0 := by simpa [RegCorr.Rel, counterCorr] using hR.1 0
  have h1 : sI 1 = !(sG 1) := by simpa [RegCorr.Rel, counterCorr] using hR.1 1
  have h2 : sI 2 = sG 0 := by simpa [RegCorr.Rel, counterCorr] using hR.1 2
  refine ⟨?_, ⟨?_, trivial⟩, trivial⟩
  · funext j
    have hj : (j : Fin 1) = 0 := fin1_eq j
    subst hj
    simp [h1, h2]
  · intro i
    rcases i with ⟨iv, hi⟩
    change iv < 4 at hi
    match iv with
    | 0 => simp [inpI, hScan, h0]
    | 1 => simp [inpI, hScan, h0, h1]
    | 2 => simp [inpI, hScan, h2]
    | 3 =>
      dsimp only [counterCorr, RegCorr.Rel]
      simp [inpI, hScan]
    | _ + 4 => omega

theorem counter_traceEquiv :
    TraceEquiv counterGold counterImpl rfl rfl
      (fun sG sI => counterCorr.Rel sG sI ∧ True) :=
  stepMiter_implies_traceEquiv (gold := counterGold) (impl := counterImpl)
    counterCorr (fun _ _ => True) counter_stepMiter

abbrev counterGoldS0 : Bits 2 := Bits.zero 2
abbrev counterImplS0 : Bits 4 := fun i => i.val == 1
abbrev counterTr (_t : Nat) : Bits 2 := fun i => i.val == 0

theorem counter_nonvacuous_trace (t : Nat) :
    (runTrace counterImpl counterImplS0 counterTr t).2 =
      (runTrace counterGold counterGoldS0 counterTr t).2 := by
  have h := counter_traceEquiv counterGoldS0 counterImplS0 trivial trivial
    (by
      refine ⟨⟨fun i => ?_, trivial⟩, trivial⟩
      rcases i with ⟨iv, hi⟩
      match iv with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega)
    counterTr (fun _ => rfl) (fun _ => rfl) t
  simpa using h

theorem counter_gold_trace_values :
    (List.range 4).map (fun t => (runTrace counterGold counterGoldS0 counterTr t).2 0) =
    [false, false, false, true] := by
  decide

theorem counter_impl_trace_values :
    (List.range 4).map (fun t => (runTrace counterImpl counterImplS0 counterTr t).2 0) =
    [false, false, false, true] := by
  decide

/-! ## 2. AIG Step-Miter & Compare-Point Sharding (`shard_equiv_of_all_outputs`) -/

/-- 1-bit toggle circuit (gold): `next = en ^^ st`, `out = st`. -/
abbrev toggleGold : SeqCircuit where
  nIn := 1
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => inp 0 ^^ st 0
  outFn := fun _ st => fun _ => st 0

/-- 1-bit toggle circuit (impl): algebraically equivalent `(en || st) && !(en && st)`. -/
abbrev toggleImpl : SeqCircuit where
  nIn := 1
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => (inp 0 || st 0) && !(inp 0 && st 0)
  outFn := fun _ st => fun _ => st 0

/-- Shared AIG with `A = 2` atoms (`1 ↦ en`, `2 ↦ st`) containing both XOR realizations. -/
abbrev toggleAig : Aig where
  A := 2
  nodes := #[
    (3, 5),   -- node 3 (lit 6): (!en) && (!st); ! = en || st (lit 7)
    (2, 4),   -- node 4 (lit 8): en && st; ! = !(en && st) (lit 9)
    (7, 9),   -- node 5 (lit 10): (en || st) && !(en && st)
    (2, 5),   -- node 6 (lit 12): en && (!st)
    (3, 4),   -- node 7 (lit 14): (!en) && st
    (13, 15)  -- node 8 (lit 16): !(en && !st) && !(!en && st); ! = lit 17
  ]

theorem toggleAig_wf : toggleAig.Wf := by
  intro i hi
  change i < 6 at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide +revert
  | _ + 6 => omega

abbrev toggleShardOut : CecMiter := ⟨toggleAig, [(4, 4)]⟩
abbrev toggleShardNext : CecMiter := ⟨toggleAig, [(17, 10)]⟩
abbrev toggleFullMiter : CecMiter := ⟨toggleAig, [(4, 4), (17, 10)]⟩

theorem toggleShardOut_equiv : MiterEquiv toggleShardOut := by
  intro ρ p hp
  simp only [List.mem_singleton] at hp
  subst hp
  rfl

private theorem toggleAig_eval_17 (ρ : Nat → Bool) :
    toggleAig.evalLit ρ 17 = (ρ 1 ^^ ρ 2) := by
  have ha1 : toggleAig.evalNode ρ 1 = ρ 1 :=
    Aig.evalNode_atom toggleAig ρ (by omega) (by decide)
  have ha2 : toggleAig.evalNode ρ 2 = ρ 2 :=
    Aig.evalNode_atom toggleAig ρ (by omega) (by decide)
  have hg6 : toggleAig.evalNode ρ 6 = (toggleAig.evalLit ρ 2 && toggleAig.evalLit ρ 5) :=
    Aig.evalNode_gate toggleAig_wf ρ (i := 3) (by decide)
  have hg7 : toggleAig.evalNode ρ 7 = (toggleAig.evalLit ρ 3 && toggleAig.evalLit ρ 4) :=
    Aig.evalNode_gate toggleAig_wf ρ (i := 4) (by decide)
  have hg8 : toggleAig.evalNode ρ 8 = (toggleAig.evalLit ρ 13 && toggleAig.evalLit ρ 15) :=
    Aig.evalNode_gate toggleAig_wf ρ (i := 5) (by decide)
  cases hρ1 : ρ 1 <;> cases hρ2 : ρ 2 <;>
    simp [Aig.evalLit, ha1, ha2, hg6, hg7, hg8, hρ1, hρ2]

private theorem toggleAig_eval_10 (ρ : Nat → Bool) :
    toggleAig.evalLit ρ 10 = ((ρ 1 || ρ 2) && !(ρ 1 && ρ 2)) := by
  have ha1 : toggleAig.evalNode ρ 1 = ρ 1 :=
    Aig.evalNode_atom toggleAig ρ (by omega) (by decide)
  have ha2 : toggleAig.evalNode ρ 2 = ρ 2 :=
    Aig.evalNode_atom toggleAig ρ (by omega) (by decide)
  have hg3 : toggleAig.evalNode ρ 3 = (toggleAig.evalLit ρ 3 && toggleAig.evalLit ρ 5) :=
    Aig.evalNode_gate toggleAig_wf ρ (i := 0) (by decide)
  have hg4 : toggleAig.evalNode ρ 4 = (toggleAig.evalLit ρ 2 && toggleAig.evalLit ρ 4) :=
    Aig.evalNode_gate toggleAig_wf ρ (i := 1) (by decide)
  have hg5 : toggleAig.evalNode ρ 5 = (toggleAig.evalLit ρ 7 && toggleAig.evalLit ρ 9) :=
    Aig.evalNode_gate toggleAig_wf ρ (i := 2) (by decide)
  cases hρ1 : ρ 1 <;> cases hρ2 : ρ 2 <;>
    simp [Aig.evalLit, ha1, ha2, hg3, hg4, hg5, hρ1, hρ2]

theorem toggleShardNext_equiv : MiterEquiv toggleShardNext := by
  intro ρ p hp
  simp only [List.mem_singleton] at hp
  subst hp
  rw [toggleAig_eval_17, toggleAig_eval_10]
  cases ρ 1 <;> cases ρ 2 <;> rfl

theorem toggleFullMiter_equiv : MiterEquiv toggleFullMiter :=
  shard_equiv_of_all_outputs toggleFullMiter [toggleShardOut, toggleShardNext]
    (by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · rcases List.mem_singleton.mp hs with rfl; rfl)
    (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨toggleShardOut, List.mem_cons_self, by simp⟩
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨toggleShardNext, by simp, by simp⟩)
    (by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact toggleShardOut_equiv
      · rcases List.mem_singleton.mp hs with rfl
        exact toggleShardNext_equiv)

def toggleAigBridge :
    AigStepMiter toggleGold toggleImpl rfl rfl (RegCorr.id 1) (fun _ _ => True)
      toggleFullMiter where
  origWf := toggleAig_wf
  guardLit := 1
  goldOutLits := fun _ => 4
  implOutLits := fun _ => 4
  goldNextLits := fun _ => 17
  implNextLits := fun _ => 10
  invNextLit := 1
  encodeEnv := fun inp sG _ n =>
    if n = 1 then inp 0 else if n = 2 then sG 0 else false
  guard_ok := fun _ _ _ _ _ _ _ => Aig.evalLit_one _ _
  goldOut_ok := fun inp sG _ j _ _ _ _ => by
    have hj : (j : Fin 1) = 0 := fin1_eq j
    subst hj
    have ha2 : toggleAig.evalNode
        (fun n => if n = 1 then inp 0 else if n = 2 then sG 0 else false) 2 = sG 0 := by
      rw [Aig.evalNode_atom toggleAig _ (by omega) (by decide)]; rfl
    dsimp [Aig.evalLit]; rw [ha2]; exact Bool.xor_false _
  implOut_ok := fun inp sG sI j _ _ hR _ => by
    have hj : (j : Fin 1) = 0 := fin1_eq j
    subst hj
    have ha2 : toggleAig.evalNode
        (fun n => if n = 1 then inp 0 else if n = 2 then sG 0 else false) 2 = sG 0 := by
      rw [Aig.evalNode_atom toggleAig _ (by omega) (by decide)]; rfl
    have hEq : sI = sG := (RegCorr.id_rel sG sI).mp hR
    subst hEq
    dsimp [Aig.evalLit]; rw [ha2]; exact Bool.xor_false _
  goldNext_ok := fun _ _ _ i _ _ _ _ => by
    have hi : (i : Fin 1) = 0 := fin1_eq i
    subst hi
    rw [toggleAig_eval_17]; rfl
  implNext_ok := fun _ sG sI i _ _ hR _ => by
    have hi : (i : Fin 1) = 0 := fin1_eq i
    subst hi
    rw [toggleAig_eval_10]
    have hEq : sI = sG := (RegCorr.id_rel sG sI).mp hR
    subst hEq
    rfl
  invNext_ok := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  out_pairs := fun _ => .direct (by simp)
  reg_pairs := fun _ => .direct (by simp)
  inv_pair := .refl rfl

theorem toggle_aig_traceEquiv :
    TraceEquiv toggleGold toggleImpl rfl rfl
      (fun sG sI => (RegCorr.id 1).Rel sG sI ∧ True) :=
  aig_stepMiter_implies_traceEquiv (gold := toggleGold) (impl := toggleImpl)
    (RegCorr.id 1) (fun _ _ => True) toggleAigBridge toggleFullMiter_equiv

theorem toggle_impl_trace_values :
    (List.range 4).map (fun t =>
      (runTrace toggleImpl (Bits.zero 1) (fun _ _ => true) t).2 0) =
    [false, true, false, true] := by
  decide

/-! ## 3. 2-Instance + 1-Peripheral Composed System (`compose_reuse_identical`) -/

/-- Shared submodule interface for replicated cores: `nIn = 2` (`[core_id, en]`),
`nOut = 1` (`[pulse]`). -/
abbrev coreIface : BlackboxIface := ⟨2, 1⟩

/-- Peripheral submodule interface: `nIn = 2` (`[pulse0, pulse1]`), `nOut = 1` (`[agg]`). -/
abbrev periphIface : BlackboxIface := ⟨2, 1⟩

/-- Slot interface map for `2` replicated cores + `1` peripheral (`k = 3`). -/
abbrev sysIfaces : Fin (2 + 1) → BlackboxIface
  | ⟨0, _⟩ => coreIface
  | ⟨1, _⟩ => coreIface
  | ⟨2, _⟩ => periphIface

/-- Golden core: toggles its 1-bit state when `en && core_id` is high; outputs `state`. -/
abbrev coreGold : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => st 0 ^^ (inp 0 && inp 1)
  outFn := fun _ st => fun _ => st 0

/-- Implementation core: uses an inverted flip-flop (`stInv = !st`) with identical I/O. -/
abbrev coreImpl : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => !((!st 0) ^^ (inp 0 && inp 1))
  outFn := fun _ st => fun _ => !(st 0)

abbrev coreCorr : RegCorr 1 1 where
  bitMap _ := .goldBit 0 true

/-- Prove core equivalence ONCE for all `core_id` / `en` inputs. -/
theorem core_stepMiter_once :
    StepMiterHolds coreGold coreImpl rfl rfl coreCorr.Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have h0 : sI 0 = !(sG 0) := by simpa [RegCorr.Rel, coreCorr] using hR.1 0
  refine ⟨?_, ⟨?_, trivial⟩, trivial⟩
  · funext j
    have hj : (j : Fin 1) = 0 := fin1_eq j
    subst hj
    simp [h0]
  · intro i
    have hi : (i : Fin 1) = 0 := fin1_eq i
    subst hi
    simp [inpI, h0]

/-- Golden peripheral: 1-bit sticky latch `seen`, combinational output `p0 || p1 || seen`. -/
abbrev periphGold : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => st 0 || inp 0 || inp 1
  outFn := fun inp st => fun _ => st 0 || inp 0 || inp 1

/-- Implementation peripheral: equivalent De Morgan rewrite. -/
abbrev periphImpl : SeqCircuit where
  nIn := 2
  nOut := 1
  nReg := 1
  nextState := fun inp st => fun _ => !(!st 0 && !(inp 0 || inp 1))
  outFn := fun inp st => fun _ => !(!st 0 && !(inp 0 || inp 1))

theorem periph_stepMiter :
    StepMiterHolds periphGold periphImpl rfl rfl (RegCorr.id 1).Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hEq : sI = sG := (RegCorr.id_rel sG sI).mp hR
  subst hEq
  refine ⟨?_, ?_, trivial⟩
  · funext j
    have hj : (j : Fin 1) = 0 := fin1_eq j
    subst hj
    dsimp [inpI]; cases sI 0 <;> cases inp 0 <;> cases inp 1 <;> rfl
  · rw [RegCorr.id_rel]
    funext i
    have hi : (i : Fin 1) = 0 := fin1_eq i
    subst hi
    dsimp [inpI]; cases sI 0 <;> cases inp 0 <;> cases inp 1 <;> rfl

/-- Glue circuit wiring `core0` (`core_id = false`), `core1` (`core_id = true`), and
feeding both core pulses combinationally into `periph`, returning `periph`'s output. -/
abbrev sysGlue : GlueCircuit 3 sysIfaces where
  nIn := 1
  nOut := 1
  nReg := 0
  nextState := fun _ gSt _ => gSt
  outFn := fun _ _ subOut => fun _ => subOut 2 0
  subInFn := fun inp _ subOut s i =>
    match s.val with
    | 0 => if i.val = 0 then false else inp 0
    | 1 => if i.val = 0 then true else inp 0
    | _ => if i.val = 0 then subOut 0 0 else subOut 1 0

abbrev sysSubDep : SubDepFn 3 sysIfaces
  | ⟨0, _⟩, _, _ => false
  | ⟨1, _⟩, _, _ => false
  | ⟨2, _⟩, _, _ => true

abbrev sysGlueDep : GlueDepFn 3 sysIfaces
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, _ => true
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, _ => true
  | _, _, _, _ => false

abbrev sysRank : Port 3 sysIfaces → Nat
  | .subIn ⟨0, _⟩ _ => 0
  | .subIn ⟨1, _⟩ _ => 0
  | .subOut ⟨0, _⟩ _ => 0
  | .subOut ⟨1, _⟩ _ => 0
  | .subIn ⟨2, _⟩ _ => 1
  | .subOut ⟨2, _⟩ _ => 2

theorem sysPortAcyclic : PortAcyclic sysSubDep sysGlueDep sysRank := by
  intro p1 p2 hed
  cases hed with
  | @sub s i j h =>
    rcases s with ⟨sv, hs⟩
    change sv < 3 at hs
    have hi : i.val < (sysIfaces ⟨sv, hs⟩).nIn := i.isLt
    have hj : j.val < (sysIfaces ⟨sv, hs⟩).nOut := j.isLt
    rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
    match sv with
    | 0 | 1 => simp at h
    | 2 =>
      change iv < 2 at hi; change jv < 1 at hj
      match iv, jv with
      | 0, 0 | 1, 0 => decide +revert
      | _ + 2, _ | _, _ + 1 => omega
    | _ + 3 => omega
  | @glue s j s' i h =>
    rcases s with ⟨sv, hs⟩; rcases s' with ⟨sv', hs'⟩
    change sv < 3 at hs; change sv' < 3 at hs'
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match sv, sv' with
    | 0, 2 =>
      change jv < 1 at hj; change iv < 2 at hi
      match jv, iv with
      | 0, 0 => decide +revert
      | 0, 1 => simp at h
      | _ + 1, _ | _, _ + 2 => omega
    | 1, 2 =>
      change jv < 1 at hj; change iv < 2 at hi
      match jv, iv with
      | 0, 1 => decide +revert
      | 0, 0 => simp at h
      | _ + 1, _ | _, _ + 2 => omega
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 =>
      dsimp [sysGlueDep] at h; cases h
    | 2, 2 =>
      change jv < 1 at hj; change iv < 2 at hi
      match jv, iv with
      | 0, 0 | 0, 1 => dsimp [sysGlueDep] at h; cases h
      | _ + 1, _ | _, _ + 2 => omega
    | _ + 3, _ | _, _ + 3 => omega

abbrev mkSys (core : SeqCircuit) (hInC : core.nIn = 2) (hOutC : core.nOut = 1)
    (hCoreConst : ∀ inp1 inp2 st, core.outFn inp1 st = core.outFn inp2 st)
    (periph : SeqCircuit) (hInP : periph.nIn = 2) (hOutP : periph.nOut = 1)
    (hRespP : RespectsOutDeps periph (iface := periphIface) hInP hOutP (sysSubDep 2)) :
    HierSystem 3 sysIfaces where
  glue := sysGlue
  subs s := match s.val with | 0 => core | 1 => core | _ => periph
  subInOk s := by
    rcases s with ⟨sv, hs⟩
    match sv with | 0 | 1 => exact hInC | 2 => exact hInP | _ + 3 => omega
  subOutOk s := by
    rcases s with ⟨sv, hs⟩
    match sv with | 0 | 1 => exact hOutC | 2 => exact hOutP | _ + 3 => omega
  subDep := sysSubDep
  glueDep := sysGlueDep
  rank := sysRank
  acyclic := sysPortAcyclic
  subRespects s := by
    rcases s with ⟨sv, hs⟩
    match sv with
    | 0 | 1 =>
      intro j inp1 inp2 st _
      exact congrFun (hCoreConst _ _ st) _
    | 2 => exact hRespP
    | _ + 3 => omega
  glueRespects := by
    intro s' i inp gSt out1 out2 h
    rcases s' with ⟨sv', hs'⟩
    match sv' with
    | 0 | 1 =>
      rcases i with ⟨iv, hi⟩
      change iv < 2 at hi
      match iv with | 0 | 1 => rfl | _ + 2 => omega
    | 2 =>
      rcases i with ⟨iv, hi⟩
      change iv < 2 at hi
      match iv with
      | 0 => simp [h 0 0 rfl]
      | 1 => simp [h 1 0 rfl]
      | _ + 2 => omega
    | _ + 3 => omega

abbrev sysGold : HierSystem 3 sysIfaces :=
  mkSys coreGold rfl rfl (fun _ _ _ => rfl)
    periphGold rfl rfl
    (fun j inp1 inp2 st h => by
      have hj : (j : Fin 1) = 0 := fin1_eq j
      subst hj
      simp [h 0 (by decide), h 1 (by decide)])

abbrev sysImpl : HierSystem 3 sysIfaces :=
  mkSys coreImpl rfl rfl (fun _ _ _ => rfl)
    periphImpl rfl rfl
    (fun j inp1 inp2 st h => by
      have hj : (j : Fin 1) = 0 := fin1_eq j
      subst hj
      simp [h 0 (by decide), h 1 (by decide)])

theorem sys_glue_stepMiter :
    GlueStepMiterHolds sysGold.glue sysImpl.glue rfl rfl
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) := by
  intro inp gStG gStI subOut inpI _ _ _ _
  refine ⟨rfl, trivial, trivial, fun s => ⟨rfl, trivial⟩⟩

theorem sub_nReg_eq1 (core periph : SeqCircuit) (hC : core.nReg = 1) (hP : periph.nReg = 1)
    (s : Fin 3) :
    (match s.val with | 0 => core | 1 => core | _ => periph).nReg = 1 := by
  rcases s with ⟨sv, hs⟩
  change sv < 3 at hs
  match sv with | 0 | 1 => exact hC | 2 => exact hP | _ + 3 => omega

abbrev sysCoreR (s : Fin 3) (stGs : Bits (sysGold.subs s).nReg)
    (stIs : Bits (sysImpl.subs s).nReg) : Prop :=
  coreCorr.Rel
    (Bits.cast (sub_nReg_eq1 coreGold periphGold rfl rfl s) stGs)
    (Bits.cast (sub_nReg_eq1 coreImpl periphImpl rfl rfl s) stIs)

abbrev sysOtherR (s : Fin 3) (stGs : Bits (sysGold.subs s).nReg)
    (stIs : Bits (sysImpl.subs s).nReg) : Prop :=
  if s.val = 2 then
    (RegCorr.id 1).Rel
      (Bits.cast (sub_nReg_eq1 coreGold periphGold rfl rfl s) stGs)
      (Bits.cast (sub_nReg_eq1 coreImpl periphImpl rfl rfl s) stIs)
  else True

theorem composed_sys_traceEquiv :
    TraceEquiv (composeCircuit sysGold) (composeCircuit sysImpl) rfl rfl
      (fun stG stI =>
        ProdStateRel sysGold sysImpl (fun _ _ => True)
          (fun s stGs stIs =>
            if _h : s.val < 2 then sysCoreR s stGs stIs
            else sysOtherR s stGs stIs) stG stI ∧
        ProdStateRel sysGold sysImpl (fun _ _ => True)
          (fun s _ _ => if _h : s.val < 2 then True else True) stG stI) := by
  have h := compose_reuse_identical (nRep := 2) (nOther := 1)
    sysGold sysImpl rfl rfl coreIface coreGold coreImpl
    rfl rfl rfl rfl
    (fun s h => by
      have hsv : s.val = 0 ∨ s.val = 1 := by omega
      rcases s with ⟨sv, hs⟩; dsimp at hsv
      rcases hsv with rfl | rfl <;> rfl)
    (fun s h => by
      have hsv : s.val = 0 ∨ s.val = 1 := by omega
      rcases s with ⟨sv, hs⟩; dsimp at hsv
      rcases hsv with rfl | rfl <;> rfl)
    (fun s h => by
      have hsv : s.val = 0 ∨ s.val = 1 := by omega
      rcases s with ⟨sv, hs⟩; dsimp at hsv
      rcases hsv with rfl | rfl <;> rfl)
    coreCorr.Rel (fun _ _ => True) (fun _ => True)
    core_stepMiter_once (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => True) (fun _ _ => True)
    sysOtherR
    (fun _ _ _ => True) (fun _ _ => True)
    (fun s h => by
      have hs : s.val = 2 := by omega
      rcases s with ⟨sv, hsv⟩; dsimp at hs; subst hs
      intro inp stGs stIs inpI hAG hAI hR hI
      dsimp only [sysOtherR, ↓reduceIte, Bits.cast_rfl] at hR
      have hp := periph_stepMiter inp stGs stIs hAG hAI hR hI
      refine ⟨hp.1, ?_, hp.2.2⟩
      dsimp only [sysOtherR, ↓reduceIte, Bits.cast_rfl]
      exact hp.2.1)
    (fun s _ _ _ _ => by
      match s with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact trivial
      | ⟨_ + 3, _⟩ => omega)
    (fun s _ _ _ _ => by
      match s with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact trivial
      | ⟨_ + 3, _⟩ => omega)
    (by
      intro inp gStG gStI subOut inpI _ _ _ _
      refine ⟨rfl, trivial, trivial, fun s => ⟨rfl, by dsimp; split <;> trivial⟩⟩)
  simpa only [sysCoreR, Bits.cast_rfl] using h

abbrev sysGoldS0 : Bits (composeCircuit sysGold).nReg := Bits.zero _
abbrev sysImplS0 : Bits (composeCircuit sysImpl).nReg := fun idx => idx.val < 2
abbrev sysTr (_t : Nat) : Bits (composeCircuit sysGold).nIn := fun _ => true

theorem sys_nonvacuous_trace (t : Nat) :
    (runTrace (composeCircuit sysImpl) sysImplS0 sysTr t).2 =
      (runTrace (composeCircuit sysGold) sysGoldS0 sysTr t).2 := by
  have h := composed_sys_traceEquiv sysGoldS0 sysImplS0
    ⟨trivial, fun s => by
      rcases s with ⟨sv, hs⟩; change sv < 3 at hs
      match sv with | 0 | 1 | 2 => trivial | _ + 3 => omega⟩
    ⟨trivial, fun s => by
      rcases s with ⟨sv, hs⟩; change sv < 3 at hs
      match sv with | 0 | 1 | 2 => trivial | _ + 3 => omega⟩
    (by
      refine ⟨⟨trivial, fun s => ?_⟩, ⟨trivial, fun s => ?_⟩⟩
      · rcases s with ⟨sv, hs⟩
        change sv < 3 at hs
        match sv with
        | 0 =>
          simp only [sysCoreR]
          refine ⟨fun i => ?_, trivial⟩
          have hi : (i : Fin 1) = 0 := fin1_eq i
          subst hi
          simp [sysImplS0, sysGoldS0, unpackSub, prefixSum, Bits.zero]
        | 1 =>
          simp only [sysCoreR]
          refine ⟨fun i => ?_, trivial⟩
          have hi : (i : Fin 1) = 0 := fin1_eq i
          subst hi
          simp [sysImplS0, sysGoldS0, unpackSub, prefixSum, Bits.zero]
        | 2 =>
          simp only [show ¬ ((2 : Nat) < 2) by omega, ↓reduceIte, sysOtherR]
          rw [RegCorr.id_rel]
          funext j
          have hj : (j : Fin 1) = 0 := fin1_eq j
          subst hj
          simp [sysImplS0, sysGoldS0, unpackSub, prefixSum, Bits.zero]
        | _ + 3 => omega
      · rcases s with ⟨sv, hs⟩; change sv < 3 at hs
        match sv with | 0 | 1 | 2 => trivial | _ + 3 => omega)
    sysTr
    (fun _ => ⟨trivial, fun s => by
      rcases s with ⟨sv, hs⟩; change sv < 3 at hs
      match sv with | 0 | 1 | 2 => exact trivial | _ + 3 => omega⟩)
    (fun _ => ⟨trivial, fun s => by
      rcases s with ⟨sv, hs⟩; change sv < 3 at hs
      match sv with | 0 | 1 | 2 => exact trivial | _ + 3 => omega⟩)
    t
  dsimp at h
  exact h

theorem sysGold_nIn : (composeCircuit sysGold).nIn = 1 := rfl
theorem sysGold_nOut : (composeCircuit sysGold).nOut = 1 := rfl
theorem sysGold_nReg : (composeCircuit sysGold).nReg = 3 := rfl

private theorem sysGold_out (inp : Bits 1) (st : Bits 3) :
    Bits.cast sysGold_nOut
      ((composeCircuit sysGold).outFn (Bits.cast sysGold_nIn.symm inp)
        (Bits.cast sysGold_nReg.symm st)) 0 =
      (st 2 || st 0 || st 1) := by
  let inpG : Bits sysGold.glue.nIn := Bits.cast sysGold_nIn.symm inp
  let stG : Bits (composeCircuit sysGold).nReg := Bits.cast sysGold_nReg.symm st
  let gSt := unpackGlue (fun s => (sysGold.subs s).nReg) sysGold.glue.nReg stG
  let sSt := unpackSub (fun s => (sysGold.subs s).nReg) sysGold.glue.nReg stG
  change sysSubOut sysGold inpG gSt sSt 2 0 = _
  rw [sysSubOut_eq]
  change periphGold.outFn (Bits.cast _ (sysSubIn sysGold inpG gSt sSt 2)) (sSt 2) 0 = _
  dsimp only [periphGold, Bits.cast]
  rw [sysSubIn_eq, sysSubIn_eq]
  dsimp only [sysGlue]
  rw [sysSubOut_eq, sysSubOut_eq]
  change (sSt 2 0 || coreGold.outFn _ (sSt 0) 0 || coreGold.outFn _ (sSt 1) 0) = _
  dsimp only [coreGold]
  simp only [sSt, stG, unpackSub, prefixSum, Bits.cast, Fin.cast]
  rfl

private theorem sysGold_next (inp : Bits 1) (st : Bits 3) :
    Bits.cast sysGold_nReg
      ((composeCircuit sysGold).nextState (Bits.cast sysGold_nIn.symm inp)
        (Bits.cast sysGold_nReg.symm st)) =
      fun idx : Fin 3 => match idx.val with
        | 0 => st 0
        | 1 => st 1 ^^ inp 0
        | _ => st 2 || st 0 || st 1 := by
  let inpG : Bits sysGold.glue.nIn := Bits.cast sysGold_nIn.symm inp
  let stG : Bits (composeCircuit sysGold).nReg := Bits.cast sysGold_nReg.symm st
  let gSt := unpackGlue (fun s => (sysGold.subs s).nReg) sysGold.glue.nReg stG
  let sSt := unpackSub (fun s => (sysGold.subs s).nReg) sysGold.glue.nReg stG
  have hSubIn0 : sysSubIn sysGold inpG gSt sSt 0 =
      fun i => if i.val = 0 then false else inp 0 := by
    funext i
    rcases i with ⟨iv, hi⟩
    change iv < 2 at hi
    rw [sysSubIn_eq]
    match iv with | 0 | 1 => rfl | _ + 2 => omega
  have hSubIn1 : sysSubIn sysGold inpG gSt sSt 1 =
      fun i => if i.val = 0 then true else inp 0 := by
    funext i
    rcases i with ⟨iv, hi⟩
    change iv < 2 at hi
    rw [sysSubIn_eq]
    match iv with | 0 | 1 => rfl | _ + 2 => omega
  have hSubIn2 : sysSubIn sysGold inpG gSt sSt 2 =
      fun i => if i.val = 0 then st 0 else st 1 := by
    funext i
    rcases i with ⟨iv, hi⟩
    change iv < 2 at hi
    rw [sysSubIn_eq]
    match iv with
    | 0 =>
      change sysSubOut sysGold inpG gSt sSt 0 0 = _
      rw [sysSubOut_eq]
      change coreGold.outFn _ (sSt 0) 0 = _
      simp only [coreGold, sSt, stG, unpackSub, prefixSum, Bits.cast, Fin.cast]
      rfl
    | 1 =>
      change sysSubOut sysGold inpG gSt sSt 1 0 = _
      rw [sysSubOut_eq]
      change coreGold.outFn _ (sSt 1) 0 = _
      simp only [coreGold, sSt, stG, unpackSub, prefixSum, Bits.cast, Fin.cast]
      rfl
    | _ + 2 => omega
  have hSubs :
      (fun s => (sysGold.subs s).nextState
        (Bits.cast (sysGold.subInOk s).symm (sysSubIn sysGold inpG gSt sSt s)) (sSt s)) =
      (fun s : Fin 3 => match s.val with
        | 0 => fun _ => st 0
        | 1 => fun _ => st 1 ^^ inp 0
        | _ => fun _ => st 2 || st 0 || st 1) := by
    funext s
    rcases s with ⟨sv, hs⟩
    change sv < 3 at hs
    match sv with
    | 0 =>
      funext j
      change coreGold.nextState (Bits.cast _ (sysSubIn sysGold inpG gSt sSt 0)) (sSt 0) j = _
      rw [hSubIn0]
      simp [coreGold, sSt, stG, unpackSub, prefixSum, Bits.cast, Fin.cast]
    | 1 =>
      funext j
      change coreGold.nextState (Bits.cast _ (sysSubIn sysGold inpG gSt sSt 1)) (sSt 1) j = _
      rw [hSubIn1]
      simp only [coreGold, sSt, stG, unpackSub, prefixSum, Bits.cast, Fin.cast]
      rfl
    | 2 =>
      funext j
      change periphGold.nextState (Bits.cast _ (sysSubIn sysGold inpG gSt sSt 2)) (sSt 2) j = _
      rw [hSubIn2]
      simp only [periphGold, sSt, stG, unpackSub, prefixSum, Bits.cast, Fin.cast]
      rfl
    | _ + 3 => omega
  funext idx
  rcases idx with ⟨iv, hi⟩
  change packState (fun s => (sysGold.subs s).nReg) sysGold.glue.nReg gSt
    (fun s => (sysGold.subs s).nextState
      (Bits.cast (sysGold.subInOk s).symm (sysSubIn sysGold inpG gSt sSt s)) (sSt s))
    ⟨iv, hi⟩ = _
  rw [hSubs]
  match iv with
  | 0 | 1 | 2 => simp [packState, readPacked, prefixSum]
  | _ + 3 => omega

theorem sys_gold_trace_values :
    (List.range 4).map (fun t =>
      Bits.cast sysGold_nOut (runTrace (composeCircuit sysGold) sysGoldS0 sysTr t).2 0) =
    [false, true, true, true] := by
  have h0 : Bits.cast sysGold_nReg (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 0) =
      fun (_ : Fin 3) => false := rfl
  have hInp : ∀ t, sysTr t = Bits.cast sysGold_nIn.symm (fun (_ : Fin 1) => true) := fun _ => rfl
  have hSt : ∀ st : Bits (composeCircuit sysGold).nReg,
      st = Bits.cast sysGold_nReg.symm (Bits.cast sysGold_nReg st) := fun _ => rfl
  have h1 : Bits.cast sysGold_nReg (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 1) =
      fun idx : Fin 3 => idx.val == 1 := by
    rw [stateAt_succ, hInp 0, hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 0), h0,
        sysGold_next]
    funext idx; rcases idx with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl | _ + 3 => omega
  have h2 : Bits.cast sysGold_nReg (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 2) =
      fun idx : Fin 3 => idx.val == 2 := by
    rw [stateAt_succ, hInp 1, hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 1), h1,
        sysGold_next]
    funext idx; rcases idx with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl | _ + 3 => omega
  have h3 : Bits.cast sysGold_nReg (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 3) =
      fun idx : Fin 3 => idx.val == 1 || idx.val == 2 := by
    rw [stateAt_succ, hInp 2, hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 2), h2,
        sysGold_next]
    funext idx; rcases idx with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl | _ + 3 => omega
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, runTrace_snd]
  rw [hInp 0,
      hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 0), h0,
      hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 1), h1,
      hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 2), h2,
      hSt (stateAt (composeCircuit sysGold) sysGoldS0 sysTr 3), h3,
      sysGold_out, sysGold_out, sysGold_out, sysGold_out]
  rfl

theorem sys_impl_trace_values :
    (List.range 4).map (fun t =>
      Bits.cast sysGold_nOut (runTrace (composeCircuit sysImpl) sysImplS0 sysTr t).2 0) =
    [false, true, true, true] := by
  rw [← sys_gold_trace_values]
  congr 1; funext t
  exact congrFun (congrArg (Bits.cast sysGold_nOut) (sys_nonvacuous_trace t)) 0

/-! ## 4. `#print axioms` Audit (`<= std3`, `0` sorry / unsafe) -/

#assert_std3 LeanQbe.T.Examples.Cec.Seq.stepMiter_implies_traceEquiv
#assert_std3 LeanQbe.T.Examples.Cec.Seq.shard_equiv_of_all_outputs
#assert_std3 LeanQbe.T.Examples.Cec.Seq.aig_stepMiter_implies_traceEquiv
#assert_std3 LeanQbe.T.Examples.Cec.Seq.compose_equiv
#assert_std3 LeanQbe.T.Examples.Cec.Seq.compose_reuse_identical
#assert_std3 counter_traceEquiv
#assert_std3 toggle_aig_traceEquiv
#assert_std3 composed_sys_traceEquiv

end

end LeanQbeTest.T.CecSeqModelTest
