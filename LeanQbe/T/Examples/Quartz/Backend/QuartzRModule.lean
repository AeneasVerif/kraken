/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.FieldCompose
public import LeanQbe.T.Examples.Cec.Seq.RModule
public import LeanQbe.T.Examples.Cec.Seq.RModuleAg
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec

/-!
# Quartz ↔ `Cec.Seq.RModule` ↔ Structural Netlist Compositional Bridge
  (`Quartz.Backend.QuartzRModule`)

Connects typed `Quartz` sequential specifications (`QSeqModule`) into `Cec.Seq.RModule`
alongside structural gate-level netlists (`Cec.Netlist.LoweredCircuit`) (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.Hier
open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Automatic AIG Field-Mask Extraction for `AigerSeq` & `QSeqModule` -/

/-- Boolean `awaitDep` matrix extracted from a `computeSubFieldMasks` mask array. -/
def maskAwaitDep (nOutF nInF : Nat) (masks : Array Nat) : Fin nOutF → Fin nInF → Bool :=
  fun gIdx fIdx => (masks.getD gIdx.val 0).testBit fIdx.val

/-- Reindex a `PortLayout m` along `h : m = n`. -/
def PortLayout.cast {m n : Nat} (h : m = n) (pl : PortLayout m) : PortLayout n :=
  h ▸ pl

end

public section

private theorem aig_wf_of_aigerSeq_wf {g : AigerSeq} (hwf : g.Wf) : g.toAig.Wf := fun i hi =>
  let hw := hwf.ands_wf i hi
  ⟨hw.1, hw.2.1⟩

private theorem foldl_lor_sub (lits : Array UInt32) (nodeMasks : Array Nat)
    (start width acc : Nat) (k : Nat) (hk : k < width) :
    SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
      ((List.range width).foldl (fun a m =>
        a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) acc) := by
  let step := fun a m => a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0
  have hMono : ∀ (xs : List Nat) (a0 : Nat), SubsetMask a0 (xs.foldl step a0) := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
      intro a0 b hb; exact ih _ b (by rw [Nat.testBit_or, hb, Bool.true_or])
  have hMem : ∀ (xs : List Nat) (a0 : Nat), k ∈ xs →
      SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
        (xs.foldl step a0) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro a0 h
      rcases List.mem_cons.mp h with rfl | hmem
      · intro b hb; exact hMono xs _ b (by rw [Nat.testBit_or, hb, Bool.or_true])
      · exact ih _ hmem
  exact hMem (List.range width) acc (List.mem_range.mpr hk)

/-- Automatic soundness of `Hier.computeSubFieldMasks` on any well-formed `AigerSeq`. -/
theorem aigerSeq_subFieldMasks_respectsField {g : AigerSeq} (hwf : g.Wf)
    (inLayout : PortLayout g.I) (outLayout : PortLayout g.O) :
    let masks := computeSubFieldMasks g.toAig inLayout outLayout g.outs
    RespectsFieldOutDeps (g.toSeqCircuit []) (iface := ⟨g.I, g.O⟩) rfl rfl inLayout outLayout
      (maskAwaitDep outLayout.fields.size inLayout.fields.size masks) := by
  intro masks gIdx inp₁ inp₂ st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  let sp := outLayout.fields[gIdx]
  let k := j.val - sp.offset
  have hkLt : k < sp.width := Nat.sub_lt_left_of_lt_add hjCont.1 hjCont.2
  have hjEq : sp.offset + k = j.val := Nat.add_sub_of_le hjCont.1
  let nodeMasks := computeAigFieldMasks g.toAig (subAtomField inLayout)
  have hSub0 := foldl_lor_sub g.outs nodeMasks sp.offset sp.width 0 k hkLt
  rw [hjEq] at hSub0
  have hMaskGet : masks.getD gIdx.val 0 =
      (List.range sp.width).foldl (fun acc m =>
        acc ||| nodeMasks.getD ((g.outs.getD (sp.offset + m) 0) >>> 1).toNat 0) 0 := by
    dsimp only [masks, computeSubFieldMasks, nodeMasks, sp]
    rw [array_ofFn_getD_lt _ _ gIdx.isLt]
  have hSub : SubsetMask (nodeMasks.getD ((g.outs.getD j.val 0) >>> 1).toNat 0)
      (masks.getD gIdx.val 0) := hMaskGet.symm ▸ hSub0
  dsimp only [AigerSeq.toSeqCircuit, AigerSeq.evalLit, Bits.cast, Fin.cast]
  refine evalLit_agree_of_mask (aig_wf_of_aigerSeq_wf hwf) (subAtomField inLayout)
    (masks.getD gIdx.val 0) (AigerSeq.aigEnv inp₁ st) (AigerSeq.aigEnv inp₂ st) ?_
    (g.outs.getD j.val 0) hSub
  intro a ha1 _ hMatch
  by_cases haIn : 1 ≤ a ∧ a - 1 < g.I
  · have hIf : subAtomField inLayout a = some (ownerField inLayout ⟨a - 1, haIn.2⟩).val := by
      dsimp only [subAtomField]; simp only [haIn, and_self, ↓reduceDIte]
    rw [hIf] at hMatch
    let iBit : Fin g.I := ⟨a - 1, haIn.2⟩
    have hBitEq : inp₁ iBit = inp₂ iBit :=
      hAgree (ownerField inLayout iBit) hMatch iBit (ownerField_contains inLayout iBit)
    have haLe : 1 ≤ a ∧ a ≤ g.I :=
      ⟨ha1, Nat.sub_add_cancel ha1 ▸ Nat.succ_le_of_lt haIn.2⟩
    dsimp only [AigerSeq.aigEnv]; simp only [haLe, and_self, ↓reduceDIte]; exact hBitEq
  · have hNotLe : ¬ (1 ≤ a ∧ a ≤ g.I) := fun h =>
      haIn ⟨h.1, Nat.sub_one_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one h.1) h.2⟩
    dsimp only [AigerSeq.aigEnv]; simp only [hNotLe, ↓reduceDIte]

private theorem respectsField_of_aiger_eq {nIn nReg nOut : Nat} {c : SeqCircuit}
    (hCI : c.nIn = nIn) (hCO : c.nOut = nOut)
    (g : AigerSeq) (hWf : g.Wf) (hI : g.I = nIn) (hL : g.L = nReg) (hO : g.O = nOut)
    (hEq : g.toSeqCircuit [] = c)
    (inL : PortLayout nIn) (outL : PortLayout nOut) :
    let masks := computeSubFieldMasks g.toAig (PortLayout.cast hI.symm inL)
      (PortLayout.cast hO.symm outL) g.outs
    RespectsFieldOutDeps c (iface := ⟨nIn, nOut⟩) hCI hCO inL outL
      (fun gIdx fIdx => (masks.getD gIdx.val 0).testBit fIdx.val) := by
  rcases g with ⟨gI, gL, gO, gA, gLN, gLR, gOuts, gAnds⟩
  dsimp only at hI hL hO hEq hWf
  subst hI hL hO hEq
  exact aigerSeq_subFieldMasks_respectsField hWf inL outL

/-- Automatic soundness of `Hier.computeSubFieldMasks` on `compileQSeqToAigSeq m = some g`. -/
theorem quartz_subFieldMasks_respectsField {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    (inLayout : PortLayout [In.size].sum) (outLayout : PortLayout [Out.size].sum) :
    let hSnd := compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
    let inLG : PortLayout g.I := PortLayout.cast hSnd.2.1.symm inLayout
    let outLG : PortLayout g.O := PortLayout.cast hSnd.2.2.2.1.symm outLayout
    let masks := computeSubFieldMasks g.toAig inLG outLG g.outs
    RespectsFieldOutDeps ((flattenQSeq m).toSeqCircuit [])
      (iface := ⟨[In.size].sum, [Out.size].sum⟩) rfl rfl inLayout outLayout
      (fun gIdx fIdx => (masks.getD gIdx.val 0).testBit fIdx.val) :=
  let hSnd := compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  respectsField_of_aiger_eq rfl rfl g hSnd.1 hSnd.2.1 hSnd.2.2.1 hSnd.2.2.2.1 (hSnd.2.2.2.2.2 [])
    inLayout outLayout

end

@[expose] public section

/-- Lift a compiled `QSeqModule` into `Cec.Seq.RModule` with AIG-extracted `awaitDep`. -/
def RModule.ofQuartz {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    (inLayout : PortLayout [In.size].sum) (outLayout : PortLayout [Out.size].sum)
    (guarantee : Bits [In.size].sum → Bits [State.size].sum → Bits [Out.size].sum → Prop :=
      fun _ _ _ => True) : RModule :=
  let hSnd := compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  let inLG : PortLayout g.I := PortLayout.cast hSnd.2.1.symm inLayout
  let outLG : PortLayout g.O := PortLayout.cast hSnd.2.2.2.1.symm outLayout
  let masks := computeSubFieldMasks g.toAig inLG outLG g.outs
  RModule.ofSeqCircuit ((flattenQSeq m).toSeqCircuit []) inLayout outLayout
    (fun gIdx fIdx => (masks.getD gIdx.val 0).testBit fIdx.val)
    (quartz_subFieldMasks_respectsField m hwf hc inLayout outLayout)
    guarantee

/-- Lift a lowered structural netlist with an explicit `initOk` reset predicate into
`Cec.Seq.SeqCircuit`. -/
def loweredWithInitOk (lc : LoweredCircuit)
    (initOk : Bits lc.elabNet.flops.size → Prop) : SeqCircuit :=
  { lc.toSeqCircuit with initOk := initOk }

/-- Single-latch reset refinement check against a gold Quartz `LatchReset`. -/
def checkLatchResetRefines (rImpl rGold : LatchReset) : Bool :=
  LatchReset.casesOn rGold (rImpl == .zero) (rImpl == .one) true

/-- Decidable hardware-vs-Quartz reset compatibility checker across all latches. -/
def checkNetlistQuartzResetCompat (g : AigerSeq) (lc : LoweredCircuit) : Bool :=
  (lc.elabNet.flops.size == g.L) &&
  (List.finRange lc.elabNet.flops.size).all fun j =>
    checkLatchResetRefines
      (lc.elabNet.inferredLatchResets.getD j.val .undef)
      (g.latchReset.getD j.val .undef)

/-- Lift `loweredWithInitOk lc initOk` into `Cec.Seq.RModule` using AIG-extracted field masks. -/
def RModule.ofLoweredNetlistInit (lc : LoweredCircuit) (hwf : lc.aig.Wf)
    (initOk : Bits lc.elabNet.flops.size → Prop)
    (inLayout : PortLayout lc.elabNet.piIds.size) (outLayout : PortLayout lc.elabNet.poSigs.size)
    (guarantee : Bits lc.elabNet.piIds.size → Bits lc.elabNet.flops.size →
      Bits lc.elabNet.poSigs.size → Prop := fun _ _ _ => True) : RModule :=
  let masks := computeSubFieldMasks lc.aig inLayout outLayout lc.outLits
  RModule.ofSeqCircuit (loweredWithInitOk lc initOk) inLayout outLayout
    (maskAwaitDep outLayout.fields.size inLayout.fields.size masks)
    (subFieldMasks_respectsField (nl := lc.elabNet) (g := lc.aig)
      (nextLits := lc.nextLits) (outLits := lc.outLits) hwf
      (iface := ⟨lc.elabNet.piIds.size, lc.elabNet.poSigs.size⟩) rfl rfl inLayout outLayout)
    guarantee

end

public section

/-- Hardware initial-state predicate induced directly by `lc.elabNet.inferredLatchResets`. -/
def loweredHwInitOk (lc : LoweredCircuit) : Bits lc.elabNet.flops.size → Prop :=
  let resets := lc.elabNet.inferredLatchResets
  fun s => ∀ j : Fin lc.elabNet.flops.size,
    LatchReset.casesOn (resets.getD j.val .undef) (s j = false) (s j = true) True

/-- Lift a `QSeqModule` directly with a user-supplied `awaitDep` and `RespectsFieldOutDeps`. -/
def RModule.ofQuartzDirect {In State Out : QType} (m : QSeqModule In State Out)
    (inLayout : PortLayout [In.size].sum) (outLayout : PortLayout [Out.size].sum)
    (awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool)
    (hResp : RespectsFieldOutDeps ((flattenQSeq m).toSeqCircuit [])
      (iface := ⟨[In.size].sum, [Out.size].sum⟩) rfl rfl inLayout outLayout awaitDep)
    (guarantee : Bits [In.size].sum → Bits [State.size].sum → Bits [Out.size].sum → Prop :=
      fun _ _ _ => True) : RModule :=
  RModule.ofSeqCircuit ((flattenQSeq m).toSeqCircuit []) inLayout outLayout awaitDep hResp guarantee

/-- Lift a lowered structural gate-level netlist (`LoweredCircuit`) into `Cec.Seq.RModule`. -/
def RModule.ofLoweredNetlist (lc : LoweredCircuit) (hwf : lc.aig.Wf)
    (inLayout : PortLayout lc.elabNet.piIds.size) (outLayout : PortLayout lc.elabNet.poSigs.size)
    (guarantee : Bits lc.elabNet.piIds.size → Bits lc.elabNet.flops.size →
      Bits lc.elabNet.poSigs.size → Prop := fun _ _ _ => True) : RModule :=
  let masks := computeSubFieldMasks lc.aig inLayout outLayout lc.outLits
  RModule.ofSeqCircuit lc.toSeqCircuit inLayout outLayout
    (maskAwaitDep outLayout.fields.size inLayout.fields.size masks)
    (subFieldMasks_respectsField (nl := lc.elabNet) (g := lc.aig)
      (nextLits := lc.nextLits) (outLits := lc.outLits) hwf
      (iface := ⟨lc.elabNet.piIds.size, lc.elabNet.poSigs.size⟩) rfl rfl inLayout outLayout)
    guarantee

end

@[expose] public section

/-- Convert `lc` to a `SeqCircuit` whose `initOk` is its actual hardware `inferredLatchResets`. -/
def loweredToSeqCircuitHwInit (lc : LoweredCircuit) : SeqCircuit :=
  { lc.toSeqCircuit with initOk := loweredHwInitOk lc }

/-- Lift `loweredToSeqCircuitHwInit lc` into `Cec.Seq.RModule` using AIG-extracted field masks. -/
def RModule.ofLoweredNetlistHwInit (lc : LoweredCircuit) (hwf : lc.aig.Wf)
    (inLayout : PortLayout lc.elabNet.piIds.size) (outLayout : PortLayout lc.elabNet.poSigs.size)
    (guarantee : Bits lc.elabNet.piIds.size → Bits lc.elabNet.flops.size →
      Bits lc.elabNet.poSigs.size → Prop := fun _ _ _ => True) : RModule :=
  let masks := computeSubFieldMasks lc.aig inLayout outLayout lc.outLits
  RModule.ofSeqCircuit (loweredToSeqCircuitHwInit lc) inLayout outLayout
    (maskAwaitDep outLayout.fields.size inLayout.fields.size masks)
    (subFieldMasks_respectsField (nl := lc.elabNet) (g := lc.aig)
      (nextLits := lc.nextLits) (outLits := lc.outLits) hwf
      (iface := ⟨lc.elabNet.piIds.size, lc.elabNet.poSigs.size⟩) rfl rfl inLayout outLayout)
    guarantee

end

public section

/-! ## 2. Leaf & Compositional Quartz ↔ Structural Netlist `RModule.Refines` Theorems (`<= std3`) -/

/-- When `g.I` and `g.O` are definitionally equal to `[In.size].sum` and `[Out.size].sum`,
`ofQuartz`'s `awaitDep` reduces directly to `computeSubFieldMasks`. -/
theorem ofQuartz_awaitDep_eq {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    (hI : g.I = [In.size].sum) (hO : g.O = [Out.size].sum)
    (inLayout : PortLayout [In.size].sum) (outLayout : PortLayout [Out.size].sum)
    (gIdx : Fin outLayout.fields.size) (fIdx : Fin inLayout.fields.size) :
    (RModule.ofQuartz m hwf hc inLayout outLayout).awaitDep gIdx fIdx =
      ((computeSubFieldMasks g.toAig (PortLayout.cast hI.symm inLayout)
          (PortLayout.cast hO.symm outLayout) g.outs).getD gIdx.val 0).testBit fIdx.val :=
  rfl

private theorem traceEquiv_replace_initOk {cG : SeqCircuit} {lc : LoweredCircuit}
    {hIn : lc.elabNet.piIds.size = cG.nIn} {hOut : lc.elabNet.poSigs.size = cG.nOut}
    {R : Bits cG.nReg → Bits lc.elabNet.flops.size → Prop}
    (initOk : Bits lc.elabNet.flops.size → Prop)
    (hTE : TraceEquiv cG lc.toSeqCircuit hIn hOut R) :
    TraceEquiv cG { lc.toSeqCircuit with initOk := initOk } hIn hOut R := by
  intro sG0 sI0 hIG _ hR tr trI hAG _ t
  have hStEq : ∀ k, stateAt { lc.toSeqCircuit with initOk := initOk } sI0 trI k =
      stateAt lc.toSeqCircuit sI0 trI k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [stateAt_succ, stateAt_succ, ih]
  have hRunEq : (runTrace { lc.toSeqCircuit with initOk := initOk } sI0 trI t).2 =
      (runTrace lc.toSeqCircuit sI0 trI t).2 := by
    rw [runTrace_snd, runTrace_snd, hStEq t]
  rw [hRunEq]
  exact hTE sG0 sI0 hIG trivial hR tr hAG (fun _ => trivial) t

/-- Lift a `TraceEquiv` between a Quartz `QSeqModule` and a lowered structural netlist
(with matching initial-state predicate `initOk`) to `RModule.Refines` (`<= std3`). -/
theorem loweredNetlist_refines_quartz_of_traceEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    {lc : LoweredCircuit} (hAigWf : lc.aig.Wf)
    (hIn : lc.elabNet.piIds.size = [In.size].sum)
    (hReg : lc.elabNet.flops.size = [State.size].sum)
    (hOut : lc.elabNet.poSigs.size = [Out.size].sum)
    (inLQ : PortLayout [In.size].sum) (outLQ : PortLayout [Out.size].sum)
    (inLN : PortLayout lc.elabNet.piIds.size) (outLN : PortLayout lc.elabNet.poSigs.size)
    (hTE : TraceEquiv ((flattenQSeq m).toSeqCircuit []) lc.toSeqCircuit hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG)) :
    let initN : Bits lc.elabNet.flops.size → Prop :=
      fun sI => ((flattenQSeq m).toSeqCircuit []).initOk (Bits.cast hReg sI)
    RModule.Refines
      (RModule.ofLoweredNetlistInit lc hAigWf initN inLN outLN)
      (RModule.ofQuartz m hwf hc inLQ outLQ)
      hIn hOut := by
  intro initN
  unfold RModule.ofLoweredNetlistInit RModule.ofQuartz
  exact RModule.ofSeqCircuit_refines_of_traceEquiv (traceEquiv_replace_initOk initN hTE)
    (fun _ _ _ h => nomatch h) (fun _ _ => trivial)
    (fun sI0 hInitI => ⟨Bits.cast hReg sI0, hInitI, rfl⟩)
    inLN outLN _ _ inLQ outLQ _ _

/-- Direct FRAIG-certified leaf bridge: `RModule.ofLoweredNetlistInit lc ⊑ RModule.ofQuartz m`. -/
theorem loweredNetlist_refines_quartz_of_fraig {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.size) (hReg : lc.elabNet.flops.size = State.size)
    (hOut : lc.elabNet.poSigs.size = Out.size)
    (hOutSz : lc.outLits.size = lc.elabNet.poSigs.size)
    (hNextSz : lc.nextLits.size = lc.elabNet.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        lc.aig (lc.outLits.toList ++ lc.nextLits.toList)) steps = true)
    (inLQ : PortLayout [In.size].sum) (outLQ : PortLayout [Out.size].sum)
    (inLN : PortLayout lc.elabNet.piIds.size) (outLN : PortLayout lc.elabNet.poSigs.size) :
    let hIn' : lc.elabNet.piIds.size = [In.size].sum := hIn.trans (sum_singleton In.size).symm
    let hReg' : lc.elabNet.flops.size = [State.size].sum :=
      hReg.trans (sum_singleton State.size).symm
    let hOut' : lc.elabNet.poSigs.size = [Out.size].sum := hOut.trans (sum_singleton Out.size).symm
    let initN : Bits lc.elabNet.flops.size → Prop :=
      fun sI => ((flattenQSeq m).toSeqCircuit []).initOk (Bits.cast hReg' sI)
    RModule.Refines
      (RModule.ofLoweredNetlistInit lc (lower_step_sound vmod lib lc hlow).1 initN inLN outLN)
      (RModule.ofQuartz m hwf hc inLQ outLQ)
      hIn' hOut' :=
  loweredNetlist_refines_quartz_of_traceEquiv m hwf hc
    (lower_step_sound vmod lib lc hlow).1
    (hIn.trans (sum_singleton In.size).symm)
    (hReg.trans (sum_singleton State.size).symm)
    (hOut.trans (sum_singleton Out.size).symm)
    inLQ outLQ inLN outLN
    (quartzSeq_traceEquiv_loweredNetlist m hwf hc hlow hIn hReg hOut
      hOutSz hNextSz hchk fuel steps hver).2

/-- Compositional Quartz-vs-Netlist refinement `(N₁ ‖ N₂) ⊑ (Q₁ ‖ Q₂)` (`<= std3`). -/
theorem quartz_par_netlist_refines
    {In₁ State₁ Out₁ In₂ State₂ Out₂ : QType}
    (m₁ : QSeqModule In₁ State₁ Out₁) (hwf₁ : m₁.Wf)
    {g₁ : AigerSeq} (hc₁ : compileQSeqToAigSeq m₁ = some g₁)
    (m₂ : QSeqModule In₂ State₂ Out₂) (hwf₂ : m₂.Wf)
    {g₂ : AigerSeq} (hc₂ : compileQSeqToAigSeq m₂ = some g₂)
    {lc₁ lc₂ : LoweredCircuit} (hAigWf₁ : lc₁.aig.Wf) (hAigWf₂ : lc₂.aig.Wf)
    (hIn₁ : lc₁.elabNet.piIds.size = [In₁.size].sum)
    (hReg₁ : lc₁.elabNet.flops.size = [State₁.size].sum)
    (hOut₁ : lc₁.elabNet.poSigs.size = [Out₁.size].sum)
    (hIn₂ : lc₂.elabNet.piIds.size = [In₂.size].sum)
    (hReg₂ : lc₂.elabNet.flops.size = [State₂.size].sum)
    (hOut₂ : lc₂.elabNet.poSigs.size = [Out₂.size].sum)
    (inLQ₁ : PortLayout [In₁.size].sum) (outLQ₁ : PortLayout [Out₁.size].sum)
    (inLQ₂ : PortLayout [In₂.size].sum) (outLQ₂ : PortLayout [Out₂.size].sum)
    (inLN₁ : PortLayout lc₁.elabNet.piIds.size) (outLN₁ : PortLayout lc₁.elabNet.poSigs.size)
    (inLN₂ : PortLayout lc₂.elabNet.piIds.size) (outLN₂ : PortLayout lc₂.elabNet.poSigs.size)
    (hTE₁ : TraceEquiv ((flattenQSeq m₁).toSeqCircuit []) lc₁.toSeqCircuit hIn₁ hOut₁
      (fun sG sI => Bits.cast hReg₁ sI = sG))
    (hTE₂ : TraceEquiv ((flattenQSeq m₂).toSeqCircuit []) lc₂.toSeqCircuit hIn₂ hOut₂
      (fun sG sI => Bits.cast hReg₂ sI = sG))
    (wmN : RModule.ParWireMap
      (RModule.ofLoweredNetlistInit lc₁ hAigWf₁
        (fun sI => ((flattenQSeq m₁).toSeqCircuit []).initOk (Bits.cast hReg₁ sI)) inLN₁ outLN₁)
      (RModule.ofLoweredNetlistInit lc₂ hAigWf₂
        (fun sI => ((flattenQSeq m₂).toSeqCircuit []).initOk (Bits.cast hReg₂ sI)) inLN₂ outLN₂))
    (wmQ : RModule.ParWireMap
      (RModule.ofQuartz m₁ hwf₁ hc₁ inLQ₁ outLQ₁)
      (RModule.ofQuartz m₂ hwf₂ hc₂ inLQ₂ outLQ₂))
    {ranksN ranksQ : Array Nat}
    (hAcycN : checkFieldAcyclic (RModule.parInternalEdges _ _ wmN) ranksN = true)
    (hAcycQ : checkFieldAcyclic (RModule.parInternalEdges _ _ wmQ) ranksQ = true)
    (hExtIn : wmN.extNIn = wmQ.extNIn) (hExtOut : wmN.extNOut = wmQ.extNOut)
    (hWire1 : ∀ extIn out2,
      Bits.cast hIn₁ (RModule.wireInP wmN extIn out2) =
        RModule.wireInP wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut₂ out2))
    (hWire2 : ∀ extIn out1,
      Bits.cast hIn₂ (RModule.wireInQ wmN extIn out1) =
        RModule.wireInQ wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut₁ out1))
    (hWireOut : ∀ out1 out2,
      Bits.cast hExtOut (RModule.wireExtOut wmN out1 out2) =
        RModule.wireExtOut wmQ (Bits.cast hOut₁ out1) (Bits.cast hOut₂ out2)) :
    RModule.Refines
      (RModule.par _ _ wmN ranksN hAcycN)
      (RModule.par _ _ wmQ ranksQ hAcycQ)
      hExtIn hExtOut :=
  RModule.par_refines_congr wmN wmQ hAcycN hAcycQ hIn₁ hOut₁ hIn₂ hOut₂ hExtIn hExtOut
    hWire1 hWire2 hWireOut
    (loweredNetlist_refines_quartz_of_traceEquiv m₁ hwf₁ hc₁ hAigWf₁ hIn₁ hReg₁ hOut₁
      inLQ₁ outLQ₁ inLN₁ outLN₁ hTE₁)
    (loweredNetlist_refines_quartz_of_traceEquiv m₂ hwf₂ hc₂ hAigWf₂ hIn₂ hReg₂ hOut₂
      inLQ₂ outLQ₂ inLN₂ outLN₂ hTE₂)

/-! ## 3. Hardware-Reset-Verified Quartz ↔ Netlist Refinement (`S5-31`, `<= std3`) -/

private theorem resetCompat_of_aiger_eq {nReg : Nat} {c : SeqCircuit} (hCR : c.nReg = nReg)
    (g : AigerSeq) (hL : g.L = nReg) (hEq : g.toSeqCircuit [] = c)
    (lc : LoweredCircuit) (hReg : lc.elabNet.flops.size = nReg)
    (hCompat : checkNetlistQuartzResetCompat g lc = true)
    (sI : Bits lc.elabNet.flops.size) (hHw : loweredHwInitOk lc sI) :
    c.initOk (Bits.cast (hReg.trans hCR.symm) sI) := by
  subst hEq; subst hL
  have hAll := ((Bool.and_eq_true _ _).mp hCompat).2
  intro i
  let j : Fin lc.elabNet.flops.size := ⟨i.val, hReg.symm ▸ i.isLt⟩
  have hjCompat := List.all_eq_true.mp hAll j (List.mem_finRange j)
  have hjHw := hHw j
  change match g.latchReset.getD i.val .undef with
    | .zero => sI j = false | .one => sI j = true | .undef => True
  cases hG : g.latchReset.getD i.val .undef with
  | undef => trivial
  | zero =>
    dsimp only [checkLatchResetRefines] at hjCompat
    rw [hG] at hjCompat
    rw [beq_iff_eq.mp hjCompat] at hjHw; exact hjHw
  | one =>
    dsimp only [checkLatchResetRefines] at hjCompat
    rw [hG] at hjCompat
    rw [beq_iff_eq.mp hjCompat] at hjHw; exact hjHw

/-- Soundness of `checkNetlistQuartzResetCompat`: hardware-valid initial states satisfy the
compiled Quartz initial-state predicate. -/
theorem checkNetlistQuartzResetCompat_sound {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    {lc : LoweredCircuit}
    (hReg : lc.elabNet.flops.size = [State.size].sum)
    (hCompat : checkNetlistQuartzResetCompat g lc = true) :
    ∀ sI : Bits lc.elabNet.flops.size,
      loweredHwInitOk lc sI → ((flattenQSeq m).toSeqCircuit []).initOk (Bits.cast hReg sI) :=
  let hSnd := compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  resetCompat_of_aiger_eq rfl g hSnd.2.2.1 (hSnd.2.2.2.2.2 []) lc hReg hCompat

/-- Negative soundness of `checkNetlistQuartzResetCompat`. -/
theorem checkNetlistQuartzResetCompat_rejects_mismatch (g : AigerSeq) (lc : LoweredCircuit)
    (hBad : ∃ j : Fin lc.elabNet.flops.size,
      (g.latchReset.getD j.val .undef = .zero ∧
        lc.elabNet.inferredLatchResets.getD j.val .undef ≠ .zero) ∨
      (g.latchReset.getD j.val .undef = .one ∧
        lc.elabNet.inferredLatchResets.getD j.val .undef ≠ .one)) :
    checkNetlistQuartzResetCompat g lc = false := by
  rcases hBad with ⟨j, hMis⟩
  unfold checkNetlistQuartzResetCompat
  cases hSz : (lc.elabNet.flops.size == g.L) with
  | false => rfl
  | true =>
    rw [Bool.true_and, List.all_eq_false]
    refine ⟨j, List.mem_finRange j, ?_⟩
    dsimp only [checkLatchResetRefines]
    rcases hMis with ⟨hG, hNe⟩ | ⟨hG, hNe⟩ <;>
      (rw [hG]; cases hR : lc.elabNet.inferredLatchResets.getD j.val .undef <;>
        first | exact absurd hR hNe | decide)

/-- Hardware-reset-verified leaf refinement (`S5-31`, `<= std3`). -/
theorem loweredNetlistHwInit_refines_quartz_of_traceEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    {lc : LoweredCircuit} (hAigWf : lc.aig.Wf)
    (hIn : lc.elabNet.piIds.size = [In.size].sum)
    (hReg : lc.elabNet.flops.size = [State.size].sum)
    (hOut : lc.elabNet.poSigs.size = [Out.size].sum)
    (inLQ : PortLayout [In.size].sum) (outLQ : PortLayout [Out.size].sum)
    (inLN : PortLayout lc.elabNet.piIds.size) (outLN : PortLayout lc.elabNet.poSigs.size)
    (hCompat : checkNetlistQuartzResetCompat g lc = true)
    (hTE : TraceEquiv ((flattenQSeq m).toSeqCircuit []) lc.toSeqCircuit hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG)) :
    RModule.Refines
      (RModule.ofLoweredNetlistHwInit lc hAigWf inLN outLN)
      (RModule.ofQuartz m hwf hc inLQ outLQ)
      hIn hOut := by
  have hInitRef := checkNetlistQuartzResetCompat_sound m hwf hc hReg hCompat
  unfold RModule.ofLoweredNetlistHwInit RModule.ofQuartz
  exact RModule.ofSeqCircuit_refines_of_traceEquiv (traceEquiv_replace_initOk _ hTE)
    (fun _ _ _ h => nomatch h) (fun _ _ => trivial)
    (fun sI0 hInitI => ⟨Bits.cast hReg sI0, hInitRef sI0 hInitI, rfl⟩)
    inLN outLN _ _ inLQ outLQ _ _

/-- Direct FRAIG + hardware-reset-verified leaf bridge (`S5-31`, `<= std3`). -/
theorem loweredNetlistHwInit_refines_quartz_of_fraig {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.size) (hReg : lc.elabNet.flops.size = State.size)
    (hOut : lc.elabNet.poSigs.size = Out.size)
    (hOutSz : lc.outLits.size = lc.elabNet.poSigs.size)
    (hNextSz : lc.nextLits.size = lc.elabNet.flops.size)
    (hCompat : checkNetlistQuartzResetCompat g lc = true)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        lc.aig (lc.outLits.toList ++ lc.nextLits.toList)) steps = true)
    (inLQ : PortLayout [In.size].sum) (outLQ : PortLayout [Out.size].sum)
    (inLN : PortLayout lc.elabNet.piIds.size) (outLN : PortLayout lc.elabNet.poSigs.size) :
    let hIn' : lc.elabNet.piIds.size = [In.size].sum := hIn.trans (sum_singleton In.size).symm
    let hOut' : lc.elabNet.poSigs.size = [Out.size].sum := hOut.trans (sum_singleton Out.size).symm
    RModule.Refines
      (RModule.ofLoweredNetlistHwInit lc (lower_step_sound vmod lib lc hlow).1 inLN outLN)
      (RModule.ofQuartz m hwf hc inLQ outLQ)
      hIn' hOut' :=
  loweredNetlistHwInit_refines_quartz_of_traceEquiv m hwf hc
    (lower_step_sound vmod lib lc hlow).1
    (hIn.trans (sum_singleton In.size).symm)
    (hReg.trans (sum_singleton State.size).symm)
    (hOut.trans (sum_singleton Out.size).symm)
    inLQ outLQ inLN outLN hCompat
    (quartzSeq_traceEquiv_loweredNetlist m hwf hc hlow hIn hReg hOut
      hOutSz hNextSz hchk fuel steps hver).2

/-- Hardware-reset-verified compositional Quartz-vs-Netlist refinement (`S5-31`, `<= std3`). -/
theorem quartz_par_netlistHwInit_refines
    {In₁ State₁ Out₁ In₂ State₂ Out₂ : QType}
    (m₁ : QSeqModule In₁ State₁ Out₁) (hwf₁ : m₁.Wf)
    {g₁ : AigerSeq} (hc₁ : compileQSeqToAigSeq m₁ = some g₁)
    (m₂ : QSeqModule In₂ State₂ Out₂) (hwf₂ : m₂.Wf)
    {g₂ : AigerSeq} (hc₂ : compileQSeqToAigSeq m₂ = some g₂)
    {lc₁ lc₂ : LoweredCircuit} (hAigWf₁ : lc₁.aig.Wf) (hAigWf₂ : lc₂.aig.Wf)
    (hIn₁ : lc₁.elabNet.piIds.size = [In₁.size].sum)
    (hReg₁ : lc₁.elabNet.flops.size = [State₁.size].sum)
    (hOut₁ : lc₁.elabNet.poSigs.size = [Out₁.size].sum)
    (hIn₂ : lc₂.elabNet.piIds.size = [In₂.size].sum)
    (hReg₂ : lc₂.elabNet.flops.size = [State₂.size].sum)
    (hOut₂ : lc₂.elabNet.poSigs.size = [Out₂.size].sum)
    (inLQ₁ : PortLayout [In₁.size].sum) (outLQ₁ : PortLayout [Out₁.size].sum)
    (inLQ₂ : PortLayout [In₂.size].sum) (outLQ₂ : PortLayout [Out₂.size].sum)
    (inLN₁ : PortLayout lc₁.elabNet.piIds.size) (outLN₁ : PortLayout lc₁.elabNet.poSigs.size)
    (inLN₂ : PortLayout lc₂.elabNet.piIds.size) (outLN₂ : PortLayout lc₂.elabNet.poSigs.size)
    (hCompat₁ : checkNetlistQuartzResetCompat g₁ lc₁ = true)
    (hCompat₂ : checkNetlistQuartzResetCompat g₂ lc₂ = true)
    (hTE₁ : TraceEquiv ((flattenQSeq m₁).toSeqCircuit []) lc₁.toSeqCircuit hIn₁ hOut₁
      (fun sG sI => Bits.cast hReg₁ sI = sG))
    (hTE₂ : TraceEquiv ((flattenQSeq m₂).toSeqCircuit []) lc₂.toSeqCircuit hIn₂ hOut₂
      (fun sG sI => Bits.cast hReg₂ sI = sG))
    (wmN : RModule.ParWireMap
      (RModule.ofLoweredNetlistHwInit lc₁ hAigWf₁ inLN₁ outLN₁)
      (RModule.ofLoweredNetlistHwInit lc₂ hAigWf₂ inLN₂ outLN₂))
    (wmQ : RModule.ParWireMap
      (RModule.ofQuartz m₁ hwf₁ hc₁ inLQ₁ outLQ₁)
      (RModule.ofQuartz m₂ hwf₂ hc₂ inLQ₂ outLQ₂))
    {ranksN ranksQ : Array Nat}
    (hAcycN : checkFieldAcyclic (RModule.parInternalEdges _ _ wmN) ranksN = true)
    (hAcycQ : checkFieldAcyclic (RModule.parInternalEdges _ _ wmQ) ranksQ = true)
    (hExtIn : wmN.extNIn = wmQ.extNIn) (hExtOut : wmN.extNOut = wmQ.extNOut)
    (hWire1 : ∀ extIn out2,
      Bits.cast hIn₁ (RModule.wireInP wmN extIn out2) =
        RModule.wireInP wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut₂ out2))
    (hWire2 : ∀ extIn out1,
      Bits.cast hIn₂ (RModule.wireInQ wmN extIn out1) =
        RModule.wireInQ wmQ (Bits.cast hExtIn extIn) (Bits.cast hOut₁ out1))
    (hWireOut : ∀ out1 out2,
      Bits.cast hExtOut (RModule.wireExtOut wmN out1 out2) =
        RModule.wireExtOut wmQ (Bits.cast hOut₁ out1) (Bits.cast hOut₂ out2)) :
    RModule.Refines
      (RModule.par _ _ wmN ranksN hAcycN)
      (RModule.par _ _ wmQ ranksQ hAcycQ)
      hExtIn hExtOut :=
  RModule.par_refines_congr wmN wmQ hAcycN hAcycQ hIn₁ hOut₁ hIn₂ hOut₂ hExtIn hExtOut
    hWire1 hWire2 hWireOut
    (loweredNetlistHwInit_refines_quartz_of_traceEquiv m₁ hwf₁ hc₁ hAigWf₁ hIn₁ hReg₁ hOut₁
      inLQ₁ outLQ₁ inLN₁ outLN₁ hCompat₁ hTE₁)
    (loweredNetlistHwInit_refines_quartz_of_traceEquiv m₂ hwf₂ hc₂ hAigWf₂ hIn₂ hReg₂ hOut₂
      inLQ₂ outLQ₂ inLN₂ outLN₂ hCompat₂ hTE₂)

end

end LeanQbe.T.Examples.Quartz.Backend
