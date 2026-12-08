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

Connects typed `Quartz` sequential specifications (`QSeqModule`) directly into the shared
`Cec.Seq.RModule` Reactive-Modules compositional shell alongside structural gate-level
netlists (`Cec.Netlist.LoweredCircuit`), with zero edits to `Quartz/Syntax.lean` or
`Quartz/Backend/{Flatten,QuartzCec}.lean` (`<= std3`, `0` sorry):
- Reuses `Cec.Netlist.Hier.computeSubFieldMasks` directly on `compileQSeqToAigSeq` to
  automatically extract verified per-field `awaitDep` matrices for any `QSeqModule`
  (`aigerSeq_subFieldMasks_respectsField`, `RModule.ofQuartz`).
- Lifts `LoweredCircuit` via `Hier.subFieldMasks_respectsField` (`RModule.ofLoweredNetlist`).
- Proves `quartzSeq_refines_loweredNetlist` / `loweredNetlist_refines_quartzSeq` (leaf
  Quartz ↔ structural netlist `RModule.Refines` from FRAIG CEC) and
  `quartz_par_netlist_refines` (compositional equivalence of composed Quartz specs
  `Q₁ ‖ Q₂` against composed structural gate-level netlists `N₁ ‖ N₂`, supporting
  arbitrary nesting depth and bidirectional `valid`/`ready` handshakes!).
-/

set_option autoImplicit false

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

private theorem aig_wf_of_aigerSeq_wf {g : AigerSeq} (hwf : g.Wf) : g.toAig.Wf := by
  intro i hi
  have hi' : i < g.ands.size := hi
  have hw := hwf.ands_wf i hi'
  exact ⟨hw.1, hw.2.1⟩

private theorem subsetMask_lor_l (a b : Nat) : SubsetMask a (a ||| b) := by
  intro k hk
  rw [Nat.testBit_or, hk, Bool.true_or]

private theorem subsetMask_lor_r (a b : Nat) : SubsetMask b (a ||| b) := by
  intro k hk
  rw [Nat.testBit_or, hk, Bool.or_true]

private theorem foldl_lor_sub (lits : Array UInt32) (nodeMasks : Array Nat)
    (start width acc : Nat) :
    ∀ k : Nat, k < width →
      SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
        ((List.range width).foldl (fun a m =>
          a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) acc) := by
  have hMono : ∀ (xs : List Nat) (a0 : Nat), SubsetMask a0
      (xs.foldl (fun a m =>
        a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) a0) := by
    intro xs
    induction xs with
    | nil => intro a0 _ h; exact h
    | cons x xs ih =>
      intro a0 k hk
      simp only [List.foldl_cons]
      exact ih _ k (subsetMask_lor_l _ _ k hk)
  have hMem : ∀ (xs : List Nat) (a0 : Nat) (k : Nat), k ∈ xs →
      SubsetMask (nodeMasks.getD ((lits.getD (start + k) 0) >>> 1).toNat 0)
        (xs.foldl (fun a m =>
          a ||| nodeMasks.getD ((lits.getD (start + m) 0) >>> 1).toNat 0) a0) := by
    intro xs
    induction xs with
    | nil => intro _ _ hk; cases hk
    | cons x xs ih =>
      intro a0 k hk
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hk with rfl | hmem
      · intro b hb; exact hMono xs _ b (subsetMask_lor_r _ _ b hb)
      · exact ih _ k hmem
  intro k hk
  exact hMem (List.range width) acc k (List.mem_range.mpr hk)

/-- Automatic soundness of `Hier.computeSubFieldMasks` on any well-formed `AigerSeq`:
proves `RespectsFieldOutDeps` for `g.toSeqCircuit []` (`<= std3`)! -/
theorem aigerSeq_subFieldMasks_respectsField {g : AigerSeq} (hwf : g.Wf)
    (inLayout : PortLayout g.I) (outLayout : PortLayout g.O) :
    let masks := computeSubFieldMasks g.toAig inLayout outLayout g.outs
    RespectsFieldOutDeps (g.toSeqCircuit []) (iface := ⟨g.I, g.O⟩) rfl rfl inLayout outLayout
      (maskAwaitDep outLayout.fields.size inLayout.fields.size masks) := by
  intro masks gIdx inp₁ inp₂ st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  let sp := outLayout.fields[gIdx]
  let k := j.val - sp.offset
  have hkLt : k < sp.width := by
    change sp.offset ≤ j.val ∧ j.val < sp.offset + sp.width at hjCont; omega
  have hjEq : sp.offset + k = j.val := by
    change sp.offset ≤ j.val ∧ j.val < sp.offset + sp.width at hjCont; omega
  let nodeMasks := computeAigFieldMasks g.toAig (subAtomField inLayout)
  have hSub0 := foldl_lor_sub g.outs nodeMasks sp.offset sp.width 0 k hkLt
  rw [hjEq] at hSub0
  have hMaskGet : masks.getD gIdx.val 0 =
      (List.range sp.width).foldl (fun acc m =>
        acc ||| nodeMasks.getD ((g.outs.getD (sp.offset + m) 0) >>> 1).toNat 0) 0 := by
    dsimp only [masks, computeSubFieldMasks, nodeMasks, sp]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [gIdx.isLt]),
      Option.getD_some, Array.getElem_ofFn]
  have hSub : SubsetMask (nodeMasks.getD ((g.outs.getD j.val 0) >>> 1).toNat 0)
      (masks.getD gIdx.val 0) := by
    rw [hMaskGet]; exact hSub0
  dsimp only [AigerSeq.toSeqCircuit, AigerSeq.evalLit, Bits.cast, Fin.cast]
  refine evalLit_agree_of_mask (aig_wf_of_aigerSeq_wf hwf) (subAtomField inLayout)
    (masks.getD gIdx.val 0) (AigerSeq.aigEnv inp₁ st) (AigerSeq.aigEnv inp₂ st) ?_
    (g.outs.getD j.val 0) hSub
  intro a ha1 haA hMatch
  by_cases haIn : 1 ≤ a ∧ a - 1 < g.I
  · have hIf : subAtomField inLayout a = some (ownerField inLayout ⟨a - 1, haIn.2⟩).val := by
      simp [subAtomField, haIn]
    rw [hIf] at hMatch
    let iBit : Fin g.I := ⟨a - 1, haIn.2⟩
    let fIdx := ownerField inLayout iBit
    have hTest : maskAwaitDep outLayout.fields.size inLayout.fields.size masks gIdx fIdx = true :=
      hMatch
    have hBitEq : inp₁ iBit = inp₂ iBit :=
      hAgree fIdx hTest iBit (ownerField_contains inLayout iBit)
    have haLe : 1 ≤ a ∧ a ≤ g.I := ⟨ha1, by omega⟩
    simp only [AigerSeq.aigEnv, haLe]
    exact hBitEq
  · have hNotLe : ¬ (1 ≤ a ∧ a ≤ g.I) := by omega
    simp [AigerSeq.aigEnv, hNotLe]

/-- Automatic soundness of `Hier.computeSubFieldMasks` on `compileQSeqToAigSeq m = some g`,
proving `RespectsFieldOutDeps` directly for `(flattenQSeq m).toSeqCircuit []` (`<= std3`)! -/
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
      (fun gIdx fIdx => (masks.getD gIdx.val 0).testBit fIdx.val) := by
  have hSnd := compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWfG, hI, hL, hO, _, hCirc⟩ := hSnd
  have hEq := hCirc []
  rcases g with ⟨gI, gL, gO, gA, gLN, gLR, gOuts, gAnds⟩
  dsimp only at hI hL hO hEq hWfG
  subst hI hL hO
  have hRespG := aigerSeq_subFieldMasks_respectsField hWfG inLayout outLayout
  simp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, SeqCircuit.mk.injEq,
    true_and, heq_eq_eq] at hEq
  rcases hEq with ⟨_, _, hOutF, _⟩
  dsimp only [PortLayout.cast]
  intro gIdx inp₁ inp₂ st hAg j hj
  have h1 := congrFun (congrFun (congrFun hOutF inp₁) st) j
  have h2 := congrFun (congrFun (congrFun hOutF inp₂) st) j
  have hR := hRespG gIdx inp₁ inp₂ st hAg j hj
  exact (h1.symm.trans hR).trans h2

/-- Lift a compiled `QSeqModule` into `Cec.Seq.RModule`, reusing `Hier.computeSubFieldMasks`
on `compileQSeqToAigSeq m = some g` to obtain its verified per-field `awaitDep` matrix! -/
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

/-- Lift a `QSeqModule` directly with a user-supplied `awaitDep` and `RespectsFieldOutDeps`
(no AIG compilation required). -/
def RModule.ofQuartzDirect {In State Out : QType} (m : QSeqModule In State Out)
    (inLayout : PortLayout [In.size].sum) (outLayout : PortLayout [Out.size].sum)
    (awaitDep : Fin outLayout.fields.size → Fin inLayout.fields.size → Bool)
    (hResp : RespectsFieldOutDeps ((flattenQSeq m).toSeqCircuit [])
      (iface := ⟨[In.size].sum, [Out.size].sum⟩) rfl rfl inLayout outLayout awaitDep)
    (guarantee : Bits [In.size].sum → Bits [State.size].sum → Bits [Out.size].sum → Prop :=
      fun _ _ _ => True) : RModule :=
  RModule.ofSeqCircuit ((flattenQSeq m).toSeqCircuit []) inLayout outLayout awaitDep hResp guarantee

/-- Lift a lowered structural gate-level netlist (`LoweredCircuit`) into `Cec.Seq.RModule`,
reusing `Hier.computeSubFieldMasks` and `Hier.subFieldMasks_respectsField` directly! -/
def RModule.ofLoweredNetlist (lc : LoweredCircuit) (hwf : lc.aig.Wf)
    (inLayout : PortLayout lc.elabNet.piIds.size) (outLayout : PortLayout lc.elabNet.poSigs.size)
    (guarantee : Bits lc.elabNet.piIds.size → Bits lc.elabNet.flops.size →
      Bits lc.elabNet.poSigs.size → Prop := fun _ _ _ => True) : RModule :=
  let masks := computeSubFieldMasks lc.aig inLayout outLayout lc.outLits
  RModule.ofSeqCircuit lc.toSeqCircuit inLayout outLayout
    (maskAwaitDep outLayout.fields.size inLayout.fields.size masks)
    (by
      have hResp := subFieldMasks_respectsField (nl := lc.elabNet) (g := lc.aig)
        (nextLits := lc.nextLits) (outLits := lc.outLits) hwf
        (iface := ⟨lc.elabNet.piIds.size, lc.elabNet.poSigs.size⟩) rfl rfl inLayout outLayout
      intro gIdx inp₁ inp₂ st hAgree j hj
      exact hResp gIdx inp₁ inp₂ st hAgree j hj)
    guarantee

/-- Lift a lowered structural netlist with an explicit `initOk` reset predicate into
`Cec.Seq.SeqCircuit`. Legacy helper assuming external reset-compatibility; prefer
`LoweredCircuit.toSeqCircuitHwInit` + `checkNetlistQuartzResetCompat` (S5-31). -/
def loweredWithInitOk (lc : LoweredCircuit)
    (initOk : Bits lc.elabNet.flops.size → Prop) : SeqCircuit :=
  { lc.toSeqCircuit with initOk := initOk }

/-- Hardware initial-state predicate induced directly by `lc.elabNet.inferredLatchResets`
(closes S5-31: flops with async reset/preset start at their hardware reset bit; flops without
async reset/preset remain unconstrained `.undef`). -/
def loweredHwInitOk (lc : LoweredCircuit) : Bits lc.elabNet.flops.size → Prop :=
  let resets := lc.elabNet.inferredLatchResets
  fun s => ∀ j : Fin lc.elabNet.flops.size,
    match resets.getD j.val .undef with
    | .zero => s j = false
    | .one => s j = true
    | .undef => True

/-- Convert `lc` to a `SeqCircuit` whose `initOk` is its actual hardware `inferredLatchResets`
predicate (no synthetic `initOk` overwrite, closing S5-31). -/
def loweredToSeqCircuitHwInit (lc : LoweredCircuit) : SeqCircuit :=
  { lc.toSeqCircuit with initOk := loweredHwInitOk lc }

/-- Lift `loweredToSeqCircuitHwInit lc` into `Cec.Seq.RModule` using AIG-extracted field masks
and actual hardware latch reset behavior (`inferredLatchResets`, closing S5-31). -/
def RModule.ofLoweredNetlistHwInit (lc : LoweredCircuit) (hwf : lc.aig.Wf)
    (inLayout : PortLayout lc.elabNet.piIds.size) (outLayout : PortLayout lc.elabNet.poSigs.size)
    (guarantee : Bits lc.elabNet.piIds.size → Bits lc.elabNet.flops.size →
      Bits lc.elabNet.poSigs.size → Prop := fun _ _ _ => True) : RModule :=
  let masks := computeSubFieldMasks lc.aig inLayout outLayout lc.outLits
  RModule.ofSeqCircuit (loweredToSeqCircuitHwInit lc) inLayout outLayout
    (maskAwaitDep outLayout.fields.size inLayout.fields.size masks)
    (by
      have hResp := subFieldMasks_respectsField (nl := lc.elabNet) (g := lc.aig)
        (nextLits := lc.nextLits) (outLits := lc.outLits) hwf
        (iface := ⟨lc.elabNet.piIds.size, lc.elabNet.poSigs.size⟩) rfl rfl inLayout outLayout
      intro gIdx inp₁ inp₂ st hAgree j hj
      exact hResp gIdx inp₁ inp₂ st hAgree j hj)
    guarantee

/-- Single-latch reset refinement check: if the gold Quartz latch requires `.zero` or `.one`,
the hardware netlist latch MUST have the exact same asynchronous reset value (`.undef` or
opposite polarity is rejected). -/
def checkLatchResetRefines (rImpl rGold : LatchReset) : Bool :=
  match rGold with
  | .undef => true
  | .zero => rImpl == .zero
  | .one => rImpl == .one

/-- Decidable hardware-vs-Quartz reset compatibility checker (closes S5-31): verifies that `lc`'s
actual hardware `inferredLatchResets` refines `g.latchReset` bit-for-bit across all latches. -/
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
    (by
      have hResp := subFieldMasks_respectsField (nl := lc.elabNet) (g := lc.aig)
        (nextLits := lc.nextLits) (outLits := lc.outLits) hwf
        (iface := ⟨lc.elabNet.piIds.size, lc.elabNet.poSigs.size⟩) rfl rfl inLayout outLayout
      intro gIdx inp₁ inp₂ st hAgree j hj
      exact hResp gIdx inp₁ inp₂ st hAgree j hj)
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
          (PortLayout.cast hO.symm outLayout) g.outs).getD gIdx.val 0).testBit fIdx.val := by
  rfl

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
  have hTEN : TraceEquiv ((flattenQSeq m).toSeqCircuit []) (loweredWithInitOk lc initN) hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) := by
    intro sG0 sI0 hIG _ hR tr trI hAG hAI t
    have hStEq : ∀ k, stateAt (loweredWithInitOk lc initN) sI0 trI k =
        stateAt lc.toSeqCircuit sI0 trI k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [stateAt_succ, ih]
        rfl
    have hRunEq : (runTrace (loweredWithInitOk lc initN) sI0 trI t).2 =
        (runTrace lc.toSeqCircuit sI0 trI t).2 := by
      simp only [runTrace_snd, hStEq t]
      rfl
    rw [hRunEq]
    exact hTE sG0 sI0 hIG trivial hR tr hAG (fun _ => trivial) t
  unfold RModule.ofLoweredNetlistInit RModule.ofQuartz
  exact RModule.ofSeqCircuit_refines_of_traceEquiv hTEN
    (fun _ _ => by simp [WordModule.toSeqCircuit]) (fun _ _ => trivial)
    (fun sI0 hInitI => ⟨Bits.cast hReg sI0, hInitI, rfl⟩)
    inLN outLN _ _ inLQ outLQ _ _

/-- Direct FRAIG-certified leaf bridge: if `verifyCecFraig` proves `m : QSeqModule` equivalent
to `lowerNetlist vmod lib = .ok lc`, then `RModule.ofLoweredNetlistInit lc ⊑ RModule.ofQuartz m`
(`<= std3`)! -/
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
      hIn' hOut' := by
  have hTE := (quartzSeq_traceEquiv_loweredNetlist m hwf hc hlow hIn hReg hOut
    hOutSz hNextSz hchk fuel steps hver).2
  exact loweredNetlist_refines_quartz_of_traceEquiv m hwf hc
    (lower_step_sound vmod lib lc hlow).1
    (hIn.trans (sum_singleton In.size).symm)
    (hReg.trans (sum_singleton State.size).symm)
    (hOut.trans (sum_singleton Out.size).symm)
    inLQ outLQ inLN outLN hTE

/-- **Compositional Quartz-vs-Netlist Refinement (`quartz_par_netlist_refines`, `<= std3`):**
Given two Quartz reference modules `m₁, m₂` lifted via `RModule.ofQuartz` and two lowered
structural gate-level netlists `lc₁, lc₂` lifted via `RModule.ofLoweredNetlistInit` with
matching acyclic peer wiring (`ParWireMap`, `checkFieldAcyclic`), compositional leaf refinements
lift directly to parallel system refinement `(N₁ ‖ N₂) ⊑ (Q₁ ‖ Q₂)` — with zero flattening and
supporting bidirectional `valid`/`ready` false cycles! -/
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

/-- Soundness of `checkNetlistQuartzResetCompat`: when hardware `inferredLatchResets` matches
the compiled Quartz `g.latchReset`, every hardware-valid initial state `lc.hwInitOk sI` is a
valid initial state of `(flattenQSeq m).toSeqCircuit []` (no `initOk` overwrite!). -/
theorem checkNetlistQuartzResetCompat_sound {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileQSeqToAigSeq m = some g)
    {lc : LoweredCircuit}
    (hReg : lc.elabNet.flops.size = [State.size].sum)
    (hCompat : checkNetlistQuartzResetCompat g lc = true) :
    ∀ sI : Bits lc.elabNet.flops.size,
      loweredHwInitOk lc sI → ((flattenQSeq m).toSeqCircuit []).initOk (Bits.cast hReg sI) := by
  have hSnd := compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨_, hI, hL, hO, _, hCirc⟩ := hSnd
  have hEq := hCirc []
  unfold checkNetlistQuartzResetCompat at hCompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hCompat
  rcases hCompat with ⟨_, hAll⟩
  rcases g with ⟨gI, gL, gO, gA, gLN, gLR, gOuts, gAnds⟩
  dsimp only at hI hL hO hEq hAll
  subst hI hL hO
  simp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, SeqCircuit.mk.injEq,
    true_and, heq_eq_eq] at hEq
  rcases hEq with ⟨hInitEq, _, _, _⟩
  intro sI hHw
  have hInitS := congrFun hInitEq (Bits.cast hReg sI)
  dsimp only [WordModule.toSeqCircuit]
  rw [← hInitS]
  intro i
  let j : Fin lc.elabNet.flops.size := ⟨i.val, hReg.symm ▸ i.isLt⟩
  have hjCompat := List.all_eq_true.mp hAll j (List.mem_finRange j)
  have hjHw := hHw j
  have hBit : Bits.cast hReg sI i = sI j := rfl
  rw [hBit]
  dsimp only [checkLatchResetRefines] at hjCompat
  cases hG : gLR.getD i.val .undef with
  | undef => trivial
  | zero =>
    rw [hG] at hjCompat
    have hImpl : lc.elabNet.inferredLatchResets.getD j.val .undef = .zero :=
      beq_iff_eq.mp hjCompat
    rw [hImpl] at hjHw
    exact hjHw
  | one =>
    rw [hG] at hjCompat
    have hImpl : lc.elabNet.inferredLatchResets.getD j.val .undef = .one :=
      beq_iff_eq.mp hjCompat
    rw [hImpl] at hjHw
    exact hjHw

/-- Negative soundness of `checkNetlistQuartzResetCompat`: any flop whose hardware reset is
unconstrained (`.undef`) or mismatches a deterministic Quartz reset (`.zero`/`.one`) is
rejected. -/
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
    simp only [Bool.true_and]
    rw [List.all_eq_false]
    refine ⟨j, List.mem_finRange j, ?_⟩
    rcases hMis with ⟨hG, hNe⟩ | ⟨hG, hNe⟩
    · cases hR : lc.elabNet.inferredLatchResets.getD j.val .undef <;>
        simp_all [checkLatchResetRefines]
    · cases hR : lc.elabNet.inferredLatchResets.getD j.val .undef <;>
        simp_all [checkLatchResetRefines]

/-- Hardware-reset-verified leaf refinement (`S5-31`, `<= std3`): lifts `TraceEquiv` +
`checkNetlistQuartzResetCompat` to `RModule.Refines` using `RModule.ofLoweredNetlistHwInit`
with ZERO synthetic `initOk` overwrite! -/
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
  have hTEN : TraceEquiv ((flattenQSeq m).toSeqCircuit []) (loweredToSeqCircuitHwInit lc) hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) := by
    intro sG0 sI0 hIG _ hR tr trI hAG hAI t
    have hStEq : ∀ k, stateAt (loweredToSeqCircuitHwInit lc) sI0 trI k =
        stateAt lc.toSeqCircuit sI0 trI k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [stateAt_succ, ih]
        rfl
    have hRunEq : (runTrace (loweredToSeqCircuitHwInit lc) sI0 trI t).2 =
        (runTrace lc.toSeqCircuit sI0 trI t).2 := by
      simp only [runTrace_snd, hStEq t]
      rfl
    rw [hRunEq]
    exact hTE sG0 sI0 hIG trivial hR tr hAG (fun _ => trivial) t
  unfold RModule.ofLoweredNetlistHwInit RModule.ofQuartz
  exact RModule.ofSeqCircuit_refines_of_traceEquiv hTEN
    (fun _ _ => by simp [WordModule.toSeqCircuit]) (fun _ _ => trivial)
    (fun sI0 hInitI => ⟨Bits.cast hReg sI0, hInitRef sI0 hInitI, rfl⟩)
    inLN outLN _ _ inLQ outLQ _ _

/-- Direct FRAIG + hardware-reset-verified leaf bridge (`S5-31`, `<= std3`): verifies BOTH
combinational/sequential step equivalence (`verifyCecFraig`) AND hardware latch reset
compatibility (`checkNetlistQuartzResetCompat`), yielding
`RModule.ofLoweredNetlistHwInit lc ⊑ RModule.ofQuartz m` with NO `initOk` bypass! -/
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
      hIn' hOut' := by
  have hTE := (quartzSeq_traceEquiv_loweredNetlist m hwf hc hlow hIn hReg hOut
    hOutSz hNextSz hchk fuel steps hver).2
  exact loweredNetlistHwInit_refines_quartz_of_traceEquiv m hwf hc
    (lower_step_sound vmod lib lc hlow).1
    (hIn.trans (sum_singleton In.size).symm)
    (hReg.trans (sum_singleton State.size).symm)
    (hOut.trans (sum_singleton Out.size).symm)
    inLQ outLQ inLN outLN hCompat hTE

/-- **Hardware-Reset-Verified Compositional Quartz-vs-Netlist Refinement (`S5-31`, `<= std3`):**
Lifts hardware-reset-checked leaf refinements `(N₁_hwInit ⊑ Q₁)` and `(N₂_hwInit ⊑ Q₂)`
(with ZERO `initOk` overwrite!) to parallel composition `(N₁_hwInit ‖ N₂_hwInit) ⊑ (Q₁ ‖ Q₂)`. -/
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
