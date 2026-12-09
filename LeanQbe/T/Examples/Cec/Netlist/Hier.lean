/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.HierCore

/-!
# Multi-Module Hierarchical Structural Verilog Bridge (`Cec.Netlist.Hier`)

Re-exports `Cec.Netlist.HierCore` (`HierInst`, `NetModule`, `ModulePortLayout`,
`computeSubFieldMasks`, `computeGlueFieldMasks`, `mkElabGlueCircuit`, `slotConstPins`,
`ConstPinsAssume`) and provides hierarchical lowering (`lowerElabHier`, `lowerElabHierWithWf`,
`elaborateGlueModule`, `flattenDesign`, `lowerHierDesign`, `flattenAndLowerDesign`,
`flattenAndLowerToAiger19`) together with `lowerHier_traceEquiv`, `lowerHier_reuse_traceEquiv`,
and `flattenAndLower*_sound` (`0` sorry, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.Hier

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

public section

/-- Linear `O(V + E)` Kahn topological longest-path ranker over `FieldEdge`s.
Rejects cycles or out-of-bounds edges and certifies the resulting ranks with
`checkFieldAcyclic`. -/
def computeFieldRanks (numNodes : Nat) (edges : Array FieldEdge) :
    Except String (Array Nat) := do
  let mut adj : Array (List Nat) := Array.replicate numNodes []
  let mut indeg : Array Nat := Array.replicate numNodes 0
  for e in edges do
    if e.src < numNodes && e.dst < numNodes then
      adj := adj.set! e.src (e.dst :: adj.getD e.src [])
      indeg := indeg.set! e.dst (indeg.getD e.dst 0 + 1)
    else
      .error "out-of-bounds field edge in hierarchical dependency graph"
  let mut queue : Array Nat := Array.mkEmpty numNodes
  for u in [0:numNodes] do
    if indeg.getD u 0 == 0 then
      queue := queue.push u
  let mut ranks : Array Nat := Array.replicate numNodes 0
  let mut qHead : Nat := 0
  for _ in [0 : numNodes + 1] do
    if hq : qHead < queue.size then
      let u := queue[qHead]
      qHead := qHead + 1
      let rU := ranks.getD u 0
      for v in adj.getD u [] do
        if ranks.getD v 0 ≤ rU then
          ranks := ranks.set! v (rU + 1)
        let cur := indeg.getD v 0
        if cur > 0 then
          let deg' := cur - 1
          indeg := indeg.set! v deg'
          if deg' == 0 then
            queue := queue.push v
  if checkFieldAcyclic edges ranks then .ok ranks
  else .error "combinational cycle detected in hierarchical field dependency graph"

end

@[expose] public section

/-- Input descriptor for one elaborated child submodule instance slot (kernel-reducible). -/
structure ElabHierSlot where
  modName : String
  instName : String
  portLayout : ModulePortLayout
  elabNet : ElabNetlist
  hWf : checkElabWf elabNet = true
  hIn : elabNet.piIds.size = portLayout.iface.nIn
  hOut : elabNet.poSigs.size = portLayout.iface.nOut

/-- Complete lowered hierarchical design bundling `FieldCompose.FieldHierSpec`,
`Compose.HierSystem`, `constPins`, and all lowering soundness witnesses. -/
structure LoweredHier where
  topName : String
  topPortLayout : ModulePortLayout
  k : Nat
  slotModNames : Fin k → String
  slotInstNames : Fin k → String
  ifaces : Fin k → BlackboxIface
  inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn
  outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut
  glueElab : ElabNetlist
  glueAig : Aig
  glueNextLits : Array UInt32
  glueOutLits : Array UInt32
  glueLowEq : lowerElabToAig glueElab = .ok (glueAig, glueNextLits, glueOutLits)
  glueWf : checkElabWf glueElab = true
  glueInEq :
    glueElab.piIds.size = topPortLayout.iface.nIn + prefixSum (fun s => (ifaces s).nOut) k
  glueOutEq :
    glueElab.poSigs.size = topPortLayout.iface.nOut + prefixSum (fun s => (ifaces s).nIn) k
  subElabs : (s : Fin k) → ElabNetlist
  subAigs : (s : Fin k) → Aig
  subNextLits : (s : Fin k) → Array UInt32
  subOutLits : (s : Fin k) → Array UInt32
  subLowEq : ∀ s, lowerElabToAig (subElabs s) = .ok (subAigs s, subNextLits s, subOutLits s)
  subWf : ∀ s, checkElabWf (subElabs s) = true
  subInEq : ∀ s, (subElabs s).piIds.size = (ifaces s).nIn
  subOutEq : ∀ s, (subElabs s).poSigs.size = (ifaces s).nOut
  constPins : (s : Fin k) → List (Fin (ifaces s).nIn × Bool)
  constPinsEq :
    ∀ s, constPins s = slotConstPins ifaces topPortLayout.iface.nOut glueElab.poSigs s
  spec : FieldHierSpec k ifaces
  specGlueEq :
    spec.glue = mkElabGlueCircuit ifaces topPortLayout.iface.nIn topPortLayout.iface.nOut
      glueElab glueInEq glueAig glueNextLits glueOutLits
  acyclicOk : checkFieldAcyclic spec.edges spec.ranks = true

end

public section

namespace LoweredHier

/-- Verified `Compose.HierSystem` lifted from `spec` and `acyclicOk`. -/
@[expose] def sys (h : LoweredHier) : HierSystem h.k h.ifaces :=
  h.spec.toHierSystem h.acyclicOk

/-- Closed flattened `SeqCircuit` produced by `Compose.composeCircuit`. -/
@[expose] def composed (h : LoweredHier) : SeqCircuit :=
  composeCircuit h.sys

end LoweredHier

namespace Detail

structure LoweredSlotAig where
  slot : ElabHierSlot
  aig : Aig
  nextLits : Array UInt32
  outLits : Array UInt32
  lowEq : lowerElabToAig slot.elabNet = .ok (aig, nextLits, outLits)
  masks : Array Nat
  masksEq : masks = computeSubFieldMasks aig slot.portLayout.inLayout slot.portLayout.outLayout
    outLits

private def lowerOneSlotAux (sl : ElabHierSlot)
    (res : Except String (Aig × Array UInt32 × Array UInt32))
    (h : lowerElabToAigFast sl.elabNet = res) : Except String LoweredSlotAig :=
  match res with
  | .error e => .error e
  | .ok (g, nextLits, outLits) =>
    let masks := computeSubFieldMasks g sl.portLayout.inLayout sl.portLayout.outLayout outLits
    .ok
      { slot := sl, aig := g, nextLits := nextLits, outLits := outLits
      , lowEq := (lowerElabToAigFast_eq sl.elabNet).symm.trans h
      , masks := masks, masksEq := rfl }

private def lowerOneSlot (sl : ElabHierSlot) : Except String LoweredSlotAig :=
  lowerOneSlotAux sl (lowerElabToAigFast sl.elabNet) rfl

private theorem lowerOneSlotAux_slot (sl : ElabHierSlot)
    (res : Except String (Aig × Array UInt32 × Array UInt32))
    (hres : lowerElabToAigFast sl.elabNet = res) (item : LoweredSlotAig)
    (h : lowerOneSlotAux sl res hres = .ok item) : item.slot = sl := by
  cases res with
  | error _ => cases h
  | ok tri =>
    rcases tri with ⟨g, nextLits, outLits⟩
    rcases Except.ok.inj h with rfl
    rfl

def lowerSlotsRevAux (acc : List LoweredSlotAig) :
    List ElabHierSlot → Except String (List LoweredSlotAig)
  | [] => .ok acc.reverse
  | sl :: rest =>
    Except.bind (lowerOneSlot sl) (fun item => lowerSlotsRevAux (item :: acc) rest)

def lowerSlotsAux (xs : List ElabHierSlot) : Except String (List LoweredSlotAig) :=
  lowerSlotsRevAux [] xs

private theorem lowerSlotsRevAux_props (xs : List ElabHierSlot) (acc ys : List LoweredSlotAig)
    (h : lowerSlotsRevAux acc xs = .ok ys) :
    ys.length = acc.length + xs.length ∧
    (∀ i (hi : i < acc.length) (hy : i < ys.length),
      ys[i] = acc.reverse[i]'(by simpa using hi)) ∧
    (∀ j (hj : j < xs.length) (hy : acc.length + j < ys.length),
      (ys[acc.length + j]'hy).slot = xs[j]) := by
  induction xs generalizing acc with
  | nil =>
    rcases Except.ok.inj h with rfl
    refine ⟨by simp, fun i hi hy => rfl, fun j hj _ => by simp at hj⟩
  | cons sl rest ih =>
    change Except.bind (lowerOneSlot sl) (fun item => lowerSlotsRevAux (item :: acc) rest) =
      .ok ys at h
    cases hlow : lowerOneSlot sl with
    | error e => rw [hlow] at h; cases h
    | ok item =>
      have hSl : item.slot = sl := lowerOneSlotAux_slot sl _ rfl item hlow
      rw [hlow] at h; dsimp only [Except.bind] at h
      have hRec := ih (item :: acc) h
      refine ⟨by simpa [List.length_cons] using by have := hRec.1; simp at this; omega, ?_, ?_⟩
      · intro i hi hy
        have hi' : i < (item :: acc).length := by simp; omega
        have hEq := hRec.2.1 i hi' hy
        rw [hEq]
        simp only [List.reverse_cons]
        exact List.getElem_append_left (by simpa using hi)
      · intro j hj hy
        cases j with
        | zero =>
          have hi' : acc.length < (item :: acc).length := by simp
          have hEq := hRec.2.1 acc.length hi' (by simpa using hy)
          have hRev : (item :: acc).reverse[acc.length]'(by simp) = item := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_right (by simp)]
            simp
          simp only [Nat.add_zero] at hy ⊢
          rw [hEq, hRev, hSl]
          rfl
        | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          have hy' : (item :: acc).length + j' < ys.length := by simp; omega
          have hSlot := hRec.2.2 j' hj' hy'
          have hIdx : (item :: acc).length + j' = acc.length + (j' + 1) := by simp; omega
          simpa only [← hIdx, List.getElem_cons_succ] using hSlot

theorem lowerSlotsAux_length (xs : List ElabHierSlot) (ys : List LoweredSlotAig)
    (h : lowerSlotsAux xs = .ok ys) : ys.length = xs.length := by
  simpa using (lowerSlotsRevAux_props xs [] ys h).1

theorem lowerSlotsAux_slot (xs : List ElabHierSlot) (ys : List LoweredSlotAig)
    (h : lowerSlotsAux xs = .ok ys) (i : Nat) (hi : i < xs.length) (hy : i < ys.length) :
    ys[i].slot = xs[i] := by
  simpa using (lowerSlotsRevAux_props xs [] ys h).2.2 i hi (by simpa using hy)

end Detail

/-- Pure, kernel-reducible hierarchical lowering taking an explicit glue `checkElabWf`
witness so `rfl` avoids re-checking large `List.Nodup` proofs in the kernel. -/
def lowerElabHierWithWf (topName : String) (topPortLayout : ModulePortLayout)
    (glueElab : ElabNetlist) (hWf : checkElabWf glueElab = true)
    (slots : Array ElabHierSlot) (ranks? : Option (Array Nat) := none) :
    Except String LoweredHier :=
  let k := slots.size
  let ifaces : Fin k → BlackboxIface := fun s => (slots[s]).portLayout.iface
  let topNIn := topPortLayout.iface.nIn
  let topNOut := topPortLayout.iface.nOut
  if hIn : glueElab.piIds.size = topNIn + prefixSum (fun s => (ifaces s).nOut) k then
    if hOut : glueElab.poSigs.size = topNOut + prefixSum (fun s => (ifaces s).nIn) k then
      match hGlueLowFast : lowerElabToAigFast glueElab with
      | .error e => .error e
      | .ok (glueAig, glueNextLits, glueOutLits) =>
        have hGlueLow : lowerElabToAig glueElab = .ok (glueAig, glueNextLits, glueOutLits) :=
          (lowerElabToAigFast_eq glueElab).symm.trans hGlueLowFast
        match hSubLow : Detail.lowerSlotsAux slots.toList with
        | .error e => .error e
        | .ok loweredList =>
          let loweredArr := loweredList.toArray
          have hArrSz : loweredArr.size = k := by
            simpa [loweredArr, k] using
              Detail.lowerSlotsAux_length slots.toList loweredList hSubLow
          let inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn :=
            fun s => (slots[s]).portLayout.inLayout
          let outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut :=
            fun s => (slots[s]).portLayout.outLayout
          let glueMasks := computeGlueFieldMasks ifaces inLayouts outLayouts
            topNIn topNOut glueAig glueOutLits
          let outFields : Fin k → Nat := fun s => (outLayouts s).fields.size
          let inFields : Fin k → Nat := fun s => (inLayouts s).fields.size
          let fieldDep : FieldDep k inFields outFields :=
            { subDep := fun s gIdx fIdx =>
                let ls := loweredArr[s.val]'(by omega)
                (ls.masks.getD gIdx.val 0).testBit fIdx.val
            , glueDep := fun s' f' s gIdx =>
                (glueMasks s' |>.getD f'.val 0).testBit (prefixSum outFields s.val + gIdx.val) }
          let edges := collectFieldEdges fieldDep
          let numNodes := prefixSum inFields k + prefixSum outFields k
          let ranksRes : Except String (Array Nat) :=
            match ranks? with
            | some rs =>
              if checkFieldAcyclic edges rs then Except.ok rs
              else Except.error "provided field ranks violate hierarchical acyclicity"
            | none => computeFieldRanks numNodes edges
          match ranksRes with
          | .error e => .error e
          | .ok ranks =>
            if hAcyc : checkFieldAcyclic edges ranks then
              let glue := mkElabGlueCircuit ifaces topNIn topNOut glueElab hIn
                glueAig glueNextLits glueOutLits
              let subs : (s : Fin k) → SeqCircuit := fun s =>
                let ls := loweredArr[s.val]'(by omega)
                mkElabSeqCircuit (slots[s]).elabNet ls.aig ls.nextLits ls.outLits
              have hGlueWfAig : glueAig.Wf := (lowerElabToAig_sound hWf hGlueLow).1
              have hSubGet : ∀ s : Fin k,
                  (loweredArr[s.val]'(by omega)).slot = slots[s] := fun s =>
                Detail.lowerSlotsAux_slot slots.toList loweredList hSubLow s.val s.isLt
                  (by have h1 : s.val < loweredArr.size := by omega
                      simpa [loweredArr] using h1)
              have hSubLowFn : ∀ s : Fin k,
                  lowerElabToAig (slots[s]).elabNet =
                    Except.ok ((loweredArr[s.val]'(by omega)).aig,
                               (loweredArr[s.val]'(by omega)).nextLits,
                               (loweredArr[s.val]'(by omega)).outLits) := by
                intro s
                rw [← hSubGet s]
                exact (loweredArr[s.val]'(by omega)).lowEq
              have hSubMasksEq : ∀ s : Fin k,
                  (loweredArr[s.val]'(by omega)).masks =
                    computeSubFieldMasks (loweredArr[s.val]'(by omega)).aig
                      (inLayouts s) (outLayouts s) (loweredArr[s.val]'(by omega)).outLits := by
                intro s
                have hCongr : ∀ (a b : ElabHierSlot) (_ : a = b) (g : Aig) (ol : Array UInt32),
                    computeSubFieldMasks g a.portLayout.inLayout a.portLayout.outLayout ol =
                    computeSubFieldMasks g b.portLayout.inLayout b.portLayout.outLayout ol := by
                  rintro a _ rfl _ _; rfl
                exact ((loweredArr[s.val]'(by omega)).masksEq).trans
                  (hCongr _ _ (hSubGet s) _ _)
              let spec : FieldHierSpec k ifaces :=
                FieldHierSpec.ofFieldDep inLayouts outLayouts glue subs
                  (fun s => (slots[s]).hIn) (fun s => (slots[s]).hOut)
                  fieldDep ranks
                  (fun s => by
                    have hLsWf : (loweredArr[s.val]'(by omega)).aig.Wf :=
                      (lowerElabToAig_sound (slots[s]).hWf (hSubLowFn s)).1
                    have hResp := subFieldMasks_respectsField
                      (nextLits := (loweredArr[s.val]'(by omega)).nextLits)
                      (outLits := (loweredArr[s.val]'(by omega)).outLits)
                      hLsWf (slots[s]).hIn (slots[s]).hOut (inLayouts s) (outLayouts s)
                    dsimp only [fieldDep, subs]
                    rw [hSubMasksEq s]
                    exact hResp)
                  (glueFieldMasks_respectsField ifaces inLayouts outLayouts
                    topNIn topNOut glueElab hIn glueAig hGlueWfAig glueNextLits glueOutLits)
              let constPins : (s : Fin k) → List (Fin (ifaces s).nIn × Bool) :=
                fun s => slotConstPins ifaces topNOut glueElab.poSigs s
              Except.ok
                { topName := topName, topPortLayout := topPortLayout, k := k
                , slotModNames := fun s => (slots[s]).modName
                , slotInstNames := fun s => (slots[s]).instName
                , ifaces := ifaces, inLayouts := inLayouts, outLayouts := outLayouts
                , glueElab := glueElab, glueAig := glueAig
                , glueNextLits := glueNextLits, glueOutLits := glueOutLits
                , glueLowEq := hGlueLow, glueWf := hWf, glueInEq := hIn, glueOutEq := hOut
                , subElabs := fun s => (slots[s]).elabNet
                , subAigs := fun s => (loweredArr[s.val]'(by omega)).aig
                , subNextLits := fun s => (loweredArr[s.val]'(by omega)).nextLits
                , subOutLits := fun s => (loweredArr[s.val]'(by omega)).outLits
                , subLowEq := hSubLowFn, subWf := fun s => (slots[s]).hWf
                , subInEq := fun s => (slots[s]).hIn, subOutEq := fun s => (slots[s]).hOut
                , constPins := constPins, constPinsEq := fun _ => rfl
                , spec := spec, specGlueEq := rfl, acyclicOk := hAcyc }
            else Except.error "field acyclicity check failed"
    else Except.error s!"glue PO count {glueElab.poSigs.size} mismatch"
  else Except.error s!"glue PI count {glueElab.piIds.size} mismatch"

/-- Pure hierarchical lowering checking `checkElabWfFast glueElab` in linear `O(N)` time
and lifting to `lowerElabHierWithWf`. -/
def lowerElabHier (topName : String) (topPortLayout : ModulePortLayout)
    (glueElab : ElabNetlist) (slots : Array ElabHierSlot)
    (ranks? : Option (Array Nat) := none) : Except String LoweredHier :=
  if hWf : checkElabWfFast glueElab then
    lowerElabHierWithWf topName topPortLayout glueElab
      (checkElabWfFast_implies_checkElabWf glueElab hWf) slots ranks?
  else Except.error s!"glue netlist `{topName}` failed structural well-formedness check"

/-- Soundness theorem for field-level acyclicity on any `FieldHierSpec`: if `checkFieldAcyclic`
succeeds on the extracted field-level port graph, then bit-level `Compose.PortAcyclic` holds. -/
theorem lowerHier_fieldAcyclic_sound {k : Nat} {ifaces : Fin k → BlackboxIface}
    (spec : FieldHierSpec k ifaces)
    (hAcyc : checkFieldAcyclic spec.edges spec.ranks = true) :
    PortAcyclic
      (liftSubDep spec.inLayouts spec.outLayouts spec.fieldDep.subDep)
      (liftGlueDep spec.inLayouts spec.outLayouts spec.fieldDep.glueDep)
      (liftRank spec.inLayouts spec.outLayouts
        (FieldRank.ofArray (fun s => (spec.inLayouts s).fields.size)
          (fun s => (spec.outLayouts s).fields.size) spec.ranks)) :=
  fieldCheck_lifts_portAcyclic spec.inLayouts spec.outLayouts spec.fieldDep
    spec.edges spec.ranks spec.subDepCovered spec.glueDepCovered hAcyc

private theorem constPinsAssume_glue_congr {k : Nat} {ifaces : Fin k → BlackboxIface}
    {s : Fin k} {g1 g2 : GlueCircuit k ifaces} (heq : g1 = g2)
    {pins : List (Fin (ifaces s).nIn × Bool)}
    (h2 : ∀ inp gSt subOut, ConstPinsAssume pins (g2.subInFn inp gSt subOut s))
    (inp : Bits g1.nIn) (gSt : Bits g1.nReg) (subOut : (t : Fin k) → Bits (ifaces t).nOut) :
    ConstPinsAssume pins (g1.subInFn inp gSt subOut s) := by
  subst heq
  exact h2 inp gSt subOut

/-- Soundness theorem for constant-pin assumptions on any `LoweredHier`: the lowered glue
module automatically satisfies every `ConstPinsAssume (h.constPins s)` constraint. -/
theorem lowerHier_constPins_sound (h : LoweredHier) :
    ∀ s inp gSt subOut,
      ConstPinsAssume (h.constPins s) (h.spec.glue.subInFn inp gSt subOut s) := by
  intro s inp gSt subOut
  have hConst := loweredGlue_satisfies_constPins h.ifaces h.topPortLayout.iface.nIn
    h.topPortLayout.iface.nOut h.glueElab h.glueWf h.glueInEq h.glueOutEq
    h.glueAig h.glueNextLits h.glueOutLits h.glueLowEq s
  rw [h.constPinsEq s]
  exact constPinsAssume_glue_congr h.specGlueEq hConst inp gSt subOut

/-- Hierarchical equivalence composition theorem for lowered multi-module designs:
if every corresponding child slot satisfies `StepMiterHolds` and the top-level glue satisfies
`GlueStepMiterHolds`, with constant-tied pin assumptions automatically discharged by the glue,
then the composed hierarchical circuits are cycle-for-cycle `TraceEquiv`. -/
theorem lowerHier_traceEquiv {k : Nat} {ifaces : Fin k → BlackboxIface}
    (specG specI : FieldHierSpec k ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (subR subInv : (s : Fin k) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop)
    (constPins : (s : Fin k) → List (Fin (ifaces s).nIn × Bool))
    (extraAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop)
    (hGlueConst : ∀ s inp gSt subOut,
      ConstPinsAssume (constPins s) (specI.glue.subInFn inp gSt subOut s))
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue extraAssume)
    (hSubs : ∀ s : Fin k,
      StepMiterHolds (specG.subs s) (specI.subs s)
        ((specI.subInOk s).trans (specG.subInOk s).symm)
        ((specI.subOutOk s).trans (specG.subOutOk s).symm)
        (subR s) (subInv s))
    (hDomG : ∀ s inp' stG,
      ConstPinsAssume (constPins s) inp' → extraAssume s inp' →
      (specG.subs s).assume (Bits.cast (specG.subInOk s).symm inp') stG)
    (hDomI : ∀ s inp' stI,
      ConstPinsAssume (constPins s) inp' → extraAssume s inp' →
      (specI.subs s).assume (Bits.cast (specI.subInOk s).symm inp') stI) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
          R_glue subR stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI)
          Inv_glue subInv stG stI) := by
  let subInAssume : (s : Fin k) → Bits (ifaces s).nIn → Prop :=
    fun s inp' => ConstPinsAssume (constPins s) inp' ∧ extraAssume s inp'
  refine compose_equiv_of_fieldAcyclic specG specI hAcyclicG hAcyclicI
    hIn hOut R_glue Inv_glue subR subInv subInAssume ?_ hSubs
    (fun s inp' stG h => hDomG s inp' stG h.1 h.2)
    (fun s inp' stI h => hDomI s inp' stI h.1 h.2)
  intro inp gStG gStI subOut
  dsimp only
  intro hAG hAI hRG hIG
  have hg := hGlue inp gStG gStI subOut hAG hAI hRG hIG
  exact ⟨hg.1, hg.2.1, hg.2.2.1, fun s =>
    ⟨(hg.2.2.2 s).1, hGlueConst s (Bits.cast hIn.symm inp) gStI subOut, (hg.2.2.2 s).2⟩⟩

/-- Instance-reuse specialization of `lowerHier_traceEquiv` wrapping
`FieldCompose.compose_reuse_identical_of_fieldAcyclic`: prove `StepMiterHolds` for a replicated
child module pair `(coreG, coreI)` ONCE and instantiate it across `nRep` identical slots
alongside `nOther` other slots, with constant-tied pin assumptions automatically discharged. -/
theorem lowerHier_reuse_traceEquiv {nRep nOther : Nat}
    {ifaces : Fin (nRep + nOther) → BlackboxIface}
    (specG specI : FieldHierSpec (nRep + nOther) ifaces)
    (hAcyclicG : checkFieldAcyclic specG.edges specG.ranks = true)
    (hAcyclicI : checkFieldAcyclic specI.edges specI.ranks = true)
    (hIn : specI.glue.nIn = specG.glue.nIn) (hOut : specI.glue.nOut = specG.glue.nOut)
    (coreIface : BlackboxIface)
    (coreG coreI : SeqCircuit)
    (hCoreInG : coreG.nIn = coreIface.nIn) (hCoreOutG : coreG.nOut = coreIface.nOut)
    (hCoreInI : coreI.nIn = coreIface.nIn) (hCoreOutI : coreI.nOut = coreIface.nOut)
    (hRepIface : ∀ s : Fin (nRep + nOther), s.val < nRep → ifaces s = coreIface)
    (hRepSubG : ∀ s : Fin (nRep + nOther), s.val < nRep → specG.subs s = coreG)
    (hRepSubI : ∀ s : Fin (nRep + nOther), s.val < nRep → specI.subs s = coreI)
    (coreR coreInv : Bits coreG.nReg → Bits coreI.nReg → Prop)
    (coreConstPins : List (Fin coreIface.nIn × Bool))
    (coreExtraAssume : Bits coreIface.nIn → Prop)
    (hCoreStep :
      StepMiterHolds coreG coreI
        (hCoreInI.trans hCoreInG.symm) (hCoreOutI.trans hCoreOutG.symm)
        coreR coreInv)
    (hCoreDomG : ∀ inp' stG,
      ConstPinsAssume coreConstPins inp' → coreExtraAssume inp' →
      coreG.assume (Bits.cast hCoreInG.symm inp') stG)
    (hCoreDomI : ∀ inp' stI,
      ConstPinsAssume coreConstPins inp' → coreExtraAssume inp' →
      coreI.assume (Bits.cast hCoreInI.symm inp') stI)
    (R_glue Inv_glue : Bits specG.glue.nReg → Bits specI.glue.nReg → Prop)
    (otherR otherInv :
      (s : Fin (nRep + nOther)) → Bits (specG.subs s).nReg → Bits (specI.subs s).nReg → Prop)
    (otherConstPins : (s : Fin (nRep + nOther)) → List (Fin (ifaces s).nIn × Bool))
    (otherExtraAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop)
    (hOtherSteps : ∀ s : Fin (nRep + nOther), ¬ s.val < nRep →
      StepMiterHolds (specG.subs s) (specI.subs s)
        ((specI.subInOk s).trans (specG.subInOk s).symm)
        ((specI.subOutOk s).trans (specG.subOutOk s).symm)
        (otherR s) (otherInv s))
    (hOtherDomG : ∀ s, ¬ s.val < nRep → ∀ inp' stG,
      ConstPinsAssume (otherConstPins s) inp' → otherExtraAssume s inp' →
      (specG.subs s).assume (Bits.cast (specG.subInOk s).symm inp') stG)
    (hOtherDomI : ∀ s, ¬ s.val < nRep → ∀ inp' stI,
      ConstPinsAssume (otherConstPins s) inp' → otherExtraAssume s inp' →
      (specI.subs s).assume (Bits.cast (specI.subInOk s).symm inp') stI)
    (hGlueConst : ∀ (s : Fin (nRep + nOther)) inp gSt subOut,
      if h : s.val < nRep then
        ConstPinsAssume coreConstPins
          (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h))
            (specI.glue.subInFn inp gSt subOut s))
      else
        ConstPinsAssume (otherConstPins s) (specI.glue.subInFn inp gSt subOut s))
    (hGlue : GlueStepMiterHolds specG.glue specI.glue hIn hOut R_glue Inv_glue
      (fun s inp' =>
        if h : s.val < nRep then
          coreExtraAssume (Bits.cast (congrArg BlackboxIface.nIn (hRepIface s h)) inp')
        else otherExtraAssume s inp')) :
    TraceEquiv
      (composeCircuit (specG.toHierSystem hAcyclicG))
      (composeCircuit (specI.toHierSystem hAcyclicI)) hIn hOut
      (fun stG stI =>
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) R_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreR (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                    (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherR s stGs stIs) stG stI ∧
        ProdStateRel (specG.toHierSystem hAcyclicG) (specI.toHierSystem hAcyclicI) Inv_glue
          (fun s stGs stIs =>
            if h : s.val < nRep then
              coreInv (Bits.cast (congrArg SeqCircuit.nReg (hRepSubG s h)) stGs)
                      (Bits.cast (congrArg SeqCircuit.nReg (hRepSubI s h)) stIs)
            else otherInv s stGs stIs) stG stI) := by
  let coreAssume : Bits coreIface.nIn → Prop :=
    fun inp' => ConstPinsAssume coreConstPins inp' ∧ coreExtraAssume inp'
  let otherAssume : (s : Fin (nRep + nOther)) → Bits (ifaces s).nIn → Prop :=
    fun s inp' => ConstPinsAssume (otherConstPins s) inp' ∧ otherExtraAssume s inp'
  refine compose_reuse_identical_of_fieldAcyclic specG specI hAcyclicG hAcyclicI
    hIn hOut coreIface coreG coreI hCoreInG hCoreOutG hCoreInI hCoreOutI
    hRepIface hRepSubG hRepSubI coreR coreInv coreAssume
    hCoreStep (fun inp' stG h => hCoreDomG inp' stG h.1 h.2)
    (fun inp' stI h => hCoreDomI inp' stI h.1 h.2)
    R_glue Inv_glue otherR otherInv otherAssume
    hOtherSteps (fun s hn inp' stG h => hOtherDomG s hn inp' stG h.1 h.2)
    (fun s hn inp' stI h => hOtherDomI s hn inp' stI h.1 h.2) ?_
  intro inp gStG gStI subOut
  dsimp only
  intro hAG hAI hRG hIG
  have hg := hGlue inp gStG gStI subOut hAG hAI hRG hIG
  refine ⟨hg.1, hg.2.1, hg.2.2.1, fun s => ?_⟩
  have hs := hg.2.2.2 s
  refine ⟨hs.1, ?_⟩
  have hc := hGlueConst s (Bits.cast hIn.symm inp) gStI subOut
  by_cases h : s.val < nRep
  · simp only [h, ↓reduceDIte, coreAssume]
    simp only [h, ↓reduceDIte] at hc hs
    exact ⟨hc, hs.2⟩
  · simp only [h, ↓reduceDIte, otherAssume]
    simp only [h, ↓reduceDIte] at hc hs
    exact ⟨hc, hs.2⟩

/-! ## 5. Full Multi-Module Structural Verilog Hierarchical Lowering (`lowerHierDesign`) -/

namespace Detail

/-- Validate submodule port connections against `declaredPorts`: rejects duplicate port names
and unknown/misspelled port names on `instName`. -/
def buildValidatedConnMap (instName modName : String) (declaredPorts : List NetDecl)
    (conns : List PortConn) : Except String (Std.HashMap String (Option Expr)) := do
  let mut validSet : Std.HashSet String := {}
  for d in declaredPorts do
    validSet := validSet.insert d.name
  let mut m : Std.HashMap String (Option Expr) := {}
  for c in conns do
    if m.contains c.port then
      .error s!"duplicate port connection `.{c.port}` on instance `{instName}`"
    if !validSet.contains c.port then
      .error s!"unknown port `.{c.port}` on submodule `{modName}` (`{instName}`)"
    m := m.insert c.port c.expr
  .ok m

structure CachedChildElab where
  portLayout : ModulePortLayout
  elabNet : ElabNetlist
  hWf : checkElabWf elabNet = true
  hIn : elabNet.piIds.size = portLayout.iface.nIn
  hOut : elabNet.poSigs.size = portLayout.iface.nOut

def buildElabSlotsCached (design : Array NetModule) (lib : CellLib)
    (subInsts : List CellInst) :
    Except String (Array ElabHierSlot × List ModulePortLayout) := do
  let mut modMap : Std.HashMap String NetModule := {}
  for m in design do
    modMap := modMap.insert m.name m
  let mut cache : Std.HashMap String CachedChildElab := {}
  let mut slots : Array ElabHierSlot := Array.mkEmpty subInsts.length
  let mut pls : Array ModulePortLayout := Array.mkEmpty subInsts.length
  for inst in subInsts do
    let cached : CachedChildElab ←
      match cache.get? inst.cellType with
      | some c => .ok c
      | none =>
        let some cm := modMap.get? inst.cellType
          | .error s!"unknown submodule `{inst.cellType}` on `{inst.instName}`"
        if !cm.subInsts.isEmpty then
          .error s!"nested hierarchy inside `{cm.name}` is not flattened here"
        let pl ← modulePortLayoutFast cm.raw
        let (nl, _) ← elaborateModule cm.raw lib
        if hWf : checkElabWfFast nl then
          if hIn : nl.piIds.size = pl.iface.nIn then
            if hOut : nl.poSigs.size = pl.iface.nOut then
              let entry : CachedChildElab :=
                { portLayout := pl, elabNet := nl
                , hWf := checkElabWfFast_implies_checkElabWf nl hWf
                , hIn := hIn, hOut := hOut }
              cache := cache.insert inst.cellType entry
              .ok entry
            else .error s!"child `{cm.name}` PO width mismatch"
          else .error s!"child `{cm.name}` PI width mismatch"
        else .error s!"child `{cm.name}` failed structural well-formedness check"
    slots := slots.push
      { modName := inst.cellType, instName := inst.instName
      , portLayout := cached.portLayout, elabNet := cached.elabNet
      , hWf := cached.hWf, hIn := cached.hIn, hOut := cached.hOut }
    pls := pls.push cached.portLayout
  .ok (slots, pls.toList)

end Detail

/-- Elaborate a top-level glue `NetModule` and its child instances `subPls` into an
`ElabNetlist` whose `piIds` append child output nets after top primary inputs and whose
`poSigs` append child input expressions (including constants `1'b0`/`1'b1`) after top
primary outputs, in linear `O(N)` time. -/
def elaborateGlueModule (topMod : NetModule) (subPls : List ModulePortLayout)
    (lib : CellLib) : Except String (ElabNetlist × ClockTraceReport) := do
  if topMod.raw.isBlackbox then
    .error s!"cannot lower blackbox module `{topMod.name}` as top-level glue"
  let decls ← validateModuleDecls topMod.raw
  validateUniqueInstNames topMod.raw
  let leafMod := topMod.toLeafModule
  let drvMap ← buildTraceDriverMap leafMod lib
  let report ← traceModuleClocks leafMod lib
  checkSingleClockDomain report
  let (topPiIds, topPoSigs, st0) ← collectModulePorts topMod.raw decls {}
  let mut topPiSet : Std.HashSet NetId := {}
  for id in topPiIds do topPiSet := topPiSet.insert id
  let mut st := st0
  let mut childOutIds : Array NetId := #[]
  let mut childOutSet : Std.HashSet NetId := {}
  let mut childInSigs : Array NetSig := #[]
  let mut dummyIdx : Nat := 0
  for (inst, pl) in topMod.subInsts.zip subPls do
    let connMap ←
      Detail.buildValidatedConnMap inst.instName pl.moduleName (pl.inDecls ++ pl.outDecls)
        inst.conns
    for d in pl.outDecls do
      match connMap.get? d.name |>.join with
      | none =>
        for _ in List.range d.width do
          let nb : NetBit := { name := s!"__unconn_{inst.instName}_{dummyIdx}", bit := 0 }
          let (did, st') := st.internBit nb; st := st'; dummyIdx := dummyIdx + 1
          if topPiSet.contains did || childOutSet.contains did then
            .error s!"internal dummy net collision on `{inst.instName}`"
          childOutIds := childOutIds.push did
          childOutSet := childOutSet.insert did
      | some e =>
        let sigs ← flattenExpr decls e
        if sigs.length != d.width then
          .error s!"submodule `{inst.instName}` output `.{d.name}` width mismatch"
        for sig in sigs do
          match sig with
          | .const _ => .error s!"`{inst.instName}.{d.name}` cannot drive constant"
          | .net nb =>
            let (oid, st') := st.internBit nb; st := st'
            if topPiSet.contains oid then
              .error s!"`{inst.instName}.{d.name}` cannot drive top input"
            if childOutSet.contains oid then
              .error s!"multiple drivers on `{nb.name}[{nb.bit}]`"
            childOutIds := childOutIds.push oid
            childOutSet := childOutSet.insert oid
    for d in pl.inDecls do
      let some e := connMap.get? d.name |>.join
        | .error s!"submodule `{inst.instName}` missing required input port `.{d.name}`"
      let sigs ← flattenExpr decls e
      if sigs.length != d.width then
        .error s!"submodule `{inst.instName}` input `.{d.name}` width mismatch"
      for sig in sigs do
        let (nsig, st') := st.internSignal sig; st := st'
        childInSigs := childInSigs.push nsig
  let mut drivers : Array CombNetDriver := #[]
  let mut flops : Array ElabFlop := #[]
  for a in leafMod.assigns do
    let lhsSigs ← flattenExpr decls a.lhs; let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"assign width mismatch: LHS {lhsSigs.length} vs RHS {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "cannot assign to constant"
      | .net lnb =>
        let (lid, st1) := st.internBit lnb; let (rsig, st2) := st1.internSignal r; st := st2
        drivers := drivers.push { outId := lid, expr := netSigToCombExpr rsig }
  for inst in leafMod.insts do
    match lib.lookup inst.cellType with
    | none => .error s!"unknown leaf cell `{inst.cellType}` on `{inst.instName}`"
    | some (.comb spec) =>
      let mut pinMap : Std.HashMap String NetSig := {}
      for inPin in spec.inputs do
        let sig ← requirePortSignal decls inst.instName inst.conns inPin
        let (nsig, st') := st.internSignal sig; st := st'; pinMap := pinMap.insert inPin nsig
      for (outPin, cexpr) in spec.outputs do
        match ← findPortSignal? decls inst.conns outPin with
        | none => pure ()
        | some (.const _) =>
          .error s!"output port `.{outPin}` of `{inst.instName}` cannot drive constant"
        | some (.net outNb) =>
          let (oid, st') := st.internBit outNb; st := st'
          drivers := drivers.push { outId := oid, expr := ← substCombExprPins pinMap cexpr }
    | some (.latch spec) =>
      if !spec.transparent then
        .error s!"non-transparent latch `{inst.cellType}` (`{inst.instName}`) not supported"
      let dSig ← requirePortSignal decls inst.instName inst.conns spec.dPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      validateTransparentLatchEnable drvMap report inst.cellType inst.instName spec enSig
      let (dNSig, st1) := st.internSignal dSig
      let (_, st1b) := st1.internSignal enSig; st := st1b
      let dExpr := netSigToCombExpr dNSig
      match ← findPortSignal? decls inst.conns spec.qPin with
      | none => pure ()
      | some (.const _) => .error s!"latch `{inst.instName}` `.{spec.qPin}` cannot drive constant"
      | some (.net qNb) =>
        let (qId, st2) := st.internBit qNb; st := st2
        drivers := drivers.push { outId := qId, expr := dExpr }
      match spec.qnPin with
      | none => pure ()
      | some qnP =>
        match ← findPortSignal? decls inst.conns qnP with
        | none => pure ()
        | some (.const _) => .error s!"latch `{inst.instName}` `.{qnP}` cannot drive constant"
        | some (.net qnNb) =>
          let (qnId, st2) := st.internBit qnNb; st := st2
          drivers := drivers.push { outId := qnId, expr := .not dExpr }
    | some (.icg spec) =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let enSig ← requirePortSignal decls inst.instName inst.conns spec.enPin
      let teSig? ← match spec.tePin with
        | some tp => findPortSignal? decls inst.conns tp
        | none => .ok none
      let clkOrig ← traceClockSignalFast drvMap (drvMap.size + 2) {} clkSig spec.edgePol []
      let (rcNSig, st1) := st.internSignal clkOrig.rootClock
      let (_, st2) := st1.internSignal enSig
      st := match teSig? with | none => st2 | some ts => (st2.internSignal ts).2
      match ← findPortSignal? decls inst.conns spec.gclkPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"ICG `{inst.instName}` output `.{spec.gclkPin}` cannot drive constant"
      | some (.net gNb) =>
        let (gid, st4) := st.internBit gNb
        st := st4
        drivers := drivers.push { outId := gid, expr := netSigToCombExpr rcNSig }
    | some (.dff _) => pure ()
    | some (.blackbox _) => .error s!"blackbox `{inst.cellType}` not supported in glue"
  for tf in report.flops do
    let (qId, st1) := st.internBit tf.qBit; let (dSig, st2) := st1.internSignal tf.dSig
    let (rcSig, st3) := st2.internSignal tf.rootClock; st := st3
    let effDSig : NetSig ←
      match tf.scanNet with
      | none => .ok dSig
      | some (seSig, sePol, siSig) =>
        let (seNSig, st4) := st.internSignal seSig
        let (siNSig, st5) := st4.internSignal siSig; st := st5
        let seActive := sePol.activeBool
        match seNSig with
        | .const b => if b == seActive then .ok siNSig else .ok dSig
        | .net seId =>
          let (muxId, st6) := st.allocFresh; st := st6
          let seExpr : CombNetExpr := if seActive then .net seId else .not (.net seId)
          drivers := drivers.push
            { outId := muxId
            , expr := .ite seExpr (netSigToCombExpr siNSig) (netSigToCombExpr dSig) }
          .ok (.net muxId)
    let mut enConds : Array ElabEnable := #[]
    for ec in tf.effEnables do
      let (eSig, st4) := st.internSignal ec.enSig
      let (teSig?, st5) ← match ec.teSig? with
        | none => .ok (none, st4)
        | some ts => let (ts', st5) := st4.internSignal ts; .ok (some ts', st5)
      st := st5
      enConds := enConds.push { enSig := eSig, enActive := ec.enPol.activeBool, teSig? := teSig? }
    let rstBase : ElabReset ←
      match tf.resetNet with
      | none => .ok { kind := tf.resetKind }
      | some (rSig, rPol, rVal) =>
        let (rnSig, st4) := st.internSignal rSig; st := st4
        .ok { kind := tf.resetKind, sig? := some rnSig
            , active := rPol.activeBool, resetVal := rVal }
    let rst : ElabReset ←
      match tf.presetNet with
      | none => .ok { rstBase with setKind := tf.presetKind }
      | some (pSig, pPol, pVal) =>
        let (pnSig, st4) := st.internSignal pSig; st := st4
        .ok { rstBase with
              setKind := tf.presetKind, setSig? := some pnSig
            , setActive := pPol.activeBool, setVal := pVal }
    match tf.qnBit with
    | none => pure ()
    | some qnNb =>
      let (qnId, st4) := st.internBit qnNb; st := st4
      drivers := drivers.push { outId := qnId, expr := .not (.net qId) }
    flops := flops.push
      { instName := tf.instName, laneIdx := tf.laneIdx, qId := qId, dSig := effDSig
      , enConds := enConds.toList, rst := rst, rootClock := rcSig, clkPol := tf.polarity }
  let allPiIds := topPiIds ++ childOutIds
  let allPoSigs := topPoSigs ++ childInSigs
  let srcs := allPiIds.toList ++ flops.toList.map (·.qId)
  checkAllInternedDriven st srcs drivers.toList
  let sortedDrivers ← topoSortDrivers st.nextId srcs drivers.toList
  let nl : ElabNetlist :=
    { numNets := st.nextId, piIds := allPiIds, poSigs := allPoSigs
    , flops := flops, drivers := sortedDrivers, blackboxes := [] }
  if checkElabWfFast nl && checkAllNetsDrivenFast nl then .ok (nl, report)
  else .error s!"glue netlist `{topMod.name}` failed structural well-formedness check"

/-! ## 6. Linear `O(N)` Multi-Level Hierarchical Flattening & `Aiger19` Lowering -/

namespace Detail

def signalToFlatExpr : Signal → Expr
  | .const b => .const [b]
  | .net nb => .bitSelect nb.name nb.bit

def signalsToFlatExpr : List Signal → Expr
  | [s] => signalToFlatExpr s
  | ss => .concat (ss.map signalToFlatExpr)

def resolveFlatSignal (pfx : String) (bindings : Std.HashMap NetBit Signal) : Signal → Signal
  | .const b => .const b
  | .net nb =>
    match bindings.get? nb with
    | some s => s
    | none =>
      if pfx.isEmpty then .net nb
      else .net { name := s!"{pfx}/{nb.name}", bit := nb.bit }

def resolveFlatExpr (decls : NetDeclTable) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (e : Expr) : Except String (List Signal) := do
  let sigs ← flattenExpr decls e
  .ok (sigs.map (resolveFlatSignal pfx bindings))

def rewriteInstConns (decls : NetDeclTable) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (conns : List PortConn) :
    Except String (List PortConn) := do
  let mut out : Array PortConn := Array.mkEmpty conns.length
  for c in conns do
    match c.expr with
    | none => out := out.push { port := c.port, expr := none }
    | some e =>
      let sigs ← resolveFlatExpr decls pfx bindings e
      out := out.push { port := c.port, expr := some (signalsToFlatExpr sigs) }
  .ok out.toList

def checkExprNotLocalInput (modName : String) (decls : NetDeclTable) (e : Expr) :
    Except String Unit := do
  let sigs ← flattenExpr decls e
  for s in sigs do
    match s with
    | .const _ => .error s!"cannot drive constant expression in module `{modName}`"
    | .net nb =>
      if (decls.get? nb.name).bind (·.dir) == some .input then
        .error s!"cannot drive input port `{nb.name}` in module `{modName}`"

def checkLeafOutputsNotLocalInput (modName : String) (decls : NetDeclTable) (lib : CellLib)
    (inst : CellInst) : Except String Unit := do
  let some kind := lib.lookup inst.cellType
    | .error s!"unknown leaf cell `{inst.cellType}` on `{inst.instName}`"
  validateCellInstConns decls inst kind
  let checkPort (p : String) : Except String Unit := do
    match inst.conns.find? (fun c => c.port == p) with
    | some { expr := some e, .. } => checkExprNotLocalInput modName decls e
    | _ => .ok ()
  match kind with
  | .comb spec =>
    for (outPin, _) in spec.outputs do checkPort outPin
  | .icg spec => checkPort spec.gclkPin
  | .dff spec =>
    for lane in spec.lanes do
      checkPort lane.qPin
      match lane.qnPin with | some qnp => checkPort qnp | none => pure ()
  | .latch spec =>
    checkPort spec.qPin
    match spec.qnPin with | some qnp => checkPort qnp | none => pure ()
  | .blackbox spec =>
    for p in spec.ports do
      if p.dir == .output then checkPort p.name

def modulePortListFast (m : NetlistModule) (decls : NetDeclTable) :
    Except String (List NetDecl) := do
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else
      m.ports
  let mut out : Array NetDecl := Array.mkEmpty portNames.length
  for pName in portNames do
    match decls.get? pName with
    | some d =>
      match d.dir with
      | some .input | some .output => out := out.push d
      | some .inout =>
        .error s!"inout port `{pName}` in module `{m.name}` is not supported"
      | none =>
        .error s!"port `{pName}` in module `{m.name}` lacks input/output direction"
    | none => .error s!"port `{pName}` in module `{m.name}` has no declaration"
  .ok out.toList

def blackboxSpecOfPorts (ports : List NetDecl) : BlackboxCellSpec :=
  { ports := ports.filterMap fun d =>
      d.dir.map fun dir => { name := d.name, dir := dir, width := d.width } }

structure FlattenCtx where
  modMap : Std.HashMap String NetModule
  declCache : Std.HashMap String NetDeclTable
  portCache : Std.HashMap String (List NetDecl)
  blackboxMods : Std.HashSet String
  lib : CellLib

structure FlattenAcc where
  decls : Array NetDecl := #[]
  declSet : Std.HashSet String := {}
  instSet : Std.HashSet String := {}
  pfxSet : Std.HashSet String := {}
  topInputSet : Std.HashSet String := {}
  requiredDriven : Array NetBit := #[]
  assigns : Array AssignStmt := #[]
  insts : Array CellInst := #[]
  bbMap : Std.HashMap String CellKind := {}

def flattenModuleFuel (ctx : FlattenCtx) :
    Nat → Std.HashSet String → NetModule → String → Std.HashMap NetBit Signal →
      FlattenAcc → Except String FlattenAcc
  | 0, _, mod, _, _, _ =>
    .error s!"module hierarchy depth limit exceeded while flattening `{mod.name}`"
  | fuel + 1, active, mod, pfx, bindings, acc0 => do
    if active.contains mod.name then
      .error s!"cyclic module instantiation involving `{mod.name}`"
    let active' := active.insert mod.name
    let decls := ctx.declCache.getD mod.name (buildDeclTable mod.raw)
    let mut acc := acc0
    if !pfx.isEmpty then
      for d in mod.raw.decls do
        if (decls.get? d.name).all (·.dir.isNone) then
          let flatName := s!"{pfx}/{d.name}"
          if acc.declSet.contains flatName then
            .error s!"hierarchical net name collision on `{flatName}`"
          acc :=
            { acc with
              declSet := acc.declSet.insert flatName
              decls := acc.decls.push { dir := none, range := d.range, name := flatName } }
    for a in mod.raw.assigns do
      checkExprNotLocalInput mod.name decls a.lhs
      let lhsSigs ← resolveFlatExpr decls pfx bindings a.lhs
      let rhsSigs ← resolveFlatExpr decls pfx bindings a.rhs
      if lhsSigs.length != rhsSigs.length then
        .error s!"assign width mismatch in `{mod.name}`: {lhsSigs.length} vs {rhsSigs.length}"
      for l in lhsSigs do
        match l with
        | .const _ => .error s!"cannot assign to constant in `{mod.name}`"
        | .net lnb =>
          if acc.topInputSet.contains lnb.name then
            .error s!"cannot assign to primary input `{lnb.name}`"
      acc := { acc with
        assigns := acc.assigns.push
          { lhs := signalsToFlatExpr lhsSigs, rhs := signalsToFlatExpr rhsSigs } }
    for inst in mod.leafInsts do
      checkLeafOutputsNotLocalInput mod.name decls ctx.lib inst
      let conns' ← rewriteInstConns decls pfx bindings inst.conns
      let name' := if pfx.isEmpty then inst.instName else s!"{pfx}/{inst.instName}"
      if acc.instSet.contains name' then
        .error s!"hierarchical instance name collision on `{name'}`"
      acc :=
        { acc with
          instSet := acc.instSet.insert name'
          insts := acc.insts.push
            { cellType := inst.cellType, instName := name', conns := conns' } }
    for subInst in mod.subInsts do
      let some cm := ctx.modMap.get? subInst.cellType
        | .error s!"unknown submodule `{subInst.cellType}` on `{subInst.instName}`"
      let childPfx := if pfx.isEmpty then subInst.instName else s!"{pfx}/{subInst.instName}"
      if acc.pfxSet.contains childPfx then
        .error s!"hierarchical instance prefix collision on `{childPfx}`"
      acc := { acc with pfxSet := acc.pfxSet.insert childPfx }
      let subPorts := ctx.portCache.getD cm.name []
      let connMap ← buildValidatedConnMap subInst.instName cm.name subPorts subInst.conns
      if cm.raw.isBlackbox || ctx.blackboxMods.contains cm.name then
        if acc.instSet.contains childPfx then
          .error s!"hierarchical instance name collision on `{childPfx}`"
        let mut bbOutTargets : Std.HashSet NetBit := {}
        for d in subPorts do
          match d.dir with
          | some .input =>
            let some e := connMap.get? d.name |>.join
              | .error s!"blackbox submodule `{subInst.instName}` missing input `.{d.name}`"
            let parentSigs ← resolveFlatExpr decls pfx bindings e
            if parentSigs.length != d.width then
              .error s!"blackbox `{subInst.instName}` input `.{d.name}` width mismatch"
          | some .output =>
            match connMap.get? d.name |>.join with
            | none => pure ()
            | some e =>
              checkExprNotLocalInput mod.name decls e
              let parentSigs ← resolveFlatExpr decls pfx bindings e
              if parentSigs.length != d.width then
                .error s!"blackbox `{subInst.instName}` output `.{d.name}` width mismatch"
              for ps in parentSigs do
                match ps with
                | .const _ =>
                  .error s!"blackbox `{subInst.instName}` output `.{d.name}` cannot drive constant"
                | .net pnb =>
                  if acc.topInputSet.contains pnb.name then
                    .error s!"blackbox `{subInst.instName}` `.{d.name}` cannot drive input"
                  if bbOutTargets.contains pnb then
                    .error s!"blackbox `{subInst.instName}` drives `{pnb.name}[{pnb.bit}]` twice"
                  bbOutTargets := bbOutTargets.insert pnb
          | _ => .error s!"unsupported port direction on `{cm.name}.{d.name}`"
        let conns' ← rewriteInstConns decls pfx bindings subInst.conns
        let bbMap' :=
          if acc.bbMap.contains cm.name then acc.bbMap
          else acc.bbMap.insert cm.name (.blackbox (blackboxSpecOfPorts subPorts))
        acc :=
          { acc with
            instSet := acc.instSet.insert childPfx
            insts := acc.insts.push
              { cellType := subInst.cellType, instName := childPfx, conns := conns' }
            bbMap := bbMap' }
      else
        let mut childBindings : Std.HashMap NetBit Signal := {}
        let mut outTargets : Std.HashSet NetBit := {}
        for d in subPorts do
          match d.dir with
          | some .input =>
            let some e := connMap.get? d.name |>.join
              | .error s!"submodule `{subInst.instName}` missing required input port `.{d.name}`"
            let parentSigs ← resolveFlatExpr decls pfx bindings e
            if parentSigs.length != d.width then
              .error s!"submodule `{subInst.instName}` input `.{d.name}` width mismatch"
            for (b, ps) in d.indices.zip parentSigs do
              childBindings := childBindings.insert { name := d.name, bit := b } ps
          | some .output =>
            match connMap.get? d.name |>.join with
            | some e =>
              checkExprNotLocalInput mod.name decls e
              let parentSigs ← resolveFlatExpr decls pfx bindings e
              if parentSigs.length != d.width then
                .error s!"submodule `{subInst.instName}` output `.{d.name}` width mismatch"
              for (b, ps) in d.indices.zip parentSigs do
                match ps with
                | .const _ =>
                  .error s!"submodule `{subInst.instName}` output `.{d.name}` cannot drive constant"
                | .net pnb =>
                  if acc.topInputSet.contains pnb.name then
                    .error s!"submodule `{subInst.instName}` `.{d.name}` cannot drive input"
                  if outTargets.contains pnb then
                    .error s!"submodule `{subInst.instName}` drives `{pnb.name}[{pnb.bit}]` twice"
                  outTargets := outTargets.insert pnb
                  childBindings := childBindings.insert { name := d.name, bit := b } (.net pnb)
                  acc := { acc with requiredDriven := acc.requiredDriven.push pnb }
            | none =>
              let flatOutName := s!"{childPfx}/{d.name}"
              if acc.declSet.contains flatOutName then
                .error s!"hierarchical net name collision on `{flatOutName}`"
              acc :=
                { acc with
                  declSet := acc.declSet.insert flatOutName
                  decls := acc.decls.push { dir := none, range := d.range, name := flatOutName } }
              for b in d.indices do
                let fnb : NetBit := { name := flatOutName, bit := b }
                childBindings := childBindings.insert { name := d.name, bit := b } (.net fnb)
                acc := { acc with requiredDriven := acc.requiredDriven.push fnb }
          | some .inout =>
            .error s!"inout port `{d.name}` on submodule `{cm.name}` is not supported"
          | none =>
            .error s!"port `{d.name}` on submodule `{cm.name}` lacks input/output direction"
        acc ← flattenModuleFuel ctx fuel active' cm childPfx childBindings acc
    .ok acc

end Detail

/-- Flatten an arbitrarily deep acyclic multi-module structural Verilog design starting from
`topName` into a single flat `NetlistModule` + extended `CellLib` (auto-registering any
black-box submodules) in linear `O(N)` time with zero intermediate port `assign` bloat. -/
def flattenDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String (NetlistModule × CellLib) := do
  let mut modMap : Std.HashMap String NetModule := {}
  let mut declCache : Std.HashMap String NetDeclTable := {}
  let mut portCache : Std.HashMap String (List NetDecl) := {}
  for m in design do
    let dt ← validateModuleDecls m.raw
    validateUniqueInstNames m.raw
    let pl ← Detail.modulePortListFast m.raw dt
    modMap := modMap.insert m.name m
    declCache := declCache.insert m.name dt
    portCache := portCache.insert m.name pl
  let some topMod := modMap.get? topName
    | .error s!"top module `{topName}` not found in design"
  if topMod.raw.isBlackbox then
    .error s!"cannot flatten blackbox module `{topName}` as top-level circuit"
  let topDt := declCache.getD topMod.name {}
  let mut initDeclSet : Std.HashSet String := {}
  let mut topInputSet : Std.HashSet String := {}
  for d in topMod.raw.decls do
    initDeclSet := initDeclSet.insert d.name
    if (topDt.get? d.name).bind (·.dir) == some .input then
      topInputSet := topInputSet.insert d.name
  let ctx : Detail.FlattenCtx :=
    { modMap := modMap, declCache := declCache
    , portCache := portCache, blackboxMods := blackboxMods, lib := lib }
  let initAcc : Detail.FlattenAcc :=
    { declSet := initDeclSet, topInputSet := topInputSet }
  let acc ← Detail.flattenModuleFuel ctx (design.size + 1) {} topMod "" {} initAcc
  let flatMod : NetlistModule :=
    { name := topMod.raw.name
    , ports := topMod.raw.ports
    , decls := topMod.raw.decls ++ acc.decls.toList
    , assigns := acc.assigns.toList
    , insts := acc.insts.toList
    , isBlackbox := false }
  let flatLib : CellLib :=
    if acc.bbMap.isEmpty then lib
    else
      ⟨fun nm => match lib.lookup nm with | some k => some k | none => acc.bbMap.get? nm⟩
  let drvMap ← buildTraceDriverMap flatMod flatLib
  for nb in acc.requiredDriven do
    if !drvMap.contains nb then
      .error s!"undriven submodule output net `{nb.name}[{nb.bit}]`"
  .ok (flatMod, flatLib)

/-- Lower a parsed multi-module structural Verilog design (`design` from `parseDesign`)
starting from top-level glue module `topName` into a `LoweredHier` (`FieldHierSpec` +
`Compose.HierSystem`), enforcing a single `(rootClock, polarity)` clock domain across top glue
and all child instances and automatically extracting `PortLayout`s, AIG per-field dependencies,
constant-tied pin assumptions, and acyclic field ranks. -/
def lowerHierDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (ranks? : Option (Array Nat) := none) :
    Except String LoweredHier := do
  let some topMod := findNetModule? design topName
    | .error s!"top module `{topName}` not found in design"
  let (flatMod, flatLib) ← flattenDesign design topName lib
  let flatReport ← traceModuleClocks flatMod flatLib
  checkSingleClockDomain flatReport
  let topPl ← modulePortLayoutFast topMod.raw
  let (slots, subPls) ← Detail.buildElabSlotsCached design lib topMod.subInsts
  let (glueElab, _) ← elaborateGlueModule topMod subPls lib
  lowerElabHier topName topPl glueElab slots ranks?

/-- Flatten an arbitrarily deep hierarchical design and lower it to a `LoweredCircuit` in
linear `O(N)` time. -/
def flattenAndLowerDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String LoweredCircuit := do
  let (flatMod, flatLib) ← flattenDesign design topName lib blackboxMods
  lowerNetlist flatMod flatLib

/-- Flatten an arbitrarily deep hierarchical design and lower it directly to a well-formed
`Aiger19` model in linear `O(N)` time. -/
def flattenAndLowerToAiger19 (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String Aiger19 := do
  let (flatMod, flatLib) ← flattenDesign design topName lib blackboxMods
  lowerNetlistToAiger19 flatMod flatLib

/-- Soundness of multi-level hierarchical flattening + lowering (`<= std3`):
whenever `flattenAndLowerDesign` succeeds with `lc`, `lc.aig.Wf` holds and `lc.toSeqCircuit`
matches gate-by-gate `evalNetlistNext true` / `evalNetlistOut` bit-for-bit. -/
theorem flattenAndLowerDesign_sound (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (lc : LoweredCircuit)
    (h : flattenAndLowerDesign design topName lib blackboxMods = .ok lc) :
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  dsimp only [flattenAndLowerDesign] at h
  cases hfl : flattenDesign design topName lib blackboxMods with
  | error e => rw [hfl] at h; cases h
  | ok pair =>
    rw [hfl] at h; dsimp only [bind, Except.bind] at h
    exact lower_step_sound pair.1 pair.2 lc h

/-- Soundness of multi-level hierarchical flattening + `Aiger19` lowering (`<= std3`). -/
theorem flattenAndLowerToAiger19_sound (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (g19 : Aiger19)
    (h : flattenAndLowerToAiger19 design topName lib blackboxMods = .ok g19) :
    g19.Wf ∧ g19.cons.size = 0 ∧
    ∃ lc : LoweredCircuit, flattenAndLowerDesign design topName lib blackboxMods = .ok lc ∧
      g19.base.I = lc.elabNet.piIds.size ∧
      g19.base.L = lc.elabNet.flops.size ∧
      g19.base.O = lc.elabNet.poSigs.size ∧
      (∀ (inp : Bits lc.elabNet.piIds.size) (st : Bits lc.elabNet.flops.size)
          (hI : lc.elabNet.piIds.size = g19.base.I) (hL : lc.elabNet.flops.size = g19.base.L),
        (∀ i : Fin lc.elabNet.flops.size,
          g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
            (g19.base.latchNext.getD i.val 0) = evalNetlistNext true lc.elabNet inp st i) ∧
        (∀ j : Fin lc.elabNet.poSigs.size,
          g19.base.evalLit (Bits.cast hI inp) (Bits.cast hL st)
            (g19.base.outs.getD j.val 0) = evalNetlistOut lc.elabNet inp st j)) := by
  dsimp only [flattenAndLowerToAiger19] at h
  cases hfl : flattenDesign design topName lib blackboxMods with
  | error e => rw [hfl] at h; cases h
  | ok pair =>
    rw [hfl] at h; dsimp only [bind, Except.bind] at h
    have hs := lowerNetlistToAiger19_sound pair.1 pair.2 g19 h
    rcases hs with ⟨hwf, hcons, lc, hlc, hI, hL, hO, heval⟩
    refine ⟨hwf, hcons, lc, ?_, hI, hL, hO, heval⟩
    dsimp only [flattenAndLowerDesign]; rw [hfl]; dsimp only [bind, Except.bind]; exact hlc

/-- Every hierarchical design lowered via `flattenAndLowerDesign` satisfies
`checkSingleClockDomain` across all flattened leaf and submodule flops (`<= std3`). -/
theorem flattenAndLowerDesign_singleClockDomain (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (lc : LoweredCircuit)
    (h : flattenAndLowerDesign design topName lib blackboxMods = .ok lc) :
    checkSingleClockDomain lc.trace = .ok () := by
  dsimp only [flattenAndLowerDesign] at h
  cases hfl : flattenDesign design topName lib blackboxMods with
  | error _ => rw [hfl] at h; cases h
  | ok pair =>
    rw [hfl] at h; dsimp only [bind, Except.bind] at h
    exact lowerNetlist_singleClockDomain h

end

end LeanQbe.T.Examples.Cec.Netlist.Hier
