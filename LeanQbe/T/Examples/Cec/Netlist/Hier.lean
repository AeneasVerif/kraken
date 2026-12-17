/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashSet.Basic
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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Examples.Cec.Netlist.Hier

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

public section

private def rankStepNeighbors (nbrs : List Nat) (rU : Nat)
    (ig qu rk : Array Nat) : Array Nat × Array Nat × Array Nat :=
  Netlist.Detail.foldList nbrs (ig, qu, rk) fun p v =>
    let (ig, qu, rk) := p
    let rk' := if rk.getD v 0 ≤ rU then rk.set! v (rU + 1) else rk
    let cur := ig.getD v 0
    if cur > 0 then
      let deg' := cur - 1
      let ig' := ig.set! v deg'
      (ig', if deg' == 0 then qu.push v else qu, rk')
    else (ig, qu, rk')

/-- Linear `O(V + E)` Kahn topological longest-path ranker over `FieldEdge`s.
Rejects cycles or out-of-bounds edges and certifies the resulting ranks with
`checkFieldAcyclic`. -/
def computeFieldRanks (numNodes : Nat) (edges : Array FieldEdge) :
    Except String (Array Nat) := do
  let (adj, indeg0) ← Netlist.Detail.foldNatE edges.size
    (Array.replicate numNodes [], Array.replicate numNodes 0) fun i hi acc =>
      let e := edges[i]
      if e.src < numNodes && e.dst < numNodes then
        .ok (acc.1.set! e.src (e.dst :: acc.1.getD e.src []),
             acc.2.set! e.dst (acc.2.getD e.dst 0 + 1))
      else .error "out-of-bounds field edge in hierarchical dependency graph"
  let queue0 := Netlist.Detail.foldNat numNodes (Array.mkEmpty numNodes) fun u _ q =>
    if indeg0.getD u 0 == 0 then q.push u else q
  let ranks := Netlist.Detail.loopFuel (numNodes + 1)
    (0, indeg0, queue0, Array.replicate numNodes 0)
    (fun s =>
      let (qHead, indeg, queue, ranks) := s
      if hq : qHead < queue.size then
        let u := queue[qHead]
        let (ig', qu', rk') := rankStepNeighbors (adj.getD u []) (ranks.getD u 0) indeg queue ranks
        .ok (qHead + 1, ig', qu', rk')
      else .error ranks)
    (fun s => s.2.2.2)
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

private structure LoweredSlotAig where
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
  | ok tri => rcases tri with ⟨g, nextLits, outLits⟩; rcases Except.ok.inj h with rfl; rfl

private def lowerSlotCons (sl : ElabHierSlot) (rest : List LoweredSlotAig) :
    Except String (List LoweredSlotAig) :=
  match lowerOneSlot sl with
  | .error e => .error e
  | .ok item => .ok (item :: rest)

private def lowerSlotsAux (xs : List ElabHierSlot) : Except String (List LoweredSlotAig) :=
  xs.foldrM (m := Except String) lowerSlotCons []

private theorem lowerSlotsAux_props (xs : List ElabHierSlot) (ys : List LoweredSlotAig)
    (h : lowerSlotsAux xs = .ok ys) :
    ys.length = xs.length ∧
    ∀ i (hi : i < xs.length) (hy : i < ys.length), ys[i].slot = xs[i] := by
  induction xs generalizing ys with
  | nil =>
    rcases Except.ok.inj h with rfl
    exact ⟨rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | cons sl rest ih =>
    unfold lowerSlotsAux at h
    rw [List.foldrM_cons] at h
    cases hrest : lowerSlotsAux rest with
    | error _ =>
      change Except.bind (lowerSlotsAux rest) (lowerSlotCons sl) = .ok ys at h
      rw [hrest] at h; cases h
    | ok ys' =>
      change Except.bind (lowerSlotsAux rest) (lowerSlotCons sl) = .ok ys at h
      rw [hrest] at h; unfold lowerSlotCons at h
      cases hlow : lowerOneSlot sl with
      | error _ => rw [hlow] at h; cases h
      | ok item =>
        rw [hlow] at h; rcases Except.ok.inj h with rfl
        have hRec := ih ys' hrest
        refine ⟨congrArg Nat.succ hRec.1, fun i hi hy => ?_⟩
        cases i with
        | zero => exact lowerOneSlotAux_slot sl _ rfl item hlow
        | succ i' => exact hRec.2 i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hy)

private theorem subFieldMasks_slot_congr {a b : ElabHierSlot} (heq : a = b)
    (g : Aig) (ol : Array UInt32) :
    computeSubFieldMasks g a.portLayout.inLayout a.portLayout.outLayout ol =
    computeSubFieldMasks g b.portLayout.inLayout b.portLayout.outLayout ol := by
  subst heq; rfl

private theorem lowerElabHier_subRespects (sl : ElabHierSlot) (ls : LoweredSlotAig)
    (hGet : ls.slot = sl) :
    RespectsFieldOutDeps
      (mkElabSeqCircuit sl.elabNet ls.aig ls.nextLits ls.outLits)
      sl.hIn sl.hOut sl.portLayout.inLayout sl.portLayout.outLayout
      (fun gIdx fIdx => (ls.masks.getD gIdx.val 0).testBit fIdx.val) := by
  have hLow : lowerElabToAig sl.elabNet = .ok (ls.aig, ls.nextLits, ls.outLits) :=
    hGet ▸ ls.lowEq
  rw [ls.masksEq.trans (subFieldMasks_slot_congr hGet _ _)]
  exact subFieldMasks_respectsField (nextLits := ls.nextLits) (outLits := ls.outLits)
    (lowerElabToAig_sound sl.hWf hLow).1 sl.hIn sl.hOut
    sl.portLayout.inLayout sl.portLayout.outLayout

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
        match hSubLow : lowerSlotsAux slots.toList with
        | .error e => .error e
        | .ok loweredList =>
          have hProps := lowerSlotsAux_props slots.toList loweredList hSubLow
          let loweredArr := loweredList.toArray
          have hArrSz : loweredArr.size = k := by
            rw [List.size_toArray, hProps.1, Array.length_toList]
          let lsOf (s : Fin k) : LoweredSlotAig := loweredArr[s.val]'(hArrSz.symm ▸ s.isLt)
          let inLayouts : (s : Fin k) → PortLayout (ifaces s).nIn :=
            fun s => (slots[s]).portLayout.inLayout
          let outLayouts : (s : Fin k) → PortLayout (ifaces s).nOut :=
            fun s => (slots[s]).portLayout.outLayout
          let glueMasks := computeGlueFieldMasks ifaces inLayouts outLayouts
            topNIn topNOut glueAig glueOutLits
          let outFields : Fin k → Nat := fun s => (outLayouts s).fields.size
          let inFields : Fin k → Nat := fun s => (inLayouts s).fields.size
          let fieldDep : FieldDep k inFields outFields :=
            { subDep := fun s gIdx fIdx => ((lsOf s).masks.getD gIdx.val 0).testBit fIdx.val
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
                mkElabSeqCircuit (slots[s]).elabNet (lsOf s).aig (lsOf s).nextLits (lsOf s).outLits
              have hGlueWfAig : glueAig.Wf := (lowerElabToAig_sound hWf hGlueLow).1
              have hSubGet : ∀ s : Fin k, (lsOf s).slot = slots[s] := fun s =>
                hProps.2 s.val (Array.length_toList (xs := slots) ▸ s.isLt)
                  (List.size_toArray (as := loweredList) ▸ (hArrSz.symm ▸ s.isLt))
              have hSubLowFn : ∀ s : Fin k,
                  lowerElabToAig (slots[s]).elabNet =
                    Except.ok ((lsOf s).aig, (lsOf s).nextLits, (lsOf s).outLits) :=
                fun s => hSubGet s ▸ (lsOf s).lowEq
              let spec : FieldHierSpec k ifaces :=
                FieldHierSpec.ofFieldDep inLayouts outLayouts glue subs
                  (fun s => (slots[s]).hIn) (fun s => (slots[s]).hOut)
                  fieldDep ranks
                  (fun s => lowerElabHier_subRespects slots[s] (lsOf s) (hSubGet s))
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
                , subAigs := fun s => (lsOf s).aig
                , subNextLits := fun s => (lsOf s).nextLits
                , subOutLits := fun s => (lsOf s).outLits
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
  subst heq; exact h2 inp gSt subOut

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
  have hs := hg.2.2.2 s; dsimp only at hs
  refine ⟨hs.1, ?_⟩
  have hc := hGlueConst s (Bits.cast hIn.symm inp) gStI subOut
  by_cases h : s.val < nRep
  · rw [dite_eq_left_of_eq_true (eq_true h)] at hc hs ⊢; exact ⟨hc, hs.2⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hc hs ⊢; exact ⟨hc, hs.2⟩

/-! ## 5. Full Multi-Module Structural Verilog Hierarchical Lowering (`lowerHierDesign`) -/

private def bitSetPut (a : Array Bool) (id : Nat) : Array Bool :=
  let a' := if id < a.size then a else a ++ Array.replicate (id + 1 - a.size) false
  a'.set! id true

private def hmStrHas {α : Type} (m : Std.HashMap String α) (k : String) : Bool :=
  (Netlist.Detail.hmStrGet? m k).isSome

private def hmNbHas {α : Type} (m : Std.HashMap NetBit α) (k : NetBit) : Bool :=
  (Netlist.Detail.hmNbGet? m k).isSome

private def buildValidatedConnMap (instName modName : String) (declaredPorts : List NetDecl)
    (conns : List PortConn) : Except String (Std.HashMap String (Option Expr)) :=
  let validSet := Netlist.Detail.foldList declaredPorts ({} : Std.HashMap String Unit)
    fun s d => Netlist.Detail.hmStrIns s d.name ()
  Netlist.Detail.foldListE conns ({} : Std.HashMap String (Option Expr)) fun m c =>
    if hmStrHas m c.port then
      .error s!"duplicate port connection `.{c.port}` on instance `{instName}`"
    else if !hmStrHas validSet c.port then
      .error s!"unknown port `.{c.port}` on submodule `{modName}` (`{instName}`)"
    else .ok (Netlist.Detail.hmStrIns m c.port c.expr)

private structure CachedChildElab where
  portLayout : ModulePortLayout
  elabNet : ElabNetlist
  hWf : checkElabWf elabNet = true
  hIn : elabNet.piIds.size = portLayout.iface.nIn
  hOut : elabNet.poSigs.size = portLayout.iface.nOut

private def elabChildCached (modMap : Std.HashMap String NetModule) (lib : CellLib)
    (cache : Std.HashMap String CachedChildElab) (inst : CellInst) :
    Except String (Std.HashMap String CachedChildElab × CachedChildElab) := do
  match Netlist.Detail.hmStrGet? cache inst.cellType with
  | some c => .ok (cache, c)
  | none =>
    let some cm := Netlist.Detail.hmStrGet? modMap inst.cellType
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
          .ok (Netlist.Detail.hmStrIns cache inst.cellType entry, entry)
        else .error s!"child `{cm.name}` PO width mismatch"
      else .error s!"child `{cm.name}` PI width mismatch"
    else .error s!"child `{cm.name}` failed structural well-formedness check"

private def buildElabSlotsCached (design : Array NetModule) (lib : CellLib)
    (subInsts : List CellInst) :
    Except String (Array ElabHierSlot × List ModulePortLayout) := do
  let modMap := Netlist.Detail.foldNat design.size ({} : Std.HashMap String NetModule)
    fun i hi m => let x := design[i]; Netlist.Detail.hmStrIns m x.name x
  let (_, slots, pls) ← Netlist.Detail.foldListE subInsts
    ({}, Array.mkEmpty subInsts.length, Array.mkEmpty subInsts.length) fun acc inst => do
      let (cache, slots, pls) := acc
      let (cache', cached) ← elabChildCached modMap lib cache inst
      .ok (cache',
        slots.push
          { modName := inst.cellType, instName := inst.instName
          , portLayout := cached.portLayout, elabNet := cached.elabNet
          , hWf := cached.hWf, hIn := cached.hIn, hOut := cached.hOut },
        pls.push cached.portLayout)
  .ok (slots, pls.toList)

private def elabGlueSubOutDecl (decls : NetDeclTable) (topPiSet : Array Bool)
    (instName : String) (connMap : Std.HashMap String (Option Expr))
    (p : ElabState × Array NetId × Array Bool × Nat) (d : NetDecl) :
    Except String (ElabState × Array NetId × Array Bool × Nat) := do
  let (st, cIds, cSet, dIdx) := p
  match (Netlist.Detail.hmStrGet? connMap d.name).join with
  | none =>
    Netlist.Detail.foldNatE d.width (st, cIds, cSet, dIdx) fun _ _ q =>
      let (st, cIds, cSet, dIdx) := q
      let nb : NetBit :=
        { name := "__unconn_" ++ instName ++ "_" ++ toString dIdx, bit := 0 }
      let (did, st') := st.internBit nb
      if topPiSet.getD did false || cSet.getD did false then
        .error s!"internal dummy net collision on `{instName}`"
      else .ok (st', cIds.push did, bitSetPut cSet did, dIdx + 1)
  | some e =>
    let sigs ← flattenExpr decls e
    if sigs.length != d.width then
      .error s!"submodule `{instName}` output `.{d.name}` width mismatch"
    Netlist.Detail.foldListE sigs (st, cIds, cSet, dIdx) fun q sig =>
      let (st, cIds, cSet, dIdx) := q
      match sig with
      | .const _ => .error s!"`{instName}.{d.name}` cannot drive constant"
      | .net nb =>
        let (oid, st') := st.internBit nb
        if topPiSet.getD oid false then
          .error s!"`{instName}.{d.name}` cannot drive top input"
        else if cSet.getD oid false then
          .error s!"multiple drivers on `{nb.name}[{nb.bit}]`"
        else .ok (st', cIds.push oid, bitSetPut cSet oid, dIdx)

private def elabGlueSubInDecl (decls : NetDeclTable) (instName : String)
    (connMap : Std.HashMap String (Option Expr))
    (q : ElabState × Array NetSig) (d : NetDecl) : Except String (ElabState × Array NetSig) := do
  let some e := (Netlist.Detail.hmStrGet? connMap d.name).join
    | .error s!"submodule `{instName}` missing required input port `.{d.name}`"
  let sigs ← flattenExpr decls e
  if sigs.length != d.width then
    .error s!"submodule `{instName}` input `.{d.name}` width mismatch"
  .ok (Netlist.Detail.foldList sigs q fun r sig =>
    let (nsig, s') := r.1.internSignal sig
    (s', r.2.push nsig))

private def elabGlueSubConns (decls : NetDeclTable) (topPiSet : Array Bool)
    (pairs : List (CellInst × ModulePortLayout)) (st0 : ElabState) :
    Except String (ElabState × Array NetId × Array NetSig) := do
  let (st, cIds, _, cIn, _) ← Netlist.Detail.foldListE pairs
    (st0, (#[] : Array NetId), (#[] : Array Bool), (#[] : Array NetSig), (0 : Nat))
    fun acc pair => do
      let (st, childOutIds, childOutSet, childInSigs, dummyIdx) := acc
      let (inst, pl) := pair
      let connMap ← buildValidatedConnMap inst.instName pl.moduleName
        (pl.inDecls ++ pl.outDecls) inst.conns
      let (st1, cIds1, cSet1, dIdx1) ← Netlist.Detail.foldListE pl.outDecls
        (st, childOutIds, childOutSet, dummyIdx)
        (elabGlueSubOutDecl decls topPiSet inst.instName connMap)
      let (st2, cIn2) ← Netlist.Detail.foldListE pl.inDecls (st1, childInSigs)
        (elabGlueSubInDecl decls inst.instName connMap)
      .ok (st2, cIds1, cSet1, cIn2, dIdx1)
  .ok (st, cIds, cIn)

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
  let topPiSet := Netlist.Detail.foldNat topPiIds.size (Array.replicate st0.nextId false)
    fun i hi a => bitSetPut a topPiIds[i]
  let (st1, childOutIds, childInSigs) ← elabGlueSubConns decls topPiSet
    (topMod.subInsts.zip subPls) st0
  let (st2, drvs1) ← Netlist.Detail.elabAssigns decls leafMod.assigns st1 #[]
  let (st3, _, drvs2, _) ← Netlist.Detail.elabInsts decls drvMap report lib leafMod.insts
    none false "leaf cell" st2 #[] drvs1 #[]
  let (st4, drvs3, flops) := Netlist.Detail.elabTracedFlops report.flops st3 drvs2
  let allPiIds := topPiIds ++ childOutIds
  let allPoSigs := topPoSigs ++ childInSigs
  let srcs := allPiIds.toList ++ flops.toList.map (·.qId)
  checkAllInternedDriven st4 srcs drvs3.toList
  let sortedDrivers ← topoSortDrivers st4.nextId srcs drvs3.toList
  let nl : ElabNetlist :=
    { numNets := st4.nextId, piIds := allPiIds, poSigs := allPoSigs
    , flops := flops, drivers := sortedDrivers, blackboxes := [] }
  if checkElabWfFast nl && checkAllNetsDrivenFast nl then .ok (nl, report)
  else .error s!"glue netlist `{topMod.name}` failed structural well-formedness check"

/-! ## 6. Linear `O(N)` Multi-Level Hierarchical Flattening & `Aiger19` Lowering -/

private def signalToFlatExpr : Signal → Expr
  | .const b => .const [b]
  | .net nb => .bitSelect nb.name nb.bit

private def signalsToFlatExpr : List Signal → Expr
  | [s] => signalToFlatExpr s
  | ss => .concat (ss.map signalToFlatExpr)

private def resolveFlatSignal (pfx : String) (bindings : Std.HashMap NetBit Signal) :
    Signal → Signal
  | .const b => .const b
  | .net nb =>
    match Netlist.Detail.hmNbGet? bindings nb with
    | some s => s
    | none =>
      if pfx.isEmpty then .net nb
      else .net { name := pfx ++ "/" ++ nb.name, bit := nb.bit }

private def resolveFlatExpr (decls : NetDeclTable) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (e : Expr) : Except String (List Signal) := do
  let sigs ← flattenExpr decls e
  .ok (sigs.map (resolveFlatSignal pfx bindings))

private def rewriteInstConns (decls : NetDeclTable) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (conns : List PortConn) :
    Except String (List PortConn) := do
  let out ← Netlist.Detail.foldListE conns (Array.mkEmpty conns.length) fun out c => do
    match c.expr with
    | none => .ok (out.push { port := c.port, expr := none })
    | some e =>
      let sigs ← resolveFlatExpr decls pfx bindings e
      .ok (out.push { port := c.port, expr := some (signalsToFlatExpr sigs) })
  .ok out.toList

private def checkExprNotLocalInput (modName : String) (decls : NetDeclTable) (e : Expr) :
    Except String Unit := do
  let sigs ← flattenExpr decls e
  Netlist.Detail.foldListE sigs () fun _ s =>
    match s with
    | .const _ => .error s!"cannot drive constant expression in module `{modName}`"
    | .net nb =>
      if (Netlist.Detail.hmStrGet? decls nb.name).bind (·.dir) == some .input then
        .error s!"cannot drive input port `{nb.name}` in module `{modName}`"
      else .ok ()

private def checkLeafOutputsNotLocalInput (modName : String) (decls : NetDeclTable) (lib : CellLib)
    (inst : CellInst) : Except String Unit := do
  let some kind := lib.lookup inst.cellType
    | .error s!"unknown leaf cell `{inst.cellType}` on `{inst.instName}`"
  validateCellInstConns decls inst kind
  let checkPort (p : String) : Except String Unit :=
    match inst.conns.find? (fun c => c.port == p) with
    | some { expr := some e, .. } => checkExprNotLocalInput modName decls e
    | _ => .ok ()
  let checkOpt (p? : Option String) : Except String Unit :=
    match p? with | some p => checkPort p | none => .ok ()
  match kind with
  | .comb spec => Netlist.Detail.foldListE spec.outputs () fun _ oc => checkPort oc.1
  | .icg spec => checkPort spec.gclkPin
  | .dff spec => Netlist.Detail.foldListE spec.lanes () fun _ ln => do
      checkPort ln.qPin; checkOpt ln.qnPin
  | .latch spec => do checkPort spec.qPin; checkOpt spec.qnPin
  | .blackbox spec =>
    Netlist.Detail.foldListE spec.ports () fun _ p =>
      if p.dir == .output then checkPort p.name else .ok ()

private def modulePortListFast (m : NetlistModule) (decls : NetDeclTable) :
    Except String (List NetDecl) := do
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else m.ports
  let out ← Netlist.Detail.foldListE portNames (Array.mkEmpty portNames.length) fun out pName =>
    match Netlist.Detail.hmStrGet? decls pName with
    | some d =>
      match d.dir with
      | some .input | some .output => .ok (out.push d)
      | some .inout => .error s!"inout port `{pName}` in module `{m.name}` is not supported"
      | none => .error s!"port `{pName}` in module `{m.name}` lacks input/output direction"
    | none => .error s!"port `{pName}` in module `{m.name}` has no declaration"
  .ok out.toList

private def blackboxSpecOfPorts (ports : List NetDecl) : BlackboxCellSpec :=
  { ports := ports.filterMap fun d =>
      d.dir.map fun dir => { name := d.name, dir := dir, width := d.width } }

private structure FlattenCtx where
  modMap : Std.HashMap String NetModule
  declCache : Std.HashMap String NetDeclTable
  portCache : Std.HashMap String (List NetDecl)
  blackboxMods : Std.HashSet String
  lib : CellLib

private structure FlattenAcc where
  decls : Array NetDecl := #[]
  declSet : Std.HashMap String Unit := {}
  instSet : Std.HashMap String Unit := {}
  pfxSet : Std.HashMap String Unit := {}
  topInputSet : Std.HashMap String Unit := {}
  requiredDriven : Array NetBit := #[]
  assigns : Array AssignStmt := #[]
  insts : Array CellInst := #[]
  bbMap : Std.HashMap String CellKind := {}

private def flattenAssignOne (decls : NetDeclTable) (modName pfx : String)
    (bindings : Std.HashMap NetBit Signal) (acc : FlattenAcc) (a : AssignStmt) :
    Except String FlattenAcc := do
  checkExprNotLocalInput modName decls a.lhs
  let lhsSigs ← resolveFlatExpr decls pfx bindings a.lhs
  let rhsSigs ← resolveFlatExpr decls pfx bindings a.rhs
  if lhsSigs.length != rhsSigs.length then
    .error s!"assign width mismatch in `{modName}`: {lhsSigs.length} vs {rhsSigs.length}"
  Netlist.Detail.foldListE lhsSigs () fun _ l =>
    match l with
    | .const _ => .error s!"cannot assign to constant in `{modName}`"
    | .net lnb =>
      if hmStrHas acc.topInputSet lnb.name then
        .error s!"cannot assign to primary input `{lnb.name}`"
      else .ok ()
  .ok { acc with
    assigns := acc.assigns.push
      { lhs := signalsToFlatExpr lhsSigs, rhs := signalsToFlatExpr rhsSigs } }

private def flattenLocalBody (ctx : FlattenCtx) (decls : NetDeclTable) (mod : NetModule)
    (pfx : String) (bindings : Std.HashMap NetBit Signal) (acc0 : FlattenAcc) :
    Except String FlattenAcc := do
  let acc1 ←
    if pfx.isEmpty then .ok acc0
    else Netlist.Detail.foldListE mod.raw.decls acc0 fun acc d =>
      if (Netlist.Detail.hmStrGet? decls d.name).all (·.dir.isNone) then
        let flatName := pfx ++ "/" ++ d.name
        if hmStrHas acc.declSet flatName then
          .error s!"hierarchical net name collision on `{flatName}`"
        else .ok
          { acc with
            declSet := Netlist.Detail.hmStrIns acc.declSet flatName ()
            decls := acc.decls.push { dir := none, range := d.range, name := flatName } }
      else .ok acc
  let acc2 ← Netlist.Detail.foldListE mod.raw.assigns acc1
    (flattenAssignOne decls mod.name pfx bindings)
  Netlist.Detail.foldListE mod.leafInsts acc2 fun acc inst => do
    checkLeafOutputsNotLocalInput mod.name decls ctx.lib inst
    let conns' ← rewriteInstConns decls pfx bindings inst.conns
    let name' := if pfx.isEmpty then inst.instName else pfx ++ "/" ++ inst.instName
    if hmStrHas acc.instSet name' then
      .error s!"hierarchical instance name collision on `{name'}`"
    else
      .ok
        { acc with
          instSet := Netlist.Detail.hmStrIns acc.instSet name' ()
          insts := acc.insts.push
            { cellType := inst.cellType, instName := name', conns := conns' } }

private def validateSubOutExpr (decls : NetDeclTable) (modName pfx kindLbl instName : String)
    (d : NetDecl) (bindings : Std.HashMap NetBit Signal)
    (topInputSet : Std.HashMap String Unit) (tgts0 : Std.HashMap NetBit Unit) (e : Expr) :
    Except String (List NetBit × Std.HashMap NetBit Unit) := do
  checkExprNotLocalInput modName decls e
  let parentSigs ← resolveFlatExpr decls pfx bindings e
  if parentSigs.length != d.width then
    .error s!"{kindLbl} `{instName}` output `.{d.name}` width mismatch"
  let (nbs, tgts) ← Netlist.Detail.foldListE parentSigs (#[], tgts0) fun q ps =>
    match ps with
    | .const _ => .error s!"{kindLbl} `{instName}` output `.{d.name}` cannot drive constant"
    | .net pnb =>
      if hmStrHas topInputSet pnb.name then
        .error s!"{kindLbl} `{instName}` `.{d.name}` cannot drive input"
      else if hmNbHas q.2 pnb then
        .error s!"{kindLbl} `{instName}` drives `{pnb.name}[{pnb.bit}]` twice"
      else .ok (q.1.push pnb, Netlist.Detail.hmNbIns q.2 pnb ())
  .ok (nbs.toList, tgts)

private def flattenBbPort (decls : NetDeclTable) (modName cmName pfx instName : String)
    (bindings : Std.HashMap NetBit Signal) (connMap : Std.HashMap String (Option Expr))
    (topInputSet : Std.HashMap String Unit) (bbOutTargets : Std.HashMap NetBit Unit)
    (d : NetDecl) : Except String (Std.HashMap NetBit Unit) := do
  match d.dir with
  | some .input =>
    let some e := (Netlist.Detail.hmStrGet? connMap d.name).join
      | .error s!"blackbox submodule `{instName}` missing input `.{d.name}`"
    let parentSigs ← resolveFlatExpr decls pfx bindings e
    if parentSigs.length != d.width then
      .error s!"blackbox `{instName}` input `.{d.name}` width mismatch"
    .ok bbOutTargets
  | some .output =>
    match (Netlist.Detail.hmStrGet? connMap d.name).join with
    | none => .ok bbOutTargets
    | some e =>
      let (_, tgts) ← validateSubOutExpr decls modName pfx "blackbox" instName d bindings
        topInputSet bbOutTargets e
      .ok tgts
  | _ => .error s!"unsupported port direction on `{cmName}.{d.name}`"

private def flattenBlackboxSub (decls : NetDeclTable) (mod cm : NetModule) (pfx childPfx : String)
    (bindings : Std.HashMap NetBit Signal) (subInst : CellInst) (subPorts : List NetDecl)
    (connMap : Std.HashMap String (Option Expr)) (acc : FlattenAcc) :
    Except String FlattenAcc := do
  if hmStrHas acc.instSet childPfx then
    .error s!"hierarchical instance name collision on `{childPfx}`"
  let _ ← Netlist.Detail.foldListE subPorts ({} : Std.HashMap NetBit Unit)
    (flattenBbPort decls mod.name cm.name pfx subInst.instName bindings connMap acc.topInputSet)
  let conns' ← rewriteInstConns decls pfx bindings subInst.conns
  let bbMap' :=
    if hmStrHas acc.bbMap cm.name then acc.bbMap
    else Netlist.Detail.hmStrIns acc.bbMap cm.name (.blackbox (blackboxSpecOfPorts subPorts))
  .ok
    { acc with
      instSet := Netlist.Detail.hmStrIns acc.instSet childPfx ()
      insts := acc.insts.push
        { cellType := subInst.cellType, instName := childPfx, conns := conns' }
      bbMap := bbMap' }

private def flattenChildPort (decls : NetDeclTable) (modName cmName pfx childPfx instName : String)
    (bindings : Std.HashMap NetBit Signal) (connMap : Std.HashMap String (Option Expr))
    (st : Std.HashMap NetBit Signal × Std.HashMap NetBit Unit × FlattenAcc) (d : NetDecl) :
    Except String (Std.HashMap NetBit Signal × Std.HashMap NetBit Unit × FlattenAcc) := do
  let (childBindings, outTargets, acc) := st
  match d.dir with
  | some .input =>
    let some e := (Netlist.Detail.hmStrGet? connMap d.name).join
      | .error s!"submodule `{instName}` missing required input port `.{d.name}`"
    let parentSigs ← resolveFlatExpr decls pfx bindings e
    if parentSigs.length != d.width then
      .error s!"submodule `{instName}` input `.{d.name}` width mismatch"
    let cb' := Netlist.Detail.foldList (d.indices.zip parentSigs) childBindings
      fun m bp => Netlist.Detail.hmNbIns m { name := d.name, bit := bp.1 } bp.2
    .ok (cb', outTargets, acc)
  | some .output =>
    match (Netlist.Detail.hmStrGet? connMap d.name).join with
    | some e =>
      let (nbs, tgts) ← validateSubOutExpr decls modName pfx "submodule" instName d bindings
        acc.topInputSet outTargets e
      let (cb', req') := Netlist.Detail.foldList (d.indices.zip nbs)
        (childBindings, acc.requiredDriven) fun q bp =>
          (Netlist.Detail.hmNbIns q.1 { name := d.name, bit := bp.1 } (.net bp.2),
           q.2.push bp.2)
      .ok (cb', tgts, { acc with requiredDriven := req' })
    | none =>
      let flatOutName := childPfx ++ "/" ++ d.name
      if hmStrHas acc.declSet flatOutName then
        .error s!"hierarchical net name collision on `{flatOutName}`"
      let acc1 :=
        { acc with
          declSet := Netlist.Detail.hmStrIns acc.declSet flatOutName ()
          decls := acc.decls.push { dir := none, range := d.range, name := flatOutName } }
      let (cb', acc2) := Netlist.Detail.foldList d.indices (childBindings, acc1) fun q b =>
        let fnb : NetBit := { name := flatOutName, bit := b }
        (Netlist.Detail.hmNbIns q.1 { name := d.name, bit := b } (.net fnb),
         { q.2 with requiredDriven := q.2.requiredDriven.push fnb })
      .ok (cb', outTargets, acc2)
  | some .inout => .error s!"inout port `{d.name}` on submodule `{cmName}` is not supported"
  | none => .error s!"port `{d.name}` on submodule `{cmName}` lacks input/output direction"

private def flattenModuleStep (ctx : FlattenCtx)
    (recFn : Std.HashMap String Unit → NetModule → String → Std.HashMap NetBit Signal →
      FlattenAcc → Except String FlattenAcc)
    (active : Std.HashMap String Unit) (mod : NetModule) (pfx : String)
    (bindings : Std.HashMap NetBit Signal) (acc0 : FlattenAcc) : Except String FlattenAcc := do
  if hmStrHas active mod.name then
    .error s!"cyclic module instantiation involving `{mod.name}`"
  let active' := Netlist.Detail.hmStrIns active mod.name ()
  let decls := (Netlist.Detail.hmStrGet? ctx.declCache mod.name).getD (buildDeclTable mod.raw)
  let acc1 ← flattenLocalBody ctx decls mod pfx bindings acc0
  Netlist.Detail.foldListE mod.subInsts acc1 fun acc subInst => do
    let some cm := Netlist.Detail.hmStrGet? ctx.modMap subInst.cellType
      | .error s!"unknown submodule `{subInst.cellType}` on `{subInst.instName}`"
    let childPfx := if pfx.isEmpty then subInst.instName else pfx ++ "/" ++ subInst.instName
    if hmStrHas acc.pfxSet childPfx then
      .error s!"hierarchical instance prefix collision on `{childPfx}`"
    let accPfx := { acc with pfxSet := Netlist.Detail.hmStrIns acc.pfxSet childPfx () }
    let subPorts := (Netlist.Detail.hmStrGet? ctx.portCache cm.name).getD []
    let connMap ← buildValidatedConnMap subInst.instName cm.name subPorts subInst.conns
    if cm.raw.isBlackbox || ctx.blackboxMods.contains cm.name then
      flattenBlackboxSub decls mod cm pfx childPfx bindings subInst subPorts connMap accPfx
    else
      let (cb, _, accB) ← Netlist.Detail.foldListE subPorts ({}, {}, accPfx)
        (flattenChildPort decls mod.name cm.name pfx childPfx subInst.instName bindings connMap)
      recFn active' cm childPfx cb accB

private def flattenModuleFuel (ctx : FlattenCtx) (fuel : Nat) :
    Std.HashMap String Unit → NetModule → String → Std.HashMap NetBit Signal →
      FlattenAcc → Except String FlattenAcc :=
  Netlist.Detail.foldNat fuel
    (fun _ mod _ _ _ =>
      .error s!"module hierarchy depth limit exceeded while flattening `{mod.name}`")
    (fun _ _ recFn => flattenModuleStep ctx recFn)

/-- Flatten an arbitrarily deep acyclic multi-module structural Verilog design starting from
`topName` into a single flat `NetlistModule` + extended `CellLib` (auto-registering any
black-box submodules) in linear `O(N)` time with zero intermediate port `assign` bloat. -/
def flattenDesign (design : Array NetModule) (topName : String)
    (lib : CellLib := genericCellLib) (blackboxMods : Std.HashSet String := {}) :
    Except String (NetlistModule × CellLib) := do
  let (modMap, declCache, portCache) ← Netlist.Detail.foldNatE design.size
    (({} : Std.HashMap String NetModule),
     ({} : Std.HashMap String NetDeclTable),
     ({} : Std.HashMap String (List NetDecl))) fun i hi acc => do
      let m := design[i]
      let dt ← validateModuleDecls m.raw
      validateUniqueInstNames m.raw
      let pl ← modulePortListFast m.raw dt
      .ok (Netlist.Detail.hmStrIns acc.1 m.name m,
           Netlist.Detail.hmStrIns acc.2.1 m.name dt,
           Netlist.Detail.hmStrIns acc.2.2 m.name pl)
  let some topMod := Netlist.Detail.hmStrGet? modMap topName
    | .error s!"top module `{topName}` not found in design"
  if topMod.raw.isBlackbox then
    .error s!"cannot flatten blackbox module `{topName}` as top-level circuit"
  let topDt := (Netlist.Detail.hmStrGet? declCache topMod.name).getD {}
  let (initDeclSet, topInputSet) :=
    Netlist.Detail.foldList topMod.raw.decls
      (({} : Std.HashMap String Unit), ({} : Std.HashMap String Unit)) fun p d =>
        (Netlist.Detail.hmStrIns p.1 d.name (),
         if (Netlist.Detail.hmStrGet? topDt d.name).bind (·.dir) == some .input then
           Netlist.Detail.hmStrIns p.2 d.name ()
         else p.2)
  let ctx : FlattenCtx :=
    { modMap := modMap, declCache := declCache
    , portCache := portCache, blackboxMods := blackboxMods, lib := lib }
  let acc ← flattenModuleFuel ctx (design.size + 1) {} topMod "" {}
    { declSet := initDeclSet, topInputSet := topInputSet }
  let flatMod : NetlistModule :=
    { name := topMod.raw.name, ports := topMod.raw.ports
    , decls := topMod.raw.decls ++ acc.decls.toList
    , assigns := acc.assigns.toList, insts := acc.insts.toList, isBlackbox := false }
  let flatLib : CellLib :=
    if acc.bbMap.isEmpty then lib
    else ⟨fun nm => match lib.lookup nm with
      | some k => some k | none => Netlist.Detail.hmStrGet? acc.bbMap nm⟩
  let drvMap ← buildTraceDriverMap flatMod flatLib
  Netlist.Detail.foldNatE acc.requiredDriven.size () fun i hi _ =>
    let nb := acc.requiredDriven[i]
    if !hmNbHas drvMap nb then
      .error s!"undriven submodule output net `{nb.name}[{nb.bit}]`"
    else .ok ()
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
  let (slots, subPls) ← buildElabSlotsCached design lib topMod.subInsts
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

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

/-- Soundness of multi-level hierarchical flattening + lowering (`<= std3`):
whenever `flattenAndLowerDesign` succeeds with `lc`, `lc.aig.Wf` holds and `lc.toSeqCircuit`
matches gate-by-gate `evalNetlistNext true` / `evalNetlistOut` bit-for-bit. -/
theorem flattenAndLowerDesign_sound (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (lc : LoweredCircuit)
    (h : flattenAndLowerDesign design topName lib blackboxMods = .ok lc) :
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  obtain ⟨⟨m, l⟩, _, hlow⟩ := except_bind_ok h
  exact lower_step_sound m l lc hlow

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
  obtain ⟨⟨m, l⟩, hfl, hlow⟩ := except_bind_ok h
  have hs := lowerNetlistToAiger19_sound m l g19 hlow
  rcases hs.2.2 with ⟨lc, hlc, hrest⟩
  refine ⟨hs.1, hs.2.1, lc, ?_, hrest⟩
  change (flattenDesign design topName lib blackboxMods >>= fun p => lowerNetlist p.1 p.2) = .ok lc
  rw [hfl]; exact hlc

/-- Every hierarchical design lowered via `flattenAndLowerDesign` satisfies
`checkSingleClockDomain` across all flattened leaf and submodule flops (`<= std3`). -/
theorem flattenAndLowerDesign_singleClockDomain (design : Array NetModule) (topName : String)
    (lib : CellLib) (blackboxMods : Std.HashSet String) (lc : LoweredCircuit)
    (h : flattenAndLowerDesign design topName lib blackboxMods = .ok lc) :
    checkSingleClockDomain lc.trace = .ok () := by
  obtain ⟨_, _, hlow⟩ := except_bind_ok h
  exact lowerNetlist_singleClockDomain hlow

end

end LeanQbe.T.Examples.Cec.Netlist.Hier
