/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.AigLower

/-!
# Netlist Elaboration, Topological Sort & Lowering to `Cec.Seq` (`Cec.Netlist.Lower`)

Elaborates a parsed structural Verilog `NetlistModule` against a `CellLib`, traces clocks
and resets, checks combinational acyclicity via total Kahn topological sort, lowers to
`Cec.Seq.SeqCircuit`, and proves:
- `lower_step_sound`: evaluating the lowered `SeqCircuit` equals direct gate-by-gate
  netlist evaluation (`evalNetlistNext true` and `evalNetlistOut`), and `aig.Wf` holds.
- `dff_arst_vs_srst_without_clock_edge` & `dff_arst_vs_srst_when_clock_gated`: explicit
  semantic separation between `DFF_ARST` (`ResetKind.async`) and `DFF_SRST` (`ResetKind.sync`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Elaboration State & Kahn Topological Sort -/

structure ElabState where
  netMap : Std.HashMap NetBit NetId := {}
  nextId : NetId := 0
  deriving Inhabited

def ElabState.internBit (st : ElabState) (nb : NetBit) : NetId × ElabState :=
  match st.netMap.get? nb with
  | some id => (id, st)
  | none =>
    let id := st.nextId
    (id, { netMap := st.netMap.insert nb id, nextId := id + 1 })

def ElabState.internSignal (st : ElabState) : Signal → NetSig × ElabState
  | .const b => (.const b, st)
  | .net nb =>
    let (id, st') := st.internBit nb
    (.net id, st')

def substCombExprPins (pinMap : Std.HashMap String NetSig) :
    CombExpr → Except String CombNetExpr
  | .const v => .ok (.const v)
  | .pin p =>
    match pinMap.get? p with
    | some (.const b) => .ok (.const b)
    | some (.net id) => .ok (.net id)
    | none => .error s!"missing input pin `{p}` in cell instantiation"
  | .not e => do .ok (.not (← substCombExprPins pinMap e))
  | .and a b => do
    .ok (.and (← substCombExprPins pinMap a) (← substCombExprPins pinMap b))
  | .or a b => do
    .ok (.or (← substCombExprPins pinMap a) (← substCombExprPins pinMap b))
  | .xor a b => do
    .ok (.xor (← substCombExprPins pinMap a) (← substCombExprPins pinMap b))
  | .ite c t f => do
    .ok (.ite (← substCombExprPins pinMap c)
      (← substCombExprPins pinMap t) (← substCombExprPins pinMap f))

/-- Total, fuel-bounded Kahn topological sort of combinational drivers.
Rejects any combinational dependency cycle with `.error`. -/
def topoSortDrivers (numNets : Nat) (sources : List NetId)
    (drivers : List CombNetDriver) : Except String (List CombNetDriver) := do
  let nDrv := drivers.length
  let drvArr := drivers.toArray
  let mut ready : Array Bool := Array.replicate numNets true
  for d in drivers do
    if h : d.outId < ready.size then
      ready := ready.set d.outId false h
  for s in sources do
    if h : s < ready.size then
      ready := ready.set s true h
  let mut emitted : Array Bool := Array.replicate nDrv false
  let mut out : List CombNetDriver := []
  let mut rem := nDrv + 1
  let mut progress := true
  while progress && out.length < nDrv do
    match rem with
    | 0 => progress := false
    | r + 1 =>
      rem := r
      let mut anyNew := false
      for i in List.range nDrv do
        if _hI : i < nDrv then
          if !emitted[i]! then
            let d := drvArr[i]!
            let depsOk := d.expr.deps.all (fun dep => ready.getD dep false)
            if depsOk then
              emitted := emitted.set! i true
              ready := ready.set! d.outId true
              out := out ++ [d]
              anyNew := true
      progress := anyNew
  if out.length < nDrv then
    .error "combinational cycle detected in netlist"
  else
    .ok out

def collectModulePorts (m : NetlistModule) (decls : NetDeclTable)
    (st0 : ElabState) : Except String (Array NetId × Array NetSig × ElabState) := do
  let mut st := st0
  let mut piIds : Array NetId := #[]
  let mut poSigs : Array NetSig := #[]
  let portNames :=
    if m.ports.isEmpty then
      m.decls.filterMap (fun d => if d.dir.isSome then some d.name else none)
    else
      m.ports
  for pName in portNames do
    match decls.get? pName with
    | none => .error s!"port `{pName}` in header has no direction declaration"
    | some d =>
      match d.dir with
      | none => .error s!"port `{pName}` lacks input/output direction"
      | some .inout => .error s!"inout port `{pName}` is not supported in 2-valued lowering"
      | some .input =>
        for b in d.indices do
          let (id, st') := st.internBit { name := pName, bit := b }
          st := st'
          piIds := piIds.push id
      | some .output =>
        for b in d.indices do
          let (id, st') := st.internBit { name := pName, bit := b }
          st := st'
          poSigs := poSigs.push (.net id)
  .ok (piIds, poSigs, st)

/-- Elaborate raw netlist data before the final structural well-formedness check. -/
def buildRawElab (m : NetlistModule) (lib : CellLib) :
    Except String (ElabNetlist × ClockTraceReport) := do
  if m.isBlackbox then
    .error s!"cannot lower blackbox module `{m.name}` directly as a top-level circuit"
  let report ← traceModuleClocks m lib
  let decls := buildDeclTable m
  let (piIds, poSigs, st0) ← collectModulePorts m decls {}
  let mut st := st0
  let mut drivers : List CombNetDriver := []
  let mut flops : Array ElabFlop := #[]
  let mut blackboxes : List BlackboxIface := []
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"assign width mismatch: LHS {lhsSigs.length} vs RHS {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "cannot assign to constant"
      | .net lnb =>
        let (lid, st1) := st.internBit lnb
        let (rsig, st2) := st1.internSignal r
        st := st2
        let rexpr := match rsig with | .const b => .const b | .net rid => .net rid
        drivers := drivers ++ [{ outId := lid, expr := rexpr }]
  for inst in m.insts do
    match lib.lookup inst.cellType with
    | none => .error s!"unknown cell `{inst.cellType}` on `{inst.instName}`"
    | some (.comb spec) =>
      let mut pinMap : Std.HashMap String NetSig := {}
      for inPin in spec.inputs do
        let sig ← requirePortSignal decls inst.instName inst.conns inPin
        let (nsig, st') := st.internSignal sig
        st := st'
        pinMap := pinMap.insert inPin nsig
      for (outPin, cexpr) in spec.outputs do
        match ← findPortSignal? decls inst.conns outPin with
        | none => pure ()
        | some (.const _) =>
          .error s!"output port `.{outPin}` of `{inst.instName}` cannot drive constant"
        | some (.net outNb) =>
          let (oid, st') := st.internBit outNb
          st := st'
          let netExpr ← substCombExprPins pinMap cexpr
          drivers := drivers ++ [{ outId := oid, expr := netExpr }]
    | some (.icg _) => pure ()
    | some (.dff _) => pure ()
    | some (.blackbox spec) =>
      let nIn := spec.ports.foldl (fun acc p =>
        if p.dir == .input then acc + p.width else acc) 0
      let nOut := spec.ports.foldl (fun acc p =>
        if p.dir == .output then acc + p.width else acc) 0
      blackboxes := blackboxes ++ [{ nIn := nIn, nOut := nOut }]
  for tf in report.flops do
    let (qId, st1) := st.internBit tf.qBit
    let (dSig, st2) := st1.internSignal tf.dSig
    let (rcSig, st3) := st2.internSignal tf.rootClock
    st := st3
    let mut enConds : List ElabEnable := []
    for ec in tf.effEnables do
      let (eSig, st4) := st.internSignal ec.enSig
      let (teSig?, st5) ←
        match ec.teSig? with
        | none => .ok (none, st4)
        | some ts =>
          let (ts', st5) := st4.internSignal ts
          .ok (some ts', st5)
      st := st5
      enConds := enConds ++
        [{ enSig := eSig, enActive := ec.enPol.activeBool, teSig? := teSig? }]
    let rst : ElabReset ←
      match tf.resetNet with
      | none => .ok { kind := tf.resetKind }
      | some (rSig, rPol, rVal) =>
        let (rnSig, st4) := st.internSignal rSig
        st := st4
        .ok
          { kind := tf.resetKind
          , sig? := some rnSig
          , active := rPol.activeBool
          , resetVal := rVal }
    match tf.qnBit with
    | none => pure ()
    | some qnNb =>
      let (qnId, st4) := st.internBit qnNb
      st := st4
      drivers := drivers ++ [{ outId := qnId, expr := .not (.net qId) }]
    let ef : ElabFlop :=
      { instName := tf.instName
      , laneIdx := tf.laneIdx
      , qId := qId
      , dSig := dSig
      , enConds := enConds
      , rst := rst
      , rootClock := rcSig
      , clkPol := tf.polarity }
    flops := flops.push ef
  let sources := piIds.toList ++ flops.toList.map (·.qId)
  let sortedDrivers ← topoSortDrivers st.nextId sources drivers
  .ok
    ({ numNets := st.nextId
     , piIds := piIds
     , poSigs := poSigs
     , flops := flops
     , drivers := sortedDrivers
     , blackboxes := blackboxes }, report)

/-- Elaborate a structural Verilog `NetlistModule` against `lib` into a verified,
topologically sorted `ElabNetlist` plus `ClockTraceReport`. -/
def elaborateModule (m : NetlistModule) (lib : CellLib) :
    Except String (ElabNetlist × ClockTraceReport) :=
  match buildRawElab m lib with
  | .error e => .error e
  | .ok (nl, report) =>
    if checkElabWf nl then .ok (nl, report)
    else .error s!"netlist `{m.name}` failed structural well-formedness check"

private theorem elaborateModule_wf {m : NetlistModule} {lib : CellLib}
    {nl : ElabNetlist} {report : ClockTraceReport}
    (h : elaborateModule m lib = .ok (nl, report)) : checkElabWf nl = true := by
  unfold elaborateModule at h
  cases hraw : buildRawElab m lib with
  | error e => simp [hraw] at h
  | ok p =>
    simp only [hraw] at h
    split at h
    · next hwf =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hwf
    · simp at h

/-! ## 2. Lowered Circuit & Soundness Theorem -/

/-- Complete lowered representation of a parsed structural Verilog module. -/
structure LoweredCircuit where
  elabNet : ElabNetlist
  trace : ClockTraceReport
  aig : Aig
  nextLits : Array UInt32
  outLits : Array UInt32

namespace LoweredCircuit

/-- Convert a `LoweredCircuit` into a `Cec.Seq.SeqCircuit`. -/
def toSeqCircuit (lc : LoweredCircuit) : SeqCircuit where
  nIn := lc.elabNet.piIds.size
  nOut := lc.elabNet.poSigs.size
  nReg := lc.elabNet.flops.size
  nextState := fun inp st i =>
    let ρ := encodeEnv lc.elabNet inp st
    lc.aig.evalLit ρ (lc.nextLits.getD i.val 0)
  outFn := fun inp st j =>
    let ρ := encodeEnv lc.elabNet inp st
    lc.aig.evalLit ρ (lc.outLits.getD j.val 0)
  blackboxes := lc.elabNet.blackboxes

end LoweredCircuit

/-- Elaborate, trace clocks/resets, topologically sort, and lower a parsed module `m`
under cell library `lib` into a `LoweredCircuit`. -/
def lowerNetlist (m : NetlistModule) (lib : CellLib) : Except String LoweredCircuit := do
  let (nl, report) ← elaborateModule m lib
  let (aig, nextLits, outLits) ← lowerElabToAig nl
  .ok
    { elabNet := nl
    , trace := report
    , aig := aig
    , nextLits := nextLits
    , outLits := outLits }

/-- Soundness theorem for netlist lowering:
whenever `lowerNetlist m lib = .ok lc`, the lowered `Aig` is well-formed and evaluating
`lc.toSeqCircuit.nextState` and `lc.toSeqCircuit.outFn` agrees bit-for-bit with direct
gate-by-gate netlist evaluation (`evalNetlistNext true` and `evalNetlistOut`) for all
primary inputs and flop states. -/
theorem lower_step_sound (m : NetlistModule) (lib : CellLib) (lc : LoweredCircuit)
    (h : lowerNetlist m lib = .ok lc) :
    lc.aig.Wf ∧
    (∀ inp st, lc.toSeqCircuit.nextState inp st = evalNetlistNext true lc.elabNet inp st) ∧
    (∀ inp st, lc.toSeqCircuit.outFn inp st = evalNetlistOut lc.elabNet inp st) := by
  unfold lowerNetlist at h
  cases helab : elaborateModule m lib with
  | error e => simp [helab, bind, Except.bind] at h
  | ok er =>
    simp only [helab, bind, Except.bind] at h
    have hwfCheck : checkElabWf er.1 = true := elaborateModule_wf helab
    cases hlow : lowerElabToAig er.1 with
    | error e => simp [hlow] at h
    | ok res =>
      simp only [hlow, Except.ok.injEq] at h
      rcases res with ⟨aig, nextLits, outLits⟩
      subst h
      have hs := lowerElabToAig_sound hwfCheck hlow
      refine ⟨hs.1, ?_, ?_⟩
      · intro inp st
        funext i
        exact hs.2.1 inp st i
      · intro inp st
        funext j
        exact hs.2.2 inp st j

/-! ## 3. Explicit Async vs Sync Reset Distinction Theorems -/

/-- Under direct step evaluation when no active clock edge occurs (`clkActive = false`),
an asynchronous reset (`ResetKind.async`) overrides `curQ` while a synchronous reset
(`ResetKind.sync`) holds `curQ`. -/
theorem dff_arst_vs_srst_without_clock_edge (env : NetId → Bool)
    (dSig rstSig : NetSig) (qId : NetId) (enConds : List ElabEnable)
    (curQ rstVal activePol : Bool) (rc : NetSig) (pol : ClockPolarity)
    (hRst : rstSig.eval env = activePol) :
    let fArst : ElabFlop :=
      { instName := "u_arst", laneIdx := 0, qId := qId, dSig := dSig, enConds := enConds
      , rst := { kind := .async, sig? := some rstSig, active := activePol, resetVal := rstVal }
      , rootClock := rc, clkPol := pol }
    let fSrst : ElabFlop :=
      { fArst with instName := "u_srst", rst := { fArst.rst with kind := .sync } }
    evalFlopNext false env fArst curQ = rstVal ∧
      evalFlopNext false env fSrst curQ = curQ := by
  simp [evalFlopNext, hRst]

/-- When a flop sits behind a gated clock (`effEn = false`, e.g. `ICG_POS` with `EN = 0`)
and reset fires (`rstSig.eval env = activePol`), `ResetKind.async` (`DFF_ARST`) transitions
to `rstVal` whereas `ResetKind.sync` (`DFF_SRST`) retains `curQ` even on an active root
clock tick (`clkActive = true`). -/
theorem dff_arst_vs_srst_when_clock_gated (env : NetId → Bool)
    (dSig rstSig enSig : NetSig) (qId : NetId)
    (curQ rstVal activePol : Bool) (rc : NetSig) (pol : ClockPolarity)
    (hGated : enSig.eval env = false)
    (hRst : rstSig.eval env = activePol) :
    let gatedEn : ElabEnable := { enSig := enSig, enActive := true, teSig? := none }
    let fArst : ElabFlop :=
      { instName := "u_arst", laneIdx := 0, qId := qId, dSig := dSig, enConds := [gatedEn]
      , rst := { kind := .async, sig? := some rstSig, active := activePol, resetVal := rstVal }
      , rootClock := rc, clkPol := pol }
    let fSrst : ElabFlop :=
      { fArst with instName := "u_srst", rst := { fArst.rst with kind := .sync } }
    evalFlopNext true env fArst curQ = rstVal ∧
      evalFlopNext true env fSrst curQ = curQ := by
  simp [evalFlopNext, ElabEnable.eval, hGated, hRst]

end

end LeanQbe.T.Examples.Cec.Netlist
