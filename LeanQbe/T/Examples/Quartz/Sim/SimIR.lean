/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# QuartzSim Multi-Clock & Async-Reset Simulation IR (`Quartz.Sim.SimIR`)

Backwards-compatible extension of `Quartz.Backend.WordNetlist.WordModule` adding first-class
simulation metadata and reference semantics (`<= std3`, `0` `sorry`, `0` warnings):
- `EdgeKind`, `AsyncReset`, `ClockDomain`, `RegDesc`, `PortDesc`, `SignalKind`, `SignalDesc`,
  `BlackboxPort`, and `SimModule In Reg Out`.
- Static combinational & per-domain cone partitioning (`computeCones`) enabling straight-line
  SSA emission with ICG skip-cones (`WFE` sleep) and idle-domain skipping.
- Total decidable structural & width validator `SimModule.checkWf`.
- Reference semantics (`evalEnv`, `evalComb`, `applyAsyncResets`, `evalDomainNext`, `stepMask`)
  implementing coincident multi-domain NBA semantics, async-reset precedence over clock updates
  (`dfrbp`/`dfstp`), arbitrary non-zero `resetVal`, and split-bank ICG stutter (`ite effEn d q`).
- Zero-cost embeddings `SimModule.ofWordModule` and `SimModule.ofGatedWordModule` with exact
  equivalence & well-formedness proofs (`evalEnv_ofWordModule`, `stepMask_ofWordModule`,
  `checkWf_ofWordModule`, `stateAt_ofWordModule`, `runTrace_ofWordModule`,
  `checkWf_ofGatedWordModule`, `asyncReset_precedence_head`, `icg_stutter_head`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Clocking, Async Reset, Blackbox & Reflection Metadata -/

/-- Active clock edge polarity (`posedge` or `negedge`, e.g. `spi_sclk`). -/
inductive EdgeKind where
  | pos
  | neg
  deriving DecidableEq, Repr, Inhabited

/-- Asynchronous reset/preset specification on a register, referencing a 1-bit slot in the
combinational DAG (e.g. `rst_n` or `spi_rst_n = rst_n & ~spi_cs_n`). Supports arbitrary
non-zero `resetValNat` (e.g. LFSR/PRBS seeds and XOR-masked reset banks). -/
structure AsyncReset where
  rstSlot     : Nat
  activeLow   : Bool := true
  resetValNat : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Materialize the `w`-bit reset value of an `AsyncReset`. -/
def AsyncReset.resetVal (ar : AsyncReset) (w : Nat) : BitVec w :=
  BitVec.ofNat w ar.resetValNat

/-- Evaluate whether an `AsyncReset` is currently asserted in slot environment `env`. -/
def AsyncReset.isAsserted (ar : AsyncReset) (env : Array (Σ w : Nat, BitVec w)) : Bool :=
  let bit := lookupBv env 1 ar.rstSlot
  if ar.activeLow then bit == 0#1 else bit == 1#1

/-- One synchronous clock domain (or ICG-gated sub-domain). -/
structure ClockDomain where
  id         : Nat
  name       : String
  edge       : EdgeKind := .pos
  icgEnSlot? : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Per-register simulation descriptor aligned with `Reg : List Nat`. -/
structure RegDesc where
  name        : String
  width       : Nat
  domainId    : Nat := 0
  nextSlot    : Nat
  asyncReset? : Option AsyncReset := none
  isCdcSync   : Bool := false
  initVal?    : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Named primary input or output port descriptor. -/
structure PortDesc where
  name  : String
  width : Nat
  slot  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Signal reflection category matching `qz_signal_kind_t` in `qz_sim_abi.h`. -/
inductive SignalKind where
  | input
  | output
  | reg
  | wire
  | blackbox
  deriving DecidableEq, Repr, Inhabited

/-- CXXRTL-style signal reflection descriptor (`qz_signal_desc_t`). -/
structure SignalDesc where
  name  : String
  width : Nat
  kind  : SignalKind
  slot  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- First-class blackbox cutpoint (combinational analog model or sequential SRAM/VCO/CDR). -/
structure BlackboxPort where
  id        : Nat
  name      : String
  inSlots   : Array Nat
  outSlots  : Array Nat
  isSeq     : Bool := false
  clockDom? : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Multi-clock, async-reset, blackbox-capable simulation IR extending `WordModule`. -/
structure SimModule (In Reg Out : List Nat) where
  name         : String
  latchReset   : Array LatchReset
  stmts        : Array WordOp
  domains      : Array ClockDomain
  regs         : Array RegDesc
  inPorts      : Array PortDesc
  outPorts     : Array PortDesc
  badSlots     : Array Nat := #[]
  blackboxes   : Array BlackboxPort := #[]
  debugSignals : Array SignalDesc := #[]
  deriving DecidableEq, Repr

/-! ## 2. Static Cone Partitioning (`combOutOps` & `domainOps`) -/

/-- Return the operand slot indices directly read by a `WordOp`. -/
def wordOpDeps : WordOp → List Nat
  | .const _ _ => []
  | .not _ a => [a]
  | .and _ a b => [a, b]
  | .or _ a b => [a, b]
  | .xor _ a b => [a, b]
  | .add _ a b => [a, b]
  | .sub _ a b => [a, b]
  | .mul _ a b => [a, b]
  | .shl _ _ a s => [a, s]
  | .lshr _ _ a s => [a, s]
  | .ashr _ _ a s => [a, s]
  | .eq _ a b => [a, b]
  | .ult _ a b => [a, b]
  | .slt _ a b => [a, b]
  | .extract _ _ _ a => [a]
  | .concat _ _ hi lo => [hi, lo]
  | .zext _ _ a => [a]
  | .sext _ _ a => [a]
  | .rep _ _ a => [a]
  | .ite _ c t f => [c, t, f]

/-- Partitioned topological statement indices for `eval_comb` and each clock domain. -/
structure ConePartition where
  combOutOps : Array Nat
  domainOps  : Array (Array Nat)
  deriving DecidableEq, Repr

/-- Mark all transitive statement dependencies of `roots` in reverse topological order,
returning the needed statement indices in ascending topological order. -/
def collectCone (baseSlot : Nat) (stmts : Array WordOp) (roots : Array Nat) : Array Nat :=
  let n := stmts.size
  let initMark : Array Bool := Array.replicate n false
  let marked0 := roots.foldl (init := initMark) fun acc s =>
    if s >= baseSlot && s - baseSlot < n then acc.set! (s - baseSlot) true else acc
  let rec walk (i : Nat) (acc : Array Bool) : Array Bool :=
    match i with
    | 0 => acc
    | k + 1 =>
      let acc' :=
        if acc.getD k false then
          let deps := wordOpDeps (stmts.getD k (.const 0 0#0))
          deps.foldl (init := acc) fun m d =>
            if d >= baseSlot && d - baseSlot < n then m.set! (d - baseSlot) true else m
        else acc
      walk k acc'
  let finalMark := walk n marked0
  Id.run do
    let mut out : Array Nat := #[]
    for i in [:n] do
      if finalMark.getD i false then
        out := out.push i
    return out

/-- Compute static combinational and per-domain cones for a `SimModule`. -/
def SimModule.computeCones {In Reg Out : List Nat} (m : SimModule In Reg Out) : ConePartition :=
  Id.run do
    let baseSlot := In.length + Reg.length
    let mut combRoots : Array Nat := #[]
    for p in m.outPorts do
      combRoots := combRoots.push p.slot
    for b in m.badSlots do
      combRoots := combRoots.push b
    for bb in m.blackboxes do
      for s in bb.inSlots do
        combRoots := combRoots.push s
    for ds in m.debugSignals do
      combRoots := combRoots.push ds.slot
    let combOps := collectCone baseSlot m.stmts combRoots
    let domOps := m.domains.map fun dom =>
      let roots := m.regs.foldl (init := #[]) fun acc r =>
        if r.domainId == dom.id then
          let acc1 := acc.push r.nextSlot
          match r.asyncReset? with
          | some ar => acc1.push ar.rstSlot
          | none => acc1
        else acc
      let roots' := match dom.icgEnSlot? with
        | some enSlot => roots.push enSlot
        | none => roots
      collectCone baseSlot m.stmts roots'
    return { combOutOps := combOps, domainOps := domOps }

/-! ## 3. Decidable Structural & Width Validator (`SimModule.checkWf`) -/

/-- Validate all `ClockDomain` descriptors against `widths`. -/
def checkDomainsWf (widths : Array Nat) (domains : Array ClockDomain) : Bool :=
  (List.range domains.size).all fun i =>
    match domains[i]? with
    | none => false
    | some d =>
      (d.id == i) &&
      match d.icgEnSlot? with
      | none => true
      | some s => checkSlotWidth widths s 1

/-- Validate `RegDesc` entries against `widths`, `Reg`, and `numDomains`. -/
def checkRegDescsWf (widths : Array Nat) (numDomains : Nat) (regs : Array RegDesc) :
    List Nat → Nat → Bool
  | [], _ => true
  | w :: ws, k =>
    match regs[k]? with
    | none => false
    | some r =>
      (r.width == w) &&
      (r.domainId < numDomains) &&
      checkSlotWidth widths r.nextSlot w &&
      (match r.asyncReset? with
       | none => true
       | some ar => checkSlotWidth widths ar.rstSlot 1) &&
      checkRegDescsWf widths numDomains regs ws (k + 1)

/-- Validate input `PortDesc` entries against `widths`, `In`, and strict slot `p.slot == k`. -/
def checkInPortDescsWf (widths : Array Nat) (ports : Array PortDesc) : List Nat → Nat → Bool
  | [], _ => true
  | w :: ws, k =>
    match ports[k]? with
    | none => false
    | some p =>
      (p.slot == k) &&
      (p.width == w) &&
      checkSlotWidth widths p.slot w &&
      checkInPortDescsWf widths ports ws (k + 1)

/-- Validate `PortDesc` entries against `widths` and expected port width list `ws`. -/
def checkPortDescsWf (widths : Array Nat) (ports : Array PortDesc) : List Nat → Nat → Bool
  | [], _ => true
  | w :: ws, k =>
    match ports[k]? with
    | none => false
    | some p =>
      (p.width == w) &&
      checkSlotWidth widths p.slot w &&
      checkPortDescsWf widths ports ws (k + 1)

/-- Validate `BlackboxPort` IDs (`bb.id == i`), slot bounds, and domain indices. -/
def checkBlackboxesWf (numSlots numDomains : Nat) (bbs : Array BlackboxPort) : Bool :=
  (List.range bbs.size).all fun i =>
    match bbs[i]? with
    | none => false
    | some bb =>
      (bb.id == i) &&
      bb.inSlots.toList.all (fun s => s < numSlots) &&
      bb.outSlots.toList.all (fun s => s < numSlots) &&
      match bb.clockDom? with
      | none => true
      | some d => d < numDomains

/-- Total decidable structural & width validator for a `SimModule`. -/
def SimModule.checkWf {In Reg Out : List Nat} (m : SimModule In Reg Out) : Bool :=
  (m.latchReset.size == Reg.sum) &&
  match checkWordOpsWf (In ++ Reg).toArray m.stmts.toList with
  | none => false
  | some widths =>
    (m.regs.size == Reg.length) &&
    (m.inPorts.size == In.length) &&
    (m.outPorts.size == Out.length) &&
    checkDomainsWf widths m.domains &&
    checkRegDescsWf widths m.domains.size m.regs Reg 0 &&
    checkInPortDescsWf widths m.inPorts In 0 &&
    checkPortDescsWf widths m.outPorts Out 0 &&
    checkBadSlots widths m.badSlots.toList &&
    checkBlackboxesWf widths.size m.domains.size m.blackboxes

/-! ## 4. Reference Multi-Clock & Async-Reset Semantics -/

/-- Test whether domain `domId` is enabled in bitmask `domMask`. -/
def domMaskHas (domMask domId : Nat) : Bool :=
  ((domMask >>> domId) &&& 1) == 1

/-- Evaluate whether a domain's ICG enable (if present) is high (`1#1`). -/
def domainIcgEnabled (domains : Array ClockDomain) (env : Array (Σ w : Nat, BitVec w))
    (domId : Nat) : Bool :=
  match domains[domId]? with
  | none => false
  | some d =>
    match d.icgEnSlot? with
    | none => true
    | some s => lookupBv env 1 s == 1#1

/-- Apply asynchronous resets to register tuple `regs` using evaluated environment `env`. -/
def applyAsyncResetsAux (regDescs : Array RegDesc) (env : Array (Σ w : Nat, BitVec w)) :
    (ws : List Nat) → BitVecs ws → Nat → BitVecs ws
  | [], (), _ => ()
  | w :: ws, (cur, rest), k =>
    let cur' :=
      match regDescs[k]? with
      | some rd =>
        match rd.asyncReset? with
        | some ar => if ar.isAsserted env then ar.resetVal w else cur
        | none => cur
      | none => cur
    (cur', applyAsyncResetsAux regDescs env ws rest (k + 1))

/-- Coincident multi-domain NBA register update with async-reset precedence (`dfrbp`/`dfstp`)
and per-domain ICG enable guards (`ite effEn d q`). -/
def evalDomainNextAux (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (env : Array (Σ w : Nat, BitVec w)) (domMask : Nat) :
    (ws : List Nat) → BitVecs ws → Nat → BitVecs ws
  | [], (), _ => ()
  | w :: ws, (cur, rest), k =>
    let nxt :=
      match regDescs[k]? with
      | none => cur
      | some rd =>
        match rd.asyncReset? with
        | some ar =>
          if ar.isAsserted env then ar.resetVal w
          else if domMaskHas domMask rd.domainId && domainIcgEnabled domains env rd.domainId then
            lookupBv env w rd.nextSlot
          else cur
        | none =>
          if domMaskHas domMask rd.domainId && domainIcgEnabled domains env rd.domainId then
            lookupBv env w rd.nextSlot
          else cur
    (nxt, evalDomainNextAux domains regDescs env domMask ws rest (k + 1))

/-- Read primary outputs from `env` according to `outPorts`. -/
def readPortsBv (env : Array (Σ w : Nat, BitVec w)) (ports : Array PortDesc) :
    (ws : List Nat) → Nat → BitVecs ws
  | [], _ => ()
  | w :: ws, k =>
    let slot := match ports[k]? with | some p => p.slot | none => 0
    (lookupBv env w slot, readPortsBv env ports ws (k + 1))

namespace SimModule

/-- Evaluated slot environment after running all `stmts` on `(ins, regs)`. -/
def evalEnv {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) : Array (Σ w : Nat, BitVec w) :=
  evalWordOps (pushHVec regs (pushHVec ins #[])) m.stmts.toList

/-- Clockless combinational evaluation (`eval_comb()`). -/
def evalComb {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) : BitVecs Out :=
  readPortsBv (m.evalEnv ins regs) m.outPorts Out 0

/-- Clockless asynchronous reset application (`apply_async_resets()`). -/
def applyAsyncResets {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) : BitVecs Reg :=
  applyAsyncResetsAux m.regs (m.evalEnv ins regs) Reg regs 0

/-- Coincident multi-domain NBA next-state evaluation (`qz_tick_domains_mask`). -/
def evalDomainNext {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (domMask : Nat) (ins : BitVecs In) (regs : BitVecs Reg) : BitVecs Reg :=
  evalDomainNextAux m.domains m.regs (m.evalEnv ins regs) domMask Reg regs 0

/-- Single-step coincident multi-domain transition returning `(nextRegs, outputs)`. -/
def stepMask {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (domMask : Nat) (ins : BitVecs In) (regs : BitVecs Reg) : BitVecs Reg × BitVecs Out :=
  let env1 := m.evalEnv ins regs
  (evalDomainNextAux m.domains m.regs env1 domMask Reg regs 0,
   readPortsBv env1 m.outPorts Out 0)

/-- Multi-cycle state trajectory under domain-mask schedule `masks` and input stream `tr`. -/
def stateAt {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (s0 : BitVecs Reg) (masks : Nat → Nat) (tr : Nat → BitVecs In) : Nat → BitVecs Reg
  | 0 => s0
  | t + 1 => (m.stepMask (masks t) (tr t) (m.stateAt s0 masks tr t)).1

/-- Multi-cycle `(state, outputs)` trace under `(masks, tr)`. -/
def runTrace {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (s0 : BitVecs Reg) (masks : Nat → Nat) (tr : Nat → BitVecs In) (t : Nat) :
    BitVecs Reg × BitVecs Out :=
  let st := m.stateAt s0 masks tr t
  (st, (m.stepMask (masks t) (tr t) st).2)

/-! ## 5. Zero-Cost Embeddings from `WordModule` -/

/-- Helper for `mkInPorts`. -/
def mkInPortsGo : List Nat → Nat → Array PortDesc → Array PortDesc
  | [], _, acc => acc
  | w :: rest, k, acc =>
    mkInPortsGo rest (k + 1) (acc.push { name := "", width := w, slot := k })

/-- Build default input `PortDesc` array for `In` (slots `0 .. In.length - 1`). -/
def mkInPorts (In : List Nat) : Array PortDesc :=
  mkInPortsGo In 0 #[]

/-- Helper for `mkOutPorts`. -/
def mkOutPortsGo (outSlots : Array Nat) : List Nat → Nat → Array PortDesc → Array PortDesc
  | [], _, acc => acc
  | w :: rest, k, acc =>
    mkOutPortsGo outSlots rest (k + 1)
      (acc.push { name := "", width := w, slot := outSlots.getD k 0 })

/-- Build default output `PortDesc` array from `outSlots` and `Out`. -/
def mkOutPorts (outSlots : Array Nat) (Out : List Nat) : Array PortDesc :=
  mkOutPortsGo outSlots Out 0 #[]

/-- Helper for `mkUniformRegDescs`. -/
def mkUniformRegDescsGo (nextRegSlots : Array Nat) :
    List Nat → Nat → Array RegDesc → Array RegDesc
  | [], _, acc => acc
  | w :: rest, k, acc =>
    mkUniformRegDescsGo nextRegSlots rest (k + 1) (acc.push {
      name := "", width := w, domainId := 0,
      nextSlot := nextRegSlots.getD k 0,
      asyncReset? := none, isCdcSync := false, initVal? := none
    })

/-- Build single-domain `RegDesc` array from `nextRegSlots` and `Reg`. -/
def mkUniformRegDescs (nextRegSlots : Array Nat) (Reg : List Nat) : Array RegDesc :=
  mkUniformRegDescsGo nextRegSlots Reg 0 #[]

/-- Return domain `1` (`gclk`) if `gatedMask[k]` is `true`, else `0` (`clk`). -/
def gatedDomainOf (gatedMask : Array Bool) (k : Nat) : Nat :=
  if gatedMask.getD k false then 1 else 0

/-- Helper for `mkGatedRegDescs`. -/
def mkGatedRegDescsGo (nextRegSlots : Array Nat) (gatedMask : Array Bool) :
    List Nat → Nat → Array RegDesc → Array RegDesc
  | [], _, acc => acc
  | w :: rest, k, acc =>
    mkGatedRegDescsGo nextRegSlots gatedMask rest (k + 1) (acc.push {
      name := "", width := w, domainId := gatedDomainOf gatedMask k,
      nextSlot := nextRegSlots.getD k 0,
      asyncReset? := none, isCdcSync := false, initVal? := none
    })

/-- Build gated `RegDesc` array from `nextRegSlots`, `Reg`, and `gatedMask`. -/
def mkGatedRegDescs (nextRegSlots : Array Nat) (Reg : List Nat)
    (gatedMask : Array Bool) : Array RegDesc :=
  mkGatedRegDescsGo nextRegSlots gatedMask Reg 0 #[]

/-- Zero-cost embedding of any single-clock `WordModule` into `SimModule` (domain 0 = `clk`). -/
def ofWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out) :
    SimModule In Reg Out where
  name := name
  latchReset := wm.latchReset
  stmts := wm.stmts
  domains := #[{ id := 0, name := "clk", edge := .pos, icgEnSlot? := none }]
  regs := mkUniformRegDescs wm.nextRegSlots Reg
  inPorts := mkInPorts In
  outPorts := mkOutPorts wm.outSlots Out
  badSlots := wm.badSlots
  blackboxes := #[]
  debugSignals := #[]

/-- Split-bank ICG embedding of a `WordModule` (domain 0 = AON `clk`, domain 1 = `gclk`
gated by `icgEnSlot`, matching `TinySilicon` `WFE` split-bank architecture). -/
def ofGatedWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out)
    (icgEnSlot : Nat) (gatedMask : Array Bool) : SimModule In Reg Out where
  name := name
  latchReset := wm.latchReset
  stmts := wm.stmts
  domains := #[
    { id := 0, name := "clk", edge := .pos, icgEnSlot? := none },
    { id := 1, name := "gclk", edge := .pos, icgEnSlot? := some icgEnSlot }
  ]
  regs := mkGatedRegDescs wm.nextRegSlots Reg gatedMask
  inPorts := mkInPorts In
  outPorts := mkOutPorts wm.outSlots Out
  badSlots := wm.badSlots
  blackboxes := #[]
  debugSignals := #[]

end SimModule

end

/-! ## 6. Exact Equivalence & Semantics Proofs (`<= std3`, `0 sorry`) -/

public section

namespace SimModule

private theorem mkInPortsGo_size (ws : List Nat) (k : Nat) (acc : Array PortDesc) :
    (mkInPortsGo ws k acc).size = acc.size + ws.length := by
  induction ws generalizing k acc with
  | nil => simp [mkInPortsGo]
  | cons w rest ih =>
    simp only [mkInPortsGo, List.length_cons]
    rw [ih, Array.size_push]
    omega

private theorem mkInPortsGo_get? (ws : List Nat) (k : Nat) (acc : Array PortDesc) (j : Nat) :
    (mkInPortsGo ws k acc)[j]? =
      if j < acc.size then acc[j]?
      else
        match ws[j - acc.size]? with
        | some w => some { name := "", width := w,
                           slot := k + (j - acc.size) }
        | none => none := by
  induction ws generalizing k acc with
  | nil =>
    simp only [mkInPortsGo, List.getElem?_nil]
    split
    · rfl
    · rename_i hge
      exact Array.getElem?_eq_none (Nat.le_of_not_lt hge)
  | cons w rest ih =>
    simp only [mkInPortsGo]
    let elem : PortDesc := { name := "", width := w, slot := k }
    change (mkInPortsGo rest (k + 1) (acc.push elem))[j]? = _
    rw [ih]
    by_cases hlt : j < acc.size
    · have hlt' : j < acc.size + 1 := by omega
      simp only [Array.size_push, hlt, hlt', ↓reduceIte, Array.getElem?_push_lt hlt,
        Array.getElem?_eq_getElem hlt]
    · by_cases heq : j = acc.size
      · subst heq
        have hlt' : acc.size < acc.size + 1 := by omega
        simp only [Array.size_push, Nat.lt_irrefl, hlt', ↓reduceIte, Array.getElem?_push_size,
          Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero, elem]
      · have hnot' : ¬ j < acc.size + 1 := by omega
        have hsub : j - acc.size = (j - (acc.size + 1)) + 1 := by omega
        simp only [Array.size_push, hlt, hnot', ↓reduceIte, hsub, List.getElem?_cons_succ]
        cases rest[j - (acc.size + 1)]? with
        | none => rfl
        | some w' =>
          have hidx : k + 1 + (j - (acc.size + 1)) = k + (j - (acc.size + 1) + 1) := by omega
          simp [hidx]

private theorem mkOutPortsGo_size (outSlots : Array Nat) (ws : List Nat) (k : Nat)
    (acc : Array PortDesc) :
    (mkOutPortsGo outSlots ws k acc).size = acc.size + ws.length := by
  induction ws generalizing k acc with
  | nil => simp [mkOutPortsGo]
  | cons w rest ih =>
    simp only [mkOutPortsGo, List.length_cons]
    rw [ih, Array.size_push]
    omega

private theorem mkOutPortsGo_get? (outSlots : Array Nat) (ws : List Nat) (k : Nat)
    (acc : Array PortDesc) (j : Nat) :
    (mkOutPortsGo outSlots ws k acc)[j]? =
      if j < acc.size then acc[j]?
      else
        match ws[j - acc.size]? with
        | some w => some { name := "", width := w,
                           slot := outSlots.getD (k + (j - acc.size)) 0 }
        | none => none := by
  induction ws generalizing k acc with
  | nil =>
    simp only [mkOutPortsGo, List.getElem?_nil]
    split
    · rfl
    · rename_i hge
      exact Array.getElem?_eq_none (Nat.le_of_not_lt hge)
  | cons w rest ih =>
    simp only [mkOutPortsGo]
    let elem : PortDesc := { name := "", width := w, slot := outSlots.getD k 0 }
    change (mkOutPortsGo outSlots rest (k + 1) (acc.push elem))[j]? = _
    rw [ih]
    by_cases hlt : j < acc.size
    · have hlt' : j < acc.size + 1 := by omega
      simp only [Array.size_push, hlt, hlt', ↓reduceIte, Array.getElem?_push_lt hlt,
        Array.getElem?_eq_getElem hlt]
    · by_cases heq : j = acc.size
      · subst heq
        have hlt' : acc.size < acc.size + 1 := by omega
        simp only [Array.size_push, Nat.lt_irrefl, hlt', ↓reduceIte, Array.getElem?_push_size,
          Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero, elem]
      · have hnot' : ¬ j < acc.size + 1 := by omega
        have hsub : j - acc.size = (j - (acc.size + 1)) + 1 := by omega
        simp only [Array.size_push, hlt, hnot', ↓reduceIte, hsub, List.getElem?_cons_succ]
        cases rest[j - (acc.size + 1)]? with
        | none => rfl
        | some w' =>
          have hidx : k + 1 + (j - (acc.size + 1)) = k + (j - (acc.size + 1) + 1) := by omega
          simp [hidx]

private theorem mkUniformRegDescsGo_size (nextRegSlots : Array Nat)
    (ws : List Nat) (k : Nat) (acc : Array RegDesc) :
    (mkUniformRegDescsGo nextRegSlots ws k acc).size = acc.size + ws.length := by
  induction ws generalizing k acc with
  | nil => simp [mkUniformRegDescsGo]
  | cons w rest ih =>
    simp only [mkUniformRegDescsGo, List.length_cons]
    rw [ih, Array.size_push]
    omega

private theorem mkUniformRegDescsGo_get? (nextRegSlots : Array Nat)
    (ws : List Nat) (k : Nat) (acc : Array RegDesc) (j : Nat) :
    (mkUniformRegDescsGo nextRegSlots ws k acc)[j]? =
      if j < acc.size then acc[j]?
      else
        match ws[j - acc.size]? with
        | some w =>
          let idx := k + (j - acc.size)
          some { name := "", width := w, domainId := 0,
                 nextSlot := nextRegSlots.getD idx 0,
                 asyncReset? := none, isCdcSync := false, initVal? := none }
        | none => none := by
  induction ws generalizing k acc with
  | nil =>
    simp only [mkUniformRegDescsGo, List.getElem?_nil]
    split
    · rfl
    · rename_i hge
      exact Array.getElem?_eq_none (Nat.le_of_not_lt hge)
  | cons w rest ih =>
    simp only [mkUniformRegDescsGo]
    let elem : RegDesc := {
      name := "", width := w, domainId := 0,
      nextSlot := nextRegSlots.getD k 0,
      asyncReset? := none, isCdcSync := false, initVal? := none
    }
    change (mkUniformRegDescsGo nextRegSlots rest (k + 1) (acc.push elem))[j]? = _
    rw [ih]
    by_cases hlt : j < acc.size
    · have hlt' : j < acc.size + 1 := by omega
      simp only [Array.size_push, hlt, hlt', ↓reduceIte, Array.getElem?_push_lt hlt,
        Array.getElem?_eq_getElem hlt]
    · by_cases heq : j = acc.size
      · subst heq
        have hlt' : acc.size < acc.size + 1 := by omega
        simp only [Array.size_push, Nat.lt_irrefl, hlt', ↓reduceIte, Array.getElem?_push_size,
          Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero, elem]
      · have hnot' : ¬ j < acc.size + 1 := by omega
        have hsub : j - acc.size = (j - (acc.size + 1)) + 1 := by omega
        simp only [Array.size_push, hlt, hnot', ↓reduceIte, hsub, List.getElem?_cons_succ]
        cases rest[j - (acc.size + 1)]? with
        | none => rfl
        | some w' =>
          have hidx : k + 1 + (j - (acc.size + 1)) = k + (j - (acc.size + 1) + 1) := by omega
          simp [hidx]

private theorem mkUniformRegDescs_get? (nextRegSlots : Array Nat) (Reg : List Nat) (j : Nat) :
    (mkUniformRegDescs nextRegSlots Reg)[j]? =
      match Reg[j]? with
      | some w => some { name := "", width := w, domainId := 0,
                         nextSlot := nextRegSlots.getD j 0 }
      | none => none := by
  unfold mkUniformRegDescs
  rw [mkUniformRegDescsGo_get?]
  simp

private theorem mkOutPorts_get? (outSlots : Array Nat) (Out : List Nat) (j : Nat) :
    (mkOutPorts outSlots Out)[j]? =
      match Out[j]? with
      | some w => some { name := "", width := w, slot := outSlots.getD j 0 }
      | none => none := by
  unfold mkOutPorts
  rw [mkOutPortsGo_get?]
  simp

private theorem mkInPorts_get? (In : List Nat) (j : Nat) :
    (mkInPorts In)[j]? =
      match In[j]? with
      | some w => some { name := "", width := w, slot := j }
      | none => none := by
  unfold mkInPorts
  rw [mkInPortsGo_get?]
  simp

private theorem readPortsBv_mkOutPorts (env : Array (Σ w : Nat, BitVec w))
    (outSlots : Array Nat) (Out : List Nat) :
    ∀ (ws : List Nat) (k : Nat),
      (∀ i w, ws[i]? = some w → Out[k + i]? = some w) →
      readPortsBv env (mkOutPorts outSlots Out) ws k = readHVecBv env outSlots ws k
  | [], _, _ => rfl
  | w :: ws, k, hsub => by
    have h0 : Out[k]? = some w := by
      have := hsub 0 w rfl
      simpa using this
    have hrest : ∀ i w', ws[i]? = some w' → Out[(k + 1) + i]? = some w' := by
      intro i w' hi
      have := hsub (i + 1) w' (by simpa using hi)
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rwa [← hidx]
    simp only [readPortsBv, readHVecBv, mkOutPorts_get?, h0]
    exact congrArg (lookupBv env w (outSlots.getD k 0), ·)
      (readPortsBv_mkOutPorts env outSlots Out ws (k + 1) hrest)

private theorem evalDomainNextAux_ofWordModule (env : Array (Σ w : Nat, BitVec w))
    (nextRegSlots : Array Nat) (Reg : List Nat) :
    ∀ (ws : List Nat) (regs : BitVecs ws) (k : Nat),
      (∀ i w, ws[i]? = some w → Reg[k + i]? = some w) →
      evalDomainNextAux #[{ id := 0, name := "clk", edge := .pos, icgEnSlot? := none }]
        (mkUniformRegDescs nextRegSlots Reg) env 1 ws regs k =
        readHVecBv env nextRegSlots ws k
  | [], (), _, _ => rfl
  | w :: ws, (_, rest), k, hsub => by
    have h0 : Reg[k]? = some w := by
      have := hsub 0 w rfl
      simpa using this
    have hrest : ∀ i w', ws[i]? = some w' → Reg[(k + 1) + i]? = some w' := by
      intro i w' hi
      have := hsub (i + 1) w' (by simpa using hi)
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rwa [← hidx]
    have hdom1 : domMaskHas 1 0 = true := by decide
    have hicg : domainIcgEnabled #[{ id := 0, name := "clk", edge := .pos, icgEnSlot? := none }]
        env 0 = true := rfl
    simp only [evalDomainNextAux, readHVecBv, mkUniformRegDescs_get?, h0, hdom1, hicg,
      Bool.and_self, ↓reduceIte]
    exact congrArg (lookupBv env w (nextRegSlots.getD k 0), ·)
      (evalDomainNextAux_ofWordModule env nextRegSlots Reg ws rest (k + 1) hrest)

/-- `SimModule.ofWordModule` evaluates the exact same slot environment as `WordModule`. -/
theorem evalEnv_ofWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) :
    (ofWordModule name wm).evalEnv ins regs = wm.evalEnv ins regs := rfl

/-- `SimModule.ofWordModule` single-step semantics matches `WordModule.step` bit-for-bit. -/
theorem stepMask_ofWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) :
    (ofWordModule name wm).stepMask 1 ins regs = wm.step ins regs := by
  unfold stepMask WordModule.step ofWordModule
  simp only [evalEnv, WordModule.evalEnv]
  congr 1
  · exact evalDomainNextAux_ofWordModule _ wm.nextRegSlots Reg Reg regs 0
      (fun i w h => by simpa using h)
  · exact readPortsBv_mkOutPorts _ wm.outSlots Out Out 0 (fun i w h => by simpa using h)

/-- Multi-cycle state trace of `SimModule.ofWordModule` matches `WordModule.stateAt`. -/
theorem stateAt_ofWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) :
    ∀ t : Nat, (ofWordModule name wm).stateAt s0 (fun _ => 1) tr t = wm.stateAt s0 tr t
  | 0 => rfl
  | t + 1 => by
    simp only [stateAt, WordModule.stateAt, stateAt_ofWordModule name wm s0 tr t,
      stepMask_ofWordModule]

/-- Multi-cycle `(state, outputs)` trace of `SimModule.ofWordModule` matches
`WordModule.runTrace`. -/
theorem runTrace_ofWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out)
    (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (t : Nat) :
    (ofWordModule name wm).runTrace s0 (fun _ => 1) tr t = wm.runTrace s0 tr t := by
  simp only [runTrace, WordModule.runTrace, stateAt_ofWordModule, stepMask_ofWordModule]

private theorem checkWordOpsWf_prefix (base : Array Nat) (ops : List WordOp) (widths : Array Nat)
    (h : checkWordOpsWf base ops = some widths) :
    ∀ j < base.size, widths[j]? = base[j]? := by
  induction ops generalizing base with
  | nil =>
    simp only [checkWordOpsWf, Option.some.injEq] at h
    subst h
    intro j _
    rfl
  | cons op rest ih =>
    unfold checkWordOpsWf at h
    split at h
    · intro j hj
      have hlt : j < (base.push op.outWidth).size := by simp; omega
      rw [ih (base.push op.outWidth) h j hlt, Array.getElem?_push_lt hj,
        Array.getElem?_eq_getElem hj]
    · cases h

private theorem checkInPortDescsWf_mkInPorts (widths : Array Nat) (In Reg : List Nat)
    (hpref : ∀ j < (In ++ Reg).toArray.size, widths[j]? = (In ++ Reg).toArray[j]?) :
    ∀ (ws : List Nat) (k : Nat),
      (∀ i w, ws[i]? = some w → In[k + i]? = some w) →
      checkInPortDescsWf widths (mkInPorts In) ws k = true
  | [], _, _ => rfl
  | w :: ws, k, hsub => by
    have h0 : In[k]? = some w := by
      have := hsub 0 w rfl
      simpa using this
    have hklt : k < In.length :=
      match Nat.lt_or_ge k In.length with
      | Or.inl h => h
      | Or.inr hge => by rw [List.getElem?_eq_none hge] at h0; cases h0
    have hltIR : k < (In ++ Reg).toArray.size := by
      simp only [List.size_toArray, List.length_append]
      omega
    have hw : widths[k]? = some w := by
      rw [hpref k hltIR]
      simp only [List.getElem?_toArray, List.getElem?_append_left hklt, h0]
    have hrest : ∀ i w', ws[i]? = some w' → In[(k + 1) + i]? = some w' := by
      intro i w' hi
      have := hsub (i + 1) w' (by simpa using hi)
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rwa [← hidx]
    simp only [checkInPortDescsWf, mkInPorts_get?, h0, checkSlotWidth, hw, beq_self_eq_true,
      Bool.true_and]
    exact checkInPortDescsWf_mkInPorts widths In Reg hpref ws (k + 1) hrest

private theorem checkPortDescsWf_mkOutPorts (widths : Array Nat) (outSlots : Array Nat)
    (Out : List Nat) :
    ∀ (ws : List Nat) (k : Nat),
      (∀ i w, ws[i]? = some w → Out[k + i]? = some w) →
      checkSlotsList widths outSlots ws k = true →
      checkPortDescsWf widths (mkOutPorts outSlots Out) ws k = true
  | [], _, _, _ => rfl
  | w :: ws, k, hsub, hchk => by
    have h0 : Out[k]? = some w := by
      have := hsub 0 w rfl
      simpa using this
    have hrest : ∀ i w', ws[i]? = some w' → Out[(k + 1) + i]? = some w' := by
      intro i w' hi
      have := hsub (i + 1) w' (by simpa using hi)
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rwa [← hidx]
    simp only [checkSlotsList, Bool.and_eq_true] at hchk
    simp only [checkPortDescsWf, mkOutPorts_get?, h0, beq_self_eq_true, Bool.true_and,
      hchk.1]
    exact checkPortDescsWf_mkOutPorts widths outSlots Out ws (k + 1) hrest hchk.2

private theorem checkRegDescsWf_mkUniformRegDescs (widths : Array Nat) (nextRegSlots : Array Nat)
    (Reg : List Nat) :
    ∀ (ws : List Nat) (k : Nat),
      (∀ i w, ws[i]? = some w → Reg[k + i]? = some w) →
      checkSlotsList widths nextRegSlots ws k = true →
      checkRegDescsWf widths 1 (mkUniformRegDescs nextRegSlots Reg) ws k = true
  | [], _, _, _ => rfl
  | w :: ws, k, hsub, hchk => by
    have h0 : Reg[k]? = some w := by
      have := hsub 0 w rfl
      simpa using this
    have hrest : ∀ i w', ws[i]? = some w' → Reg[(k + 1) + i]? = some w' := by
      intro i w' hi
      have := hsub (i + 1) w' (by simpa using hi)
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rwa [← hidx]
    simp only [checkSlotsList, Bool.and_eq_true] at hchk
    simp only [checkRegDescsWf, mkUniformRegDescs_get?, h0, beq_self_eq_true,
      Bool.true_and, hchk.1]
    exact checkRegDescsWf_mkUniformRegDescs widths nextRegSlots Reg ws (k + 1) hrest hchk.2

/-- Well-formedness is preserved by `SimModule.ofWordModule`. -/
theorem checkWf_ofWordModule {In Reg Out : List Nat} (name : String) (wm : WordModule In Reg Out)
    (hwf : wm.checkWf = true) :
    (ofWordModule name wm).checkWf = true := by
  unfold WordModule.checkWf at hwf
  unfold SimModule.checkWf ofWordModule
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨hlr, hrest⟩
  cases hops : checkWordOpsWf (In ++ Reg).toArray wm.stmts.toList with
  | none => rw [hops] at hrest; cases hrest
  | some widths =>
    rw [hops] at hrest
    simp only [Bool.and_eq_true] at hrest
    rcases hrest with ⟨⟨⟨⟨_, _⟩, hreg⟩, hout⟩, hbad⟩
    have hpref := checkWordOpsWf_prefix (In ++ Reg).toArray wm.stmts.toList widths hops
    have hregSz : (mkUniformRegDescs wm.nextRegSlots Reg).size = Reg.length := by
      unfold mkUniformRegDescs; rw [mkUniformRegDescsGo_size]; simp
    have hinSz : (mkInPorts In).size = In.length := by
      unfold mkInPorts; rw [mkInPortsGo_size]; simp
    have houtSz : (mkOutPorts wm.outSlots Out).size = Out.length := by
      unfold mkOutPorts; rw [mkOutPortsGo_size]; simp
    have hdomSz : (#[{ id := 0, name := "clk", edge := .pos, icgEnSlot? := none }] :
        Array ClockDomain).size = 1 := rfl
    have hdomWf : checkDomainsWf widths
        #[{ id := 0, name := "clk", edge := .pos, icgEnSlot? := none }] = true := rfl
    have hbbWf : checkBlackboxesWf widths.size 1 #[] = true := rfl
    have hregWf := checkRegDescsWf_mkUniformRegDescs widths wm.nextRegSlots Reg Reg 0
      (fun i w h => by simpa using h) hreg
    have hinWf := checkInPortDescsWf_mkInPorts widths In Reg hpref In 0
      (fun i w h => by simpa using h)
    have houtWf := checkPortDescsWf_mkOutPorts widths wm.outSlots Out Out 0
      (fun i w h => by simpa using h) hout
    simp only [hlr, Bool.true_and, hregSz, hinSz, houtSz, beq_self_eq_true,
      hdomWf, hdomSz, hregWf, hinWf, houtWf, hbad, hbbWf]

private theorem mkGatedRegDescsGo_size (nextRegSlots : Array Nat) (gatedMask : Array Bool)
    (ws : List Nat) (k : Nat) (acc : Array RegDesc) :
    (mkGatedRegDescsGo nextRegSlots gatedMask ws k acc).size = acc.size + ws.length := by
  induction ws generalizing k acc with
  | nil => simp [mkGatedRegDescsGo]
  | cons w rest ih =>
    simp only [mkGatedRegDescsGo, List.length_cons]
    rw [ih, Array.size_push]
    omega

private theorem mkGatedRegDescsGo_get? (nextRegSlots : Array Nat) (gatedMask : Array Bool)
    (ws : List Nat) (k : Nat) (acc : Array RegDesc) (j : Nat) :
    (mkGatedRegDescsGo nextRegSlots gatedMask ws k acc)[j]? =
      if j < acc.size then acc[j]?
      else
        match ws[j - acc.size]? with
        | some w =>
          let idx := k + (j - acc.size)
          some { name := "", width := w,
                 domainId := gatedDomainOf gatedMask idx,
                 nextSlot := nextRegSlots.getD idx 0,
                 asyncReset? := none, isCdcSync := false, initVal? := none }
        | none => none := by
  induction ws generalizing k acc with
  | nil =>
    simp only [mkGatedRegDescsGo, List.getElem?_nil]
    split
    · rfl
    · rename_i hge
      exact Array.getElem?_eq_none (Nat.le_of_not_lt hge)
  | cons w rest ih =>
    simp only [mkGatedRegDescsGo]
    let elem : RegDesc := {
      name := "", width := w,
      domainId := gatedDomainOf gatedMask k,
      nextSlot := nextRegSlots.getD k 0,
      asyncReset? := none, isCdcSync := false, initVal? := none
    }
    change (mkGatedRegDescsGo nextRegSlots gatedMask rest (k + 1) (acc.push elem))[j]? = _
    rw [ih]
    by_cases hlt : j < acc.size
    · have hlt' : j < acc.size + 1 := by omega
      simp only [Array.size_push, hlt, hlt', ↓reduceIte, Array.getElem?_push_lt hlt,
        Array.getElem?_eq_getElem hlt]
    · by_cases heq : j = acc.size
      · subst heq
        have hlt' : acc.size < acc.size + 1 := by omega
        simp only [Array.size_push, Nat.lt_irrefl, hlt', ↓reduceIte, Array.getElem?_push_size,
          Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero, elem]
      · have hnot' : ¬ j < acc.size + 1 := by omega
        have hsub : j - acc.size = (j - (acc.size + 1)) + 1 := by omega
        simp only [Array.size_push, hlt, hnot', ↓reduceIte, hsub, List.getElem?_cons_succ]
        cases rest[j - (acc.size + 1)]? with
        | none => rfl
        | some w' =>
          have hidx : k + 1 + (j - (acc.size + 1)) = k + (j - (acc.size + 1) + 1) := by omega
          simp [hidx]

private theorem mkGatedRegDescs_get? (nextRegSlots : Array Nat) (gatedMask : Array Bool)
    (Reg : List Nat) (j : Nat) :
    (mkGatedRegDescs nextRegSlots Reg gatedMask)[j]? =
      match Reg[j]? with
      | some w => some { name := "", width := w,
                         domainId := gatedDomainOf gatedMask j,
                         nextSlot := nextRegSlots.getD j 0 }
      | none => none := by
  unfold mkGatedRegDescs
  rw [mkGatedRegDescsGo_get?]
  simp

private theorem checkRegDescsWf_mkGatedRegDescs (widths : Array Nat) (nextRegSlots : Array Nat)
    (gatedMask : Array Bool) (Reg : List Nat) :
    ∀ (ws : List Nat) (k : Nat),
      (∀ i w, ws[i]? = some w → Reg[k + i]? = some w) →
      checkSlotsList widths nextRegSlots ws k = true →
      checkRegDescsWf widths 2 (mkGatedRegDescs nextRegSlots Reg gatedMask) ws k = true
  | [], _, _, _ => rfl
  | w :: ws, k, hsub, hchk => by
    have h0 : Reg[k]? = some w := by
      have := hsub 0 w rfl
      simpa using this
    have hrest : ∀ i w', ws[i]? = some w' → Reg[(k + 1) + i]? = some w' := by
      intro i w' hi
      have := hsub (i + 1) w' (by simpa using hi)
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rwa [← hidx]
    have hdomLt : decide (gatedDomainOf gatedMask k < 2) = true := by
      unfold gatedDomainOf
      cases gatedMask.getD k false <;> decide
    simp only [checkSlotsList, Bool.and_eq_true] at hchk
    simp only [checkRegDescsWf, mkGatedRegDescs_get?, h0, beq_self_eq_true,
      hdomLt, Bool.true_and, hchk.1]
    exact checkRegDescsWf_mkGatedRegDescs widths nextRegSlots gatedMask Reg ws (k + 1)
      hrest hchk.2

/-- Well-formedness is preserved by `SimModule.ofGatedWordModule` whenever `icgEnSlot` is a
well-typed 1-bit slot in `wm`'s slot table. -/
theorem checkWf_ofGatedWordModule {In Reg Out : List Nat} (name : String)
    (wm : WordModule In Reg Out) (icgEnSlot : Nat) (gatedMask : Array Bool)
    (hwf : wm.checkWf = true)
    (hicg : ∀ widths, checkWordOpsWf (In ++ Reg).toArray wm.stmts.toList = some widths →
      checkSlotWidth widths icgEnSlot 1 = true) :
    (ofGatedWordModule name wm icgEnSlot gatedMask).checkWf = true := by
  unfold WordModule.checkWf at hwf
  unfold SimModule.checkWf ofGatedWordModule
  simp only [Bool.and_eq_true] at hwf
  rcases hwf with ⟨hlr, hrest⟩
  cases hops : checkWordOpsWf (In ++ Reg).toArray wm.stmts.toList with
  | none => rw [hops] at hrest; cases hrest
  | some widths =>
    rw [hops] at hrest
    simp only [Bool.and_eq_true] at hrest
    rcases hrest with ⟨⟨⟨⟨_, _⟩, hreg⟩, hout⟩, hbad⟩
    have hpref := checkWordOpsWf_prefix (In ++ Reg).toArray wm.stmts.toList widths hops
    have hregSz : (mkGatedRegDescs wm.nextRegSlots Reg gatedMask).size = Reg.length := by
      unfold mkGatedRegDescs; rw [mkGatedRegDescsGo_size]; simp
    have hinSz : (mkInPorts In).size = In.length := by
      unfold mkInPorts; rw [mkInPortsGo_size]; simp
    have houtSz : (mkOutPorts wm.outSlots Out).size = Out.length := by
      unfold mkOutPorts; rw [mkOutPortsGo_size]; simp
    have hdomSz : (#[ { id := 0, name := "clk", edge := .pos, icgEnSlot? := none }
                    , { id := 1, name := "gclk", edge := .pos, icgEnSlot? := some icgEnSlot } ] :
        Array ClockDomain).size = 2 := rfl
    have hdomWf : checkDomainsWf widths
        #[ { id := 0, name := "clk", edge := .pos, icgEnSlot? := none }
         , { id := 1, name := "gclk", edge := .pos, icgEnSlot? := some icgEnSlot } ] = true := by
      simp only [checkDomainsWf, hdomSz, List.all_eq_true, List.mem_range]
      intro x hx
      match x with
      | 0 => rfl
      | 1 => simpa using hicg widths hops
      | _ + 2 => omega
    have hbbWf : checkBlackboxesWf widths.size 2 #[] = true := rfl
    have hregWf := checkRegDescsWf_mkGatedRegDescs widths wm.nextRegSlots gatedMask Reg Reg 0
      (fun i w h => by simpa using h) hreg
    have hinWf := checkInPortDescsWf_mkInPorts widths In Reg hpref In 0
      (fun i w h => by simpa using h)
    have houtWf := checkPortDescsWf_mkOutPorts widths wm.outSlots Out Out 0
      (fun i w h => by simpa using h) hout
    simp only [hlr, Bool.true_and, hregSz, hinSz, houtSz, beq_self_eq_true,
      hdomWf, hdomSz, hregWf, hinWf, houtWf, hbad, hbbWf]

/-- Async-reset precedence theorem (`dfrbp`/`dfstp`): when the head register's `AsyncReset` is
asserted, `evalDomainNextAux` holds `ar.resetVal w` regardless of `domMask` or clock edges. -/
theorem asyncReset_precedence_head (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (env : Array (Σ w : Nat, BitVec w)) (domMask : Nat) (w : Nat) (ws : List Nat)
    (cur : BitVec w) (rest : BitVecs ws) (k : Nat) (rd : RegDesc) (ar : AsyncReset)
    (hrd : regDescs[k]? = some rd) (har : rd.asyncReset? = some ar)
    (hassert : ar.isAsserted env = true) :
    (evalDomainNextAux domains regDescs env domMask (w :: ws) (cur, rest) k).1 =
      ar.resetVal w := by
  simp [evalDomainNextAux, hrd, har, hassert]

/-- Split-bank ICG stutter theorem (`ite effEn d q`): when a register has no asserted async reset
and its domain's ICG enable is `0#1`, `evalDomainNextAux` holds its previous value `cur`. -/
theorem icg_stutter_head (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (env : Array (Σ w : Nat, BitVec w)) (domMask : Nat) (w : Nat) (ws : List Nat)
    (cur : BitVec w) (rest : BitVecs ws) (k : Nat) (rd : RegDesc)
    (hrd : regDescs[k]? = some rd)
    (hnoRst : ∀ ar, rd.asyncReset? = some ar → ar.isAsserted env = false)
    (hdis : domainIcgEnabled domains env rd.domainId = false) :
    (evalDomainNextAux domains regDescs env domMask (w :: ws) (cur, rest) k).1 = cur := by
  simp only [evalDomainNextAux, hrd]
  cases har : rd.asyncReset? with
  | none => simp [hdis]
  | some ar =>
    have hfa := hnoRst ar har
    simp [hfa, hdis]

#assert_std3 evalEnv_ofWordModule
#assert_std3 stepMask_ofWordModule
#assert_std3 stateAt_ofWordModule
#assert_std3 runTrace_ofWordModule
#assert_std3 checkWf_ofWordModule
#assert_std3 checkWf_ofGatedWordModule
#assert_std3 asyncReset_precedence_head
#assert_std3 icg_stutter_head

end SimModule

end

end LeanQbe.T.Examples.Quartz.Sim
