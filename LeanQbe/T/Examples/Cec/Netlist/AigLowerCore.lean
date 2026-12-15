/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Netlist.Cells

/-!
# Elaborated Netlist IR, Direct Semantics & Core AIG Lowering (`Cec.Netlist.AigLowerCore`)

Defines the flat numeric-ID netlist IR (`ElabNetlist`), direct gate-by-gate evaluation
(`evalDrivers`, `evalFlopNext`, `evalNetlistNext`, `evalNetlistOut`), topological fixpoint
soundness (`evalDrivers_fixpoint`), and verified single-clock AIG lowering (`lowerElabToAig`,
`lowerElabToAig_sound`, `lowerElabToAig_lits_wf`). Re-exported publicly by `Cec.Netlist.AigLower`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq

public section

/-! ## 1. Net-ID Elaboration IR & Direct Gate-by-Gate Semantics -/

/-- Canonical numeric net identifier assigned during elaboration. -/
abbrev NetId := Nat

/-- Numeric-ID bit signal. -/
inductive NetSig where
  | const (val : Bool)
  | net (id : NetId)

namespace NetSig

/-- Evaluate a `NetSig` under net valuation `env`. -/
@[expose] def eval (env : NetId → Bool) : NetSig → Bool
  | .const v => v
  | .net id => env id

/-- Net IDs referenced by a `NetSig`. -/
@[expose] def deps : NetSig → List NetId
  | .const _ => []
  | .net id => [id]

/-- True iff a `NetSig` is a dynamic net (not tied to a static constant `0`/`1`). -/
@[expose] def isDynamic : NetSig → Bool
  | .const _ => false
  | .net _ => true

end NetSig

/-- Numeric-ID combinational Boolean expression. -/
inductive CombNetExpr where
  | const (val : Bool)
  | net (id : NetId)
  | not (e : CombNetExpr)
  | and (a b : CombNetExpr)
  | or (a b : CombNetExpr)
  | xor (a b : CombNetExpr)
  | ite (cond t f : CombNetExpr)

namespace CombNetExpr

/-- Evaluate a `CombNetExpr` under net valuation `env`. -/
@[expose] def eval (env : NetId → Bool) : CombNetExpr → Bool
  | .const v => v
  | .net id => env id
  | .not e => !(eval env e)
  | .and a b => eval env a && eval env b
  | .or a b => eval env a || eval env b
  | .xor a b => eval env a ^^ eval env b
  | .ite c t f => if eval env c then eval env t else eval env f

/-- Collect all `NetId`s read by a `CombNetExpr`. -/
@[expose] def deps : CombNetExpr → List NetId
  | .const _ => []
  | .net id => [id]
  | .not e => e.deps
  | .and a b => a.deps ++ b.deps
  | .or a b => a.deps ++ b.deps
  | .xor a b => a.deps ++ b.deps
  | .ite c t f => c.deps ++ t.deps ++ f.deps

end CombNetExpr

/-- Single combinational gate or `assign` driver writing `outId := expr`. -/
structure CombNetDriver where
  outId : NetId
  expr : CombNetExpr

/-- Elaborated enable condition `(enSig == enActive) || teSig?`. -/
structure ElabEnable where
  enSig : NetSig
  enActive : Bool
  teSig? : Option NetSig := none

namespace ElabEnable

/-- Evaluate a clock/flop enable condition under `env`. -/
@[expose] def eval (env : NetId → Bool) (e : ElabEnable) : Bool :=
  let mainEn := e.enSig.eval env == e.enActive
  let testEn := match e.teSig? with
    | none => false
    | some ts => ts.eval env
  mainEn || testEn

/-- Net IDs referenced by an `ElabEnable`. -/
@[expose] def deps (e : ElabEnable) : List NetId :=
  e.enSig.deps ++ (match e.teSig? with | none => [] | some ts => ts.deps)

end ElabEnable

/-- Elaborated reset and optional secondary preset specification for one unbanked 1-bit flop. -/
structure ElabReset where
  kind : ResetKind := .none
  sig? : Option NetSig := none
  active : Bool := true
  resetVal : Bool := false
  setKind : ResetKind := .none
  setSig? : Option NetSig := none
  setActive : Bool := true
  setVal : Bool := true

namespace ElabReset

/-- Net IDs referenced by an `ElabReset` (both primary reset and optional preset). -/
@[expose] def deps (r : ElabReset) : List NetId :=
  (match r.sig? with | none => [] | some s => s.deps) ++
  (match r.setSig? with | none => [] | some s => s.deps)

end ElabReset

/-- Elaborated unbanked 1-bit flip-flop with traced clock enables and reset kind. -/
structure ElabFlop where
  instName : String
  laneIdx : Nat
  qId : NetId
  dSig : NetSig
  enConds : List ElabEnable
  rst : ElabReset
  rootClock : NetSig
  clkPol : ClockPolarity

/-- Fully elaborated flat bit-level netlist ready for simulation or AIG lowering. -/
structure ElabNetlist where
  numNets : Nat
  piIds : Array NetId
  poSigs : Array NetSig
  flops : Array ElabFlop
  drivers : List CombNetDriver
  blackboxes : List BlackboxIface := []

deriving instance DecidableEq, Inhabited for
  NetSig, CombNetExpr, CombNetDriver, ElabEnable, ElabReset, ElabFlop
deriving instance Inhabited for ElabNetlist

end

public section
deriving instance Repr for
  NetSig, CombNetExpr, CombNetDriver, ElabEnable, ElabReset, ElabFlop, ElabNetlist
end

public section

/-- Initial net valuation mapping primary inputs (`inp`) and flop `Q` outputs (`st`). -/
@[expose] def initEnv (nl : ElabNetlist) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (id : NetId) : Bool :=
  match (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | some i => inp i
  | none =>
    match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | some j => st j
    | none => false

/-- Update net valuation across one combinational driver. -/
@[expose] def evalDriver (env : NetId → Bool) (d : CombNetDriver) : NetId → Bool :=
  fun k => if k == d.outId then d.expr.eval env else env k

/-- Gate-by-gate sequential fold of combinational drivers in topological order. -/
@[expose] def evalDrivers (env : NetId → Bool) (ds : List CombNetDriver) : NetId → Bool :=
  ds.foldl evalDriver env

/-- Next-state semantics of a single 1-bit flop lane parameterized by `clkActive`:
- `.none`: updates to `D` when `clkActive && effEn`, else holds `curQ`
- `.sync`: synchronous reset/preset fires only when `clkActive && effEn` (`rst` beats `preset`)
- `.async`: asynchronous reset/preset fires immediately regardless of `clkActive` or `effEn`
  (`rst` beats `preset`, and async overrides sync/clocked updates). -/
@[expose] def evalFlopNext (clkActive : Bool) (env : NetId → Bool) (f : ElabFlop)
    (curQ : Bool) : Bool :=
  let effEn := f.enConds.all (ElabEnable.eval env)
  let rstActive := match f.rst.sig? with
    | none => false
    | some rs => rs.eval env == f.rst.active
  let setActive := match f.rst.setSig? with
    | none => false
    | some ss => ss.eval env == f.rst.setActive
  let d1 := match f.rst.setKind with
    | .sync => if setActive then f.rst.setVal else f.dSig.eval env
    | _ => f.dSig.eval env
  let syncVal := match f.rst.kind with
    | .sync => if rstActive then f.rst.resetVal else d1
    | _ => d1
  let clkVal := if clkActive && effEn then syncVal else curQ
  let afterAsyncSet := match f.rst.setKind with
    | .async => if setActive then f.rst.setVal else clkVal
    | _ => clkVal
  match f.rst.kind with
  | .async => if rstActive then f.rst.resetVal else afterAsyncSet
  | _ => afterAsyncSet

/-- Direct netlist next-state evaluation across all unbanked flip-flops. -/
@[expose] def evalNetlistNext (clkActive : Bool) (nl : ElabNetlist) (inp : Bits nl.piIds.size)
    (st : Bits nl.flops.size) : Bits nl.flops.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun j => evalFlopNext clkActive env nl.flops[j] (st j)

/-- Direct netlist primary-output evaluation. -/
@[expose] def evalNetlistOut (nl : ElabNetlist) (inp : Bits nl.piIds.size)
    (st : Bits nl.flops.size) : Bits nl.poSigs.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun k => nl.poSigs[k].eval env

/-! ## 2. Topological Order Check & Fixpoint Soundness -/

/-- Decidable check that `ds` is in valid topological order with unique `outId`s
and no backward/self dependencies. -/
@[expose] def isTopoDrivers : List CombNetDriver → Bool
  | [] => true
  | d :: ds =>
    !(ds.any (fun d' => d'.outId == d.outId)) &&
      d.expr.deps.all (fun dep =>
        dep != d.outId && !(ds.any (fun d' => d'.outId == dep))) &&
      isTopoDrivers ds

/-- Check that `piIds` and `flops.map qId` are pairwise disjoint and duplicate-free,
and that no combinational driver overwrites a primary input or flop `Q` net. -/
@[expose] def checkSourcesWf (nl : ElabNetlist) : Bool :=
  let piList := nl.piIds.toList
  let qList := nl.flops.toList.map (·.qId)
  let piNodup := piList.Nodup
  let qNodup := qList.Nodup
  let disj := piList.all (fun p => !(qList.contains p))
  let drvDisj := nl.drivers.all fun d =>
    !(piList.contains d.outId) && !(qList.contains d.outId)
  piNodup && qNodup && disj && drvDisj

/-- Decidable well-formedness check for `ElabNetlist` net bounds, disjointness, and
topological order. -/
@[expose] def checkElabWf (nl : ElabNetlist) : Bool :=
  let piOk := nl.piIds.toList.all (fun id => decide (id < nl.numNets))
  let poOk := nl.poSigs.toList.all (fun s => s.deps.all (fun id => decide (id < nl.numNets)))
  let flOk := nl.flops.toList.all fun f =>
    decide (f.qId < nl.numNets) &&
      f.dSig.deps.all (fun id => decide (id < nl.numNets)) &&
      f.enConds.all (fun e => e.deps.all (fun id => decide (id < nl.numNets))) &&
      f.rst.deps.all (fun id => decide (id < nl.numNets))
  let drvOk := nl.drivers.all fun d =>
    decide (d.outId < nl.numNets) && d.expr.deps.all (fun id => decide (id < nl.numNets))
  piOk && poOk && flOk && drvOk && checkSourcesWf nl && isTopoDrivers nl.drivers

/-! ## 3. AIG Constructors -/

/-- Bounded AIG AND constructor with constant folding and 32-bit literal capacity check. -/
@[expose] def emitAnd (g : Aig) (lhs rhs : UInt32) : Except String (Aig × UInt32) :=
  if lhs == 0 || rhs == 0 then .ok (g, 0)
  else if lhs == 1 then .ok (g, rhs)
  else if rhs == 1 then .ok (g, lhs)
  else if lhs == rhs then .ok (g, lhs)
  else if lhs == (rhs ^^^ 1) then .ok (g, 0)
  else if 2 * (g.A + 1 + g.nodes.size) < 4294967296 then
    .ok (g.pushNode lhs rhs)
  else
    .error "AIG node capacity exceeded during netlist lowering"

/-- AIG OR constructor built from `emitAnd`. -/
@[expose] def emitOr (g : Aig) (a b : UInt32) : Except String (Aig × UInt32) := do
  let (g1, nand) ← emitAnd g (a ^^^ 1) (b ^^^ 1)
  .ok (g1, nand ^^^ 1)

/-- AIG XOR constructor built from `emitAnd`. -/
@[expose] def emitXor (g : Aig) (a b : UInt32) : Except String (Aig × UInt32) := do
  let (g1, nab) ← emitAnd g a b
  let (g2, nanb) ← emitAnd g1 (a ^^^ 1) (b ^^^ 1)
  emitAnd g2 (nab ^^^ 1) (nanb ^^^ 1)

/-- AIG ITE (`if c then t else f`) constructor built from `emitAnd` and `emitOr`. -/
@[expose] def emitIte (g : Aig) (c t f : UInt32) : Except String (Aig × UInt32) := do
  let (g1, ct) ← emitAnd g c t
  let (g2, ncf) ← emitAnd g1 (c ^^^ 1) f
  emitOr g2 ct ncf

/-! ## 4. Core Netlist-to-AIG Lowering Definitions -/

/-- Primary-input and flip-flop atom valuation matching `Aig` atom indices `1 .. nIn + nReg`. -/
@[expose] def encodeEnv (nl : ElabNetlist) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    Nat → Bool :=
  fun n =>
    if n == 0 then false
    else if h1 : n - 1 < nl.piIds.size then inp ⟨n - 1, h1⟩
    else if h2 : n - 1 - nl.piIds.size < nl.flops.size then
      st ⟨n - 1 - nl.piIds.size, h2⟩
    else false

/-- Initial `NetId → UInt32` AIG literal map assigning PI atoms, flop `Q` atoms, and `0`. -/
@[expose] def initLitMap (nl : ElabNetlist) : Array UInt32 :=
  Array.ofFn (n := nl.numNets) fun id =>
    match (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id.val) with
    | some i => UInt32.ofNat (2 * (i.val + 1))
    | none =>
      match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id.val) with
      | some j => UInt32.ofNat (2 * (nl.piIds.size + j.val + 1))
      | none => 0

/-- Lower a `NetSig` using the current `litMap`. -/
@[expose] def lowerNetSig (litMap : Array UInt32) : NetSig → UInt32
  | .const false => 0
  | .const true => 1
  | .net id => litMap.getD id 0

/-- Lower a `CombNetExpr` into `g`, extending `g` monotonically. -/
@[expose] def lowerCombExpr (g : Aig) (litMap : Array UInt32) :
    CombNetExpr → Except String (Aig × UInt32)
  | .const false => .ok (g, 0)
  | .const true => .ok (g, 1)
  | .net id => .ok (g, litMap.getD id 0)
  | .not e => do
    let (g1, l) ← lowerCombExpr g litMap e
    .ok (g1, l ^^^ 1)
  | .and a b => do
    let (g1, la) ← lowerCombExpr g litMap a
    let (g2, lb) ← lowerCombExpr g1 litMap b
    emitAnd g2 la lb
  | .or a b => do
    let (g1, la) ← lowerCombExpr g litMap a
    let (g2, lb) ← lowerCombExpr g1 litMap b
    emitOr g2 la lb
  | .xor a b => do
    let (g1, la) ← lowerCombExpr g litMap a
    let (g2, lb) ← lowerCombExpr g1 litMap b
    emitXor g2 la lb
  | .ite c t f => do
    let (g1, lc) ← lowerCombExpr g litMap c
    let (g2, lt) ← lowerCombExpr g1 litMap t
    let (g3, lf) ← lowerCombExpr g2 litMap f
    emitIte g3 lc lt lf

/-- Lower a list of combinational drivers into `g`, updating `litMap` in topological order. -/
@[expose] def lowerDrivers (g : Aig) (litMap : Array UInt32) :
    List CombNetDriver → Except String (Aig × Array UInt32)
  | [] => .ok (g, litMap)
  | d :: ds => do
    let (g1, outLit) ← lowerCombExpr g litMap d.expr
    let litMap1 :=
      if h : d.outId < litMap.size then litMap.set d.outId outLit h
      else litMap
    lowerDrivers g1 litMap1 ds

/-- Lower an `ElabEnable` condition `(en == active) || te?` into `g`. -/
@[expose] def lowerEnable (g : Aig) (litMap : Array UInt32) (e : ElabEnable) :
    Except String (Aig × UInt32) := do
  let enLit := lowerNetSig litMap e.enSig
  let mainLit := if e.enActive then enLit else enLit ^^^ 1
  match e.teSig? with
  | none => .ok (g, mainLit)
  | some ts => emitOr g mainLit (lowerNetSig litMap ts)

/-- Conjoin a list of enable conditions into a single AIG literal (`1` if empty). -/
@[expose] def lowerEnableList (g : Aig) (litMap : Array UInt32) :
    List ElabEnable → Except String (Aig × UInt32)
  | [] => .ok (g, 1)
  | e :: es => do
    let (g1, le) ← lowerEnable g litMap e
    let (g2, les) ← lowerEnableList g1 litMap es
    emitAnd g2 le les

/-- Lower an optional active-high/active-low `NetSig` into its active-condition AIG literal. -/
@[expose] def sigActiveLit (lm : Array UInt32) (sig? : Option NetSig) (active : Bool) : UInt32 :=
  match sig? with
  | none => 0
  | some s => if active then lowerNetSig lm s else lowerNetSig lm s ^^^ 1

/-- Conditionally emit an AIG override mux when `kind == target`, else return `fallLit`. -/
@[expose] def emitOptOverride (kind target : ResetKind) (g : Aig)
    (condLit valLit fallLit : UInt32) : Except String (Aig × UInt32) :=
  if kind == target then emitIte g condLit valLit fallLit else .ok (g, fallLit)

/-- Lower one flip-flop lane's next-state function (under active root clock tick). -/
@[expose] def lowerFlopNext (g : Aig) (litMap : Array UInt32) (f : ElabFlop) :
    Except String (Aig × UInt32) := do
  let curLit := litMap.getD f.qId 0
  let dLit := lowerNetSig litMap f.dSig
  let (g1, effEnLit) ← lowerEnableList g litMap f.enConds
  let rstActiveLit : UInt32 := sigActiveLit litMap f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := sigActiveLit litMap f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  let (g2, d1Lit) ← emitOptOverride f.rst.setKind .sync g1 setActiveLit setValLit dLit
  let (g3, syncLit) ← emitOptOverride f.rst.kind .sync g2 rstActiveLit rstValLit d1Lit
  let (g4, clkLit) ← emitIte g3 effEnLit syncLit curLit
  let (g5, afterAsyncSet) ← emitOptOverride f.rst.setKind .async g4 setActiveLit setValLit clkLit
  emitOptOverride f.rst.kind .async g5 rstActiveLit rstValLit afterAsyncSet

/-- Lower a list of flip-flops into an array of next-state AIG literals. -/
@[expose] def lowerFlopsAux (g : Aig) (litMap : Array UInt32) (acc : Array UInt32) :
    List ElabFlop → Except String (Aig × Array UInt32)
  | [] => .ok (g, acc)
  | f :: fs => do
    let (g1, nl) ← lowerFlopNext g litMap f
    lowerFlopsAux g1 litMap (acc.push nl) fs

/-- Lower an entire `ElabNetlist` to a well-formed `Aig`, `nextLits`, and `outLits`. -/
@[expose] def lowerElabToAig (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMap nl
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsAux g1 lm1 #[] nl.flops.toList
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

end

public section

/-- True iff flop `f` is driven by a dynamic (non-constant) root clock net. -/
def ElabFlop.hasDynamicClock (f : ElabFlop) : Bool :=
  f.rootClock.isDynamic

/-- True iff every flop in `nl` is driven by a dynamic (non-constant) root clock net. -/
def checkDynamicClocks (nl : ElabNetlist) : Bool :=
  nl.flops.toList.all ElabFlop.hasDynamicClock

/-- Strict single-clock-domain check: rejects BOTH constant-clocked flops (`.CLK(1'b0)` /
`.CLK(1'b1)`, S5-04) AND multi-clock / mixed-polarity domains. -/
def checkSingleDynamicClockDomain (nl : ElabNetlist) : Bool :=
  match nl.flops.toList with
  | [] => true
  | f0 :: rest =>
    f0.hasDynamicClock &&
    rest.all fun f =>
      f.hasDynamicClock && f.rootClock == f0.rootClock && f.clkPol == f0.clkPol

/-- Hardware-faithful clock-aware flop next-state semantics (closes S5-04):
a flop whose `rootClock` is tied to a constant (`.const b`) never sees a clock edge
(`clkActive && f.rootClock.isDynamic = false`), so clocked `D`/sync-reset updates hold `curQ`
while asynchronous reset/preset overrides still fire immediately. -/
def evalFlopNextClockAware (clkActive : Bool) (env : NetId → Bool) (f : ElabFlop)
    (curQ : Bool) : Bool :=
  evalFlopNext (clkActive && f.rootClock.isDynamic) env f curQ

/-- Direct netlist next-state evaluation respecting constant-tied clocks
(`evalFlopNextClockAware`). -/
def evalNetlistNextClockAware (clkActive : Bool) (nl : ElabNetlist) (inp : Bits nl.piIds.size)
    (st : Bits nl.flops.size) : Bits nl.flops.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun j => evalFlopNextClockAware clkActive env nl.flops[j] (st j)

/-- Lower one flip-flop lane's next-state function respecting constant-tied clocks (S5-04):
if `f.rootClock` is `.const _`, clocked capture and sync resets are permanently disabled
(`effEnLit := 0`) so the flop holds `curLit`, while async preset/reset overrides still fire. -/
def lowerFlopNextClockAware (g : Aig) (litMap : Array UInt32) (f : ElabFlop) :
    Except String (Aig × UInt32) := do
  let curLit := litMap.getD f.qId 0
  let dLit := lowerNetSig litMap f.dSig
  let (g1, effEnLit) ←
    if f.rootClock.isDynamic then lowerEnableList g litMap f.enConds
    else .ok (g, 0)
  let rstActiveLit : UInt32 := sigActiveLit litMap f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := sigActiveLit litMap f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  let (g2, d1Lit) ← emitOptOverride f.rst.setKind .sync g1 setActiveLit setValLit dLit
  let (g3, syncLit) ← emitOptOverride f.rst.kind .sync g2 rstActiveLit rstValLit d1Lit
  let (g4, clkLit) ← emitIte g3 effEnLit syncLit curLit
  let (g5, afterAsyncSet) ← emitOptOverride f.rst.setKind .async g4 setActiveLit setValLit clkLit
  emitOptOverride f.rst.kind .async g5 rstActiveLit rstValLit afterAsyncSet

/-- Lower a list of flip-flops under clock-aware constant-clock semantics. -/
def lowerFlopsClockAwareAux (g : Aig) (litMap : Array UInt32) (acc : Array UInt32) :
    List ElabFlop → Except String (Aig × Array UInt32)
  | [] => .ok (g, acc)
  | f :: fs => do
    let (g1, nl) ← lowerFlopNextClockAware g litMap f
    lowerFlopsClockAwareAux g1 litMap (acc.push nl) fs

/-- Clock-aware AIG lowering (closes S5-04): constant-clocked flops hold state unless
asynchronously reset/preset, while dynamic-clocked flops tick normally. -/
def lowerElabToAigClockAware (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMap nl
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsClockAwareAux g1 lm1 #[] nl.flops.toList
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

/-- Strict single-clock AIG lowering (closes S5-04): rejects any netlist containing a
constant-clocked flop or mismatched `(rootClock, clkPol)` domain before lowering. -/
def lowerElabToAigChecked (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !checkSingleDynamicClockDomain nl then
    .error "constant-clocked or multi-clock-domain flop rejected by single-clock lowering"
  lowerElabToAig nl

end

/-! ## 5. Core Semantics & AIG Lowering Proofs -/

public theorem combNetExpr_eval_congr (e : CombNetExpr) (env1 env2 : NetId → Bool)
    (h : ∀ id ∈ e.deps, env1 id = env2 id) : e.eval env1 = e.eval env2 := by
  induction e with
  | const _ => rfl
  | net id => exact h id (List.mem_singleton.mpr rfl)
  | not e ih =>
    change (!CombNetExpr.eval env1 e) = (!CombNetExpr.eval env2 e)
    exact congrArg Bool.not (ih fun id hid => h id hid)
  | and a b iha ihb =>
    change (CombNetExpr.eval env1 a && CombNetExpr.eval env1 b) =
      (CombNetExpr.eval env2 a && CombNetExpr.eval env2 b)
    rw [iha (fun id hid => h id (List.mem_append.mpr (Or.inl hid))),
        ihb (fun id hid => h id (List.mem_append.mpr (Or.inr hid)))]
  | or a b iha ihb =>
    change (CombNetExpr.eval env1 a || CombNetExpr.eval env1 b) =
      (CombNetExpr.eval env2 a || CombNetExpr.eval env2 b)
    rw [iha (fun id hid => h id (List.mem_append.mpr (Or.inl hid))),
        ihb (fun id hid => h id (List.mem_append.mpr (Or.inr hid)))]
  | xor a b iha ihb =>
    change (CombNetExpr.eval env1 a ^^ CombNetExpr.eval env1 b) =
      (CombNetExpr.eval env2 a ^^ CombNetExpr.eval env2 b)
    rw [iha (fun id hid => h id (List.mem_append.mpr (Or.inl hid))),
        ihb (fun id hid => h id (List.mem_append.mpr (Or.inr hid)))]
  | ite c t f ihc iht ihf =>
    change (if CombNetExpr.eval env1 c then CombNetExpr.eval env1 t else CombNetExpr.eval env1 f) =
      (if CombNetExpr.eval env2 c then CombNetExpr.eval env2 t else CombNetExpr.eval env2 f)
    rw [ihc (fun id hid => h id (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hid))))),
        iht (fun id hid => h id (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hid))))),
        ihf (fun id hid => h id (List.mem_append.mpr (Or.inr hid)))]

public theorem evalDrivers_preserves (env : NetId → Bool) (ds : List CombNetDriver)
    (k : NetId) (hk : !(ds.any (fun d => d.outId == k)) = true) :
    evalDrivers env ds k = env k := by
  induction ds generalizing env with
  | nil => rfl
  | cons d ds ih =>
    have hk' : (d.outId == k) = false ∧ (ds.any (fun d => d.outId == k)) = false := by
      simpa [List.any_cons] using hk
    have hne : k ≠ d.outId := fun heq => by subst heq; simp at hk'
    have hstep : evalDriver env d k = env k := by simp [evalDriver, hne]
    simpa [evalDrivers, List.foldl_cons, hstep] using ih (evalDriver env d) (by simp [hk'.2])

/-- Topologically ordered `evalDrivers` satisfies every gate equation simultaneously. -/
public theorem evalDrivers_fixpoint (env : NetId → Bool) (ds : List CombNetDriver)
    (htopo : isTopoDrivers ds = true) :
    ∀ d ∈ ds, evalDrivers env ds d.outId = d.expr.eval (evalDrivers env ds) := by
  induction ds generalizing env with
  | nil => intro d hd; cases hd
  | cons d0 ds ih =>
    change ((!(ds.any fun d' => d'.outId == d0.outId) &&
      d0.expr.deps.all fun dep => dep != d0.outId && !(ds.any fun d' => d'.outId == dep)) &&
      isTopoDrivers ds) = true at htopo
    rw [Bool.and_eq_true, Bool.and_eq_true] at htopo
    rcases htopo with ⟨⟨hNoDup, hDeps⟩, hTail⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · have hOut : evalDrivers (evalDriver env d) ds d.outId = d.expr.eval env := by
        rw [evalDrivers_preserves (evalDriver env d) ds d.outId hNoDup]; simp [evalDriver]
      have hExpr : d.expr.eval (evalDrivers (evalDriver env d) ds) = d.expr.eval env := by
        apply combNetExpr_eval_congr; intro id hid
        have hDep := List.all_eq_true.mp hDeps id hid
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hDep
        rw [evalDrivers_preserves (evalDriver env d) ds id (by simp [hDep.2])]
        simp [evalDriver, hDep.1]
      dsimp only [evalDrivers, List.foldl_cons] at hOut hExpr ⊢
      rw [hOut, hExpr]
    · exact ih (evalDriver env d0) hTail d hmem

namespace AigLowerDetail

public theorem lit_lt_ext {g g' : Aig} {l : UInt32} (hext : g ≤ g')
    (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (l >>> 1).toNat < g'.A + 1 + g'.nodes.size := by
  have := hext.1; have := hext.2.1; omega

public theorem lsr1_xor_one_lt {g : Aig} {l : UInt32}
    (hl : (l >>> 1).toNat < g.A + 1 + g.nodes.size) :
    ((l ^^^ 1) >>> 1).toNat < g.A + 1 + g.nodes.size := by
  have h : (l ^^^ 1) >>> 1 = l >>> 1 := by
    apply congrArg UInt32.ofBitVec
    apply BitVec.eq_of_toNat_eq
    change ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat
    rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_xor,
      show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by decide : 1 < 32)]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    have hk : (1 : Nat).testBit (k + 1) = false := by
      have hpow : 1 < 2 ^ (k + 1) :=
        Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k + 1))
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]; decide
    rw [Nat.add_comm 1 k, hk, Bool.xor_false]
  simpa [h] using hl

public theorem emitAnd_spec {g g' : Aig} {lhs rhs out : UInt32}
    (hwf : g.Wf)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitAnd g lhs rhs = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ lhs && g.evalLit ρ rhs) := by
  unfold emitAnd at h
  by_cases hc : (lhs == 0 || rhs == 0) = true
  · simp only [hc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hwf, by simp; omega, fun ρ => ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp hc with hl0 | hr0
    · obtain rfl := beq_iff_eq.mp hl0; simp
    · obtain rfl := beq_iff_eq.mp hr0; simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hl1 : (lhs == 1) = true
    · simp only [hl1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp hl1
      exact ⟨Aig.extends_rfl g, hwf, hr, fun _ => by simp⟩
    · simp only [hl1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr1 : (rhs == 1) = true
      · simp only [hr1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp hr1
        exact ⟨Aig.extends_rfl g, hwf, hl, fun _ => by simp⟩
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases heq : (lhs == rhs) = true
        · simp only [heq, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp heq
          exact ⟨Aig.extends_rfl g, hwf, hl, fun _ => by simp⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hinv : (lhs == (rhs ^^^ 1)) = true
          · simp only [hinv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; obtain rfl := beq_iff_eq.mp hinv
            refine ⟨Aig.extends_rfl g, hwf, by simp; omega, fun ρ => ?_⟩
            rw [Aig.evalLit_zero, Aig.evalLit_xor_one]; cases g.evalLit ρ rhs <;> rfl
          · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · next hbound =>
              simp only [Except.ok.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have h2 : (g.pushNode lhs rhs).2.toNat = 2 * (g.A + 1 + g.nodes.size) := by
                simp [Aig.pushNode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hbound]
              have hnode : ((g.pushNode lhs rhs).2 >>> 1).toNat <
                  (g.pushNode lhs rhs).1.A + 1 + (g.pushNode lhs rhs).1.nodes.size := by
                rw [UInt32.toNat_shiftRight, h2, show (1 : UInt32).toNat = 1 from rfl,
                  show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                simp [Aig.pushNode]
              exact ⟨Aig.pushNode_extends g lhs rhs, Aig.pushNode_wf hwf hl hr, hnode,
                fun ρ => Aig.pushNode_evalLit hwf ρ hl hr hbound⟩
            · cases h

public theorem emitOr_spec {g g' : Aig} {a b out : UInt32}
    (hwf : g.Wf)
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitOr g a b = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a || g.evalLit ρ b) := by
  unfold emitOr at h
  cases h1 : emitAnd g (a ^^^ 1) (b ^^^ 1) with
  | error e => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hs1 := emitAnd_spec hwf (lsr1_xor_one_lt ha) (lsr1_xor_one_lt hb) h1
    refine ⟨hs1.1, hs1.2.1, lsr1_xor_one_lt hs1.2.2.1, fun ρ => ?_⟩
    rw [Aig.evalLit_xor_one, hs1.2.2.2 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one]
    cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

public theorem emitXor_spec {g g' : Aig} {a b out : UInt32}
    (hwf : g.Wf)
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitXor g a b = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ a ^^ g.evalLit ρ b) := by
  unfold emitXor at h
  cases h1 : emitAnd g a b with
  | error e => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    have hs1 := emitAnd_spec hwf ha hb h1
    cases h2 : emitAnd p1.1 (a ^^^ 1) (b ^^^ 1) with
    | error e => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hs2 := emitAnd_spec hs1.2.1
        (lsr1_xor_one_lt (lit_lt_ext hs1.1 ha)) (lsr1_xor_one_lt (lit_lt_ext hs1.1 hb)) h2
      have hs3 := emitAnd_spec hs2.2.1
        (lsr1_xor_one_lt (lit_lt_ext hs2.1 hs1.2.2.1)) (lsr1_xor_one_lt hs2.2.2.1) h
      refine ⟨Aig.extends_trans hs1.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1,
        fun ρ => ?_⟩
      rw [hs3.2.2.2 ρ, Aig.evalLit_xor_one, Aig.evalLit_xor_one,
        Aig.evalLit_extend_node hs2.1 hs1.2.2.1, hs1.2.2.2 ρ, hs2.2.2.2 ρ,
        Aig.evalLit_xor_one, Aig.evalLit_xor_one,
        Aig.evalLit_extend_node hs1.1 ha, Aig.evalLit_extend_node hs1.1 hb]
      cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

public theorem emitIte_spec {g g' : Aig} {c t f out : UInt32}
    (hwf : g.Wf)
    (hc : (c >>> 1).toNat < g.A + 1 + g.nodes.size)
    (ht : (t >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hf : (f >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h : emitIte g c t f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      ∀ ρ, g'.evalLit ρ out = (if g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f) := by
  unfold emitIte at h
  cases h1 : emitAnd g c t with
  | error e => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    have hs1 := emitAnd_spec hwf hc ht h1
    cases h2 : emitAnd p1.1 (c ^^^ 1) f with
    | error e => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hs2 := emitAnd_spec hs1.2.1
        (lsr1_xor_one_lt (lit_lt_ext hs1.1 hc)) (lit_lt_ext hs1.1 hf) h2
      have hs3 := emitOr_spec hs2.2.1 (lit_lt_ext hs2.1 hs1.2.2.1) hs2.2.2.1 h
      refine ⟨Aig.extends_trans hs1.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1,
        fun ρ => ?_⟩
      rw [hs3.2.2.2 ρ, Aig.evalLit_extend_node hs2.1 hs1.2.2.1, hs1.2.2.2 ρ, hs2.2.2.2 ρ,
        Aig.evalLit_xor_one, Aig.evalLit_extend_node hs1.1 hc, Aig.evalLit_extend_node hs1.1 hf]
      cases g.evalLit ρ c <;> cases g.evalLit ρ t <;> cases g.evalLit ρ f <;> rfl

@[expose] public def LitMapMatches (g : Aig) (lm : Array UInt32) (numNets : Nat)
    (env : NetId → Bool) (ρ : Nat → Bool) : Prop :=
  g.Wf ∧ lm.size = numNets ∧
    ∀ id : NetId, id < numNets →
      ((lm.getD id 0) >>> 1).toNat < g.A + 1 + g.nodes.size ∧
        g.evalLit ρ (lm.getD id 0) = env id

public theorem evalLit_atom_u32 (g : Aig) (ρ : Nat → Bool) {k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ g.A) (hb : 2 * k < 4294967296) :
    ((UInt32.ofNat (2 * k) >>> 1).toNat = k) ∧
      g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k := by
  have h2k : (UInt32.ofNat (2 * k)).toNat = 2 * k := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hlsr : (UInt32.ofNat (2 * k) >>> 1).toNat = k := by
    rw [UInt32.toNat_shiftRight, h2k, show (1 : UInt32).toNat = 1 from rfl,
      show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  have hand : (UInt32.ofNat (2 * k) &&& 1) = 0 := by
    apply congrArg UInt32.ofBitVec
    apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat (2 * k) &&& 1).toNat = (0 : UInt32).toNat
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl,
      show (0 : UInt32).toNat = 0 from rfl, Nat.and_one_is_mod, h2k]
    omega
  refine ⟨hlsr, ?_⟩
  unfold Aig.evalLit
  rw [hlsr, hand, Aig.evalNode_atom g ρ hk1 hk2]
  simp

public theorem litMap_getD_spec {g : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hm : LitMapMatches g lm numNets env ρ) {id : NetId} (hid : id < numNets) :
    ((lm.getD id 0) >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      g.evalLit ρ (lm.getD id 0) = env id :=
  hm.2.2 id hid

public theorem lowerNetSig_spec {g : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hm : LitMapMatches g lm numNets env ρ) (s : NetSig)
    (hs : ∀ id ∈ s.deps, id < numNets) :
    ((lowerNetSig lm s) >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      g.evalLit ρ (lowerNetSig lm s) = s.eval env := by
  cases s with
  | const b => cases b <;> simp [lowerNetSig, NetSig.eval] <;> omega
  | net id =>
    simpa [lowerNetSig, NetSig.eval] using litMap_getD_spec hm (hs id (by simp [NetSig.deps]))

public theorem litMapMatches_extend {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hext : g ≤ g') (hwf' : g'.Wf) (hm : LitMapMatches g lm numNets env ρ) :
    LitMapMatches g' lm numNets env ρ := by
  refine ⟨hwf', hm.2.1, fun id hid => ?_⟩
  have h1 := hm.2.2 id hid
  exact ⟨lit_lt_ext hext h1.1, by rw [Aig.evalLit_extend_node hext h1.1, h1.2]⟩

private theorem lowerCombBin_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {a b : CombNetExpr} {out : UInt32}
    {opAig : Aig → UInt32 → UInt32 → Except String (Aig × UInt32)}
    {opBool : Bool → Bool → Bool}
    (hm : LitMapMatches g lm numNets env ρ)
    (hop : ∀ {ga gb : Aig} {la lb lout : UInt32},
      ga.Wf → (la >>> 1).toNat < ga.A + 1 + ga.nodes.size →
      (lb >>> 1).toNat < ga.A + 1 + ga.nodes.size →
      opAig ga la lb = .ok (gb, lout) →
      ga ≤ gb ∧ gb.Wf ∧ (lout >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        ∀ r, gb.evalLit r lout = opBool (ga.evalLit r la) (ga.evalLit r lb))
    (ha : ∀ {ga gb : Aig} {outA : UInt32},
      LitMapMatches ga lm numNets env ρ → lowerCombExpr ga lm a = .ok (gb, outA) →
      ga ≤ gb ∧ gb.Wf ∧ (outA >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        gb.evalLit ρ outA = a.eval env)
    (hb : ∀ {ga gb : Aig} {outB : UInt32},
      LitMapMatches ga lm numNets env ρ → lowerCombExpr ga lm b = .ok (gb, outB) →
      ga ≤ gb ∧ gb.Wf ∧ (outB >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        gb.evalLit ρ outB = b.eval env)
    (h : (do
      let (g1, la) ← lowerCombExpr g lm a
      let (g2, lb) ← lowerCombExpr g1 lm b
      opAig g2 la lb) = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = opBool (a.eval env) (b.eval env) := by
  cases h1 : lowerCombExpr g lm a with
  | error err => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    simp only [h1, bind, Except.bind] at h
    have hsa := ha hm h1
    cases h2 : lowerCombExpr p1.1 lm b with
    | error err => simp [h2] at h
    | ok p2 =>
      simp only [h2] at h
      have hsb := hb (litMapMatches_extend hsa.1 hsa.2.1 hm) h2
      have hsc := hop hsb.2.1 (lit_lt_ext hsb.1 hsa.2.2.1) hsb.2.2.1 h
      refine ⟨Aig.extends_trans hsa.1 (Aig.extends_trans hsb.1 hsc.1), hsc.2.1, hsc.2.2.1, ?_⟩
      rw [hsc.2.2.2 ρ, Aig.evalLit_extend_node hsb.1 hsa.2.2.1, hsa.2.2.2, hsb.2.2.2]

private theorem lowerCombExpr_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {e : CombNetExpr} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (he : ∀ id ∈ e.deps, id < numNets)
    (h : lowerCombExpr g lm e = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = e.eval env := by
  induction e generalizing g g' out with
  | const v =>
    cases v
    · change Except.ok (g, (0 : UInt32)) = .ok (g', out) at h
      rcases Except.ok.inj h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      exact ⟨Aig.extends_rfl g, hm.1, by simp; omega,
        by rw [show g.evalLit ρ 0 = false from by simp]; rfl⟩
    · change Except.ok (g, (1 : UInt32)) = .ok (g', out) at h
      rcases Except.ok.inj h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      exact ⟨Aig.extends_rfl g, hm.1, by simp; omega,
        by rw [show g.evalLit ρ 1 = true from by simp]; rfl⟩
  | net id =>
    change Except.ok (g, lm.getD id 0) = .ok (g', out) at h
    rcases Except.ok.inj h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
    have hg := litMap_getD_spec hm (he id (List.mem_singleton.mpr rfl))
    exact ⟨Aig.extends_rfl g, hm.1, hg.1, hg.2⟩
  | not e ih =>
    change Except.bind (lowerCombExpr g lm e) (fun p => .ok (p.1, p.2 ^^^ 1)) = .ok (g', out) at h
    cases h1 : lowerCombExpr g lm e with
    | error err => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [Except.bind] at h
      rcases Except.ok.inj h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      have hs := ih hm he h1
      refine ⟨hs.1, hs.2.1, lsr1_xor_one_lt hs.2.2.1, ?_⟩
      rw [Aig.evalLit_xor_one, hs.2.2.2]; rfl
  | and a b iha ihb =>
    exact lowerCombBin_spec hm (fun hw ha hb => emitAnd_spec hw ha hb)
      (fun hm' => iha hm' (fun id hid => he id (List.mem_append.mpr (Or.inl hid))))
      (fun hm' => ihb hm' (fun id hid => he id (List.mem_append.mpr (Or.inr hid)))) h
  | or a b iha ihb =>
    exact lowerCombBin_spec hm (fun hw ha hb => emitOr_spec hw ha hb)
      (fun hm' => iha hm' (fun id hid => he id (List.mem_append.mpr (Or.inl hid))))
      (fun hm' => ihb hm' (fun id hid => he id (List.mem_append.mpr (Or.inr hid)))) h
  | xor a b iha ihb =>
    exact lowerCombBin_spec hm (fun hw ha hb => emitXor_spec hw ha hb)
      (fun hm' => iha hm' (fun id hid => he id (List.mem_append.mpr (Or.inl hid))))
      (fun hm' => ihb hm' (fun id hid => he id (List.mem_append.mpr (Or.inr hid)))) h
  | ite c t f ihc iht ihf =>
    change Except.bind (lowerCombExpr g lm c) (fun p1 =>
      Except.bind (lowerCombExpr p1.1 lm t) (fun p2 =>
        Except.bind (lowerCombExpr p2.1 lm f) (fun p3 =>
          emitIte p3.1 p1.2 p2.2 p3.2))) = .ok (g', out) at h
    cases h1 : lowerCombExpr g lm c with
    | error err => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [Except.bind] at h
      have hsc := ihc hm
        (fun id hid => he id (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hid))))) h1
      have hm1 := litMapMatches_extend hsc.1 hsc.2.1 hm
      cases h2 : lowerCombExpr p1.1 lm t with
      | error err => rw [h2] at h; cases h
      | ok p2 =>
        rw [h2] at h; dsimp only [Except.bind] at h
        have hst := iht hm1
          (fun id hid => he id (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hid))))) h2
        cases h3 : lowerCombExpr p2.1 lm f with
        | error err => rw [h3] at h; cases h
        | ok p3 =>
          rw [h3] at h; dsimp only [Except.bind] at h
          have hsf := ihf (litMapMatches_extend hst.1 hst.2.1 hm1)
            (fun id hid => he id (List.mem_append.mpr (Or.inr hid))) h3
          have hExt23 : p1.1 ≤ p3.1 := Aig.extends_trans hst.1 hsf.1
          have hsi := emitIte_spec hsf.2.1
            (lit_lt_ext hExt23 hsc.2.2.1) (lit_lt_ext hsf.1 hst.2.2.1) hsf.2.2.1 h
          refine ⟨Aig.extends_trans hsc.1 (Aig.extends_trans hExt23 hsi.1),
            hsi.2.1, hsi.2.2.1, ?_⟩
          rw [hsi.2.2.2 ρ, Aig.evalLit_extend_node hExt23 hsc.2.2.1,
            Aig.evalLit_extend_node hsf.1 hst.2.2.1, hsc.2.2.2, hst.2.2.2, hsf.2.2.2]
          rfl

public theorem lowerDrivers_spec {g g' : Aig} {lm lm' : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {ds : List CombNetDriver}
    (hm : LitMapMatches g lm numNets env ρ)
    (hbounds : ∀ d ∈ ds, d.outId < numNets ∧ ∀ id ∈ d.expr.deps, id < numNets)
    (h : lowerDrivers g lm ds = .ok (g', lm')) :
    g ≤ g' ∧ LitMapMatches g' lm' numNets (evalDrivers env ds) ρ := by
  induction ds generalizing g lm env with
  | nil =>
    rcases Except.ok.inj h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm⟩
  | cons d ds ih =>
    change Except.bind (lowerCombExpr g lm d.expr) (fun p1 =>
      lowerDrivers p1.1 (if hOut : d.outId < lm.size then lm.set d.outId p1.2 hOut else lm) ds) =
      .ok (g', lm') at h
    cases h1 : lowerCombExpr g lm d.expr with
    | error err => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [Except.bind] at h
      have hdB := hbounds d List.mem_cons_self
      have hce := lowerCombExpr_spec hm hdB.2 h1
      have hOutLm : d.outId < lm.size := by rw [hm.2.1]; exact hdB.1
      simp only [hOutLm, ↓reduceDIte] at h
      have hm1 : LitMapMatches p1.1 (lm.set d.outId p1.2 hOutLm) numNets
          (evalDriver env d) ρ := by
        refine ⟨hce.2.1, by simp [hm.2.1], fun id hid => ?_⟩
        have hidSet : id < (lm.set d.outId p1.2 hOutLm).size := by simp [hm.2.1, hid]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidSet,
          Option.getD_some]
        by_cases heq : id = d.outId
        · subst heq
          simp only [Array.getElem_set_self, evalDriver, beq_self_eq_true, ↓reduceIte]
          exact ⟨hce.2.2.1, hce.2.2.2⟩
        · simp only [evalDriver, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
          have hidLm : id < lm.size := by rw [hm.2.1]; exact hid
          rw [Array.getElem_set_ne hOutLm hidLm (Ne.symm heq)]
          have hOld := hm.2.2 id hid
          have hGetD : lm[id] = lm.getD id 0 := by
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidLm]
          rw [hGetD]
          exact ⟨lit_lt_ext hce.1 hOld.1,
            by rw [Aig.evalLit_extend_node hce.1 hOld.1, hOld.2]⟩
      have htail := ih hm1 (fun d' hd' => hbounds d' (List.mem_cons_of_mem d hd')) h
      exact ⟨Aig.extends_trans hce.1 htail.1, htail.2⟩

private theorem lowerEnable_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {e : ElabEnable} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (he : ∀ id ∈ e.deps, id < numNets)
    (h : lowerEnable g lm e = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = e.eval env := by
  unfold lowerEnable at h
  have hsMain := lowerNetSig_spec hm e.enSig
    (fun id hid => he id (by simp [ElabEnable.deps, hid]))
  have hMainNode : ((if e.enActive then lowerNetSig lm e.enSig else lowerNetSig lm e.enSig ^^^ 1)
      >>> 1).toNat < g.A + 1 + g.nodes.size := by
    cases e.enActive
    · exact lsr1_xor_one_lt hsMain.1
    · exact hsMain.1
  have hMainVal : g.evalLit ρ (if e.enActive then lowerNetSig lm e.enSig
      else lowerNetSig lm e.enSig ^^^ 1) = (e.enSig.eval env == e.enActive) := by
    cases e.enActive <;> simp [Aig.evalLit_xor_one, hsMain.2]
  cases hte : e.teSig? with
  | none =>
    simp [hte] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm.1, hMainNode, by simpa [ElabEnable.eval, hte] using hMainVal⟩
  | some ts =>
    simp [hte] at h
    have hsTe := lowerNetSig_spec hm ts
      (fun id hid => he id (by simp [ElabEnable.deps, hte, hid]))
    have hsOr := emitOr_spec hm.1 hMainNode hsTe.1 h
    refine ⟨hsOr.1, hsOr.2.1, hsOr.2.2.1, ?_⟩
    rw [hsOr.2.2.2 ρ, hMainVal, hsTe.2]; simp [ElabEnable.eval, hte]

public theorem lowerEnableList_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {es : List ElabEnable} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hes : ∀ e ∈ es, ∀ id ∈ e.deps, id < numNets)
    (h : lowerEnableList g lm es = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = es.all (ElabEnable.eval env) := by
  induction es generalizing g g' out with
  | nil =>
    rcases Except.ok.inj h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm.1, by simp; omega,
      by rw [show g.evalLit ρ 1 = true from by simp]; rfl⟩
  | cons e es ih =>
    change Except.bind (lowerEnable g lm e) (fun p1 =>
      Except.bind (lowerEnableList p1.1 lm es) (fun p2 => emitAnd p2.1 p1.2 p2.2)) =
      .ok (g', out) at h
    cases h1 : lowerEnable g lm e with
    | error err => rw [h1] at h; cases h
    | ok p1 =>
      rw [h1] at h; dsimp only [Except.bind] at h
      have hs1 := lowerEnable_spec hm (hes e List.mem_cons_self) h1
      cases h2 : lowerEnableList p1.1 lm es with
      | error err => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h
        have hs2 := ih (litMapMatches_extend hs1.1 hs1.2.1 hm)
          (fun e' he' => hes e' (List.mem_cons_of_mem e he')) h2
        have hs3 := emitAnd_spec hs2.2.1 (lit_lt_ext hs2.1 hs1.2.2.1) hs2.2.2.1 h
        refine ⟨Aig.extends_trans hs1.1 (Aig.extends_trans hs2.1 hs3.1), hs3.2.1, hs3.2.2.1, ?_⟩
        rw [hs3.2.2.2 ρ, Aig.evalLit_extend_node hs2.1 hs1.2.2.1, hs1.2.2.2, hs2.2.2.2]; simp

public theorem lowerOptOverride_spec {g g' : Aig} {ρ : Nat → Bool}
    {target kind : ResetKind} {condLit valLit fallLit out : UInt32}
    {condVal valBool fallVal : Bool}
    (hwf : g.Wf)
    (hC : (condLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hV : (valLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hF : (fallLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hCval : g.evalLit ρ condLit = condVal)
    (hVval : g.evalLit ρ valLit = valBool)
    (hFval : g.evalLit ρ fallLit = fallVal)
    (h : emitOptOverride kind target g condLit valLit fallLit = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out =
        (if kind == target then (if condVal then valBool else fallVal) else fallVal) := by
  unfold emitOptOverride at h
  by_cases hk : (kind == target) = true
  · simp only [hk, ↓reduceIte] at h ⊢
    have hs := emitIte_spec hwf hC hV hF h
    exact ⟨hs.1, hs.2.1, hs.2.2.1, by rw [hs.2.2.2 ρ, hCval, hVval, hFval]⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hwf, hF, hFval⟩

@[expose] public def evalOptActive (env : NetId → Bool) (sig? : Option NetSig)
    (active : Bool) : Bool :=
  match sig? with
  | none => false
  | some s => s.eval env == active

public theorem lowerSigActive_spec {g : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool}
    (hm : LitMapMatches g lm numNets env ρ) (sig? : Option NetSig) (active : Bool)
    (hdeps : ∀ id ∈ (match sig? with | none => [] | some s => s.deps), id < numNets) :
    (sigActiveLit lm sig? active >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      g.evalLit ρ (sigActiveLit lm sig? active) = evalOptActive env sig? active := by
  cases sig? with
  | none => exact ⟨by simp [sigActiveLit]; omega, by simp [sigActiveLit, evalOptActive]⟩
  | some s =>
    have hs := lowerNetSig_spec hm s hdeps
    cases active with
    | false =>
      exact ⟨lsr1_xor_one_lt hs.1, by simp [sigActiveLit, evalOptActive, Aig.evalLit_xor_one, hs.2]⟩
    | true =>
      exact ⟨hs.1, by simp [sigActiveLit, evalOptActive, hs.2]⟩

public theorem lowerFlopTail_spec {g0 g1 g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {enLit out : UInt32} {clkActive curQ : Bool}
    {f : ElabFlop}
    (hm0 : LitMapMatches g0 lm numNets env ρ) (h01 : g0 ≤ g1) (hwf1 : g1.Wf)
    (hEnLt : (enLit >>> 1).toNat < g1.A + 1 + g1.nodes.size)
    (hEnVal : g1.evalLit ρ enLit = (clkActive && f.enConds.all (ElabEnable.eval env)))
    (hcur : f.qId < numNets) (hqEq : env f.qId = curQ)
    (hd : ∀ id ∈ f.dSig.deps, id < numNets) (hrst : ∀ id ∈ f.rst.deps, id < numNets)
    (h : (do
      let rstActiveLit : UInt32 := sigActiveLit lm f.rst.sig? f.rst.active
      let setActiveLit : UInt32 := sigActiveLit lm f.rst.setSig? f.rst.setActive
      let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
      let setValLit : UInt32 := if f.rst.setVal then 1 else 0
      let (g2, d1Lit) ← emitOptOverride f.rst.setKind .sync g1 setActiveLit setValLit
        (lowerNetSig lm f.dSig)
      let (g3, syncLit) ← emitOptOverride f.rst.kind .sync g2 rstActiveLit rstValLit d1Lit
      let (g4, clkLitOut) ← emitIte g3 enLit syncLit (lm.getD f.qId 0)
      let (g5, afterAsyncSet) ← emitOptOverride f.rst.setKind .async g4 setActiveLit setValLit
        clkLitOut
      emitOptOverride f.rst.kind .async g5 rstActiveLit rstValLit afterAsyncSet) = .ok (g', out)) :
    g1 ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = evalFlopNext clkActive env f curQ := by
  have hsQ := litMap_getD_spec hm0 hcur
  have hsD := lowerNetSig_spec hm0 f.dSig hd
  have hsR0 := lowerSigActive_spec hm0 f.rst.sig? f.rst.active
    (fun id hid => hrst id (by simp [ElabReset.deps, hid]))
  have hsS0 := lowerSigActive_spec hm0 f.rst.setSig? f.rst.setActive
    (fun id hid => hrst id (by simp [ElabReset.deps, hid]))
  let rLit := sigActiveLit lm f.rst.sig? f.rst.active
  let sLit := sigActiveLit lm f.rst.setSig? f.rst.setActive
  let rvLit : UInt32 := if f.rst.resetVal then 1 else 0
  let svLit : UInt32 := if f.rst.setVal then 1 else 0
  have hQ1 := lit_lt_ext h01 hsQ.1; have hD1 := lit_lt_ext h01 hsD.1
  have hR1 := lit_lt_ext h01 hsR0.1; have hS1 := lit_lt_ext h01 hsS0.1
  have hRV1 : (rvLit >>> 1).toNat < g1.A + 1 + g1.nodes.size := by
    cases hrv : f.rst.resetVal <;> simp [rvLit, hrv] <;> omega
  have hSV1 : (svLit >>> 1).toNat < g1.A + 1 + g1.nodes.size := by
    cases hsv : f.rst.setVal <;> simp [svLit, hsv] <;> omega
  have hQval1 : g1.evalLit ρ (lm.getD f.qId 0) = curQ := by
    rw [Aig.evalLit_extend_node h01 hsQ.1, hsQ.2, hqEq]
  have hDval1 : g1.evalLit ρ (lowerNetSig lm f.dSig) = f.dSig.eval env := by
    rw [Aig.evalLit_extend_node h01 hsD.1, hsD.2]
  have hRval1 : g1.evalLit ρ rLit = evalOptActive env f.rst.sig? f.rst.active := by
    dsimp only [rLit]; rw [Aig.evalLit_extend_node h01 hsR0.1]; exact hsR0.2
  have hSval1 : g1.evalLit ρ sLit = evalOptActive env f.rst.setSig? f.rst.setActive := by
    dsimp only [sLit]; rw [Aig.evalLit_extend_node h01 hsS0.1]; exact hsS0.2
  have hRVval1 : g1.evalLit ρ rvLit = f.rst.resetVal := by
    cases hrv : f.rst.resetVal <;> simp [rvLit, hrv]
  have hSVval1 : g1.evalLit ρ svLit = f.rst.setVal := by
    cases hsv : f.rst.setVal <;> simp [svLit, hsv]
  cases h2 : emitOptOverride f.rst.setKind .sync g1 sLit svLit (lowerNetSig lm f.dSig) with
  | error err => simp [sLit, svLit, h2, bind, Except.bind] at h
  | ok p2 =>
    simp only [sLit, svLit, h2, bind, Except.bind] at h
    have hs2 := lowerOptOverride_spec hwf1 hS1 hSV1 hD1 hSval1 hSVval1 hDval1 h2
    cases h3 : emitOptOverride f.rst.kind .sync p2.1 rLit rvLit p2.2 with
    | error err => simp [rLit, rvLit, h3] at h
    | ok p3 =>
      simp only [rLit, rvLit, h3] at h
      have hs3 := lowerOptOverride_spec hs2.2.1 (lit_lt_ext hs2.1 hR1) (lit_lt_ext hs2.1 hRV1)
        hs2.2.2.1 ((Aig.evalLit_extend_node hs2.1 hR1).trans hRval1)
        ((Aig.evalLit_extend_node hs2.1 hRV1).trans hRVval1) hs2.2.2.2 h3
      have h13 := Aig.extends_trans hs2.1 hs3.1
      cases h4 : emitIte p3.1 enLit p3.2 (lm.getD f.qId 0) with
      | error err => rw [h4] at h; cases h
      | ok p4 =>
        rw [h4] at h; dsimp only at h
        have hs4 := emitIte_spec hs3.2.1 (lit_lt_ext h13 hEnLt) hs3.2.2.1 (lit_lt_ext h13 hQ1) h4
        have h14 := Aig.extends_trans h13 hs4.1
        have hClkVal4 : p4.1.evalLit ρ p4.2 =
            (if clkActive && f.enConds.all (ElabEnable.eval env) then
              p3.1.evalLit ρ p3.2 else curQ) := by
          rw [hs4.2.2.2 ρ, Aig.evalLit_extend_node h13 hEnLt, hEnVal,
            Aig.evalLit_extend_node h13 hQ1, hQval1]
        cases h5 : emitOptOverride f.rst.setKind .async p4.1 sLit svLit p4.2 with
        | error err => simp [sLit, svLit, h5] at h
        | ok p5 =>
          simp only [sLit, svLit, h5] at h
          have hs5 := lowerOptOverride_spec hs4.2.1 (lit_lt_ext h14 hS1) (lit_lt_ext h14 hSV1)
            hs4.2.2.1 ((Aig.evalLit_extend_node h14 hS1).trans hSval1)
            ((Aig.evalLit_extend_node h14 hSV1).trans hSVval1) hClkVal4 h5
          have h15 := Aig.extends_trans h14 hs5.1
          have hs6 := lowerOptOverride_spec hs5.2.1 (lit_lt_ext h15 hR1) (lit_lt_ext h15 hRV1)
            hs5.2.2.1 ((Aig.evalLit_extend_node h15 hR1).trans hRval1)
            ((Aig.evalLit_extend_node h15 hRV1).trans hRVval1) hs5.2.2.2
            (by simpa [rLit, rvLit] using h)
          refine ⟨Aig.extends_trans h15 hs6.1, hs6.2.1, hs6.2.2.1, ?_⟩
          rw [hs6.2.2.2, hs3.2.2.2]
          dsimp only [evalFlopNext, evalOptActive]
          cases f.rst.kind <;> cases f.rst.setKind <;>
            cases f.rst.sig? <;> cases f.rst.setSig? <;> simp

public theorem getD_push_lt (acc : Array UInt32) (v : UInt32) {k : Nat} (hk : k < acc.size) :
    (acc.push v).getD k 0 = acc.getD k 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem_push_lt hk, hk, Nat.lt_succ_of_lt hk]

public theorem getD_push_eq (acc : Array UInt32) (v : UInt32) :
    (acc.push v).getD acc.size 0 = v := by
  simp [Array.getD_eq_getD_getElem?]

public theorem lowerFlopsFold_spec {Inv : Aig → Prop} {ρ : Nat → Bool}
    (step : Aig → ElabFlop → Except String (Aig × UInt32))
    (go : Aig → Array UInt32 → List ElabFlop → Except String (Aig × Array UInt32))
    (sem : ElabFlop → Bool)
    (hgo_nil : ∀ ga acc, go ga acc [] = .ok (ga, acc))
    (hgo_cons : ∀ ga acc f fs, go ga acc (f :: fs) =
      (do let (gb, l) ← step ga f; go gb (acc.push l) fs))
    (hInvExt : ∀ {ga gb}, Inv ga → ga ≤ gb → gb.Wf → Inv gb)
    {g g' : Aig} {acc acc' : Array UInt32} {fs : List ElabFlop}
    (hInv : Inv g) (hwf : g.Wf)
    (hacc : ∀ k : Nat, k < acc.size → ((acc.getD k 0) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hStep : ∀ {ga gb : Aig} {f : ElabFlop} {out : UInt32},
      Inv ga → ga.Wf → f ∈ fs → step ga f = .ok (gb, out) →
      ga ≤ gb ∧ gb.Wf ∧ (out >>> 1).toNat < gb.A + 1 + gb.nodes.size ∧
        gb.evalLit ρ out = sem f)
    (h : go g acc fs = .ok (g', acc')) :
    g ≤ g' ∧ g'.Wf ∧ acc'.size = acc.size + fs.length ∧
      (∀ k : Nat, k < acc.size →
        acc'.getD k 0 = acc.getD k 0 ∧
        g'.evalLit ρ (acc.getD k 0) = g.evalLit ρ (acc.getD k 0)) ∧
      (∀ (k : Nat) (hk : k < fs.length),
        ((acc'.getD (acc.size + k) 0) >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
        g'.evalLit ρ (acc'.getD (acc.size + k) 0) = sem fs[k]) := by
  induction fs generalizing g acc with
  | nil =>
    rw [hgo_nil] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl _, hwf, by simp, fun _ _ => ⟨rfl, rfl⟩, fun _ hk => by simp at hk⟩
  | cons f fs ih =>
    rw [hgo_cons] at h
    cases h1 : step g f with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      simp only [h1, bind, Except.bind] at h
      have hs1 := hStep hInv hwf List.mem_cons_self h1
      have hacc1 : ∀ k : Nat, k < (acc.push p1.2).size →
          (((acc.push p1.2).getD k 0) >>> 1).toNat < p1.1.A + 1 + p1.1.nodes.size := by
        intro k hk; simp only [Array.size_push] at hk
        by_cases hlt : k < acc.size
        · rw [getD_push_lt acc p1.2 hlt]; exact lit_lt_ext hs1.1 (hacc k hlt)
        · obtain rfl : k = acc.size := by omega
          rw [getD_push_eq]; exact hs1.2.2.1
      have htail := ih (hInvExt hInv hs1.1 hs1.2.1) hs1.2.1 hacc1
        (fun hi hw hf' => hStep hi hw (List.mem_cons_of_mem f hf')) h
      refine ⟨Aig.extends_trans hs1.1 htail.1, htail.2.1, by simp [htail.2.2.1]; omega, ?_, ?_⟩
      · intro k hk
        have ht := htail.2.2.2.1 k (by simp; omega)
        rw [getD_push_lt acc p1.2 hk] at ht
        exact ⟨ht.1, Aig.evalLit_extend_node (Aig.extends_trans hs1.1 htail.1) (hacc k hk)⟩
      · intro k hk
        cases k with
        | zero =>
          have ht := htail.2.2.2.1 acc.size (by simp)
          rw [getD_push_eq] at ht
          refine ⟨by simpa [ht.1] using lit_lt_ext htail.1 hs1.2.2.1, ?_⟩
          rw [Nat.add_zero, ht.1, Aig.evalLit_extend_node htail.1 hs1.2.2.1, hs1.2.2.2]; rfl
        | succ k' =>
          have ht := htail.2.2.2.2 k' (by simpa using hk)
          rwa [show (acc.push p1.2).size + k' = acc.size + (k' + 1) by simp; omega] at ht

end AigLowerDetail

open AigLowerDetail

private theorem initLitMap_matches (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (hb : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) :
    let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
    LitMapMatches g0 (initLitMap nl) nl.numNets (initEnv nl inp st) (encodeEnv nl inp st) := by
  intro g0
  refine ⟨fun i hi => by simp [g0] at hi, by simp [initLitMap], fun id hid => ?_⟩
  dsimp only [initLitMap, initEnv]
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_getElem (by simp; exact hid)]
  simp only [Option.getD_some, Array.getElem_ofFn]
  cases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | some i =>
    have hbd : 2 * (i.val + 1) < 4294967296 := by have := i.isLt; omega
    have ha := evalLit_atom_u32 g0 (encodeEnv nl inp st) (k := i.val + 1)
      (by omega) (by simp [g0]; omega) hbd
    refine ⟨by rw [ha.1]; simp [g0]; omega, ?_⟩
    rw [ha.2]
    change (if (i.val + 1 == 0) = true then false
      else if h1 : i.val + 1 - 1 < nl.piIds.size then inp ⟨i.val + 1 - 1, h1⟩
      else _) = inp i
    have hne0 : (i.val + 1 == 0) = false := rfl
    have h1 : i.val + 1 - 1 < nl.piIds.size := by omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
    exact congrArg inp (Fin.ext (by simp))
  | none =>
    cases hfl : (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | some j =>
      have hbd : 2 * (nl.piIds.size + j.val + 1) < 4294967296 := by have := j.isLt; omega
      have ha := evalLit_atom_u32 g0 (encodeEnv nl inp st) (k := nl.piIds.size + j.val + 1)
        (by omega) (by simp [g0]; omega) hbd
      have hnot : ¬ (nl.piIds.size + j.val < nl.piIds.size) := by omega
      refine ⟨by rw [ha.1]; simp [g0], ?_⟩
      rw [ha.2]
      change (if (nl.piIds.size + j.val + 1 == 0) = true then false
        else if h1 : nl.piIds.size + j.val + 1 - 1 < nl.piIds.size then
          inp ⟨nl.piIds.size + j.val + 1 - 1, h1⟩
        else if h2 : nl.piIds.size + j.val + 1 - 1 - nl.piIds.size < nl.flops.size then
          st ⟨nl.piIds.size + j.val + 1 - 1 - nl.piIds.size, h2⟩
        else false) = st j
      have hne0 : (nl.piIds.size + j.val + 1 == 0) = false := rfl
      have hnot1 : ¬ (nl.piIds.size + j.val + 1 - 1 < nl.piIds.size) := by omega
      have hsubLt : nl.piIds.size + j.val + 1 - 1 - nl.piIds.size < nl.flops.size := by omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, hnot1, hsubLt, ↓reduceDIte]
      exact congrArg st (Fin.ext (by simp))
    | none => simp [g0]

private theorem lowerFlopNext_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {f : ElabFlop} {curQ : Bool} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hcur : f.qId < numNets) (hqEq : env f.qId = curQ)
    (hd : ∀ id ∈ f.dSig.deps, id < numNets)
    (hen : ∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets)
    (hrst : ∀ id ∈ f.rst.deps, id < numNets)
    (h : lowerFlopNext g lm f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = evalFlopNext true env f curQ := by
  unfold lowerFlopNext at h
  cases hEn : lowerEnableList g lm f.enConds with
  | error err => simp [hEn, bind, Except.bind] at h
  | ok p1 =>
    simp only [hEn, bind, Except.bind] at h
    have hsEn := lowerEnableList_spec hm hen hEn
    have hsT := lowerFlopTail_spec (clkActive := true) hm hsEn.1 hsEn.2.1 hsEn.2.2.1
      (by simpa using hsEn.2.2.2) hcur hqEq hd hrst h
    exact ⟨Aig.extends_trans hsEn.1 hsT.1, hsT.2.1, hsT.2.2.1, hsT.2.2.2⟩

private theorem lowerFlopsAux_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {acc acc' : Array UInt32} {fs : List ElabFlop}
    (hm : LitMapMatches g lm numNets env ρ)
    (hacc : ∀ (k : Nat), k < acc.size →
      ((acc.getD k 0) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hfs : ∀ f ∈ fs,
      f.qId < numNets ∧
      (∀ id ∈ f.dSig.deps, id < numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets) ∧
      (∀ id ∈ f.rst.deps, id < numNets))
    (h : lowerFlopsAux g lm acc fs = .ok (g', acc')) :
    g ≤ g' ∧ g'.Wf ∧ acc'.size = acc.size + fs.length ∧
      (∀ k : Nat, k < acc.size →
        acc'.getD k 0 = acc.getD k 0 ∧
        g'.evalLit ρ (acc.getD k 0) = g.evalLit ρ (acc.getD k 0)) ∧
      (∀ (k : Nat) (hk : k < fs.length),
        ((acc'.getD (acc.size + k) 0) >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
        g'.evalLit ρ (acc'.getD (acc.size + k) 0) =
          evalFlopNext true env fs[k] (env fs[k].qId)) :=
  lowerFlopsFold_spec (Inv := fun ga => LitMapMatches ga lm numNets env ρ) (ρ := ρ)
    (fun ga f => lowerFlopNext ga lm f) (fun ga acc l => lowerFlopsAux ga lm acc l)
    (fun f => evalFlopNext true env f (env f.qId))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun hm' hext hwf' => litMapMatches_extend hext hwf' hm') hm hm.1 hacc
    (fun hm' _ hf hstep =>
      let hb := hfs _ hf
      lowerFlopNext_spec hm' hb.1 rfl hb.2.1 hb.2.2.1 hb.2.2.2 hstep) h

public section

theorem checkElabWf_parts {nl : ElabNetlist} (h : checkElabWf nl = true) :
    (∀ id ∈ nl.piIds.toList, id < nl.numNets) ∧
    (∀ s ∈ nl.poSigs.toList, ∀ id ∈ s.deps, id < nl.numNets) ∧
    (∀ f ∈ nl.flops.toList,
      f.qId < nl.numNets ∧
      (∀ id ∈ f.dSig.deps, id < nl.numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < nl.numNets) ∧
      (∀ id ∈ f.rst.deps, id < nl.numNets)) ∧
    (∀ d ∈ nl.drivers, d.outId < nl.numNets ∧ ∀ id ∈ d.expr.deps, id < nl.numNets) ∧
    checkSourcesWf nl = true ∧
    isTopoDrivers nl.drivers = true := by
  unfold checkElabWf at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hpi, hpo⟩, hfl⟩, hdrv⟩, hsrc⟩, htopo⟩
  refine ⟨fun id hid => of_decide_eq_true (List.all_eq_true.mp hpi id hid),
    fun s hs id hid =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hpo s hs) id hid),
    ?_, ?_, hsrc, htopo⟩
  · intro f hf
    have hf' := List.all_eq_true.mp hfl f hf; simp only [Bool.and_eq_true] at hf'
    exact ⟨of_decide_eq_true hf'.1.1.1,
      fun id hid => of_decide_eq_true (List.all_eq_true.mp hf'.1.1.2 id hid),
      fun e he id hid => of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hf'.1.2 e he) id hid),
      fun id hid => of_decide_eq_true (List.all_eq_true.mp hf'.2 id hid)⟩
  · intro d hd
    have hd' := List.all_eq_true.mp hdrv d hd; simp only [Bool.and_eq_true] at hd'
    exact ⟨of_decide_eq_true hd'.1,
      fun id hid => of_decide_eq_true (List.all_eq_true.mp hd'.2 id hid)⟩

theorem initEnv_flop_qId {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) (j : Fin nl.flops.size) :
    evalDrivers (initEnv nl inp st) nl.drivers nl.flops[j].qId = st j := by
  unfold checkSourcesWf at hsrc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrc
  rcases hsrc with ⟨⟨⟨_, hqNodup⟩, hdisj⟩, hdrvDisj⟩
  have hqMem : nl.flops[j].qId ∈ nl.flops.toList.map (·.qId) :=
    List.mem_map.mpr ⟨nl.flops[j], Array.getElem_mem_toList j.isLt, rfl⟩
  have hNotDrv : !(nl.drivers.any (fun d => d.outId == nl.flops[j].qId)) = true := by
    rw [Bool.not_eq_true']
    simp only [decide_eq_false_iff_not, List.any_eq_true, not_exists, not_and]
    intro d hd heq
    have hd' := List.all_eq_true.mp hdrvDisj d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd'
    have hcont : (nl.flops.toList.map (·.qId)).contains d.outId = true :=
      List.contains_iff_mem.mpr (beq_iff_eq.mp heq ▸ hqMem)
    rw [hd'.2] at hcont; cases hcont
  rw [evalDrivers_preserves (initEnv nl inp st) nl.drivers nl.flops[j].qId hNotDrv]
  dsimp only [initEnv]
  have hNoPi : (List.finRange nl.piIds.size).find?
      (fun i => nl.piIds[i] == nl.flops[j].qId) = none := by
    apply List.find?_eq_none.mpr; intro i _ heq
    have hnd := List.all_eq_true.mp hdisj nl.piIds[i] (Array.getElem_mem_toList i.isLt)
    have hcont : (nl.flops.toList.map (·.qId)).contains nl.piIds[i] = true :=
      List.contains_iff_mem.mpr ((beq_iff_eq.mp heq).symm ▸ hqMem)
    rw [hcont] at hnd; cases hnd
  rw [hNoPi]
  cases hFind : (List.finRange nl.flops.size).find?
      (fun j' => nl.flops[j'].qId == nl.flops[j].qId) with
  | none =>
    have hFalse := List.find?_eq_none.mp hFind j (List.mem_finRange j); simp at hFalse
  | some j' =>
    have hqEq : nl.flops[j'].qId = nl.flops[j].qId :=
      beq_iff_eq.mp (by simpa using List.find?_some hFind)
    have hList : (nl.flops.toList.map (·.qId))[j'.val]'(by simp) =
        (nl.flops.toList.map (·.qId))[j.val]'(by simp) := by simpa using hqEq
    have : j' = j := by
      have hPair := List.pairwise_iff_getElem.mp hqNodup
      rcases Nat.lt_trichotomy j'.val j.val with hlt | heq | hgt
      · exact False.elim (hPair j'.val j.val (by simp) (by simp) hlt hList)
      · exact Fin.ext heq
      · exact False.elim (hPair j.val j'.val (by simp) (by simp) hgt hList.symm)
    subst this
    rfl

private theorem lowerElabToAig_decomp {nl : ElabNetlist}
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAig nl = .ok (aig, nextLits, outLits)) :
    ∃ (_ : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296)
      (p1 : Aig × Array UInt32) (p2 : Aig × Array UInt32),
      lowerDrivers { A := nl.piIds.size + nl.flops.size, nodes := #[] }
        (initLitMap nl) nl.drivers = .ok p1 ∧
      lowerFlopsAux p1.1 p1.2 #[] nl.flops.toList = .ok p2 ∧
      aig = p2.1 ∧ nextLits = p2.2 ∧ outLits = nl.poSigs.map (lowerNetSig p1.2) := by
  unfold lowerElabToAig at h
  split at h
  · simp [bind, Except.bind] at h
  · next hnot =>
    have hcap : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296 := by simpa using hnot
    simp only [bind, Except.bind] at h
    cases hdrv : lowerDrivers { A := nl.piIds.size + nl.flops.size, nodes := #[] }
        (initLitMap nl) nl.drivers with
    | error e => simp [hdrv] at h
    | ok p1 =>
      simp only [hdrv] at h
      cases hfl : lowerFlopsAux p1.1 p1.2 #[] nl.flops.toList with
      | error e => simp [hfl] at h
      | ok p2 =>
        simp only [hfl, Except.ok.injEq, Prod.mk.injEq] at h
        refine ⟨hcap, p1, p2, rfl, ?_, h.1.symm, h.2.1.symm, h.2.2.symm⟩
        rw [hfl]

/-- Soundness of `lowerElabToAig` for any well-formed `ElabNetlist`. -/
theorem lowerElabToAig_sound {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAig nl = .ok (aig, nextLits, outLits)) :
    aig.Wf ∧
    (∀ inp st (i : Fin nl.flops.size),
      aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0) =
        evalNetlistNext true nl inp st i) ∧
    (∀ inp st (j : Fin nl.poSigs.size),
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) =
        evalNetlistOut nl inp st j) := by
  obtain ⟨hcap, p1, p2, hdrv, hfl, rfl, rfl, rfl⟩ := lowerElabToAig_decomp h
  have hParts := checkElabWf_parts hwf
  have hStep (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :=
    let hm0 := initLitMap_matches nl inp st hcap
    let hdSpec := lowerDrivers_spec hm0 hParts.2.2.2.1 hdrv
    let hfSpec := lowerFlopsAux_spec hdSpec.2 (fun k hk => by simp at hk) hParts.2.2.1 hfl
    And.intro hdSpec hfSpec
  refine ⟨(hStep (fun _ => false) (fun _ => false)).2.2.1, fun inp st i => ?_, fun inp st j => ?_⟩
  · have hGet := (hStep inp st).2.2.2.2.2 i.val (by simp)
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hGet
    dsimp only [evalNetlistNext]
    have hq := initEnv_flop_qId hParts.2.2.2.2.1 inp st i
    rw [hGet.2]; congr 1
  · have ⟨hdSpec, hfSpec⟩ := hStep inp st
    have hSig := lowerNetSig_spec hdSpec.2 nl.poSigs[j.val]
      (hParts.2.1 _ (Array.getElem_mem_toList j.isLt))
    dsimp only [evalNetlistOut]
    simp only [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simp : j.val < (nl.poSigs.map (lowerNetSig p1.2)).size),
      Option.getD_some, Array.getElem_map]
    rw [Aig.evalLit_extend_node hfSpec.1 hSig.1, hSig.2]; rfl

/-- Exact array-size and literal-bound guarantees for `lowerElabToAig` (used for `Aiger19`
lowering and well-formedness proofs). -/
theorem lowerElabToAig_lits_wf {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAig nl = .ok (aig, nextLits, outLits)) :
    aig.A = nl.piIds.size + nl.flops.size ∧
    nextLits.size = nl.flops.size ∧
    outLits.size = nl.poSigs.size ∧
    (∀ i (_hi : i < nextLits.size), (nextLits[i] >>> 1).toNat < aig.A + 1 + aig.nodes.size) ∧
    (∀ j (_hj : j < outLits.size), (outLits[j] >>> 1).toNat < aig.A + 1 + aig.nodes.size) := by
  obtain ⟨hcap, p1, p2, hdrv, hfl, rfl, rfl, rfl⟩ := lowerElabToAig_decomp h
  have hParts := checkElabWf_parts hwf
  have hm0 := initLitMap_matches nl (fun _ => false) (fun _ => false) hcap
  have hdSpec := lowerDrivers_spec hm0 hParts.2.2.2.1 hdrv
  have hfSpec := lowerFlopsAux_spec hdSpec.2 (fun k hk => by simp at hk) hParts.2.2.1 hfl
  have hA : p2.1.A = nl.piIds.size + nl.flops.size := by
    have h1 := hdSpec.1.1; dsimp only at h1; have h2 := hfSpec.1.1; omega
  have hNextSz : p2.2.size = nl.flops.size := by simpa using hfSpec.2.2.1
  refine ⟨hA, hNextSz, by simp, fun i hi => ?_, fun j hj => ?_⟩
  · have hGet := (hfSpec.2.2.2.2 i (by simpa [hNextSz] using hi)).1
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hGet
  · have hjPo : j < nl.poSigs.size := by simpa using hj
    have hSig := lowerNetSig_spec hdSpec.2 nl.poSigs[j]
      (hParts.2.1 _ (Array.getElem_mem_toList hjPo))
    simpa [Array.getElem_map] using lit_lt_ext hfSpec.1 hSig.1

/-! ## 6. Constant-Clock Soundness (`S5-04`, `<= std3`) -/

theorem checkSingleDynamicClockDomain_implies_dynamic {nl : ElabNetlist}
    (h : checkSingleDynamicClockDomain nl = true) :
    ∀ f ∈ nl.flops.toList, f.rootClock.isDynamic = true := by
  unfold checkSingleDynamicClockDomain at h
  cases hf : nl.flops.toList with
  | nil => intro f hm; cases hm
  | cons f0 rest =>
    rw [hf] at h
    simp only [Bool.and_eq_true] at h
    intro f hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact h.1
    · have hf' := List.all_eq_true.mp h.2 f hmem
      simp only [Bool.and_eq_true] at hf'
      exact hf'.1.1

theorem evalFlopNextClockAware_const_clock_holds (clkActive : Bool) (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (b : Bool) (hconst : f.rootClock = .const b)
    (hNoArst : f.rst.kind ≠ .async) (hNoAset : f.rst.setKind ≠ .async) :
    evalFlopNextClockAware clkActive env f curQ = curQ := by
  dsimp only [evalFlopNextClockAware, evalFlopNext]
  rw [hconst]
  have hdyn : NetSig.isDynamic (.const b) = false := rfl
  rw [hdyn, Bool.and_false]
  change (match f.rst.kind with
    | .async => _
    | _ => match f.rst.setKind with | .async => _ | _ => curQ) = curQ
  cases hk : f.rst.kind with
  | async => exact absurd hk hNoArst
  | none =>
    cases hsk : f.rst.setKind with
    | async => exact absurd hsk hNoAset
    | none => rfl
    | sync => rfl
  | sync =>
    cases hsk : f.rst.setKind with
    | async => exact absurd hsk hNoAset
    | none => rfl
    | sync => rfl

theorem evalFlopNextClockAware_const_clock_async_rst (clkActive : Bool) (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (b : Bool) (rSig : NetSig)
    (_hconst : f.rootClock = .const b)
    (hRK : f.rst.kind = .async) (hRS : f.rst.sig? = some rSig)
    (hAct : rSig.eval env = f.rst.active) :
    evalFlopNextClockAware clkActive env f curQ = f.rst.resetVal := by
  dsimp only [evalFlopNextClockAware, evalFlopNext]
  rw [hRK, hRS]
  rw [show (match some rSig with | none => false | some rs => rs.eval env == f.rst.active) = true
    from beq_iff_eq.mpr hAct]
  rfl

theorem evalFlopNextClockAware_eq_of_dynamic (clkActive : Bool) (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (hdyn : f.rootClock.isDynamic = true) :
    evalFlopNextClockAware clkActive env f curQ = evalFlopNext clkActive env f curQ := by
  dsimp only [evalFlopNextClockAware]; rw [hdyn, Bool.and_true]

private theorem lowerFlopNextClockAware_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {f : ElabFlop} {curQ : Bool} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hcur : f.qId < numNets) (hqEq : env f.qId = curQ)
    (hd : ∀ id ∈ f.dSig.deps, id < numNets)
    (hen : ∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets)
    (hrst : ∀ id ∈ f.rst.deps, id < numNets)
    (h : lowerFlopNextClockAware g lm f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = evalFlopNextClockAware true env f curQ := by
  unfold lowerFlopNextClockAware at h
  cases hdyn : f.rootClock.isDynamic with
  | true =>
    simp only [hdyn, ↓reduceIte] at h
    cases hEn : lowerEnableList g lm f.enConds with
    | error err => simp [hEn, bind, Except.bind] at h
    | ok p1 =>
      simp only [hEn, bind, Except.bind] at h
      have hsEn := lowerEnableList_spec hm hen hEn
      have hsT := lowerFlopTail_spec (clkActive := true) hm hsEn.1 hsEn.2.1 hsEn.2.2.1
        (by simpa using hsEn.2.2.2) hcur hqEq hd hrst h
      exact ⟨Aig.extends_trans hsEn.1 hsT.1, hsT.2.1, hsT.2.2.1, by
        simpa [evalFlopNextClockAware, hdyn] using hsT.2.2.2⟩
  | false =>
    simp only [hdyn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    have hsT := lowerFlopTail_spec (clkActive := false) hm (Aig.extends_rfl g) hm.1
      (by simp; omega) (by simp) hcur hqEq hd hrst h
    exact ⟨hsT.1, hsT.2.1, hsT.2.2.1, by
      simpa [evalFlopNextClockAware, hdyn] using hsT.2.2.2⟩

private theorem lowerFlopsClockAwareAux_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {acc acc' : Array UInt32} {fs : List ElabFlop}
    (hm : LitMapMatches g lm numNets env ρ)
    (hacc : ∀ (k : Nat), k < acc.size →
      ((acc.getD k 0) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hfs : ∀ f ∈ fs,
      f.qId < numNets ∧
      (∀ id ∈ f.dSig.deps, id < numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets) ∧
      (∀ id ∈ f.rst.deps, id < numNets))
    (h : lowerFlopsClockAwareAux g lm acc fs = .ok (g', acc')) :
    g ≤ g' ∧ g'.Wf ∧ acc'.size = acc.size + fs.length ∧
      (∀ k : Nat, k < acc.size →
        acc'.getD k 0 = acc.getD k 0 ∧
        g'.evalLit ρ (acc.getD k 0) = g.evalLit ρ (acc.getD k 0)) ∧
      (∀ (k : Nat) (hk : k < fs.length),
        ((acc'.getD (acc.size + k) 0) >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
        g'.evalLit ρ (acc'.getD (acc.size + k) 0) =
          evalFlopNextClockAware true env fs[k] (env fs[k].qId)) :=
  lowerFlopsFold_spec (Inv := fun ga => LitMapMatches ga lm numNets env ρ) (ρ := ρ)
    (fun ga f => lowerFlopNextClockAware ga lm f)
    (fun ga acc l => lowerFlopsClockAwareAux ga lm acc l)
    (fun f => evalFlopNextClockAware true env f (env f.qId))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun hm' hext hwf' => litMapMatches_extend hext hwf' hm') hm hm.1 hacc
    (fun hm' _ hf hstep =>
      let hb := hfs _ hf
      lowerFlopNextClockAware_spec hm' hb.1 rfl hb.2.1 hb.2.2.1 hb.2.2.2 hstep) h

private theorem lowerElabToAigClockAware_decomp {nl : ElabNetlist}
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAigClockAware nl = .ok (aig, nextLits, outLits)) :
    ∃ (_ : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296)
      (p1 : Aig × Array UInt32) (p2 : Aig × Array UInt32),
      lowerDrivers { A := nl.piIds.size + nl.flops.size, nodes := #[] }
        (initLitMap nl) nl.drivers = .ok p1 ∧
      lowerFlopsClockAwareAux p1.1 p1.2 #[] nl.flops.toList = .ok p2 ∧
      aig = p2.1 ∧ nextLits = p2.2 ∧ outLits = nl.poSigs.map (lowerNetSig p1.2) := by
  unfold lowerElabToAigClockAware at h
  split at h
  · simp [bind, Except.bind] at h
  · next hnot =>
    have hcap : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296 := by simpa using hnot
    simp only [bind, Except.bind] at h
    cases hdrv : lowerDrivers { A := nl.piIds.size + nl.flops.size, nodes := #[] }
        (initLitMap nl) nl.drivers with
    | error e => simp [hdrv] at h
    | ok p1 =>
      simp only [hdrv] at h
      cases hfl : lowerFlopsClockAwareAux p1.1 p1.2 #[] nl.flops.toList with
      | error e => simp [hfl] at h
      | ok p2 =>
        simp only [hfl, Except.ok.injEq, Prod.mk.injEq] at h
        refine ⟨hcap, p1, p2, rfl, ?_, h.1.symm, h.2.1.symm, h.2.2.symm⟩
        rw [hfl]

/-- Soundness of clock-aware AIG lowering (`S5-04`, `<= std3`): constant-clocked flops
hold state (modulo async reset/preset) instead of falsely clocking every cycle. -/
theorem lowerElabToAigClockAware_sound {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAigClockAware nl = .ok (aig, nextLits, outLits)) :
    aig.Wf ∧
    (∀ inp st (i : Fin nl.flops.size),
      aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0) =
        evalNetlistNextClockAware true nl inp st i) ∧
    (∀ inp st (j : Fin nl.poSigs.size),
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) =
        evalNetlistOut nl inp st j) := by
  obtain ⟨hcap, p1, p2, hdrv, hfl, rfl, rfl, rfl⟩ := lowerElabToAigClockAware_decomp h
  have hParts := checkElabWf_parts hwf
  have hStep (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :=
    let hm0 := initLitMap_matches nl inp st hcap
    let hdSpec := lowerDrivers_spec hm0 hParts.2.2.2.1 hdrv
    let hfSpec :=
      lowerFlopsClockAwareAux_spec hdSpec.2 (fun k hk => by simp at hk) hParts.2.2.1 hfl
    And.intro hdSpec hfSpec
  refine ⟨(hStep (fun _ => false) (fun _ => false)).2.2.1, fun inp st i => ?_, fun inp st j => ?_⟩
  · have hGet := (hStep inp st).2.2.2.2.2 i.val (by simp)
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hGet
    dsimp only [evalNetlistNextClockAware]
    have hq := initEnv_flop_qId hParts.2.2.2.2.1 inp st i
    rw [hGet.2]; congr 1
  · have ⟨hdSpec, hfSpec⟩ := hStep inp st
    have hSig := lowerNetSig_spec hdSpec.2 nl.poSigs[j.val]
      (hParts.2.1 _ (Array.getElem_mem_toList j.isLt))
    dsimp only [evalNetlistOut]
    simp only [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simp : j.val < (nl.poSigs.map (lowerNetSig p1.2)).size),
      Option.getD_some, Array.getElem_map]
    rw [Aig.evalLit_extend_node hfSpec.1 hSig.1, hSig.2]; rfl

/-- Exact array-size and literal-bound guarantees for `lowerElabToAigClockAware`. -/
theorem lowerElabToAigClockAware_lits_wf {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAigClockAware nl = .ok (aig, nextLits, outLits)) :
    aig.A = nl.piIds.size + nl.flops.size ∧
    nextLits.size = nl.flops.size ∧
    outLits.size = nl.poSigs.size ∧
    (∀ i (_hi : i < nextLits.size), (nextLits[i] >>> 1).toNat < aig.A + 1 + aig.nodes.size) ∧
    (∀ j (_hj : j < outLits.size), (outLits[j] >>> 1).toNat < aig.A + 1 + aig.nodes.size) := by
  obtain ⟨hcap, p1, p2, hdrv, hfl, rfl, rfl, rfl⟩ := lowerElabToAigClockAware_decomp h
  have hParts := checkElabWf_parts hwf
  have hm0 := initLitMap_matches nl (fun _ => false) (fun _ => false) hcap
  have hdSpec := lowerDrivers_spec hm0 hParts.2.2.2.1 hdrv
  have hfSpec :=
    lowerFlopsClockAwareAux_spec hdSpec.2 (fun k hk => by simp at hk) hParts.2.2.1 hfl
  have hA : p2.1.A = nl.piIds.size + nl.flops.size := by
    have h1 := hdSpec.1.1; dsimp only at h1; have h2 := hfSpec.1.1; omega
  have hNextSz : p2.2.size = nl.flops.size := by simpa using hfSpec.2.2.1
  refine ⟨hA, hNextSz, by simp, fun i hi => ?_, fun j hj => ?_⟩
  · have hGet := (hfSpec.2.2.2.2 i (by simpa [hNextSz] using hi)).1
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hGet
  · have hjPo : j < nl.poSigs.size := by simpa using hj
    have hSig := lowerNetSig_spec hdSpec.2 nl.poSigs[j]
      (hParts.2.1 _ (Array.getElem_mem_toList hjPo))
    simpa [Array.getElem_map] using lit_lt_ext hfSpec.1 hSig.1

/-- `lowerElabToAigChecked` rejects any netlist containing a constant-clocked flop (S5-04). -/
theorem lowerElabToAigChecked_rejects_const_clock {nl : ElabNetlist}
    (hconst : ∃ f ∈ nl.flops.toList, ∃ b : Bool, f.rootClock = .const b) :
    (lowerElabToAigChecked nl).isOk = false := by
  rcases hconst with ⟨f, hf, b, hrc⟩
  have hNotDyn : checkSingleDynamicClockDomain nl = false := by
    cases hc : checkSingleDynamicClockDomain nl with
    | false => rfl
    | true =>
      have hd := checkSingleDynamicClockDomain_implies_dynamic hc f hf
      rw [hrc] at hd
      cases hd
  dsimp only [lowerElabToAigChecked]; rw [hNotDyn]; rfl

/-- Soundness of `lowerElabToAigChecked`: every accepted netlist has a single dynamic clock
domain and lowers faithfully to both `evalNetlistNextClockAware true` and `evalNetlistNext true`. -/
theorem lowerElabToAigChecked_sound {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (h : lowerElabToAigChecked nl = .ok (aig, nextLits, outLits)) :
    checkSingleDynamicClockDomain nl = true ∧
    aig.Wf ∧
    (∀ inp st (i : Fin nl.flops.size),
      aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0) =
        evalNetlistNextClockAware true nl inp st i) ∧
    (∀ inp st (j : Fin nl.poSigs.size),
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) =
        evalNetlistOut nl inp st j) := by
  unfold lowerElabToAigChecked at h
  cases hc : checkSingleDynamicClockDomain nl with
  | false => simp [hc, bind, Except.bind] at h
  | true =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨haigWf, hNext, hOut⟩ := lowerElabToAig_sound hwf h
    refine ⟨rfl, haigWf, fun inp st i => ?_, hOut⟩
    have hdyn := checkSingleDynamicClockDomain_implies_dynamic hc nl.flops[i]
      (Array.getElem_mem_toList i.isLt)
    rw [hNext inp st i]
    dsimp only [evalNetlistNext, evalNetlistNextClockAware, evalFlopNextClockAware]
    rw [hdyn]; rfl

end

end LeanQbe.T.Examples.Cec.Netlist
