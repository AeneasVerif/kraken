/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
public import LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Post-P&R Structural Clock, Async `RESET_B`, 1-Level ICG & Blackbox-Pin Audit
(`LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
fail-closed structural verifier operating directly on the **raw parsed post-P&R `NetlistModule`**
(BEFORE `Lower.lean` flattens ICG cells into root clocks!), closing two critical trust-boundary
gaps identified in Continuous Tapeout Review 3:
1. **CRIT-1 (Zero Silently Dropped Blackbox Inputs):** Every `bb_in__*` blackbox input bit cut
   from every blackbox macro (`RM_IHPSG13_1P_*` etc.) MUST be EITHER formally verified in the
   CEC miter (`outMap`, `< connOutW`) OR explicitly bound and structurally verified via
   `BbPinConstraint` (e.g. `bb_in__u_sram__A_CLK → .rootPort "clk"` tracing strictly through
   non-inverting buffers to root `clk` — NEVER `gclk`, NEVER `~clk`, NEVER `0`; and
   `bb_in__u_sram__A_BIST_{CLK,ADDR,DIN,BM} → .constBit false`). Every `bb_out__*` output bit
   MUST be mapped in `inMap`.
2. **HIGH-1/HIGH-2 (Async `RESET_B` & 1-Level ICG Clock-Tree Integrity):**
   - Every DFF lane's `RESET_B` pin traces strictly through non-inverting buffers / even inverters
     directly to top-level `rst_n` (`0` combinational gates, `0` polarity inversions, `0` tie-offs).
   - Every ICG cell (`sg13g2_lgcp_1`, `sg13cmos5l_lgcp_1`, `slgcp_1`, etc.) has `.CLK` tracing
     strictly to root `clk` (`0` cascaded 2-level ICGs, `0` inversions) and `.SCE` tied low (`0`).
   - Every gated-bank FF's `.CLK` traces through **strictly 1** 1-level ICG (`0` ungated gated
     FFs, `0` inversions); every AON-bank FF's `.CLK` traces directly to `clk` (or 1-level sub-ICG
     when `allowAonSubIcg = true`, `0` cascaded ICGs, `0` inversions).
3. **Kernel-Checked Positive & Negative Mutant Self-Tests (`<= std3`, `#assert_std3`):**
   Uses the exact same parameterized `tracePureSignal` / `traceClockPath` / `auditPostPnrNetlistGen`
   core on both `sg13g2` and `sg13cmos5l` golden mini-netlists (PASS) and all 10 defect mutants
   (`u_sram.A_CLK = gclk`, `~clk`, non-zero BIST pin, unaccounted `bb_in__*`, broken `RESET_B`,
   2-level cascaded ICG, ungated gated-bank FF — ALL REJECTED!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13g2
open LeanQbe.T.Examples.Quartz.TinySilicon.Pdk.StdCellsIhpSg13cmos5l

@[expose] public section

/-! ## 1. Blackbox Pin Constraints & Structural Audit Configuration -/

/-- Expected static structural connectivity of a non-data-boundary blackbox input pin
(clock or tie-off pin not mapped into the functional CEC output bundle). -/
inductive BbStaticPinExpect where
  /-- Every bit must trace via pure non-inverting buffers / even inverters directly to top-level
  input port `portName` (`0` ICGs, `0` combinational gates, `0` polarity inversions). -/
  | rootPort (portName : String)
  /-- Every bit must trace structurally to constant `val` (via Verilog literal `1'b0`/`1'b1`,
  `tielo`/`tiehi`, and pure buffers/inverters thereof). -/
  | constBit (val : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Named constraint for one exposed `bb_in__<inst>__<pin>` blackbox input port. -/
structure BbPinConstraint where
  exposedPort : String
  expect      : BbStaticPinExpect
  deriving DecidableEq, Repr, Inhabited

/-- Structural post-P&R clock, async-reset, 1-level ICG, and bank-partition audit config. -/
structure StructuralAuditCfg where
  /-- Top-level root clock input port name (e.g. `"clk"`). -/
  clkPort         : String := "clk"
  /-- Optional required async reset `(portName, activePolarity)` on EVERY DFF lane
  (e.g. `some ("rst_n", .low)` for active-low `RESET_B` tied via buffers to `rst_n`). -/
  asyncResetPort? : Option (String × ActivePol) := some ("rst_n", .low)
  /-- Optional split-bank layout `(loAonW, gatedW)`: Gold state bits `[loAonW, loAonW + gatedW)`
  are the gated bank (MUST clock through strictly 1 ICG); remaining bits are AON. -/
  bankLayout?     : Option (Nat × Nat) := none
  /-- Whether AON-bank FFs may also use fine-grained 1-level sub-ICGs (Yosys clock-enable ICG
  extraction on config registers, still strictly 1-level from `clk`, disjoint from `mainIcgPrefixes`
  and from all gated-bank ICGs, and verified functionally by the CEC miter). Set `false` to require
  EVERY AON-bank FF directly on root `clk`. -/
  allowAonSubIcg    : Bool := true
  /-- Reject ANY `.latch` cell (`sg13g2_dlhq_1`, `sg13cmos5l_dlhq_1`, etc.) to enforce our 100%
  Pure-FF invariant (`CRIT-2` / `MEDIUM-4`). -/
  forbidLatches     : Bool := true
  /-- Reject ANY FF lane with a `preset` (`SET_B`) pin (e.g. `sdfbbp_1`) to enforce our `RESET_B`-
  only XOR-masked invariant (`CRIT-2` / `MEDIUM-4`). When `false`, still rejects any non-inactive or
  non-constant `SET_B` pin. -/
  forbidAsyncPreset : Bool := true
  /-- Reject ANY ICG cell whose `.GATE` pin traces to a constant `1'b1` or `1'b0` (`HIGH-3`). -/
  forbidConstIcgGate : Bool := true
  /-- Instance-name prefixes of main WFE ICGs (`u_icg_main`, `_p0a_icg_main*`) that AON-bank FFs
  must NEVER clock through, even when `allowAonSubIcg = true` (`HIGH-3`). -/
  mainIcgPrefixes   : List String := ["u_icg_main", "_p0a_icg_main"]
  deriving DecidableEq, Repr, Inhabited

/-- Summary counts emitted upon passing `auditPostPnrNetlist`. -/
structure StructuralAuditReport where
  dffCount          : Nat
  icgCount          : Nat
  blackboxCount     : Nat
  bbInMiterBits     : Nat
  bbInStaticBits    : Nat
  bbInConstZeroBits : Nat
  bbInConstOneBits  : Nat
  bbInRootClkBits   : Nat
  bbOutMiterBits    : Nat
  dffResetOkCount   : Nat
  aonDirectClkFfs   : Nat
  aonSubIcgFfs      : Nat
  gatedIcgFfs       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Certified completeness predicate on a `StructuralAuditReport` emitted by `ZeroGapCert` for a
`TV0Bio-Harvard` post-P&R netlist (`stateW` Pure-FFs = `gatedW` gated + `stateW - gatedW` AON,
all `stateW` `RESET_B` verified, `1` foundry SRAM with all `16` inputs + `1` output accounted for).
-/
def StructuralAuditReportOk (stateW gatedW : Nat) (rpt : StructuralAuditReport) : Prop :=
  rpt.dffCount = stateW ∧
  rpt.dffResetOkCount = stateW ∧
  rpt.icgCount ≥ 1 ∧
  rpt.blackboxCount = 1 ∧
  rpt.bbInMiterBits = 80 ∧
  rpt.bbInRootClkBits = 1 ∧
  rpt.bbInConstZeroBits = 73 ∧
  rpt.bbInConstOneBits = 1 ∧
  rpt.bbOutMiterBits = 32 ∧
  rpt.gatedIcgFfs = gatedW ∧
  rpt.aonDirectClkFfs + rpt.aonSubIcgFfs + rpt.gatedIcgFfs = stateW

/-- Canonical `TV0Bio-Harvard` SRAM blackbox static pin constraints covering ALL 5 non-mitered
`u_sram` input ports (`A_CLK` + `73` BIST tie-off bits `A_BIST_{CLK,ADDR,DIN,BM}`) PLUS hard
`tiehi` (`1'b1`) verification of `A_DLY` (preventing `$stop` glitches, verified BOTH structurally
and functionally via the `80`-bit CEC miter!). Together with the `11` CEC-mitered `u_sram` ports
(`80` bits in `tv0HarvardOutSlices`), ALL `16` `u_sram` inputs and `1` output (`17/17` ports) are
hermetically accounted for! -/
def tv0HarvardSramPinConstraints : List BbPinConstraint :=
  [ { exposedPort := "bb_in__u_sram__A_CLK",      expect := .rootPort "clk" }
  , { exposedPort := "bb_in__u_sram__A_DLY",      expect := .constBit true }
  , { exposedPort := "bb_in__u_sram__A_BIST_CLK", expect := .constBit false }
  , { exposedPort := "bb_in__u_sram__A_BIST_ADDR", expect := .constBit false }
  , { exposedPort := "bb_in__u_sram__A_BIST_DIN", expect := .constBit false }
  , { exposedPort := "bb_in__u_sram__A_BIST_BM",  expect := .constBit false }
  ]

/-- Canonical `73` `(portName, bitIdx)` static BIST tie-off pins on `u_sram`
(`A_BIST_CLK[0]`, `A_BIST_ADDR[0..7]`, `A_BIST_DIN[0..31]`, `A_BIST_BM[0..31]`). -/
def tv0HarvardExpectedBistConstZeroPins : List (String × Nat) :=
  [("bb_in__u_sram__A_BIST_CLK", 0)] ++
  ((List.range 8).map fun b => ("bb_in__u_sram__A_BIST_ADDR", b)) ++
  ((List.range 32).map fun b => ("bb_in__u_sram__A_BIST_DIN", b)) ++
  ((List.range 32).map fun b => ("bb_in__u_sram__A_BIST_BM", b))

/-- Pure kernel-reducible duplicate-free list checker (`O(N^2)`). -/
def checkListNodup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && checkListNodup xs

/-- Pure kernel-reducible subset checker (`∀ x ∈ need, x ∈ have_`). -/
def checkListSubset {α : Type} [BEq α] (need have_ : List α) : Bool :=
  need.all (fun x => have_.contains x)

/-- Soundness of `checkListNodup` (`<= std3`). -/
theorem nodup_of_checkListNodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, checkListNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [checkListNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_checkListNodup h.2⟩
    intro hMem
    have hT : xs.contains x = true := List.elem_eq_true_of_mem hMem
    rw [h.1] at hT
    cases hT

/-- Soundness of `checkListSubset` (`<= std3`). -/
theorem subset_of_checkListSubset {α : Type} [BEq α] [LawfulBEq α] {need have_ : List α}
    (h : checkListSubset need have_ = true) :
    ∀ x ∈ need, x ∈ have_ := by
  intro x hx
  have hElem : have_.contains x = true := List.all_eq_true.mp h x hx
  exact List.mem_of_elem_eq_true hElem

/-- Pure kernel-reducible prefix check on `Char` lists. -/
def charListStartsWith : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => p == c && charListStartsWith ps cs

/-- True iff `nm` matches any main-WFE ICG prefix (e.g. `"u_icg_main"`, `"_p0a_icg_main"`). -/
def isMainIcgName (prefixes : List String) (nm : String) : Bool :=
  let cs := nm.toList
  prefixes.any fun p => charListStartsWith p.toList cs

/-- Canonical `TV0Bio-Harvard` structural post-P&R clock, async `RESET_B`, zero-latch,
zero-`SET_B`, non-constant ICG `.GATE`, and bank-disjoint 1-level ICG audit config. -/
def mkTv0HarvardStructuralAuditCfg (bankLayout? : Option (Nat × Nat))
    (allowAonSubIcg : Bool := true) : StructuralAuditCfg :=
  { clkPort := "clk"
  , asyncResetPort? := some ("rst_n", .low)
  , bankLayout? := bankLayout?
  , allowAonSubIcg := allowAonSubIcg
  , forbidLatches := true
  , forbidAsyncPreset := true
  , forbidConstIcgGate := true
  , mainIcgPrefixes := ["u_icg_main", "_p0a_icg_main"] }

/-! ## 2. Pure Raw-Netlist Driver Graph & Polarity-Exact Tracers -/

/-- Driver classification on raw pre-cut `NetlistModule` (preserving ICGs and tie cells!). -/
inductive AuditDriver where
  | buf (src : Signal) (inv : Bool)
  | constVal (val : Bool)
  | icg (instName : String) (clkSrc : Signal) (teSrc? : Option Signal)
  | flopQ (instName : String)
  | blackboxOut (instName pinName : String)
  | combGate (cellType instName : String)
  deriving DecidableEq, Repr, Inhabited

/-- Result of tracing a signal strictly through pure buffers, inverters, and tie cells
(NEVER crossing an ICG or combinational gate). -/
inductive PureTraceResult where
  | rootPort (portName : String) (bit : Nat) (inv : Bool)
  | constBit (val : Bool)
  | hitIcg (instName : String)
  | hitGate (cellType instName : String)
  | hitFlop (instName : String)
  | hitBlackbox (instName pinName : String)
  | undriven (nb : NetBit)
  | cycle (nb : NetBit)
  deriving DecidableEq, Repr, Inhabited

/-- Result of tracing a FF clock pin through 0 or 1 level of ICG cells back to root clock. -/
inductive ClockPathResult where
  | directPort (portName : String) (bit : Nat) (inv : Bool)
  | oneLevelIcg (icgInst : String) (portName : String) (bit : Nat) (inv : Bool)
  | cascadedIcg (outerIcg innerIcg : String)
  | badSource (desc : String)
  deriving DecidableEq, Repr, Inhabited

/-- Pure kernel-reducible classifier for constant tie cells and single-pin buffers/inverters. -/
def exprAsConstOrBuf? : CombExpr → Option (Except Bool (String × Bool))
  | .const v => some (.error v)
  | .pin p => some (.ok (p, false))
  | .not (.pin p) => some (.ok (p, true))
  | _ => none

/-- Pure kernel-reducible identifier sanitizer matching `SiliconAlign.sanitizeIdent`. -/
def sanitizeBbIdent (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    if ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'
    then c else '_'

/-- Trace a signal backwards through ONLY pure buffers, inverters, and tie cells (`0` ICGs,
`0` combinational gates), tracking exact cumulative inversion polarity `inv`. -/
def tracePureSignal (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) :
    Nat → List NetBit → Signal → Bool → PureTraceResult
  | _, _, .const b, inv => .constBit (b ^^ inv)
  | 0, _, .net nb, _ => .cycle nb
  | fuel + 1, vis, .net nb, inv =>
    if isInput nb then .rootPort nb.name nb.bit inv
    else if vis.contains nb then .cycle nb
    else
      match lookupDrv nb with
      | none => .undriven nb
      | some (.buf src bInv) =>
        tracePureSignal isInput lookupDrv fuel (nb :: vis) src (inv ^^ bInv)
      | some (.constVal v) => .constBit (v ^^ inv)
      | some (.icg nm _ _) => .hitIcg nm
      | some (.combGate ct nm) => .hitGate ct nm
      | some (.flopQ nm) => .hitFlop nm
      | some (.blackboxOut nm pn) => .hitBlackbox nm pn

/-- Trace a FF clock pin backwards through pure buffers/inverters and at most **1** ICG cell.
Any second ICG returns `.cascadedIcg`; any gate/constant/flop returns `.badSource`. -/
def traceClockPath (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) :
    Nat → List NetBit → Signal → Bool → ClockPathResult
  | _, _, .const b, _ => .badSource (if b then "constant 1" else "constant 0")
  | 0, _, .net nb, _ => .badSource ("fuel exhausted on " ++ nb.name)
  | fuel + 1, vis, .net nb, inv =>
    if isInput nb then .directPort nb.name nb.bit inv
    else if vis.contains nb then .badSource ("clock cycle on " ++ nb.name)
    else
      match lookupDrv nb with
      | none => .badSource ("undriven clock net " ++ nb.name)
      | some (.buf src bInv) =>
        traceClockPath isInput lookupDrv fuel (nb :: vis) src (inv ^^ bInv)
      | some (.icg nm clkSrc _) =>
        match tracePureSignal isInput lookupDrv fuel (nb :: vis) clkSrc inv with
        | .rootPort p b totInv => .oneLevelIcg nm p b totInv
        | .hitIcg inner => .cascadedIcg nm inner
        | .constBit v => .badSource ("ICG " ++ nm ++ if v then " CLK const 1" else " CLK const 0")
        | .hitGate ct gn => .badSource ("ICG " ++ nm ++ " CLK gate " ++ ct ++ " " ++ gn)
        | .hitFlop fn => .badSource ("ICG " ++ nm ++ " CLK flop " ++ fn)
        | .hitBlackbox bn pn => .badSource ("ICG " ++ nm ++ " CLK bb " ++ bn ++ "." ++ pn)
        | .undriven u => .badSource ("ICG " ++ nm ++ " CLK undriven " ++ u.name)
        | .cycle u => .badSource ("ICG " ++ nm ++ " CLK cycle " ++ u.name)
      | some (.constVal v) => .badSource (if v then "tie constant 1" else "tie constant 0")
      | some (.combGate ct nm) => .badSource ("comb gate " ++ ct ++ " " ++ nm)
      | some (.flopQ nm) => .badSource ("flop Q " ++ nm)
      | some (.blackboxOut nm pn) => .badSource ("blackbox " ++ nm ++ "." ++ pn)

def describePureTrace : PureTraceResult → String
  | .rootPort p _ inv => (if inv then "~" else "") ++ p
  | .constBit v => if v then "const 1" else "const 0"
  | .hitIcg nm => "ICG " ++ nm
  | .hitGate ct nm => "gate " ++ ct ++ " " ++ nm
  | .hitFlop nm => "flop " ++ nm
  | .hitBlackbox nm pn => "blackbox " ++ nm ++ "." ++ pn
  | .undriven nb => "undriven " ++ nb.name
  | .cycle nb => "cycle at " ++ nb.name

def activePolStr : ActivePol → String
  | .high => "high"
  | .low => "low"

def dffPinWidthPure (spec : DffCellSpec) (pinName : String) : Nat :=
  let maxBit := spec.lanes.foldl (fun acc l =>
    let a1 := if l.dPin == pinName then max acc (l.dBit + 1) else acc
    let a2 := if l.qPin == pinName then max a1 (l.qBit + 1) else a1
    match l.qnPin with
    | some qn => if qn == pinName then max a2 (l.qnBit + 1) else a2
    | none => a2) 0
  if maxBit == 0 then 1 else maxBit

/-! ## 3. Shared Parameterized Audit Core (Fast `HashMap` Production + Pure Kernel Twin) -/

/-- Pure list-backed signal flattener (`NetDecl` list, 100% kernel-reducible). -/
def findDeclList? (decls : List NetDecl) (nm : String) : Option NetDecl :=
  match decls.find? (fun d => d.dir.isSome && d.name == nm) with
  | some d => some d
  | none => decls.find? (fun d => d.name == nm)

mutual
def flattenExprWith (lookupDecl : String → Option NetDecl) :
    Cec.Netlist.Expr → Except String (List Signal)
  | .const bits => .ok (bits.map Signal.const)
  | .ident name =>
    match lookupDecl name with
    | some d => .ok (d.indices.map fun idx => .net { name := name, bit := idx })
    | none => .error s!"structuralAudit: undeclared net `{name}`"
  | .bitSelect name idx =>
    match lookupDecl name with
    | some d =>
      match d.range with
      | some r =>
        if r.contains idx then .ok [.net { name := name, bit := idx }]
        else .error ("structuralAudit: bit select out of range on " ++ name)
      | none =>
        if idx == 0 then .ok [.net { name := name, bit := 0 }]
        else .error ("structuralAudit: bit select on scalar net " ++ name)
    | none => .error ("structuralAudit: undeclared net " ++ name)
  | .partSelect name msb lsb =>
    let r : BitRange := { msb := msb, lsb := lsb }
    match lookupDecl name with
    | some d =>
      match d.range with
      | some dr =>
        if dr.contains msb && dr.contains lsb then
          .ok (r.indices.map fun idx => .net { name := name, bit := idx })
        else .error ("structuralAudit: part select out of range on " ++ name)
      | none => .error ("structuralAudit: part select on scalar net " ++ name)
    | none => .error ("structuralAudit: undeclared net " ++ name)
  | .concat elems => flattenExprListWith lookupDecl elems

def flattenExprListWith (lookupDecl : String → Option NetDecl) :
    List Cec.Netlist.Expr → Except String (List Signal)
  | [] => .ok []
  | e :: es =>
    match flattenExprWith lookupDecl e with
    | .error err => .error err
    | .ok s1 =>
      match flattenExprListWith lookupDecl es with
      | .error err => .error err
      | .ok s2 => .ok (s1 ++ s2)
end

def filterPortConns (portName : String) : List PortConn → List PortConn
  | [] => []
  | c :: cs => if c.port == portName then c :: filterPortConns portName cs
               else filterPortConns portName cs

def findPortSigWith (lookupDecl : String → Option NetDecl) (conns : List PortConn)
    (portName : String) (bit expectedWidth : Nat) :
    Except String (Option Signal) :=
  match filterPortConns portName conns with
  | [] => .ok none
  | [c] =>
    match c.expr with
    | none => .ok none
    | some e =>
      match flattenExprWith lookupDecl e with
      | .error err => .error err
      | .ok sigs =>
        if sigs.length != expectedWidth then
          .error ("structuralAudit: port width mismatch on " ++ portName)
        else
          match getLsbSignal? sigs bit with
          | some s => .ok (some s)
          | none => .error ("structuralAudit: port bit out of range on " ++ portName)
  | _ => .error ("structuralAudit: duplicate port " ++ portName)

def requirePortSigWith (lookupDecl : String → Option NetDecl) (instName : String)
    (conns : List PortConn) (portName : String) (bit expectedWidth : Nat) :
    Except String Signal :=
  match findPortSigWith lookupDecl conns portName bit expectedWidth with
  | .error err => .error err
  | .ok (some s) => .ok s
  | .ok none => .error ("structuralAudit: missing port " ++ portName ++ " on " ++ instName)

structure BbAuditAcc where
  usedConstraints : List String := []
  bbCount         : Nat := 0
  bbInMiter       : Nat := 0
  bbInStatic      : Nat := 0
  bbInConst0      : Nat := 0
  bbInConst1      : Nat := 0
  bbInClk         : Nat := 0
  bbOutMiter      : Nat := 0

structure SeqAuditAcc where
  dffCount      : Nat := 0
  icgCount      : Nat := 0
  dffResetOk    : Nat := 0
  aonDirect     : Nat := 0
  aonSubIcg     : Nat := 0
  gatedIcg      : Nat := 0
  aonIcgNames   : List String := []
  gatedIcgNames : List String := []

def checkNoDupConstraints (seen : List String) :
    List BbPinConstraint → Except String Unit
  | [] => .ok ()
  | c :: cs =>
    if seen.contains c.exposedPort then
      .error s!"structuralAudit: duplicate bbPinConstraint `{c.exposedPort}`"
    else
      checkNoDupConstraints (c.exposedPort :: seen) cs

def checkAllConstraintsUsed (used : List String) :
    List BbPinConstraint → Except String Unit
  | [] => .ok ()
  | c :: cs =>
    if !used.contains c.exposedPort then
      .error ("structuralAudit: unused bbPinConstraint " ++ c.exposedPort)
    else
      checkAllConstraintsUsed used cs

def auditBbOutBits (inMapLookup : (String × Nat) → Option Nat) (expPort : String) :
    List Nat → BbAuditAcc → Except String BbAuditAcc
  | [], acc => .ok acc
  | b :: bs, acc =>
    if (inMapLookup (expPort, b)).isNone then
      .error ("structuralAudit: unmapped blackbox output " ++ expPort)
    else
      auditBbOutBits inMapLookup expPort bs { acc with bbOutMiter := acc.bbOutMiter + 1 }

def auditBbConstrainedBits (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (outMapLookup : (String × Nat) → Option Nat) (connOutW : Nat)
    (inst : CellInst) (bp : BlackboxPortSpec) (expPort : String) (c : BbPinConstraint) :
    List Nat → BbAuditAcc → Except String BbAuditAcc
  | [], acc => .ok acc
  | b :: bs, acc =>
    match requirePortSigWith lookupDecl inst.instName inst.conns bp.name b bp.width with
    | .error err => .error err
    | .ok sig =>
      let tr := tracePureSignal isInput lookupDrv fuel [] sig false
      let stepRes : Except String BbAuditAcc :=
        match c.expect with
        | .rootPort pName =>
          match tr with
          | .rootPort p 0 false =>
            if p != pName then
              .error ("structuralAudit: " ++ expPort ++ " expected root " ++ pName ++
                ", got " ++ p)
            else .ok { acc with bbInClk := acc.bbInClk + 1 }
          | _ =>
            .error ("structuralAudit: " ++ expPort ++ " expected root " ++ pName ++
              ", got " ++ describePureTrace tr)
        | .constBit v =>
          match tr with
          | .constBit v' =>
            if v' != v then
              .error ("structuralAudit: " ++ expPort ++ " const mismatch")
            else if v then .ok { acc with bbInConst1 := acc.bbInConst1 + 1 }
            else .ok { acc with bbInConst0 := acc.bbInConst0 + 1 }
          | _ =>
            .error ("structuralAudit: " ++ expPort ++ " expected const, got " ++
              describePureTrace tr)
      match stepRes with
      | .error err => .error err
      | .ok acc1 =>
        let addMiter :=
          match outMapLookup (expPort, b) with
          | some gIdx => if gIdx < connOutW then 1 else 0
          | none => 0
        let acc2 :=
          { acc1 with bbInStatic := acc1.bbInStatic + 1
                    , bbInMiter := acc1.bbInMiter + addMiter }
        auditBbConstrainedBits lookupDecl isInput lookupDrv fuel outMapLookup connOutW
          inst bp expPort c bs acc2

def auditBbMiterInBits (outMapLookup : (String × Nat) → Option Nat) (connOutW : Nat)
    (expPort : String) : List Nat → BbAuditAcc → Except String BbAuditAcc
  | [], acc => .ok acc
  | b :: bs, acc =>
    match outMapLookup (expPort, b) with
    | some gIdx =>
      if gIdx < connOutW then
        auditBbMiterInBits outMapLookup connOutW expPort bs
          { acc with bbInMiter := acc.bbInMiter + 1 }
      else
        .error ("structuralAudit: blackbox input " ++ expPort ++ " >= connOutW")
    | none =>
      .error ("structuralAudit: unaccounted blackbox input " ++ expPort)

def auditBbPorts (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (inMapLookup outMapLookup : (String × Nat) → Option Nat) (connOutW : Nat)
    (bbPinConstraints : List BbPinConstraint) (inst : CellInst) (sanInst : String) :
    List BlackboxPortSpec → BbAuditAcc → Except String BbAuditAcc
  | [], acc => .ok acc
  | bp :: bps, acc =>
    if bp.width == 0 then
      auditBbPorts lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
        bbPinConstraints inst sanInst bps acc
    else if bp.dir == PortDir.inout then
      .error ("structuralAudit: blackbox inout port unsupported " ++ bp.name)
    else if bp.dir == PortDir.output then
      let expPort := "bb_out__" ++ sanInst ++ "__" ++ bp.name
      match auditBbOutBits inMapLookup expPort (List.range bp.width) acc with
      | .error err => .error err
      | .ok acc' =>
        auditBbPorts lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
          bbPinConstraints inst sanInst bps acc'
    else
      let expPort := "bb_in__" ++ sanInst ++ "__" ++ bp.name
      match bbPinConstraints.find? (fun c => c.exposedPort == expPort) with
      | some c =>
        let used' :=
          if acc.usedConstraints.contains expPort then acc.usedConstraints
          else expPort :: acc.usedConstraints
        let acc0 := { acc with usedConstraints := used' }
        match auditBbConstrainedBits lookupDecl isInput lookupDrv fuel outMapLookup connOutW
            inst bp expPort c (List.range bp.width) acc0 with
        | .error err => .error err
        | .ok acc' =>
          auditBbPorts lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
            bbPinConstraints inst sanInst bps acc'
      | none =>
        match auditBbMiterInBits outMapLookup connOutW expPort (List.range bp.width) acc with
        | .error err => .error err
        | .ok acc' =>
          auditBbPorts lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
            bbPinConstraints inst sanInst bps acc'

def auditBbInsts (lib : CellLib) (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (inMapLookup outMapLookup : (String × Nat) → Option Nat) (connOutW : Nat)
    (bbPinConstraints : List BbPinConstraint) :
    List CellInst → BbAuditAcc → Except String BbAuditAcc
  | [], acc => .ok acc
  | inst :: rest, acc =>
    match lib.lookup inst.cellType with
    | some (.blackbox spec) =>
      let acc0 := { acc with bbCount := acc.bbCount + 1 }
      let sanInst := sanitizeBbIdent inst.instName
      match auditBbPorts lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
          bbPinConstraints inst sanInst spec.ports acc0 with
      | .error err => .error err
      | .ok acc' =>
        auditBbInsts lib lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
          bbPinConstraints rest acc'
    | _ =>
      auditBbInsts lib lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
        bbPinConstraints rest acc

def auditIcgInst (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (cfg : StructuralAuditCfg) (inst : CellInst) (spec : IcgCellSpec)
    (acc : SeqAuditAcc) : Except String SeqAuditAcc :=
  match requirePortSigWith lookupDecl inst.instName inst.conns spec.clkPin 0 1 with
  | .error err => .error err
  | .ok clkSig =>
    let clkOk : Except String Unit :=
      match tracePureSignal isInput lookupDrv fuel [] clkSig false with
      | .rootPort p 0 false =>
        if p != cfg.clkPort then
          .error ("structuralAudit: ICG " ++ inst.instName ++ ".CLK wrong port " ++ p)
        else .ok ()
      | tr =>
        .error ("structuralAudit: ICG " ++ inst.instName ++ ".CLK bad: " ++ describePureTrace tr)
    match clkOk with
    | .error err => .error err
    | .ok () =>
      match requirePortSigWith lookupDecl inst.instName inst.conns spec.enPin 0 1 with
      | .error err => .error err
      | .ok enSig =>
        let enOk : Except String Unit :=
          if cfg.forbidConstIcgGate then
            match tracePureSignal isInput lookupDrv fuel [] enSig false with
            | .constBit v =>
              .error ("structuralAudit: ICG " ++ inst.instName ++ "." ++ spec.enPin ++
                (if v then " tied const 1" else " tied const 0"))
            | _ => .ok ()
          else .ok ()
        match enOk with
        | .error err => .error err
        | .ok () =>
          let teOk : Except String Unit :=
            match spec.tePin with
            | none => .ok ()
            | some tp =>
              match findPortSigWith lookupDecl inst.conns tp 0 1 with
              | .error err => .error err
              | .ok none =>
                .error ("structuralAudit: scan ICG " ++ inst.instName ++ " missing " ++ tp)
              | .ok (some teSig) =>
                match tracePureSignal isInput lookupDrv fuel [] teSig false with
                | .constBit false => .ok ()
                | tr =>
                  .error ("structuralAudit: ICG " ++ inst.instName ++ "." ++ tp ++ " bad: " ++
                    describePureTrace tr)
          match teOk with
          | .error err => .error err
          | .ok () => .ok { acc with icgCount := acc.icgCount + 1 }

def auditDffLaneReset (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (cfg : StructuralAuditCfg) (inst : CellInst) (lane : DffLaneSpec) (acc : SeqAuditAcc) :
    Except String SeqAuditAcc :=
  match cfg.asyncResetPort? with
  | none => .ok acc
  | some (rstPort, expPol) =>
    if lane.rst.kind != ResetKind.async || lane.rst.pol != expPol then
      .error ("structuralAudit: DFF " ++ inst.instName ++ " lacks async " ++
        activePolStr expPol ++ " reset")
    else
      match lane.rst.pin with
      | none => .error ("structuralAudit: DFF " ++ inst.instName ++ " missing reset pin")
      | some rstPin =>
        match requirePortSigWith lookupDecl inst.instName inst.conns rstPin 0 1 with
        | .error err => .error err
        | .ok rstSig =>
          match tracePureSignal isInput lookupDrv fuel [] rstSig false with
          | .rootPort p 0 false =>
            if p != rstPort then
              .error ("structuralAudit: DFF " ++ inst.instName ++ "." ++ rstPin ++
                " wrong port " ++ p)
            else .ok { acc with dffResetOk := acc.dffResetOk + 1 }
          | tr =>
            .error ("structuralAudit: DFF " ++ inst.instName ++ "." ++ rstPin ++ " bad: " ++
              describePureTrace tr)

def auditDffLanePreset (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (cfg : StructuralAuditCfg) (inst : CellInst) (lane : DffLaneSpec) : Except String Unit :=
  if lane.preset.kind != ResetKind.none || lane.preset.pin.isSome then
    if cfg.forbidAsyncPreset then
      .error ("structuralAudit: DFF " ++ inst.instName ++ " has forbidden preset/SET_B")
    else
      match lane.preset.pin with
      | none => .error ("structuralAudit: DFF " ++ inst.instName ++ " missing preset pin")
      | some pPin =>
        match requirePortSigWith lookupDecl inst.instName inst.conns pPin 0 1 with
        | .error err => .error err
        | .ok pSig =>
          let expOff := lane.preset.pol == ActivePol.low
          match tracePureSignal isInput lookupDrv fuel [] pSig false with
          | .constBit v =>
            if v != expOff then
              .error ("structuralAudit: DFF " ++ inst.instName ++ "." ++ pPin ++ " active")
            else .ok ()
          | tr =>
            .error ("structuralAudit: DFF " ++ inst.instName ++ "." ++ pPin ++ " bad: " ++
              describePureTrace tr)
  else .ok ()

def auditDffLaneScan (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (inst : CellInst) (lane : DffLaneSpec) : Except String Unit :=
  match lane.scan with
  | none => .ok ()
  | some sc =>
    match requirePortSigWith lookupDecl inst.instName inst.conns sc.sePin 0 1 with
    | .error err => .error err
    | .ok seSig =>
      let expOff := sc.sePol == ActivePol.low
      match tracePureSignal isInput lookupDrv fuel [] seSig false with
      | .constBit v =>
        if v != expOff then
          .error ("structuralAudit: DFF " ++ inst.instName ++ "." ++ sc.sePin ++ " active")
        else .ok ()
      | tr =>
        .error ("structuralAudit: DFF " ++ inst.instName ++ "." ++ sc.sePin ++ " bad: " ++
          describePureTrace tr)

def auditDffLaneIsGated (cfg : StructuralAuditCfg) (rm? : Option RMap)
    (inst : CellInst) (laneIdx : Nat) : Except String Bool :=
  match cfg.bankLayout?, rm? with
  | some (loAonW, gatedW), some rm =>
    match rm.entries[laneIdx]? with
    | some (.goldBit gIdx _) => .ok (loAonW ≤ gIdx && gIdx < loAonW + gatedW)
    | some _ => .error ("structuralAudit: non-goldBit RMap entry on DFF " ++ inst.instName)
    | none => .error ("structuralAudit: RMap missing entry for DFF " ++ inst.instName)
  | _, _ => .ok false

def auditDffLaneClock (cfg : StructuralAuditCfg) (inst : CellInst) (isGatedBank : Bool)
    (clkPath : ClockPathResult) (acc : SeqAuditAcc) : Except String SeqAuditAcc :=
  match clkPath with
  | .directPort p b false =>
    if p != cfg.clkPort || b != 0 then
      .error ("structuralAudit: DFF " ++ inst.instName ++ ".CLK wrong port " ++ p)
    else if isGatedBank then
      .error ("structuralAudit: gated-bank DFF " ++ inst.instName ++ " on ungated clk")
    else .ok { acc with aonDirect := acc.aonDirect + 1 }
  | .oneLevelIcg icgNm p b false =>
    if p != cfg.clkPort || b != 0 then
      .error ("structuralAudit: DFF " ++ inst.instName ++ ".CLK via " ++ icgNm ++
        " wrong port " ++ p)
    else if isGatedBank then
      if acc.aonIcgNames.contains icgNm then
        .error ("structuralAudit: gated-bank DFF " ++ inst.instName ++
          " shares AON sub-ICG " ++ icgNm)
      else
        let gNames :=
          if acc.gatedIcgNames.contains icgNm then acc.gatedIcgNames
          else icgNm :: acc.gatedIcgNames
        .ok { acc with gatedIcgNames := gNames, gatedIcg := acc.gatedIcg + 1 }
    else if cfg.allowAonSubIcg then
      if isMainIcgName cfg.mainIcgPrefixes icgNm then
        .error ("structuralAudit: AON-bank DFF " ++ inst.instName ++
          " on main WFE ICG " ++ icgNm)
      else if acc.gatedIcgNames.contains icgNm then
        .error ("structuralAudit: AON-bank DFF " ++ inst.instName ++
          " shares gated-bank ICG " ++ icgNm)
      else
        let aNames :=
          if acc.aonIcgNames.contains icgNm then acc.aonIcgNames
          else icgNm :: acc.aonIcgNames
        .ok { acc with aonIcgNames := aNames, aonSubIcg := acc.aonSubIcg + 1 }
    else
      .error ("structuralAudit: AON-bank DFF " ++ inst.instName ++ " via ICG " ++ icgNm)
  | .directPort p _ true =>
    .error ("structuralAudit: DFF " ++ inst.instName ++ ".CLK inverted " ++ p)
  | .oneLevelIcg icgNm _ _ true =>
    .error ("structuralAudit: DFF " ++ inst.instName ++ ".CLK inverted via " ++ icgNm)
  | .cascadedIcg outer inner =>
    .error ("structuralAudit: DFF " ++ inst.instName ++ ".CLK cascaded ICGs " ++
      outer ++ " <- " ++ inner)
  | .badSource desc =>
    .error ("structuralAudit: DFF " ++ inst.instName ++ ".CLK bad: " ++ desc)

def auditDffLane (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (cfg : StructuralAuditCfg) (rm? : Option RMap) (inst : CellInst)
    (clkPath : ClockPathResult) (lane : DffLaneSpec) (acc : SeqAuditAcc) :
    Except String SeqAuditAcc :=
  let laneIdx := acc.dffCount
  let acc0 := { acc with dffCount := acc.dffCount + 1 }
  match auditDffLaneReset lookupDecl isInput lookupDrv fuel cfg inst lane acc0 with
  | .error err => .error err
  | .ok acc1 =>
    match auditDffLanePreset lookupDecl isInput lookupDrv fuel cfg inst lane with
    | .error err => .error err
    | .ok () =>
      match auditDffLaneScan lookupDecl isInput lookupDrv fuel inst lane with
      | .error err => .error err
      | .ok () =>
        match auditDffLaneIsGated cfg rm? inst laneIdx with
        | .error err => .error err
        | .ok isGatedBank => auditDffLaneClock cfg inst isGatedBank clkPath acc1

def auditDffLanes (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (cfg : StructuralAuditCfg) (rm? : Option RMap) (inst : CellInst)
    (clkPath : ClockPathResult) : List DffLaneSpec → SeqAuditAcc → Except String SeqAuditAcc
  | [], acc => .ok acc
  | lane :: rest, acc =>
    match auditDffLane lookupDecl isInput lookupDrv fuel cfg rm? inst clkPath lane acc with
    | .error err => .error err
    | .ok acc' =>
      auditDffLanes lookupDecl isInput lookupDrv fuel cfg rm? inst clkPath rest acc'

def auditSeqInsts (lib : CellLib) (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (cfg : StructuralAuditCfg) (rm? : Option RMap) :
    List CellInst → SeqAuditAcc → Except String SeqAuditAcc
  | [], acc => .ok acc
  | inst :: rest, acc =>
    let nextAcc : Except String SeqAuditAcc :=
      match lib.lookup inst.cellType with
      | some (.latch _) =>
        if cfg.forbidLatches then
          .error ("structuralAudit: latch cell forbidden: " ++ inst.cellType ++ " " ++
            inst.instName)
        else .ok acc
      | some (.icg spec) =>
        auditIcgInst lookupDecl isInput lookupDrv fuel cfg inst spec acc
      | some (.dff spec) =>
        if spec.clkPol != ClockPolarity.posedge then
          .error ("structuralAudit: DFF " ++ inst.instName ++ " non-posedge clock")
        else
          match requirePortSigWith lookupDecl inst.instName inst.conns spec.clkPin 0 1 with
          | .error err => .error err
          | .ok clkSig =>
            let clkPath := traceClockPath isInput lookupDrv fuel [] clkSig false
            auditDffLanes lookupDecl isInput lookupDrv fuel cfg rm? inst clkPath spec.lanes acc
      | _ => .ok acc
    match nextAcc with
    | .error err => .error err
    | .ok acc' => auditSeqInsts lib lookupDecl isInput lookupDrv fuel cfg rm? rest acc'

/-- Parameterized core auditor shared by BOTH the `O(N)` HashMap production path
(`auditPostPnrNetlist`) and the kernel-reducible pure twin (`auditPostPnrNetlistPure`). -/
def auditPostPnrNetlistGen (m : NetlistModule) (lib : CellLib)
    (lookupDecl : String → Option NetDecl)
    (isInput : NetBit → Bool) (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat)
    (inMapLookup : (String × Nat) → Option Nat)
    (outMapLookup : (String × Nat) → Option Nat) (connOutW : Nat)
    (bbPinConstraints : List BbPinConstraint)
    (auditCfg? : Option StructuralAuditCfg)
    (rm? : Option RMap) : Except String StructuralAuditReport :=
  match checkNoDupConstraints [] bbPinConstraints with
  | .error err => .error err
  | .ok () =>
    match auditBbInsts lib lookupDecl isInput lookupDrv fuel inMapLookup outMapLookup connOutW
        bbPinConstraints m.insts {} with
    | .error err => .error err
    | .ok bb =>
      match checkAllConstraintsUsed bb.usedConstraints bbPinConstraints with
      | .error err => .error err
      | .ok () =>
        let seqRes : Except String SeqAuditAcc :=
          match auditCfg? with
          | none => .ok {}
          | some cfg =>
            match auditSeqInsts lib lookupDecl isInput lookupDrv fuel cfg rm? m.insts {} with
            | .error err => .error err
            | .ok seq =>
              match rm? with
              | some rm =>
                if seq.dffCount != rm.entries.size then
                  .error "structuralAudit: DFF lane count mismatches RMap size"
                else .ok seq
              | none => .ok seq
        match seqRes with
        | .error err => .error err
        | .ok seq =>
          .ok
            { dffCount := seq.dffCount, icgCount := seq.icgCount, blackboxCount := bb.bbCount
            , bbInMiterBits := bb.bbInMiter, bbInStaticBits := bb.bbInStatic
            , bbInConstZeroBits := bb.bbInConst0, bbInConstOneBits := bb.bbInConst1
            , bbInRootClkBits := bb.bbInClk, bbOutMiterBits := bb.bbOutMiter
            , dffResetOkCount := seq.dffResetOk, aonDirectClkFfs := seq.aonDirect
            , aonSubIcgFfs := seq.aonSubIcg, gatedIcgFfs := seq.gatedIcg }

/-! ## 4. Fast `O(N)` HashMap Production Entry Point (`auditPostPnrNetlist`) -/

def insertAuditDriver (mp : Std.HashMap NetBit AuditDriver) (nb : NetBit)
    (drv : AuditDriver) : Except String (Std.HashMap NetBit AuditDriver) :=
  if mp.contains nb then
    .error s!"structuralAudit: multiple drivers on net `{nb.name}[{nb.bit}]`"
  else
    .ok (mp.insert nb drv)

def collectInputPortBits (m : NetlistModule) : Std.HashSet NetBit :=
  m.decls.foldl (fun acc d =>
    match d.dir with
    | some .input => d.indices.foldl (fun s b => s.insert { name := d.name, bit := b }) acc
    | _ => acc) ({} : Std.HashSet NetBit)

def buildAuditDriverMap (m : NetlistModule) (lib : CellLib) :
    Except String (NetDeclTable × Std.HashSet NetBit × Std.HashMap NetBit AuditDriver) := do
  for d in m.decls do
    if d.dir == some .inout then
      .error s!"structuralAudit: inout port `{d.name}` unsupported"
  let decls ← validateModuleDecls m
  validateUniqueInstNames m
  let inPorts := collectInputPortBits m
  let mut drvMap : Std.HashMap NetBit AuditDriver := {}
  for a in m.assigns do
    let lhsSigs ← flattenExpr decls a.lhs
    let rhsSigs ← flattenExpr decls a.rhs
    if lhsSigs.length != rhsSigs.length then
      .error s!"structuralAudit: assign width mismatch {lhsSigs.length} vs {rhsSigs.length}"
    for (l, r) in lhsSigs.zip rhsSigs do
      match l with
      | .const _ => .error "structuralAudit: cannot assign to constant"
      | .net nb => drvMap ← insertAuditDriver drvMap nb (.buf r false)
  for inst in m.insts do
    let some kind := lib.lookup inst.cellType
      | .error s!"structuralAudit: unknown cell `{inst.cellType}` on `{inst.instName}`"
    validateCellInstConns decls inst kind
    match kind with
    | .comb spec =>
      for (outPin, expr) in spec.outputs do
        match ← findPortSignal? decls inst.conns outPin 0 with
        | none => pure ()
        | some (.const _) =>
          .error s!"structuralAudit: `{inst.instName}`.{outPin} cannot drive constant"
        | some (.net outNb) =>
          match exprAsConstOrBuf? expr with
          | some (.error v) => drvMap ← insertAuditDriver drvMap outNb (.constVal v)
          | some (.ok (inPin, inv)) =>
            let src ← requirePortSignal decls inst.instName inst.conns inPin 0
            drvMap ← insertAuditDriver drvMap outNb (.buf src inv)
          | none =>
            drvMap ← insertAuditDriver drvMap outNb (.combGate inst.cellType inst.instName)
    | .icg spec =>
      let clkSig ← requirePortSignal decls inst.instName inst.conns spec.clkPin
      let _ ← requirePortSignal decls inst.instName inst.conns spec.enPin
      let teSig? ← match spec.tePin with
        | some tp => findPortSignal? decls inst.conns tp
        | none => .ok none
      match ← findPortSignal? decls inst.conns spec.gclkPin with
      | none => pure ()
      | some (.const _) =>
        .error s!"structuralAudit: ICG `{inst.instName}`.{spec.gclkPin} cannot drive constant"
      | some (.net outNb) =>
        drvMap ← insertAuditDriver drvMap outNb (.icg inst.instName clkSig teSig?)
    | .dff spec =>
      for lane in spec.lanes do
        let qW := spec.pinWidth lane.qPin
        match ← findPortSignal? decls inst.conns lane.qPin lane.qBit qW with
        | some (.net qNb) => drvMap ← insertAuditDriver drvMap qNb (.flopQ inst.instName)
        | some (.const _) =>
          .error s!"structuralAudit: DFF `{inst.instName}`.{lane.qPin} cannot drive constant"
        | none => pure ()
        if let some qnP := lane.qnPin then
          let qnW := spec.pinWidth qnP
          match ← findPortSignal? decls inst.conns qnP lane.qnBit qnW with
          | some (.net qnNb) => drvMap ← insertAuditDriver drvMap qnNb (.flopQ inst.instName)
          | some (.const _) =>
            .error s!"structuralAudit: DFF `{inst.instName}`.{qnP} cannot drive constant"
          | none => pure ()
    | .latch spec =>
      match ← findPortSignal? decls inst.conns spec.qPin 0 with
      | some (.net qNb) =>
        drvMap ← insertAuditDriver drvMap qNb (.combGate inst.cellType inst.instName)
      | _ => pure ()
    | .blackbox spec =>
      for bp in spec.ports do
        if bp.dir == PortDir.output then
          for b in List.range bp.width do
            match ← findPortSignal? decls inst.conns bp.name b bp.width with
            | some (.net outNb) =>
              drvMap ← insertAuditDriver drvMap outNb (.blackboxOut inst.instName bp.name)
            | some (.const _) =>
              .error s!"structuralAudit: blackbox `{inst.instName}`.{bp.name} drives constant"
            | none => pure ()
  .ok (decls, inPorts, drvMap)

/-- Fast `O(N)` fail-closed post-P&R structural audit on raw parsed `m` (`NetlistModule` BEFORE
`cutBlackboxes` / `Lower.lean`). Called by `ZeroGapBuilder.buildPostPnrZeroGapBundle`. -/
def auditPostPnrNetlist (m : NetlistModule) (lib : CellLib)
    (inMap outMap : Std.HashMap (String × Nat) Nat) (connOutW : Nat)
    (bbPinConstraints : List BbPinConstraint)
    (auditCfg? : Option StructuralAuditCfg)
    (rm? : Option RMap) : Except String StructuralAuditReport := do
  let (decls, inPorts, drvMap) ← buildAuditDriverMap m lib
  auditPostPnrNetlistGen m lib (decls.get? ·) (inPorts.contains ·) (drvMap.get? ·)
    (drvMap.size + 4) (inMap.get? ·) (outMap.get? ·) connOutW bbPinConstraints auditCfg? rm?

/-! ## 5. Kernel-Reducible Pure Assoc-List Twin (`auditPostPnrNetlistPure`) -/

/-- Pure kernel-reducible mirror of `CellKind.portWidth?` (100% parity with `Cells.lean`). -/
def dffPortWidthPure? (spec : DffCellSpec) (pin : String) : Option Nat :=
  let init : Option Nat := if pin == spec.clkPin then some 1 else none
  let upd (acc : Option Nat) (p : String) (b : Nat) : Option Nat :=
    if p == pin then some (max (acc.getD 0) (b + 1)) else acc
  spec.lanes.foldl (fun acc l =>
    let a1 := upd (upd acc l.dPin l.dBit) l.qPin l.qBit
    let a2 := match l.qnPin with | some qn => upd a1 qn l.qnBit | none => a1
    let a3 := match l.en with | some e => upd a2 e.pin 0 | none => a2
    let a4 := match l.rst.pin with | some rp => upd a3 rp 0 | none => a3
    let a5 := match l.preset.pin with | some pp => upd a4 pp 0 | none => a4
    match l.scan with
    | some sc => upd (upd a5 sc.sePin 0) sc.siPin sc.siBit
    | none => a5) init

def cellKindPortWidthPure? (k : CellKind) (port : String) : Option Nat :=
  match k with
  | .comb spec =>
    if spec.inputs.contains port || spec.outputs.any (fun p => p.1 == port) then some 1
    else none
  | .dff spec => dffPortWidthPure? spec port
  | .icg spec =>
    if port == spec.clkPin || port == spec.enPin || port == spec.gclkPin ||
        spec.tePin == some port then some 1
    else none
  | .latch spec =>
    if port == spec.dPin || port == spec.enPin || port == spec.qPin ||
        spec.qnPin == some port then some 1
    else none
  | .blackbox spec =>
    (spec.ports.find? (fun p => p.name == port)).map (·.width)

def validateUniqueInstNamesPureAux (seen : List String) :
    List CellInst → Except String Unit
  | [] => .ok ()
  | inst :: rest =>
    if seen.contains inst.instName then
      .error ("structuralAudit: duplicate instance name " ++ inst.instName)
    else
      validateUniqueInstNamesPureAux (inst.instName :: seen) rest

/-- Pure kernel-reducible mirror of `validateUniqueInstNames`. -/
def validateUniqueInstNamesPure (insts : List CellInst) : Except String Unit :=
  validateUniqueInstNamesPureAux [] insts

def validateCellInstConnsPureAux (lookupDecl : String → Option NetDecl)
    (inst : CellInst) (kind : CellKind) (seen : List String) :
    List PortConn → Except String Unit
  | [] => .ok ()
  | c :: cs =>
    if seen.contains c.port then
      .error ("structuralAudit: duplicate port " ++ c.port ++ " on " ++ inst.instName)
    else
      match cellKindPortWidthPure? kind c.port with
      | none =>
        .error ("structuralAudit: unknown port " ++ c.port ++ " on " ++ inst.cellType)
      | some expectedW =>
        match c.expr with
        | none => validateCellInstConnsPureAux lookupDecl inst kind (c.port :: seen) cs
        | some e =>
          match flattenExprWith lookupDecl e with
          | .error err => .error err
          | .ok sigs =>
            if sigs.length != expectedW then
              .error ("structuralAudit: port width mismatch on " ++ inst.instName ++ "." ++ c.port)
            else
              validateCellInstConnsPureAux lookupDecl inst kind (c.port :: seen) cs

/-- Pure kernel-reducible mirror of `validateCellInstConns` (exact parity with `ClockTrace`). -/
def validateCellInstConnsPure (lookupDecl : String → Option NetDecl) (inst : CellInst)
    (kind : CellKind) : Except String Unit :=
  validateCellInstConnsPureAux lookupDecl inst kind [] inst.conns

def collectUniquePortsPure (seen : List String) :
    List String → Except String (List String)
  | [] => .ok seen
  | p :: ps =>
    if seen.contains p then .error ("structuralAudit: duplicate port " ++ p)
    else collectUniquePortsPure (p :: seen) ps

def validateDeclsPureAux (hasHeaderPorts : Bool) (seenPorts : List String)
    (seenWires seenPortDecls : List (String × Option BitRange)) :
    List NetDecl → Except String (List (String × Option BitRange))
  | [] => .ok seenPortDecls
  | d :: ds =>
    match d.dir with
    | some .inout => .error ("structuralAudit: inout port unsupported " ++ d.name)
    | some _ =>
      if hasHeaderPorts && !seenPorts.contains d.name then
        .error ("structuralAudit: port decl missing from header " ++ d.name)
      else if seenPortDecls.any (fun p => p.1 == d.name) then
        .error ("structuralAudit: duplicate port decl " ++ d.name)
      else
        let conflict :=
          match seenWires.find? (fun p => p.1 == d.name) with
          | some (_, wr) => wr != d.range
          | none => false
        if conflict then .error ("structuralAudit: conflicting range on " ++ d.name)
        else
          validateDeclsPureAux hasHeaderPorts seenPorts seenWires
            ((d.name, d.range) :: seenPortDecls) ds
    | none =>
      if seenWires.any (fun p => p.1 == d.name) then
        .error ("structuralAudit: duplicate wire decl " ++ d.name)
      else
        let conflict :=
          match seenPortDecls.find? (fun p => p.1 == d.name) with
          | some (_, pr) => pr != d.range
          | none => false
        if conflict then .error ("structuralAudit: conflicting range on " ++ d.name)
        else
          validateDeclsPureAux hasHeaderPorts seenPorts
            ((d.name, d.range) :: seenWires) seenPortDecls ds

def checkHeaderPortsDeclaredPure (seenPortDecls : List (String × Option BitRange)) :
    List String → Except String Unit
  | [] => .ok ()
  | p :: ps =>
    if !seenPortDecls.any (fun d => d.1 == p) then
      .error ("structuralAudit: undeclared header port " ++ p)
    else
      checkHeaderPortsDeclaredPure seenPortDecls ps

/-- Pure kernel-reducible mirror of `validateModuleDecls` (100% parity with `ClockTrace` +
`.inout` rejection: duplicate ports/decls, header-port check, and conflicting wire/port ranges). -/
def validateModuleDeclsAuditPure (m : NetlistModule) : Except String Unit :=
  match collectUniquePortsPure [] m.ports with
  | .error err => .error err
  | .ok seenPorts =>
    match validateDeclsPureAux (!m.ports.isEmpty) seenPorts [] [] m.decls with
    | .error err => .error err
    | .ok seenPortDecls => checkHeaderPortsDeclaredPure seenPortDecls m.ports

def pushAuditDrvPure (ls : List (NetBit × AuditDriver)) (nb : NetBit)
    (d : AuditDriver) : Except String (List (NetBit × AuditDriver)) :=
  if ls.any (fun p => p.1 == nb) then .error ("multiple drivers on " ++ nb.name)
  else .ok ((nb, d) :: ls)

def pushAssignPairsPure :
    List (Signal × Signal) → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | (.const _, _) :: _, _ => .error "cannot assign to constant"
  | (.net nb, r) :: rest, drvList =>
    match pushAuditDrvPure drvList nb (.buf r false) with
    | .error err => .error err
    | .ok drvList' => pushAssignPairsPure rest drvList'

def buildAssignDriversPure (lookupDecl : String → Option NetDecl) :
    List AssignStmt → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | a :: rest, drvList =>
    match flattenExprWith lookupDecl a.lhs with
    | .error err => .error err
    | .ok lhsSigs =>
      match flattenExprWith lookupDecl a.rhs with
      | .error err => .error err
      | .ok rhsSigs =>
        if lhsSigs.length != rhsSigs.length then .error "assign width mismatch"
        else
          match pushAssignPairsPure (lhsSigs.zip rhsSigs) drvList with
          | .error err => .error err
          | .ok drvList' => buildAssignDriversPure lookupDecl rest drvList'

def buildCombDriversPure (lookupDecl : String → Option NetDecl) (inst : CellInst) :
    List (String × CombExpr) → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | (outPin, expr) :: rest, drvList =>
    match findPortSigWith lookupDecl inst.conns outPin 0 1 with
    | .error err => .error err
    | .ok none => buildCombDriversPure lookupDecl inst rest drvList
    | .ok (some (.const _)) => .error "comb output drives const"
    | .ok (some (.net outNb)) =>
      let res :=
        match exprAsConstOrBuf? expr with
        | some (.error v) => pushAuditDrvPure drvList outNb (.constVal v)
        | some (.ok (inPin, inv)) =>
          match requirePortSigWith lookupDecl inst.instName inst.conns inPin 0 1 with
          | .error err => .error err
          | .ok src => pushAuditDrvPure drvList outNb (.buf src inv)
        | none => pushAuditDrvPure drvList outNb (.combGate inst.cellType inst.instName)
      match res with
      | .error err => .error err
      | .ok drvList' => buildCombDriversPure lookupDecl inst rest drvList'

def buildDffDriversPure (lookupDecl : String → Option NetDecl) (inst : CellInst)
    (spec : DffCellSpec) : List DffLaneSpec → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | lane :: rest, drvList =>
    let qW := dffPinWidthPure spec lane.qPin
    let r1 : Except String (List (NetBit × AuditDriver)) :=
      match findPortSigWith lookupDecl inst.conns lane.qPin lane.qBit qW with
      | .error err => .error err
      | .ok none => .ok drvList
      | .ok (some (.const _)) => .error ("DFF Q drives const on " ++ inst.instName)
      | .ok (some (.net qNb)) => pushAuditDrvPure drvList qNb (.flopQ inst.instName)
    match r1 with
    | .error err => .error err
    | .ok drv1 =>
      let r2 : Except String (List (NetBit × AuditDriver)) :=
        match lane.qnPin with
        | none => .ok drv1
        | some qnP =>
          let qnW := dffPinWidthPure spec qnP
          match findPortSigWith lookupDecl inst.conns qnP lane.qnBit qnW with
          | .error err => .error err
          | .ok none => .ok drv1
          | .ok (some (.const _)) => .error ("DFF Q_N drives const on " ++ inst.instName)
          | .ok (some (.net qnNb)) => pushAuditDrvPure drv1 qnNb (.flopQ inst.instName)
      match r2 with
      | .error err => .error err
      | .ok drv2 => buildDffDriversPure lookupDecl inst spec rest drv2

def buildBbPortBitDriversPure (lookupDecl : String → Option NetDecl) (inst : CellInst)
    (bp : BlackboxPortSpec) : List Nat → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | b :: bs, drvList =>
    match findPortSigWith lookupDecl inst.conns bp.name b bp.width with
    | .error err => .error err
    | .ok none => buildBbPortBitDriversPure lookupDecl inst bp bs drvList
    | .ok (some (.const _)) => .error ("blackbox output drives const on " ++ inst.instName)
    | .ok (some (.net outNb)) =>
      match pushAuditDrvPure drvList outNb (.blackboxOut inst.instName bp.name) with
      | .error err => .error err
      | .ok drvList' => buildBbPortBitDriversPure lookupDecl inst bp bs drvList'

def buildBbDriversPure (lookupDecl : String → Option NetDecl) (inst : CellInst) :
    List BlackboxPortSpec → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | bp :: rest, drvList =>
    if bp.dir == PortDir.output then
      match buildBbPortBitDriversPure lookupDecl inst bp (List.range bp.width) drvList with
      | .error err => .error err
      | .ok drvList' => buildBbDriversPure lookupDecl inst rest drvList'
    else
      buildBbDriversPure lookupDecl inst rest drvList

def buildInstDriversPure (lib : CellLib) (lookupDecl : String → Option NetDecl) :
    List CellInst → List (NetBit × AuditDriver) →
      Except String (List (NetBit × AuditDriver))
  | [], drvList => .ok drvList
  | inst :: rest, drvList =>
    match lib.lookup inst.cellType with
    | none => .error ("unknown cell " ++ inst.cellType)
    | some kind =>
      match validateCellInstConnsPure lookupDecl inst kind with
      | .error err => .error err
      | .ok () =>
        let res : Except String (List (NetBit × AuditDriver)) :=
          match kind with
          | .comb spec => buildCombDriversPure lookupDecl inst spec.outputs drvList
          | .icg spec =>
            match requirePortSigWith lookupDecl inst.instName inst.conns spec.clkPin 0 1 with
            | .error err => .error err
            | .ok clkSig =>
              match requirePortSigWith lookupDecl inst.instName inst.conns spec.enPin 0 1 with
              | .error err => .error err
              | .ok _ =>
                let teRes :=
                  match spec.tePin with
                  | some tp => findPortSigWith lookupDecl inst.conns tp 0 1
                  | none => .ok none
                match teRes with
                | .error err => .error err
                | .ok teSig? =>
                  match findPortSigWith lookupDecl inst.conns spec.gclkPin 0 1 with
                  | .error err => .error err
                  | .ok none => .ok drvList
                  | .ok (some (.const _)) =>
                    .error ("ICG gclk drives const on " ++ inst.instName)
                  | .ok (some (.net outNb)) =>
                    pushAuditDrvPure drvList outNb (.icg inst.instName clkSig teSig?)
          | .dff spec => buildDffDriversPure lookupDecl inst spec spec.lanes drvList
          | .latch spec =>
            match findPortSigWith lookupDecl inst.conns spec.qPin 0 1 with
            | .error err => .error err
            | .ok (some (.net qNb)) =>
              pushAuditDrvPure drvList qNb (.combGate inst.cellType inst.instName)
            | .ok _ => .ok drvList
          | .blackbox spec => buildBbDriversPure lookupDecl inst spec.ports drvList
        match res with
        | .error err => .error err
        | .ok drvList' => buildInstDriversPure lib lookupDecl rest drvList'

def buildAuditDriverList (m : NetlistModule) (lib : CellLib) :
    Except String (List NetBit × List (NetBit × AuditDriver)) :=
  match validateModuleDeclsAuditPure m with
  | .error err => .error err
  | .ok () =>
    match validateUniqueInstNamesPure m.insts with
    | .error err => .error err
    | .ok () =>
      let lookupDecl := findDeclList? m.decls
      let inPorts : List NetBit := m.decls.foldl (fun acc d =>
        match d.dir with
        | some .input => acc ++ d.indices.map fun b => { name := d.name, bit := b }
        | _ => acc) []
      match buildAssignDriversPure lookupDecl m.assigns [] with
      | .error err => .error err
      | .ok drv1 =>
        match buildInstDriversPure lib lookupDecl m.insts drv1 with
        | .error err => .error err
        | .ok drv2 => .ok (inPorts, drv2)

def auditPostPnrNetlistPure (m : NetlistModule) (lib : CellLib)
    (inList outList : List ((String × Nat) × Nat)) (connOutW : Nat)
    (bbPinConstraints : List BbPinConstraint)
    (auditCfg? : Option StructuralAuditCfg)
    (rm? : Option RMap) : Except String StructuralAuditReport :=
  match buildAuditDriverList m lib with
  | .error err => .error err
  | .ok (inPorts, drvList) =>
    let lookupDecl := findDeclList? m.decls
    let lookupDrv (nb : NetBit) := (drvList.find? (fun p => p.1 == nb)).map Prod.snd
    let lookupIn (k : String × Nat) := (inList.find? (fun p => p.1 == k)).map Prod.snd
    let lookupOut (k : String × Nat) := (outList.find? (fun p => p.1 == k)).map Prod.snd
    auditPostPnrNetlistGen m lib lookupDecl (inPorts.contains ·) lookupDrv (drvList.length + 4)
      lookupIn lookupOut connOutW bbPinConstraints auditCfg? rm?

/-! ## 6. Pure `<= std3` Tracer Soundness & Positive/Negative Mutant Self-Tests -/

/-- Pure soundness of `tracePureSignal` on constant literals (`<= std3`). -/
theorem tracePureSignal_const_eq (isInput : NetBit → Bool)
    (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat) (vis : List NetBit) (b inv : Bool) :
    tracePureSignal isInput lookupDrv fuel vis (.const b) inv = .constBit (b ^^ inv) := by
  cases fuel <;> rfl

/-- Pure soundness of `tracePureSignal` on a root input port (`<= std3`). -/
theorem tracePureSignal_rootPort_eq (isInput : NetBit → Bool)
    (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat) (vis : List NetBit)
    (nb : NetBit) (inv : Bool) (hIn : isInput nb = true) :
    tracePureSignal isInput lookupDrv (fuel + 1) vis (.net nb) inv =
      .rootPort nb.name nb.bit inv := by
  simp [tracePureSignal, hIn]

/-- Pure soundness of `tracePureSignal`: hitting an ICG cell ALWAYS returns `.hitIcg` and NEVER
returns `.rootPort` or `.constBit` (`<= std3`). -/
theorem tracePureSignal_icg_rejected (isInput : NetBit → Bool)
    (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat) (vis : List NetBit)
    (nb : NetBit) (inv : Bool) (nm : String) (cSrc : Signal) (te? : Option Signal)
    (hNotIn : isInput nb = false) (hNotVis : vis.contains nb = false)
    (hDrv : lookupDrv nb = some (.icg nm cSrc te?)) :
    tracePureSignal isInput lookupDrv (fuel + 1) vis (.net nb) inv = .hitIcg nm := by
  unfold tracePureSignal
  rw [hNotIn, hNotVis, hDrv]; rfl

/-- Pure soundness of `tracePureSignal`: hitting ANY non-buffer combinational gate ALWAYS returns
`.hitGate` (`<= std3`). -/
theorem tracePureSignal_gate_rejected (isInput : NetBit → Bool)
    (lookupDrv : NetBit → Option AuditDriver) (fuel : Nat) (vis : List NetBit)
    (nb : NetBit) (inv : Bool) (ct nm : String)
    (hNotIn : isInput nb = false) (hNotVis : vis.contains nb = false)
    (hDrv : lookupDrv nb = some (.combGate ct nm)) :
    tracePureSignal isInput lookupDrv (fuel + 1) vis (.net nb) inv = .hitGate ct nm := by
  unfold tracePureSignal
  rw [hNotIn, hNotVis, hDrv]; rfl

/-- Construct a kernel-reducible synthetic post-P&R `NetlistModule` with 1 AON FF, 1 gated FF
behind 1-level `lgcp_1`, buffered `clk`/`rst_n`, and 1 `RM_IHPSG13_1P_256x32_c2_bm_bist u_sram`,
parameterized by cell prefix (`"sg13g2_"` or `"sg13cmos5l_"`) and injectable fault modes! -/
def mkMiniPostPnrModule (pfx : String)
    (sramClkNet : String := "clk_buf")
    (aDlyNet : String := "hi1")
    (bistDin0Net : String := "lo0")
    (dffRstNet : String := "rst_buf")
    (icgClkNet : String := "clk_buf")
    (icgGateNet : String := "en")
    (gatedFfClkNet : String := "gclk_buf")
    (aonFfClkNet : String := "clk_buf")
    (extraInsts : List CellInst := []) : NetlistModule :=
  let sc (nm : String) : NetDecl := { dir := none, range := none, name := nm }
  let pc (p : String) (nm : String) : PortConn := { port := p, expr := some (.ident nm) }
  let lo8E : Cec.Netlist.Expr := .concat (List.replicate 8 (.ident "lo0"))
  let lo32E : Cec.Netlist.Expr := .concat (List.replicate 32 (.ident "lo0"))
  let bistDinE : Cec.Netlist.Expr :=
    .concat (List.replicate 31 (.ident "lo0") ++ [.ident bistDin0Net])
  { name := "mini_soc"
  , ports := ["clk", "rst_n", "en", "out_q"]
  , decls :=
      [ { dir := some .input, range := none, name := "clk" }
      , { dir := some .input, range := none, name := "rst_n" }
      , { dir := some .input, range := none, name := "en" }
      , { dir := some .output, range := none, name := "out_q" }
      , sc "clk_buf", sc "clk_inv", sc "rst_buf", sc "rst_inv", sc "rst_gated"
      , sc "gclk", sc "gclk_buf", sc "gclk2", sc "gclk_sub", sc "lo0", sc "hi1"
      , sc "state_gated_q", sc "state_aon_hi_q", sc "q_latch", sc "q_setb", sc "q_setb_n"
      , { dir := none, range := some { msb := 31, lsb := 0 }, name := "sram_dout" } ]
  , assigns := [{ lhs := .ident "out_q", rhs := .ident "state_gated_q" }]
  , insts :=
      [ { cellType := pfx ++ "tielo", instName := "u_lo", conns := [pc "L_LO" "lo0"] }
      , { cellType := pfx ++ "tiehi", instName := "u_hi", conns := [pc "L_HI" "hi1"] }
      , { cellType := pfx ++ "buf_2", instName := "u_cbuf",
          conns := [pc "A" "clk", pc "X" "clk_buf"] }
      , { cellType := pfx ++ "inv_1", instName := "u_cinv",
          conns := [pc "A" "clk_buf", pc "Y" "clk_inv"] }
      , { cellType := pfx ++ "buf_2", instName := "u_rbuf",
          conns := [pc "A" "rst_n", pc "X" "rst_buf"] }
      , { cellType := pfx ++ "inv_1", instName := "u_rinv",
          conns := [pc "A" "rst_buf", pc "Y" "rst_inv"] }
      , { cellType := pfx ++ "and2_1", instName := "u_rand",
          conns := [pc "A" "rst_buf", pc "B" "en", pc "X" "rst_gated"] }
      , { cellType := pfx ++ "lgcp_1", instName := "u_icg_main",
          conns := [pc "CLK" icgClkNet, pc "GATE" icgGateNet, pc "GCLK" "gclk"] }
      , { cellType := pfx ++ "buf_2", instName := "u_gbuf",
          conns := [pc "A" "gclk", pc "X" "gclk_buf"] }
      , { cellType := pfx ++ "dfrbpq_1", instName := "u_ff_g",
          conns := [pc "CLK" gatedFfClkNet, pc "D" "en", pc "Q" "state_gated_q",
                    pc "RESET_B" dffRstNet] }
      , { cellType := pfx ++ "dfrbpq_1", instName := "u_ff_a",
          conns := [pc "CLK" aonFfClkNet, pc "D" "en", pc "Q" "state_aon_hi_q",
                    pc "RESET_B" dffRstNet] }
      , { cellType := "RM_IHPSG13_1P_256x32_c2_bm_bist", instName := "u_sram"
        , conns :=
            [ pc "A_CLK" sramClkNet, pc "A_MEN" "en", pc "A_WEN" "lo0", pc "A_REN" "en"
            , { port := "A_ADDR", expr := some lo8E }, { port := "A_DIN", expr := some lo32E }
            , { port := "A_BM", expr := some lo32E }, pc "A_DLY" aDlyNet, pc "A_DOUT" "sram_dout"
            , pc "A_BIST_CLK" "lo0", pc "A_BIST_EN" "lo0", pc "A_BIST_MEN" "lo0"
            , pc "A_BIST_WEN" "lo0", pc "A_BIST_REN" "lo0"
            , { port := "A_BIST_ADDR", expr := some lo8E }
            , { port := "A_BIST_DIN", expr := some bistDinE }
            , { port := "A_BIST_BM", expr := some lo32E } ] }
      ] ++ extraInsts }

def miniInList : List ((String × Nat) × Nat) :=
  (List.range 32).map fun b => (("bb_out__u_sram__A_DOUT", b), b)

def miniOutList : List ((String × Nat) × Nat) :=
  let specs : List (String × Nat) :=
    [ ("bb_in__u_sram__A_BIST_REN", 1), ("bb_in__u_sram__A_BIST_WEN", 1)
    , ("bb_in__u_sram__A_BIST_MEN", 1), ("bb_in__u_sram__A_BIST_EN", 1)
    , ("bb_in__u_sram__A_DLY", 1), ("bb_in__u_sram__A_BM", 32)
    , ("bb_in__u_sram__A_DIN", 32), ("bb_in__u_sram__A_ADDR", 8)
    , ("bb_in__u_sram__A_REN", 1), ("bb_in__u_sram__A_WEN", 1)
    , ("bb_in__u_sram__A_MEN", 1) ]
  let rec go (off : Nat) : List (String × Nat) → List ((String × Nat) × Nat)
    | [] => []
    | (nm, w) :: rest =>
      ((List.range w).map fun b => ((nm, b), off + b)) ++ go (off + w) rest
  go 0 specs

def miniRMap : RMap :=
  { entries := #[.goldBit 0 false, .goldBit 1 false], piConsts := [] }

def runMiniAudit (top : NetlistModule)
    (constraints : List BbPinConstraint := tv0HarvardSramPinConstraints)
    (allowAonSubIcg : Bool := false)
    (rm : RMap := miniRMap) : Bool :=
  let cfg := mkTv0HarvardStructuralAuditCfg (some (0, 1)) allowAonSubIcg
  match auditPostPnrNetlistPure top ihpSg13AllLibPure miniInList miniOutList 80 constraints
      (some cfg) (some rm) with
  | .ok rpt =>
    rpt.dffCount == 2 && rpt.icgCount ≥ 1 && rpt.blackboxCount == 1 &&
    rpt.bbInMiterBits == 80 && rpt.bbInConstZeroBits == 73 &&
    rpt.bbInConstOneBits == 1 && rpt.bbInRootClkBits == 1 &&
    rpt.dffResetOkCount == 2 && rpt.gatedIcgFfs == 1
  | .error _ => false

set_option maxRecDepth 2048 in
/-- **Positive Self-Test (`<= std3`):** Both `ihp-sg13g2` AND `ihp-sg13cmos5l` (TTIHP27a) valid
post-P&R netlists PASS `auditPostPnrNetlistPure` under unified `ihpSg13AllLibPure`! -/
theorem audit_golden_sg13g2_and_cmos5l_pass :
    runMiniAudit (mkMiniPostPnrModule "sg13g2_") = true ∧
    runMiniAudit (mkMiniPostPnrModule "sg13cmos5l_") = true := by
  decide

def dropConstraint (nm : String) : List BbPinConstraint → List BbPinConstraint
  | [] => []
  | c :: cs => if c.exposedPort == nm then dropConstraint nm cs else c :: dropConstraint nm cs

def miniAonSubIcgInst (pfx : String) : CellInst :=
  { cellType := pfx ++ "lgcp_1", instName := "u_icg_aon_sub"
  , conns :=
      [ { port := "CLK", expr := some (.ident "clk_buf") }
      , { port := "GATE", expr := some (.ident "en") }
      , { port := "GCLK", expr := some (.ident "gclk_sub") } ] }

set_option maxRecDepth 2048 in
/-- **Negative Mutant Self-Tests (`<= std3`):** Proves in Lean's kernel that EVERY trust-boundary
defect (Reviews 3, 7, 11, 16) FAILS `auditPostPnrNetlistPure` loudly:
1. `u_sram.A_CLK` wired to `gclk_buf` (gated clock!) → FAIL
2. `u_sram.A_CLK` wired to `clk_inv` (inverted clock!) → FAIL
3. `u_sram.A_BIST_DIN[0]` tied to `hi1` (non-zero BIST!) → FAIL
4. Missing `bb_in__u_sram__A_BIST_CLK` constraint (silently dropped blackbox input!) → FAIL
5. `u_sram.A_DLY` tied to `lo0` (non-1 `A_DLY` `$stop` hazard!) → FAIL
6. `u_sram.A_DLY` driven by `and2_1` (`rst_gated`, glitch hazard!) → FAIL
7. `dfrbpq_1.RESET_B` tied to `hi1` (async reset defeated!) → FAIL
8. `dfrbpq_1.RESET_B` gated by `and2_1` (`rst_gated`) → FAIL
9. `dfrbpq_1.RESET_B` inverted via `inv_1` (`rst_inv`) → FAIL
10. 2-level cascaded ICG (`lgcp_1` feeding `lgcp_1`) → FAIL
11. Gated-bank FF wired directly to ungated `clk_buf` → FAIL
12. `sg13g2_dlhq_1` latch inserted (`zero-latch` bypass!) → FAIL
13. `sg13cmos5l_sdfbbp_1` with `SET_B` (`zero-SET_B` bypass!) → FAIL
14. ICG `.GATE` tied to `hi1` (`1'b1` dummy ungated ICG!) → FAIL
15. AON-bank FF wired to `u_icg_main` (`gclk_buf`) EVEN with `allowAonSubIcg = true` → FAIL
16. AON-bank FF + gated-bank FF sharing `u_icg_aon_sub` (`AON ⊥ Gated` violated!) → FAIL
17. Distinct AON sub-ICG `u_icg_aon_sub` rejected when `allowAonSubIcg = false`, accepted when
    `allowAonSubIcg = true`! -/
theorem audit_negative_mutants_all_rejected :
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (sramClkNet := "gclk_buf")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13cmos5l_" (sramClkNet := "clk_inv")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (bistDin0Net := "hi1")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_")
      (constraints := dropConstraint "bb_in__u_sram__A_BIST_CLK" tv0HarvardSramPinConstraints) =
      false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (aDlyNet := "lo0")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13cmos5l_" (aDlyNet := "rst_gated")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (dffRstNet := "hi1")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13cmos5l_" (dffRstNet := "rst_gated")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (dffRstNet := "rst_inv")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (gatedFfClkNet := "gclk2")
      (extraInsts :=
        [{ cellType := "sg13g2_lgcp_1", instName := "u_icg_bad"
         , conns :=
             [ { port := "CLK", expr := some (.ident "gclk_buf") }
             , { port := "GATE", expr := some (.ident "en") }
             , { port := "GCLK", expr := some (.ident "gclk2") } ] }])) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (gatedFfClkNet := "clk_buf")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_"
      (extraInsts :=
        [{ cellType := "sg13g2_dlhq_1", instName := "u_latch_bad"
         , conns :=
             [ { port := "D", expr := some (.ident "en") }
             , { port := "GATE", expr := some (.ident "hi1") }
             , { port := "Q", expr := some (.ident "q_latch") } ] }])) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13cmos5l_"
      (extraInsts :=
        [{ cellType := "sg13cmos5l_sdfbbp_1", instName := "u_ff_setb_bad"
         , conns :=
             [ { port := "CLK", expr := some (.ident "clk_buf") }
             , { port := "D", expr := some (.ident "en") }
             , { port := "SCD", expr := some (.ident "lo0") }
             , { port := "SCE", expr := some (.ident "lo0") }
             , { port := "Q", expr := some (.ident "q_setb") }
             , { port := "Q_N", expr := some (.ident "q_setb_n") }
             , { port := "RESET_B", expr := some (.ident "rst_buf") }
             , { port := "SET_B", expr := some (.ident "rst_buf") } ] }])) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (icgGateNet := "hi1")) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (aonFfClkNet := "gclk_buf"))
      (allowAonSubIcg := true) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_"
      (gatedFfClkNet := "gclk_sub") (aonFfClkNet := "gclk_sub")
      (extraInsts := [miniAonSubIcgInst "sg13g2_"]))
      (allowAonSubIcg := true) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (aonFfClkNet := "gclk_sub")
      (extraInsts := [miniAonSubIcgInst "sg13g2_"]))
      (allowAonSubIcg := false) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_" (aonFfClkNet := "gclk_sub")
      (extraInsts :=
        [{ cellType := "sg13g2_lgcp_1", instName := "_p0a_icg_main_b1_"
         , conns :=
             [ { port := "CLK", expr := some (.ident "clk_buf") }
             , { port := "GATE", expr := some (.ident "en") }
             , { port := "GCLK", expr := some (.ident "gclk_sub") } ] }]))
      (allowAonSubIcg := true) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13g2_")
      (rm := { entries := #[.goldBit 0 false], piConsts := [] }) = false ∧
    runMiniAudit (mkMiniPostPnrModule "sg13cmos5l_" (aonFfClkNet := "gclk_sub")
      (extraInsts := [miniAonSubIcgInst "sg13cmos5l_"]))
      (allowAonSubIcg := true) = true := by
  decide

/-- **Negative Mutant Self-Test (`<= std3`):** Blackbox `.inout` ports are explicitly rejected
(never silently classified as `bb_in__*`, closing Review 31 `HIGH-2`). -/
theorem audit_blackbox_inout_rejected :
    let badLib : CellLib :=
      ⟨fun nm =>
        if nm == "BB_INOUT" then
          some (.blackbox { ports := [{ name := "IO", dir := .inout, width := 1 }] })
        else ihpSg13AllLibPure.lookup nm⟩
    let m : NetlistModule :=
      { name := "mini_bb_io"
      , ports := ["clk", "io_p"]
      , decls :=
          [ { dir := some .input, range := none, name := "clk" }
          , { dir := some .output, range := none, name := "io_p" } ]
      , assigns := []
      , insts :=
          [{ cellType := "BB_INOUT", instName := "u_bb"
           , conns := [{ port := "IO", expr := some (.ident "io_p") }] }] }
    (match auditPostPnrNetlistPure m badLib [] [] 0 [] none none with
     | .error _ => true | .ok _ => false) = true := by
  decide

#assert_std3 nodup_of_checkListNodup
#assert_std3 subset_of_checkListSubset
#assert_std3 tracePureSignal_const_eq
#assert_std3 tracePureSignal_rootPort_eq
#assert_std3 tracePureSignal_icg_rejected
#assert_std3 tracePureSignal_gate_rejected
#assert_std3 audit_golden_sg13g2_and_cmos5l_pass
#assert_std3 audit_negative_mutants_all_rejected
#assert_std3 audit_blackbox_inout_rejected

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Verify.PostPnrStructuralAudit
