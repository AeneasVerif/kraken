/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC CSR Bus Building Blocks (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus`)

Clean Quartz V2 architectural building blocks for the `cram_axi` LiteX CSR fabric:
- `CsrBridgeFsm` (totalized 2-bit enum preserving silicon's code-3 self-loop) and `CsrBridge`
  (`21` FF, explicit `rst : .bool`, preserving `CsrTxn.re := rReady && arSel` and `wStrb != 0`).
- Paired `(offset, expr)` `CsrReadBank` combinator (`stepReadBankTable` / `stepReadBankTableDyn`).
- `CsrPulseReg` (`storage`, `re`, `fire`) and `csrStorage*` combinators (static & dynamic `bankId`).
- Generic `EventMgr` (`EventFlexState`, `EventMgrCsrState`) parameterized by width `w` and
  `zeroMask`, covering `irqarray0..19` and peripheral event managers.

Strictly RTL + `.Wf` / `*_rel` parametricity proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

/-! ## 1. Totalized Bridge FSM & Architectural CSR Bus Types (`quartz_enum!` / `quartz_struct!`) -/

public section

quartz_enum! (width := 2) CsrBridgeFsm where
  | idle      := 0
  | readRsp   := 1
  | writeRsp  := 2
  | reserved3 := 3

quartz_struct! CsrTxn where
  we    : BitVec 1
  re    : BitVec 1
  adr   : BitVec 16
  wdata : BitVec 32

quartz_struct! CsrBridgeState where
  axiliteState : CsrBridgeFsm
  lastWasRead  : BitVec 1
  awSel        : BitVec 1
  arSel        : BitVec 1
  awReqCnt     : BitVec 8
  arReqCnt     : BitVec 8

quartz_struct! CsrBusCore where
  awValid : BitVec 1
  wValid  : BitVec 1
  bReady  : BitVec 1
  arValid : BitVec 1
  rReady  : BitVec 1
  awAddr  : BitVec 30
  arAddr  : BitVec 30
  wStrb   : BitVec 4
  wData   : BitVec 32

quartz_struct! CsrAxilRsp where
  awReady : BitVec 1
  wReady  : BitVec 1
  bValid  : BitVec 1
  bResp   : BitVec 2
  arReady : BitVec 1
  rValid  : BitVec 1
  rResp   : BitVec 2
  rData   : BitVec 32

quartz_struct! CsrBridgeStepIn where
  rst  : BitVec 1
  st   : CsrBridgeState
  bus  : CsrBusCore
  datR : BitVec 32

quartz_struct! CsrBridgeStepOut where
  next : CsrBridgeState
  txn  : CsrTxn
  rsp  : CsrAxilRsp

end

@[expose] public section

/-- Architectural predicate excluding the unreachable code-3 state of `CsrBridgeFsm`. -/
def CsrBridgeFsm.isArch (s : CsrBridgeFsm) : Prop := s ≠ .reserved3

/-- Upper 14-bit address tag (`PA[31:18] = 0x3800`, i.e. `0xE000_0000..0xE003_FFFF`). -/
abbrev csrBaseTag : BitVec 14 := 0x3800#14

/-- Compose a 16-bit CSR address from a 6-bit bank ID and 10-bit register offset. -/
abbrev csrAddrVal (bank regOff : Nat) : Nat := ((bank &&& 0x3F) <<< 10) ||| (regOff &&& 0x3FF)

/-! ## 2. Parametric `CsrReadBank`, `CsrPulseReg` & `EventMgr` State Types -/

/-- Registered CSR readback bank state (`16` or `32` FF). -/
abbrev CsrReadBankState (outW : Nat) : QType := .struct "CsrReadBankState"
  [ ("datR", .bits outW) ]

/-- LiteX `CSRStorage` with registered 1-cycle write-pulse `re` strobe (`w + 1` FF). -/
abbrev CsrPulseReg (w : Nat) : QType := .struct "CsrPulseReg"
  [ ("storage", .bits w), ("re", .bool) ]

/-- LiteX `EventSourceFlex` `always_on` state (`2 * w` FF). -/
abbrev EventFlexState (w : Nat) : QType := .struct "EventFlexState"
  [ ("pending", .bits w), ("triggerD", .bits w) ]

/-- Generic LiteX `EventManager` CSR-side state (`5 * w + 2` FF; `82` FF for `w = 16`). -/
abbrev EventMgrCsrState (w : Nat) : QType := .struct "EventMgrCsrState"
  [ ("soft", CsrPulseReg w), ("edgeTriggered", .bits w), ("polarity", .bits w)
  , ("pendingWr", CsrPulseReg w), ("enable", .bits w) ]

/-- Exact bit-width & zero-padding checks for `CsrBridgeState` (`21` FF) and `EventMgr` (`114` FF at
  `w = 16`). -/
theorem csrBus_layout_checks :
    CsrBridgeState.qtype.size = 21 ∧ CsrBridgeState.qtype.hasNoPadding = true ∧
    CsrTxn.qtype.size = 50 ∧ CsrTxn.qtype.hasNoPadding = true ∧
    (CsrReadBankState 32).size = 32 ∧ (CsrReadBankState 32).hasNoPadding = true ∧
    (CsrReadBankState 16).size = 16 ∧ (CsrReadBankState 16).hasNoPadding = true ∧
    (CsrPulseReg 1).size = 2 ∧ (CsrPulseReg 1).hasNoPadding = true ∧
    (EventMgrCsrState 16).size = 82 ∧ (EventMgrCsrState 16).hasNoPadding = true ∧
    (EventFlexState 16).size = 32 ∧ (EventFlexState 16).hasNoPadding = true := by
  decide

/-! ## 3. Tier-1 Leaf Combinators (`QExpr`): CSR Hits, Storage, PulseReg & EventFlex -/

section LeafCombinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Extract lowest `w` bits of an `n`-bit expression. -/
abbrev qLoBits {n : Nat} (w : Nat) (x : QExpr var fn (.bits n)) : QExpr var fn (.bits w) :=
  .unop (.slice 0 w) x

/-- CSR write hit at static `(bank, regOff)`. -/
abbrev csrHit (txn : QExpr var fn CsrTxn.qtype) (bank regOff : Nat) : QExpr var fn .bool :=
  (quartz| ($txn).we && (($txn).adr == $(csrAddrVal bank regOff)#16))

/-- CSR write hit at dynamic 6-bit `bank` and static `regOff`. -/
abbrev csrHitDyn (txn : QExpr var fn CsrTxn.qtype) (bank : QExpr var fn (.bits 6)) (regOff : Nat) :
    QExpr var fn .bool :=
  (quartz| ($txn).we && (($txn).adr == ($bank ++ $regOff#10)))

/-- CSR read-enable hit at static `(bank, regOff)`. -/
abbrev csrHitRe (txn : QExpr var fn CsrTxn.qtype) (bank regOff : Nat) : QExpr var fn .bool :=
  (quartz| ($txn).re && (($txn).adr == $(csrAddrVal bank regOff)#16))

/-- CSR read-enable hit at dynamic 6-bit `bank` and static `regOff`. -/
abbrev csrHitReDyn (txn : QExpr var fn CsrTxn.qtype) (bank : QExpr var fn (.bits 6)) (regOff
  : Nat) :
    QExpr var fn .bool :=
  (quartz| ($txn).re && (($txn).adr == ($bank ++ $regOff#10)))

/-- LiteX `CSRStorage` next-state with explicit `rst` and parametric reset value `init`. -/
abbrev csrStorageInit (init : Nat) {w : Nat} (rst : QExpr var fn .bool)
    (txn : QExpr var fn CsrTxn.qtype) (bank regOff : Nat) (cur : QExpr var fn (.bits w)) :
    QExpr var fn (.bits w) :=
  (quartz| if $rst then $init#w
           else if $(csrHit txn bank regOff) then $(qLoBits w (quartz| ($txn).wdata))
           else $cur)

/-- LiteX `CSRStorage` next-state resetting to `0` (static `bank`). -/
abbrev csrStorage {w : Nat} (rst : QExpr var fn .bool)
    (txn : QExpr var fn CsrTxn.qtype) (bank regOff : Nat) (cur : QExpr var fn (.bits w)) :
    QExpr var fn (.bits w) :=
  csrStorageInit 0 rst txn bank regOff cur

/-- LiteX `CSRStorage` next-state resetting to `0` (dynamic `bank`). -/
abbrev csrStorageDyn {w : Nat} (rst : QExpr var fn .bool)
    (txn : QExpr var fn CsrTxn.qtype) (bank : QExpr var fn (.bits 6)) (regOff : Nat)
    (cur : QExpr var fn (.bits w)) : QExpr var fn (.bits w) :=
  (quartz| if $rst then 0#w
           else if $(csrHitDyn txn bank regOff) then $(qLoBits w (quartz| ($txn).wdata))
           else $cur)

/-- Gate a `CsrPulseReg` value by its 1-cycle write-pulse strobe `re`. -/
abbrev csrPulseRegMask {w : Nat} (r : QExpr var fn (CsrPulseReg w)) : QExpr var fn (.bits w) :=
  (quartz| if ($r).re then ($r).storage else 0#w)

/-- 1-bit `CsrPulseReg` fire predicate (`re && storage`). -/
abbrev csrPulseRegFire (r : QExpr var fn (CsrPulseReg 1)) : QExpr var fn .bool :=
  (quartz| ($r).re && ($r).storage)

/-- EventManager interrupt output `((pending &&& enable) != 0)`. -/
abbrev eventIrqOut {w : Nat} (pend en : QExpr var fn (.bits w)) : QExpr var fn .bool :=
  (quartz| ($pend &&& $en) != 0#w)

/-- Saturating 8-bit up/down counter with explicit `rst` (used by `CsrBridge` request counters). -/
abbrev stepSatUpDown8 (rst inc dec : QExpr var fn .bool) (cnt : QExpr var fn (.bits 8)) :
    QExpr var fn (.bits 8) :=
  (quartz| if $rst then 0#8
           else if $inc && $dec then $cnt
           else if $inc && ($cnt != 255#8) then $cnt + 1#8
           else if $dec && ($cnt != 0#8) then $cnt - 1#8
           else $cnt)

end LeafCombinators

/-! ## 4. Tier-2 Combinators (`QEExpr`): `CsrPulseReg`, Paired `CsrReadBank` & `EventMgr` -/

/-- Update a `CsrPulseReg w` on dynamic 6-bit `bank` with explicit `rst`. -/
def stepCsrPulseRegDyn {w : Nat} {var fn}
    (rst : QExpr var fn .bool) (txn : QExpr var fn CsrTxn.qtype)
    (bank : QExpr var fn (.bits 6)) (regOff : Nat)
    (cur : QExpr var fn (CsrPulseReg w)) : QEExpr var fn (CsrPulseReg w) :=
  (quartz|
    let rst := $rst; let txn := $txn; let bank := $bank; let cur := $cur
    let hit := $csrHitDyn(txn, bank, regOff)
    { storage := if rst then 0#w else if hit then $(qLoBits w (quartz| txn.wdata)) else cur.storage,
      re      := if rst then false else hit : CsrPulseReg w })

/-- Update a `CsrPulseReg w` on static `bank` with explicit `rst`. -/
def stepCsrPulseReg {w : Nat} {var fn}
    (rst : QExpr var fn .bool) (txn : QExpr var fn CsrTxn.qtype)
    (bank regOff : Nat) (cur : QExpr var fn (CsrPulseReg w)) : QEExpr var fn (CsrPulseReg w) :=
  (quartz|
    let rst := $rst; let txn := $txn; let cur := $cur
    let hit := $csrHit(txn, bank, regOff)
    { storage := if rst then 0#w else if hit then $(qLoBits w (quartz| txn.wdata)) else cur.storage,
      re      := if rst then false else hit : CsrPulseReg w })

/-- Paired `(offset, expr)` entry for table-driven CSR readback banks. -/
structure ReadBankEntry (var : QType → Type) (fn : QType → QType → Type) where
  off  : Nat
  w    : Nat
  expr : QExpr var fn (.bits w)

/-- Convenience constructor for a `ReadBankEntry`. -/
abbrev rbEntry {var fn} {w : Nat} (off : Nat) (expr : QExpr var fn (.bits w)) :
    ReadBankEntry var fn :=
  ⟨off, w, expr⟩

/-- Combinational readback mux over paired `(offset, expr)` entries. -/
def muxReadBankTable {outW : Nat} {var fn} (adr10 : QExpr var fn (.bits 10)) :
    List (ReadBankEntry var fn) → QExpr var fn (.bits outW)
  | [] => (quartz| 0#outW)
  | e :: rest =>
    (quartz| if $adr10 == $(e.off)#10 then zext(outW, $(e.expr))
             else $(muxReadBankTable adr10 rest))

/-- Registered CSR readback bank step with dynamic 6-bit `bankId` and paired `(offset, expr)` table.
-/
def stepReadBankTableDyn {outW : Nat} {var fn}
    (bankId : QExpr var fn (.bits 6))
    (st : QExpr var fn (CsrReadBankState outW))
    (adr : QExpr var fn (.bits 16))
    (entries : List (ReadBankEntry var fn)) :
    QEExpr var fn (.pair (CsrReadBankState outW) (.bits outW)) :=
  (quartz|
    let bankId := $bankId; let st := $st; let adr := $adr
    let muxVal := $(muxReadBankTable (quartz| adr[9:0]) entries)
    let nextDat := if adr[15:10] == bankId then muxVal else 0#outW
    let rb' : CsrReadBankState outW := { datR := nextDat }
    (rb', st.datR))

/-- Registered CSR readback bank step with static `bankId` and paired `(offset, expr)` table. -/
def stepReadBankTable {outW : Nat} {var fn}
    (bankId : Nat)
    (st : QExpr var fn (CsrReadBankState outW))
    (adr : QExpr var fn (.bits 16))
    (entries : List (ReadBankEntry var fn)) :
    QEExpr var fn (.pair (CsrReadBankState outW) (.bits outW)) :=
  stepReadBankTableDyn (quartz| $bankId#6) st adr entries

/-- LiteX `EventSourceFlex` step (`pending`, `triggerD`) with explicit `rst` and ANF sharing. -/
def stepEventFlex {w : Nat} {var fn}
    (rst : QExpr var fn .bool)
    (edgeMask polMask softSet clrMask sig : QExpr var fn (.bits w))
    (st : QExpr var fn (EventFlexState w)) : QEExpr var fn (EventFlexState w) :=
  (quartz|
    let rst := $rst; let edgeV := $edgeMask; let polV := $polMask
    let softV := $softSet; let clrV := $clrMask; let sigV := $sig; let st := $st
    let trigD := st.triggerD
    let rise := (polV &&& sigV) &&& ~~~trigD
    let fall := (~~~polV &&& ~~~sigV) &&& trigD
    let hwSet := (edgeV &&& (rise ||| fall)) ||| (~~~edgeV &&& sigV)
    { pending  := if rst then 0#w else (hwSet ||| softV) ||| (st.pending &&& ~~~clrV),
      triggerD := if rst then 0#w else sigV : EventFlexState w })

/-- Generic `EventMgr` CSR-side step (`aclk↑`, dynamic 6-bit `bankId`, explicit `rst`). -/
def stepEventMgrCsrDyn {w : Nat} {var fn}
    (rst : QExpr var fn .bool) (bankId : QExpr var fn (.bits 6))
    (csr : QExpr var fn (EventMgrCsrState w)) (txn : QExpr var fn CsrTxn.qtype) :
    QEExpr var fn (EventMgrCsrState w) :=
  (quartz|
    let rst := $rst; let bankId := $bankId; let csr := $csr; let txn := $txn
    let soft' :=
      $(stepCsrPulseRegDyn (quartz| rst) (quartz| txn) (quartz| bankId) 0 (quartz| csr.soft))
    let pend' :=
      $(stepCsrPulseRegDyn (quartz| rst) (quartz| txn) (quartz| bankId) 4 (quartz| csr.pendingWr))
    { soft          := soft',
      edgeTriggered := $csrStorageDyn(rst, txn, bankId, 1, csr.edgeTriggered),
      polarity      := $csrStorageDyn(rst, txn, bankId, 2, csr.polarity),
      pendingWr     := pend',
      enable        := $csrStorageDyn(rst, txn, bankId, 5, csr.enable) : EventMgrCsrState w })

/-- Generic `EventMgr` AON-side step (`always_on↑`, dynamic `zeroMask`, explicit `rst`). -/
def stepEventMgrAon {w : Nat} {var fn}
    (rst : QExpr var fn .bool) (zeroMask : QExpr var fn (.bits w))
    (csr : QExpr var fn (EventMgrCsrState w)) (aon : QExpr var fn (EventFlexState w))
    (rawIrqs : QExpr var fn (.bits w)) : QEExpr var fn (EventFlexState w) :=
  (quartz|
    let rst := $rst; let zeroMask := $zeroMask; let csr := $csr; let aon := $aon;
      let rawIrqs := $rawIrqs
    let effIrqs := rawIrqs &&& ~~~zeroMask
    let softSet := $csrPulseRegMask(csr.soft)
    let clrMask := $csrPulseRegMask(csr.pendingWr)
    $(stepEventFlex (quartz| rst) (quartz| csr.edgeTriggered) (quartz| csr.polarity)
        (quartz| softSet) (quartz| clrMask) (quartz| effIrqs) (quartz| aon)))

/-- Generic `EventMgr` live status word (offset 3: `(rawIrqs & ~zeroMask) | softPulse`). -/
abbrev eventMgrStatus {w : Nat} {var fn}
    (zeroMask : QExpr var fn (.bits w)) (csr : QExpr var fn (EventMgrCsrState w))
    (rawIrqs : QExpr var fn (.bits w)) : QExpr var fn (.bits w) :=
  (quartz| ($rawIrqs &&& ~~~$zeroMask) ||| $(csrPulseRegMask (quartz| ($csr).soft)))

/-- Generic `EventMgr` interrupt output (`(pending & enable) != 0`). -/
abbrev eventMgrIrqOut {w : Nat} {var fn}
    (csr : QExpr var fn (EventMgrCsrState w)) (aon : QExpr var fn (EventFlexState w)) :
    QExpr var fn .bool :=
  eventIrqOut (quartz| ($aon).pending) (quartz| ($csr).enable)

/-- Paired `(offset, expr)` readback table for a generic `EventMgr` bank (`offsets 0..5`). -/
def eventMgrReadEntries {w : Nat} {var fn}
    (zeroMask : QExpr var fn (.bits w))
    (csr : QExpr var fn (EventMgrCsrState w))
    (aon : QExpr var fn (EventFlexState w))
    (rawIrqs : QExpr var fn (.bits w)) : List (ReadBankEntry var fn) :=
  [ rbEntry 0 (quartz| ($csr).soft.storage)
  , rbEntry 1 (quartz| ($csr).edgeTriggered)
  , rbEntry 2 (quartz| ($csr).polarity)
  , rbEntry 3 (eventMgrStatus zeroMask csr rawIrqs)
  , rbEntry 4 (quartz| ($aon).pending)
  , rbEntry 5 (quartz| ($csr).enable) ]

/-! ## 5. Tier-2/3 `CsrBridge` (`21` FF, Explicit `rst`, Preserving Silicon Quirks) -/

/-- Pure Quartz V2 step for the `21`-FF AXI4-Lite → LiteX CSR bridge (`socbushandler` +
`axilite2csr`).

Preserves silicon semantics verbatim (Spec §5):
  - `CsrBridgeFsm.reserved3` self-loops when idle and accepts new read/write requests identically to
  `idle`.
- `CsrTxn.re := bus.rReady && sel1` (ungated by `state == readRsp`).
- `CsrTxn.we := sWV && wReady && (bus.wStrb != 0#4)`.
-/
def stepCsrBridgeCore {var fn}
    (rst : QExpr var fn .bool)
    (st : QExpr var fn CsrBridgeState.qtype)
    (bus : QExpr var fn CsrBusCore.qtype)
    (datR : QExpr var fn (.bits 32)) :
    QEExpr var fn CsrBridgeStepOut.qtype :=
  (quartz|
    let rst := $rst; let st := $st; let bus := $bus; let datR := $datR
    let axSt := st.axiliteState; let lastRd := st.lastWasRead
    let cnt0 := st.awReqCnt; let cnt1 := st.arReqCnt
    let awAddr := bus.awAddr; let arAddr := bus.arAddr
    let sel0 := if cnt0 == 0#8 then awAddr[29:16] == const(csrBaseTag) else st.awSel
    let sel1 := if cnt1 == 0#8 then arAddr[29:16] == const(csrBaseTag) else st.arSel
    let sAwV := bus.awValid && sel0; let sWV := bus.wValid && sel0; let sBR := bus.bReady && sel0
    let sArV := bus.arValid && sel1; let sRR := bus.rReady && sel1
    let doWrite := if sAwV && sArV then lastRd else sAwV
    let doRead  := if sAwV && sArV then !lastRd else sArV
    let isSt1 := axSt == CsrBridgeFsm.readRsp
    let isSt2 := axSt == CsrBridgeFsm.writeRsp
    let isSt0 := !(isSt1 || isSt2)
    let wReady  := isSt0 && doWrite && sWV
    let arReady := isSt0 && !doWrite && doRead
    let nxtAxSt :=
      if rst then CsrBridgeFsm.idle
      else match axSt with
        | CsrBridgeFsm.readRsp  => if sRR then CsrBridgeFsm.idle else axSt
        | CsrBridgeFsm.writeRsp => if sBR then CsrBridgeFsm.idle else axSt
        | _ => if doWrite && sWV then CsrBridgeFsm.writeRsp
               else if !doWrite && doRead then CsrBridgeFsm.readRsp
               else axSt
    let nxtLastRd := if rst then false else if isSt1 then true else if isSt2 then false else lastRd
    let cnt0' := $stepSatUpDown8(rst, sAwV && wReady, isSt2 && sBR, cnt0)
    let cnt1' := $stepSatUpDown8(rst, sArV && arReady, isSt1 && sRR, cnt1)
    let csrWe  := sWV && wReady && (bus.wStrb != 0#4)
    let csrAdr := if isSt1 then arAddr[15:0]
                  else if isSt2 then 0#16
                  else if doWrite then awAddr[15:0]
                  else if doRead then arAddr[15:0]
                  else 0#16
    let br' : CsrBridgeState.qtype := {
      axiliteState := nxtAxSt, lastWasRead := nxtLastRd,
      awSel := if rst then false else sel0, arSel := if rst then false else sel1,
      awReqCnt := cnt0', arReqCnt := cnt1'
    }
    let txn : CsrTxn.qtype := { we := csrWe, re := sRR, adr := csrAdr, wdata := bus.wData }
    let rVal := isSt1 && sel1
    let rsp : CsrAxilRsp.qtype := {
      awReady := wReady, wReady := wReady, bValid := isSt2 && sel0, bResp := 0#2,
      arReady := arReady, rValid := rVal, rResp := 0#2,
      rData := if rVal then datR else 0#32
    }
    { next := br', txn := txn, rsp := rsp : CsrBridgeStepOut.qtype })

/-- Tier-3 `QFns` kernel for `CsrBridge` (`21` FF), reusable via `let fn` / `bindQFns`. -/
def csrBridgeFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn CsrBridgeStepIn.qtype CsrBridgeStepOut.qtype :=
  (quartz|
    fn stepCsrBridge (arg : CsrBridgeStepIn.qtype) : CsrBridgeStepOut.qtype :=
      $(stepCsrBridgeCore (quartz| arg.rst) (quartz| arg.st) (quartz| arg.bus) (quartz| arg.datR)))

/-! ## 6. Parametricity (`*_rel`) & `.Wf` Theorems (`<= std3`) -/

/-- Element-wise parametricity relation for paired `(offset, expr)` readback entries. -/
inductive ReadBankEntryRel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (Γv : QVarCtx var1 var2) (Γf : QFnCtx fn1 fn2) :
    ReadBankEntry var1 fn1 → ReadBankEntry var2 fn2 → Prop where
  | mk {off w : Nat} {e1 : QExpr var1 fn1 (.bits w)} {e2 : QExpr var2 fn2 (.bits w)} :
      QExprRel Γv Γf e1 e2 → ReadBankEntryRel Γv Γf ⟨off, w, e1⟩ ⟨off, w, e2⟩

/-- List-level parametricity relation for paired `(offset, expr)` readback tables. -/
inductive ReadBankEntriesRel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (Γv : QVarCtx var1 var2) (Γf : QFnCtx fn1 fn2) :
    List (ReadBankEntry var1 fn1) → List (ReadBankEntry var2 fn2) → Prop where
  | nil : ReadBankEntriesRel Γv Γf [] []
  | cons {e1 e2 es1 es2} :
      ReadBankEntryRel Γv Γf e1 e2 → ReadBankEntriesRel Γv Γf es1 es2 →
      ReadBankEntriesRel Γv Γf (e1 :: es1) (e2 :: es2)

section RelLemmas
variable {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
variable {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}

theorem muxReadBankTable_rel {outW : Nat}
    {a1 : QExpr var1 fn1 (.bits 10)} {a2 : QExpr var2 fn2 (.bits 10)}
    {es1 : List (ReadBankEntry var1 fn1)} {es2 : List (ReadBankEntry var2 fn2)}
    (ha : QExprRel Γv Γf a1 a2) (hes : ReadBankEntriesRel Γv Γf es1 es2) :
    QExprRel Γv Γf (muxReadBankTable (outW := outW) a1 es1)
                   (muxReadBankTable (outW := outW) a2 es2) := by
  induction hes with
  | nil => exact .const _
  | cons h _ ih =>
    cases h with
    | mk he =>
      dsimp only [muxReadBankTable]
      exact .ite (.binop .eqBits ha (.const _)) (.unop (.resize false) he) ih

theorem stepReadBankTableDyn_rel {outW : Nat}
    {b1 : QExpr var1 fn1 (.bits 6)} {b2 : QExpr var2 fn2 (.bits 6)}
    {s1 : QExpr var1 fn1 (CsrReadBankState outW)} {s2 : QExpr var2 fn2 (CsrReadBankState outW)}
    {a1 : QExpr var1 fn1 (.bits 16)} {a2 : QExpr var2 fn2 (.bits 16)}
    {es1 : List (ReadBankEntry var1 fn1)} {es2 : List (ReadBankEntry var2 fn2)}
    (hb : QExprRel Γv Γf b1 b2) (hs : QExprRel Γv Γf s1 s2) (ha : QExprRel Γv Γf a1 a2)
    (hes : ReadBankEntriesRel Γv Γf es1 es2) :
    QEExprRel Γv Γf (stepReadBankTableDyn b1 s1 a1 es1)
                    (stepReadBankTableDyn b2 s2 a2 es2) := by
  unfold stepReadBankTableDyn
  refine .letE _ hb fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (ha.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ => ?_
  refine .letE _ (muxReadBankTable_rel (outW := outW) (by quartz_wf) (by
    induction hes with
    | nil => exact .nil
    | cons h _ ih =>
      cases h with
      | mk he =>
        exact .cons (.mk (he.mono (fun _ h => .tail _ (.tail _ (.tail _ h)))
          (fun _ h => h))) ih)) fun _ _ => ?_
  quartz_wf

theorem stepReadBankTable_rel {outW : Nat} (bankId : Nat)
    {s1 : QExpr var1 fn1 (CsrReadBankState outW)} {s2 : QExpr var2 fn2 (CsrReadBankState outW)}
    {a1 : QExpr var1 fn1 (.bits 16)} {a2 : QExpr var2 fn2 (.bits 16)}
    {es1 : List (ReadBankEntry var1 fn1)} {es2 : List (ReadBankEntry var2 fn2)}
    (hs : QExprRel Γv Γf s1 s2) (ha : QExprRel Γv Γf a1 a2)
    (hes : ReadBankEntriesRel Γv Γf es1 es2) :
    QEExprRel Γv Γf (stepReadBankTable bankId s1 a1 es1)
                    (stepReadBankTable bankId s2 a2 es2) :=
  stepReadBankTableDyn_rel (.const _) hs ha hes

theorem stepCsrPulseRegDyn_rel {w : Nat} (regOff : Nat)
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {t1 : QExpr var1 fn1 CsrTxn.qtype} {t2 : QExpr var2 fn2 CsrTxn.qtype}
    {b1 : QExpr var1 fn1 (.bits 6)} {b2 : QExpr var2 fn2 (.bits 6)}
    {c1 : QExpr var1 fn1 (CsrPulseReg w)} {c2 : QExpr var2 fn2 (CsrPulseReg w)}
    (hr : QExprRel Γv Γf r1 r2) (ht : QExprRel Γv Γf t1 t2)
    (hb : QExprRel Γv Γf b1 b2) (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (stepCsrPulseRegDyn r1 t1 b1 regOff c1)
                    (stepCsrPulseRegDyn r2 t2 b2 regOff c2) := by
  unfold stepCsrPulseRegDyn
  refine .letE _ hr fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

theorem stepCsrPulseReg_rel {w : Nat} (bank regOff : Nat)
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {t1 : QExpr var1 fn1 CsrTxn.qtype} {t2 : QExpr var2 fn2 CsrTxn.qtype}
    {c1 : QExpr var1 fn1 (CsrPulseReg w)} {c2 : QExpr var2 fn2 (CsrPulseReg w)}
    (hr : QExprRel Γv Γf r1 r2) (ht : QExprRel Γv Γf t1 t2) (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (stepCsrPulseReg r1 t1 bank regOff c1)
                    (stepCsrPulseReg r2 t2 bank regOff c2) := by
  unfold stepCsrPulseReg
  refine .letE _ hr fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

theorem stepEventFlex_rel {w : Nat}
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {e1 p1 sf1 cl1 sg1 : QExpr var1 fn1 (.bits w)}
    {e2 p2 sf2 cl2 sg2 : QExpr var2 fn2 (.bits w)}
    {s1 : QExpr var1 fn1 (EventFlexState w)} {s2 : QExpr var2 fn2 (EventFlexState w)}
    (hr : QExprRel Γv Γf r1 r2) (he : QExprRel Γv Γf e1 e2) (hp : QExprRel Γv Γf p1 p2)
    (hsf : QExprRel Γv Γf sf1 sf2) (hcl : QExprRel Γv Γf cl1 cl2)
    (hsg : QExprRel Γv Γf sg1 sg2) (hs : QExprRel Γv Γf s1 s2) :
    QEExprRel Γv Γf (stepEventFlex r1 e1 p1 sf1 cl1 sg1 s1)
                    (stepEventFlex r2 e2 p2 sf2 cl2 sg2 s2) := by
  unfold stepEventFlex
  refine .letE _ hr fun _ _ =>
    .letE _ (he.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hp.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hsf.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hcl.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hsg.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hs.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

theorem stepEventMgrCsrDyn_rel {w : Nat}
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {b1 : QExpr var1 fn1 (.bits 6)} {b2 : QExpr var2 fn2 (.bits 6)}
    {c1 : QExpr var1 fn1 (EventMgrCsrState w)} {c2 : QExpr var2 fn2 (EventMgrCsrState w)}
    {t1 : QExpr var1 fn1 CsrTxn.qtype} {t2 : QExpr var2 fn2 CsrTxn.qtype}
    (hr : QExprRel Γv Γf r1 r2) (hb : QExprRel Γv Γf b1 b2)
    (hc : QExprRel Γv Γf c1 c2) (ht : QExprRel Γv Γf t1 t2) :
    QEExprRel Γv Γf (stepEventMgrCsrDyn r1 b1 c1 t1)
                    (stepEventMgrCsrDyn r2 b2 c2 t2) := by
  unfold stepEventMgrCsrDyn stepCsrPulseRegDyn
  refine .letE _ hr fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

theorem stepEventMgrAon_rel {w : Nat}
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {z1 : QExpr var1 fn1 (.bits w)} {z2 : QExpr var2 fn2 (.bits w)}
    {c1 : QExpr var1 fn1 (EventMgrCsrState w)} {c2 : QExpr var2 fn2 (EventMgrCsrState w)}
    {a1 : QExpr var1 fn1 (EventFlexState w)} {a2 : QExpr var2 fn2 (EventFlexState w)}
    {i1 : QExpr var1 fn1 (.bits w)} {i2 : QExpr var2 fn2 (.bits w)}
    (hr : QExprRel Γv Γf r1 r2) (hz : QExprRel Γv Γf z1 z2)
    (hc : QExprRel Γv Γf c1 c2) (ha : QExprRel Γv Γf a1 a2) (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (stepEventMgrAon r1 z1 c1 a1 i1)
                    (stepEventMgrAon r2 z2 c2 a2 i2) := by
  unfold stepEventMgrAon stepEventFlex
  refine .letE _ hr fun _ _ =>
    .letE _ (hz.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (ha.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hi.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ => ?_
  quartz_wf

theorem eventMgrReadEntries_rel {w : Nat}
    {z1 : QExpr var1 fn1 (.bits w)} {z2 : QExpr var2 fn2 (.bits w)}
    {c1 : QExpr var1 fn1 (EventMgrCsrState w)} {c2 : QExpr var2 fn2 (EventMgrCsrState w)}
    {a1 : QExpr var1 fn1 (EventFlexState w)} {a2 : QExpr var2 fn2 (EventFlexState w)}
    {i1 : QExpr var1 fn1 (.bits w)} {i2 : QExpr var2 fn2 (.bits w)}
    (hz : QExprRel Γv Γf z1 z2) (hc : QExprRel Γv Γf c1 c2)
    (ha : QExprRel Γv Γf a1 a2) (hi : QExprRel Γv Γf i1 i2) :
    ReadBankEntriesRel Γv Γf
      (eventMgrReadEntries z1 c1 a1 i1) (eventMgrReadEntries z2 c2 a2 i2) :=
  .cons (.mk (.get _ (.get _ hc (.const _)) (.const _))) <|
  .cons (.mk (.get _ hc (.const _))) <|
  .cons (.mk (.get _ hc (.const _))) <|
  .cons (.mk (.binop .or (.binop .and hi (.unop .not hz))
    (.ite (.get _ (.get _ hc (.const _)) (.const _))
      (.get _ (.get _ hc (.const _)) (.const _)) (.const _)))) <|
  .cons (.mk (.get _ ha (.const _))) <|
  .cons (.mk (.get _ hc (.const _))) .nil

theorem stepCsrBridgeCore_rel
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {s1 : QExpr var1 fn1 CsrBridgeState.qtype} {s2 : QExpr var2 fn2 CsrBridgeState.qtype}
    {b1 : QExpr var1 fn1 CsrBusCore.qtype} {b2 : QExpr var2 fn2 CsrBusCore.qtype}
    {d1 : QExpr var1 fn1 (.bits 32)} {d2 : QExpr var2 fn2 (.bits 32)}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2)
    (hb : QExprRel Γv Γf b1 b2) (hd : QExprRel Γv Γf d1 d2) :
    QEExprRel Γv Γf (stepCsrBridgeCore r1 s1 b1 d1) (stepCsrBridgeCore r2 s2 b2 d2) := by
  unfold stepCsrBridgeCore
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hd.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf

end RelLemmas

theorem csrBridgeFn_wf : QFns.Wf csrBridgeFn := by
  unfold csrBridgeFn stepCsrBridgeCore; quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
