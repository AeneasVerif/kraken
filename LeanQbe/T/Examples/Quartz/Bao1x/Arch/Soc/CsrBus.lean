/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC CSR Bus Building Blocks (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus`)

Clean Quartz architectural building blocks for the `cram_axi` LiteX CSR fabric:
- `CsrBridgeFsm` (totalized 2-bit enum preserving silicon's code-3 self-loop) and `CsrBridge`
  (`21` FF, explicit `rst:.bool`, preserving `CsrTxn.re:= rReady && arSel` and `wStrb != 0`).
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
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes

/-! ## 1. Architectural CSR Bus Types (`quartz_struct!`, using `AxiTypes.CsrBridgeFsm`) -/

public section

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

-- Upper 14-bit address tag (`PA[31:18] = 0x3800`, i.e. `0xE000_0000..0xE003_FFFF`),
-- re-exported from `AddrMap.csrBaseTag`.
export LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap (csrBaseTag)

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

/-- Pure Quartz step for the `21`-FF AXI4-Lite → LiteX CSR bridge (`socbushandler` +
`axilite2csr`).

Preserves silicon semantics verbatim:
  - `CsrBridgeFsm.reserved3` self-loops when idle and accepts new read/write requests identically to
  `idle`.
- `CsrTxn.re:= bus.rReady && sel1` (ungated by `state == readRsp`).
- `CsrTxn.we:= sWV && wReady && (bus.wStrb != 0#4)`.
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
    let br' : CsrBridgeState := {
      axiliteState := nxtAxSt, lastWasRead := nxtLastRd,
      awSel := if rst then false else sel0, arSel := if rst then false else sel1,
      awReqCnt := cnt0', arReqCnt := cnt1'
    }
    let txn : CsrTxn := { we := csrWe, re := sRR, adr := csrAdr, wdata := bus.wData }
    let rVal := isSt1 && sel1
    let rsp : CsrAxilRsp := {
      awReady := wReady, wReady := wReady, bValid := isSt2 && sel0, bResp := 0#2,
      arReady := arReady, rValid := rVal, rResp := 0#2,
      rData := if rVal then datR else 0#32
    }
    { next := br', txn := txn, rsp := rsp : CsrBridgeStepOut })

/-- Tier-3 `QFns` kernel for `CsrBridge` (`21` FF), reusable via `let fn` / `bindQFns`. -/
def csrBridgeFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn CsrBridgeStepIn.qtype CsrBridgeStepOut.qtype :=
  (quartz|
    fn stepCsrBridge (arg : CsrBridgeStepIn.qtype) : CsrBridgeStepOut.qtype :=
      $(stepCsrBridgeCore (quartz| arg.rst) (quartz| arg.st) (quartz| arg.bus) (quartz| arg.datR)))

/-! ## 6. `.Wf` Theorems (`<= std3`) -/

theorem csrBridgeFn_wf : QFns.Wf csrBridgeFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
