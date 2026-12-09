/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Sv32 MMU V2: ITLB + DTLB + PTW (`831` FF)
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu`)

Clean Stage-2/3 Quartz V2 architectural specification for the `831`-flop Sv32 MMU
(`itlb` `379` + `dtlb` `379` + `ptw` `73`; `satp`/`mstatus` owned by `CsrTrap` per Spec v2 §4):

- **Totalized `quartz_enum!`s (Decision 8):** `PtwState` (`idle..l0Rsp`, `reserved5..7`) and
  `PrivMode` (`user`, `supervisor`, `reserved2`, `machine`) with `isArch` predicates and
  bijective `toQ`/`ofQ`.
- **Zero `Bool`-dependent return/field types (Decision 18):**
  - `Sv32PteLite` (`25`b), `PtwRsp` (`28`b), `Sv32Tag` (`22`b), `TlbWay` (`47`b),
    `TlbBankState` (`QVec TlbWay 8` + `entryToReplace` = `379` FF), `PtwStateRec` (`73` FF),
    `MmuState` (`831` FF, `hasNoPadding = true`).
  - Unified `tlbMatch` (OR-of-indices way selection per Spec §5) + `sv32Translate` + `itlbRsp` +
    `dtlbRsp` (using `AddrMap.isIoRangeHi3`).
- **Post-Latch Sv32 Fault Classifiers (Decision 17):** `itlbFault` and `dtlbFault` owned here so
  100% of Sv32 translation + fault semantics lives in one file.
- **4-Wave Composition Exports:** Wave-1 `mmuLookup` (`itlb`, `dtlb`, `ptwCmdAddr`, `ptwCmdValid`)
  and Wave-4 `mmuNext` (explicit `rst : .bool`, `match`-based PTW FSM preserving `reserved5..7`
  in `l0Rsp` arm and ungated `doRefill` per Spec §5).

Strictly RTL + `.Wf` + dimension/noPadding proofs only (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap

public section

/-! ## 1. Totalized Sv32 Enumerations (`quartz_enum!`, Decision 8) -/

-- Totalized RISC-V privilege levels (`reserved2` totalizes the 2-bit encoding).
quartz_enum! (width := 2) PrivMode where
  | user       := 0
  | supervisor := 1
  | reserved2  := 2
  | machine    := 3

-- Totalized Sv32 Page-Table Walker FSM state (`reserved5..7` totalize the 3-bit encoding).
quartz_enum! (width := 3) PtwState where
  | idle      := 0
  | l1Cmd     := 1
  | l1Rsp     := 2
  | l0Cmd     := 3
  | l0Rsp     := 4
  | reserved5 := 5
  | reserved6 := 6
  | reserved7 := 7

/-! ## 2. Sv32 MMU State & IO Schemas (`831` FF, `quartz_struct!`, `QVec`) -/

-- 25-bit Sv32 PTE subset latched by PTW (`[24:15]=ppn1, [14:5]=ppn0, [4:0]=U,X,W,R,V`).
quartz_struct! Sv32PteLite where
  ppn1 : BitVec 10
  ppn0 : BitVec 10
  u    : BitVec 1
  x    : BitVec 1
  w    : BitVec 1
  r    : BitVec 1
  v    : BitVec 1

-- 28-bit staged PTW memory-response bundle.
quartz_struct! PtwRsp where
  valid : BitVec 1
  error : BitVec 1
  redo  : BitVec 1
  pte   : Sv32PteLite

-- 22-bit Sv32 TLB tag (`valid, superPage, vpn1, vpn0`).
quartz_struct! Sv32Tag where
  valid     : BitVec 1
  superPage : BitVec 1
  vpn1      : BitVec 10
  vpn0      : BitVec 10

-- 47-bit Sv32 TLB way entry (`tag` + physical PPN + R/W/X/U/exception flags).
quartz_struct! TlbWay where
  tag          : Sv32Tag
  ppn1         : BitVec 10
  ppn0         : BitVec 10
  allowRead    : BitVec 1
  allowWrite   : BitVec 1
  allowExecute : BitVec 1
  allowUser    : BitVec 1
  exception    : BitVec 1

-- 379-FF 8-way TLB bank state (`8 × 47` ways + `3`-bit round-robin replacement pointer).
quartz_struct! TlbBankState where
  ways           : QVec TlbWay 8
  entryToReplace : BitVec 3

-- 73-FF shared 2-level Sv32 Page-Table Walker state.
quartz_struct! PtwStateRec where
  state        : PtwState
  portSortedOh : BitVec 2
  vpn1         : BitVec 10
  vpn0         : BitVec 10
  ptePpn1      : BitVec 10
  ptePpn0      : BitVec 10
  rsp          : PtwRsp

-- Complete 831-FF Sv32 MMU architectural state (`379 + 379 + 73 = 831`).
quartz_struct! MmuState where
  itlb : TlbBankState
  dtlb : TlbBankState
  ptw  : PtwStateRec

-- Uniform TLB match result (`48` bits = `hit` + selected `TlbWay`).
quartz_struct! TlbMatchRes where
  hit : BitVec 1
  way : TlbWay

-- Uniform Sv32 translation result shared by `itlbRsp` and `dtlbRsp` (`27` bits).
quartz_struct! Sv32TransRes where
  isPaging     : BitVec 1
  hit          : BitVec 1
  paddrHi      : BitVec 20
  allowRead    : BitVec 1
  allowWrite   : BitVec 1
  allowExecute : BitVec 1
  exception    : BitVec 1
  refilling    : BitVec 1

-- 24-bit ITLB translation response.
quartz_struct! ItlbOut where
  allowExecute : BitVec 1
  isPaging     : BitVec 1
  exception    : BitVec 1
  refilling    : BitVec 1
  paddrHi      : BitVec 20

-- 26-bit DTLB translation response.
quartz_struct! DtlbOut where
  isIoAccess : BitVec 1
  isPaging   : BitVec 1
  allowWrite : BitVec 1
  allowRead  : BitVec 1
  exception  : BitVec 1
  refilling  : BitVec 1
  paddrHi    : BitVec 20

-- Post-latch Sv32 ITLB fault classification (Decision 17).
quartz_struct! ItlbFaultOut where
  mmuFault  : BitVec 1
  accessErr : BitVec 1
  pageFault : BitVec 1

-- Post-latch Sv32 DTLB fault classification (Decision 17).
quartz_struct! DtlbFaultOut where
  badPerm     : BitVec 1
  lsFault     : BitVec 1
  accessFault : BitVec 1
  pageFault   : BitVec 1

-- CSR → MMU translation control view (owned by `CsrTrap`).
quartz_struct! MmuCsrCtrl where
  satpMode  : BitVec 1
  satpPpn20 : BitVec 20
  mxr       : BitVec 1
  sum       : BitVec 1
  mprv      : BitVec 1

-- Wave-1 `mmuLookup` input & output bundles.
quartz_struct! MmuLookupIn where
  st          : MmuState
  csr         : MmuCsrCtrl
  priv        : PrivMode
  mpp         : PrivMode
  godmode     : BitVec 1
  ibusVaHi    : BitVec 20
  dbusBypass  : BitVec 1
  dbusIsWrite : BitVec 1
  dbusVaHi    : BitVec 20

quartz_struct! MmuLookupOut where
  itlb        : ItlbOut
  dtlb        : DtlbOut
  ptwCmdAddr  : BitVec 30
  ptwCmdValid : BitVec 1

-- Wave-4 `mmuNext` late control input (explicit `rst` passed separately at top level, Decision 13).
quartz_struct! MmuLateIn where
  flushAll         : BitVec 1
  contextSwitching : BitVec 1
  pipeNoExcPending : BitVec 1
  execNotStuck     : BitVec 1
  execValid        : BitVec 1
  memValid         : BitVec 1
  memEnable        : BitVec 1
  lastStageValid   : BitVec 1
  dcacheExecRefill : BitVec 1
  ibusValid        : BitVec 1
  ibusVaHi         : BitVec 20
  dbusVaHi         : BitVec 20
  dBusRsp          : PtwRsp

-- Internal subroutine structs for DAG-shared `let fn` kernels.
quartz_struct! UpdWayIn where
  hitSlot          : BitVec 1
  clearAll         : BitVec 1
  contextSwitching : BitVec 1
  refillEnt        : TlbWay
  oldWay           : TlbWay

quartz_struct! UpdateBankIn where
  rst              : BitVec 1
  clearAll         : BitVec 1
  contextSwitching : BitVec 1
  doRefill         : BitVec 1
  refillEnt        : TlbWay
  bank             : TlbBankState

quartz_struct! StepPtwIn where
  rst   : BitVec 1
  ptw   : PtwStateRec
  late  : MmuLateIn
  want0 : BitVec 1
  want1 : BitVec 1

quartz_struct! StepPtwOut where
  ptwNext  : PtwStateRec
  doRefill : BitVec 1

end

@[expose] public section

/-! ## 3. Architectural-Encoding Predicates (`isArch`, Decision 8) -/

def PrivMode.isArch : PrivMode → Prop
  | .reserved2 => False
  | _          => True

def PtwState.isArch : PtwState → Prop
  | .reserved5 | .reserved6 | .reserved7 => False
  | _                                    => True

/-! ## 4. Pure Sv32 Combinators & Post-Latch Fault Classifiers (Decision 17) -/

section Combinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Single-way Sv32 4 KiB / 4 MiB-superpage tag comparator. -/
@[reducible] def sv32TagMatch
    (tag : QExpr var fn Sv32Tag.qtype) (vaVpn1 vaVpn0 : QExpr var fn (.bits 10)) :
    QExpr var fn .bool :=
  (quartz| ($tag).valid && (($tag).vpn1 == $vaVpn1) && (($tag).superPage ||
    (($tag).vpn0 == $vaVpn0)))

/-- Sv32 PTE validation & superpage-alignment fault check. -/
@[reducible] def sv32PteFault
    (isL1Rsp rspError : QExpr var fn .bool) (pte : QExpr var fn Sv32PteLite.qtype) :
    QExpr var fn .bool :=
  (quartz| !($pte).v || (!($pte).r && ($pte).w) || $rspError || ($isL1Rsp && (($pte).ppn0 != 0#10)))

/-- 2-port PTW refill priority arbiter (`DTLB > ITLB`). -/
@[reducible] def sv32PtwArb (want0 want1 : QExpr var fn .bool) : QExpr var fn (.bits 2) :=
  (quartz| $want1 ++ ($want0 && !$want1))

/-- PTW 30-bit physical table address (`L1 = {satpPpn20, vpn1}`, `L0 = {ptePpn1, ptePpn0, vpn0}`).
-/
@[reducible] def sv32PtwAddr (ptw : QExpr var fn PtwStateRec.qtype)
    (satpPpn20 : QExpr var fn (.bits 20)) : QExpr var fn (.bits 30) :=
  (quartz| if ($ptw).state[1] then (($ptw).ptePpn1 ++ ($ptw).ptePpn0 ++ ($ptw).vpn0)
           else ($satpPpn20 ++ ($ptw).vpn1))

/-- 8-way Sv32 TLB tag lookup returning `TlbMatchRes` (`hit`, matched `TlbWay`).
Preserves silicon's OR-of-indices way selection per Spec §5! -/
def tlbMatch (ways : QExpr var fn (.array TlbWay.qtype 8))
    (vaVpn1 vaVpn0 : QExpr var fn (.bits 10)) : QEExpr var fn TlbMatchRes.qtype :=
  (quartz|
    let w  := $ways; let v1 := $vaVpn1; let v0 := $vaVpn0
    let h0 := $sv32TagMatch(w[0#3].tag, v1, v0)
    let h1 := $sv32TagMatch(w[1#3].tag, v1, v0)
    let h2 := $sv32TagMatch(w[2#3].tag, v1, v0)
    let h3 := $sv32TagMatch(w[3#3].tag, v1, v0)
    let h4 := $sv32TagMatch(w[4#3].tag, v1, v0)
    let h5 := $sv32TagMatch(w[5#3].tag, v1, v0)
    let h6 := $sv32TagMatch(w[6#3].tag, v1, v0)
    let h7 := $sv32TagMatch(w[7#3].tag, v1, v0)
    let hit  := ((h0 || h1) || (h2 || h3)) || ((h4 || h5) || (h6 || h7))
    let idx0 := (h1 || h3) || (h5 || h7)
    let idx1 := (h2 || h3) || (h6 || h7)
    let idx2 := (h4 || h5) || (h6 || h7)
    { hit := hit, way := w[idx2 ++ idx1 ++ idx0] : TlbMatchRes.qtype })

/-- Shared Sv32 translation core (zero `Bool`-dependent return type). -/
def sv32Translate (ways : QExpr var fn (.array TlbWay.qtype 8))
    (reqMmu sum mxr : QExpr var fn .bool) (effPriv : QExpr var fn PrivMode.qtype)
    (vaHi : QExpr var fn (.bits 20)) : QEExpr var fn Sv32TransRes.qtype :=
  (quartz|
    let req    := $reqMmu
    let va     := $vaHi
    let vaVpn1 := va[19:10]
    let vaVpn0 := va[9:0]
    let m      := $tlbMatch($ways, vaVpn1, vaVpn0)
    let line   := m.way
    let ppn0   := if line.tag.superPage then vaVpn0 else line.ppn0
    let paHi   := if req then (line.ppn1 ++ ppn0) else va
    let userInS := line.allowUser && ($effPriv == PrivMode.supervisor) && !$sum
    let supInU  := !line.allowUser && ($effPriv == PrivMode.user)
    let exc     := req && m.hit && (line.exception || userInS || supInU)
    { isPaging     := req
    , hit          := m.hit
    , paddrHi      := paHi
    , allowRead    := !req || line.allowRead || ($mxr && line.allowExecute)
    , allowWrite   := !req || line.allowWrite
    , allowExecute := !req || line.allowExecute
    , exception    := exc
    , refilling    := req && !m.hit : Sv32TransRes.qtype })

/-- ITLB translation response (`ItlbOut`, no `mprv`). -/
def itlbRsp (ways : QExpr var fn (.array TlbWay.qtype 8))
    (satpMode sum godmode : QExpr var fn .bool) (priv : QExpr var fn PrivMode.qtype)
    (vaHi : QExpr var fn (.bits 20)) : QEExpr var fn ItlbOut.qtype :=
  (quartz|
    let effPriv := if $godmode then PrivMode.machine else $priv
    let reqMmu  := $satpMode && (effPriv != PrivMode.machine)
    let tr      := $sv32Translate($ways, reqMmu, $sum, false, effPriv, $vaHi)
    { allowExecute := tr.allowExecute, isPaging := tr.isPaging
    , exception := tr.exception, refilling := tr.refilling
    , paddrHi := tr.paddrHi : ItlbOut.qtype })

/-- DTLB translation response (`DtlbOut`, with `mprv`, `mxr`, `bypass`, and `AddrMap.isIoRangeHi3`).
-/
def dtlbRsp (ways : QExpr var fn (.array TlbWay.qtype 8))
    (satpMode sum mxr mprv bypass godmode isWrite : QExpr var fn .bool)
    (priv mpp : QExpr var fn PrivMode.qtype) (vaHi : QExpr var fn (.bits 20)) :
    QEExpr var fn DtlbOut.qtype :=
  (quartz|
    let effPriv := if $godmode then PrivMode.machine else $priv
    let reqMmu  := !$bypass && $satpMode &&
                   ((effPriv != PrivMode.machine) || ($mprv && ($mpp != PrivMode.machine)))
    let tr      := $sv32Translate($ways, reqMmu, $sum, $mxr, effPriv, $vaHi)
    { isIoAccess := $isIoRangeHi3(tr.paddrHi[19:17]) || ($godmode && !$isWrite)
    , isPaging   := tr.isPaging
    , allowWrite := tr.allowWrite
    , allowRead  := tr.allowRead
    , exception  := tr.exception
    , refilling  := tr.refilling
    , paddrHi    := tr.paddrHi : DtlbOut.qtype })

/-- **Decision 17:** Post-latch Sv32 ITLB fault classifier (matches `ICache.lean` bit-for-bit). -/
def itlbFault (isPaging allowExec exception refilling hitError : QExpr var fn .bool) :
    QEExpr var fn ItlbFaultOut.qtype :=
  (quartz|
    let fault     := $exception || !$allowExec
    let accessErr := $hitError || (!$isPaging && fault)
    let pageFault := !$refilling && $isPaging && fault
    { mmuFault := fault, accessErr := accessErr, pageFault := pageFault : ItlbFaultOut.qtype })

/-- **Decision 17:** Post-latch Sv32 DTLB fault classifier (matches `LsuDcache.lean` bit-for-bit).
-/
def dtlbFault (wbValid isPaging isIo allowRead allowWrite exception isWrite isAmo
  : QExpr var fn .bool) :
    QEExpr var fn DtlbFaultOut.qtype :=
  (quartz|
    let badPerm     := (!$allowWrite && $isWrite) || (!$allowRead && (!$isWrite || $isAmo))
    let lsFault     := $wbValid && ($exception || badPerm)
    let accessFault := lsFault && !$isPaging && !$isIo
    let pageFault   := lsFault && $isPaging
    { badPerm := badPerm, lsFault := lsFault,
      accessFault := accessFault, pageFault := pageFault : DtlbFaultOut.qtype })

end Combinators

/-! ## 5. Wave-1 `mmuLookup` & Wave-4 `mmuNext` (`QFns` Cores, Explicit `rst`) -/

section MmuKernels
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Wave-1 pure combinational MMU lookup (`itlb`, `dtlb`, `ptwCmdAddr`, `ptwCmdValid`). -/
def mmuLookupBody (inp : QExpr var fn MmuLookupIn.qtype) : QEExpr var fn MmuLookupOut.qtype :=
  (quartz|
    let i       := $inp
    let st      := i.st
    let csr     := i.csr
    let itlbOut := $itlbRsp(st.itlb.ways, csr.satpMode, csr.sum, i.godmode, i.priv, i.ibusVaHi)
    let dtlbOut := $dtlbRsp(st.dtlb.ways, csr.satpMode, csr.sum, csr.mxr, csr.mprv,
                            i.dbusBypass, i.godmode, i.dbusIsWrite, i.priv, i.mpp, i.dbusVaHi)
    let ptwAddr := $sv32PtwAddr(st.ptw, csr.satpPpn20)
    let ptwVal  := (st.ptw.state == PtwState.l1Cmd) || (st.ptw.state == PtwState.l0Cmd)
    { itlb := itlbOut, dtlb := dtlbOut, ptwCmdAddr := ptwAddr,
      ptwCmdValid := ptwVal : MmuLookupOut.qtype })

/-- Single TLB way update (`tlbFlushAll` via `clearAll`, `tlbDropFaultEntries` via
  `contextSwitching`). -/
def updWayBody (u : QExpr var fn UpdWayIn.qtype) : QEExpr var fn TlbWay.qtype :=
  (quartz|
    let a         := $u
    let oldW      := a.oldWay
    let nextValid :=
      !a.clearAll && (a.hitSlot || (!(a.contextSwitching && oldW.exception) && oldW.tag.valid))
    let mergedW   := if a.hitSlot then a.refillEnt else oldW
    { mergedW with tag := { mergedW.tag with valid := nextValid } })

/-- 8-way TLB bank update via `LeanQbe.T.Examples.Quartz.Bao1x.Arch.qMapArray`. -/
def updateBankBody (updWayFn : fn UpdWayIn.qtype TlbWay.qtype)
    (u : QExpr var fn UpdateBankIn.qtype) : QEExpr var fn TlbBankState.qtype :=
  (quartz|
    let a    := $u
    let bank := a.bank
    let repl := bank.entryToReplace
    let waysNext := $(qMapArray 3 (fun k cur =>
      let idx : QExpr var fn (.bits 3) := .const (BitVec.ofNat 3 k)
      (quartz|
        let wIn : UpdWayIn.qtype :=
          { hitSlot := a.doRefill && (repl == $idx)
          , clearAll := a.clearAll
          , contextSwitching := a.contextSwitching
          , refillEnt := a.refillEnt
          , oldWay := $cur }
        updWayFn(wIn))) 8 (quartz| bank.ways))
    let replNext := if a.rst then 0#3 else if a.doRefill then repl + 1#3 else repl
    { ways := waysNext, entryToReplace := replNext : TlbBankState.qtype })

/-- Construct a `TlbWay` refill entry from the staged PTW response (`Sv32PteLite`). -/
def mkRefillEntBody (ptw : QExpr var fn PtwStateRec.qtype) : QEExpr var fn TlbWay.qtype :=
  (quartz|
    let p       := $ptw
    let pte     := p.rsp.pte
    let isL1Rsp := p.state == PtwState.l1Rsp
    let refTag : Sv32Tag.qtype := { valid := true, superPage := isL1Rsp, vpn1 := p.vpn1,
      vpn0 := p.vpn0 }
    { tag          := refTag
    , ppn1         := pte.ppn1
    , ppn0         := pte.ppn0
    , allowRead    := pte.r
    , allowWrite   := pte.w
    , allowExecute := pte.x
    , allowUser    := pte.u
    , exception    := $sv32PteFault(isL1Rsp, p.rsp.error, pte) : TlbWay.qtype })

/-- `match`-based 2-level Sv32 PTW FSM step (explicit `rst`; preserves `reserved5..7` in `l0Rsp`
arm and ungated `doRefill` per Spec §5!). -/
def stepPtwBody (s : QExpr var fn StepPtwIn.qtype) : QEExpr var fn StepPtwOut.qtype :=
  (quartz|
    let a         := $s
    let ptw       := a.ptw
    let late      := a.late
    let rsp       := ptw.rsp
    let pte       := rsp.pte
    let leafOrExc := pte.r || pte.w || pte.x || !pte.v || rsp.error
    let rspAccept := rsp.valid && !rsp.redo
    let refills   := $sv32PtwArb(a.want0, a.want1)
    let idleFire  := (ptw.state == PtwState.idle) && (a.want0 || a.want1)
    let ptwCmdRdy := !late.dcacheExecRefill && late.execNotStuck && !late.execValid &&
                     !late.memValid && !late.lastStageValid && late.pipeNoExcPending
    let selVa     := if refills[0] then late.ibusVaHi else late.dbusVaHi
    let stateNext :=
      if a.rst then PtwState.idle
      else (
        match ptw.state with
        | PtwState.idle  => if (a.want0 || a.want1) then PtwState.l1Cmd else PtwState.idle
        | PtwState.l1Cmd => if ptwCmdRdy then PtwState.l1Rsp else PtwState.l1Cmd
        | PtwState.l1Rsp => if rsp.valid then
                              (if rsp.redo then PtwState.l1Cmd
                               else if leafOrExc then PtwState.idle else PtwState.l0Cmd)
                            else PtwState.l1Rsp
        | PtwState.l0Cmd => if ptwCmdRdy then PtwState.l0Rsp else PtwState.l0Cmd
        | PtwState.l0Rsp | PtwState.reserved5 | PtwState.reserved6 | PtwState.reserved7 =>
                            if rsp.valid then (if rsp.redo then PtwState.l0Cmd else PtwState.idle)
                            else ptw.state
        | _              => ptw.state)
    let rspNext : PtwRsp.qtype := { late.dBusRsp with valid := !a.rst && late.dBusRsp.valid }
    let ptwNext : PtwStateRec.qtype :=
      { state        := stateNext
      , portSortedOh := if idleFire then refills else ptw.portSortedOh
      , vpn1         := if idleFire then selVa[19:10] else ptw.vpn1
      , vpn0         := if idleFire then selVa[9:0]   else ptw.vpn0
      , ptePpn1      := if rspAccept then pte.ppn1 else ptw.ptePpn1
      , ptePpn0      := if rspAccept then pte.ppn0 else ptw.ptePpn0
      , rsp          := rspNext }
    { ptwNext := ptwNext, doRefill := rspAccept && leafOrExc : StepPtwOut.qtype })

end MmuKernels

/-- Wave-1 `QCombModule` for Sv32 MMU lookup (`itlb`, `dtlb`, `ptwCmdAddr`, `ptwCmdValid`). -/
def mmuLookup : QCombModule MmuLookupIn.qtype MmuLookupOut.qtype :=
  mkCombE "mmuLookup" fun inp => mmuLookupBody (.var inp)

/-- Wave-4 `QFns` for Sv32 MMU next-state update (`831` FF, explicit top-level `rst : .bool`). -/
def mmuNextFns {var fn} :
    QFns var fn (.pair .bool (.pair MmuState.qtype (.pair MmuLookupOut.qtype MmuLateIn.qtype)))
                MmuState.qtype :=
  (quartz|
    let fn updWayFn(a : UpdWayIn.qtype) : TlbWay.qtype := $updWayBody(a)
    let fn updateBankFn(a : UpdateBankIn.qtype) : TlbBankState.qtype :=
      $(updateBankBody updWayFn (quartz| a))
    let fn mkRefillEntFn(ptw : PtwStateRec.qtype) : TlbWay.qtype := $mkRefillEntBody(ptw)
    let fn stepPtwFn(a : StepPtwIn.qtype) : StepPtwOut.qtype := $stepPtwBody(a)
    fn mmuNext(arg) :=
      let (rst, rest) := arg
      let (st, rest2) := rest
      let (comb, late) := rest2
      let want0   := late.ibusValid && comb.itlb.refilling
      let want1   := late.memValid && late.memEnable && comb.dtlb.refilling
      let ptwIn : StepPtwIn.qtype := { rst := rst, ptw := st.ptw, late := late, want0 := want0,
        want1 := want1 }
      let ptwRes   := stepPtwFn(ptwIn)
      let doRefill := ptwRes.doRefill
      let refEnt   := mkRefillEntFn(st.ptw)
      let clearAll := rst || late.flushAll
      let itlbIn : UpdateBankIn.qtype :=
        { rst := rst, clearAll := clearAll, contextSwitching := late.contextSwitching
        , doRefill := doRefill && st.ptw.portSortedOh[0], refillEnt := refEnt, bank := st.itlb }
      let dtlbIn : UpdateBankIn.qtype :=
        { rst := rst, clearAll := clearAll, contextSwitching := late.contextSwitching
        , doRefill := doRefill && st.ptw.portSortedOh[1], refillEnt := refEnt, bank := st.dtlb }
      { itlb := updateBankFn(itlbIn), dtlb := updateBankFn(dtlbIn),
        ptw := ptwRes.ptwNext : MmuState.qtype })

/-- Wave-4 `QCombModule` for Sv32 MMU next-state update (`explicit rst : .bool`). -/
def mmuNext :
    QCombModule (.pair .bool (.pair MmuState.qtype (.pair MmuLookupOut.qtype MmuLateIn.qtype)))
                MmuState.qtype where
  name := "mmuNext"
  body := fun _ _ => mmuNextFns

/-! ## 6. Dimension, Padding-Freedom & PHOAS Well-Formedness Proofs (`<= std3`) -/

theorem mmu_dims_noPadding :
    Sv32PteLite.qtype.size = 25 ∧
    PtwRsp.qtype.size = 28 ∧
    Sv32Tag.qtype.size = 22 ∧
    TlbWay.qtype.size = 47 ∧
    TlbBankState.qtype.size = 379 ∧
    PtwStateRec.qtype.size = 73 ∧
    MmuState.qtype.size = 831 ∧
    MmuState.qtype.hasNoPadding = true ∧
    TlbBankState.qtype.hasNoPadding = true ∧
    PtwStateRec.qtype.hasNoPadding = true ∧
    MmuLookupOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Standalone `QCombModule` wrapper for `itlbFault` (`Decision 17`). -/
def itlbFaultMod :
    QCombModule (.pair .bool (.pair .bool (.pair .bool (.pair .bool .bool)))) ItlbFaultOut.qtype :=
  mkCombE "itlbFault" fun inp =>
    (quartz|
      let (isPaging, (allowExec, (exception, (refilling, hitError)))) := inp
      $itlbFault(isPaging, allowExec, exception, refilling, hitError))

/-- Standalone `QCombModule` wrapper for `dtlbFault` (`Decision 17`). -/
def dtlbFaultMod :
    QCombModule (.pair .bool (.pair .bool (.pair .bool (.pair .bool (.pair .bool (.pair .bool (.pair
      .bool .bool))))))) DtlbFaultOut.qtype :=
  mkCombE "dtlbFault" fun inp =>
    (quartz|
      let (wbValid, (isPaging, (isIo, (allowRead, (allowWrite, (exception, (isWrite,
        isAmo))))))) := inp
      $dtlbFault(wbValid, isPaging, isIo, allowRead, allowWrite, exception, isWrite, isAmo))

theorem itlbFault_wf : itlbFaultMod.Wf := by
  dsimp only [QCombModule.Wf, itlbFaultMod, mkCombE, itlbFault]
  quartz_wf

theorem dtlbFault_wf : dtlbFaultMod.Wf := by
  dsimp only [QCombModule.Wf, dtlbFaultMod, mkCombE, dtlbFault]
  quartz_wf

theorem mmuLookup_wf : mmuLookup.Wf := by
  dsimp only [QCombModule.Wf, mmuLookup, mkCombE, mmuLookupBody,
    itlbRsp, dtlbRsp, sv32Translate, tlbMatch, sv32TagMatch, sv32PtwAddr, isIoRangeHi3]
  quartz_wf

theorem mmuNext_wf : mmuNext.Wf := by
  dsimp only [QCombModule.Wf, mmuNext, mmuNextFns,
    updWayBody, updateBankBody, mkRefillEntBody, stepPtwBody,
    sv32PteFault, sv32PtwArb, qMapArray]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
