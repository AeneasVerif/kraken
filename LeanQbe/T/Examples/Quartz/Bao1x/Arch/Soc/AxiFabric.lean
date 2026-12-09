/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Generic Parameterized AXI4 Crossbar Channel & AXI4→AXI4-Lite Adapter
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric`)

Clean Stage-4 Quartz V2 architectural specification (Spec v2 Decisions 7, 8, 9, 10, 13, 18, §5)
covering all **1,250** taped-out AXI4 fabric flip-flops:

1. **Shared Fabric Primitives:**
   - `Arbiter1` (`3` FF, sync-reset only, preserving `grantEncoded`),
   - `Arbiter4` (`10` FF, sync-reset only, blocking-ack round-robin),
   - `SimpleSlice` (`REG_TYPE = 1`, `64` FF for `AxiAddrPayload`),
   - `SkidSlice` (`REG_TYPE = 2`, `77` FF for `AxiWPayload`),
     - `CrossbarAddrRouter` (`28` FF = `7` ctrl + `21` `AxiThreadTrack2`, zero `Bool`-dependent
     widths),
   - `stepCrossbarRespArb4` (shared 4-port `R`/`B` response arbiter & mux) and
     `stepMasterFanout3` (shared `.array`-indexed 3-master fanout).
2. **Unified `CrossbarState` (`754` FF = `259` Rd + `495` Wr, `hasNoPadding = true`):**
   - Exact silicon async-reset overlay `crossbarAsyncRst` (`713` async-clear + `3` async-set
     `wSelectNew = 1` + `38` preserved sync-reset-only arbiter flops).
     - Preserves Spec §5 silicon guardrails (`Arbiter1.grantEncoded`, `wSelect`, ignored `mWr.bresp
     → okay`).
3. **Clean `qAxiAxilAdapter` (`248` FF = `120` Rd + `128` Wr, `hasNoPadding = true`):**
   - Uses totalized `AxiTypes.AdapterWrFsm` (`reserved2 → idle` fallback per Spec §5),
     explicit `rst : .bool`, and pure Moore `adapterCombOut`.

Strictly RTL + `.Wf` + dimension/noPadding proofs only (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap

public section

/-! ## 1. Hardware State & IO Schemas (`quartz_struct!`, `camelCase`, `.array`-indexed) -/

-- 1-port blocking-acknowledge arbiter (`3` FF, sync-reset only; preserves `grantEncoded`).
quartz_struct! Arbiter1State where
  grant        : BitVec 1
  grantValid   : BitVec 1
  grantEncoded : BitVec 1

-- 4-port round-robin blocking-ack arbiter (`10` FF, sync-reset only).
quartz_struct! Arbiter4State where
  grant        : BitVec 4
  grantValid   : BitVec 1
  grantEncoded : BitVec 2
  mask         : BitVec 3

quartz_struct! Arbiter4StepIn where
  rst : BitVec 1
  req : BitVec 4
  ack : BitVec 4

-- Shared address-router control (`7` FF; zero `Bool`-dependent fields).
quartz_struct! CrossbarAddrCtrl where
  state    : BitVec 1
  sAready  : BitVec 1
  mAvalid  : BitVec 1
  mSelect  : AxiAperture
  mDecerr  : BitVec 1
  mRcValid : BitVec 1

-- Shared 2-thread address router (`28` FF = `7` ctrl + `21` `AxiThreadTrack2`).
quartz_struct! CrossbarAddrRouterState where
  ctrl  : CrossbarAddrCtrl
  track : AxiThreadTrack2

-- Read `DECERR` internal burst-response sink (`11` FF).
quartz_struct! CrossbarRdDecerrState where
  rid    : BitVec 1
  rlast  : BitVec 1
  rvalid : BitVec 1
  len    : BitVec 8

-- Write master per-port own state (`6` FF; `wSelectNew` async-sets to `1`, others async-clear).
quartz_struct! CrossbarWrMasterOwnState where
  transCount   : BitVec 3
  wSelectNew   : BitVec 1
  wSelect      : BitVec 1
  wSelectValid : BitVec 1

-- Write slave W-routing & `DECERR` B-sink state (`6` FF).
quartz_struct! CrossbarWrSlaveState where
  wSelect      : AxiAperture
  wDrop        : BitVec 1
  wSelectValid : BitVec 1
  decerrBid    : BitVec 1
  decerrBvalid : BitVec 1

-- Concrete 1-stage `AxiAddrPayload` simple slice (`64` FF) & 2-stage `AxiWPayload` skid slice (`77`
-- FF).
quartz_struct! AxiAddrSliceState where
  payload : AxiAddrPayload
  mValid  : BitVec 1
  sReady  : BitVec 1

quartz_struct! AxiWSliceStage where
  payload : AxiWPayload
  valid   : BitVec 1

quartz_struct! AxiWSkidSliceState where
  main   : AxiWSliceStage
  sReady : BitVec 1
  temp   : AxiWSliceStage

-- Per-master Read crossbar state (`70` FF = `3` tc + `3` arb + `64` ar).
quartz_struct! CrossbarRdMasterState where
  tc  : BitVec 3
  arb : Arbiter1State
  ar  : AxiAddrSliceState

-- Per-master Write crossbar state (`150` FF = `6` own + `3` arb + `64` aw + `77` w).
quartz_struct! CrossbarWrMasterState where
  own : CrossbarWrMasterOwnState
  arb : Arbiter1State
  aw  : AxiAddrSliceState
  w   : AxiWSkidSliceState

-- Complete Read crossbar state (`259` FF = `28` addr + `10` rArb + `11` decerr + `3 × 70` masters).
quartz_struct! CrossbarRdState where
  addr    : CrossbarAddrRouterState
  rArb    : Arbiter4State
  decerr  : CrossbarRdDecerrState
  masters : QVec CrossbarRdMasterState 3

-- Complete Write crossbar state (`495` FF = `28` addr + `1` mWcValid + `10` bArb + `6` s0 + `3 ×
-- 150` masters).
quartz_struct! CrossbarWrState where
  addr     : CrossbarAddrRouterState
  mWcValid : BitVec 1
  bArb     : Arbiter4State
  s0       : CrossbarWrSlaveState
  masters  : QVec CrossbarWrMasterState 3

-- Combined 1→3 AXI4 crossbar state (`754` FF = `259` Rd + `495` Wr).
quartz_struct! CrossbarState where
  rd : CrossbarRdState
  wr : CrossbarWrState

-- Crossbar per-master step IO bundles.
quartz_struct! RdMasterStepIn where
  rst        : BitVec 1
  sAr        : AxiSlaveAddrChan
  intArvalid : BitVec 1
  intRready  : BitVec 1
  mArready   : BitVec 1
  mRlast     : BitVec 1
  mRvalid    : BitVec 1

quartz_struct! RdMasterStepOut where
  intArready : BitVec 1
  mAr        : AxiAddrChan

quartz_struct! WrMasterStepIn where
  rst        : BitVec 1
  sAw        : AxiSlaveAddrChan
  sWpay      : AxiWPayload
  intAwvalid : BitVec 1
  intWvalid  : BitVec 1
  intBready  : BitVec 1
  mAwready   : BitVec 1
  mWready    : BitVec 1
  mBvalid    : BitVec 1

quartz_struct! WrMasterStepOut where
  intAwready : BitVec 1
  intWready  : BitVec 1
  mAw        : AxiAddrChan
  mW         : AxiWChan

-- Clean `.array`-indexed Crossbar top IO (explicit `rst : BitVec 1`, Decision 13).
quartz_struct! CrossbarRdOut where
  sArready : BitVec 1
  sR       : AxiRChan
  mAr      : AxiMasterAddrArray3
  mRready  : QVec (BitVec 1) 3

quartz_struct! CrossbarWrOut where
  sAwready : BitVec 1
  sWready  : BitVec 1
  sB       : AxiBChan
  mAw      : AxiMasterAddrArray3
  mWb      : AxiMasterWArray3

quartz_struct! CrossbarIn where
  rst    : BitVec 1
  sAw    : AxiSlaveAddrChan
  sW     : AxiWChan
  sBready : BitVec 1
  sAr    : AxiSlaveAddrChan
  sRready : BitVec 1
  mWr    : AxiMasterWrInArray3
  mRd    : AxiMasterRdInArray3

quartz_struct! CrossbarOut where
  sAwready : BitVec 1
  sWready  : BitVec 1
  sB       : AxiBChan
  sArready : BitVec 1
  sR       : AxiRChan
  mAw      : AxiMasterAddrArray3
  mWb      : AxiMasterWArray3
  mAr      : AxiMasterAddrArray3
  mRready  : QVec (BitVec 1) 3

-- Shared 4-port response arbiter combinational result bundle.
quartz_struct! RespArb4Out where
  arbNext    : Arbiter4State
  mRdy0      : BitVec 1
  mRdy1      : BitVec 1
  mRdy2      : BitVec 1
  decRdy     : BitVec 1
  selId      : BitVec 1
  selValid   : BitVec 1

-- Clean `axi_axil_adapter` V2 schemas (`248` FF = `120` Rd + `128` Wr; explicit `rst`, Decision
-- 13).
quartz_struct! AdapterRdState where
  state     : BitVec 1
  id        : BitVec 1
  addr      : BitVec 32
  burst     : BitVec 8
  burstSize : BitVec 3
  sArready  : BitVec 1
  sR        : AxiRNoUserChan
  mAr       : AxiLiteAddr
  mRready   : BitVec 1

quartz_struct! AdapterWrState where
  state         : AdapterWrFsm
  id            : BitVec 1
  addr          : BitVec 32
  burst         : BitVec 8
  burstSize     : BitVec 3
  burstActive   : BitVec 1
  firstTransfer : BitVec 1
  sOut          : AxiWrSlaveOut
  mAw           : AxiLiteAddr
  mW            : AxiLiteW
  mBready       : BitVec 1

quartz_struct! AxiAxilAdapterState where
  rd : AdapterRdState
  wr : AdapterWrState

quartz_struct! AxiAxilAdapterIn where
  rst      : BitVec 1
  sAw      : AxiAdapterAddrChan
  sW       : AxiAdapterWChan
  sBready  : BitVec 1
  sAr      : AxiAdapterAddrChan
  sRready  : BitVec 1
  mAwready : BitVec 1
  mWready  : BitVec 1
  mB       : AxiLiteB
  mArready : BitVec 1
  mR       : AxiLiteR

quartz_struct! AxiAxilAdapterOut where
  wrSlave  : AxiWrSlaveOut
  sArready : BitVec 1
  rdSlave  : AxiRNoUserChan
  mAw      : AxiLiteAddr
  mW       : AxiLiteW
  mBready  : BitVec 1
  mAr      : AxiLiteAddr
  mRready  : BitVec 1

end

@[expose] public section

/-! ## 2. Shared Combinators & Polymorphic Fabric Building Blocks -/

abbrev PriEnc4Res : QType := .pair .bool (.pair (.bits 2) (.bits 4))

section Helpers
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Compute byte stride `1 << size` (32-bit) for AXI burst address increment. -/
@[reducible] def qBurstStepBytes (sz : QExpr var fn (.bits 3)) : QExpr var fn (.bits 32) :=
  (quartz| zext(32, 1#8 <<< zext(8, $sz)))

/-- Active-high reset wrapper returning `T.default` when `rst = 1`. -/
def qResetIf (T : QType) (rst : QExpr var fn .bool) (e : QEExpr var fn T) : QEExpr var fn T :=
  (quartz|
    let comb := $e
    if $rst then const(T.default) else comb)

/-- 1-stage simple register slice (`REG_TYPE = 1`, `64` FF for `AxiAddrPayload`). -/
def stepAddrSimpleSlice (rst sValid : QExpr var fn .bool)
    (sPay : QExpr var fn AxiAddrPayload.qtype) (mReady : QExpr var fn .bool)
    (cur : QExpr var fn AxiAddrSliceState.qtype) : QEExpr var fn AxiAddrSliceState.qtype :=
  qResetIf AxiAddrSliceState.qtype rst (quartz|
    let c := $cur
    let valComb := if c.sReady then $sValid else if $mReady then false else c.mValid
    { c with
      payload := if c.sReady then $sPay else c.payload,
      mValid  := valComb,
      sReady  := !valComb })

/-- 2-stage full-throughput skid slice (`REG_TYPE = 2`, `77` FF for `AxiWPayload`). -/
def stepWSkidSlice (rst sValid : QExpr var fn .bool)
    (sPay : QExpr var fn AxiWPayload.qtype) (mReady : QExpr var fn .bool)
    (cur : QExpr var fn AxiWSkidSliceState.qtype) : QEExpr var fn AxiWSkidSliceState.qtype :=
  qResetIf AxiWSkidSliceState.qtype rst (quartz|
    let c := $cur
    let mPayCur := c.main.payload
    let mValCur := c.main.valid
    let tPayCur := c.temp.payload
    let tValCur := c.temp.valid
    let sRdyCur := c.sReady
    let toOut   := sRdyCur && ($mReady || !mValCur)
    let toTemp  := sRdyCur && (!$mReady && mValCur)
    let xfer    := !sRdyCur && $mReady
    let mainNext : AxiWSliceStage.qtype :=
      { payload := if toOut then $sPay else if xfer then tPayCur else mPayCur,
        valid   := if toOut then $sValid else if xfer then tValCur else mValCur }
    let tempNext : AxiWSliceStage.qtype :=
      { payload := if toTemp then $sPay else tPayCur,
        valid   := if toTemp then $sValid else if xfer then false else tValCur }
    { main   := mainNext,
      sReady := $mReady || (!tValCur && (!mValCur || !$sValid)),
      temp   := tempNext : AxiWSkidSliceState.qtype })

/-- 1-port blocking-acknowledge arbiter (`3` FF, sync-reset only; preserves `grantEncoded`). -/
def stepArbiter1 (rst req ack : QExpr var fn .bool)
    (st : QExpr var fn Arbiter1State.qtype) : QEExpr var fn Arbiter1State.qtype :=
  qResetIf Arbiter1State.qtype rst (quartz|
    let s := $st
    let blocked := s.grantValid && !(s.grant && $ack)
    { s with
      grant        := if blocked then s.grant else $req,
      grantValid   := if blocked then s.grantValid else $req,
      grantEncoded := if blocked then s.grantEncoded else false })

/-- 4-bit LSB-first priority encoder using V2 don't-care bitmask `match`. -/
def priEnc4Body (x : QExpr var fn (.bits 4)) : QEExpr var fn PriEnc4Res :=
  (quartz|
    match $x with
    | b"???1" => (true,  (0#2, 0b0001#4))
    | b"??10" => (true,  (1#2, 0b0010#4))
    | b"?100" => (true,  (2#2, 0b0100#4))
    | b"1000" => (true,  (3#2, 0b1000#4))
    | _       => (false, (0#2, 0b0000#4)))

/-- 4-port round-robin blocking-ack arbiter (`10` FF, sync-reset only). -/
def stepArbiter4 (priEnc4 : fn (.bits 4) PriEnc4Res)
    (arg : QExpr var fn (.pair Arbiter4State.qtype Arbiter4StepIn.qtype)) :
    QEExpr var fn Arbiter4State.qtype :=
  (quartz|
    let (st, inp) := $arg
    let blocked   := st.grantValid && ((st.grant &&& inp.ack) == 0#4)
    let mRes      := priEnc4(inp.req &&& (st.mask ++ false))
    let rRes      := priEnc4(inp.req)
    let mVal      := mRes.1
    let rVal      := rRes.1
    let winIdx    := if mVal then mRes.2.1 else rRes.2.1
    let winGrant  := if mVal then mRes.2.2 else rRes.2.2
    let newMask   := $qMux4(winIdx, 0b111#3, 0b110#3, 0b100#3, 0b000#3)
    $(qResetIf Arbiter4State.qtype (quartz| inp.rst) (quartz|
      { st with
        grant        := if blocked then st.grant else if rVal then winGrant else 0#4,
        grantValid   := if blocked then st.grantValid else rVal,
        grantEncoded := if blocked then st.grantEncoded else if rVal then winIdx else 0#2,
        mask         := if (blocked || !rVal) then st.mask else newMask })))

/-- Build an `AxiAddrPayload` from a slave address channel and masked `id`. -/
def mkCrossbarAddrPayload (sAddr : QExpr var fn AxiSlaveAddrChan.qtype)
    (idMux : QExpr var fn .bool) : QEExpr var fn AxiAddrPayload.qtype :=
  (quartz|
    let a := $sAddr
    { id     := $idMux, addr  := a.addr,  len   := a.len,
      size   := a.size, burst := a.burst, lock  := a.lock,
      cache  := a.cache, prot := a.prot,  qos   := a.qos,
      region := 0#4 : AxiAddrPayload.qtype })

/-- Shared 2-thread address router (`28` FF, `.array`-indexed `threads[0..1]`, zero `Bool`-dependent
field hacks). Returns `(routerNext, startTxn)` where `startTxn = idleMiss || tStart` drives
write-channel `mWcValid`. -/
def stepCrossbarAddrRouter
    (rst sAid : QExpr var fn .bool) (aaddrTop4 : QExpr var fn (.bits 4))
    (sAvalid mAready extraHold mRcReady sCplId sCplValid : QExpr var fn .bool)
    (st : QExpr var fn CrossbarAddrRouterState.qtype) :
    QEExpr var fn (.pair CrossbarAddrRouterState.qtype .bool) :=
  (quartz|
    let s        := $st
    let ctrl     := s.ctrl
    let trk      := s.track
    let t0       := trk.threads[0#1]
    let t1       := trk.threads[1#1]
    let sCplV    := $sCplValid
    let sCplI    := $sCplId
    let stateReg := ctrl.state
    let (hit, selComb) := $decodeCrossbarAperture($aaddrTop4)
    let idleReq  := !stateReg && $sAvalid && !ctrl.sAready
    let idleHit  := idleReq && hit
    let idleMiss := idleReq && !hit
    let act0     := t0.count != 0#5
    let act1     := t1.count != 0#5
    let m0       := act0 && (t0.id == $sAid)
    let m1       := act1 && (t1.id == $sAid)
    let anyM     := m0 || m1
    let canAcc   := !(trk.transCount[4] && !sCplV) &&
      (((m0 && (t0.m == selComb)) || (m1 && (t1.m == selComb))) ||
       (!(act0 && act1) && !anyM))
    let tStart   := idleHit && canAcc
    let startTxn := idleMiss || tStart
    let inc0     := tStart && (if anyM then m0 else !act0)
    let inc1     := tStart && (if anyM then m1 else (act0 && !act1))
    let t0Next : AxiThreadSlot.qtype :=
      { id    := if inc0 then $sAid else t0.id,
        m     := if inc0 then selComb else t0.m,
        count := $qStepUpDown(t0.count, inc0, sCplV && act0 && (t0.id == sCplI)) }
    let t1Next : AxiThreadSlot.qtype :=
      { id    := if inc1 then $sAid else t1.id,
        m     := if inc1 then selComb else t1.m,
        count := $qStepUpDown(t1.count, inc1, sCplV && act1 && (t1.id == sCplI)) }
    let thr1     := trk.threads[0#1 := t0Next]
    let thr2     := thr1[1#1 := t1Next]
    let trkNext : AxiThreadTrack2.qtype :=
      { transCount := $qStepUpDown(trk.transCount, tStart, sCplV), threads := thr2 }
    let mAvalHold := ctrl.mAvalid && !$mAready
    let mRcHold   := ctrl.mRcValid && !$mRcReady
    let allDone   := !mAvalHold && !$extraHold && !mRcHold
    let ctrlNext : CrossbarAddrCtrl.qtype :=
      { state    := if stateReg then !allDone else startTxn,
        sAready  := stateReg && allDone,
        mAvalid  := if idleMiss then false else if tStart then true else mAvalHold,
        mSelect  := if idleHit then selComb else ctrl.mSelect,
        mDecerr  := if idleMiss then true else if tStart then false else ctrl.mDecerr,
        mRcValid := if idleMiss then true else if tStart then false else mRcHold }
    let routerNext := $(qResetIf CrossbarAddrRouterState.qtype rst (quartz|
      { ctrl := ctrlNext, track := trkNext : CrossbarAddrRouterState.qtype }))
    (routerNext, startTxn))

/-- Shared generic 3-master fanout over `.array MState 3`, eliminating `m0`/`m1`/`m2` duplication.
-/
def stepMasterFanout3 {MState MIn MOut : QType}
    (masterFn : fn (.pair MState MIn) (.pair MState MOut))
    (masters : QExpr var fn (.array MState 3))
    (in0 in1 in2 : QExpr var fn MIn) :
    QEExpr var fn (.pair (.array MState 3) (.array MOut 3)) :=
  (quartz|
    let ms := $masters
    let (s0, o0) := masterFn((ms[0#2], $in0))
    let (s1, o1) := masterFn((ms[1#2], $in1))
    let (s2, o2) := masterFn((ms[2#2], $in2))
    let ms1 := ms[0#2 := s0]
    let ms2 := ms1[1#2 := s1]
    let ms3 := ms2[2#2 := s2]
    let out0 : .array MOut 3 := const((QType.array MOut 3).default)
    let out1 := out0[0#2 := o0]
    let out2 := out1[1#2 := o1]
    let out3 := out2[2#2 := o2]
    (ms3, out3))

/-- Shared 4-port response arbiter & response-channel selector (`3` masters + `1` `decerr` sink),
reused identically across Read `R` and Write `B` channels. -/
def stepCrossbarRespArb4
    (arb4Fn : fn (.pair Arbiter4State.qtype Arbiter4StepIn.qtype) Arbiter4State.qtype)
    (rst sRespReady : QExpr var fn .bool)
    (id0 id1 id2 decId : QExpr var fn .bool)
    (v0 v1 v2 decV : QExpr var fn .bool)
    (ack0 ack1 ack2 decAck : QExpr var fn .bool)
    (arbSt : QExpr var fn Arbiter4State.qtype) :
    QEExpr var fn RespArb4Out.qtype :=
  (quartz|
    let a      := $arbSt
    let genc   := a.grantEncoded
    let gval   := a.grantValid
    let grant  := a.grant
    let fire   := gval && $sRespReady
    let rdy0   := fire && (genc == AxiAperture.m0)
    let rdy1   := fire && (genc == AxiAperture.m1)
    let rdy2   := fire && (genc == AxiAperture.m2)
    let decRdy := fire && (genc == AxiAperture.decerr)
    let selId  := $qMux4(genc, $id0, $id1, $id2, $decId)
    let selVal := gval && $qMux4(genc, $v0, $v1, $v2, $decV)
    let arbIn : Arbiter4StepIn.qtype :=
      { rst := $rst,
        req :=
          ($decV && !grant[3]) ++ ($v2 && !grant[2]) ++ ($v1 && !grant[1]) ++ ($v0 && !grant[0]),
        ack :=
          (grant[3] && $decAck) ++ (grant[2] && $ack2) ++ (grant[1] && $ack1) ++ (grant[0] &&
            $ack0) }
    let arbNext := arb4Fn((a, arbIn))
    { arbNext  := arbNext, mRdy0 := rdy0, mRdy1 := rdy1, mRdy2 := rdy2,
      decRdy   := decRdy, selId := selId, selValid := selVal : RespArb4Out.qtype })

end Helpers

/-! ## 3. Read & Write Crossbar Channels (`259` FF + `495` FF = `754` FF) -/

section CrossbarCores
variable {var : QType → Type} {fn : QType → QType → Type}

def stepCrossbarRdMaster
    (arg : QExpr var fn (.pair CrossbarRdMasterState.qtype RdMasterStepIn.qtype)) :
    QEExpr var fn (.pair CrossbarRdMasterState.qtype RdMasterStepOut.qtype) :=
  (quartz|
    let (st, inp) := $arg
    let aGrant  := st.arb.grant
    let aGval   := st.arb.grantValid
    let aGenc   := st.arb.grantEncoded
    let arRdy   := st.ar.sReady
    let tStart  := inp.intArvalid && arRdy && aGval
    let tCpl    := inp.mRvalid && inp.mRlast && inp.intRready
    let arbNext := $stepArbiter1(inp.rst,
                     inp.intArvalid && !aGrant && !(st.tc[2] && !tCpl),
                     aGrant && inp.intArvalid && arRdy, st.arb)
    let arPayIn := $mkCrossbarAddrPayload(inp.sAr, !aGenc && inp.sAr.id)
    let arNext  := $stepAddrSimpleSlice(inp.rst, aGval && inp.intArvalid, arPayIn, inp.mArready,
      st.ar)
    let stNext : CrossbarRdMasterState.qtype :=
      { tc  := if inp.rst then 0#3 else $qStepUpDown(st.tc, tStart, tCpl),
        arb := arbNext, ar := arNext }
    let mArOut : AxiAddrChan.qtype :=
      { payload := st.ar.payload, user := false, valid := st.ar.mValid }
    let outVal : RdMasterStepOut.qtype :=
      { intArready := !aGenc && aGval && arRdy, mAr := mArOut }
    (stNext, outVal))

def stepCrossbarRd
    (arb4Fn : fn (.pair Arbiter4State.qtype Arbiter4StepIn.qtype) Arbiter4State.qtype)
    (rdMasterFn : fn (.pair CrossbarRdMasterState.qtype RdMasterStepIn.qtype)
                     (.pair CrossbarRdMasterState.qtype RdMasterStepOut.qtype))
    (rst : QExpr var fn .bool) (sAr : QExpr var fn AxiSlaveAddrChan.qtype)
    (sRready : QExpr var fn .bool) (mRd : QExpr var fn AxiMasterRdInArray3.qtype)
    (st : QExpr var fn CrossbarRdState.qtype) :
    QEExpr var fn (.pair CrossbarRdState.qtype CrossbarRdOut.qtype) :=
  (quartz|
    let s      := $st
    let mRdArr := ($mRd).ports
    let p0     := mRdArr[0#2]; let p1 := mRdArr[1#2]; let p2 := mRdArr[2#2]
    let decSt  := s.decerr
    let rGenc  := s.rArb.grantEncoded
    let rlstMux := $qMux4(rGenc, p0.rlast, p1.rlast, p2.rlast, decSt.rlast)
    let rAckCommon := $sRready && rlstMux
    let rArbOut := $(stepCrossbarRespArb4 arb4Fn rst sRready
                      (quartz| p0.rid) (quartz| p1.rid) (quartz| p2.rid) (quartz| decSt.rid)
                      (quartz| p0.rvalid) (quartz| p1.rvalid) (quartz| p2.rvalid) (quartz|
                        decSt.rvalid)
                      (quartz| p0.rvalid && rAckCommon) (quartz| p1.rvalid && rAckCommon)
                      (quartz| p2.rvalid && rAckCommon) (quartz| decSt.rvalid && $sRready &&
                        decSt.rlast)
                      (quartz| s.rArb))
    let mIn0 : RdMasterStepIn.qtype :=
      { rst := $rst, sAr := $sAr,
        intArvalid := s.addr.ctrl.mAvalid && (s.addr.ctrl.mSelect == AxiAperture.m0),
        intRready := rArbOut.mRdy0, mArready := p0.arready, mRlast := p0.rlast,
          mRvalid := p0.rvalid }
    let mIn1 : RdMasterStepIn.qtype :=
      { rst := $rst, sAr := $sAr,
        intArvalid := s.addr.ctrl.mAvalid && (s.addr.ctrl.mSelect == AxiAperture.m1),
        intRready := rArbOut.mRdy1, mArready := p1.arready, mRlast := p1.rlast,
          mRvalid := p1.rvalid }
    let mIn2 : RdMasterStepIn.qtype :=
      { rst := $rst, sAr := $sAr,
        intArvalid := s.addr.ctrl.mAvalid && (s.addr.ctrl.mSelect == AxiAperture.m2),
        intRready := rArbOut.mRdy2, mArready := p2.arready, mRlast := p2.rlast,
          mRvalid := p2.rvalid }
    let (mNext,
      mOuts) :=
        $(stepMasterFanout3 rdMasterFn (quartz| s.masters) (quartz| mIn0) (quartz| mIn1) (quartz|
          mIn2))
    let o0 := mOuts[0#2]; let o1 := mOuts[1#2]; let o2 := mOuts[2#2]
    let decLenZero := decSt.len == 0#8
    let decLenDec  := decSt.len - 1#8
    let decStep    := rArbOut.decRdy && !decLenZero
    let decNext := $(qResetIf CrossbarRdDecerrState.qtype rst (quartz|
      { rid    := if (!decSt.rvalid && s.addr.ctrl.mRcValid) then ($sAr).id else decSt.rid,
        rlast  := if decSt.rvalid then (if decStep then (decLenDec == 0#8) else decSt.rlast)
                  else if s.addr.ctrl.mRcValid then (($sAr).len == 0#8) else decSt.rlast,
        rvalid := if decSt.rvalid then (if (rArbOut.decRdy && decLenZero) then false else true)
                  else s.addr.ctrl.mRcValid,
        len    := if decSt.rvalid then (if decStep then decLenDec else decSt.len)
                  else if s.addr.ctrl.mRcValid then ($sAr).len else decSt.len
        : CrossbarRdDecerrState.qtype }))
    let addrMReady := $qMux3(s.addr.ctrl.mSelect, o0.intArready, o1.intArready, o2.intArready)
    let (addrNext,
      _) := $(stepCrossbarAddrRouter rst (quartz| ($sAr).id) (quartz| ($sAr).addr[31:28])
                            (quartz| ($sAr).valid) (quartz| addrMReady) (quartz| false) (quartz|
                              !decSt.rvalid)
                            (quartz| rArbOut.selId) (quartz| rArbOut.selValid && $sRready &&
                              rlstMux) (quartz| s.addr))
    let mAr0 : .array AxiAddrChan.qtype 3 := const((QType.array AxiAddrChan.qtype 3).default)
    let mAr1 := mAr0[0#2 := o0.mAr]; let mAr2 := mAr1[1#2 := o1.mAr];
      let mAr3 := mAr2[2#2 := o2.mAr]
    let rdy0 : .array .bool 3 := const((QType.array .bool 3).default)
    let rdy1 := rdy0[0#2 := rArbOut.mRdy0]; let rdy2 := rdy1[1#2 := rArbOut.mRdy1];
      let rdy3 := rdy2[2#2 := rArbOut.mRdy2]
    let sROut : AxiRChan.qtype :=
      { id   := rArbOut.selId, last := rlstMux, user := false, valid := rArbOut.selValid,
        data := $qMux4(rGenc, p0.rdata, p1.rdata, p2.rdata, 0#32),
        resp := $qMux4(rGenc, p0.rresp, p1.rresp, p2.rresp, AxiResp.decerr) }
    ({ addr := addrNext, rArb := rArbOut.arbNext, decerr := decNext,
      masters := mNext : CrossbarRdState.qtype },
     { sArready := s.addr.ctrl.sAready, sR := sROut,
       mAr := { ports := mAr3 : AxiMasterAddrArray3.qtype },
         mRready := rdy3 : CrossbarRdOut.qtype }))

def stepCrossbarWrMaster
    (arg : QExpr var fn (.pair CrossbarWrMasterState.qtype WrMasterStepIn.qtype)) :
    QEExpr var fn (.pair CrossbarWrMasterState.qtype WrMasterStepOut.qtype) :=
  let rstOwn : CrossbarWrMasterOwnState.qtype.interp :=
    CrossbarWrMasterOwnState.toQ
      { transCount := 0#3, wSelectNew := 1#1, wSelect := 0#1, wSelectValid := 0#1 }
  (quartz|
    let (st, inp) := $arg
    let own       := st.own
    let aGrant    := st.arb.grant
    let aGval     := st.arb.grantValid
    let aGenc     := st.arb.grantEncoded
    let awRdy     := st.aw.sReady
    let wRdy      := st.w.sReady
    let wValMux   := inp.intWvalid && own.wSelectValid
    let aAck      := aGrant && inp.intAwvalid && awRdy
    let loadWs    := aGval && !own.wSelectValid && own.wSelectNew
    let wsValComb :=
      if loadWs then true else (own.wSelectValid && !(wValMux && wRdy && inp.sWpay.last))
    let tStart    := inp.intAwvalid && awRdy && aGval
    let tCpl      := inp.mBvalid && inp.intBready
    let aReq      := inp.intAwvalid && !aGrant && !(own.transCount[2] && !tCpl) && !wsValComb
    let ownComb : CrossbarWrMasterOwnState.qtype :=
      { transCount   := $qStepUpDown(own.transCount, tStart, tCpl),
        wSelectNew   := if loadWs then false else (own.wSelectNew || !aGval || aAck),
        wSelect      := if loadWs then aGenc else own.wSelect,
        wSelectValid := wsValComb }
    let arbNext := $stepArbiter1(inp.rst, aReq, aAck, st.arb)
    let awPayIn := $mkCrossbarAddrPayload(inp.sAw, !aGenc && inp.sAw.id)
    let awNext  := $stepAddrSimpleSlice(inp.rst, aGval && inp.intAwvalid, awPayIn, inp.mAwready,
      st.aw)
    let wNext   := $stepWSkidSlice(inp.rst, wValMux, inp.sWpay, inp.mWready, st.w)
    let stNext : CrossbarWrMasterState.qtype :=
      { own := if inp.rst then const(rstOwn) else ownComb, arb := arbNext, aw := awNext,
        w := wNext }
    let mAwOut : AxiAddrChan.qtype :=
      { payload := st.aw.payload, user := false, valid := st.aw.mValid }
    let mWOut : AxiWChan.qtype :=
      { payload := st.w.main.payload, user := false, valid := st.w.main.valid }
    let outVal : WrMasterStepOut.qtype :=
      { intAwready := !aGenc && aGval && awRdy,
        intWready  := !own.wSelect && own.wSelectValid && wRdy,
        mAw := mAwOut, mW := mWOut }
    (stNext, outVal))

def stepCrossbarWr
    (arb4Fn : fn (.pair Arbiter4State.qtype Arbiter4StepIn.qtype) Arbiter4State.qtype)
    (wrMasterFn : fn (.pair CrossbarWrMasterState.qtype WrMasterStepIn.qtype)
                     (.pair CrossbarWrMasterState.qtype WrMasterStepOut.qtype))
    (rst : QExpr var fn .bool) (sAw : QExpr var fn AxiSlaveAddrChan.qtype)
    (sW : QExpr var fn AxiWChan.qtype) (sBready : QExpr var fn .bool)
    (mWr : QExpr var fn AxiMasterWrInArray3.qtype) (st : QExpr var fn CrossbarWrState.qtype) :
    QEExpr var fn (.pair CrossbarWrState.qtype CrossbarWrOut.qtype) :=
  (quartz|
    let s      := $st
    let mWrArr := ($mWr).ports
    let p0     := mWrArr[0#2]; let p1 := mWrArr[1#2]; let p2 := mWrArr[2#2]
    let s0     := s.s0
    let bGenc  := s.bArb.grantEncoded
    let wFwd   := ($sW).valid && s0.wSelectValid && !s0.wDrop
    let bArbOut := $(stepCrossbarRespArb4 arb4Fn rst sBready
                      (quartz| p0.bid) (quartz| p1.bid) (quartz| p2.bid) (quartz| s0.decerrBid)
                      (quartz| p0.bvalid) (quartz| p1.bvalid) (quartz| p2.bvalid) (quartz|
                        s0.decerrBvalid)
                      (quartz| p0.bvalid && $sBready) (quartz| p1.bvalid && $sBready)
                      (quartz| p2.bvalid && $sBready) (quartz| s0.decerrBvalid && $sBready)
                      (quartz| s.bArb))
    let mIn0 : WrMasterStepIn.qtype :=
      { rst := $rst, sAw := $sAw, sWpay := ($sW).payload,
        intAwvalid := s.addr.ctrl.mAvalid && (s.addr.ctrl.mSelect == AxiAperture.m0),
        intWvalid  := wFwd && (s0.wSelect == AxiAperture.m0),
        intBready  := bArbOut.mRdy0, mAwready := p0.awready, mWready := p0.wready,
          mBvalid := p0.bvalid }
    let mIn1 : WrMasterStepIn.qtype :=
      { rst := $rst, sAw := $sAw, sWpay := ($sW).payload,
        intAwvalid := s.addr.ctrl.mAvalid && (s.addr.ctrl.mSelect == AxiAperture.m1),
        intWvalid  := wFwd && (s0.wSelect == AxiAperture.m1),
        intBready  := bArbOut.mRdy1, mAwready := p1.awready, mWready := p1.wready,
          mBvalid := p1.bvalid }
    let mIn2 : WrMasterStepIn.qtype :=
      { rst := $rst, sAw := $sAw, sWpay := ($sW).payload,
        intAwvalid := s.addr.ctrl.mAvalid && (s.addr.ctrl.mSelect == AxiAperture.m2),
        intWvalid  := wFwd && (s0.wSelect == AxiAperture.m2),
        intBready  := bArbOut.mRdy2, mAwready := p2.awready, mWready := p2.wready,
          mBvalid := p2.bvalid }
    let (mNext,
      mOuts) :=
        $(stepMasterFanout3 wrMasterFn (quartz| s.masters) (quartz| mIn0) (quartz| mIn1) (quartz|
          mIn2))
    let o0 := mOuts[0#2]; let o1 := mOuts[1#2]; let o2 := mOuts[2#2]
    let sWreadyOut := s0.wDrop || $qMux3(s0.wSelect, o0.intWready, o1.intWready, o2.intWready)
    let wBeatLast  := ($sW).valid && sWreadyOut && ($sW).payload.last
    let wcLoad     := s.mWcValid && !s0.wSelectValid
    let s0Next := $(qResetIf CrossbarWrSlaveState.qtype rst (quartz|
      { wSelect      := if wcLoad then s.addr.ctrl.mSelect else s0.wSelect,
        wDrop        := if wcLoad then s.addr.ctrl.mDecerr else (s0.wDrop && !wBeatLast),
        wSelectValid := if wcLoad then true else (s0.wSelectValid && !wBeatLast),
        decerrBid    :=
          if (!s0.decerrBvalid && s.addr.ctrl.mRcValid) then ($sAw).id else s0.decerrBid,
        decerrBvalid := if s0.decerrBvalid then !bArbOut.decRdy else s.addr.ctrl.mRcValid
        : CrossbarWrSlaveState.qtype }))
    let addrMReady := $qMux3(s.addr.ctrl.mSelect, o0.intAwready, o1.intAwready, o2.intAwready)
    let wcHold := s.mWcValid && s0.wSelectValid
    let (addrNext,
      startTxn) := $(stepCrossbarAddrRouter rst (quartz| ($sAw).id) (quartz| ($sAw).addr[31:28])
                                   (quartz| ($sAw).valid) (quartz| addrMReady) (quartz| wcHold)
                                     (quartz| !s0.decerrBvalid)
                                   (quartz| bArbOut.selId) (quartz| bArbOut.selValid &&
                                     $sBready) (quartz| s.addr))
    let mWcValidNext := if $rst then false else if startTxn then true else wcHold
    let mAw0 : .array AxiAddrChan.qtype 3 := const((QType.array AxiAddrChan.qtype 3).default)
    let mAw1 := mAw0[0#2 := o0.mAw]; let mAw2 := mAw1[1#2 := o1.mAw];
      let mAw3 := mAw2[2#2 := o2.mAw]
    let mW0 : .array AxiWChan.qtype 3 := const((QType.array AxiWChan.qtype 3).default)
    let mW1 := mW0[0#2 := o0.mW]; let mW2 := mW1[1#2 := o1.mW]; let mW3 := mW2[2#2 := o2.mW]
    let br0 : .array .bool 3 := const((QType.array .bool 3).default)
    let br1 := br0[0#2 := bArbOut.mRdy0]; let br2 := br1[1#2 := bArbOut.mRdy1];
      let br3 := br2[2#2 := bArbOut.mRdy2]
    -- Spec §5 guardrail: silicon ignores `mWr.bresp`, returning `okay` for mapped writes and
    -- `decerr` for unmapped.
    let sBOut : AxiBChan.qtype :=
      { id   := bArbOut.selId,
        resp := if (bGenc == AxiAperture.decerr) then AxiResp.decerr else AxiResp.okay,
        user := false, valid := bArbOut.selValid }
    ({ addr := addrNext, mWcValid := mWcValidNext, bArb := bArbOut.arbNext,
       s0 := s0Next, masters := mNext : CrossbarWrState.qtype },
     { sAwready := s.addr.ctrl.sAready, sWready := sWreadyOut, sB := sBOut,
       mAw := { ports := mAw3 : AxiMasterAddrArray3.qtype },
       mWb := { w := mW3, bready := br3 : AxiMasterWArray3.qtype } : CrossbarWrOut.qtype }))

/-- Exact silicon async-reset overlay for `CrossbarState` (`754` FF = `713` async-clear +
`3` async-set `wr.masters[k].own.wSelectNew = 1` + `38` preserved sync-reset-only arbiter flops). -/
def crossbarAsyncRst (st : QExpr var fn CrossbarState.qtype) :
    QEExpr var fn CrossbarState.qtype :=
  let ownRst : CrossbarWrMasterOwnState.qtype.interp :=
    CrossbarWrMasterOwnState.toQ
      { transCount := 0#3, wSelectNew := 1#1, wSelect := 0#1, wSelectValid := 0#1 }
  (quartz|
    let s := $st
    let rdClear : CrossbarRdState.qtype := const(CrossbarRdState.qtype.default)
    let wrClear : CrossbarWrState.qtype := const(CrossbarWrState.qtype.default)
    let rdMs0 := rdClear.masters
    let rdMs1 := rdMs0[0#2 := { rdMs0[0#2] with arb := s.rd.masters[0#2].arb }]
    let rdMs2 := rdMs1[1#2 := { rdMs1[1#2] with arb := s.rd.masters[1#2].arb }]
    let rdMs3 := rdMs2[2#2 := { rdMs2[2#2] with arb := s.rd.masters[2#2].arb }]
    let rdNext : CrossbarRdState.qtype := { rdClear with rArb := s.rd.rArb, masters := rdMs3 }
    let wrMs0 := wrClear.masters
    let wrMs1 := wrMs0[0#2 := { wrMs0[0#2] with own := const(ownRst),
      arb := s.wr.masters[0#2].arb }]
    let wrMs2 := wrMs1[1#2 := { wrMs1[1#2] with own := const(ownRst),
      arb := s.wr.masters[1#2].arb }]
    let wrMs3 := wrMs2[2#2 := { wrMs2[2#2] with own := const(ownRst),
      arb := s.wr.masters[2#2].arb }]
    let wrNext : CrossbarWrState.qtype := { wrClear with bArb := s.wr.bArb, masters := wrMs3 }
    { rd := rdNext, wr := wrNext : CrossbarState.qtype })

end CrossbarCores

/-- Clean Stage-4 `1 → 3` AXI4 Crossbar (`754` FF, `.array` master/thread ports, explicit `rst`). -/
def qAxiCrossbar : QSeqModule CrossbarIn.qtype CrossbarState.qtype CrossbarOut.qtype :=
  mkSeq "axi_crossbar_1_3_20_20" fun {_var _fn} =>
    (quartz|
      let fn priEnc4 (x : .bits 4) : PriEnc4Res := $priEnc4Body(x)
      let fn arb4 (a : .pair Arbiter4State.qtype Arbiter4StepIn.qtype) : Arbiter4State.qtype :=
        $(stepArbiter4 priEnc4 (quartz| a))
      let fn rdMaster (m : .pair CrossbarRdMasterState.qtype RdMasterStepIn.qtype) :
          .pair CrossbarRdMasterState.qtype RdMasterStepOut.qtype := $stepCrossbarRdMaster(m)
      let fn wrMaster (m : .pair CrossbarWrMasterState.qtype WrMasterStepIn.qtype) :
          .pair CrossbarWrMasterState.qtype WrMasterStepOut.qtype := $stepCrossbarWrMaster(m)
      fn step (arg) :=
        let (st, inp) := arg
        let (rdStNext, rdOut) := $(stepCrossbarRd arb4 rdMaster (quartz| inp.rst)
                                     (quartz| inp.sAr) (quartz| inp.sRready) (quartz| inp.mRd)
                                       (quartz| st.rd))
        let (wrStNext, wrOut) := $(stepCrossbarWr arb4 wrMaster (quartz| inp.rst)
                                     (quartz| inp.sAw) (quartz| inp.sW) (quartz| inp.sBready)
                                       (quartz| inp.mWr) (quartz| st.wr))
        ({ rd := rdStNext, wr := wrStNext : CrossbarState.qtype },
         { sAwready := wrOut.sAwready, sWready := wrOut.sWready, sB := wrOut.sB,
           sArready := rdOut.sArready, sR      := rdOut.sR,
           mAw      := wrOut.mAw,      mWb     := wrOut.mWb,
           mAr      := rdOut.mAr,      mRready := rdOut.mRready : CrossbarOut.qtype }))

/-! ## 4. Clean `axi_axil_adapter` V2 (`248` FF = `120` Rd + `128` Wr) -/

section AdapterCores
variable {var : QType → Type} {fn : QType → QType → Type}

def stepAdapterRd
    (rst : QExpr var fn .bool) (sAr : QExpr var fn AxiAdapterAddrChan.qtype)
    (sRready mArready : QExpr var fn .bool) (mR : QExpr var fn AxiLiteR.qtype)
    (st : QExpr var fn AdapterRdState.qtype) : QEExpr var fn AdapterRdState.qtype :=
  (quartz|
    let s         := $st
    let ar        := $sAr
    let stateReg  := s.state
    let arAccept  := s.sArready && ar.valid
    let rAccept   := s.mRready && ($mR).valid
    let burstZero := s.burst == 0#8
    let addrIncr  := s.addr + $qBurstStepBytes(s.burstSize)
    let idleTake  := !stateReg && arAccept
    let dataBeat  := stateReg && rAccept
    let nextBeat  := dataBeat && !burstZero
    let notMArval := !s.mAr.valid
    let addrComb  := if stateReg then (if rAccept then addrIncr else s.addr)
                                 else (if arAccept then ar.addr else s.addr)
    let sRNext : AxiRNoUserChan.qtype :=
      { s.sR with
        rid    := if dataBeat then s.id else s.sR.rid,
        rdata  := if dataBeat then ($mR).data else s.sR.rdata,
        rresp  := if dataBeat then ($mR).resp else s.sR.rresp,
        rlast  := if dataBeat then burstZero else s.sR.rlast,
        rvalid := if dataBeat then true else (s.sR.rvalid && !$sRready) }
    let mArNext : AxiLiteAddr.qtype :=
      { addr  := if stateReg then (if nextBeat then addrIncr else s.mAr.addr)
                             else (if arAccept then ar.addr else s.mAr.addr),
        prot  := if idleTake then ar.prot else s.mAr.prot,
        valid :=
          if (nextBeat || (!stateReg && arAccept)) then true else (s.mAr.valid && !$mArready) }
    $(qResetIf AdapterRdState.qtype rst (quartz|
      { state     := if stateReg then (if rAccept then !burstZero else true) else arAccept,
        id        := if idleTake then ar.id else s.id,
        addr      := addrComb,
        burst     := if stateReg then (if rAccept then (s.burst - 1#8) else s.burst)
                                 else (if arAccept then ar.len else s.burst),
        burstSize := if idleTake then ar.size else s.burstSize,
        sArready  := if stateReg then (if (rAccept && burstZero) then notMArval else false)
                                 else (if arAccept then false else notMArval),
        sR        := sRNext,
        mAr       := mArNext,
        mRready   := if stateReg then (if rAccept then false else (!s.sR.rvalid && notMArval))
                                 else false : AdapterRdState.qtype })))

def stepAdapterWr
    (rst : QExpr var fn .bool) (sAw : QExpr var fn AxiAdapterAddrChan.qtype)
    (sW : QExpr var fn AxiAdapterWChan.qtype) (sBready mAwready mWready : QExpr var fn .bool)
    (mB : QExpr var fn AxiLiteB.qtype) (st : QExpr var fn AdapterWrState.qtype) :
    QEExpr var fn AdapterWrState.qtype :=
  (quartz|
    let s         := $st
    let aw        := $sAw
    let w         := $sW
    let isIdle    := s.state == AdapterWrFsm.idle
    let isData    := s.state == AdapterWrFsm.data
    let isResp    := s.state == AdapterWrFsm.resp
    let awAccept  := s.sOut.awready && aw.valid
    let wAccept   := s.sOut.wready && w.valid
    let bAccept   := s.mBready && ($mB).valid
    let idleTake  := isIdle && awAccept
    let dataTake  := isData && wAccept
    let respTake  := isResp && bAccept
    let respMore  := respTake && s.burstActive
    let respDone  := respTake && !s.burstActive
    let notMAwval := !s.mAw.valid
    let notMWval  := !s.mW.valid
    let canBready := !s.sOut.bvalid && notMAwval
    let slNext : AxiWrSlaveOut.qtype :=
      { awready := if isIdle then (if awAccept then false else notMAwval)
                             else (if respDone then notMAwval else false),
        wready  := if idleTake then notMWval
                   else if isData then (if wAccept then false else notMWval)
                   else if respMore then notMWval else false,
        bid     := if respTake then s.id else s.sOut.bid,
        bresp   := if (respTake && (s.firstTransfer || (($mB).resp != AxiResp.okay)))
                   then ($mB).resp else s.sOut.bresp,
        bvalid  := if respDone then true else (s.sOut.bvalid && !$sBready) }
    let mAwNext : AxiLiteAddr.qtype :=
      { addr  := if idleTake then aw.addr else if respMore then s.addr else s.mAw.addr,
        prot  := if idleTake then aw.prot else s.mAw.prot,
        valid := if (idleTake || respMore) then true else (s.mAw.valid && !$mAwready) }
    let mWNext : AxiLiteW.qtype :=
      { data  := if dataTake then w.data else s.mW.data,
        strb  := if dataTake then w.strb else s.mW.strb,
        valid := if dataTake then true else (s.mW.valid && !$mWready) }
    -- Spec §5 guardrail: `AdapterWrFsm.reserved2` falls back to `idle`.
    let stateNext := (
      match s.state with
      | AdapterWrFsm.idle      => if awAccept then AdapterWrFsm.data else AdapterWrFsm.idle
      | AdapterWrFsm.data      => if wAccept then AdapterWrFsm.resp else AdapterWrFsm.data
      | AdapterWrFsm.resp      =>
        if bAccept then (if s.burstActive then AdapterWrFsm.data else AdapterWrFsm.idle)
                                  else AdapterWrFsm.resp
      | AdapterWrFsm.reserved2 => AdapterWrFsm.idle
      | _                      => AdapterWrFsm.idle)
    $(qResetIf AdapterWrState.qtype rst (quartz|
      { state         := stateNext,
        id            := if idleTake then aw.id else s.id,
        addr          := if idleTake then aw.addr
                         else if dataTake then (s.addr + $qBurstStepBytes(s.burstSize))
                         else s.addr,
        burst         := if idleTake then aw.len else if dataTake then (s.burst - 1#8) else s.burst,
        burstSize     := if idleTake then aw.size else s.burstSize,
        burstActive   :=
          if idleTake then true else if dataTake then (s.burst != 0#8) else s.burstActive,
        firstTransfer := if isIdle then true else if respTake then false else s.firstTransfer,
        sOut          := slNext,
        mAw           := mAwNext,
        mW            := mWNext,
        mBready       := if dataTake then canBready
                         else if isResp then (if bAccept then false else canBready)
                         else false : AdapterWrState.qtype })))

/-- Pure Moore output projection for `AxiAxilAdapterState`. -/
def adapterCombOut (st : QExpr var fn AxiAxilAdapterState.qtype) :
    QEExpr var fn AxiAxilAdapterOut.qtype :=
  (quartz|
    let s := $st
    { wrSlave  := s.wr.sOut, sArready := s.rd.sArready, rdSlave := s.rd.sR,
      mAw      := s.wr.mAw,  mW       := s.wr.mW,       mBready := s.wr.mBready,
      mAr      := s.rd.mAr,  mRready  := s.rd.mRready : AxiAxilAdapterOut.qtype })

end AdapterCores

/-- Clean Stage-4 `axi_axil_adapter` (`248` FF = `120` Rd + `128` Wr, explicit `rst`). -/
def qAxiAxilAdapter :
    QSeqModule AxiAxilAdapterIn.qtype AxiAxilAdapterState.qtype AxiAxilAdapterOut.qtype :=
  mkSeq "axi_axil_adapter_20_20_1_20_1" fun {_var _fn} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let rdNext := $stepAdapterRd(inp.rst, inp.sAr, inp.sRready, inp.mArready, inp.mR, st.rd)
        let wrNext := $stepAdapterWr(inp.rst, inp.sAw, inp.sW, inp.sBready, inp.mAwready,
          inp.mWready, inp.mB, st.wr)
        let outVal := $adapterCombOut(st)
        ({ rd := rdNext, wr := wrNext : AxiAxilAdapterState.qtype }, outVal))

/-! ## 5. Dimension, Padding-Freedom & PHOAS Well-Formedness Proofs (`<= std3`) -/

theorem crossbarChannel_dims :
    CrossbarAddrRouterState.qtype.size = 28 ∧
    CrossbarRdMasterState.qtype.size = 70 ∧
    CrossbarWrMasterState.qtype.size = 150 ∧
    CrossbarRdState.qtype.size = 259 ∧
    CrossbarWrState.qtype.size = 495 ∧
    CrossbarState.qtype.size = 754 ∧
    AdapterRdState.qtype.size = 120 ∧
    AdapterWrState.qtype.size = 128 ∧
    AxiAxilAdapterState.qtype.size = 248 ∧
    CrossbarRdState.qtype.hasNoPadding = true ∧
    CrossbarWrState.qtype.hasNoPadding = true ∧
    CrossbarState.qtype.hasNoPadding = true ∧
    AxiAxilAdapterState.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crossbarAsyncRst_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {γv γf} {s1 : QExpr var1 fn1 CrossbarState.qtype} {s2 : QExpr var2 fn2 CrossbarState.qtype}
    (hs : QExprRel γv γf s1 s2) :
    QEExprRel γv γf (crossbarAsyncRst s1) (crossbarAsyncRst s2) := by
  dsimp only [crossbarAsyncRst]
  refine .letE _ hs fun _ _ => ?_
  quartz_wf

theorem qAxiAxilAdapter_wf : qAxiAxilAdapter.Wf := by
  dsimp only [QSeqModule.Wf, qAxiAxilAdapter, mkSeq,
    stepAdapterRd, stepAdapterWr, adapterCombOut, qResetIf, qBurstStepBytes]
  quartz_wf

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 400000 in
theorem qAxiCrossbar_wf : qAxiCrossbar.Wf := by
  dsimp only [QSeqModule.Wf, qAxiCrossbar, mkSeq,
    priEnc4Body, stepArbiter4, stepCrossbarRdMaster, stepCrossbarWrMaster,
    stepCrossbarRd, stepCrossbarWr, stepCrossbarAddrRouter, stepCrossbarRespArb4,
    stepMasterFanout3, stepArbiter1, stepAddrSimpleSlice, stepWSkidSlice,
    mkCrossbarAddrPayload, decodeCrossbarAperture,
    qResetIf, qStepUpDown, qMux4, qMux3]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
