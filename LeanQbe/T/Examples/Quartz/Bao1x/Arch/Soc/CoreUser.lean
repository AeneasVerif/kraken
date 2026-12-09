/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x CoreUser Privilege & ASID-to-User CAM
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser`)

Bridge-free Quartz V2 architectural module for `coreuser` (bank `2`, `187` FF core +
`32` FF co-owned `readBank` = **`219` FF** exact):
- 8-entry ASID→2-bit-user CAM (`lut : QVec (BitVec 8) 8`, `users : QVec (BitVec 2) 8`,
  plus `fallbackUser : BitVec 2`), frozen when `protect = 1` and cleared on `rst = 1`.
- Redundant 8-bit 1-hot-complement user encoder (`0x18`, `0x24`, `0x42`, `0x81`; reset `0x00`).
- Privilege-polarity bit `vexMm` and 1-cycle-delayed CSR readback registers (`coreuserRd`, `mmRd`).

Strictly RTL + `.Wf` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`) -/

public section

-- `coreuser` CSR configuration registers (`85` FF).
quartz_struct! CoreUserCsrState where
  control   : BitVec 2
  mapLo     : BitVec 32
  mapHi     : BitVec 32
  userValue : BitVec 18
  protect   : BitVec 1

-- `coreuser` 8-entry ASID→user CAM shadow state (`64 + 16 + 2 = 82` FF).
quartz_struct! CoreUserCamState where
  lut          : QVec (BitVec 8) 8
  users        : QVec (BitVec 2) 8
  fallbackUser : BitVec 2

-- `coreuser` pipeline & 1-cycle readback registers (`20` FF).
quartz_struct! CoreUserPipeState where
  enable1     : BitVec 1
  invertPriv1 : BitVec 1
  coreuserVex : BitVec 8
  vexMm       : BitVec 1
  coreuserRd  : BitVec 8
  mmRd        : BitVec 1

-- Complete `coreuser` state including co-owned `32`-FF `readBank` (`219` FF exact).
quartz_struct! CoreUserState where
  csr      : CoreUserCsrState
  cam      : CoreUserCamState
  pipe     : CoreUserPipeState
  readBank : BitVec 32

-- `coreuser` sideband inputs from CPU & boot straps.
quartz_struct! CoreUserSideIn where
  protect     : BitVec 1
  satpAsid    : BitVec 9
  privilege   : BitVec 2
  defaultUser : BitVec 2
  defaultMm   : BitVec 1

-- Complete `coreuser` input bundle (explicit `rst`, `txn`, `side`).
quartz_struct! CoreUserIn where
  rst  : BitVec 1
  txn  : CsrTxn
  side : CoreUserSideIn

-- Complete `coreuser` output bundle (`coreuserVex`, `vexMm`, registered `datR`).
quartz_struct! CoreUserOut where
  coreuserVex : BitVec 8
  vexMm       : BitVec 1
  datR        : BitVec 32

end

@[expose] public section

/-! ## 2. Named Register-Offset Constants & Pure Combinators -/

def offCoreUserControl   : Nat := 0
def offCoreUserStatus    : Nat := 1
def offCoreUserMapLo     : Nat := 2
def offCoreUserMapHi     : Nat := 3
def offCoreUserUserValue : Nat := 4
def offCoreUserProtect   : Nat := 5

/-- Shadow-register update: clears on `rst`, holds on `prot`, otherwise loads `val`. -/
@[reducible] def protNext {var fn} {n : Nat} (rst prot : QExpr var fn .bool)
    (cur val : QExpr var fn (.bits n)) : QExpr var fn (.bits n) :=
  (quartz| if $rst then 0#n else if $prot then $cur else $val)

/-- Redundant 8-bit 1-hot-complement user encoder (`0x18`, `0x24`, `0x42`, `0x81`). -/
@[reducible] def encodeCoreUser {var fn} (u : QExpr var fn (.bits 2)) : QExpr var fn (.bits 8) :=
  (quartz|
    match $u with
    | 0#2 => 0x18#8
    | 1#2 => 0x24#8
    | 2#2 => 0x42#8
    | _   => 0x81#8)

/-- Priority scan of the 8-entry ASID→user CAM (`0..7`), falling back to `fallbackUser`. -/
def lookupAsidCam {var fn}
    (lut : QExpr var fn (.array (.bits 8) 8))
    (users : QExpr var fn (.array (.bits 2) 8))
    (fallback : QExpr var fn (.bits 2))
    (asid : QExpr var fn (.bits 9)) : List Nat → QExpr var fn (.bits 2)
  | [] => fallback
  | i :: rest =>
    let idx : QExpr var fn (.bits 3) := .const (BitVec.ofNat 3 i)
    (quartz|
      if $asid == zext(9, ($lut)[$idx]) then ($users)[$idx]
      else $(lookupAsidCam lut users fallback asid rest))

/-! ## 3. `coreuser` Step & `QSeqModule` (`187` FF Core + `32` FF `readBank` = `219` FF) -/

def stepCoreUser {var fn}
    (st : QExpr var fn CoreUserState.qtype) (inp : QExpr var fn CoreUserIn.qtype) :
    QEExpr var fn (.pair CoreUserState.qtype CoreUserOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let rst := inp.rst; let txn := inp.txn; let side := inp.side
    let csr := st.csr; let cam := st.cam; let pipe := st.pipe
    let prot := side.protect
    let ctrl := csr.control; let mapLo := csr.mapLo; let mapHi := csr.mapHi
    let uval := csr.userValue
    let map64 := mapHi ++ mapLo
    let lut' := $(qMapArray 3
      (fun i cur =>
        let slice : QExpr var fn (.bits 8) := .unop (.slice (8 * i) 8) (quartz| map64)
        .ret (protNext (quartz| rst) (quartz| prot) cur slice))
      8 (quartz| cam.lut))
    let users' := $(qMapArray 3
      (fun i cur =>
        let slice : QExpr var fn (.bits 2) := .unop (.slice (2 * i) 2) (quartz| uval)
        .ret (protNext (quartz| rst) (quartz| prot) cur slice))
      8 (quartz| cam.users))
    let fb'   := $protNext(rst, prot, cam.fallbackUser, uval[17:16])
    let en1'  := $protNext(rst, prot, pipe.enable1, ctrl[0])
    let inv1' := $protNext(rst, prot, pipe.invertPriv1, ctrl[1])
    let uSel := if pipe.enable1
                then $(lookupAsidCam (quartz| cam.lut) (quartz| cam.users) (quartz|
                  cam.fallbackUser)
                        (quartz| side.satpAsid) [0, 1, 2, 3, 4, 5, 6, 7])
                else side.defaultUser
    let vex' := if rst then 0#8 else $(encodeCoreUser (quartz| uSel))
    let mm'  := if rst then false
                else if pipe.enable1 then ((side.privilege != 0#2) ^^^ pipe.invertPriv1)
                else side.defaultMm
    let csr' : CoreUserCsrState.qtype := {
      control   := $csrStorage(rst, txn, bankCoreUser, offCoreUserControl, ctrl),
      mapLo     := $csrStorage(rst, txn, bankCoreUser, offCoreUserMapLo, mapLo),
      mapHi     := $csrStorage(rst, txn, bankCoreUser, offCoreUserMapHi, mapHi),
      userValue := $csrStorage(rst, txn, bankCoreUser, offCoreUserUserValue, uval),
      protect   := $csrStorage(rst, txn, bankCoreUser, offCoreUserProtect, csr.protect)
    }
    let cam' : CoreUserCamState.qtype := { lut := lut', users := users', fallbackUser := fb' }
    let pipe' : CoreUserPipeState.qtype := {
      enable1 := en1', invertPriv1 := inv1',
      coreuserVex := vex', vexMm := mm',
      coreuserRd := if rst then 0#8 else pipe.coreuserVex,
      mmRd       := if rst then false else pipe.vexMm
    }
    let rbCur : CsrReadBankState 32 := { datR := st.readBank }
    let (rb',
      datR) := $(stepReadBankTable (outW := 32) bankCoreUser (quartz| rbCur) (quartz| txn.adr)
      [ rbEntry offCoreUserControl   (quartz| csr.control)
      , rbEntry offCoreUserStatus    (quartz| pipe.mmRd ++ pipe.coreuserRd)
      , rbEntry offCoreUserMapLo     (quartz| csr.mapLo)
      , rbEntry offCoreUserMapHi     (quartz| csr.mapHi)
      , rbEntry offCoreUserUserValue (quartz| csr.userValue)
      , rbEntry offCoreUserProtect   (quartz| csr.protect) ])
    let st' : CoreUserState.qtype := { csr := csr', cam := cam', pipe := pipe',
      readBank := rb'.datR }
    let out : CoreUserOut.qtype := { coreuserVex := pipe.coreuserVex, vexMm := pipe.vexMm,
      datR := datR }
    (st', out))

def qCoreUser : QSeqModule CoreUserIn.qtype CoreUserState.qtype CoreUserOut.qtype :=
  mkSeq "coreuser" (quartz|
    fn step_coreuser (arg : .pair CoreUserState.qtype CoreUserIn.qtype) :
        .pair CoreUserState.qtype CoreUserOut.qtype :=
      $(stepCoreUser (quartz| arg.1) (quartz| arg.2)))

/-! ## 4. Exact Flop-Count, Zero-Padding, & `.Wf` Proofs (`<= std3`) -/

theorem coreUser_layout_checks :
    CoreUserCsrState.qtype.size = 85 ∧
    CoreUserCamState.qtype.size = 82 ∧
    CoreUserPipeState.qtype.size = 20 ∧
    CoreUserState.qtype.size = 219 ∧
    CoreUserState.qtype.hasNoPadding = true := by
  decide

theorem qCoreUser_wf : qCoreUser.Wf := by
  dsimp only [QSeqModule.Wf, qCoreUser, mkSeq, stepCoreUser,
    qMapArray, protNext, encodeCoreUser, lookupAsidCam,
    stepReadBankTable, stepReadBankTableDyn, muxReadBankTable, rbEntry]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
