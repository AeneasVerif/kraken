/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC Dynamic-Bank Interrupt Array (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray`)

Single dynamic-`bankId` (`QExpr (.bits 6)`) Quartz architectural specification shared across
all `20` LiteX `irqarray0..19` + `interface3..22` banks (`IrqMap.irqArrayTable`):
- Per-bank state: `IrqBankState` = `IrqBankAclkState` (`82` CSR + `16` readBank = `98` FF) +
  `EventFlexState 16` (`32` `always_on` FF) = **`130` FF** (`114` EventMgr + `16` readBank).
- Across all `20` banks (`irqarray0..19` + `interface3..22`): **`20 × 130 = 2,600` FF** exact
  (`2,280` core + `320` readback banks).
- Explicit `rst:.bool`, separate `stepIrqBankAclk` / `stepIrqBankAon` domain
  steppers, and a single shared Tier-3 `QFns` kernel (`irqBankStepFn`) with paired `(offset, expr)`
  readback via `CsrBus.stepReadBankTableDyn`.

Strictly RTL + `.Wf` / `*_rel` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap

/-! ## 1. Named Register Offsets & Architectural State / I/O Types -/

public section

quartz_struct! IrqBankStepIn where
  rst      : BitVec 1
  bankId   : BitVec 6
  zeroMask : BitVec 16
  txn      : CsrTxn
  rawIrqs  : BitVec 16

quartz_struct! IrqBankOut where
  irqOut : BitVec 1
  datR   : BitVec 16

-- `aclk↑` state of one `irqarray` bank: `82`-FF CSR registers + `16`-FF readback bank (`98` FF).
quartz_struct! IrqBankAclkStateRec where
  csr      : EventMgrCsrState 16
  readBank : CsrReadBankState 16

-- Complete per-bank `irqarray` + readback state (`98` `aclk↑` + `32` `always_on↑` = `130` FF).
quartz_struct! IrqBankStateRec where
  aclk : IrqBankAclkStateRec
  aon  : EventFlexState 16

end

@[expose] public section

-- Named LiteX `irqarray` register offsets (`interface3..22`, `bankId ∈ 4..23`).
def offSoft     : Nat := 0
def offEdge     : Nat := 1
def offPolarity : Nat := 2
def offStatus   : Nat := 3
def offPending  : Nat := 4
def offEnable   : Nat := 5

/-- `aclk↑` state of one `irqarray` bank: `82`-FF CSR registers + `16`-FF readback bank (`98` FF).
-/
abbrev IrqBankAclkState : QType := IrqBankAclkStateRec.qtype

/-- Complete per-bank `irqarray` + readback state (`98` `aclk↑` + `32` `always_on↑` = `130` FF). -/
abbrev IrqBankState : QType := IrqBankStateRec.qtype

/-- Exact flop accounting & zero-padding verification (`130` FF × `20` = `2,600` FF). -/
theorem irqArray_layout_checks :
    IrqBankAclkState.size = 98 ∧ IrqBankAclkState.hasNoPadding = true ∧
    (EventFlexState 16).size = 32 ∧ (EventFlexState 16).hasNoPadding = true ∧
    IrqBankState.size = 130 ∧ IrqBankState.hasNoPadding = true ∧
    irqArrayTable.length * IrqBankState.size = 2600 := by
  decide

/-! ## 2. Separate `aclk` / `aon` Domain Steppers & Shared Tier-3 `QFns` Kernel -/

/-- Pure `aclk↑` step for one dynamic-`bankId` `irqarray` bank (`82` CSR + `16` readBank = `98` FF).
-/
def stepIrqBankAclk {var fn}
    (rst : QExpr var fn .bool)
    (bankId : QExpr var fn (.bits 6))
    (zeroMask : QExpr var fn (.bits 16))
    (aclk : QExpr var fn IrqBankAclkState)
    (aon : QExpr var fn (EventFlexState 16))
    (txn : QExpr var fn CsrTxn.qtype)
    (rawIrqs : QExpr var fn (.bits 16)) :
    QEExpr var fn (.pair IrqBankAclkState (.bits 16)) :=
  (quartz|
    let rst := $rst; let bankId := $bankId; let zeroMask := $zeroMask
    let aclk := $aclk; let aon := $aon; let txn := $txn; let rawIrqs := $rawIrqs
    let csr' :=
      $(stepEventMgrCsrDyn (quartz| rst) (quartz| bankId) (quartz| aclk.csr) (quartz| txn))
    let rbRes := $(stepReadBankTableDyn (quartz| bankId) (quartz| aclk.readBank) (quartz| txn.adr)
      (eventMgrReadEntries (quartz| zeroMask) (quartz| aclk.csr) (quartz| aon) (quartz| rawIrqs)))
    let aclk' : IrqBankAclkState := { csr := csr', readBank := rbRes.1 }
    (aclk', rbRes.2))

/-- Pure `always_on↑` step for one `irqarray` bank (`32` FF: `pending`, `triggerD`). -/
def stepIrqBankAon {var fn}
    (rst : QExpr var fn .bool)
    (zeroMask : QExpr var fn (.bits 16))
    (csr : QExpr var fn (EventMgrCsrState 16))
    (aon : QExpr var fn (EventFlexState 16))
    (rawIrqs : QExpr var fn (.bits 16)) :
    QEExpr var fn (EventFlexState 16) :=
  stepEventMgrAon rst zeroMask csr aon rawIrqs

/-- Combinational interrupt output for one `irqarray` bank (`(pending & enable) != 0`). -/
abbrev irqBankIrqOut {var fn} (st : QExpr var fn IrqBankState) : QExpr var fn .bool :=
  eventMgrIrqOut (quartz| ($st).aclk.csr) (quartz| ($st).aon)

/-- Shared clockless Tier-3 `QFns` kernel for all `20` `irqarray0..19` banks (`130` FF each).
Emits un-gated `(aclk', aon')` and `(irqOut, datR)` so `CramAxiSoc` gates each clock domain cleanly.
-/
def irqBankStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype) :=
  (quartz|
    fn stepIrqBank (arg : .pair IrqBankState IrqBankStepIn.qtype) :
        .pair IrqBankState IrqBankOut.qtype :=
      let (st, inp) := arg
      let aclkRes := $(stepIrqBankAclk (quartz| inp.rst) (quartz| inp.bankId) (quartz| inp.zeroMask)
        (quartz| st.aclk) (quartz| st.aon) (quartz| inp.txn) (quartz| inp.rawIrqs))
      let aon' := $(stepIrqBankAon (quartz| inp.rst) (quartz| inp.zeroMask)
        (quartz| st.aclk.csr) (quartz| st.aon) (quartz| inp.rawIrqs))
      let st' : IrqBankState := { aclk := aclkRes.1, aon := aon' }
      let out : IrqBankOut := { irqOut := $(irqBankIrqOut (quartz| st)), datR := aclkRes.2 }
      (st', out))

/-! ## 3. `.Wf` Theorem (`<= std3`) -/

theorem irqBankStepFn_wf : QFns.Wf irqBankStepFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
