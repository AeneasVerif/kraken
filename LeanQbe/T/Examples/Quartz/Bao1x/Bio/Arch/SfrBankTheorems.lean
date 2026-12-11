/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-!
# Baochip-1x BIO APB SFR Bank Specification & Protocol Theorems
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems`)

Complete datasheet, register-map, address-decoding, aliasing, and multi-cycle APB setup+access
protocol theorems over the `QSeqModule`s `qBioMainSfrBank`, `qBioAliasSfrBank`, and `qBioSfrBank`
(`<= std3`, zero `sorry`):

1. **Reset & APB response invariants:** `qBioMainSfrBank_apb_pready_pslverr`,
   `qBioAliasSfrBank_apb_pready_pslverr`, `qBioMainSfrBank_reset_clears_all`,
   `qBioSfrBank_reset_clears_all`, `qBioMainSfrBank_setup_noop`.
2. **`sfr_cfginfo` constant:** `qBioMainSfrBank_cfginfo_const` (`0x10000408`).
3. **Checked register-map read-back:** `qBioMainSfrBank_rw_write_then_read` (all 30 readable RW
   word addresses), `qBioMainSfrBank_ctrl_write_then_read` (4-bit readback on `0x000`), and
   `qBioMainSfrBank_write_only_cr_effect` (all 10 `prdata`-omitted `apb_cr` registers).
4. **Status-register read-only-ness & status readback:**
   `qBioMainSfrBank_status_write_preserves_control_and_reads` (all 19 status word addresses) and
   `qBioMainSfrBank_status_reads`.
5. **Action & FIFO side effects:** `qBioMainSfrBank_ctrl_ac2r_side_effects`,
   `qBioMainSfrBank_txf_write_pulse`, `qBioMainSfrBank_rxf_read_pulse`,
   `qBioMainSfrBank_event_and_fifo_clr_pulses`.
6. **Address decoding, non-aliasing, alias pages, & port isolation:**
   `qBioMainSfrBank_unmapped_read_zero`, `qBioMainSfrBank_unmapped_write_noop`,
   `qBioMainSfrBank_write_no_alias`, `qBioAliasSfrBank_unmapped_read_zero`,
   `qBioAliasSfrBank_unmapped_write_noop`, `qBioAliasSfrBank_txf_rxf_event_effects`,
   `qBioSfrBank_alias_exact_match`, `qBioSfrBank_port_isolation`.
7. **APB setup+access protocol-level trace theorems (over `QSeqModule.stateAt` / `outAt`):**
   `qBioMainSfrBank_apb_protocol_write_then_read`, `qBioMainSfrBank_apb_protocol_read_cfginfo`,
   `qBioMainSfrBank_apb_protocol_txf_write_pulse`, `qBioMainSfrBank_apb_protocol_rxf_read_pulse`,
   and concrete non-vacuity witness `qBioMainSfrBank_protocol_nonvacuity_witness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-! ## 1. Elementary `updReg` / `rdReg` / `updAcr` / `updAsr` / `updAc2r` Laws -/

private theorem isApbRd_idle : isApbRd apbIdleRec = false := rfl
private theorem isApbWr_idle : isApbWr apbIdleRec 0#1 = false := rfl
private theorem isApbRd_setup (a : BitVec 12) (w : Bool) (d : BitVec 32) :
    isApbRd (apbSetupRec a w d) = false := by cases w <;> rfl
private theorem isApbWr_setup (a : BitVec 12) (w : Bool) (d : BitVec 32) :
    isApbWr (apbSetupRec a w d) 0#1 = false := by cases w <;> rfl
private theorem isApbRd_wrAcc (a : BitVec 12) (d : BitVec 32) :
    isApbRd (apbWriteAccessRec a d) = false := rfl
private theorem isApbWr_wrAcc (a : BitVec 12) (d : BitVec 32) :
    isApbWr (apbWriteAccessRec a d) 0#1 = true := rfl
private theorem isApbRd_rdAcc (a : BitVec 12) :
    isApbRd (apbReadAccessRec a) = true := rfl
private theorem isApbWr_rdAcc (a : BitVec 12) :
    isApbWr (apbReadAccessRec a) 0#1 = false := rfl

private theorem rdReg_false {w : Nat} (paddr addr : BitVec 12) (v : BitVec w) :
    rdReg false paddr addr v = 0#32 := rfl

private theorem rdReg_hit {w : Nat} (addr : BitVec 12) (v : BitVec w) :
    rdReg true addr addr v = v.setWidth 32 := by
  simp [rdReg]

private theorem rdReg_ne {w : Nat} (rd : Bool) {paddr addr : BitVec 12} (h : paddr ≠ addr)
    (v : BitVec w) : rdReg rd paddr addr v = 0#32 := by
  simp [rdReg, beq_false_of_ne h]

private theorem updReg_reset {w : Nat} (wr : Bool) (paddr addr : BitVec 12)
    (pwdata : BitVec 32) (cur : BitVec w) :
    updReg 0#1 wr paddr addr pwdata cur = 0#w := rfl

private theorem updReg_noWr {w : Nat} (paddr addr : BitVec 12)
    (pwdata : BitVec 32) (cur : BitVec w) :
    updReg 1#1 false paddr addr pwdata cur = cur := by
  simp [updReg]

private theorem updReg_hit {w : Nat} (addr : BitVec 12) (pwdata : BitVec 32) (cur : BitVec w) :
    updReg 1#1 true addr addr pwdata cur = pwdata.extractLsb' 0 w := by
  simp [updReg]

private theorem updReg_ne {w : Nat} (wr : Bool) {paddr addr : BitVec 12} (h : paddr ≠ addr)
    (pwdata : BitVec 32) (cur : BitVec w) :
    updReg 1#1 wr paddr addr pwdata cur = cur := by
  simp [updReg, beq_false_of_ne h]

private theorem updAcr_noWr {w : Nat} (paddr addr : BitVec 12)
    (pwdata : BitVec 32) (cur : ApbAcrState w) :
    updAcr 1#1 false paddr addr pwdata cur = { sfrdatarr := cur.sfrdatarr, ar := 0#1 } := by
  simp [updAcr, updReg]

private theorem updAcr_ne {w : Nat} (wr : Bool) {paddr addr : BitVec 12} (h : paddr ≠ addr)
    (pwdata : BitVec 32) (cur : ApbAcrState w) :
    updAcr 1#1 wr paddr addr pwdata cur = { sfrdatarr := cur.sfrdatarr, ar := 0#1 } := by
  simp [updAcr, updReg, beq_false_of_ne h]

private theorem updAcr_hit {w : Nat} (addr : BitVec 12) (pwdata : BitVec 32)
    (cur : ApbAcrState w) :
    updAcr 1#1 true addr addr pwdata cur =
      { sfrdatarr := pwdata.extractLsb' 0 w, ar := 1#1 } := by
  simp [updAcr, updReg]

private theorem updAsr_noOp {w : Nat} (paddr addr : BitVec 12)
    (pwdata : BitVec 32) (cur : ApbAsrState w) :
    updAsr 1#1 false false paddr addr pwdata cur = { sfrdatarr := cur.sfrdatarr, ar := 0#1 } := by
  simp [updAsr, updReg]

private theorem updAsr_ne {w : Nat} (rd wr : Bool) {paddr addr : BitVec 12} (h : paddr ≠ addr)
    (pwdata : BitVec 32) (cur : ApbAsrState w) :
    updAsr 1#1 rd wr paddr addr pwdata cur = { sfrdatarr := cur.sfrdatarr, ar := 0#1 } := by
  simp [updAsr, updReg, beq_false_of_ne h]

private theorem updAsr_rd_hit {w : Nat} (addr : BitVec 12) (pwdata : BitVec 32)
    (cur : ApbAsrState w) :
    updAsr 1#1 true false addr addr pwdata cur = { sfrdatarr := cur.sfrdatarr, ar := 1#1 } := by
  simp [updAsr, updReg]

private theorem updAsr_wr_hit {w : Nat} (addr : BitVec 12) (pwdata : BitVec 32)
    (cur : ApbAsrState w) :
    updAsr 1#1 false true addr addr pwdata cur =
      { sfrdatarr := pwdata.extractLsb' 0 w, ar := 0#1 } := by
  simp [updAsr, updReg]

private theorem mainSfrOut_toQ_ofQ (o : MainSfrOut) : MainSfrOut.ofQ (MainSfrOut.toQ o) = o :=
  MainSfrOut.ofQ_toQ o

private theorem aliasSfrOut_toQ_ofQ (o : AliasSfrOut) : AliasSfrOut.ofQ (AliasSfrOut.toQ o) = o :=
  AliasSfrOut.ofQ_toQ o

private theorem mainSfrState_ofQ_toQ (s : MainSfrState) :
    MainSfrState.ofQ (MainSfrState.toQ s) = s := MainSfrState.ofQ_toQ s

private theorem mainSfrState_toQ_ofQ (q : MainSfrState.qtype.interp) :
    MainSfrState.toQ (MainSfrState.ofQ q) = q := MainSfrState.toQ_ofQ q

private theorem mainSfrIn_toQ_ofQ (q : MainSfrIn.qtype.interp) :
    MainSfrIn.toQ (MainSfrIn.ofQ q) = q := MainSfrIn.toQ_ofQ q

/-! ## 2. Checked Address Lists & Control-State Projection -/

/-- All 30 readable RW word addresses on the main APB bus paired with their exact bit widths
(24 single-word `apb_cr`/`apb_acr` + 6 words of `sfr_dmareq_map` `0x0B0..0x0C4`).
Excludes `sfr_ctrl` (`0x000`, 4-bit readback covered separately) and the 10 `prdata`-omitted
write-only `apb_cr` registers (`0x0A0`, `0x0A4`, `0x0E0..0x0FC`). -/
@[expose] def mainRwReadbackList : List (BitVec 12 × Nat) :=
  [ (BitVec.ofNat 12 addrConfig, 10)
  , (BitVec.ofNat 12 addrTxf0, 32), (BitVec.ofNat 12 addrTxf1, 32)
  , (BitVec.ofNat 12 addrTxf2, 32), (BitVec.ofNat 12 addrTxf3, 32)
  , (BitVec.ofNat 12 addrElevel, 32), (BitVec.ofNat 12 addrEtype, 24)
  , (BitVec.ofNat 12 addrEventSet, 24), (BitVec.ofNat 12 addrEventClr, 24)
  , (BitVec.ofNat 12 addrExtclock, 24), (BitVec.ofNat 12 addrFifoClr, 4)
  , (BitVec.ofNat 12 addrQdiv0, 32), (BitVec.ofNat 12 addrQdiv1, 32)
  , (BitVec.ofNat 12 addrQdiv2, 32), (BitVec.ofNat 12 addrQdiv3, 32)
  , (BitVec.ofNat 12 addrSyncBypass, 32), (BitVec.ofNat 12 addrIoOeInv, 32)
  , (BitVec.ofNat 12 addrIoOInv, 32), (BitVec.ofNat 12 addrIoIInv, 32)
  , (BitVec.ofNat 12 addrIrqmask0, 32), (BitVec.ofNat 12 addrIrqmask1, 32)
  , (BitVec.ofNat 12 addrIrqmask2, 32), (BitVec.ofNat 12 addrIrqmask3, 32)
  , (BitVec.ofNat 12 addrIrqEdge, 4)
  , (BitVec.ofNat 12 addrDmareqMap, 32), (BitVec.ofNat 12 (addrDmareqMap + 4), 32)
  , (BitVec.ofNat 12 (addrDmareqMap + 8), 32), (BitVec.ofNat 12 (addrDmareqMap + 12), 32)
  , (BitVec.ofNat 12 (addrDmareqMap + 16), 32), (BitVec.ofNat 12 (addrDmareqMap + 20), 32) ]

/-- All 19 status-register word addresses on the main APB bus (`apb_sr` and `apb_asr`). -/
@[expose] def mainStatusAddrs : List (BitVec 12) :=
  [ BitVec.ofNat 12 addrCfginfo, BitVec.ofNat 12 addrFlevel
  , BitVec.ofNat 12 addrRxf0, BitVec.ofNat 12 addrRxf1
  , BitVec.ofNat 12 addrRxf2, BitVec.ofNat 12 addrRxf3
  , BitVec.ofNat 12 addrEventStatus
  , BitVec.ofNat 12 addrDbgPadout, BitVec.ofNat 12 addrDbgPadoe
  , BitVec.ofNat 12 addrDbg0, BitVec.ofNat 12 addrDbg1
  , BitVec.ofNat 12 addrDbg2, BitVec.ofNat 12 addrDbg3
  , BitVec.ofNat 12 addrDmareqStat, BitVec.ofNat 12 (addrDmareqStat + 4)
  , BitVec.ofNat 12 (addrDmareqStat + 8), BitVec.ofNat 12 (addrDmareqStat + 12)
  , BitVec.ofNat 12 (addrDmareqStat + 16), BitVec.ofNat 12 (addrDmareqStat + 20) ]

/-- Checked partition of the 60 main-bus word addresses:
`1` (`sfr_ctrl`) + `30` readable RW + `10` write-only CR + `19` status = `60` exact! -/
theorem mainAddrLists_partition_check :
    mainRwReadbackList.length = 30 ∧
    mainStatusAddrs.length = 19 ∧
    (mainRwReadbackList.map Prod.fst).Nodup ∧
    mainStatusAddrs.Nodup ∧
    (∀ p ∈ mainRwReadbackList, p.1 ∈ mainSfrReadableAddrs ∧ p.1 ∉ mainStatusAddrs) ∧
    (∀ a ∈ mainStatusAddrs, a ∈ mainSfrAllAddrs) := by
  decide

/-- Equality of every functional control-register storage bit in `MainSfrState`
(excluding only the dead `sfrdatarr` flops inside `apb_sr`/`apb_asr` status registers and
transient 1-cycle `_ar` / `selfClearBits` strobes). -/
@[expose] def sameMainControlRegs (s1 s2 : MainSfrState) : Prop :=
  s1.coreFifo.ctrl.regularBits = s2.coreFifo.ctrl.regularBits ∧
  s1.coreFifo.config = s2.coreFifo.config ∧
  (s1.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 0).sfrdatarr =
    (s2.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 0).sfrdatarr ∧
  (s1.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 1).sfrdatarr =
    (s2.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 1).sfrdatarr ∧
  (s1.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 2).sfrdatarr =
    (s2.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 2).sfrdatarr ∧
  (s1.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 3).sfrdatarr =
    (s2.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 3).sfrdatarr ∧
  s1.coreFifo.elevel = s2.coreFifo.elevel ∧
  s1.coreFifo.etype = s2.coreFifo.etype ∧
  s1.coreFifo.eventSet.sfrdatarr = s2.coreFifo.eventSet.sfrdatarr ∧
  s1.coreFifo.eventClr.sfrdatarr = s2.coreFifo.eventClr.sfrdatarr ∧
  s1.coreFifo.extclock = s2.coreFifo.extclock ∧
  s1.coreFifo.fifoClr.sfrdatarr = s2.coreFifo.fifoClr.sfrdatarr ∧
  s1.qdivIoIrq.qdiv = s2.qdivIoIrq.qdiv ∧
  s1.qdivIoIrq.syncBypass = s2.qdivIoIrq.syncBypass ∧
  s1.qdivIoIrq.ioOeInv = s2.qdivIoIrq.ioOeInv ∧
  s1.qdivIoIrq.ioOInv = s2.qdivIoIrq.ioOInv ∧
  s1.qdivIoIrq.ioIInv = s2.qdivIoIrq.ioIInv ∧
  s1.qdivIoIrq.irqmask = s2.qdivIoIrq.irqmask ∧
  s1.qdivIoIrq.irqEdge = s2.qdivIoIrq.irqEdge ∧
  s1.dmaFilter.memGutter = s2.dmaFilter.memGutter ∧
  s1.dmaFilter.periGutter = s2.dmaFilter.periGutter ∧
  s1.dmaFilter.dmareqMap = s2.dmaFilter.dmareqMap ∧
  s1.dmaFilter.filterBase = s2.dmaFilter.filterBase ∧
  s1.dmaFilter.filterBounds = s2.dmaFilter.filterBounds

/-- Predicate asserting all 12 main-bus action `_ar` flip-flops are `0#1`. -/
@[expose] def allMainArZero (s : MainSfrState) : Prop :=
  s.coreFifo.ctrl.ar = 0#1 ∧
  (s.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 0).ar = 0#1 ∧
  (s.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 1).ar = 0#1 ∧
  (s.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 2).ar = 0#1 ∧
  (s.coreFifo.txf.getD (ApbAcrState.mk 0#32 0#1) 3).ar = 0#1 ∧
  (s.coreFifo.rxf.getD (ApbAsrState.mk 0#32 0#1) 0).ar = 0#1 ∧
  (s.coreFifo.rxf.getD (ApbAsrState.mk 0#32 0#1) 1).ar = 0#1 ∧
  (s.coreFifo.rxf.getD (ApbAsrState.mk 0#32 0#1) 2).ar = 0#1 ∧
  (s.coreFifo.rxf.getD (ApbAsrState.mk 0#32 0#1) 3).ar = 0#1 ∧
  s.coreFifo.eventSet.ar = 0#1 ∧
  s.coreFifo.eventClr.ar = 0#1 ∧
  s.coreFifo.fifoClr.ar = 0#1

private theorem fin4_cases (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl
  | n + 4 => omega

private theorem fin6_cases (i : Fin 6) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨
    i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ ∨ i = ⟨5, by decide⟩ := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; left; rfl
  | 4 => right; right; right; right; left; rfl
  | 5 => right; right; right; right; right; rfl
  | n + 6 => omega

private theorem qvec4_eta {α : Type} (d : α) (v : QVec α 4) :
    QVec.cons (v.getD d 0) (QVec.cons (v.getD d 1)
      (QVec.cons (v.getD d 2) (QVec.cons (v.getD d 3) QVec.nil))) = v := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with | nil => rfl

private theorem qvec6_eta {α : Type} (d : α) (v : QVec α 6) :
    QVec.cons (v.getD d 0) (QVec.cons (v.getD d 1) (QVec.cons (v.getD d 2)
      (QVec.cons (v.getD d 3) (QVec.cons (v.getD d 4)
        (QVec.cons (v.getD d 5) QVec.nil))))) = v := by
  cases v with
  | cons a0 t1 => cases t1 with
    | cons a1 t2 => cases t2 with
      | cons a2 t3 => cases t3 with
        | cons a3 t4 => cases t4 with
          | cons a4 t5 => cases t5 with
            | cons a5 t6 => cases t6 with | nil => rfl

/-! ## 3. APB Response Invariants, Async Reset, Setup No-Op, & `sfr_cfginfo` -/

/-- `qBioMainSfrBank` always drives zero-wait-state, error-free APB handshake (`pready = 1`,
`pslverr = 0`). -/
theorem qBioMainSfrBank_apb_pready_pslverr (st : MainSfrState) (inp : MainSfrIn) :
    let out := MainSfrOut.ofQ (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)).2
    out.apbx.pready = 1#1 ∧ out.apbx.pslverr = 0#1 := by
  rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
  exact ⟨rfl, rfl⟩

/-- `qBioAliasSfrBank` always drives `pready = 1`, `pslverr = 0`. -/
theorem qBioAliasSfrBank_apb_pready_pslverr (page : Fin 4) (st : AliasSfrState) (inp : AliasSfrIn) :
    let out := AliasSfrOut.ofQ
      ((qBioAliasSfrBank page).stepFn (AliasSfrState.toQ st) (AliasSfrIn.toQ inp)).2
    out.apbxFifo.pready = 1#1 ∧ out.apbxFifo.pslverr = 0#1 := by
  rw [qBioAliasSfrBank_stepFn_eq, aliasSfrOut_toQ_ofQ]
  exact ⟨rfl, rfl⟩

/-- Asynchronous active-low reset (`resetn = 0#1`) clears all `1,622` flip-flops of
`qBioMainSfrBank` to `0`. -/
theorem qBioMainSfrBank_reset_clears_all (st : MainSfrState) (inp : MainSfrIn)
    (hrst : inp.resetn = 0#1) :
    (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)).1 =
    QType.default MainSfrState.qtype := by
  rw [qBioMainSfrBank_stepFn_eq]
  rcases inp with ⟨rn, apbs, ack, pFl, fdout, pEv, gO, gD, tr, pc, ev⟩
  dsimp only at hrst
  subst hrst
  rfl

/-- Asynchronous active-low reset (`resetn = 0#1`) clears all `2,278` flip-flops of `qBioSfrBank`
to `bioSfrBankResetState` (all zeros). -/
theorem qBioSfrBank_reset_clears_all (st : BioSfrBankState) (inp : BioSfrBankIn)
    (hrst : inp.resetn = 0#1) :
    (qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ inp)).1 =
    bioSfrBankResetState := by
  rw [qBioSfrBank_stepFn_eq]
  rcases inp with ⟨rn, apbs, apbsFifo, ack, pFl, fdout, pEv, gO, gD, tr, pc, ev⟩
  dsimp only at hrst
  subst hrst
  rfl

/-- `sfr_cfginfo` (`0x004`) always reads as the constant `{16'd4096, 8'd4, 8'd8} = 0x10000408`
(`pready = 1`, `pslverr = 0`), regardless of bank state or other inputs. -/
theorem qBioMainSfrBank_cfginfo_const (st : MainSfrState) (inp : MainSfrIn)
    (hapb : inp.apbs = apbReadAccessRec (BitVec.ofNat 12 addrCfginfo)) :
    let out := MainSfrOut.ofQ (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)).2
    out.apbx = { prdata := 0x10000408#32, pready := 1#1, pslverr := 0#1 } ∧
    (4096#16 ++ 4#8 ++ 8#8 : BitVec 32) = 0x10000408#32 := by
  rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
  refine ⟨?_, by decide⟩
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  rw [hapb]
  simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg, cfginfoConstBv,
    addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
    addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
    addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
    addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1, addrIrqmask2,
    addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3, addrDmareqMap,
    addrDmareqStat]

/-- APB setup-phase cycle (`penable = 0#1`, `resetn = 1#1`) does not modify any control register,
clears all 12 action `_ar` pulses to `0`, and drives `prdata = 0#32`. -/
theorem qBioMainSfrBank_setup_noop (st : MainSfrState) (inp : MainSfrIn)
    (hrst : inp.resetn = 1#1) (hpen : inp.apbs.penable = 0#1) :
    let res := qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)
    let st' := MainSfrState.ofQ res.1
    let out := MainSfrOut.ofQ res.2
    sameMainControlRegs st' st ∧ allMainArZero st' ∧ out.apbx.prdata = 0#32 := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, mainSfrState_ofQ_toQ, mainSfrOut_toQ_ofQ]
  have hrd : isApbRd inp.apbs = false := by simp [isApbRd, hpen]
  have hwr : isApbWr inp.apbs 0#1 = false := by simp [isApbWr, hpen]
  dsimp only [sameMainControlRegs, allMainArZero, pureMainSfrStep, pureMainCoreFifoStep,
    pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  simp only [hrst, hrd, hwr, updReg_noWr, updAcr_noWr, updAsr_noOp, rdReg_false, updAc2r,
    QVec.getD, BitVec.or_zero, qvec4_eta, qvec6_eta]
  simp

/-! ## 4. Address Decoding: Unmapped Reads & Writes -/

/-- Any main-bus read to an address not in `mainSfrReadableAddrs` (every unmapped address as well
as the 12 `prdata`-omitted addresses `0x084, 0x088, 0x0A0, 0x0A4, 0x0E0..0x0FC`) returns
`prdata = 0#32`, `pready = 1#1`, `pslverr = 0#1`. -/
theorem qBioMainSfrBank_unmapped_read_zero (st : MainSfrState) (inp : MainSfrIn)
    (hunm : inp.apbs.paddr ∉ mainSfrReadableAddrs) :
    let out := MainSfrOut.ofQ (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)).2
    out.apbx = { prdata := 0#32, pready := 1#1, pslverr := 0#1 } := by
  rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
  have hne : ∀ a : BitVec 12, a ∈ mainSfrReadableAddrs → inp.apbs.paddr ≠ a :=
    fun a ha heq => hunm (heq ▸ ha)
  have hRd : ∀ {w : Nat} (a : BitVec 12), a ∈ mainSfrReadableAddrs →
      ∀ (v : BitVec w), rdReg (isApbRd inp.apbs) inp.apbs.paddr a v = 0#32 :=
    fun a ha v => rdReg_ne _ (hne a ha) v
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  simp only [
    hRd (BitVec.ofNat 12 addrCtrl) (by decide),
    hRd (BitVec.ofNat 12 addrCfginfo) (by decide),
    hRd (BitVec.ofNat 12 addrConfig) (by decide),
    hRd (BitVec.ofNat 12 addrFlevel) (by decide),
    hRd (BitVec.ofNat 12 addrTxf0) (by decide),
    hRd (BitVec.ofNat 12 addrTxf1) (by decide),
    hRd (BitVec.ofNat 12 addrTxf2) (by decide),
    hRd (BitVec.ofNat 12 addrTxf3) (by decide),
    hRd (BitVec.ofNat 12 addrRxf0) (by decide),
    hRd (BitVec.ofNat 12 addrRxf1) (by decide),
    hRd (BitVec.ofNat 12 addrRxf2) (by decide),
    hRd (BitVec.ofNat 12 addrRxf3) (by decide),
    hRd (BitVec.ofNat 12 addrElevel) (by decide),
    hRd (BitVec.ofNat 12 addrEtype) (by decide),
    hRd (BitVec.ofNat 12 addrEventSet) (by decide),
    hRd (BitVec.ofNat 12 addrEventClr) (by decide),
    hRd (BitVec.ofNat 12 addrEventStatus) (by decide),
    hRd (BitVec.ofNat 12 addrExtclock) (by decide),
    hRd (BitVec.ofNat 12 addrFifoClr) (by decide),
    hRd (BitVec.ofNat 12 addrQdiv0) (by decide),
    hRd (BitVec.ofNat 12 addrQdiv1) (by decide),
    hRd (BitVec.ofNat 12 addrQdiv2) (by decide),
    hRd (BitVec.ofNat 12 addrQdiv3) (by decide),
    hRd (BitVec.ofNat 12 addrSyncBypass) (by decide),
    hRd (BitVec.ofNat 12 addrIoOeInv) (by decide),
    hRd (BitVec.ofNat 12 addrIoOInv) (by decide),
    hRd (BitVec.ofNat 12 addrIoIInv) (by decide),
    hRd (BitVec.ofNat 12 addrIrqmask0) (by decide),
    hRd (BitVec.ofNat 12 addrIrqmask1) (by decide),
    hRd (BitVec.ofNat 12 addrIrqmask2) (by decide),
    hRd (BitVec.ofNat 12 addrIrqmask3) (by decide),
    hRd (BitVec.ofNat 12 addrIrqEdge) (by decide),
    hRd (BitVec.ofNat 12 addrDbg0) (by decide),
    hRd (BitVec.ofNat 12 addrDbg1) (by decide),
    hRd (BitVec.ofNat 12 addrDbg2) (by decide),
    hRd (BitVec.ofNat 12 addrDbg3) (by decide),
    hRd (BitVec.ofNat 12 addrDmareqMap) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqMap + 4)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqMap + 8)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqMap + 12)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqMap + 16)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqMap + 20)) (by decide),
    hRd (BitVec.ofNat 12 addrDmareqStat) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqStat + 4)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqStat + 8)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqStat + 12)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqStat + 16)) (by decide),
    hRd (BitVec.ofNat 12 (addrDmareqStat + 20)) (by decide),
    BitVec.or_zero]

/-- Any main-bus write to an unmapped address (`paddr ∉ mainSfrAllAddrs`, `resetn = 1#1`) leaves
every single `sfrdatarr` register unchanged (even dead status flops!) and clears all 12 `_ar`
pulses to `0`. -/
theorem qBioMainSfrBank_unmapped_write_noop (st : MainSfrState) (inp : MainSfrIn)
    (hrst : inp.resetn = 1#1) (hunm : inp.apbs.paddr ∉ mainSfrAllAddrs) :
    let st' := MainSfrState.ofQ
      (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)).1
    sameMainControlRegs st' st ∧ allMainArZero st' ∧
    st'.coreFifo.cfginfo = st.coreFifo.cfginfo ∧
    st'.coreFifo.flevel = st.coreFifo.flevel ∧
    st'.coreFifo.eventStatus = st.coreFifo.eventStatus ∧
    st'.qdivIoIrq.dbgPadout = st.qdivIoIrq.dbgPadout ∧
    st'.qdivIoIrq.dbgPadoe = st.qdivIoIrq.dbgPadoe ∧
    st'.qdivIoIrq.dbg = st.qdivIoIrq.dbg ∧
    st'.dmaFilter.dmareqStat = st.dmaFilter.dmareqStat := by
  rw [qBioMainSfrBank_stepFn_eq, mainSfrState_ofQ_toQ]
  have hne : ∀ a : BitVec 12, a ∈ mainSfrAllAddrs → inp.apbs.paddr ≠ a :=
    fun a ha heq => hunm (heq ▸ ha)
  have hU : ∀ {w : Nat} (a : BitVec 12), a ∈ mainSfrAllAddrs →
      ∀ (cur : BitVec w),
        updReg 1#1 (isApbWr inp.apbs 0#1) inp.apbs.paddr a inp.apbs.pwdata cur = cur :=
    fun a ha cur => updReg_ne _ (hne a ha) _ cur
  have hAcr : ∀ {w : Nat} (a : BitVec 12), a ∈ mainSfrAllAddrs →
      ∀ (cur : ApbAcrState w),
        updAcr 1#1 (isApbWr inp.apbs 0#1) inp.apbs.paddr a inp.apbs.pwdata cur =
        { sfrdatarr := cur.sfrdatarr, ar := 0#1 } :=
    fun a ha cur => updAcr_ne _ (hne a ha) _ cur
  have hAsr : ∀ {w : Nat} (a : BitVec 12), a ∈ mainSfrAllAddrs →
      ∀ (cur : ApbAsrState w),
        updAsr 1#1 (isApbRd inp.apbs) (isApbWr inp.apbs 0#1) inp.apbs.paddr a inp.apbs.pwdata cur =
        { sfrdatarr := cur.sfrdatarr, ar := 0#1 } :=
    fun a ha cur => updAsr_ne _ _ (hne a ha) _ cur
  have hCtrl :
      (updAc2r 1#1 (isApbWr inp.apbs 0#1) inp.apbs.paddr (BitVec.ofNat 12 addrCtrl)
        inp.apbs.pwdata inp.ctlActionSyncAck st.coreFifo.ctrl).regularBits =
        st.coreFifo.ctrl.regularBits ∧
      (updAc2r 1#1 (isApbWr inp.apbs 0#1) inp.apbs.paddr (BitVec.ofNat 12 addrCtrl)
        inp.apbs.pwdata inp.ctlActionSyncAck st.coreFifo.ctrl).ar = 0#1 := by
    simp [updAc2r, updReg, beq_false_of_ne (hne (BitVec.ofNat 12 addrCtrl) (by decide))]
  dsimp only [sameMainControlRegs, allMainArZero, pureMainSfrStep, pureMainCoreFifoStep,
    pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  simp only [hrst, hCtrl.1, hCtrl.2,
    hU (BitVec.ofNat 12 addrCfginfo) (by decide),
    hU (BitVec.ofNat 12 addrConfig) (by decide),
    hU (BitVec.ofNat 12 addrFlevel) (by decide),
    hAcr (BitVec.ofNat 12 addrTxf0) (by decide),
    hAcr (BitVec.ofNat 12 addrTxf1) (by decide),
    hAcr (BitVec.ofNat 12 addrTxf2) (by decide),
    hAcr (BitVec.ofNat 12 addrTxf3) (by decide),
    hAsr (BitVec.ofNat 12 addrRxf0) (by decide),
    hAsr (BitVec.ofNat 12 addrRxf1) (by decide),
    hAsr (BitVec.ofNat 12 addrRxf2) (by decide),
    hAsr (BitVec.ofNat 12 addrRxf3) (by decide),
    hU (BitVec.ofNat 12 addrElevel) (by decide),
    hU (BitVec.ofNat 12 addrEtype) (by decide),
    hAcr (BitVec.ofNat 12 addrEventSet) (by decide),
    hAcr (BitVec.ofNat 12 addrEventClr) (by decide),
    hU (BitVec.ofNat 12 addrEventStatus) (by decide),
    hU (BitVec.ofNat 12 addrExtclock) (by decide),
    hAcr (BitVec.ofNat 12 addrFifoClr) (by decide),
    hU (BitVec.ofNat 12 addrQdiv0) (by decide),
    hU (BitVec.ofNat 12 addrQdiv1) (by decide),
    hU (BitVec.ofNat 12 addrQdiv2) (by decide),
    hU (BitVec.ofNat 12 addrQdiv3) (by decide),
    hU (BitVec.ofNat 12 addrSyncBypass) (by decide),
    hU (BitVec.ofNat 12 addrIoOeInv) (by decide),
    hU (BitVec.ofNat 12 addrIoOInv) (by decide),
    hU (BitVec.ofNat 12 addrIoIInv) (by decide),
    hU (BitVec.ofNat 12 addrIrqmask0) (by decide),
    hU (BitVec.ofNat 12 addrIrqmask1) (by decide),
    hU (BitVec.ofNat 12 addrIrqmask2) (by decide),
    hU (BitVec.ofNat 12 addrIrqmask3) (by decide),
    hU (BitVec.ofNat 12 addrIrqEdge) (by decide),
    hU (BitVec.ofNat 12 addrDbgPadout) (by decide),
    hU (BitVec.ofNat 12 addrDbgPadoe) (by decide),
    hU (BitVec.ofNat 12 addrDbg0) (by decide),
    hU (BitVec.ofNat 12 addrDbg1) (by decide),
    hU (BitVec.ofNat 12 addrDbg2) (by decide),
    hU (BitVec.ofNat 12 addrDbg3) (by decide),
    hU (BitVec.ofNat 12 addrMemGutter) (by decide),
    hU (BitVec.ofNat 12 addrPeriGutter) (by decide),
    hU (BitVec.ofNat 12 addrDmareqMap) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqMap + 4)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqMap + 8)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqMap + 12)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqMap + 16)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqMap + 20)) (by decide),
    hU (BitVec.ofNat 12 addrDmareqStat) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqStat + 4)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqStat + 8)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqStat + 12)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqStat + 16)) (by decide),
    hU (BitVec.ofNat 12 (addrDmareqStat + 20)) (by decide),
    hU (BitVec.ofNat 12 addrFilterBase0) (by decide),
    hU (BitVec.ofNat 12 addrFilterBase1) (by decide),
    hU (BitVec.ofNat 12 addrFilterBase2) (by decide),
    hU (BitVec.ofNat 12 addrFilterBase3) (by decide),
    hU (BitVec.ofNat 12 addrFilterBounds0) (by decide),
    hU (BitVec.ofNat 12 addrFilterBounds1) (by decide),
    hU (BitVec.ofNat 12 addrFilterBounds2) (by decide),
    hU (BitVec.ofNat 12 addrFilterBounds3) (by decide),
    QVec.getD, qvec4_eta, qvec6_eta]
  simp

/-! ## 5. Control-Register Read-Back & Write-Only Control Register Effects -/

/-- Helper: write-then-read on a concrete main-bus readable RW register `(addr, dw)`. -/
private theorem pureMainSfrStep_rw_readback (addr : BitVec 12) (dw : Nat)
    (hmem : (addr, dw) ∈ mainRwReadbackList)
    (st : MainSfrState) (wIn rIn : MainSfrIn) (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hwrApb : wIn.apbs = apbWriteAccessRec addr wdata)
    (hrdApb : rIn.apbs = apbReadAccessRec addr) :
    let st1 := (pureMainSfrStep st wIn).1
    (pureMainSfrStep st1 rIn).2.apbx.prdata = (wdata.extractLsb' 0 dw).setWidth 32 := by
  simp only [mainRwReadbackList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [hwrRst, hwrApb, hrdApb]
    simp [apbWriteAccessRec, apbReadAccessRec, apbAccessRec, isApbRd, isApbWr,
      updReg, updAcr, rdReg, QVec.getD,
      addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
      addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
      addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
      addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1, addrIrqmask2,
      addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3, addrDmareqMap,
      addrDmareqStat]

/-- Universal read-back theorem over all 30 readable RW control word addresses of
`qBioMainSfrBank` (`mainRwReadbackList`): an APB write of `wdata` followed by an APB read
returns `wdata` masked to the register's bit width `dw` (`(wdata.extractLsb' 0 dw).setWidth 32`).
-/
theorem qBioMainSfrBank_rw_write_then_read (addr : BitVec 12) (dw : Nat)
    (hmem : (addr, dw) ∈ mainRwReadbackList)
    (st : MainSfrState) (wIn rIn : MainSfrIn) (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hwrApb : wIn.apbs = apbWriteAccessRec addr wdata)
    (hrdApb : rIn.apbs = apbReadAccessRec addr) :
    let st1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
    let rdOut := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1 (MainSfrIn.toQ rIn)).2
    rdOut.apbx = { prdata := (wdata.extractLsb' 0 dw).setWidth 32,
                   pready := 1#1, pslverr := 0#1 } := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
  have hpr := pureMainSfrStep_rw_readback addr dw hmem st wIn rIn wdata hwrRst hwrApb hrdApb
  cases hOut : (pureMainSfrStep (pureMainSfrStep st wIn).1 rIn).2.apbx with
  | mk pr prdy perr =>
    have h1 : pr = (wdata.extractLsb' 0 dw).setWidth 32 := by simpa [hOut] using hpr
    have h2 : prdy = 1#1 ∧ perr = 0#1 := by
      have : (pureMainSfrStep (pureMainSfrStep st wIn).1 rIn).2.apbx.pready = 1#1 ∧
             (pureMainSfrStep (pureMainSfrStep st wIn).1 rIn).2.apbx.pslverr = 0#1 := ⟨rfl, rfl⟩
      simpa [hOut] using this
    subst h1; rcases h2 with ⟨rfl, rfl⟩; rfl

/-- `sfr_ctrl` (`0x000`, `apb_ac2r`) write-then-read returns ONLY bits `[3:0]` (`en`): bits `[11:4]`
read back as `0` (`assign prdata32 = prdata[3:0] | 32'h0`). -/
theorem qBioMainSfrBank_ctrl_write_then_read (st : MainSfrState) (wIn rIn : MainSfrIn)
    (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hwrApb : wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrCtrl) wdata)
    (hrdApb : rIn.apbs = apbReadAccessRec (BitVec.ofNat 12 addrCtrl)) :
    let st1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
    let rdOut := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1 (MainSfrIn.toQ rIn)).2
    rdOut.apbx = { prdata := (wdata.extractLsb' 0 4).setWidth 32,
                   pready := 1#1, pslverr := 0#1 } := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  rw [hwrRst, hwrApb, hrdApb]
  have hext : (wdata.extractLsb' 0 12).extractLsb' 0 4 = wdata.extractLsb' 0 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simp [apbWriteAccessRec, apbReadAccessRec, apbAccessRec, isApbRd, isApbWr,
    updReg, updAc2r, rdReg, hext,
    addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
    addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
    addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
    addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1, addrIrqmask2,
    addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3, addrDmareqMap,
    addrDmareqStat]

/-- The 10 `prdata`-omitted `apb_cr` registers (`sfr_mem_gutter` `0x0A0`, `sfr_peri_gutter`
`0x0A4`, `sfr_filter_base_0..3` `0x0E0/E8/F0/F8`, `sfr_filter_bounds_0..3` `0x0E4/EC/F4/FC`) are
APB write-only: writing `wdata` updates their respective `MainSfrOut` wire on the next cycle, while
reading their addresses returns `0#32`. -/
theorem qBioMainSfrBank_write_only_cr_effect (st : MainSfrState) (wIn rIn : MainSfrIn)
    (wdata : BitVec 32) (hwrRst : wIn.resetn = 1#1) :
    (wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrMemGutter) wdata →
     rIn.apbs = apbReadAccessRec (BitVec.ofNat 12 addrMemGutter) →
     let st1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let o := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1 (MainSfrIn.toQ rIn)).2
     o.memGutter = wdata ∧ o.apbx.prdata = 0#32) ∧
    (wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrPeriGutter) wdata →
     rIn.apbs = apbReadAccessRec (BitVec.ofNat 12 addrPeriGutter) →
     let st1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let o := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1 (MainSfrIn.toQ rIn)).2
     o.periGutter = wdata ∧ o.apbx.prdata = 0#32) ∧
    (∀ i : Fin 4,
     let baseAddr := BitVec.ofNat 12 (addrFilterBase0 + 8 * i.1)
     wIn.apbs = apbWriteAccessRec baseAddr wdata →
     rIn.apbs = apbReadAccessRec baseAddr →
     let st1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let o := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1 (MainSfrIn.toQ rIn)).2
     o.filterBase.getD 0#20 i.1 = wdata.extractLsb' 0 20 ∧ o.apbx.prdata = 0#32) ∧
    (∀ i : Fin 4,
     let bndAddr := BitVec.ofNat 12 (addrFilterBounds0 + 8 * i.1)
     wIn.apbs = apbWriteAccessRec bndAddr wdata →
     rIn.apbs = apbReadAccessRec bndAddr →
     let st1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let o := MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1 (MainSfrIn.toQ rIn)).2
     o.filterBounds.getD 0#20 i.1 = wdata.extractLsb' 0 20 ∧ o.apbx.prdata = 0#32) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hW hR
    dsimp only; rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    refine ⟨?_, ?_⟩
    · dsimp only [pureMainSfrStep, pureMainDmaFilterStep]
      rw [hwrRst, hW]; simp [apbWriteAccessRec, apbAccessRec, isApbWr, updReg]
    · have h0 := qBioMainSfrBank_unmapped_read_zero (pureMainSfrStep st wIn).1 rIn
        (by rw [hR]; decide)
      rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ] at h0
      exact congrArg ApbSlaveOut.prdata h0
  · intro hW hR
    dsimp only; rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    refine ⟨?_, ?_⟩
    · dsimp only [pureMainSfrStep, pureMainDmaFilterStep]
      rw [hwrRst, hW]; simp [apbWriteAccessRec, apbAccessRec, isApbWr, updReg]
    · have h0 := qBioMainSfrBank_unmapped_read_zero (pureMainSfrStep st wIn).1 rIn
        (by rw [hR]; decide)
      rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ] at h0
      exact congrArg ApbSlaveOut.prdata h0
  · intro i baseAddr hW hR
    dsimp only; rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    · refine ⟨?_, ?_⟩
      · dsimp only [pureMainSfrStep, pureMainDmaFilterStep]
        rw [hwrRst, hW]
        simp [baseAddr, apbWriteAccessRec, apbAccessRec, isApbWr, updReg, QVec.getD,
          addrFilterBase0, addrFilterBase1, addrFilterBase2, addrFilterBase3]
      · have h0 := qBioMainSfrBank_unmapped_read_zero (pureMainSfrStep st wIn).1 rIn
          (by rw [hR]; decide)
        rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ] at h0
        exact congrArg ApbSlaveOut.prdata h0
  · intro i bndAddr hW hR
    dsimp only; rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    · refine ⟨?_, ?_⟩
      · dsimp only [pureMainSfrStep, pureMainDmaFilterStep]
        rw [hwrRst, hW]
        simp [bndAddr, apbWriteAccessRec, apbAccessRec, isApbWr, updReg, QVec.getD,
          addrFilterBounds0, addrFilterBounds1, addrFilterBounds2, addrFilterBounds3]
      · have h0 := qBioMainSfrBank_unmapped_read_zero (pureMainSfrStep st wIn).1 rIn
          (by rw [hR]; decide)
        rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ] at h0
        exact congrArg ApbSlaveOut.prdata h0

/-! ## 6. Status-Register Read-Only-Ness & Readback Theorems -/

/-- Auxiliary lemma: if two `MainSfrState`s agree on all control registers (`sameMainControlRegs`),
then every APB read on any address `0x000..0xFFF` returns the identical `prdata`. -/
private theorem pureMainSfrStep_prdata_of_sameControl {s1 s2 : MainSfrState}
    (h : sameMainControlRegs s1 s2) (inp : MainSfrIn) :
    (pureMainSfrStep s1 inp).2.apbx.prdata = (pureMainSfrStep s2 inp).2.apbx.prdata := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, _, _, h21, _, _⟩
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h21]

/-- Read-only-ness of all 19 status-register word addresses (`mainStatusAddrs`) on
`qBioMainSfrBank`: an APB write to any status address (`resetn = 1#1`) leaves every control
register unchanged, clears all 12 action `_ar` pulses to `0` (in particular, writing `sfr_rxf*`
does not trigger `pull`), and does not alter the readback value of any address `0x000..0xFFF`.
(In fabricated silicon, the unreferenced `sfrdatarr` flip-flops inside `apb_sr`/`apb_asr` still
latch `pwdata`, which is preserved in our state and proven observationally invisible here.) -/
theorem qBioMainSfrBank_status_write_preserves_control_and_reads
    (addr : BitVec 12) (hstat : addr ∈ mainStatusAddrs)
    (st : MainSfrState) (wIn : MainSfrIn) (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hwrApb : wIn.apbs = apbWriteAccessRec addr wdata) :
    let st1Q := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
    let st1 := MainSfrState.ofQ st1Q
    sameMainControlRegs st1 st ∧ allMainArZero st1 ∧
    (∀ rIn : MainSfrIn,
      (MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1Q (MainSfrIn.toQ rIn)).2).apbx.prdata =
      (MainSfrOut.ofQ
        (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ rIn)).2).apbx.prdata) := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, mainSfrState_ofQ_toQ]
  have hnotCtrl : ∀ a : BitVec 12, a ∈ mainSfrAllAddrs → a ∉ mainStatusAddrs → addr ≠ a :=
    fun a _ hns heq => hns (heq ▸ hstat)
  have hU : ∀ {w : Nat} (a : BitVec 12), a ∈ mainSfrAllAddrs → a ∉ mainStatusAddrs →
      ∀ (cur : BitVec w), updReg 1#1 true addr a wdata cur = cur :=
    fun a ha hns cur => updReg_ne true (hnotCtrl a ha hns) wdata cur
  have hAcr : ∀ {w : Nat} (a : BitVec 12), a ∈ mainSfrAllAddrs → a ∉ mainStatusAddrs →
      ∀ (cur : ApbAcrState w),
        updAcr 1#1 true addr a wdata cur = { sfrdatarr := cur.sfrdatarr, ar := 0#1 } :=
    fun a ha hns cur => updAcr_ne true (hnotCtrl a ha hns) wdata cur
  have hCtrl :
      (updAc2r 1#1 true addr (BitVec.ofNat 12 addrCtrl) wdata wIn.ctlActionSyncAck
        st.coreFifo.ctrl).regularBits = st.coreFifo.ctrl.regularBits ∧
      (updAc2r 1#1 true addr (BitVec.ofNat 12 addrCtrl) wdata wIn.ctlActionSyncAck
        st.coreFifo.ctrl).ar = 0#1 := by
    have hne : addr ≠ BitVec.ofNat 12 addrCtrl :=
      hnotCtrl _ (by decide) (by decide)
    simp [updAc2r, updReg, beq_false_of_ne hne]
  have hSame : sameMainControlRegs (pureMainSfrStep st wIn).1 st ∧
               allMainArZero (pureMainSfrStep st wIn).1 := by
    dsimp only [sameMainControlRegs, allMainArZero, pureMainSfrStep, pureMainCoreFifoStep,
      pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [hwrRst, hwrApb]
    simp only [isApbRd_wrAcc, isApbWr_wrAcc,
      show (apbWriteAccessRec addr wdata).paddr = addr from rfl,
      show (apbWriteAccessRec addr wdata).pwdata = wdata from rfl, Bool.false_and,
      hCtrl.1, hCtrl.2,
      hU (BitVec.ofNat 12 addrConfig) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrTxf0) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrTxf1) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrTxf2) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrTxf3) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrElevel) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrEtype) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrEventSet) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrEventClr) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrExtclock) (by decide) (by decide),
      hAcr (BitVec.ofNat 12 addrFifoClr) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrQdiv0) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrQdiv1) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrQdiv2) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrQdiv3) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrSyncBypass) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIoOeInv) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIoOInv) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIoIInv) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIrqmask0) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIrqmask1) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIrqmask2) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIrqmask3) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrIrqEdge) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrMemGutter) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrPeriGutter) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrDmareqMap) (by decide) (by decide),
      hU (BitVec.ofNat 12 (addrDmareqMap + 4)) (by decide) (by decide),
      hU (BitVec.ofNat 12 (addrDmareqMap + 8)) (by decide) (by decide),
      hU (BitVec.ofNat 12 (addrDmareqMap + 12)) (by decide) (by decide),
      hU (BitVec.ofNat 12 (addrDmareqMap + 16)) (by decide) (by decide),
      hU (BitVec.ofNat 12 (addrDmareqMap + 20)) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBase0) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBase1) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBase2) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBase3) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBounds0) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBounds1) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBounds2) (by decide) (by decide),
      hU (BitVec.ofNat 12 addrFilterBounds3) (by decide) (by decide),
      updAsr, QVec.getD, qvec4_eta, qvec6_eta]
    simp
  refine ⟨hSame.1, hSame.2, fun rIn => ?_⟩
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ]
  exact pureMainSfrStep_prdata_of_sameControl hSame.1 rIn

/-- Live status readback equations for `sfr_flevel`, `sfr_rxf0..3`, `sfr_event_status`,
`sfr_dbg0..3`, and `sfr_dmareq_stat[0..5]`. -/
theorem qBioMainSfrBank_status_reads (st : MainSfrState) (inp : MainSfrIn) :
    let out := MainSfrOut.ofQ
      (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ inp)).2
    (inp.apbs = apbReadAccessRec (BitVec.ofNat 12 addrFlevel) →
      out.apbx.prdata =
      (inp.pclkRegfifoLevel.getD 0#4 3 ++ (inp.pclkRegfifoLevel.getD 0#4 2 ++
       (inp.pclkRegfifoLevel.getD 0#4 1 ++ inp.pclkRegfifoLevel.getD 0#4 0))).setWidth 32) ∧
    (∀ i : Fin 4,
      inp.apbs = apbReadAccessRec (BitVec.ofNat 12 (addrRxf0 + 4 * i.1)) →
      out.apbx.prdata = inp.fdout.getD 0#32 i.1) ∧
    (inp.apbs = apbReadAccessRec (BitVec.ofNat 12 addrEventStatus) →
      out.apbx.prdata = inp.pclkEventStatus) ∧
    (∀ i : Fin 4,
      inp.apbs = apbReadAccessRec (BitVec.ofNat 12 (addrDbg0 + 4 * i.1)) →
      out.apbx.prdata =
      (inp.trap.extractLsb' i.1 1 ++ inp.dbgPc.getD 0#12 i.1).setWidth 32) ∧
    (∀ i : Fin 6,
      inp.apbs = apbReadAccessRec (BitVec.ofNat 12 (addrDmareqStat + 4 * i.1)) →
      out.apbx.prdata = inp.srEvstat.getD 0#32 i.1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    dsimp only [pureMainSfrStep, pureMainCoreFifoStep,
      pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [h]; simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg,
      addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
      addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
      addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
      addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
      addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
      addrDmareqMap, addrDmareqStat]
  · intro i h; rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    · dsimp only [pureMainSfrStep, pureMainCoreFifoStep,
        pureMainQdivIoIrqStep, pureMainDmaFilterStep]
      rw [h]; simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg,
        addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
        addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
        addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
        addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
        addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
        addrDmareqMap, addrDmareqStat]
  · intro h; rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    dsimp only [pureMainSfrStep, pureMainCoreFifoStep,
      pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [h]; simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg,
      addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
      addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
      addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
      addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
      addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
      addrDmareqMap, addrDmareqStat]
  · intro i h; rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    · dsimp only [pureMainSfrStep, pureMainCoreFifoStep,
        pureMainQdivIoIrqStep, pureMainDmaFilterStep]
      rw [h]; simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg,
        addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
        addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
        addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
        addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
        addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
        addrDmareqMap, addrDmareqStat]
  · intro i h; rw [qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ]
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [pureMainSfrStep, pureMainCoreFifoStep,
        pureMainQdivIoIrqStep, pureMainDmaFilterStep]
      rw [h]; simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg,
        addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
        addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
        addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
        addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
        addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
        addrDmareqMap, addrDmareqStat]

/-! ## 7. Action (`ar`), FIFO (`txf`/`rxf`), & `sfr_ctrl` (`apb_ac2r`) Side-Effect Theorems -/

/-- Exact `sfr_ctrl` (`0x000`, `apb_ac2r`) multi-cycle side effects:
- Cycle 0: APB write `wdata` updates `regularBits` (`en = wdata[3:0]`) and asserts `ctlAction = 1`
  on cycle 1.
- Cycle 1 (idle, `ctlActionSyncAck = 0`): outputs `ctlAction = 1`, `en = wdata[3:0]`, loads
  `{clkdivRestart, restart} = wdata[11:4]` into `selfClearBits`, and drops `ctlAction` to `0`.
- Cycle 2 (idle, `ctlActionSyncAck = 1`): outputs `restart = wdata[7:4]`, `clkdivRestart =
  wdata[11:8]`, `en = wdata[3:0]`, `ctlAction = 0`, and clears `selfClearBits` back to `0`.
- Cycle 3: outputs `restart = 0`, `clkdivRestart = 0`, while `en = wdata[3:0]` stays sticky. -/
theorem qBioMainSfrBank_ctrl_ac2r_side_effects (st : MainSfrState)
    (in0 in1 in2 in3 : MainSfrIn) (wdata : BitVec 32)
    (hr0 : in0.resetn = 1#1) (ha0 : in0.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrCtrl) wdata)
    (hr1 : in1.resetn = 1#1) (ha1 : in1.apbs = apbIdleRec) (hAck1 : in1.ctlActionSyncAck = 0#1)
    (hr2 : in2.resetn = 1#1) (ha2 : in2.apbs = apbIdleRec) (hAck2 : in2.ctlActionSyncAck = 1#1) :
    let s1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ in0)).1
    let r1 := qBioMainSfrBank.stepFn s1 (MainSfrIn.toQ in1)
    let r2 := qBioMainSfrBank.stepFn r1.1 (MainSfrIn.toQ in2)
    let r3 := qBioMainSfrBank.stepFn r2.1 (MainSfrIn.toQ in3)
    let o1 := MainSfrOut.ofQ r1.2
    let o2 := MainSfrOut.ofQ r2.2
    let o3 := MainSfrOut.ofQ r3.2
    o1.ctlAction = 1#1 ∧ o1.en = wdata.extractLsb' 0 4 ∧
    o2.ctlAction = 0#1 ∧ o2.en = wdata.extractLsb' 0 4 ∧
      o2.restart = wdata.extractLsb' 4 4 ∧ o2.clkdivRestart = wdata.extractLsb' 8 4 ∧
    o3.ctlAction = 0#1 ∧ o3.en = wdata.extractLsb' 0 4 ∧
      o3.restart = 0#4 ∧ o3.clkdivRestart = 0#4 := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq,
      qBioMainSfrBank_stepFn_eq, mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ]
  dsimp only [pureMainSfrStep, pureMainCoreFifoStep]
  rw [hr0, ha0, hr1, ha1, hAck1, hr2, ha2, hAck2]
  have he0 : ∀ s : BitVec 8, (s ++ wdata.extractLsb' 0 4).extractLsb' 0 4 =
      wdata.extractLsb' 0 4 := fun s => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have he4 : (wdata.extractLsb' 4 8 ++ wdata.extractLsb' 0 4).extractLsb' 4 4 =
      wdata.extractLsb' 4 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(4 + i < 4) by omega, show i < 8 by omega]
  have he8 : (wdata.extractLsb' 4 8 ++ wdata.extractLsb' 0 4).extractLsb' 8 4 =
      wdata.extractLsb' 8 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(8 + i < 4) by omega,
      show 8 + i - 4 < 8 by omega, show 4 + (8 + i - 4) = 8 + i by omega]
  have hz4 : (0#8 ++ wdata.extractLsb' 0 4).extractLsb' 4 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(4 + i < 4) by omega]
  have hz8 : (0#8 ++ wdata.extractLsb' 0 4).extractLsb' 8 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(8 + i < 4) by omega]
  simp [apbWriteAccessRec, apbAccessRec, apbIdleRec, isApbWr, updAc2r, updReg,
    he0, he4, he8, hz4, hz8]

/-- FIFO TX (`sfr_txf0..3`, `0x010..0x01C`, `apb_acr`): writing `wdata` to `sfr_txf{i}` updates
`fdin[i]` to `wdata` and asserts a 1-cycle one-hot `push` pulse `(1#4 <<< i)` on the next cycle,
clearing to `0#4` on a subsequent idle cycle while keeping `fdin[i] = wdata`. -/
theorem qBioMainSfrBank_txf_write_pulse (i : Fin 4) (st : MainSfrState)
    (wIn idlIn nextIn : MainSfrIn) (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hwrApb : wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 (addrTxf0 + 4 * i.1)) wdata)
    (hidlRst : idlIn.resetn = 1#1) (hidlApb : idlIn.apbs = apbIdleRec) :
    let s1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
    let r1 := qBioMainSfrBank.stepFn s1 (MainSfrIn.toQ idlIn)
    let o1 := MainSfrOut.ofQ r1.2
    let o2 := MainSfrOut.ofQ (qBioMainSfrBank.stepFn r1.1 (MainSfrIn.toQ nextIn)).2
    o1.fdin.getD 0#32 i.1 = wdata ∧ o1.push = (1#4 <<< i.1) ∧
    o2.fdin.getD 0#32 i.1 = wdata ∧ o2.push = 0#4 := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq,
      mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  · dsimp only [pureMainSfrStep, pureMainCoreFifoStep]
    rw [hwrRst, hwrApb, hidlRst, hidlApb]
    simp [apbWriteAccessRec, apbAccessRec, apbIdleRec, isApbWr, updAcr, updReg, QVec.getD,
      addrTxf0, addrTxf1, addrTxf2, addrTxf3]

/-- FIFO RX (`sfr_rxf0..3`, `0x020..0x02C`, `apb_asr`): reading `sfr_rxf{i}` returns `fdout[i]`
immediately and asserts a 1-cycle one-hot `pull` pulse `(1#4 <<< i)` on the next cycle, clearing
to `0#4` on a subsequent idle cycle. -/
theorem qBioMainSfrBank_rxf_read_pulse (i : Fin 4) (st : MainSfrState)
    (rIn idlIn nextIn : MainSfrIn)
    (hrdRst : rIn.resetn = 1#1)
    (hrdApb : rIn.apbs = apbReadAccessRec (BitVec.ofNat 12 (addrRxf0 + 4 * i.1)))
    (hidlRst : idlIn.resetn = 1#1) (hidlApb : idlIn.apbs = apbIdleRec) :
    let r0 := qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ rIn)
    let r1 := qBioMainSfrBank.stepFn r0.1 (MainSfrIn.toQ idlIn)
    let o0 := MainSfrOut.ofQ r0.2
    let o1 := MainSfrOut.ofQ r1.2
    let o2 := MainSfrOut.ofQ (qBioMainSfrBank.stepFn r1.1 (MainSfrIn.toQ nextIn)).2
    o0.apbx.prdata = rIn.fdout.getD 0#32 i.1 ∧
    o1.pull = (1#4 <<< i.1) ∧ o2.pull = 0#4 := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq,
      mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  · dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [hrdRst, hrdApb, hidlRst, hidlApb]
    simp [apbReadAccessRec, apbAccessRec, apbIdleRec, isApbRd, isApbWr, updAsr, updReg, rdReg,
      QVec.getD, addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2,
      addrTxf3, addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet,
      addrEventClr, addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2,
      addrQdiv3, addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
      addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
      addrDmareqMap, addrDmareqStat]

/-- Action+control side effects for `sfr_event_set` (`0x038`), `sfr_event_clr` (`0x03C`), and
`sfr_fifo_clr` (`0x048`): writing `wdata` updates the masked register value and asserts an exact
1-cycle `ar` pulse (`pclkEventSetValid`, `pclkEventClrValid`, `doFifoClr`). -/
theorem qBioMainSfrBank_event_and_fifo_clr_pulses (st : MainSfrState)
    (wIn idlIn nextIn : MainSfrIn) (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hidlRst : idlIn.resetn = 1#1) (hidlApb : idlIn.apbs = apbIdleRec) :
    (wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrEventSet) wdata →
     let s1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let r1 := qBioMainSfrBank.stepFn s1 (MainSfrIn.toQ idlIn)
     let o1 := MainSfrOut.ofQ r1.2
     let o2 := MainSfrOut.ofQ (qBioMainSfrBank.stepFn r1.1 (MainSfrIn.toQ nextIn)).2
     o1.pclkEventSet = wdata.extractLsb' 0 24 ∧ o1.pclkEventSetValid = 1#1 ∧
     o2.pclkEventSet = wdata.extractLsb' 0 24 ∧ o2.pclkEventSetValid = 0#1) ∧
    (wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrEventClr) wdata →
     let s1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let r1 := qBioMainSfrBank.stepFn s1 (MainSfrIn.toQ idlIn)
     let o1 := MainSfrOut.ofQ r1.2
     let o2 := MainSfrOut.ofQ (qBioMainSfrBank.stepFn r1.1 (MainSfrIn.toQ nextIn)).2
     o1.pclkEventClr = wdata.extractLsb' 0 24 ∧ o1.pclkEventClrValid = 1#1 ∧
     o2.pclkEventClr = wdata.extractLsb' 0 24 ∧ o2.pclkEventClrValid = 0#1) ∧
    (wIn.apbs = apbWriteAccessRec (BitVec.ofNat 12 addrFifoClr) wdata →
     let s1 := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
     let r1 := qBioMainSfrBank.stepFn s1 (MainSfrIn.toQ idlIn)
     let o1 := MainSfrOut.ofQ r1.2
     let o2 := MainSfrOut.ofQ (qBioMainSfrBank.stepFn r1.1 (MainSfrIn.toQ nextIn)).2
     o1.fifoToReset = wdata.extractLsb' 0 4 ∧ o1.doFifoClr = 1#1 ∧
     o2.fifoToReset = wdata.extractLsb' 0 4 ∧ o2.doFifoClr = 0#1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro hW
    dsimp only
    rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq,
        mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ]
    dsimp only [pureMainSfrStep, pureMainCoreFifoStep]
    rw [hwrRst, hW, hidlRst, hidlApb]
    simp [apbWriteAccessRec, apbAccessRec, apbIdleRec, isApbWr, updAcr, updReg]

/-! ## 8. Non-Aliasing, Per-Core Alias Pages, & 5-Port Isolation -/

/-- Distinct registers on the main APB bus do not alias: writing to any readable RW register `a1`
does not change the readback value of any other readable address `a2 ≠ a1` (nor of any unmapped
address). -/
theorem qBioMainSfrBank_write_no_alias (a1 a2 : BitVec 12) (dw1 : Nat)
    (h1 : (a1, dw1) ∈ mainRwReadbackList) (hne : a1 ≠ a2)
    (st : MainSfrState) (wIn rIn : MainSfrIn) (wdata : BitVec 32)
    (hwrRst : wIn.resetn = 1#1)
    (hwrApb : wIn.apbs = apbWriteAccessRec a1 wdata)
    (hrdApb : rIn.apbs = apbReadAccessRec a2) :
    let st1Q := (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ wIn)).1
    (MainSfrOut.ofQ (qBioMainSfrBank.stepFn st1Q (MainSfrIn.toQ rIn)).2).apbx.prdata =
    (MainSfrOut.ofQ
      (qBioMainSfrBank.stepFn (MainSfrState.toQ st) (MainSfrIn.toQ rIn)).2).apbx.prdata := by
  dsimp only
  rw [qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq, qBioMainSfrBank_stepFn_eq,
      mainSfrOut_toQ_ofQ, mainSfrOut_toQ_ofQ]
  simp only [mainRwReadbackList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · dsimp only [pureMainSfrStep, pureMainCoreFifoStep, pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [hwrRst, hwrApb, hrdApb]
    have hne' : a2 ≠ _ := hne.symm
    simp only [addrConfig, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
      addrElevel, addrEtype, addrEventSet, addrEventClr, addrExtclock, addrFifoClr,
      addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3, addrSyncBypass, addrIoOeInv,
      addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1, addrIrqmask2, addrIrqmask3,
      addrIrqEdge, addrDmareqMap] at hne'
    simp [apbWriteAccessRec, apbReadAccessRec, apbAccessRec, isApbRd, isApbWr,
      updReg, updAcr, updAc2r, rdReg, QVec.getD,
      addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
      addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrElevel, addrEtype, addrEventSet, addrEventClr,
      addrEventStatus, addrExtclock, addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3,
      addrSyncBypass, addrIoOeInv, addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1,
      addrIrqmask2, addrIrqmask3, addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3,
      addrDmareqMap, addrDmareqStat, hne']

private theorem alias_pageOff_txf (p : Fin 4) :
    BitVec.ofNat 12 addrTxf0 + (0#8 ++ (BitVec.ofNat 2 p.1 ++ 0#2)) =
    BitVec.ofNat 12 (addrAliasTxf p.1) := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide

private theorem alias_pageOff_rxf (p : Fin 4) :
    BitVec.ofNat 12 addrRxf0 + (0#8 ++ (BitVec.ofNat 2 p.1 ++ 0#2)) =
    BitVec.ofNat 12 (addrAliasRxf p.1) := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide

/-- Per-core alias page unmapped read returns `0#32`: any address outside `aliasSfrAllAddrs p`
(including other cores' FIFO addresses `0x010 + 4*q` / `0x020 + 4*q` for `q ≠ p`, and all main
control/filter registers) reads as `0#32`, `pready = 1#1`, `pslverr = 0#1`. -/
theorem qBioAliasSfrBank_unmapped_read_zero (p : Fin 4) (st : AliasSfrState) (inp : AliasSfrIn)
    (hunm : inp.apbsFifo.paddr ∉ aliasSfrAllAddrs p.1) :
    let out := AliasSfrOut.ofQ
      ((qBioAliasSfrBank p).stepFn (AliasSfrState.toQ st) (AliasSfrIn.toQ inp)).2
    out.apbxFifo = { prdata := 0#32, pready := 1#1, pslverr := 0#1 } := by
  rw [qBioAliasSfrBank_stepFn_eq, aliasSfrOut_toQ_ofQ]
  dsimp only [pureAliasSfrStep]
  rw [alias_pageOff_txf p, alias_pageOff_rxf p]
  have hne : ∀ a : BitVec 12, a ∈ aliasSfrAllAddrs p.1 → inp.apbsFifo.paddr ≠ a :=
    fun a ha heq => hunm (heq ▸ ha)
  have hRd : ∀ {w : Nat} (a : BitVec 12), a ∈ aliasSfrAllAddrs p.1 →
      ∀ (v : BitVec w), rdReg (isApbRd inp.apbsFifo) inp.apbsFifo.paddr a v = 0#32 :=
    fun a ha v => rdReg_ne _ (hne a ha) v
  have hFl  : BitVec.ofNat 12 addrFlevel ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hTxf : BitVec.ofNat 12 (addrAliasTxf p.1) ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hRxf : BitVec.ofNat 12 (addrAliasRxf p.1) ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hEs  : BitVec.ofNat 12 addrEventSet ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hEc  : BitVec.ofNat 12 addrEventClr ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hEv  : BitVec.ofNat 12 addrEventStatus ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  simp only [
    hRd (BitVec.ofNat 12 addrFlevel) hFl,
    hRd (BitVec.ofNat 12 (addrAliasTxf p.1)) hTxf,
    hRd (BitVec.ofNat 12 (addrAliasRxf p.1)) hRxf,
    hRd (BitVec.ofNat 12 addrEventSet) hEs,
    hRd (BitVec.ofNat 12 addrEventClr) hEc,
    hRd (BitVec.ofNat 12 addrEventStatus) hEv,
    BitVec.or_zero]

/-- Per-core alias page unmapped write is a complete no-op (`resetn = 1#1`): leaves all 6 storage
registers unchanged and clears all 4 `_ar` pulses to `0#1`. -/
theorem qBioAliasSfrBank_unmapped_write_noop (p : Fin 4) (st : AliasSfrState) (inp : AliasSfrIn)
    (hrst : inp.resetn = 1#1) (hunm : inp.apbsFifo.paddr ∉ aliasSfrAllAddrs p.1) :
    let st' := AliasSfrState.ofQ
      ((qBioAliasSfrBank p).stepFn (AliasSfrState.toQ st) (AliasSfrIn.toQ inp)).1
    st'.flevelAlias = st.flevelAlias ∧
    st'.txfAlias = { sfrdatarr := st.txfAlias.sfrdatarr, ar := 0#1 } ∧
    st'.rxfAlias = { sfrdatarr := st.rxfAlias.sfrdatarr, ar := 0#1 } ∧
    st'.eventSetAlias = { sfrdatarr := st.eventSetAlias.sfrdatarr, ar := 0#1 } ∧
    st'.eventClrAlias = { sfrdatarr := st.eventClrAlias.sfrdatarr, ar := 0#1 } ∧
    st'.eventStatusAlias = st.eventStatusAlias := by
  rw [qBioAliasSfrBank_stepFn_eq, AliasSfrState.ofQ_toQ]
  dsimp only [pureAliasSfrStep]
  rw [hrst, alias_pageOff_txf p, alias_pageOff_rxf p]
  have hne : ∀ a : BitVec 12, a ∈ aliasSfrAllAddrs p.1 → inp.apbsFifo.paddr ≠ a :=
    fun a ha heq => hunm (heq ▸ ha)
  have hU : ∀ {w : Nat} (a : BitVec 12), a ∈ aliasSfrAllAddrs p.1 →
      ∀ (c : BitVec w),
        updReg 1#1 (isApbWr inp.apbsFifo 0#1) inp.apbsFifo.paddr a inp.apbsFifo.pwdata c = c :=
    fun a ha c => updReg_ne _ (hne a ha) _ c
  have hAcr : ∀ {w : Nat} (a : BitVec 12), a ∈ aliasSfrAllAddrs p.1 →
      ∀ (c : ApbAcrState w),
        updAcr 1#1 (isApbWr inp.apbsFifo 0#1) inp.apbsFifo.paddr a inp.apbsFifo.pwdata c =
        { sfrdatarr := c.sfrdatarr, ar := 0#1 } :=
    fun a ha c => updAcr_ne _ (hne a ha) _ c
  have hAsr : ∀ {w : Nat} (a : BitVec 12), a ∈ aliasSfrAllAddrs p.1 →
      ∀ (c : ApbAsrState w),
        updAsr 1#1 (isApbRd inp.apbsFifo) (isApbWr inp.apbsFifo 0#1)
          inp.apbsFifo.paddr a inp.apbsFifo.pwdata c =
        { sfrdatarr := c.sfrdatarr, ar := 0#1 } :=
    fun a ha c => updAsr_ne _ _ (hne a ha) _ c
  have hFl  : BitVec.ofNat 12 addrFlevel ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hTxf : BitVec.ofNat 12 (addrAliasTxf p.1) ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hRxf : BitVec.ofNat 12 (addrAliasRxf p.1) ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hEs  : BitVec.ofNat 12 addrEventSet ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hEc  : BitVec.ofNat 12 addrEventClr ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  have hEv  : BitVec.ofNat 12 addrEventStatus ∈ aliasSfrAllAddrs p.1 := by
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;> decide
  simp only [
    hU (BitVec.ofNat 12 addrFlevel) hFl,
    hAcr (BitVec.ofNat 12 (addrAliasTxf p.1)) hTxf,
    hAsr (BitVec.ofNat 12 (addrAliasRxf p.1)) hRxf,
    hAcr (BitVec.ofNat 12 addrEventSet) hEs,
    hAcr (BitVec.ofNat 12 addrEventClr) hEc,
    hU (BitVec.ofNat 12 addrEventStatus) hEv]
  simp

/-- Per-core alias page functional effects: `txf_alias` write-then-read + 1-cycle `pushAlias`
pulse, and `rxf_alias` read + 1-cycle `pullAlias` pulse. -/
theorem qBioAliasSfrBank_txf_rxf_effects (p : Fin 4) (st : AliasSfrState)
    (in0 in1 in2 : AliasSfrIn) (wdata : BitVec 32)
    (hr0 : in0.resetn = 1#1) (hr1 : in1.resetn = 1#1) :
    (in0.apbsFifo = apbWriteAccessRec (BitVec.ofNat 12 (addrAliasTxf p.1)) wdata →
     in1.apbsFifo = apbReadAccessRec (BitVec.ofNat 12 (addrAliasTxf p.1)) →
     let r0 := (qBioAliasSfrBank p).stepFn (AliasSfrState.toQ st) (AliasSfrIn.toQ in0)
     let r1 := (qBioAliasSfrBank p).stepFn r0.1 (AliasSfrIn.toQ in1)
     let o1 := AliasSfrOut.ofQ r1.2
     let o2 := AliasSfrOut.ofQ ((qBioAliasSfrBank p).stepFn r1.1 (AliasSfrIn.toQ in2)).2
     o1.apbxFifo.prdata = wdata ∧ o1.fdinAlias = wdata ∧ o1.pushAlias = 1#1 ∧
     o2.pushAlias = 0#1) ∧
    (in0.apbsFifo = apbReadAccessRec (BitVec.ofNat 12 (addrAliasRxf p.1)) →
     in1.apbsFifo = apbIdleRec →
     let r0 := (qBioAliasSfrBank p).stepFn (AliasSfrState.toQ st) (AliasSfrIn.toQ in0)
     let r1 := (qBioAliasSfrBank p).stepFn r0.1 (AliasSfrIn.toQ in1)
     let o0 := AliasSfrOut.ofQ r0.2
     let o1 := AliasSfrOut.ofQ r1.2
     let o2 := AliasSfrOut.ofQ ((qBioAliasSfrBank p).stepFn r1.1 (AliasSfrIn.toQ in2)).2
     o0.apbxFifo.prdata = in0.fdout ∧ o1.pullAlias = 1#1 ∧ o2.pullAlias = 0#1) := by
  refine ⟨?_, ?_⟩
  · intro h0 h1
    dsimp only
    rw [qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq,
        aliasSfrOut_toQ_ofQ, aliasSfrOut_toQ_ofQ]
    dsimp only [pureAliasSfrStep]
    rw [hr0, hr1, h0, h1, alias_pageOff_txf p, alias_pageOff_rxf p]
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      simp [apbWriteAccessRec, apbReadAccessRec, apbAccessRec, isApbRd, isApbWr,
        updAcr, updReg, rdReg, addrFlevel, addrAliasTxf, addrAliasRxf,
        addrTxf0, addrRxf0, addrEventSet, addrEventClr, addrEventStatus]
  · intro h0 h1
    dsimp only
    rw [qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq, qBioAliasSfrBank_stepFn_eq,
        aliasSfrOut_toQ_ofQ, aliasSfrOut_toQ_ofQ, aliasSfrOut_toQ_ofQ]
    dsimp only [pureAliasSfrStep]
    rw [hr0, hr1, h0, h1, alias_pageOff_txf p, alias_pageOff_rxf p]
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      simp [apbReadAccessRec, apbAccessRec, apbIdleRec, isApbRd, isApbWr,
        updAsr, updReg, rdReg, addrFlevel, addrAliasTxf, addrAliasRxf,
        addrTxf0, addrRxf0, addrEventSet, addrEventClr, addrEventStatus]

/-- Exact aliasing between main port (`apbs`/`apbx`) and alias page `p` (`apbs_fifo[p]` /
`apbx_fifo[p]`) in the combined 5-port bank `qBioSfrBank`: reading `flevel` (`0x00C`),
`rxf[p]` (`0x020 + 4*p`), or `event_status` (`0x040`) on both ports returns the exact same
`ApbSlaveOut` response. -/
theorem qBioSfrBank_alias_exact_match (p : Fin 4) (st : BioSfrBankState) (inp : BioSfrBankIn)
    (addr : BitVec 12)
    (hAddr : addr = BitVec.ofNat 12 addrFlevel ∨
             addr = BitVec.ofNat 12 (addrAliasRxf p.1) ∨
             addr = BitVec.ofNat 12 addrEventStatus)
    (hMain : inp.apbs = apbReadAccessRec addr)
    (hPage : inp.apbsFifo.getD apbIdleRec p.1 = apbReadAccessRec addr) :
    let out := BioSfrBankOut.ofQ
      (qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ inp)).2
    let dOut := AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)
    (out.pages.getD dOut p.1).apbxFifo = out.main.apbx := by
  dsimp only
  rw [qBioSfrBank_stepFn_eq, BioSfrBankOut.ofQ_toQ]
  dsimp only [pureBioSfrBankStep]
  have hPr :
      (pureAliasSfrStep (BitVec.ofNat 2 p.1)
        (st.pages.getD (AliasSfrState.ofQ (QType.default AliasSfrState.qtype)) p.1)
        { resetn := inp.resetn, apbsFifo := inp.apbsFifo.getD apbIdleRec p.1,
          pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout.getD 0#32 p.1,
          pclkEventStatus := inp.pclkEventStatus }).2.apbxFifo =
      (pureMainSfrStep st.main
        { resetn := inp.resetn, apbs := inp.apbs, ctlActionSyncAck := inp.ctlActionSyncAck,
          pclkRegfifoLevel := inp.pclkRegfifoLevel, fdout := inp.fdout,
          pclkEventStatus := inp.pclkEventStatus, gpioOut := inp.gpioOut,
          gpioDir := inp.gpioDir, trap := inp.trap, dbgPc := inp.dbgPc,
          srEvstat := inp.srEvstat }).2.apbx := by
    dsimp only [pureAliasSfrStep, pureMainSfrStep, pureMainCoreFifoStep,
      pureMainQdivIoIrqStep, pureMainDmaFilterStep]
    rw [hMain, hPage, alias_pageOff_txf p, alias_pageOff_rxf p]
    rcases hAddr with rfl | rfl | rfl <;> rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      simp [apbReadAccessRec, apbAccessRec, isApbRd, rdReg,
        addrCtrl, addrCfginfo, addrConfig, addrFlevel, addrTxf0, addrTxf1, addrTxf2, addrTxf3,
        addrRxf0, addrRxf1, addrRxf2, addrRxf3, addrAliasTxf, addrAliasRxf,
        addrElevel, addrEtype, addrEventSet, addrEventClr, addrEventStatus, addrExtclock,
        addrFifoClr, addrQdiv0, addrQdiv1, addrQdiv2, addrQdiv3, addrSyncBypass, addrIoOeInv,
        addrIoOInv, addrIoIInv, addrIrqmask0, addrIrqmask1, addrIrqmask2, addrIrqmask3,
        addrIrqEdge, addrDbg0, addrDbg1, addrDbg2, addrDbg3, addrDmareqMap, addrDmareqStat]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;> simpa [QVec.getD] using hPr

/-- 5-port isolation in `qBioSfrBank`: activity on `apbsFifo[0..3]` never affects the main bank's
next state or output; and activity on `apbs` or any other `apbsFifo[q]` (`q ≠ p`) never affects
alias page `p`'s next state or output. -/
theorem qBioSfrBank_port_isolation (st : BioSfrBankState) (i1 i2 : BioSfrBankIn)
    (hShared : i1.resetn = i2.resetn ∧ i1.ctlActionSyncAck = i2.ctlActionSyncAck ∧
      i1.pclkRegfifoLevel = i2.pclkRegfifoLevel ∧ i1.fdout = i2.fdout ∧
      i1.pclkEventStatus = i2.pclkEventStatus ∧ i1.gpioOut = i2.gpioOut ∧
      i1.gpioDir = i2.gpioDir ∧ i1.trap = i2.trap ∧ i1.dbgPc = i2.dbgPc ∧
      i1.srEvstat = i2.srEvstat) :
    (i1.apbs = i2.apbs →
      let r1 := qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ i1)
      let r2 := qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ i2)
      (BioSfrBankState.ofQ r1.1).main = (BioSfrBankState.ofQ r2.1).main ∧
      (BioSfrBankOut.ofQ r1.2).main = (BioSfrBankOut.ofQ r2.2).main) ∧
    (∀ p : Fin 4, i1.apbsFifo.getD apbIdleRec p.1 = i2.apbsFifo.getD apbIdleRec p.1 →
      let r1 := qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ i1)
      let r2 := qBioSfrBank.stepFn (BioSfrBankState.toQ st) (BioSfrBankIn.toQ i2)
      let dS := AliasSfrState.ofQ (QType.default AliasSfrState.qtype)
      let dO := AliasSfrOut.ofQ (QType.default AliasSfrOut.qtype)
      (BioSfrBankState.ofQ r1.1).pages.getD dS p.1 =
        (BioSfrBankState.ofQ r2.1).pages.getD dS p.1 ∧
      (BioSfrBankOut.ofQ r1.2).pages.getD dO p.1 =
        (BioSfrBankOut.ofQ r2.2).pages.getD dO p.1) := by
  rcases hShared with ⟨hRn, hAck, hFl, hFd, hEv, hGo, hGd, hTr, hPc, hSr⟩
  refine ⟨?_, ?_⟩
  · intro hApb
    dsimp only
    rw [qBioSfrBank_stepFn_eq, qBioSfrBank_stepFn_eq,
        BioSfrBankState.ofQ_toQ, BioSfrBankState.ofQ_toQ,
        BioSfrBankOut.ofQ_toQ, BioSfrBankOut.ofQ_toQ]
    dsimp only [pureBioSfrBankStep]
    rw [hRn, hApb, hAck, hFl, hFd, hEv, hGo, hGd, hTr, hPc, hSr]
    exact ⟨rfl, rfl⟩
  · intro p hFifo
    dsimp only
    rw [qBioSfrBank_stepFn_eq, qBioSfrBank_stepFn_eq,
        BioSfrBankState.ofQ_toQ, BioSfrBankState.ofQ_toQ,
        BioSfrBankOut.ofQ_toQ, BioSfrBankOut.ofQ_toQ]
    dsimp only [pureBioSfrBankStep]
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    · dsimp only [QVec.getD] at hFifo ⊢
      rw [hRn, hFifo, hFl, hFd, hEv]
      exact ⟨rfl, rfl⟩

/-! ## 9. APB Protocol-Level Trace Theorems (Setup + Access Pair After Arbitrary History) -/

/-- Helper relating `qBioMainSfrBank.stepFn` on raw `QType.interp` values to `pureMainSfrStep`. -/
private theorem qBioMainSfrBank_stepFn_raw (st : MainSfrState.qtype.interp)
    (inp : MainSfrIn.qtype.interp) :
    qBioMainSfrBank.stepFn st inp =
    (MainSfrState.toQ (pureMainSfrStep (MainSfrState.ofQ st) (MainSfrIn.ofQ inp)).1,
     MainSfrOut.toQ (pureMainSfrStep (MainSfrState.ofQ st) (MainSfrIn.ofQ inp)).2) := by
  have h := qBioMainSfrBank_stepFn_eq (MainSfrState.ofQ st) (MainSfrIn.ofQ inp)
  rwa [mainSfrState_toQ_ofQ, mainSfrIn_toQ_ofQ] at h

/-- **APB Protocol-Level Write-Then-Read Theorem:**
Starting from ANY initial state `s0` and ANY arbitrary prior bus activity over cycles `0 .. k-1`,
a 2-cycle APB write (`setup` at `k`, `access` at `k+1`) of `wdata` to any readable RW register
`(addr, dw) ∈ mainRwReadbackList`, followed by a 2-cycle APB read (`setup` at `k+2`, `access` at
`k+3`) of `addr` (with `resetn = 1` on cycles `k .. k+3`), returns `wdata` masked to `dw` bits
(`pready = 1`, `pslverr = 0`) on cycle `k+3`! -/
theorem qBioMainSfrBank_apb_protocol_write_then_read
    (s0 : MainSfrState.qtype.interp) (inputs : Nat → MainSfrIn.qtype.interp) (k : Nat)
    (addr : BitVec 12) (dw : Nat) (hmem : (addr, dw) ∈ mainRwReadbackList) (wdata : BitVec 32)
    (hr0 : (MainSfrIn.ofQ (inputs k)).resetn = 1#1)
    (h0  : (MainSfrIn.ofQ (inputs k)).apbs = apbWriteSetupRec addr wdata)
    (hr1 : (MainSfrIn.ofQ (inputs (k + 1))).resetn = 1#1)
    (h1  : (MainSfrIn.ofQ (inputs (k + 1))).apbs = apbWriteAccessRec addr wdata)
    (hr2 : (MainSfrIn.ofQ (inputs (k + 2))).resetn = 1#1)
    (h2  : (MainSfrIn.ofQ (inputs (k + 2))).apbs = apbReadSetupRec addr)
    (h3  : (MainSfrIn.ofQ (inputs (k + 3))).apbs = apbReadAccessRec addr) :
    let out := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 3))
    out.apbx = { prdata := (wdata.extractLsb' 0 dw).setWidth 32,
                 pready := 1#1, pslverr := 0#1 } := by
  dsimp only [QSeqModule.outAt, QSeqModule.stateAt]
  generalize qBioMainSfrBank.stateAt s0 inputs k = sk
  let sk1 := (pureMainSfrStep (MainSfrState.ofQ sk) (MainSfrIn.ofQ (inputs k))).1
  let sk2 := (pureMainSfrStep sk1 (MainSfrIn.ofQ (inputs (k + 1)))).1
  let sk3 := (pureMainSfrStep sk2 (MainSfrIn.ofQ (inputs (k + 2)))).1
  have hStep0 : (qBioMainSfrBank.stepFn sk (inputs k)).1 = MainSfrState.toQ sk1 := by
    rw [qBioMainSfrBank_stepFn_raw]
  have hStep1 : (qBioMainSfrBank.stepFn (MainSfrState.toQ sk1) (inputs (k + 1))).1 =
      MainSfrState.toQ sk2 := by
    rw [qBioMainSfrBank_stepFn_raw, mainSfrState_ofQ_toQ]
  have hStep2 : (qBioMainSfrBank.stepFn (MainSfrState.toQ sk2) (inputs (k + 2))).1 =
      MainSfrState.toQ sk3 := by
    rw [qBioMainSfrBank_stepFn_raw, mainSfrState_ofQ_toQ]
  rw [hStep0, hStep1, hStep2, qBioMainSfrBank_stepFn_raw, mainSfrState_ofQ_toQ, mainSfrOut_toQ_ofQ]
  have hSetup2 : sameMainControlRegs sk3 sk2 := by
    have hs := qBioMainSfrBank_setup_noop sk2 (MainSfrIn.ofQ (inputs (k + 2))) hr2
      (by rw [h2]; rfl)
    dsimp only at hs
    rw [qBioMainSfrBank_stepFn_eq, mainSfrState_ofQ_toQ] at hs
    exact hs.1
  have hEqPr : (pureMainSfrStep sk3 (MainSfrIn.ofQ (inputs (k + 3)))).2.apbx.prdata =
               (pureMainSfrStep sk2 (MainSfrIn.ofQ (inputs (k + 3)))).2.apbx.prdata :=
    pureMainSfrStep_prdata_of_sameControl hSetup2 (MainSfrIn.ofQ (inputs (k + 3)))
  have hRd := pureMainSfrStep_rw_readback addr dw hmem sk1
    (MainSfrIn.ofQ (inputs (k + 1))) (MainSfrIn.ofQ (inputs (k + 3))) wdata hr1 h1 h3
  have _ := hr0; have _ := h0
  cases hOut : (pureMainSfrStep sk3 (MainSfrIn.ofQ (inputs (k + 3)))).2.apbx with
  | mk pr prdy perr =>
    have hpr : pr = (wdata.extractLsb' 0 dw).setWidth 32 := by
      have : pr = (pureMainSfrStep sk3 (MainSfrIn.ofQ (inputs (k + 3)))).2.apbx.prdata := by
        rw [hOut]
      rw [this, hEqPr]; exact hRd
    have hp : prdy = 1#1 ∧ perr = 0#1 := by
      have : (pureMainSfrStep sk3 (MainSfrIn.ofQ (inputs (k + 3)))).2.apbx.pready = 1#1 ∧
             (pureMainSfrStep sk3 (MainSfrIn.ofQ (inputs (k + 3)))).2.apbx.pslverr = 0#1 :=
        ⟨rfl, rfl⟩
      simpa [hOut] using this
    subst hpr; rcases hp with ⟨rfl, rfl⟩; rfl

/-- **APB Protocol-Level `sfr_cfginfo` Read Theorem:**
After ANY arbitrary prior bus activity `0 .. k-1`, a 2-cycle APB setup+access read (`k`, `k+1`) of
`0x004` always returns `0x10000408#32` (`pready = 1`, `pslverr = 0`). -/
theorem qBioMainSfrBank_apb_protocol_read_cfginfo
    (s0 : MainSfrState.qtype.interp) (inputs : Nat → MainSfrIn.qtype.interp) (k : Nat)
    (h0 : (MainSfrIn.ofQ (inputs k)).apbs = apbReadSetupRec (BitVec.ofNat 12 addrCfginfo))
    (h1 : (MainSfrIn.ofQ (inputs (k + 1))).apbs = apbReadAccessRec (BitVec.ofNat 12 addrCfginfo)) :
    let out := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 1))
    out.apbx = { prdata := 0x10000408#32, pready := 1#1, pslverr := 0#1 } := by
  have _ := h0
  dsimp only [QSeqModule.outAt]
  generalize qBioMainSfrBank.stateAt s0 inputs (k + 1) = sk1
  have h := qBioMainSfrBank_cfginfo_const (MainSfrState.ofQ sk1)
    (MainSfrIn.ofQ (inputs (k + 1))) h1
  rw [mainSfrState_toQ_ofQ, mainSfrIn_toQ_ofQ] at h
  exact h.1

/-- **APB Protocol-Level FIFO TX Write-Pulse Theorem:**
After ANY arbitrary prior bus activity `0 .. k-1`, a 2-cycle APB setup+access write (`k`, `k+1`)
of `wdata` to `sfr_txf{i}` followed by an idle cycle (`k+2`) produces `push = 0#4` on cycle `k+1`
(setup clears any prior pulse!), `fdin[i] = wdata ∧ push = (1#4 <<< i)` on cycle `k+2`, and
`fdin[i] = wdata ∧ push = 0#4` on cycle `k+3` (exact 1-cycle pulse regardless of history!). -/
theorem qBioMainSfrBank_apb_protocol_txf_write_pulse
    (i : Fin 4) (s0 : MainSfrState.qtype.interp) (inputs : Nat → MainSfrIn.qtype.interp) (k : Nat)
    (wdata : BitVec 32)
    (hr0 : (MainSfrIn.ofQ (inputs k)).resetn = 1#1)
    (h0  : (MainSfrIn.ofQ (inputs k)).apbs =
             apbWriteSetupRec (BitVec.ofNat 12 (addrTxf0 + 4 * i.1)) wdata)
    (hr1 : (MainSfrIn.ofQ (inputs (k + 1))).resetn = 1#1)
    (h1  : (MainSfrIn.ofQ (inputs (k + 1))).apbs =
             apbWriteAccessRec (BitVec.ofNat 12 (addrTxf0 + 4 * i.1)) wdata)
    (hr2 : (MainSfrIn.ofQ (inputs (k + 2))).resetn = 1#1)
    (h2  : (MainSfrIn.ofQ (inputs (k + 2))).apbs = apbIdleRec) :
    let o1 := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 1))
    let o2 := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 2))
    let o3 := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 3))
    o1.push = 0#4 ∧
    o2.fdin.getD 0#32 i.1 = wdata ∧ o2.push = (1#4 <<< i.1) ∧
    o3.fdin.getD 0#32 i.1 = wdata ∧ o3.push = 0#4 := by
  dsimp only [QSeqModule.outAt, QSeqModule.stateAt]
  generalize qBioMainSfrBank.stateAt s0 inputs k = sk
  let sk1 := (pureMainSfrStep (MainSfrState.ofQ sk) (MainSfrIn.ofQ (inputs k))).1
  have hStep0 : (qBioMainSfrBank.stepFn sk (inputs k)).1 = MainSfrState.toQ sk1 := by
    rw [qBioMainSfrBank_stepFn_raw]
  rw [hStep0]
  have hSetup : allMainArZero sk1 := by
    have hs := qBioMainSfrBank_setup_noop (MainSfrState.ofQ sk) (MainSfrIn.ofQ (inputs k)) hr0
      (by rw [h0]; rfl)
    dsimp only at hs
    rw [qBioMainSfrBank_stepFn_eq, mainSfrState_ofQ_toQ] at hs
    exact hs.2.1
  have hPush1 : (MainSfrOut.ofQ (qBioMainSfrBank.stepFn (MainSfrState.toQ sk1)
      (inputs (k + 1))).2).push = 0#4 := by
    rw [qBioMainSfrBank_stepFn_raw, mainSfrState_ofQ_toQ, mainSfrOut_toQ_ofQ]
    dsimp only [pureMainSfrStep, pureMainCoreFifoStep]
    rcases hSetup with ⟨_, ht0, ht1, ht2, ht3, _⟩
    rw [ht0, ht1, ht2, ht3]; rfl
  have hPulse := qBioMainSfrBank_txf_write_pulse i sk1
    (MainSfrIn.ofQ (inputs (k + 1))) (MainSfrIn.ofQ (inputs (k + 2)))
    (MainSfrIn.ofQ (inputs (k + 3))) wdata hr1 h1 hr2 h2
  rw [mainSfrIn_toQ_ofQ, mainSfrIn_toQ_ofQ, mainSfrIn_toQ_ofQ] at hPulse
  exact ⟨hPush1, hPulse⟩

/-- **APB Protocol-Level FIFO RX Read-Pulse Theorem:**
After ANY arbitrary prior bus activity `0 .. k-1`, a 2-cycle APB setup+access read (`k`, `k+1`)
of `sfr_rxf{i}` followed by an idle cycle (`k+2`) outputs `pull = 0#4` and `prdata = fdout[i]`
on cycle `k+1`, `pull = (1#4 <<< i)` on cycle `k+2`, and `pull = 0#4` on cycle `k+3`! -/
theorem qBioMainSfrBank_apb_protocol_rxf_read_pulse
    (i : Fin 4) (s0 : MainSfrState.qtype.interp) (inputs : Nat → MainSfrIn.qtype.interp) (k : Nat)
    (hr0 : (MainSfrIn.ofQ (inputs k)).resetn = 1#1)
    (h0  : (MainSfrIn.ofQ (inputs k)).apbs =
             apbReadSetupRec (BitVec.ofNat 12 (addrRxf0 + 4 * i.1)))
    (hr1 : (MainSfrIn.ofQ (inputs (k + 1))).resetn = 1#1)
    (h1  : (MainSfrIn.ofQ (inputs (k + 1))).apbs =
             apbReadAccessRec (BitVec.ofNat 12 (addrRxf0 + 4 * i.1)))
    (hr2 : (MainSfrIn.ofQ (inputs (k + 2))).resetn = 1#1)
    (h2  : (MainSfrIn.ofQ (inputs (k + 2))).apbs = apbIdleRec) :
    let o1 := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 1))
    let o2 := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 2))
    let o3 := MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs (k + 3))
    o1.pull = 0#4 ∧
    o1.apbx.prdata = (MainSfrIn.ofQ (inputs (k + 1))).fdout.getD 0#32 i.1 ∧
    o2.pull = (1#4 <<< i.1) ∧ o3.pull = 0#4 := by
  dsimp only [QSeqModule.outAt, QSeqModule.stateAt]
  generalize qBioMainSfrBank.stateAt s0 inputs k = sk
  let sk1 := (pureMainSfrStep (MainSfrState.ofQ sk) (MainSfrIn.ofQ (inputs k))).1
  have hStep0 : (qBioMainSfrBank.stepFn sk (inputs k)).1 = MainSfrState.toQ sk1 := by
    rw [qBioMainSfrBank_stepFn_raw]
  rw [hStep0]
  have hSetup : allMainArZero sk1 := by
    have hs := qBioMainSfrBank_setup_noop (MainSfrState.ofQ sk) (MainSfrIn.ofQ (inputs k)) hr0
      (by rw [h0]; rfl)
    dsimp only at hs
    rw [qBioMainSfrBank_stepFn_eq, mainSfrState_ofQ_toQ] at hs
    exact hs.2.1
  have hPull1 : (MainSfrOut.ofQ (qBioMainSfrBank.stepFn (MainSfrState.toQ sk1)
      (inputs (k + 1))).2).pull = 0#4 := by
    rw [qBioMainSfrBank_stepFn_raw, mainSfrState_ofQ_toQ, mainSfrOut_toQ_ofQ]
    dsimp only [pureMainSfrStep, pureMainCoreFifoStep]
    rcases hSetup with ⟨_, _, _, _, _, hr0', hr1', hr2', hr3', _⟩
    rw [hr0', hr1', hr2', hr3']; rfl
  have hPulse := qBioMainSfrBank_rxf_read_pulse i sk1
    (MainSfrIn.ofQ (inputs (k + 1))) (MainSfrIn.ofQ (inputs (k + 2)))
    (MainSfrIn.ofQ (inputs (k + 3))) hr1 h1 hr2 h2
  rw [mainSfrIn_toQ_ofQ, mainSfrIn_toQ_ofQ, mainSfrIn_toQ_ofQ] at hPulse
  exact ⟨hPull1, hPulse⟩

/-- Concrete non-vacuity witness showing that the hypotheses of the APB setup+access protocol
theorems (`qBioMainSfrBank_apb_protocol_write_then_read` and
`qBioMainSfrBank_apb_protocol_read_cfginfo`) are jointly satisfiable on a concrete trace of
`qBioMainSfrBank` (writing `0xdeadbeef` to `sfr_config` @ `0x008`, reading back `0x2ef`, and
reading `sfr_cfginfo` @ `0x004` = `0x10000408`). -/
theorem qBioMainSfrBank_protocol_nonvacuity_witness :
    ∃ (s0 : MainSfrState.qtype.interp) (inputs : Nat → MainSfrIn.qtype.interp),
      (MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs 3)).apbx.prdata = 0x000002ef#32 ∧
      (MainSfrOut.ofQ (qBioMainSfrBank.outAt s0 inputs 5)).apbx.prdata = 0x10000408#32 := by
  let mkIn (apbs : ApbSlaveIn) : MainSfrIn.qtype.interp :=
    MainSfrIn.toQ { (MainSfrIn.ofQ (QType.default MainSfrIn.qtype)) with
      resetn := 1#1, apbs := apbs }
  let inputs : Nat → MainSfrIn.qtype.interp
    | 0 => mkIn (apbWriteSetupRec (BitVec.ofNat 12 addrConfig) 0xdeadbeef#32)
    | 1 => mkIn (apbWriteAccessRec (BitVec.ofNat 12 addrConfig) 0xdeadbeef#32)
    | 2 => mkIn (apbReadSetupRec (BitVec.ofNat 12 addrConfig))
    | 3 => mkIn (apbReadAccessRec (BitVec.ofNat 12 addrConfig))
    | 4 => mkIn (apbReadSetupRec (BitVec.ofNat 12 addrCfginfo))
    | 5 => mkIn (apbReadAccessRec (BitVec.ofNat 12 addrCfginfo))
    | _ => mkIn apbIdleRec
  refine ⟨QType.default MainSfrState.qtype, inputs, ?_, ?_⟩
  · have h := qBioMainSfrBank_apb_protocol_write_then_read (QType.default MainSfrState.qtype)
      inputs 0 (BitVec.ofNat 12 addrConfig) 10 (by decide) 0xdeadbeef#32
      rfl rfl rfl rfl rfl rfl rfl
    simpa [show ((0xdeadbeef#32 : BitVec 32).extractLsb' 0 10).setWidth 32 = 0x000002ef#32
      from by decide] using congrArg ApbSlaveOut.prdata h
  · have h := qBioMainSfrBank_apb_protocol_read_cfginfo (QType.default MainSfrState.qtype)
      inputs 4 rfl rfl
    exact congrArg ApbSlaveOut.prdata h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankTheorems
