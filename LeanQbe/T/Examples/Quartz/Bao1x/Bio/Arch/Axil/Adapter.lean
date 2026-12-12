/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Baochip-1x BIO PicoRV32-to-AXI4-Lite Adapter
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter`)

Quartz model of `picorv32_axi_adapter` (`picorv32.v` lines 2824–2920) specialised to the
silicon configuration (`PIPELINE_AXI_MEM_READY = 1`, `PIPELINE_AXI_WR` undefined),
corresponding to standalone netlist instance `/prv_axil`
(`picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1`, `5` FF, `0` ICG, `171` leaf cells).

## Reset & Fabricated State (`5` FF)
- Reset style: **synchronous active-low `resetn`** (`always @(posedge clk) if (!resetn)`).
  - On `resetn = 0`: `ack_awvalid <= 0` and `mem_ready_reg <= 0`; `ack_arvalid`, `ack_wvalid`,
    and `xfer_done` are unassigned in the reset branch and **hold** their previous values
    (matching the fabricated `SDFKCNQD` vs `SDFQOPPSBD` cell kinds in `ff_inventory.txt`).
- No RTL registers were removed by synthesis (`5` RTL bits = `5` fabricated FFs).

## Silicon-Faithful `PIPELINE_AXI_MEM_READY = 1` Quirks (Tracked for Wave-2/3)
1. **Combinational `mem_rdata` vs registered `mem_ready`**: `mem_rdata` is driven combinationally
   from `mem_axi_rdata` (`picorv32.v:2876`), while `mem_ready_reg` (`mem_ready`) is registered 1
   cycle after `(isWrite && bvalid) || (!isWrite && rvalid)` (and `xfer_done` is registered 1 cycle
   after `mem_valid && mem_ready_reg`). Consumers must sample `mem_rdata` on the cycle `rvalid = 1`
   or hold `mem_axi_rdata` stable into the `mem_ready = 1` cycle.
2. **Ungated `mem_ready_reg` next-state**: `mem_ready_reg <= (isWrite && bvalid) || (!isWrite &&
   rvalid)` is not gated by `mem_valid`, while `xfer_done <= mem_valid && mem_ready_reg`
   (`picorv32.v:2898-2915`). A single quiescent idle cycle (`resetn = 1, mem_valid = 0,
   mem_axi_bvalid = 0, mem_axi_rvalid = 0`, matching `/axil_demux` after async reset)
   unconditionally clears ALL 5 flops — including the 3 unreset flops — to `adapterIdleState`
   (`qPicoAxilAdapter_reset_recovery_idle`).

## Theorems
- `qPicoAxilAdapter_wf` & `qPicoAxilAdapter_state_size` (`= 5`)
- `qPicoAxilAdapter_step_eq`: exact algebraic step equivalence
- `qPicoAxilAdapter_reset_step` & `qPicoAxilAdapter_reset_recovery_idle`: exact partial-reset
  behavior and unconditional 1-cycle recovery from any arbitrary 5-bit power-on state to
  `adapterIdleState`
- `qPicoAxilAdapter_read_single_txn`: a native PicoRV32 read (`mem_valid = 1, mem_wstrb = 0`)
  held until completion produces **exactly one** AXI4-Lite AR handshake with identical `addr`
  and `arprot = {mem_instr, 2'b00}`, **zero** AW/W handshakes, asserts `rready = 1` with
  `mem_rdata = mem_axi_rdata`, and asserts `mem_ready = 1` one cycle after `rvalid = 1`.
- `qPicoAxilAdapter_write_single_txn`: a native PicoRV32 write (`mem_valid = 1, mem_wstrb ≠ 0`)
  held until completion produces **exactly one** AW handshake (`awaddr = mem_addr, awprot = 0`)
  and **exactly one** W handshake (`wdata = mem_wdata, wstrb = mem_wstrb`), **zero** AR
  handshakes, asserts `bready = 1`, and asserts `mem_ready = 1` one cycle after `bvalid = 1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

public section

/-- Core step of `picorv32_axi_adapter` parameterized by the combinational `isWrite` bit. -/
@[expose] def stepPicoAxilAdapterCore {var fn}
    (isWrite : QExpr var fn .bool)
    (st : QExpr var fn PicoAxilAdapterState.qtype)
    (inp : QExpr var fn PicoAxilAdapterIn.qtype) :
    QEExpr var fn (.pair PicoAxilAdapterState.qtype PicoAxilAdapterOut.qtype) :=
  (quartz|
    let s := $st
    let i := $inp
    let m := i.mem
    let isW := $isWrite
    let isRead  := !isW
    let awvalid := m.mem_valid && isW    && !s.ack_awvalid
    let wvalid  := m.mem_valid && isW    && !s.ack_wvalid
    let arvalid := m.mem_valid && isRead && !s.ack_arvalid
    let bready  := m.mem_valid && isW
    let rready  := m.mem_valid && isRead
    let arprot  := if m.mem_instr then 0b100#3 else 0b000#3
    let clrAck  := s.xfer_done || !m.mem_valid
    let awNext  := if clrAck then false
                   else if (i.mem_axi_awready && awvalid) then true
                   else s.ack_awvalid
    let arNext  := if clrAck then false
                   else if (i.mem_axi_arready && arvalid) then true
                   else s.ack_arvalid
    let wNext   := if clrAck then false
                   else if (i.mem_axi_wready && wvalid) then true
                   else s.ack_wvalid
    let xdNext  := m.mem_valid && s.mem_ready_reg
    let rdyNext := (isW && i.mem_axi_bvalid) || (isRead && i.mem_axi_rvalid)
    let nxt : PicoAxilAdapterState :=
      if !i.resetn then
        { ack_awvalid   := false
        , ack_arvalid   := s.ack_arvalid
        , ack_wvalid    := s.ack_wvalid
        , xfer_done     := s.xfer_done
        , mem_ready_reg := false }
      else
        { ack_awvalid   := awNext
        , ack_arvalid   := arNext
        , ack_wvalid    := wNext
        , xfer_done     := xdNext
        , mem_ready_reg := rdyNext }
    let out : PicoAxilAdapterOut :=
      { axi :=
          { aw     := { addr := m.mem_addr, prot := 0#3, valid := awvalid }
          , w      := { data := m.mem_wdata, strb := m.mem_wstrb, valid := wvalid }
          , bready := bready
          , ar     := { addr := m.mem_addr, prot := arprot, valid := arvalid }
          , rready := rready }
      , mem := { mem_ready := s.mem_ready_reg, mem_rdata := i.mem_axi_rdata } }
    (nxt, out))

/-- Single-cycle step of `picorv32_axi_adapter` (`PIPELINE_AXI_MEM_READY = 1`, `5` FF). -/
@[expose] def stepPicoAxilAdapter {var fn}
    (st : QExpr var fn PicoAxilAdapterState.qtype)
    (inp : QExpr var fn PicoAxilAdapterIn.qtype) :
    QEExpr var fn (.pair PicoAxilAdapterState.qtype PicoAxilAdapterOut.qtype) :=
  (quartz|
    let i := $inp
    let isWrite := i.mem.mem_wstrb != 0#4
    $stepPicoAxilAdapterCore(isWrite, $st, i))

/-- Standalone `QSeqModule` for `/prv_axil` (`picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1`,
`5` FF, sync active-low `resetn`). -/
@[expose] def qPicoAxilAdapter :
    QSeqModule PicoAxilAdapterIn.qtype PicoAxilAdapterState.qtype PicoAxilAdapterOut.qtype :=
  mkSeq "picorv32_axi_adapter_PIPELINE_AXI_MEM_READY1" fun {_ _} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        $stepPicoAxilAdapter(st, inp))

/-- PHOAS well-formedness certificate for `qPicoAxilAdapter` (`<= std3`). -/
theorem qPicoAxilAdapter_wf : qPicoAxilAdapter.Wf :=
  QSeqModule.wf_of_roundtrip _ rfl (fun _ _ => rfl)

/-- Fabricated state bitwidth of `qPicoAxilAdapter` (`5` FF). -/
theorem qPicoAxilAdapter_state_size : PicoAxilAdapterState.qtype.size = 5 := rfl

/-- Idle state of `picorv32_axi_adapter` (all 5 flops clear). -/
@[expose] def adapterIdleState : PicoAxilAdapterState :=
  { ack_awvalid := 0#1, ack_arvalid := 0#1, ack_wvalid := 0#1,
    xfer_done := 0#1, mem_ready_reg := 0#1 }

/-- Pure Lean functional specification of one `qPicoAxilAdapter` cycle. -/
@[expose] def adapterStepSpec (st : PicoAxilAdapterState) (inp : PicoAxilAdapterIn) :
    PicoAxilAdapterState × PicoAxilAdapterOut :=
  let m := inp.mem
  let isWrite := m.mem_wstrb != 0#4
  let isRead  := !isWrite
  let mv      := m.mem_valid == 1#1
  let awv     := mv && isWrite && (st.ack_awvalid == 0#1)
  let wv      := mv && isWrite && (st.ack_wvalid == 0#1)
  let arv     := mv && isRead  && (st.ack_arvalid == 0#1)
  let br      := mv && isWrite
  let rr      := mv && isRead
  let arprot  := if m.mem_instr == 1#1 then 0b100#3 else 0b000#3
  let out : PicoAxilAdapterOut :=
    { axi :=
        { aw     := { addr := m.mem_addr, prot := 0#3, valid := BitVec.ofBool awv }
        , w      := { data := m.mem_wdata, strb := m.mem_wstrb, valid := BitVec.ofBool wv }
        , bready := BitVec.ofBool br
        , ar     := { addr := m.mem_addr, prot := arprot, valid := BitVec.ofBool arv }
        , rready := BitVec.ofBool rr }
    , mem := { mem_ready := st.mem_ready_reg, mem_rdata := inp.mem_axi_rdata } }
  let nxt : PicoAxilAdapterState :=
    if inp.resetn == 0#1 then
      { st with ack_awvalid := 0#1, mem_ready_reg := 0#1 }
    else
      let clr := (st.xfer_done == 1#1) || !mv
      let awN := if clr then 0#1
                 else if (inp.mem_axi_awready == 1#1) && awv then 1#1
                 else st.ack_awvalid
      let arN := if clr then 0#1
                 else if (inp.mem_axi_arready == 1#1) && arv then 1#1
                 else st.ack_arvalid
      let wN  := if clr then 0#1
                 else if (inp.mem_axi_wready == 1#1) && wv then 1#1
                 else st.ack_wvalid
      let xdN := BitVec.ofBool (mv && (st.mem_ready_reg == 1#1))
      let rdN := BitVec.ofBool ((isWrite && (inp.mem_axi_bvalid == 1#1)) ||
                                (isRead  && (inp.mem_axi_rvalid == 1#1)))
      { ack_awvalid := awN, ack_arvalid := arN, ack_wvalid := wN,
        xfer_done := xdN, mem_ready_reg := rdN }
  (nxt, out)

private def adapterCoreSpec (isW : BitVec 1) (st : PicoAxilAdapterState)
    (inp : PicoAxilAdapterIn) : PicoAxilAdapterState × PicoAxilAdapterOut :=
  let m := inp.mem
  let isWrite := isW == 1#1
  let isRead  := !isWrite
  let mv      := m.mem_valid == 1#1
  let awv     := mv && isWrite && (st.ack_awvalid == 0#1)
  let wv      := mv && isWrite && (st.ack_wvalid == 0#1)
  let arv     := mv && isRead  && (st.ack_arvalid == 0#1)
  let br      := mv && isWrite
  let rr      := mv && isRead
  let arprot  := if m.mem_instr == 1#1 then 0b100#3 else 0b000#3
  let out : PicoAxilAdapterOut :=
    { axi :=
        { aw     := { addr := m.mem_addr, prot := 0#3, valid := BitVec.ofBool awv }
        , w      := { data := m.mem_wdata, strb := m.mem_wstrb, valid := BitVec.ofBool wv }
        , bready := BitVec.ofBool br
        , ar     := { addr := m.mem_addr, prot := arprot, valid := BitVec.ofBool arv }
        , rready := BitVec.ofBool rr }
    , mem := { mem_ready := st.mem_ready_reg, mem_rdata := inp.mem_axi_rdata } }
  let nxt : PicoAxilAdapterState :=
    if inp.resetn == 0#1 then
      { st with ack_awvalid := 0#1, mem_ready_reg := 0#1 }
    else
      let clr := (st.xfer_done == 1#1) || !mv
      let awN := if clr then 0#1
                 else if (inp.mem_axi_awready == 1#1) && awv then 1#1
                 else st.ack_awvalid
      let arN := if clr then 0#1
                 else if (inp.mem_axi_arready == 1#1) && arv then 1#1
                 else st.ack_arvalid
      let wN  := if clr then 0#1
                 else if (inp.mem_axi_wready == 1#1) && wv then 1#1
                 else st.ack_wvalid
      let xdN := BitVec.ofBool (mv && (st.mem_ready_reg == 1#1))
      let rdN := BitVec.ofBool ((isWrite && (inp.mem_axi_bvalid == 1#1)) ||
                                (isRead  && (inp.mem_axi_rvalid == 1#1)))
      { ack_awvalid := awN, ack_arvalid := arN, ack_wvalid := wN,
        xfer_done := xdN, mem_ready_reg := rdN }
  (nxt, out)

private theorem bv1_and_spec (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_spec (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a == 1#1) || (b == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_isZero_spec (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = BitVec.ofBool (!(a == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

private theorem adapterCore_eq (isW : BitVec 1) (st : PicoAxilAdapterState)
    (inp : PicoAxilAdapterIn) :
    (stepPicoAxilAdapterCore (.const isW) (.const st.toQ) (.const inp.toQ)).interp =
      let p := adapterCoreSpec isW st inp
      (p.1.toQ, p.2.toQ) := by
  rcases st with ⟨aaw, aar, aw, xd, mr⟩
  rcases inp with ⟨rstn, awr, wr, bv, arr, rv, rdat, ⟨mv, minstr, maddr, mwdat, mwstrb⟩⟩
  dsimp only [stepPicoAxilAdapterCore]
  refine qLet (P := fun x => x = _) (fun s hs =>
    qLet (P := fun x => x = _) (fun i hi =>
    qLet (P := fun x => x = _) (fun m hm =>
    qLet (P := fun x => x = _) (fun isW' hisW =>
    qLet (P := fun x => x = _) (fun isRead hisRead =>
    qLet (P := fun x => x = _) (fun awvalid hawvalid =>
    qLet (P := fun x => x = _) (fun wvalid hwvalid =>
    qLet (P := fun x => x = _) (fun arvalid harvalid =>
    qLet (P := fun x => x = _) (fun bready hbready =>
    qLet (P := fun x => x = _) (fun rready hrready =>
    qLet (P := fun x => x = _) (fun arprot harprot =>
    qLet (P := fun x => x = _) (fun clrAck hclrAck =>
    qLet (P := fun x => x = _) (fun awNext hawNext =>
    qLet (P := fun x => x = _) (fun arNext harNext =>
    qLet (P := fun x => x = _) (fun wNext hwNext =>
    qLet (P := fun x => x = _) (fun xdNext hxdNext =>
    qLet (P := fun x => x = _) (fun rdyNext hrdyNext =>
    qBind (P := fun x => x = _) (fun nxt hnxt =>
    qBind (P := fun x => x = _) (fun out hout => ?_)))))))))))))))))))
  subst s; subst i; subst m; subst isW'
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    PicoAxilAdapterState.toQ, PicoAxilAdapterIn.toQ, PicoMemReq.toQ] at hisRead hawvalid hwvalid
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    PicoAxilAdapterState.toQ, PicoAxilAdapterIn.toQ, PicoMemReq.toQ] at harvalid hbready hrready
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    PicoAxilAdapterState.toQ, PicoAxilAdapterIn.toQ, PicoMemReq.toQ] at harprot hclrAck hawNext
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    PicoAxilAdapterState.toQ, PicoAxilAdapterIn.toQ, PicoMemReq.toQ] at harNext hwNext hxdNext
  dsimp only [QExpr.interp, QPath.get, QType.structGetAt, QUnop.interp, QBinop.interp,
    PicoAxilAdapterState.toQ, PicoAxilAdapterIn.toQ, PicoMemReq.toQ] at hrdyNext
  simp only [bv1_and_spec, bv1_isZero_spec] at hisRead hawvalid hwvalid harvalid
  simp only [bv1_and_spec] at hbready hrready
  simp only [bv1_ne_zero_eq_beq1, bv1_and_spec, bv1_or_spec,
    bv1_isZero_spec] at harprot hclrAck hawNext
  simp only [bv1_ne_zero_eq_beq1, bv1_and_spec,
    bv1_or_spec] at harNext hwNext hxdNext hrdyNext
  have hAwEq : awvalid = BitVec.ofBool ((mv == 1#1) && (isW == 1#1) && (aaw == 0#1)) := by
    rw [hawvalid]; rcases bv1_cases aaw with rfl | rfl <;> simp [bv1_ofBool_eq_one]
  have hWEq : wvalid = BitVec.ofBool ((mv == 1#1) && (isW == 1#1) && (aw == 0#1)) := by
    rw [hwvalid]; rcases bv1_cases aw with rfl | rfl <;> simp [bv1_ofBool_eq_one]
  have hArEq : arvalid = BitVec.ofBool ((mv == 1#1) && !(isW == 1#1) && (aar == 0#1)) := by
    rw [harvalid, hisRead]; rcases bv1_cases aar with rfl | rfl <;> simp [bv1_ofBool_eq_one]
  have hRdyEq : rready = BitVec.ofBool ((mv == 1#1) && !(isW == 1#1)) := by
    rw [hrready, hisRead]; simp [bv1_ofBool_eq_one]
  have hClrEq : clrAck = BitVec.ofBool ((xd == 1#1) || !(mv == 1#1)) := by
    rw [hclrAck]; simp [bv1_ofBool_eq_one]
  have hAwN : awNext = (if ((xd == 1#1) || !(mv == 1#1)) = true then 0#1
      else if ((awr == 1#1) && ((mv == 1#1) && (isW == 1#1) && (aaw == 0#1))) = true then 1#1
      else aaw) := by
    rw [hawNext, hClrEq, hAwEq]; simp [bv1_ofBool_eq_one]; rfl
  have hArN : arNext = (if ((xd == 1#1) || !(mv == 1#1)) = true then 0#1
      else if ((arr == 1#1) && ((mv == 1#1) && !(isW == 1#1) && (aar == 0#1))) = true then 1#1
      else aar) := by
    rw [harNext, hClrEq, hArEq]; simp [bv1_ofBool_eq_one]; rfl
  have hWN : wNext = (if ((xd == 1#1) || !(mv == 1#1)) = true then 0#1
      else if ((wr == 1#1) && ((mv == 1#1) && (isW == 1#1) && (aw == 0#1))) = true then 1#1
      else aw) := by
    rw [hwNext, hClrEq, hWEq]; simp [bv1_ofBool_eq_one]; rfl
  have hRdyN : rdyNext = BitVec.ofBool (((isW == 1#1) && (bv == 1#1)) ||
      (!(isW == 1#1) && (rv == 1#1))) := by
    rw [hrdyNext, hisRead]; simp [bv1_ofBool_eq_one]
  subst hAwEq; subst hWEq; subst hArEq; subst hbready; subst hRdyEq; subst harprot
  subst hAwN; subst hArN; subst hWN; subst hxdNext; subst hRdyN
  rcases bv1_cases rstn with rfl | rfl <;>
    (subst hnxt; subst hout; rfl)

/-- Exact single-step equivalence between `qPicoAxilAdapter.stepFn` and `adapterStepSpec`. -/
theorem qPicoAxilAdapter_step_eq (st : PicoAxilAdapterState) (inp : PicoAxilAdapterIn) :
    let res := qPicoAxilAdapter.stepFn (PicoAxilAdapterState.toQ st) (PicoAxilAdapterIn.toQ inp)
    (PicoAxilAdapterState.ofQ res.1, PicoAxilAdapterOut.ofQ res.2) = adapterStepSpec st inp := by
  have hIsW : BitVec.ofBool (BitVec.ofBool (inp.mem.mem_wstrb == 0#4) == 0#1) =
      BitVec.ofBool (inp.mem.mem_wstrb != 0#4) := by
    cases h : (inp.mem.mem_wstrb == 0#4) <;> simp [bne, h]
  have hCore := adapterCore_eq
    (BitVec.ofBool (BitVec.ofBool (inp.mem.mem_wstrb == 0#4) == 0#1)) st inp
  change (PicoAxilAdapterState.ofQ
    (stepPicoAxilAdapterCore
      (.const (BitVec.ofBool (BitVec.ofBool (inp.mem.mem_wstrb == 0#4) == 0#1)))
      (.const st.toQ) (.const inp.toQ)).interp.1,
    PicoAxilAdapterOut.ofQ
    (stepPicoAxilAdapterCore
      (.const (BitVec.ofBool (BitVec.ofBool (inp.mem.mem_wstrb == 0#4) == 0#1)))
      (.const st.toQ) (.const inp.toQ)).interp.2) = adapterStepSpec st inp
  rw [hCore, hIsW]
  simp only [PicoAxilAdapterState.ofQ_toQ, PicoAxilAdapterOut.ofQ_toQ,
    adapterCoreSpec, adapterStepSpec, bv1_ofBool_eq_one]

/-- Count cycles `k < n` satisfying predicate `p k`. -/
@[expose] def countBefore (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBefore p n + if p n then 1 else 0

theorem countBefore_zero_of_all_false {p : Nat → Bool} {n : Nat}
    (h : ∀ k < n, p k = false) : countBefore p n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [countBefore, h m (Nat.lt_succ_self m), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

theorem countBefore_eq_one_of_unique {p : Nat → Bool} {n k0 : Nat}
    (hk0 : k0 < n) (ht : p k0 = true)
    (hf : ∀ k < n, k ≠ k0 → p k = false) : countBefore p n = 1 := by
  induction n with
  | zero => cases hk0
  | succ m ih =>
    simp only [countBefore]
    by_cases hEq : m = k0
    · subst hEq
      have h0 : countBefore p m = 0 :=
        countBefore_zero_of_all_false (fun k hk => hf k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))
      simp [h0, ht]
    · have hlt : k0 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk0) (Ne.symm hEq)
      have hm : p m = false := hf m (Nat.lt_succ_self m) hEq
      have ih' := ih hlt (fun k hk hne => hf k (Nat.lt_succ_of_lt hk) hne)
      simp [ih', hm]

/-- **Adapter Native Read Theorem (`PIPELINE_AXI_MEM_READY = 1`)**:
Starting from `adapterIdleState`, when a PicoRV32 native read (`mem_valid = 1`, `mem_wstrb = 0`)
is held across cycles `0 .. tR` with `resetn = 1`, `arready` first asserted at cycle `tAr ≤ tR`,
and `rvalid` first asserted at cycle `tR`:
1. Across cycles `0 .. tR` (`tR + 1` cycles), **exactly one** AXI4-Lite AR handshake fires (at
   `tAr`), carrying the exact `mem_addr` and `arprot = if mem_instr then 3'b100 else 3'b000`.
2. **Zero** AW or W handshakes occur and `bready = 0` on every cycle `k ≤ tR`.
3. `rready = 1` and `mem_rdata = mem_axi_rdata` on every cycle `k ≤ tR` (in particular at `tR`).
4. `mem_ready = 0` for all `k ≤ tR`, and `mem_ready = 1` at cycle `tR + 1`. -/
theorem qPicoAxilAdapter_read_single_txn
    (req : PicoMemReq) (inputs : Nat → PicoAxilAdapterIn) (tAr tR : Nat)
    (hValid : req.mem_valid = 1#1)
    (hRead : req.mem_wstrb = 0#4)
    (hLe : tAr ≤ tR)
    (hRst : ∀ k ≤ tR, (inputs k).resetn = 1#1)
    (hReq : ∀ k ≤ tR, (inputs k).mem = req)
    (hArBefore : ∀ k < tAr, (inputs k).mem_axi_arready = 0#1)
    (hArAt : (inputs tAr).mem_axi_arready = 1#1)
    (hRBefore : ∀ k < tR, (inputs k).mem_axi_rvalid = 0#1)
    (hRAt : (inputs tR).mem_axi_rvalid = 1#1) :
    let stAt (k : Nat) := PicoAxilAdapterState.ofQ
      (qPicoAxilAdapter.stateAt (PicoAxilAdapterState.toQ adapterIdleState)
        (fun i => PicoAxilAdapterIn.toQ (inputs i)) k)
    let outAt (k : Nat) := PicoAxilAdapterOut.ofQ
      (qPicoAxilAdapter.outAt (PicoAxilAdapterState.toQ adapterIdleState)
        (fun i => PicoAxilAdapterIn.toQ (inputs i)) k)
    countBefore (fun k => (outAt k).axi.ar.valid == 1#1 && (inputs k).mem_axi_arready == 1#1)
      (tR + 1) = 1 ∧
    countBefore (fun k => (outAt k).axi.aw.valid == 1#1 && (inputs k).mem_axi_awready == 1#1)
      (tR + 1) = 0 ∧
    countBefore (fun k => (outAt k).axi.w.valid == 1#1 && (inputs k).mem_axi_wready == 1#1)
      (tR + 1) = 0 ∧
    (outAt tAr).axi.ar.valid = 1#1 ∧
    (outAt tAr).axi.ar.addr = req.mem_addr ∧
    (outAt tAr).axi.ar.prot = (if req.mem_instr == 1#1 then 0b100#3 else 0b000#3) ∧
    (outAt tR).axi.rready = 1#1 ∧
    (outAt tR).mem.mem_rdata = (inputs tR).mem_axi_rdata ∧
    (∀ k ≤ tR, (outAt k).mem.mem_ready = 0#1) ∧
    (stAt (tR + 1)).mem_ready_reg = 1#1 ∧
    (outAt (tR + 1)).mem.mem_ready = 1#1 := by
  intro stAt outAt
  have hStep : ∀ k, stAt (k + 1) = (adapterStepSpec (stAt k) (inputs k)).1 ∧
                    outAt k = (adapterStepSpec (stAt k) (inputs k)).2 := by
    intro k
    have hEq := qPicoAxilAdapter_step_eq (stAt k) (inputs k)
    have hQ : PicoAxilAdapterState.toQ (stAt k) =
        qPicoAxilAdapter.stateAt (PicoAxilAdapterState.toQ adapterIdleState)
          (fun i => PicoAxilAdapterIn.toQ (inputs i)) k :=
      PicoAxilAdapterState.toQ_ofQ _
    constructor
    · change PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn _ _).1 = _
      rw [← hQ]; exact congrArg Prod.fst hEq
    · change PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn _ _).2 = _
      rw [← hQ]; exact congrArg Prod.snd hEq
  have hState : ∀ k ≤ tR,
      stAt k = { ack_awvalid := 0#1
               , ack_arvalid := BitVec.ofBool (decide (tAr < k))
               , ack_wvalid := 0#1
               , xfer_done := 0#1
               , mem_ready_reg := 0#1 } := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hmLe : m ≤ tR := Nat.le_of_lt hk
      have ih' := ih hmLe
      rw [(hStep m).1, ih']
      simp only [adapterStepSpec, hRst m hmLe, hReq m hmLe, hValid, hRead,
        hRBefore m hk]
      by_cases hlt : m < tAr
      · have hnotlt : ¬(tAr < m) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
        have hnotltS : ¬(tAr < m + 1) := Nat.not_lt_of_ge hlt
        simp [hnotlt, hnotltS, hArBefore m hlt]
      · by_cases heq : m = tAr
        · subst heq
          simp [hArAt]
        · have hgt : tAr < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          have hgtS : tAr < m + 1 := Nat.lt_succ_of_lt hgt
          simp [hgt, hgtS]
  have hOut : ∀ k ≤ tR,
      (outAt k).axi.ar.valid = BitVec.ofBool (decide (k ≤ tAr)) ∧
      (outAt k).axi.aw.valid = 0#1 ∧
      (outAt k).axi.w.valid = 0#1 ∧
      (outAt k).axi.ar.addr = req.mem_addr ∧
      (outAt k).axi.ar.prot = (if req.mem_instr == 1#1 then 0b100#3 else 0b000#3) ∧
      (outAt k).axi.rready = 1#1 ∧
      (outAt k).mem.mem_ready = 0#1 ∧
      (outAt k).mem.mem_rdata = (inputs k).mem_axi_rdata := by
    intro k hk
    rw [(hStep k).2, hState k hk]
    simp only [adapterStepSpec, hReq k hk, hValid, hRead]
    by_cases h : k ≤ tAr
    · have hnot : ¬(tAr < k) := Nat.not_lt_of_ge h
      simp [h, hnot]
    · have hlt : tAr < k := Nat.lt_of_not_ge h
      simp [h, hlt]
  have hStNext : (stAt (tR + 1)).mem_ready_reg = 1#1 := by
    rw [(hStep tR).1, hState tR (Nat.le_refl tR)]
    simp [adapterStepSpec, hRst tR (Nat.le_refl tR), hReq tR (Nat.le_refl tR),
      hValid, hRead, hRAt]
  have hOutNext : (outAt (tR + 1)).mem.mem_ready = 1#1 := by
    rw [(hStep (tR + 1)).2]
    simpa [adapterStepSpec] using hStNext
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hStNext, hOutNext⟩
  · refine countBefore_eq_one_of_unique (Nat.lt_succ_of_le hLe) ?_ ?_
    · simp [(hOut tAr hLe).1, hArAt]
    · intro k hk hne
      have hkLe : k ≤ tR := Nat.lt_succ_iff.mp hk
      by_cases hlt : k < tAr
      · simp [hArBefore k hlt]
      · have hgt : ¬(k ≤ tAr) := fun h => hne (Nat.le_antisymm h (Nat.le_of_not_lt hlt))
        simp [(hOut k hkLe).1, hgt]
  · refine countBefore_zero_of_all_false (fun k hk => ?_)
    simp [(hOut k (Nat.lt_succ_iff.mp hk)).2.1]
  · refine countBefore_zero_of_all_false (fun k hk => ?_)
    simp [(hOut k (Nat.lt_succ_iff.mp hk)).2.2.1]
  · simpa using (hOut tAr hLe).1
  · exact (hOut tAr hLe).2.2.2.1
  · exact (hOut tAr hLe).2.2.2.2.1
  · exact (hOut tR (Nat.le_refl tR)).2.2.2.2.2.1
  · exact (hOut tR (Nat.le_refl tR)).2.2.2.2.2.2.2
  · intro k hk; exact (hOut k hk).2.2.2.2.2.2.1

/-- **Adapter Native Write Theorem (`PIPELINE_AXI_MEM_READY = 1`)**:
Starting from `adapterIdleState`, when a PicoRV32 native write (`mem_valid = 1`, `mem_wstrb ≠ 0`)
is held across cycles `0 .. tB` with `resetn = 1`, `awready` first asserted at `tAw ≤ tB`,
`wready` first asserted at `tW ≤ tB`, and `bvalid` first asserted at `tB`:
1. Across cycles `0 .. tB`, **exactly one** AW handshake fires (at `tAw`, with `awaddr = mem_addr`,
   `awprot = 0`), **exactly one** W handshake fires (at `tW`, with `wdata = mem_wdata`,
   `wstrb = mem_wstrb`), and **zero** AR handshakes fire.
2. `bready = 1` on every cycle `k ≤ tB`.
3. `mem_ready = 0` for all `k ≤ tB`, and `mem_ready = 1` at cycle `tB + 1`. -/
theorem qPicoAxilAdapter_write_single_txn
    (req : PicoMemReq) (inputs : Nat → PicoAxilAdapterIn) (tAw tW tB : Nat)
    (hValid : req.mem_valid = 1#1)
    (hWrite : req.mem_wstrb ≠ 0#4)
    (hAwLe : tAw ≤ tB)
    (hWLe : tW ≤ tB)
    (hRst : ∀ k ≤ tB, (inputs k).resetn = 1#1)
    (hReq : ∀ k ≤ tB, (inputs k).mem = req)
    (hAwBefore : ∀ k < tAw, (inputs k).mem_axi_awready = 0#1)
    (hAwAt : (inputs tAw).mem_axi_awready = 1#1)
    (hWBefore : ∀ k < tW, (inputs k).mem_axi_wready = 0#1)
    (hWAt : (inputs tW).mem_axi_wready = 1#1)
    (hBBefore : ∀ k < tB, (inputs k).mem_axi_bvalid = 0#1)
    (hBAt : (inputs tB).mem_axi_bvalid = 1#1) :
    let stAt (k : Nat) := PicoAxilAdapterState.ofQ
      (qPicoAxilAdapter.stateAt (PicoAxilAdapterState.toQ adapterIdleState)
        (fun i => PicoAxilAdapterIn.toQ (inputs i)) k)
    let outAt (k : Nat) := PicoAxilAdapterOut.ofQ
      (qPicoAxilAdapter.outAt (PicoAxilAdapterState.toQ adapterIdleState)
        (fun i => PicoAxilAdapterIn.toQ (inputs i)) k)
    countBefore (fun k => (outAt k).axi.aw.valid == 1#1 && (inputs k).mem_axi_awready == 1#1)
      (tB + 1) = 1 ∧
    countBefore (fun k => (outAt k).axi.w.valid == 1#1 && (inputs k).mem_axi_wready == 1#1)
      (tB + 1) = 1 ∧
    countBefore (fun k => (outAt k).axi.ar.valid == 1#1 && (inputs k).mem_axi_arready == 1#1)
      (tB + 1) = 0 ∧
    (outAt tAw).axi.aw.valid = 1#1 ∧
    (outAt tAw).axi.aw.addr = req.mem_addr ∧
    (outAt tAw).axi.aw.prot = 0#3 ∧
    (outAt tW).axi.w.valid = 1#1 ∧
    (outAt tW).axi.w.data = req.mem_wdata ∧
    (outAt tW).axi.w.strb = req.mem_wstrb ∧
    (outAt tB).axi.bready = 1#1 ∧
    (∀ k ≤ tB, (outAt k).mem.mem_ready = 0#1) ∧
    (stAt (tB + 1)).mem_ready_reg = 1#1 ∧
    (outAt (tB + 1)).mem.mem_ready = 1#1 := by
  intro stAt outAt
  have hWriteB : (req.mem_wstrb != 0#4) = true := by
    simp [hWrite]
  have hStep : ∀ k, stAt (k + 1) = (adapterStepSpec (stAt k) (inputs k)).1 ∧
                    outAt k = (adapterStepSpec (stAt k) (inputs k)).2 := by
    intro k
    have hEq := qPicoAxilAdapter_step_eq (stAt k) (inputs k)
    have hQ : PicoAxilAdapterState.toQ (stAt k) =
        qPicoAxilAdapter.stateAt (PicoAxilAdapterState.toQ adapterIdleState)
          (fun i => PicoAxilAdapterIn.toQ (inputs i)) k :=
      PicoAxilAdapterState.toQ_ofQ _
    constructor
    · change PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn _ _).1 = _
      rw [← hQ]; exact congrArg Prod.fst hEq
    · change PicoAxilAdapterOut.ofQ (qPicoAxilAdapter.stepFn _ _).2 = _
      rw [← hQ]; exact congrArg Prod.snd hEq
  have hState : ∀ k ≤ tB,
      stAt k = { ack_awvalid := BitVec.ofBool (decide (tAw < k))
               , ack_arvalid := 0#1
               , ack_wvalid := BitVec.ofBool (decide (tW < k))
               , xfer_done := 0#1
               , mem_ready_reg := 0#1 } := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hmLe : m ≤ tB := Nat.le_of_lt hk
      have ih' := ih hmLe
      rw [(hStep m).1, ih']
      simp only [adapterStepSpec, hRst m hmLe, hReq m hmLe, hValid, hWriteB, hBBefore m hk]
      have hAwStep :
          (if (inputs m).mem_axi_awready == 1#1 && (BitVec.ofBool (decide (tAw < m)) == 0#1)
           then 1#1 else BitVec.ofBool (decide (tAw < m))) =
          BitVec.ofBool (decide (tAw < m + 1)) := by
        by_cases hlt : m < tAw
        · have h1 : ¬(tAw < m) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
          have h2 : ¬(tAw < m + 1) := Nat.not_lt_of_ge hlt
          simp [h1, h2, hAwBefore m hlt]
        · by_cases heq : m = tAw
          · subst heq; simp [hAwAt]
          · have h1 : tAw < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
            have h2 : tAw < m + 1 := Nat.lt_succ_of_lt h1
            simp [h1, h2]
      have hWStep :
          (if (inputs m).mem_axi_wready == 1#1 && (BitVec.ofBool (decide (tW < m)) == 0#1)
           then 1#1 else BitVec.ofBool (decide (tW < m))) =
          BitVec.ofBool (decide (tW < m + 1)) := by
        by_cases hlt : m < tW
        · have h1 : ¬(tW < m) := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
          have h2 : ¬(tW < m + 1) := Nat.not_lt_of_ge hlt
          simp [h1, h2, hWBefore m hlt]
        · by_cases heq : m = tW
          · subst heq; simp [hWAt]
          · have h1 : tW < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
            have h2 : tW < m + 1 := Nat.lt_succ_of_lt h1
            simp [h1, h2]
      have hZeroEqOne : ((0#1 : BitVec 1) == 1#1) = false := rfl
      have hOneEqZero : ((1#1 : BitVec 1) == 0#1) = false := rfl
      simp only [hZeroEqOne, hOneEqZero, beq_self_eq_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        bv1_ofBool_false]
      rw [hAwStep, hWStep]
  have hOut : ∀ k ≤ tB,
      (outAt k).axi.aw.valid = BitVec.ofBool (decide (k ≤ tAw)) ∧
      (outAt k).axi.w.valid = BitVec.ofBool (decide (k ≤ tW)) ∧
      (outAt k).axi.ar.valid = 0#1 ∧
      (outAt k).axi.aw.addr = req.mem_addr ∧
      (outAt k).axi.aw.prot = 0#3 ∧
      (outAt k).axi.w.data = req.mem_wdata ∧
      (outAt k).axi.w.strb = req.mem_wstrb ∧
      (outAt k).axi.bready = 1#1 ∧
      (outAt k).mem.mem_ready = 0#1 := by
    intro k hk
    rw [(hStep k).2, hState k hk]
    simp only [adapterStepSpec, hReq k hk, hValid, hWriteB]
    have hAwV : BitVec.ofBool (BitVec.ofBool (decide (tAw < k)) == 0#1) =
        BitVec.ofBool (decide (k ≤ tAw)) := by
      by_cases h : k ≤ tAw
      · have h' : ¬(tAw < k) := Nat.not_lt_of_ge h; simp [h, h']
      · have h' : tAw < k := Nat.lt_of_not_ge h; simp [h, h']
    have hWV : BitVec.ofBool (BitVec.ofBool (decide (tW < k)) == 0#1) =
        BitVec.ofBool (decide (k ≤ tW)) := by
      by_cases h : k ≤ tW
      · have h' : ¬(tW < k) := Nat.not_lt_of_ge h; simp [h, h']
      · have h' : tW < k := Nat.lt_of_not_ge h; simp [h, h']
    simp [hAwV, hWV]
  have hStNext : (stAt (tB + 1)).mem_ready_reg = 1#1 := by
    rw [(hStep tB).1, hState tB (Nat.le_refl tB)]
    simp [adapterStepSpec, hRst tB (Nat.le_refl tB), hReq tB (Nat.le_refl tB),
      hValid, hWriteB, hBAt]
  have hOutNext : (outAt (tB + 1)).mem.mem_ready = 1#1 := by
    rw [(hStep (tB + 1)).2]
    simpa [adapterStepSpec] using hStNext
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hStNext, hOutNext⟩
  · refine countBefore_eq_one_of_unique (Nat.lt_succ_of_le hAwLe) ?_ ?_
    · simp [(hOut tAw hAwLe).1, hAwAt]
    · intro k hk hne
      have hkLe : k ≤ tB := Nat.lt_succ_iff.mp hk
      by_cases hlt : k < tAw
      · simp [hAwBefore k hlt]
      · have hgt : ¬(k ≤ tAw) := fun h => hne (Nat.le_antisymm h (Nat.le_of_not_lt hlt))
        simp [(hOut k hkLe).1, hgt]
  · refine countBefore_eq_one_of_unique (Nat.lt_succ_of_le hWLe) ?_ ?_
    · simp [(hOut tW hWLe).2.1, hWAt]
    · intro k hk hne
      have hkLe : k ≤ tB := Nat.lt_succ_iff.mp hk
      by_cases hlt : k < tW
      · simp [hWBefore k hlt]
      · have hgt : ¬(k ≤ tW) := fun h => hne (Nat.le_antisymm h (Nat.le_of_not_lt hlt))
        simp [(hOut k hkLe).2.1, hgt]
  · refine countBefore_zero_of_all_false (fun k hk => ?_)
    simp [(hOut k (Nat.lt_succ_iff.mp hk)).2.2.1]
  · simpa using (hOut tAw hAwLe).1
  · exact (hOut tAw hAwLe).2.2.2.1
  · exact (hOut tAw hAwLe).2.2.2.2.1
  · simpa using (hOut tW hWLe).2.1
  · exact (hOut tW hWLe).2.2.2.2.2.1
  · exact (hOut tW hWLe).2.2.2.2.2.2.1
  · exact (hOut tB (Nat.le_refl tB)).2.2.2.2.2.2.2.1
  · intro k hk; exact (hOut k hk).2.2.2.2.2.2.2.2

/-- **Exact Synchronous Partial-Reset Step (`<= std3`)**:
When `resetn = 0`, `qPicoAxilAdapter` clears `ack_awvalid` and `mem_ready_reg` to `0` while
`ack_arvalid`, `ack_wvalid`, and `xfer_done` hold their previous values (matching fabricated
`SDFKCNQD` vs `SDFQOPPSBD` cells in `/prv_axil`). -/
theorem qPicoAxilAdapter_reset_step (st : PicoAxilAdapterState) (inp : PicoAxilAdapterIn)
    (hRst : inp.resetn = 0#1) :
    PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn st.toQ inp.toQ).1 =
      { st with ack_awvalid := 0#1, mem_ready_reg := 0#1 } := by
  have hS := congrArg Prod.fst (qPicoAxilAdapter_step_eq st inp)
  dsimp only at hS
  rw [hS]
  simp [adapterStepSpec, hRst]

/-- **Unconditional 1-Cycle Reset-Recovery Theorem for the 3 Unreset Flops (`<= std3`)**:
From ANY arbitrary 5-bit power-on state `st`, a single quiescent idle cycle (`resetn = 1,
mem_valid = 0, mem_axi_bvalid = 0, mem_axi_rvalid = 0`, matching `/axil_demux` after async reset)
— either immediately or after a `resetn = 0` cycle — unconditionally clears ALL 5 flops
(`ack_awvalid`, `ack_arvalid`, `ack_wvalid`, `xfer_done`, `mem_ready_reg`) to `adapterIdleState`.
-/
theorem qPicoAxilAdapter_reset_recovery_idle (st : PicoAxilAdapterState)
    (i0 i1 : PicoAxilAdapterIn)
    (h1 : i1.resetn = 1#1 ∧ i1.mem.mem_valid = 0#1 ∧
          i1.mem_axi_bvalid = 0#1 ∧ i1.mem_axi_rvalid = 0#1) :
    let sDirect := PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn st.toQ i1.toQ).1
    let sAfterRst := PicoAxilAdapterState.ofQ
      (qPicoAxilAdapter.stepFn
        (PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn st.toQ i0.toQ).1).toQ i1.toQ).1
    sDirect = adapterIdleState ∧ sAfterRst = adapterIdleState := by
  have hIdleStep : ∀ s : PicoAxilAdapterState,
      PicoAxilAdapterState.ofQ (qPicoAxilAdapter.stepFn s.toQ i1.toQ).1 = adapterIdleState := by
    intro s
    have hS := congrArg Prod.fst (qPicoAxilAdapter_step_eq s i1)
    dsimp only at hS
    rw [hS]
    rcases s with ⟨aaw, aar, aw, xd, mr⟩
    rcases bv1_cases aaw with rfl | rfl <;> rcases bv1_cases aar with rfl | rfl <;>
      rcases bv1_cases aw with rfl | rfl <;> rcases bv1_cases xd with rfl | rfl <;>
      rcases bv1_cases mr with rfl | rfl <;>
      simp [adapterStepSpec, adapterIdleState, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  exact ⟨hIdleStep st, hIdleStep _⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Adapter
