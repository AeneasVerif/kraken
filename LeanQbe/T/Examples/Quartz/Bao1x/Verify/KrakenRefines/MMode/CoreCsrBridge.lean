/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.MmioSem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeBridge
import Kraken.RISCV.Regs

/-!
# M-Mode WARL CSR Coupling, `NoActiveIrq`, & Parametric Zicsr Refinement
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.CoreCsrBridge`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning M-mode
CSR bridge extending Milestone 3 without forking any M3 module:
1. **WARL-Masked CSR Coupling (`csrsAgree32`):** Couples live `CsrTrap.CsrFile` (`590` FF) to
   `Kraken.RISCV.CsrFile 32` across all 9 implemented M-mode CSRs (`0x300, 0x304, 0x305,
   0x340..0x343, 0xbc0, 0xfc0`). Note: hardware POR initializes `mstatus.mpp = 3#2, spp = 1#1`
   (`hwPackMstatus = 0x0000_1900#32`), so coupled Kraken POR traces start with `mstatus =
   0x0000_1900#32` (preserving `WarlWriteClean` on `0x1900 ||| 0x8 = 0x1908`).
2. **Relaxed Interrupt-Free Invariant (`NoActiveIrq`):** Replaces M3's strict `mieZero` so Boot0
   enabling `mstatus.mie = 1 ∧ mie[MEIE] = 1 ∧ mim[13] = 1` with quiet external IRQs preserves
   `irqArb.valid = 0#1` and `pendingIrq.valid = 0#1`.
3. **Parametric Unit-Level Zicsr Refinement (`bao1x_csr_step_refines_kraken`):** Single parametric
   theorem covering all 6 Zicsr instructions (`CSRRW`/`CSRRS`/`CSRRC`/`CSRRWI`/`CSRRSI`/`CSRRCI`)
   on all 9 implemented CSRs directly over live `DecodeSpecs.rv32DecodeEval`, `srcPluginFn`,
   `csrTrapEarlyMod`, `csrRmwMod`, `csrTrapNextMod`, and `memResultMuxFn` (under unit-level
   `nextIn` wiring and quiet external IRQ pins `extIrqPending = 0 ∧ (extIrq &&& cpuIrqPinMask)
   = 0`).
4. **Boot0 CSR Setup, Synchronous Trap, & Full `MRET` Kraken Refinement:**
   - Boot0 CSR setup projections (`csrsAgree32_boot0_irq_enabled*`),
   - Unit-level `bao1x_mModeTrap_refines_kraken` (parameterized by `hTval : excBadAddr = tval`,
     noting RTL latches `exe.inst`/`dec.inst` on `ECALL`/`EBREAK`/illegal decode whereas Kraken
     `MmioSem` writes `0`/`pcWord`),
   - `bao1x_mret_updates_csrs` (including `f'.mstatus.mpp = .user`) and full Kraken `.MRET`
     refinement **`bao1x_mret_refines_kraken`** proving `csrsAgree32` preservation with
     `mstatus.mpp = .user` (`0#2`, RISC-V Priv Spec §3.1.6.1) and exact agreement with
     `Operation.interp .rv32imacM .MRET`! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

public section

/-! ## 1. WARL Masks, Tracked CSR Table, & `csrsAgree32` Coupling -/

abbrev MSTATUS_WARL_MASK : BitVec 32 := 0x000E_19AA#32
private abbrev MIE_M_WARL_MASK   : BitVec 32 := 0x0000_0888#32
abbrev MIE_WARL_MASK     : BitVec 32 := 0x0000_0AAA#32
abbrev MCAUSE_WARL_MASK  : BitVec 32 := 0x8000_000F#32
abbrev MTVEC_BASE_MASK   : BitVec 32 := ~~~3#32

/-- Live evaluation wrapper for `CsrTrap.zicsrDecode37Fn`. -/
@[expose] def zicsrDecode37Eval (addr : BitVec 12) : BitVec 37 :=
  (zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp addr

/-- Enumeration of the 9 M-mode CSRs implemented in `Kraken.RISCV.CsrFile 32`. -/
inductive TrackedCsr where
  | mstatus | mie | mtvec | mscratch | mepc | mcause | mtval | mim | mip
  deriving DecidableEq

def TrackedCsr.addr12 : TrackedCsr → BitVec 12
  | .mstatus  => 0x300#12 | .mie      => 0x304#12 | .mtvec    => 0x305#12
  | .mscratch => 0x340#12 | .mepc     => 0x341#12 | .mcause   => 0x342#12
  | .mtval    => 0x343#12 | .mim      => 0xbc0#12 | .mip      => 0xfc0#12

def TrackedCsr.csrId : TrackedCsr → CsrId
  | .mstatus  => .mstatus  | .mie    => .mie    | .mtvec  => .mtvec
  | .mscratch => .mscratch | .mepc   => .mepc   | .mcause => .mcause
  | .mtval    => .mtval    | .mim    => .mExtIrqMask | .mip => .mExtIrqPend

@[expose] def TrackedCsr.oh37 (c : TrackedCsr) : BitVec 37 := 1#37 <<< c.csrId.bitIdx
private def TrackedCsr.isWritable : TrackedCsr → Bool | .mip => false | _ => true

/-- Pack live `CsrTrap.MstatusStateRec` into its 32-bit architectural `mstatus` read image. -/
@[expose] def hwPackMstatus (ms : MstatusStateRec) : BitVec 32 :=
  let s : BitVec 32 := BitVec.cast (by decide)
    (0#12 ++ ms.mxr ++ ms.sum ++ ms.mprv ++ 0#8 ++
      ms.spp ++ 0#2 ++ ms.spie ++ 0#3 ++ ms.sie ++ 0#1)
  let m : BitVec 32 := BitVec.cast (by decide)
    (0#19 ++ asBv2 ms.mpp.toQ ++ 0#3 ++ ms.mpie ++ 0#3 ++ ms.mie ++ 0#3)
  s ||| m

@[expose] def hwPackMbits (v : BitVec 3) : BitVec 32 :=
  BitVec.cast (by decide)
    (0#20 ++ v.extractLsb' 2 1 ++ 0#3 ++ v.extractLsb' 1 1 ++ 0#3 ++ v.extractLsb' 0 1 ++ 0#3)

@[expose] def hwPackSbits (v : BitVec 3) : BitVec 32 :=
  BitVec.cast (by decide)
    (0#22 ++ v.extractLsb' 2 1 ++ 0#3 ++ v.extractLsb' 1 1 ++ 0#3 ++ v.extractLsb' 0 1 ++ 0#1)

@[expose] def hwPackMie (ic : IrqCsrsStateRec) : BitVec 32 :=
  hwPackSbits ic.sie ||| hwPackMbits ic.mie
@[expose] def hwPackMtvec (mt : TrapRegsRec) : BitVec 32 :=
  BitVec.cast (by decide) (mt.tvecBase ++ mt.tvecMode)
@[expose] def hwPackMtvecBase (mt : TrapRegsRec) : BitVec 32 :=
  BitVec.cast (by decide) (mt.tvecBase ++ 0#2)
@[expose] def hwPackMcause (mt : TrapRegsRec) : BitVec 32 :=
  BitVec.cast (by decide) (mt.causeIrq ++ 0#27 ++ mt.causeCode)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **WARL-Masked CSR Coupling (`csrsAgree32`):** Couples live `CsrTrap.CsrFile` (`590` FF) to
`Kraken.RISCV.CsrFile 32` across bare M-mode and all 9 implemented CSRs. -/
structure csrsAgree32 (hw : CsrTrap.CsrFile.interp) (kr : Kraken.RISCV.CsrFile 32) :
    Prop where
  privM        : (CsrFileRec.ofQ hw).privilege = Arch.VexRiscv.PrivMode.machine
  satpZero     : (CsrFileRec.ofQ hw).satp = { mode := 0#1, asid := 0#9, ppn := 0#22 }
  mstatusEq    : (kr.mstatus &&& MSTATUS_WARL_MASK) = hwPackMstatus (CsrFileRec.ofQ hw).mstatus
  mieEq        : (kr.mie     &&& MIE_WARL_MASK)     = hwPackMie (CsrFileRec.ofQ hw).irqCsrs
  mtvecBaseEq  : (kr.mtvec   &&& MTVEC_BASE_MASK)   = hwPackMtvecBase (CsrFileRec.ofQ hw).mTrap
  mtvecEq      : kr.mtvec                           = hwPackMtvec (CsrFileRec.ofQ hw).mTrap
  mscratchEq   : kr.mscratch                        = (CsrFileRec.ofQ hw).mTrap.scratch
  mepcEq       : kr.mepc                            = (CsrFileRec.ofQ hw).mTrap.epc
  mcauseEq     : (kr.mcause  &&& MCAUSE_WARL_MASK)  = hwPackMcause (CsrFileRec.ofQ hw).mTrap
  mtvalEq      : kr.mtval                           = (CsrFileRec.ofQ hw).mTrap.tval
  mimEq        : kr.mim                             = (CsrFileRec.ofQ hw).irqCsrs.mExtIrqMask
  mipEq        : kr.mip                             =
                   ((CsrFileRec.ofQ hw).irqCsrs.extIrqPending &&&
                    (CsrFileRec.ofQ hw).irqCsrs.mExtIrqMask)
  mstatusCanon : (kr.mstatus &&& ~~~MSTATUS_WARL_MASK) = 0#32
  mieCanon     : (kr.mie     &&& ~~~MIE_WARL_MASK)     = 0#32
  mcauseCanon  : (kr.mcause  &&& ~~~MCAUSE_WARL_MASK)  = 0#32

/-- Predicate ensuring a CSR write value respects hardware WARL invariants. Note: live
`CsrTrap.updateTrapRegs` stores all 32 bits of `mtvec` (`tvecBase := wdata[31:2]`,
`tvecMode := wdata[1:0]`), so `csr = 0x305#12` (incl. `0x6000_0000#32` and `0x6000_22ce#32`) is
unconditionally WARL-clean. -/
@[expose] def WarlWriteClean (csr : BitVec 12) (wdata : BitVec 32) : Prop :=
  (csr = 0x300#12 →
    (wdata &&& ~~~MSTATUS_WARL_MASK) = 0#32 ∧
    wdata.extractLsb' 11 2 ≠ Arch.VexRiscv.PrivMode.reserved2.toQ) ∧
  (csr = 0x304#12 → (wdata &&& ~~~MIE_WARL_MASK) = 0#32) ∧
  (csr = 0x342#12 → (wdata &&& ~~~MCAUSE_WARL_MASK) = 0#32)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Relaxed Interrupt-Free Invariant (`NoActiveIrq`):** Replaces M3's `mieZero` so Boot0
enabling `mstatus.mie = 1 ∧ mie[MEIE] = 1 ∧ mim[13] = 1` with quiet IRQs keeps `irqArb = 0`. -/
structure NoActiveIrq (st : CsrTrapState.interp) : Prop where
  privM          : (CsrFileRec.ofQ st.1).privilege = Arch.VexRiscv.PrivMode.machine
  pendingIrqZero : (CsrMicroRec.ofQ st.2.1).pendingIrq.valid = 0#1
  extIrqQuiet    :
    let ic := (CsrFileRec.ofQ st.1).irqCsrs; let ms := (CsrFileRec.ofQ st.1).mstatus
    (ic.extIrqPending &&& ic.mExtIrqMask) = 0#32 ∨ ms.mie = 0#1 ∨ ic.mie.extractLsb' 2 1 = 0#1
  mipMaskedZero  :
    let ic := (CsrFileRec.ofQ st.1).irqCsrs; let ms := (CsrFileRec.ofQ st.1).mstatus
    ms.mie = 0#1 ∨ (ic.mip &&& ic.mie) = 0#3
  mipSoftZero    : (CsrFileRec.ofQ st.1).irqCsrs.mip.extractLsb' 0 2 = 0#2
  sExtMaskZero   : (CsrFileRec.ofQ st.1).irqCsrs.sExtIrqMask = 0#32
  sipZero        : (CsrFileRec.ofQ st.1).irqCsrs.sip = 0#4

inductive ZicsrOpKind where | rw | rs | rc deriving DecidableEq

def ZicsrOpKind.eval : ZicsrOpKind → BitVec 32 → BitVec 32 → BitVec 32
  | .rw, _, src => src | .rs, old, src => old ||| src | .rc, old, src => old &&& ~~~src

def ZicsrOpKind.funct3Lo2 : ZicsrOpKind → BitVec 2
  | .rw => 1#2 | .rs => 2#2 | .rc => 3#2

def ZicsrOpKind.funct3 : ZicsrOpKind → Bool → BitVec 3
  | .rw, false => 1#3 | .rs, false => 2#3 | .rc, false => 3#3
  | .rw, true  => 5#3 | .rs, true  => 6#3 | .rc, true  => 7#3

def ZicsrOpKind.isWrite (k : ZicsrOpKind) (arg5 : BitVec 5) : Bool :=
  match k with | .rw => true | .rs | .rc => arg5 != 0#5

def zicsrClassify? : Operation → Option (ZicsrOpKind × Bool × Reg × BitVec 5 × BitVec 12)
  | .CSRRW  rd rs1 csr  => some (.rw, false, rd, rs1.toBitVec5, csr)
  | .CSRRS  rd rs1 csr  => some (.rs, false, rd, rs1.toBitVec5, csr)
  | .CSRRC  rd rs1 csr  => some (.rc, false, rd, rs1.toBitVec5, csr)
  | .CSRRWI rd uimm csr => some (.rw, true,  rd, BitVec.ofNat 5 uimm, csr)
  | .CSRRSI rd uimm csr => some (.rs, true,  rd, BitVec.ofNat 5 uimm, csr)
  | .CSRRCI rd uimm csr => some (.rc, true,  rd, BitVec.ofNat 5 uimm, csr)
  | _                   => none

private theorem TrackedCsr.addr12_eq :
    TrackedCsr.mstatus.addr12 = 0x300#12 ∧ TrackedCsr.mie.addr12 = 0x304#12 ∧
    TrackedCsr.mtvec.addr12 = 0x305#12 ∧ TrackedCsr.mscratch.addr12 = 0x340#12 ∧
    TrackedCsr.mepc.addr12 = 0x341#12 ∧ TrackedCsr.mcause.addr12 = 0x342#12 ∧
    TrackedCsr.mtval.addr12 = 0x343#12 ∧ TrackedCsr.mim.addr12 = 0xbc0#12 ∧
    TrackedCsr.mip.addr12 = 0xfc0#12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ZicsrOpKind.isWrite_eq (arg5 : BitVec 5) :
    ZicsrOpKind.rw.isWrite arg5 = true ∧
    ZicsrOpKind.rs.isWrite arg5 = (arg5 != 0#5) ∧
    ZicsrOpKind.rc.isWrite arg5 = (arg5 != 0#5) := ⟨rfl, rfl, rfl⟩

theorem zicsrClassify?_eq :
    (∀ rd rs1 csr, zicsrClassify? (.CSRRW rd rs1 csr) = some (.rw, false, rd, rs1.toBitVec5, csr)) ∧
    (∀ rd rs1 csr, zicsrClassify? (.CSRRS rd rs1 csr) = some (.rs, false, rd, rs1.toBitVec5, csr)) ∧
    (∀ rd rs1 csr, zicsrClassify? (.CSRRC rd rs1 csr) = some (.rc, false, rd, rs1.toBitVec5, csr)) ∧
    (∀ rd u csr, zicsrClassify? (.CSRRWI rd u csr) = some (.rw, true, rd, BitVec.ofNat 5 u, csr)) ∧
    (∀ rd u csr, zicsrClassify? (.CSRRSI rd u csr) = some (.rs, true, rd, BitVec.ofNat 5 u, csr)) ∧
    (∀ rd u csr, zicsrClassify? (.CSRRCI rd u csr) = some (.rc, true, rd, BitVec.ofNat 5 u, csr)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end

/-! ## 2. Private Fast BitVec, WARL Packing, & Live `CsrTrap` Projection Lemmas -/

private def ZicsrOpKind.bit1 : ZicsrOpKind → BitVec 1
  | .rw => 0#1 | .rs | .rc => 1#1

private theorem hwPriv_toQ_ofQ (x : BitVec 2) :
    asBv2 (Arch.VexRiscv.PrivMode.ofQ x).toQ = x :=
  (by decide : ∀ v : BitVec 2, asBv2 (Arch.VexRiscv.PrivMode.ofQ v).toQ = v) x
private theorem hwPriv_toQ_ofQ_q (x : Arch.VexRiscv.PrivMode.qtype.interp) :
    asBv2 (Arch.VexRiscv.PrivMode.ofQ x).toQ = asBv2 x := hwPriv_toQ_ofQ x
private theorem hwPriv_eq_3_of_ofQ {x : BitVec 2}
    (h : Arch.VexRiscv.PrivMode.ofQ x = Arch.VexRiscv.PrivMode.machine) : x = 3#2 := by
  have := congrArg (fun p => asBv2 p.toQ) h; rw [hwPriv_toQ_ofQ] at this; exact this
private theorem reg_bne_x0_of_ne {r : Reg} (h : r ≠ .x0) : (r != .x0) = true := by
  cases r <;> first | exact absurd rfl h | rfl
private theorem bv32_zero_or_all (x : BitVec 32) : 0#32 ||| x = x := BitVec.zero_or
private theorem bv32_or_zero_all (x : BitVec 32) : x ||| 0#32 = x := BitVec.or_zero
private theorem bv32_or_and_right (a b c : BitVec 32) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem bv32_eq_of_mask_zero {x y m : BitVec 32}
    (hMask : (x &&& m) = y) (hZero : (x &&& ~~~m) = 0#32) : x = y := by
  rw [← hMask]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hz := congrArg (fun v : BitVec 32 => v.getLsbD i) hZero
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hz ⊢
  cases hm : m.getLsbD i <;> simp [hm] at hz ⊢; exact hz

private theorem hwPackMstatus_s_bit (mxr sum mprv spp spie sie : BitVec 1) (j : Fin 32) :
    (BitVec.cast (by decide : 12 + 1 + 1 + 1 + 8 + 1 + 2 + 1 + 3 + 1 + 1 = 32)
      (0#12 ++ mxr ++ sum ++ mprv ++ 0#8 ++ spp ++ 0#2 ++ spie ++ 0#3 ++ sie ++ 0#1)).getLsbD j.val
      = if j.val = 1 then sie.getLsbD 0 else if j.val = 5 then spie.getLsbD 0
        else if j.val = 8 then spp.getLsbD 0 else if j.val = 17 then mprv.getLsbD 0
        else if j.val = 18 then sum.getLsbD 0 else if j.val = 19 then mxr.getLsbD 0 else false :=
  by revert mxr sum mprv spp spie sie j; decide

private theorem hwPackMstatus_m_bit (mpp : BitVec 2) (mpie mie : BitVec 1) (j : Fin 32) :
    (BitVec.cast (by decide : 19 + 2 + 3 + 1 + 3 + 1 + 3 = 32)
      (0#19 ++ mpp ++ 0#3 ++ mpie ++ 0#3 ++ mie ++ 0#3)).getLsbD j.val =
      if j.val = 3 then mie.getLsbD 0 else if j.val = 7 then mpie.getLsbD 0
      else if j.val = 11 then mpp.getLsbD 0 else if j.val = 12 then mpp.getLsbD 1 else false :=
  by revert mpp mpie mie j; decide

private theorem hwPackMstatus_bit (ms : MstatusStateRec) (i : Nat) (hi : i < 32) :
    (hwPackMstatus ms).getLsbD i =
      if i = 1 then ms.sie.getLsbD 0 else if i = 3 then ms.mie.getLsbD 0
      else if i = 5 then ms.spie.getLsbD 0 else if i = 7 then ms.mpie.getLsbD 0
      else if i = 8 then ms.spp.getLsbD 0 else if i = 11 then (asBv2 ms.mpp.toQ).getLsbD 0
      else if i = 12 then (asBv2 ms.mpp.toQ).getLsbD 1
      else if i = 17 then ms.mprv.getLsbD 0 else if i = 18 then ms.sum.getLsbD 0
      else if i = 19 then ms.mxr.getLsbD 0 else false := by
  unfold hwPackMstatus; rw [BitVec.getLsbD_or]
  rw [hwPackMstatus_s_bit _ _ _ _ _ _ ⟨i, hi⟩, hwPackMstatus_m_bit _ _ _ ⟨i, hi⟩]
  by_cases h1 : i = 1; · subst h1; simp
  by_cases h3 : i = 3; · subst h3; simp
  by_cases h5 : i = 5; · subst h5; simp
  by_cases h7 : i = 7; · subst h7; simp
  by_cases h8 : i = 8; · subst h8; simp
  by_cases h11 : i = 11; · subst h11; simp
  by_cases h12 : i = 12; · subst h12; simp
  by_cases h17 : i = 17; · subst h17; simp
  by_cases h18 : i = 18; · subst h18; simp
  by_cases h19 : i = 19; · subst h19; simp
  simp [h1, h3, h5, h7, h8, h11, h12, h17, h18, h19]

private theorem hwPackMstatus_and_mask (ms : MstatusStateRec) :
    (hwPackMstatus ms &&& MSTATUS_WARL_MASK) = hwPackMstatus ms ∧
    (hwPackMstatus ms &&& ~~~MSTATUS_WARL_MASK) = 0#32 := by
  have hS : ∀ mxr sum mprv spp spie sie : BitVec 1,
      let s : BitVec 32 := BitVec.cast (by decide)
        (0#12 ++ mxr ++ sum ++ mprv ++ 0#8 ++ spp ++ 0#2 ++ spie ++ 0#3 ++ sie ++ 0#1)
      (s &&& MSTATUS_WARL_MASK) = s ∧ (s &&& ~~~MSTATUS_WARL_MASK) = 0#32 := by decide
  have hM : ∀ (mpp : BitVec 2) (mpie mie : BitVec 1),
      let m : BitVec 32 := BitVec.cast (by decide)
        (0#19 ++ mpp ++ 0#3 ++ mpie ++ 0#3 ++ mie ++ 0#3)
      (m &&& MSTATUS_WARL_MASK) = m ∧ (m &&& ~~~MSTATUS_WARL_MASK) = 0#32 := by decide
  have hs := hS ms.mxr ms.sum ms.mprv ms.spp ms.spie ms.sie
  have hm := hM (asBv2 ms.mpp.toQ) ms.mpie ms.mie
  unfold hwPackMstatus; dsimp only at hs hm ⊢
  rw [bv32_or_and_right, bv32_or_and_right, hs.1, hm.1, hs.2, hm.2]; exact ⟨rfl, rfl⟩

private theorem hwPackMstatus_unpack (w : BitVec 32) :
    hwPackMstatus
      { mpp := Arch.VexRiscv.PrivMode.ofQ (w.extractLsb' 11 2), spp := w.extractLsb' 8 1
      , mie := w.extractLsb' 3 1, mpie := w.extractLsb' 7 1, sie := w.extractLsb' 1 1
      , spie := w.extractLsb' 5 1, mxr := w.extractLsb' 19 1, sum := w.extractLsb' 18 1
      , mprv := w.extractLsb' 17 1 } = (w &&& MSTATUS_WARL_MASK) := by
  have hMask : ∀ j : Fin 32, MSTATUS_WARL_MASK.getLsbD j.val =
      decide (j.val = 1 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 11 ∨
        j.val = 12 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hwPackMstatus_bit _ i hi, hwPriv_toQ_ofQ, BitVec.getLsbD_and, hMask ⟨i, hi⟩]
  by_cases h1 : i = 1; · subst h1; simp
  by_cases h3 : i = 3; · subst h3; simp
  by_cases h5 : i = 5; · subst h5; simp
  by_cases h7 : i = 7; · subst h7; simp
  by_cases h8 : i = 8; · subst h8; simp
  by_cases h11 : i = 11; · subst h11; simp
  by_cases h12 : i = 12; · subst h12; simp
  by_cases h17 : i = 17; · subst h17; simp
  by_cases h18 : i = 18; · subst h18; simp
  by_cases h19 : i = 19; · subst h19; simp
  simp [h1, h3, h5, h7, h8, h11, h12, h17, h18, h19]

private theorem hwPackMie_bit (sie mie : BitVec 3) (i : Nat) (hi : i < 32) :
    (hwPackSbits sie ||| hwPackMbits mie).getLsbD i =
      if i = 1 then sie.getLsbD 0 else if i = 3 then mie.getLsbD 0
      else if i = 5 then sie.getLsbD 1 else if i = 7 then mie.getLsbD 1
      else if i = 9 then sie.getLsbD 2 else if i = 11 then mie.getLsbD 2 else false :=
  (by decide : ∀ (s m : BitVec 3) (j : Fin 32),
      (hwPackSbits s ||| hwPackMbits m).getLsbD j.val =
      if j.val = 1 then s.getLsbD 0 else if j.val = 3 then m.getLsbD 0
      else if j.val = 5 then s.getLsbD 1 else if j.val = 7 then m.getLsbD 1
      else if j.val = 9 then s.getLsbD 2 else if j.val = 11 then m.getLsbD 2 else false)
    sie mie ⟨i, hi⟩

private theorem hwPackMie_unpack (w : BitVec 32) :
    hwPackSbits (BitVec.cast (by decide : 1 + (1 + 1) = 3)
      (w.extractLsb' 9 1 ++ (w.extractLsb' 5 1 ++ w.extractLsb' 1 1))) |||
    hwPackMbits (BitVec.cast (by decide : 1 + (1 + 1) = 3)
      (w.extractLsb' 11 1 ++ (w.extractLsb' 7 1 ++ w.extractLsb' 3 1))) =
      (w &&& MIE_WARL_MASK) := by
  have hM : ∀ j : Fin 32, MIE_WARL_MASK.getLsbD j.val =
      decide (j.val = 1 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 9 ∨ j.val = 11) := by decide
  have hP : ∀ b2 b1 b0 : BitVec 1,
      let v : BitVec 3 := BitVec.cast (by decide : 1 + (1 + 1) = 3) (b2 ++ (b1 ++ b0))
      v.getLsbD 0 = b0.getLsbD 0 ∧ v.getLsbD 1 = b1.getLsbD 0 ∧ v.getLsbD 2 = b2.getLsbD 0 := by
    decide
  have hS := hP (w.extractLsb' 9 1) (w.extractLsb' 5 1) (w.extractLsb' 1 1)
  have hB := hP (w.extractLsb' 11 1) (w.extractLsb' 7 1) (w.extractLsb' 3 1)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hwPackMie_bit _ _ i hi, BitVec.getLsbD_and, hM ⟨i, hi⟩]
  by_cases h1 : i = 1; · subst h1; simpa using hS.1
  by_cases h3 : i = 3; · subst h3; simpa using hB.1
  by_cases h5 : i = 5; · subst h5; simpa using hS.2.1
  by_cases h7 : i = 7; · subst h7; simpa using hB.2.1
  by_cases h9 : i = 9; · subst h9; simpa using hS.2.2
  by_cases h11 : i = 11; · subst h11; simpa using hB.2.2
  simp [h1, h3, h5, h7, h9, h11]

private theorem hwPackMtvec_unpack (w : BitVec 32) :
    BitVec.cast (by decide : 30 + 2 = 32) (w.extractLsb' 2 30 ++ w.extractLsb' 0 2) = w ∧
    BitVec.cast (by decide : 30 + 2 = 32) (w.extractLsb' 2 30 ++ 0#2) = (w &&& MTVEC_BASE_MASK) :=
  by
  have hM : ∀ j : Fin 32, MTVEC_BASE_MASK.getLsbD j.val = decide (2 ≤ j.val) := by decide
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h2 : i < 2; · simp [h2]
    · simp [h2, show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega]
  · simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_zero, BitVec.getLsbD_and, hM ⟨i, hi⟩]
    by_cases h2 : i < 2; · simp [h2, show ¬(2 ≤ i) by omega]
    · simp [h2, show 2 ≤ i by omega, show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega]

private theorem hwPackMcause_bit (irq : BitVec 1) (code : BitVec 4) (i : Nat) (hi : i < 32) :
    (BitVec.cast (by decide : 1 + 27 + 4 = 32) ((irq ++ 0#27) ++ code)).getLsbD i =
      if i < 4 then code.getLsbD i else if i = 31 then irq.getLsbD 0 else false :=
  (by decide : ∀ (q : BitVec 1) (c : BitVec 4) (j : Fin 32),
      (BitVec.cast (by decide : 1 + 27 + 4 = 32) ((q ++ 0#27) ++ c)).getLsbD j.val =
      if j.val < 4 then c.getLsbD j.val else if j.val = 31 then q.getLsbD 0 else false)
    irq code ⟨i, hi⟩

private theorem hwPackMcause_unpack (w : BitVec 32) :
    BitVec.cast (by decide : 1 + 27 + 4 = 32)
      ((w.extractLsb' 31 1 ++ 0#27) ++ w.extractLsb' 0 4) = (w &&& MCAUSE_WARL_MASK) := by
  have hM : ∀ j : Fin 32, MCAUSE_WARL_MASK.getLsbD j.val =
      decide (j.val < 4 ∨ j.val = 31) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hwPackMcause_bit _ _ i hi, BitVec.getLsbD_and, hM ⟨i, hi⟩]
  by_cases h4 : i < 4; · simp [h4]
  · by_cases h31 : i = 31; · subst h31; simp
    · simp [h4, h31]

private theorem qPackSstatus_eq (ms : MstatusState.interp) :
    (packSstatus (var := QType.interp) (fn := QType.interpFn) (.var ms)).interp =
      BitVec.cast (by decide : 12 + 1 + 1 + 1 + 8 + 1 + 2 + 1 + 3 + 1 + 1 = 32)
        (0#12 ++ ms.2.2.2.2.2.2.1 ++ ms.2.2.2.2.2.2.2.1 ++ ms.2.2.2.2.2.2.2.2.1 ++ 0#8 ++
         ms.2.1 ++ 0#2 ++ ms.2.2.2.2.2.1 ++ 0#3 ++ ms.2.2.2.2.1 ++ 0#1) := by
  have h : ∀ spp sie spie mxr sum mprv : BitVec 1,
      (packSstatus (var := QType.interp) (fn := QType.interpFn)
        (.var (0#2, spp, 0#1, 0#1, sie, spie, mxr, sum, mprv, ()))).interp =
      BitVec.cast (by decide : 12 + 1 + 1 + 1 + 8 + 1 + 2 + 1 + 3 + 1 + 1 = 32)
        (0#12 ++ mxr ++ sum ++ mprv ++ 0#8 ++ spp ++ 0#2 ++ spie ++ 0#3 ++ sie ++ 0#1) := by decide
  rcases ms with ⟨mpp, spp, mie, mpie, sie, spie, mxr, sum, mprv, ⟨⟩⟩
  exact h spp sie spie mxr sum mprv

private theorem qPackMstatusEx_eq (ms : MstatusState.interp) :
    (packMstatusEx (var := QType.interp) (fn := QType.interpFn) (.var ms)).interp =
      BitVec.cast (by decide : 19 + 2 + 3 + 1 + 3 + 1 + 3 = 32)
        (0#19 ++ asBv2 ms.1 ++ 0#3 ++ ms.2.2.2.1 ++ 0#3 ++ ms.2.2.1 ++ 0#3) := by
  have h : ∀ (mpp : BitVec 2) (mie mpie : BitVec 1),
      (packMstatusEx (var := QType.interp) (fn := QType.interpFn)
        (.var (mpp, 0#1, mie, mpie, 0#1, 0#1, 0#1, 0#1, 0#1, ()))).interp =
      BitVec.cast (by decide : 19 + 2 + 3 + 1 + 3 + 1 + 3 = 32)
        (0#19 ++ mpp ++ 0#3 ++ mpie ++ 0#3 ++ mie ++ 0#3) := by decide
  rcases ms with ⟨mpp, spp, mie, mpie, sie, spie, mxr, sum, mprv, ⟨⟩⟩; exact h mpp mie mpie

private theorem qPackSbits_eq : ∀ v : BitVec 3,
    (packSbits (var := QType.interp) (fn := QType.interpFn) (.var v)).interp = hwPackSbits v := by
  decide
private theorem qPackMbits_eq : ∀ v : BitVec 3,
    (packMbits (var := QType.interp) (fn := QType.interpFn) (.var v)).interp = hwPackMbits v := by
  decide
private theorem qPackCause_eq : ∀ (irq : BitVec 1) (code : BitVec 4),
    BitVec.cast (by decide : 1 + (27 + 4) = 32) (irq ++ (0#27 ++ code)) =
      BitVec.cast (by decide : 1 + 27 + 4 = 32) ((irq ++ 0#27) ++ code) := by decide

private theorem bv32_repack_bit9 (w : BitVec 32) :
    BitVec.cast (by decide : 22 + (1 + 9) = 32)
      (w.extractLsb' 10 22 ++ (w.extractLsb' 9 1 ++ w.extractLsb' 0 9)) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h9 : i < 9; · simp [h9, show i < 10 by omega]
  · by_cases h10 : i = 9; · subst h10; simp
    · simp [show ¬(i < 10) by omega, show i - 10 < 22 by omega, show 10 + (i - 10) = i by omega]

private theorem zicsrDecode37_eq_oh (c : TrackedCsr) : zicsrDecode37Eval c.addr12 = c.oh37 := by
  cases c <;> decide

private theorem tracked_oh_bits (c : TrackedCsr) :
    let oh := c.oh37
    oh.extractLsb' 0 1  = 0#1 ∧ oh.extractLsb' 1 1  = 0#1 ∧ oh.extractLsb' 7 1  = 0#1 ∧
    oh.extractLsb' 8 1  = 0#1 ∧ oh.extractLsb' 9 1  = BitVec.ofBool (c == .mstatus) ∧
    oh.extractLsb' 13 1 = BitVec.ofBool (c == .mie) ∧
    oh.extractLsb' 14 1 = BitVec.ofBool (c == .mtvec) ∧
    oh.extractLsb' 15 1 = BitVec.ofBool (c == .mscratch) ∧
    oh.extractLsb' 16 1 = BitVec.ofBool (c == .mepc) ∧
    oh.extractLsb' 17 1 = BitVec.ofBool (c == .mcause) ∧
    oh.extractLsb' 18 1 = BitVec.ofBool (c == .mtval) ∧
    oh.extractLsb' 19 1 = 0#1 ∧ oh.extractLsb' 20 1 = 0#1 ∧
    oh.extractLsb' 25 1 = BitVec.ofBool (c == .mim) := by cases c <;> decide

private theorem tracked_oh_read_bits (c : TrackedCsr) :
    let oh := c.oh37
    (oh.extractLsb' 0 1 ||| oh.extractLsb' 9 1) = BitVec.ofBool (c == .mstatus) ∧
    (oh.extractLsb' 1 1 ||| oh.extractLsb' 13 1) = BitVec.ofBool (c == .mie) ∧
    (oh.extractLsb' 7 1 ||| oh.extractLsb' 19 1) = 0#1 ∧
    oh.extractLsb' 2 1 = 0#1 ∧ oh.extractLsb' 3 1 = 0#1 ∧ oh.extractLsb' 4 1 = 0#1 ∧
    oh.extractLsb' 5 1 = 0#1 ∧ oh.extractLsb' 6 1 = 0#1 ∧ oh.extractLsb' 10 1 = 0#1 ∧
    oh.extractLsb' 11 1 = 0#1 ∧ oh.extractLsb' 12 1 = 0#1 ∧ oh.extractLsb' 20 1 = 0#1 ∧
    (oh.extractLsb' 21 1 ||| oh.extractLsb' 26 1) = 0#1 ∧
    (oh.extractLsb' 23 1 ||| oh.extractLsb' 28 1) = 0#1 ∧
    (oh.extractLsb' 22 1 ||| oh.extractLsb' 27 1) = 0#1 ∧
    (oh.extractLsb' 24 1 ||| oh.extractLsb' 29 1) = 0#1 ∧
    oh.extractLsb' 30 1 = 0#1 ∧ oh.extractLsb' 31 1 = 0#1 ∧ oh.extractLsb' 32 1 = 0#1 ∧
    oh.extractLsb' 33 1 = 0#1 ∧ oh.extractLsb' 34 1 = 0#1 ∧
    oh.extractLsb' 36 1 = BitVec.ofBool (c == .mip) := by cases c <;> decide

private theorem csrReadWord_direct_eq (inp : CsrTrapEarlyIn.interp) :
    (CsrTrapEarlyOutRec.ofQ (csrTrapEarlyMod.eval inp)).csrReadWord =
      (csrReadWordBody (var := QType.interp) (fn := QType.interpFn)
        (inp.1.1, inp.1.2.1.2.2.2.1, ())).interp := rfl

set_option maxRecDepth 4096 in
private theorem csrReadWord_eval_eq (f : CsrTrap.CsrFile.interp) (oh : BitVec 37) :
    (csrReadWordBody (var := QType.interp) (fn := QType.interpFn) (f, oh, ())).interp =
      let g (b : BitVec 1) (v : BitVec 32) : BitVec 32 := if (b != 0#1) = true then v else 0#32
      let ms := f.2.1; let ic := f.2.2.2.2.2.2.1; let mt := f.2.2.2.2.1; let st := f.2.2.2.2.2.1
      let sipEff : BitVec 3 := BitVec.cast (by decide)
        ((ic.2.2.2.2.2.2.2.1.extractLsb' 2 1 ||| ic.2.2.2.2.2.2.2.1.extractLsb' 3 1) ++
          ic.2.2.2.2.2.2.2.1.extractLsb' 0 2)
      let cIds : BitVec 32 := BitVec.cast (by decide : 6 + (1 + (12 + (1 + (10 + (1 + 1))))) = 32)
        (0#6 ++ (oh.extractLsb' 30 1 ++ (0#12 ++ (oh.extractLsb' 30 1 ++ (0#10 ++
         ((oh.extractLsb' 33 1 ||| oh.extractLsb' 34 1) ++
          (oh.extractLsb' 32 1 ||| oh.extractLsb' 34 1)))))))
      g (oh.extractLsb' 0 1 ||| oh.extractLsb' 9 1)
        ((packSstatus (var := QType.interp) (fn := QType.interpFn) (.var ms)).interp) |||
      (g (oh.extractLsb' 9 1)
        ((packMstatusEx (var := QType.interp) (fn := QType.interpFn) (.var ms)).interp) |||
      (g (oh.extractLsb' 1 1 ||| oh.extractLsb' 13 1)
        ((packSbits (var := QType.interp) (fn := QType.interpFn)
          (.var ic.2.2.2.2.2.2.1)).interp) |||
      (g (oh.extractLsb' 13 1)
        ((packMbits (var := QType.interp) (fn := QType.interpFn)
          (.var ic.2.2.2.2.1)).interp) |||
      (g (oh.extractLsb' 7 1 ||| oh.extractLsb' 19 1)
        ((packSbits (var := QType.interp) (fn := QType.interpFn) (.var sipEff)).interp) |||
      (g (oh.extractLsb' 19 1)
        ((packMbits (var := QType.interp) (fn := QType.interpFn)
          (.var ic.2.2.2.2.2.1)).interp) |||
      (g (oh.extractLsb' 2 1) (BitVec.cast (by decide) (st.1 ++ st.2.1)) |||
      (g (oh.extractLsb' 3 1) st.2.2.2.2.2.2.1 |||
      (g (oh.extractLsb' 4 1) st.2.2.1 |||
      (g (oh.extractLsb' 5 1)
        (BitVec.cast (by decide : 1 + (27 + 4) = 32) (st.2.2.2.1 ++ (0#27 ++ st.2.2.2.2.1))) |||
      (g (oh.extractLsb' 6 1) st.2.2.2.2.2.1 |||
      (g (oh.extractLsb' 8 1)
        ((packSatp (var := QType.interp) (fn := QType.interpFn) (.var f.2.2.1)).interp) |||
      (g (oh.extractLsb' 10 1)
        ((packMisa (var := QType.interp) (fn := QType.interpFn)
          (.var f.2.2.2.2.2.2.2.1)).interp) |||
      (g (oh.extractLsb' 11 1)
        ((packMedeleg (var := QType.interp) (fn := QType.interpFn) (.var f.2.2.2.1)).interp) |||
      (g (oh.extractLsb' 12 1)
        ((packSbits (var := QType.interp) (fn := QType.interpFn) (.var ic.2.2.2.1)).interp) |||
      (g (oh.extractLsb' 14 1) (BitVec.cast (by decide) (mt.1 ++ mt.2.1)) |||
      (g (oh.extractLsb' 15 1) mt.2.2.2.2.2.2.1 |||
      (g (oh.extractLsb' 16 1) mt.2.2.1 |||
      (g (oh.extractLsb' 17 1)
        (BitVec.cast (by decide : 1 + (27 + 4) = 32) (mt.2.2.2.1 ++ (0#27 ++ mt.2.2.2.2.1))) |||
      (g (oh.extractLsb' 18 1) mt.2.2.2.2.2.1 |||
      (g (oh.extractLsb' 20 1) ic.2.2.1 |||
      (g (oh.extractLsb' 25 1) ic.2.1 |||
      (g (oh.extractLsb' 31 1) (ic.1 &&& ic.2.2.1) |||
      (g (oh.extractLsb' 36 1) (ic.1 &&& ic.2.1) |||
      (g (oh.extractLsb' 21 1 ||| oh.extractLsb' 26 1) (f.2.2.2.2.2.2.2.2.1.extractLsb' 0 32) |||
      (g (oh.extractLsb' 23 1 ||| oh.extractLsb' 28 1) (f.2.2.2.2.2.2.2.2.1.extractLsb' 32 32) |||
      (g (oh.extractLsb' 22 1 ||| oh.extractLsb' 27 1) (f.2.2.2.2.2.2.2.2.2.1.extractLsb' 0 32) |||
      (g (oh.extractLsb' 24 1 ||| oh.extractLsb' 29 1) (f.2.2.2.2.2.2.2.2.2.1.extractLsb' 32 32) |||
      cIds))))))))))))))))))))))))))) := rfl

private theorem csrRmw_eval_eq (oh : BitVec 37) (sipBit : BitVec 1) (oldVal src1 : BitVec 32)
    (f3Lo2 : BitVec 2) :
    (CsrRmwOutRec.ofQ (csrRmwMod.eval (oh, sipBit, oldVal, src1, f3Lo2, ()))).csrWdata =
      (let rtw9 := if ((oh.extractLsb' 7 1 ||| oh.extractLsb' 19 1) != 0#1) = true
                   then sipBit else oldVal.extractLsb' 9 1
       let rtw := BitVec.cast (by decide : 22 + (1 + 9) = 32)
         (oldVal.extractLsb' 10 22 ++ (rtw9 ++ oldVal.extractLsb' 0 9))
       if (f3Lo2.extractLsb' 1 1 != 0#1) = true then
         if (f3Lo2.extractLsb' 0 1 != 0#1) = true then rtw &&& ~~~src1 else rtw ||| src1
       else src1) := rfl

private theorem csrReadWord_tracked_eq (f : CsrTrap.CsrFile.interp) (c : TrackedCsr) :
    (csrReadWordBody (var := QType.interp) (fn := QType.interpFn) (f, c.oh37, ())).interp =
      match c with
      | .mstatus  => hwPackMstatus (CsrFileRec.ofQ f).mstatus
      | .mie      => hwPackMie (CsrFileRec.ofQ f).irqCsrs
      | .mtvec    => hwPackMtvec (CsrFileRec.ofQ f).mTrap
      | .mscratch => (CsrFileRec.ofQ f).mTrap.scratch
      | .mepc     => (CsrFileRec.ofQ f).mTrap.epc
      | .mcause   => hwPackMcause (CsrFileRec.ofQ f).mTrap
      | .mtval    => (CsrFileRec.ofQ f).mTrap.tval
      | .mim      => (CsrFileRec.ofQ f).irqCsrs.mExtIrqMask
      | .mip      => (CsrFileRec.ofQ f).irqCsrs.extIrqPending &&&
                       (CsrFileRec.ofQ f).irqCsrs.mExtIrqMask := by
  rw [csrReadWord_eval_eq f c.oh37]
  have hB := tracked_oh_bits c; have hO := tracked_oh_read_bits c
  dsimp only at hB hO ⊢
  rw [hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1,
      hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1,
      hB.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hC0 : BitVec.cast (by decide : 6 + (1 + (12 + (1 + (10 + (1 + 1))))) = 32)
      (0#6 ++ (0#1 ++ (0#12 ++ (0#1 ++ (0#10 ++ ((0#1 ||| 0#1) ++ (0#1 ||| 0#1))))))) = 0#32 := by
    decide
  rw [hC0]
  cases c
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_or_zero_all, qPackSstatus_eq, qPackMstatusEx_eq,
      CsrFileRec.ofQ, MstatusStateRec.ofQ, hwPackMstatus, hwPriv_toQ_ofQ_q]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, qPackSbits_eq, qPackMbits_eq,
      CsrFileRec.ofQ, IrqCsrsStateRec.ofQ, hwPackMie]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, CsrFileRec.ofQ, TrapRegsRec.ofQ, hwPackMtvec]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, CsrFileRec.ofQ, TrapRegsRec.ofQ]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, CsrFileRec.ofQ, TrapRegsRec.ofQ]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, qPackCause_eq,
      CsrFileRec.ofQ, TrapRegsRec.ofQ, hwPackMcause]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, CsrFileRec.ofQ, TrapRegsRec.ofQ]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, CsrFileRec.ofQ, IrqCsrsStateRec.ofQ]
  · simp only [BEq.beq, reduceCtorEq, decide_true, decide_false, bv1_ofBool_true,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv32_zero_or_all, bv32_or_zero_all, CsrFileRec.ofQ, IrqCsrsStateRec.ofQ]

/-! ## 3. Public `TrackedCsr` Soundness & Live `CsrTrap` Read / RMW / IrqArb Lemmas -/

public section

/-- Every CSR accepted by `Kraken.RISCV.csrImplemented` corresponds to a unique `TrackedCsr`. -/
private theorem csrImplemented_iff_tracked (a : BitVec 12) :
    csrImplemented a = true ↔ ∃ c : TrackedCsr, c.addr12 = a := by
  constructor
  · intro h; unfold csrImplemented at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact ⟨.mstatus, rfl⟩
    · exact ⟨.mie, rfl⟩
    · exact ⟨.mtvec, rfl⟩
    · exact ⟨.mscratch, rfl⟩
    · exact ⟨.mepc, rfl⟩
    · exact ⟨.mcause, rfl⟩
    · exact ⟨.mtval, rfl⟩
    · exact ⟨.mim, rfl⟩
    · exact ⟨.mip, rfl⟩
  · rintro ⟨c, rfl⟩; cases c <;> decide

/-- Under `csrsAgree32`, `Kraken.RISCV.CsrFile.read` equals the exact hardware word on all 9 CSRs.
-/
private theorem csrsAgree32_read_exact {hw : CsrTrap.CsrFile.interp} {kr : Kraken.RISCV.CsrFile 32}
    (h : csrsAgree32 hw kr) (c : TrackedCsr) :
    kr.read c.addr12 =
      match c with
      | .mstatus  => hwPackMstatus (CsrFileRec.ofQ hw).mstatus
      | .mie      => hwPackMie (CsrFileRec.ofQ hw).irqCsrs
      | .mtvec    => hwPackMtvec (CsrFileRec.ofQ hw).mTrap
      | .mscratch => (CsrFileRec.ofQ hw).mTrap.scratch
      | .mepc     => (CsrFileRec.ofQ hw).mTrap.epc
      | .mcause   => hwPackMcause (CsrFileRec.ofQ hw).mTrap
      | .mtval    => (CsrFileRec.ofQ hw).mTrap.tval
      | .mim      => (CsrFileRec.ofQ hw).irqCsrs.mExtIrqMask
      | .mip      => (CsrFileRec.ofQ hw).irqCsrs.extIrqPending &&&
                       (CsrFileRec.ofQ hw).irqCsrs.mExtIrqMask := by
  cases c
  · exact bv32_eq_of_mask_zero h.mstatusEq h.mstatusCanon
  · exact bv32_eq_of_mask_zero h.mieEq h.mieCanon
  · exact h.mtvecEq
  · exact h.mscratchEq
  · exact h.mepcEq
  · exact bv32_eq_of_mask_zero h.mcauseEq h.mcauseCanon
  · exact h.mtvalEq
  · exact h.mimEq
  · exact h.mipEq

/-- **Live `csrTrapEarlyMod` Read-Mux Agreement (`csrTrapEarly_readWord_eq_kraken`):** -/
theorem csrTrapEarly_readWord_eq_kraken (inp : CsrTrapEarlyIn.interp)
    (kr : Kraken.RISCV.CsrFile 32) (c : TrackedCsr)
    (hAgree : csrsAgree32 inp.1.1 kr) (hOh : (CsrMicroRec.ofQ inp.1.2.1).csrDecOh = c.oh37) :
    (CsrTrapEarlyOutRec.ofQ (csrTrapEarlyMod.eval inp)).csrReadWord = kr.read c.addr12 := by
  rw [csrReadWord_direct_eq, csrsAgree32_read_exact hAgree c]
  have hOh' : inp.1.2.1.2.2.2.1 = c.oh37 := hOh
  rw [hOh']; exact csrReadWord_tracked_eq inp.1.1 c

/-- **Live `csrRmwMod` Agreement (`csrRmw_tracked_eq`):** -/
theorem csrRmw_tracked_eq (c : TrackedCsr) (sipBit : BitVec 1) (oldVal src1 : BitVec 32)
    (kind : ZicsrOpKind) :
    (CsrRmwOutRec.ofQ (csrRmwMod.eval (c.oh37, sipBit, oldVal, src1, kind.funct3Lo2, ()))).csrWdata
      = kind.eval oldVal src1 := by
  rw [csrRmw_eval_eq]; have hB := tracked_oh_bits c
  rw [hB.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [bv1_zero_or, bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte, bv32_repack_bit9]
  cases kind <;> rfl

/-- **Live `irqArbBody` Quiescence under `NoActiveIrq`:** -/
theorem irqArb_zero_of_noActiveIrq (st : CsrTrapState.interp) (godmode : BitVec 1)
    (hNoIrq : NoActiveIrq st) :
    let cf := CsrFileRec.ofQ st.1
    let effPriv : BitVec 2 := if godmode != 0#1 then 3#2 else asBv2 cf.privilege.toQ
    let arbIn : IrqArbIn.interp :=
      (effPriv, cf.mstatus.mie, cf.mstatus.sie, cf.irqCsrs.mideleg, cf.irqCsrs.mie,
       cf.irqCsrs.mip, cf.irqCsrs.sie, cf.irqCsrs.sip, ())
    (PendingIrqStateRec.ofQ
      ((irqArbBody (var := QType.interp) (fn := QType.interpFn) arbIn).interp)).valid = 0#1 := by
  have hPriv : (CsrFileRec.ofQ st.1).privilege = Arch.VexRiscv.PrivMode.machine := hNoIrq.privM
  have hEff :
      (if godmode != 0#1 then (3#2 : BitVec 2) else asBv2 (CsrFileRec.ofQ st.1).privilege.toQ) =
      3#2 := by rw [hPriv]; cases godmode != 0#1 <;> rfl
  have hSip0 : (CsrFileRec.ofQ st.1).irqCsrs.sip = 0#4 := hNoIrq.sipZero
  have hMipZ := hNoIrq.mipMaskedZero
  dsimp only; rw [hEff, hSip0]
  change ((BitVec.ofBool (BitVec.ofBool ((3#2 : BitVec 2) == 3#2) == 0#1) |||
      (CsrFileRec.ofQ st.1).mstatus.mie) &&&
      (BitVec.ofBool (BitVec.ofBool (((CsrFileRec.ofQ st.1).irqCsrs.mip &&&
          (CsrFileRec.ofQ st.1).irqCsrs.mie) == 0#3) == 0#1) |||
       BitVec.ofBool (BitVec.ofBool ((BitVec.cast (by decide : 1 + 2 = 3)
         (((0#4 : BitVec 4).extractLsb' 2 1 ||| (0#4 : BitVec 4).extractLsb' 3 1) ++
          (0#4 : BitVec 4).extractLsb' 0 2) &&&
          (CsrFileRec.ofQ st.1).irqCsrs.sie &&& ~~~(CsrFileRec.ofQ st.1).irqCsrs.mideleg) == 0#3)
         == 0#1)) |||
      ((BitVec.ofBool ((3#2 : BitVec 2) == 0#2) |||
        (BitVec.ofBool ((3#2 : BitVec 2) == 1#2) &&& (CsrFileRec.ofQ st.1).mstatus.sie)) &&&
       BitVec.ofBool (BitVec.ofBool ((BitVec.cast (by decide : 1 + 2 = 3)
         (((0#4 : BitVec 4).extractLsb' 2 1 ||| (0#4 : BitVec 4).extractLsb' 3 1) ++
          (0#4 : BitVec 4).extractLsb' 0 2) &&&
          (CsrFileRec.ofQ st.1).irqCsrs.sie &&& (CsrFileRec.ofQ st.1).irqCsrs.mideleg) == 0#3)
         == 0#1))) = 0#1
  have hZero3 : BitVec.cast (by decide : 1 + 2 = 3)
      (((0#4 : BitVec 4).extractLsb' 2 1 ||| (0#4 : BitVec 4).extractLsb' 3 1) ++
        (0#4 : BitVec 4).extractLsb' 0 2) = 0#3 := by decide
  rw [hZero3]
  simp only [BitVec.zero_and, show (0#3 == 0#3) = true by decide,
    show (3#2 == 3#2) = true by decide, show (3#2 == 0#2) = false by decide,
    show (3#2 == 1#2) = false by decide, show (1#1 == 0#1) = false by decide,
    bv1_ofBool_true, bv1_ofBool_false, bv1_zero_or, bv1_or_zero]
  rcases hMipZ with hMie0 | hAnd0
  · rw [hMie0]; exact bv1_zero_and _
  · rw [hAnd0]; simp only [show (0#3 == 0#3) = true by decide, bv1_ofBool_true,
      show (1#1 == 0#1) = false by decide, bv1_ofBool_false, bv1_and_zero]

/-- **Boot0 Non-Vacuity of `NoActiveIrq`:** Holds even when `mstatus.mie = 1`, `mie[MEIE] = 1`,
and `mim[13] = 1` (with quiet external IRQs). -/
private theorem noActiveIrq_boot0_enabled (st : CsrTrapState.interp)
    (hPriv : (CsrFileRec.ofQ st.1).privilege = Arch.VexRiscv.PrivMode.machine)
    (hPend0 : (CsrMicroRec.ofQ st.2.1).pendingIrq.valid = 0#1)
    (hExt0 : (CsrFileRec.ofQ st.1).irqCsrs.extIrqPending = 0#32)
    (hMip0 : (CsrFileRec.ofQ st.1).irqCsrs.mip = 0#3)
    (hSMask0 : (CsrFileRec.ofQ st.1).irqCsrs.sExtIrqMask = 0#32)
    (hSip0 : (CsrFileRec.ofQ st.1).irqCsrs.sip = 0#4) : NoActiveIrq st where
  privM := hPriv; pendingIrqZero := hPend0
  extIrqQuiet := Or.inl (by show (_ &&& _) = 0#32; rw [hExt0]; exact BitVec.zero_and)
  mipMaskedZero := Or.inr (by show (_ &&& _) = 0#3; rw [hMip0]; exact BitVec.zero_and)
  mipSoftZero := by rw [hMip0]; rfl
  sExtMaskZero := hSMask0; sipZero := hSip0

end

/-! ## 4. Unified Live `csrTrapNextMod` Update Theorem (All 9 Tracked CSRs) -/

private theorem kr_write_tracked_fields (kr : Kraken.RISCV.CsrFile 32) (c : TrackedCsr)
    (doWr : Bool) (w : BitVec 32) :
    let kr' := if doWr then kr.write c.addr12 w else kr
    kr'.mstatus  = (if doWr && (c == .mstatus)  then w else kr.mstatus) ∧
    kr'.mie      = (if doWr && (c == .mie)      then w else kr.mie) ∧
    kr'.mtvec    = (if doWr && (c == .mtvec)    then w else kr.mtvec) ∧
    kr'.mscratch = (if doWr && (c == .mscratch) then w else kr.mscratch) ∧
    kr'.mepc     = (if doWr && (c == .mepc)     then w else kr.mepc) ∧
    kr'.mcause   = (if doWr && (c == .mcause)   then w else kr.mcause) ∧
    kr'.mtval    = (if doWr && (c == .mtval)    then w else kr.mtval) ∧
    kr'.mim      = (if doWr && (c == .mim)      then w else kr.mim) ∧
    kr'.mip      = kr.mip := by
  cases doWr; · simp
  · cases c <;> (dsimp only [TrackedCsr.addr12]; simp [Kraken.RISCV.CsrFile.write])

private theorem bv1_and_ofBool_ne0 (a b : Bool) :
    ((BitVec.ofBool a &&& BitVec.ofBool b) != 0#1) = (a && b) := by
  cases a <;> cases b <;> decide

private theorem csrTrapNext_irq_proj (arg : CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let oh := arg.2.1.2.1.2.2.2.1; let ic := cf.2.2.2.2.2.2.1
    let wr := csrWrFireOf arg; let wdata := arg.2.2.2.1.1; let r := arg.1
    let w159 := BitVec.cast (by decide : 1 + (1 + 1) = 3)
      (wdata.extractLsb' 9 1 ++ (wdata.extractLsb' 5 1 ++ wdata.extractLsb' 1 1))
    let w37b := BitVec.cast (by decide : 1 + (1 + 1) = 3)
      (wdata.extractLsb' 11 1 ++ (wdata.extractLsb' 7 1 ++ wdata.extractLsb' 3 1))
    let ic' := (CsrFileRec.ofQ (csrTrapNextMod.eval arg).1).irqCsrs
    ic'.extIrqPending = (arg.2.2.2.2.2.1 &&& cpuIrqPinMask) ∧
    ic'.mExtIrqMask = (if (r != 0#1) = true then 0#32
      else if ((wr &&& oh.extractLsb' 25 1) != 0#1) = true then wdata else ic.2.1) ∧
    ic'.sExtIrqMask = (if (r != 0#1) = true then 0#32
      else if ((wr &&& oh.extractLsb' 20 1) != 0#1) = true then wdata else ic.2.2.1) ∧
    ic'.mie = (if (r != 0#1) = true then 0#3
      else if ((wr &&& oh.extractLsb' 13 1) != 0#1) = true then w37b else ic.2.2.2.2.1) ∧
    ic'.mip = BitVec.cast (by decide : 1 + (1 + 1) = 3)
      (BitVec.ofBool (BitVec.ofBool ((ic.1 &&& ic.2.1) == 0#32) == 0#1) ++
       (0#1 ++ ((wr &&& oh.extractLsb' 19 1) &&& wdata.extractLsb' 3 1))) ∧
    ic'.sie = (if (r != 0#1) = true then 0#3
      else if ((wr &&& (oh.extractLsb' 13 1 ||| oh.extractLsb' 1 1)) != 0#1) = true then w159
      else ic.2.2.2.2.2.2.1) ∧
    ic'.sip = BitVec.cast (by decide : 1 + 3 = 4)
      (BitVec.ofBool (BitVec.ofBool ((ic.1 &&& ic.2.2.1) == 0#32) == 0#1) ++
       (if (r != 0#1) = true then 0#3
        else if ((wr &&& (oh.extractLsb' 19 1 ||| oh.extractLsb' 7 1)) != 0#1) = true then w159
        else ic.2.2.2.2.2.2.2.1.extractLsb' 0 3)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csrTrapNext_priv_eq (arg : CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let ms := cf.2.1; let wt := arg.2.2.1.2.2.2.2.2.2.2.1
    (csrTrapNextMod.eval arg).1.1 =
      if (arg.1 != 0#1) = true then 3#2
      else if (wt.2.2.2.2.2.2.1 != 0#1) = true then ms.1
      else if (wt.2.2.2.2.2.2.2.1 != 0#1) = true then
        BitVec.cast (by decide : 1 + 1 = 2) (0#1 ++ ms.2.1)
      else if (wt.2.2.2.1 != 0#1) = true then 3#2
      else if (wt.2.2.2.2.1 != 0#1) = true then 1#2 else cf.1 := rfl

private theorem csrTrapNext_satp_eq (arg : CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let oh := arg.2.1.2.1.2.2.2.1
    let wrSatp := csrWrFireOf arg &&& oh.extractLsb' 8 1; let wdata := arg.2.2.2.1.1
    (csrTrapNextMod.eval arg).1.2.2.1 =
      (if (arg.1 != 0#1) = true then 0#1 else if (wrSatp != 0#1) = true then
        wdata.extractLsb' 31 1 else cf.2.2.1.1,
       if (arg.1 != 0#1) = true then 0#9 else if (wrSatp != 0#1) = true then
        wdata.extractLsb' 22 9 else cf.2.2.1.2.1,
       if (arg.1 != 0#1) = true then 0#22 else if (wrSatp != 0#1) = true then
        wdata.extractLsb' 0 22 else cf.2.2.1.2.2.1, ()) := rfl

private theorem csrTrapNext_mstatus_eq (arg : CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let ms := cf.2.1; let oh := arg.2.1.2.1.2.2.2.1
    let effP := arg.2.2.1.1; let wt := arg.2.2.1.2.2.2.2.2.2.2.1
    let mTrapE := wt.2.2.2.1; let sTrapE := wt.2.2.2.2.1
    let mretR := wt.2.2.2.2.2.2.1; let sretR := wt.2.2.2.2.2.2.2.1
    let wrMst := csrWrFireOf arg &&& oh.extractLsb' 9 1
    let wrSst := csrWrFireOf arg &&& (oh.extractLsb' 9 1 ||| oh.extractLsb' 0 1)
    let wdata := arg.2.2.2.1.1; let r := arg.1
    let clrMprv := sretR ||| (mretR &&& BitVec.ofBool (BitVec.ofBool (asBv2 ms.1 == 3#2) == 0#1))
    (csrTrapNextMod.eval arg).1.2.1 =
      (if (r != 0#1) = true then 3#2
       else if ((wrMst &&& BitVec.ofBool (BitVec.ofBool (wdata.extractLsb' 11 2 == 2#2) == 0#1))
           != 0#1) = true then wdata.extractLsb' 11 2
       else if (mretR != 0#1) = true then 0#2 else if (mTrapE != 0#1) = true then effP else ms.1,
       if (r != 0#1) = true then 1#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 8 1
       else if (sretR != 0#1) = true then 0#1
       else if (sTrapE != 0#1) = true then (asBv2 effP).extractLsb' 0 1 else ms.2.1,
       if (r != 0#1) = true then 0#1 else if (wrMst != 0#1) = true then wdata.extractLsb' 3 1
       else if (mretR != 0#1) = true then ms.2.2.2.1
       else if (mTrapE != 0#1) = true then 0#1 else ms.2.2.1,
       if (r != 0#1) = true then 0#1 else if (wrMst != 0#1) = true then wdata.extractLsb' 7 1
       else if (mretR != 0#1) = true then 1#1
       else if (mTrapE != 0#1) = true then ms.2.2.1 else ms.2.2.2.1,
       if (r != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 1 1
       else if (sretR != 0#1) = true then ms.2.2.2.2.2.1
       else if (sTrapE != 0#1) = true then 0#1 else ms.2.2.2.2.1,
       if (r != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 5 1
       else if (sretR != 0#1) = true then 1#1
       else if (sTrapE != 0#1) = true then ms.2.2.2.2.1 else ms.2.2.2.2.2.1,
       if (r != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 19 1
       else ms.2.2.2.2.2.2.1,
       if (r != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 18 1
       else ms.2.2.2.2.2.2.2.1,
       if (r != 0#1) = true then 0#1 else if (wrSst != 0#1) = true then wdata.extractLsb' 17 1
       else if (clrMprv != 0#1) = true then 0#1 else ms.2.2.2.2.2.2.2.2.1, ()) := rfl

private theorem csrTrapNext_mTrap_eq (arg : CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let cm := arg.2.1.2.1; let mt := cf.2.2.2.2.1
    let oh := cm.2.2.2.1; let ep := cm.2.2.1; let pi := cm.1
    let mTrapE := arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1; let wr := csrWrFireOf arg
    let wdata := arg.2.2.2.1.1; let r := arg.1; let wbPc := arg.2.2.2.2.2.2.2.2.1.2.2.1
    let trapCode4 := if (ep.2.2.2.1 != 0#1) = true then ep.2.1
      else BitVec.cast (by decide : 3 + 1 = 4) (asBv3 pi.2.2.1 ++ 1#1)
    (csrTrapNextMod.eval arg).1.2.2.2.2.1 =
      (if (r != 0#1) = true then 0x18000000#30
       else if ((wr &&& oh.extractLsb' 14 1) != 0#1) = true then wdata.extractLsb' 2 30 else mt.1,
       if (r != 0#1) = true then 0#2
       else if ((wr &&& oh.extractLsb' 14 1) != 0#1) = true then wdata.extractLsb' 0 2 else mt.2.1,
       if ((wr &&& oh.extractLsb' 16 1) != 0#1) = true then wdata
       else if (mTrapE != 0#1) = true then wbPc else mt.2.2.1,
       if ((wr &&& oh.extractLsb' 17 1) != 0#1) = true then wdata.extractLsb' 31 1
       else if (mTrapE != 0#1) = true then BitVec.ofBool (ep.2.2.2.1 == 0#1) else mt.2.2.2.1,
       if ((wr &&& oh.extractLsb' 17 1) != 0#1) = true then wdata.extractLsb' 0 4
       else if (mTrapE != 0#1) = true then trapCode4 else mt.2.2.2.2.1,
       if ((wr &&& oh.extractLsb' 18 1) != 0#1) = true then wdata
       else if ((mTrapE &&& ep.2.2.2.1) != 0#1) = true then ep.2.2.1 else mt.2.2.2.2.2.1,
       if ((wr &&& oh.extractLsb' 15 1) != 0#1) = true then wdata else mt.2.2.2.2.2.2.1, ()) :=
  rfl

private theorem csrTrapNext_micro_proj (arg : CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let cm := arg.2.1.2.1; let ms := cf.2.1; let ic := cf.2.2.2.2.2.2.1
    let early := arg.2.2.1; let wt := early.2.2.2.2.2.2.2.1
    (CsrMicroRec.ofQ (csrTrapNextMod.eval arg).2.1).pipelinedRead =
      (if (BitVec.ofBool (arg.2.2.2.2.1.2.2.2.1 == 0#1) != 0#1) = true then early.2.2.2.1
       else cm.2.2.2.2.1) ∧
    (CsrMicroRec.ofQ (csrTrapNextMod.eval arg).2.1).pendingIrq.valid =
      (BitVec.ofBool (arg.1 == 0#1) &&&
        (BitVec.ofBool ((wt.2.1 &&& BitVec.ofBool (cm.2.2.1.2.2.2.1 == 0#1)) == 0#1) &&&
         (PendingIrqStateRec.ofQ ((irqArbBody (var := QType.interp) (fn := QType.interpFn)
           (early.1, ms.2.2.1, ms.2.2.2.2.1, ic.2.2.2.1, ic.2.2.2.2.1, ic.2.2.2.2.2.1,
            ic.2.2.2.2.2.2.1, ic.2.2.2.2.2.2.2.1, ())).interp)).valid)) := ⟨rfl, rfl⟩

private theorem csrTrapNext_tracked_step (arg : CsrTrapNextIn.interp)
    (kr : Kraken.RISCV.CsrFile 32) (c : TrackedCsr) (doWr : Bool)
    (hNoRst : arg.1 = 0#1) (hAgree : csrsAgree32 arg.2.1.1 kr)
    (hNoIrq : NoActiveIrq arg.2.1)
    (hEffM : arg.2.2.1.1 = Arch.VexRiscv.PrivMode.machine.toQ)
    (hNoTrap : let wt := arg.2.2.1.2.2.2.2.2.2.2.1
      wt.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.1 = 0#1 ∧
      wt.2.2.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.2.1 = 0#1)
    (hOh : (CsrMicroRec.ofQ arg.2.1.2.1).csrDecOh = c.oh37)
    (hWrFire : csrWrFireOf arg = BitVec.ofBool doWr)
    (hClean : doWr = true → WarlWriteClean c.addr12 arg.2.2.2.1.1)
    (hExtIn : (arg.2.2.2.2.2.1 &&& cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32) :
    let st' := csrTrapNextMod.eval arg
    let wdata := arg.2.2.2.1.1
    let kr' := if doWr then kr.write c.addr12 wdata else kr
    csrsAgree32 st'.1 kr' ∧ NoActiveIrq st' ∧
    (arg.2.2.2.2.1.2.2.2.1 = 0#1 →
      (CsrMicroRec.ofQ st'.2.1).pipelinedRead = arg.2.2.1.2.2.2.1) := by
  have hPriv' := csrTrapNext_priv_eq arg
  have hSatp' := csrTrapNext_satp_eq arg
  have hMst'  := csrTrapNext_mstatus_eq arg
  have hMt'   := csrTrapNext_mTrap_eq arg
  have hIrq   := csrTrapNext_irq_proj arg
  have hMic   := csrTrapNext_micro_proj arg
  generalize csrTrapNextMod.eval arg = st' at hPriv' hSatp' hMst' hMt' hIrq hMic ⊢
  have hOh' : arg.2.1.2.1.2.2.2.1 = c.oh37 := hOh
  have hOhB := tracked_oh_bits c
  have hKrF := kr_write_tracked_fields kr c doWr arg.2.2.2.1.1
  have hExtP' : arg.2.1.1.2.2.2.2.2.2.1.1 = 0#32 := hExtPrev
  have hSMask0' : arg.2.1.1.2.2.2.2.2.2.1.2.2.1 = 0#32 := hNoIrq.sExtMaskZero
  have hSip0' : arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#4 := hNoIrq.sipZero
  simp only [hNoRst, hNoTrap.1, hNoTrap.2.1, hNoTrap.2.2.1, hNoTrap.2.2.2, hWrFire, hOh', hExtIn,
    hExtP', hSMask0', hSip0', hOhB.1, hOhB.2.1, hOhB.2.2.1, hOhB.2.2.2.1, hOhB.2.2.2.2.1,
    hOhB.2.2.2.2.2.1, hOhB.2.2.2.2.2.2.1, hOhB.2.2.2.2.2.2.2.1, hOhB.2.2.2.2.2.2.2.2.1,
    hOhB.2.2.2.2.2.2.2.2.2.1, hOhB.2.2.2.2.2.2.2.2.2.2.1, hOhB.2.2.2.2.2.2.2.2.2.2.2.1,
    hOhB.2.2.2.2.2.2.2.2.2.2.2.2.1, hOhB.2.2.2.2.2.2.2.2.2.2.2.2.2,
    bv1_or_zero, bv1_and_zero, bv1_zero_ne_zero, bv1_and_ofBool_ne0,
    Bool.false_eq_true, ↓reduceIte, BitVec.zero_and] at hPriv' hSatp' hMst' hMt' hIrq
  have hPrivRec : (CsrFileRec.ofQ st'.1).privilege = Arch.VexRiscv.PrivMode.machine := by
    change Arch.VexRiscv.PrivMode.ofQ st'.1.1 = Arch.VexRiscv.PrivMode.machine
    rw [hPriv']; exact hAgree.privM
  have hSatpRec : (CsrFileRec.ofQ st'.1).satp = { mode := 0#1, asid := 0#9, ppn := 0#22 } :=
    (congrArg SatpStateRec.ofQ hSatp').trans hAgree.satpZero
  have hPend' : (CsrMicroRec.ofQ st'.2.1).pendingIrq.valid = 0#1 := by
    rw [hMic.2, hNoRst, hEffM]
    have hArb0 := irqArb_zero_of_noActiveIrq arg.2.1 1#1 hNoIrq
    dsimp only [CsrFileRec.ofQ, MstatusStateRec.ofQ, IrqCsrsStateRec.ofQ] at hArb0
    have hArb0' : (PendingIrqStateRec.ofQ ((irqArbBody (var := QType.interp) (fn := QType.interpFn)
        (3#2, arg.2.1.1.2.1.2.2.1, arg.2.1.1.2.1.2.2.2.2.1, arg.2.1.1.2.2.2.2.2.2.1.2.2.2.1,
         arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.1, arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.1,
         arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.2.1, arg.2.1.1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1,
         ())).interp)).valid = 0#1 := by simpa using hArb0
    rw [show Arch.VexRiscv.PrivMode.machine.toQ = (3#2 : BitVec 2) from rfl, hArb0']
    simp
  have hPipe : arg.2.2.2.2.1.2.2.2.1 = 0#1 →
      (CsrMicroRec.ofQ st'.2.1).pipelinedRead = arg.2.2.1.2.2.2.1 := by
    intro hM; rw [hMic.1, hM]; rfl
  have hMstEq : ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mstatus &&&
      MSTATUS_WARL_MASK) = hwPackMstatus (CsrFileRec.ofQ st'.1).mstatus ∧
      ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mstatus &&&
        ~~~MSTATUS_WARL_MASK) = 0#32 := by
    have hMr := congrArg MstatusStateRec.ofQ hMst'
    change (CsrFileRec.ofQ st'.1).mstatus = _ at hMr; rw [hKrF.1, hMr]
    by_cases h : (doWr && (c == .mstatus)) = true
    · rw [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨hW, rfl⟩
      obtain ⟨hCan, hMppNe⟩ := (hClean hW).1 rfl
      have hNe2 : arg.2.2.2.1.1.extractLsb' 11 2 ≠ 2#2 := hMppNe
      have hMppT : (BitVec.ofBool (BitVec.ofBool (arg.2.2.2.1.1.extractLsb' 11 2 == 2#2) == 0#1)
          != 0#1) = true := by rw [beq_false_of_ne hNe2]; decide
      simp only [hW, beq_self_eq_true, Bool.and_true, ↓reduceIte, bv1_ofBool_true, bv1_one_and,
        hMppT, MstatusStateRec.ofQ]
      exact ⟨(hwPackMstatus_unpack arg.2.2.2.1.1).symm, hCan⟩
    · have hf : (doWr && (c == .mstatus)) = false := Bool.eq_false_iff.mpr h
      have hAnd0 : (BitVec.ofBool doWr &&& BitVec.ofBool (c == .mstatus)) = 0#1 := by
        cases doWr <;> cases hcm : (c == .mstatus)
        · rfl
        · rfl
        · rfl
        · rw [hcm] at hf; exact absurd hf (by decide)
      simp only [hf, hAnd0, bv1_zero_and, bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hAgree.mstatusEq, hAgree.mstatusCanon⟩
  have hMieEq : ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mie &&& MIE_WARL_MASK) =
      hwPackMie (CsrFileRec.ofQ st'.1).irqCsrs ∧
      ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mie &&& ~~~MIE_WARL_MASK) = 0#32 := by
    dsimp only [hwPackMie]; rw [hKrF.2.1, hIrq.2.2.2.1, hIrq.2.2.2.2.2.1]
    by_cases h : (doWr && (c == .mie)) = true
    · rw [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨hW, rfl⟩
      simp only [hW, beq_self_eq_true, Bool.and_true, ↓reduceIte]
      exact ⟨(hwPackMie_unpack arg.2.2.2.1.1).symm, (hClean hW).2.1 rfl⟩
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hAgree.mieEq, hAgree.mieCanon⟩
  have hMtR := congrArg TrapRegsRec.ofQ hMt'
  change (CsrFileRec.ofQ st'.1).mTrap = _ at hMtR
  have hCauEq : ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mcause &&&
      MCAUSE_WARL_MASK) = hwPackMcause (CsrFileRec.ofQ st'.1).mTrap ∧
      ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mcause &&&
        ~~~MCAUSE_WARL_MASK) = 0#32 := by
    rw [hKrF.2.2.2.2.2.1, hMtR]; dsimp only [TrapRegsRec.ofQ, hwPackMcause]
    by_cases h : (doWr && (c == .mcause)) = true
    · rw [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨hW, rfl⟩
      simp only [hW, beq_self_eq_true, Bool.and_true, ↓reduceIte]
      exact ⟨(hwPackMcause_unpack arg.2.2.2.1.1).symm, (hClean hW).2.2 rfl⟩
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hAgree.mcauseEq, hAgree.mcauseCanon⟩
  have hTvEq : ((if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mtvec &&& MTVEC_BASE_MASK) =
      hwPackMtvecBase (CsrFileRec.ofQ st'.1).mTrap ∧
      (if doWr then kr.write c.addr12 arg.2.2.2.1.1 else kr).mtvec =
      hwPackMtvec (CsrFileRec.ofQ st'.1).mTrap := by
    rw [hKrF.2.2.1, hMtR]; dsimp only [TrapRegsRec.ofQ, hwPackMtvecBase, hwPackMtvec]
    by_cases h : (doWr && (c == .mtvec)) = true
    · simp only [h, ↓reduceIte]
      exact ⟨(hwPackMtvec_unpack arg.2.2.2.1.1).2.symm, (hwPackMtvec_unpack arg.2.2.2.1.1).1.symm⟩
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hAgree.mtvecBaseEq, hAgree.mtvecEq⟩
  refine ⟨⟨hPrivRec, hSatpRec, hMstEq.1, hMieEq.1, hTvEq.1, hTvEq.2, ?_, ?_, hCauEq.1, ?_, ?_,
      by rw [hKrF.2.2.2.2.2.2.2.2, hAgree.mipEq, hExtPrev, hIrq.1, BitVec.zero_and,
           BitVec.zero_and],
      hMstEq.2, hMieEq.2, hCauEq.2⟩,
    noActiveIrq_boot0_enabled _ hPrivRec hPend' hIrq.1 hIrq.2.2.2.2.1 hIrq.2.2.1 hIrq.2.2.2.2.2.2,
    hPipe⟩
  · rw [hKrF.2.2.2.1, hMtR]; dsimp only [TrapRegsRec.ofQ]
    cases (doWr && (c == .mscratch)) <;> first | rfl | exact hAgree.mscratchEq
  · rw [hKrF.2.2.2.2.1, hMtR]; dsimp only [TrapRegsRec.ofQ]
    cases (doWr && (c == .mepc)) <;> first | rfl | exact hAgree.mepcEq
  · rw [hKrF.2.2.2.2.2.2.1, hMtR]; dsimp only [TrapRegsRec.ofQ]
    cases (doWr && (c == .mtval)) <;> first | rfl | exact hAgree.mtvalEq
  · rw [hKrF.2.2.2.2.2.2.2.1, hIrq.2.1]
    cases (doWr && (c == .mim)) <;> first | rfl | exact hAgree.mimEq

/-! ## 5. Parametric Zicsr Decode & Single-Instruction Refinement -/

private theorem zicsrClassify?_elim {op : Operation} {kind : ZicsrOpKind} {isImm : Bool}
    {rd : Reg} {arg5 : BitVec 5} {csr : BitVec 12}
    (h : zicsrClassify? op = some (kind, isImm, rd, arg5, csr)) :
    (∃ rs1, op = .CSRRW rd rs1 csr ∧ kind = .rw ∧ isImm = false ∧ arg5 = rs1.toBitVec5) ∨
    (∃ rs1, op = .CSRRS rd rs1 csr ∧ kind = .rs ∧ isImm = false ∧ arg5 = rs1.toBitVec5) ∨
    (∃ rs1, op = .CSRRC rd rs1 csr ∧ kind = .rc ∧ isImm = false ∧ arg5 = rs1.toBitVec5) ∨
    (∃ u, op = .CSRRWI rd u csr ∧ kind = .rw ∧ isImm = true ∧ arg5 = BitVec.ofNat 5 u) ∨
    (∃ u, op = .CSRRSI rd u csr ∧ kind = .rs ∧ isImm = true ∧ arg5 = BitVec.ofNat 5 u) ∨
    (∃ u, op = .CSRRCI rd u csr ∧ kind = .rc ∧ isImm = true ∧ arg5 = BitVec.ofNat 5 u) := by
  cases op <;> first
    | (cases h; exact Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)
    | (cases h; exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩))
    | (cases h; exact Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))
    | (cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩))))
    | (cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))))
    | (cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl, rfl, rfl⟩)))))
    | cases h

private theorem isCsr_of_zicsrClassify {w : BitVec 32} {d : Rv32DecodedRec} {op : Operation}
    {t : ZicsrOpKind × Bool × Reg × BitVec 5 × BitVec 12}
    (h : zicsrClassify? op = some t) : Bao1xCtrlExpect w op d → d.ctrl.isCsr = 1#1 := by
  rcases t with ⟨kind, isImm, rd, arg5, csr⟩
  rcases zicsrClassify?_elim h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
    ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact fun hc => hc.1.2.1

private theorem decode32_zicsr_is_system (w : BitVec 32) (ins : Instr)
    {t : ZicsrOpKind × Bool × Reg × BitVec 5 × BitVec 12}
    (hDec : decode32 .RV32 w = some ins) (hZ : zicsrClassify? ins.op = some t) :
    w.extractLsb' 0 7 = Decode.opSystem ∧ decodeSystem w = some ins := by
  have hOpSys : w.extractLsb' 0 7 = Decode.opSystem := by
    have hLeg := bao1x_decode_legal_of_kraken w ins hDec
    have hIsCsr := isCsr_of_zicsrClassify hZ (bao1x_decode_ctrl_of_kraken w ins hDec)
    rw [rv32Decode_legal_eq_ctrlOf_full w hLeg] at hIsCsr
    change (BitVec.ofBool (w.extractLsb' 0 7 == Decode.opSystem) &&& _) = 1#1 at hIsCsr
    rcases bv1_cases (BitVec.ofBool (w.extractLsb' 0 7 == Decode.opSystem)) with h0 | h1
    · rw [h0, bv1_zero_and] at hIsCsr; exact absurd hIsCsr (by decide)
    · exact beq_iff_eq.mp ((bv1_ofBool_eq_one_iff _).mp h1)
  refine ⟨hOpSys, ?_⟩
  unfold decode32 at hDec
  have hNe : ∀ op : BitVec 7, op ≠ Decode.opSystem → (rvOpcode w == op) = false := fun op h =>
    beq_false_of_ne (by change w.extractLsb' 0 7 ≠ op; rw [hOpSys]; exact h.symm)
  simp only [hNe Kraken.RISCV.opLui (by decide), hNe Kraken.RISCV.opAuipc (by decide),
    hNe Kraken.RISCV.opJal (by decide), hNe Kraken.RISCV.opJalr (by decide),
    hNe Kraken.RISCV.opBranch (by decide), hNe Kraken.RISCV.opLoad (by decide),
    hNe Kraken.RISCV.opStore (by decide), hNe Kraken.RISCV.opImm (by decide),
    hNe Kraken.RISCV.opImm32 (by decide), hNe Kraken.RISCV.opReg (by decide),
    hNe Kraken.RISCV.opReg32 (by decide), hNe Kraken.RISCV.opMiscMem (by decide),
    hNe Kraken.RISCV.opAmo (by decide),
    show (rvOpcode w == Kraken.RISCV.opSystem) = true from beq_iff_eq.mpr hOpSys,
    Bool.false_eq_true, ↓reduceIte] at hDec
  exact hDec

private theorem decodeSystem_zicsr_fields (w : BitVec 32) (ins : Instr)
    (kind : ZicsrOpKind) (isImm : Bool) (rd : Reg) (arg5 : BitVec 5) (csr : BitVec 12)
    (hSys : decodeSystem w = some ins)
    (hCls : zicsrClassify? ins.op = some (kind, isImm, rd, arg5, csr)) :
    w.extractLsb' 12 3 = kind.funct3 isImm ∧ w.extractLsb' 20 12 = csr ∧
    w.extractLsb' 15 5 = arg5 ∧ w.extractLsb' 7 5 = rd.toBitVec5 := by
  unfold decodeSystem at hSys
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRd, Kraken.RISCV.rvRs1] at hSys
  have h5 : ∀ x : BitVec 5, BitVec.ofNat 5 x.toNat = x := fun x =>
    BitVec.eq_of_toNat_eq (by simp)
  rcases ite_eq_some_iff hSys with ⟨_, h0⟩ | ⟨_, hSys⟩
  · exfalso
    repeat (rcases ite_eq_some_iff h0 with ⟨_, h⟩ | ⟨_, h0⟩; · cases h; cases hCls)
    cases h0
  · repeat (
      rcases ite_eq_some_iff hSys with ⟨hf3, h⟩ | ⟨_, hSys⟩
      · cases h; dsimp only [zicsrClassify?] at hCls
        simp only [Option.some.injEq, Prod.mk.injEq] at hCls
        rcases hCls with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨beq_iff_eq.mp hf3, rfl,
          by first | exact (Reg.toBitVec5_ofBitVec5 _).symm | exact (h5 _).symm,
          (Reg.toBitVec5_ofBitVec5 _).symm⟩)
    cases hSys

private theorem zicsr_classify_eq_oneHot (w : BitVec 32) (kind : ZicsrOpKind) (isImm : Bool)
    (hOpSys : w.extractLsb' 0 7 = Decode.opSystem)
    (hf3Eq : w.extractLsb' 12 3 = kind.funct3 isImm) :
    rv32ClassifyEval w =
      (0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1, 0#1,
       0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, ()) := by
  have hf3Ne0 : w.extractLsb' 12 3 ≠ 0#3 := by rw [hf3Eq]; cases kind <;> cases isImm <;> decide
  have hNeC : (w == 0x00000073#32) = false ∧ (w == 0x00100073#32) = false ∧
      (w == 0x30200073#32) = false ∧ (w == 0x10200073#32) = false ∧
      (w == 0x10500073#32) = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [beq_eq_false_iff_ne]; intro heq; subst heq; exact hf3Ne0 rfl)
  have hOpNe : (Decode.opSystem == Decode.opLoad) = false ∧
      (Decode.opSystem == Decode.opStore) = false ∧ (Decode.opSystem == Decode.opImm) = false ∧
      (Decode.opSystem == Decode.opReg) = false ∧ (Decode.opSystem == Decode.opAmo) = false ∧
      (Decode.opSystem == Decode.opLui) = false ∧ (Decode.opSystem == Decode.opAuipc) = false ∧
      (Decode.opSystem == Decode.opJal) = false ∧ (Decode.opSystem == Decode.opJalr) = false ∧
      (Decode.opSystem == Decode.opBranch) = false ∧
      (Decode.opSystem == Decode.opMiscMem) = false := by decide
  have hF3Ok : (kind.funct3 isImm == 0#3) = false ∧ (kind.funct3 isImm == 4#3) = false := by
    cases kind <;> cases isImm <;> decide
  unfold rv32ClassifyEval LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode.rv32Classify
  dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Class, Rv32ClassRec.qtype, QExpr.btrue, QExpr.bfalse]
  rw [hOpSys, hf3Eq, hNeC.1, hNeC.2.1, hNeC.2.2.1, hNeC.2.2.2.1, hNeC.2.2.2.2]
  simp only [hOpNe.1, hOpNe.2.1, hOpNe.2.2.1, hOpNe.2.2.2.1, hOpNe.2.2.2.2.1, hOpNe.2.2.2.2.2.1,
    hOpNe.2.2.2.2.2.2.1, hOpNe.2.2.2.2.2.2.2.1, hOpNe.2.2.2.2.2.2.2.2.1, hOpNe.2.2.2.2.2.2.2.2.2.1,
    hOpNe.2.2.2.2.2.2.2.2.2.2, beq_self_eq_true, hF3Ok.1, hF3Ok.2, bv1_ofBool_true,
    bv1_ofBool_false, bv1_zero_and, bv1_and_zero, bv1_one_and, bv1_zero_or, bv1_or_zero]
  rfl

private theorem zicsr_decode_details (w : BitVec 32) (ins : Instr)
    (kind : ZicsrOpKind) (isImm : Bool) (rd : Reg) (arg5 : BitVec 5) (csr : BitVec 12)
    (hDec : decode32 .RV32 w = some ins)
    (hCls : zicsrClassify? ins.op = some (kind, isImm, rd, arg5, csr)) :
    let d := Rv32DecodedRec.ofQ (rv32DecodeEval w)
    let c := d.ctrl
    d.legal = 1#1 ∧ c.isCsr = 1#1 ∧ c.memEn = 0#1 ∧ c.envCtrl = .none ∧
    c.rfWe = BitVec.ofBool (rd != .x0) ∧ c.src1Ctrl = (if isImm then .urs1 else .rs1) ∧
    c.csrWrOp = BitVec.ofBool (kind.isWrite arg5) ∧
    (kind.isWrite arg5 = false → c.csrRdOp = 1#1) ∧
    w.extractLsb' 20 12 = csr ∧ w.extractLsb' 15 5 = arg5 ∧
    w.extractLsb' 7 5 = rd.toBitVec5 ∧ w.extractLsb' 12 2 = kind.funct3Lo2 := by
  have hLeg := bao1x_decode_legal_of_kraken w ins hDec
  obtain ⟨hOpSys, hSys⟩ := decode32_zicsr_is_system w ins hDec hCls
  obtain ⟨hf3Eq, hCsrEq, hArgEq, hRdEq⟩ :=
    decodeSystem_zicsr_fields w ins kind isImm rd arg5 csr hSys hCls
  have hf3Lo2 : w.extractLsb' 12 2 = kind.funct3Lo2 := by
    rw [← bv_extract_extract w (s1 := 12) (len1 := 3) (s2 := 0) (len2 := 2) (by decide), hf3Eq]
    cases kind <;> cases isImm <;> decide
  have hf3b1 : w.extractLsb' 13 1 = kind.bit1 := by
    rw [← bv_extract_extract w (s1 := 12) (len1 := 3) (s2 := 1) (len2 := 1) (by decide), hf3Eq]
    cases kind <;> cases isImm <;> decide
  have hClsCsr := zicsr_classify_eq_oneHot w kind isImm hOpSys hf3Eq
  dsimp only
  rw [rv32Decode_legal_eq_ctrlOf_full w hLeg, hClsCsr]
  dsimp only [ctrlOfEval, ctrlOf, Rv32DecodedRec.ofQ, DecodedCtrlRec.ofQ,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    Decode.Rv32Decoded, Rv32DecodedRec.qtype, Decode.DecodedCtrl, DecodedCtrlRec.qtype,
    QExpr.btrue, QExpr.bfalse]
  refine ⟨by simp only [quartz_simp], by simp only [quartz_simp], by simp only [quartz_simp],
    by simp only [quartz_simp]; rfl, ?_, ?_, ?_, ?_, hCsrEq, hArgEq, hRdEq, hf3Lo2⟩
  · simp only [quartz_simp, hRdEq]; cases rd <;> decide
  · simp only [quartz_simp, hf3Eq]; cases kind <;> cases isImm <;> decide
  · simp only [quartz_simp, hf3b1, hArgEq]
    cases kind
    · dsimp only [ZicsrOpKind.isWrite, ZicsrOpKind.bit1]; rw [bv1_zero_and]; decide
    · dsimp only [ZicsrOpKind.isWrite, ZicsrOpKind.bit1]; simp only [bne]
      cases (arg5 == 0#5) <;> decide
    · dsimp only [ZicsrOpKind.isWrite, ZicsrOpKind.bit1]; simp only [bne]
      cases (arg5 == 0#5) <;> decide
  · intro hW0; simp only [quartz_simp]
    have hb6 : (w.extractLsb' 7 7).extractLsb' 6 1 = 1#1 := by
      rw [bv_extract_extract w (s1 := 7) (len1 := 7) (s2 := 6) (len2 := 1) (by decide),
          show (7 + 6 : Nat) = 13 by decide, hf3b1]
      cases kind
      · dsimp only [ZicsrOpKind.isWrite] at hW0; cases hW0
      · rfl
      · rfl
    have hNe20 : w.extractLsb' 7 7 ≠ 0x20#7 := fun heq => by
      have := congrArg (fun v : BitVec 7 => v.extractLsb' 6 1) heq
      rw [hb6] at this; exact absurd this (by decide)
    simp [beq_false_of_ne hNe20]

public section

/-- **Parametric Unit-Level Zicsr Refinement (`bao1x_csr_step_refines_kraken`):**
Covers ALL 6 Zicsr instructions (`CSRRW`/`CSRRS`/`CSRRC`/`CSRRWI`/`CSRRSI`/`CSRRCI`) on ALL 9
implemented M-mode CSRs (`0x300, 0x304, 0x305, 0x340..0x343, 0xbc0, 0xfc0`) directly linking
live `DecodeSpecs.rv32DecodeEval`, `AluBranchShift.{srcPluginFn, memResultMuxFn}`, and
`CsrTrap.{zicsrDecode37Fn, csrTrapEarlyMod, csrRmwMod, csrTrapNextMod}` to
`Kraken.RISCV.Operation.interp .rv32imacM` — preserving `csrsAgree32` and `NoActiveIrq` under
unit-level `nextIn` hypotheses and quiet external IRQ pins (`extIrqPending = 0`,
`(extIrq &&& cpuIrqPinMask) = 0`)! -/
theorem bao1x_csr_step_refines_kraken [Kraken.Labels]
    (w : BitVec 32) (ins : Instr) (p : Std.Rco Int64) (pc : BitVec 32)
    (kind : ZicsrOpKind) (isImm : Bool) (rd : Reg) (arg5 : BitVec 5) (c : TrackedCsr)
    (d : MachineData 32) (next : MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp : Int64 → MachineData 32 → Kraken.RISCV.Effects 32)
    (csrSt : CsrTrapState.interp)
    (earlyIn : CsrTrapEarlyIn.interp) (nextIn : CsrTrapNextIn.interp)
    (hDec : decode32 .RV32 w = some ins)
    (hCls : zicsrClassify? ins.op = some (kind, isImm, rd, arg5, c.addr12))
    (hAcc : csrAccessible .M c.addr12 (kind.isWrite arg5) = true)
    (hAgree : csrsAgree32 csrSt.1 d.csrs) (hNoIrq : NoActiveIrq csrSt)
    (hOh : (CsrMicroRec.ofQ csrSt.2.1).csrDecOh = zicsrDecode37Eval (w.extractLsb' 20 12))
    (hEarlySt : earlyIn.1 = csrSt) (hNextNoRst : nextIn.1 = 0#1) (hNextSt : nextIn.2.1 = csrSt)
    (hNextEarly : nextIn.2.2.1 = csrTrapEarlyMod.eval earlyIn)
    (hNextEffM : nextIn.2.2.1.1 = Arch.VexRiscv.PrivMode.machine.toQ)
    (hNextNoTrap : let wt := nextIn.2.2.1.2.2.2.2.2.2.2.1
      wt.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.1 = 0#1 ∧
      wt.2.2.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.2.1 = 0#1)
    (hNextRmw :
      let dc := (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl
      let src1Val := (evalQFns srcPluginFn
        (0#1, d.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)), 0#32, pc, w.extractLsb' 7 25,
         dc.src1Ctrl.toQ, dc.src2Ctrl.toQ, dc.src2ForceZero, dc.srcLessUns,
         dc.srcUseSubLess, ())).1
      nextIn.2.2.2.1 = csrRmwMod.eval
        ((CsrMicroRec.ofQ csrSt.2.1).csrDecOh,
         (CsrFileRec.ofQ csrSt.1).irqCsrs.sip.extractLsb' 2 1,
         (CsrTrapEarlyOutRec.ofQ (csrTrapEarlyMod.eval earlyIn)).csrReadWord,
         src1Val, w.extractLsb' 12 2, ()))
    (hNextExe :
      let dc := (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl
      nextIn.2.2.2.2.1.2.2.1 = 0#1 ∧
      nextIn.2.2.2.2.2.2.2.1 = (1#1, dc.isCsr, dc.csrRdOp, dc.csrWrOp, dc.envCtrl.toQ, w, ()))
    (hMemNotStuck : nextIn.2.2.2.2.1.2.2.2.1 = 0#1)
    (hExtIn : (nextIn.2.2.2.2.2.1 &&& cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrFileRec.ofQ csrSt.1).irqCsrs.extIrqPending = 0#32)
    (hClean : kind.isWrite arg5 = true → WarlWriteClean c.addr12 nextIn.2.2.2.1.1) :
    let dc := (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl
    let csrSt' := csrTrapNextMod.eval nextIn
    let rdVal := evalQFns memResultMuxFn
      (({ memValid := 1#1, shCtrl := dc.shiftCtrl, isDiv := dc.isDiv, isCsr := dc.isCsr,
          shiftRight := 0#32, exRfData := 0#32, divResult := 0#32,
          csrRead := (CsrMicroRec.ofQ csrSt'.2.1).pipelinedRead } : MemResultMuxIn)).toQ
    ∃ d' : MachineData 32,
      Operation.interp .rv32imacM ins.op p d next jmp = next d' ∧
      d'.regs = (if dc.rfWe = 1#1 then d.regs.set rd rdVal else d.regs) ∧
      d'.dmem = d.dmem ∧
      csrsAgree32 csrSt'.1 d'.csrs ∧
      NoActiveIrq csrSt' := by
  have hDet := zicsr_decode_details w ins kind isImm rd arg5 c.addr12 hDec hCls
  rcases hDet with ⟨_, hIsCsr, _, _, hRfWe, hS1, hWrOp, _, hCsrEq, hArgEq, _, hF3Lo2⟩
  have hOhEq : (CsrMicroRec.ofQ csrSt.2.1).csrDecOh = c.oh37 := by
    rw [hOh, hCsrEq, zicsrDecode37_eq_oh]
  have hRead : (CsrTrapEarlyOutRec.ofQ (csrTrapEarlyMod.eval earlyIn)).csrReadWord =
      d.csrs.read c.addr12 :=
    csrTrapEarly_readWord_eq_kraken earlyIn d.csrs c (hEarlySt ▸ hAgree) (hEarlySt ▸ hOhEq)
  have hSrc1 :
      (evalQFns srcPluginFn
        (0#1, d.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)), 0#32, pc, w.extractLsb' 7 25,
         (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.src1Ctrl.toQ,
         (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.src2Ctrl.toQ,
         (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.src2ForceZero,
         (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.srcLessUns,
         (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.srcUseSubLess, ())).1 =
      if isImm then BitVec.ofNat 32 arg5.toNat else d.regs.get (Reg.ofBitVec5 arg5) := by
    rw [hS1]; cases isImm
    · simp only [Bool.false_eq_true, ↓reduceIte, hArgEq]; rfl
    · simp only [↓reduceIte]
      change BitVec.zeroExtend 32 ((w.extractLsb' 7 25).extractLsb' 8 5) = _
      rw [bv_extract_extract w (s1 := 7) (len1 := 25) (s2 := 8) (len2 := 5) (by decide),
        show (7 + 8 : Nat) = 15 by decide, hArgEq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans arg5.isLt (by decide : 2 ^ 5 < 2 ^ 32))]
  have hWdata : nextIn.2.2.2.1.1 =
      kind.eval (d.csrs.read c.addr12)
        (if isImm then BitVec.ofNat 32 arg5.toNat else d.regs.get (Reg.ofBitVec5 arg5)) := by
    have hR := congrArg CsrRmwOutRec.csrWdata (congrArg CsrRmwOutRec.ofQ hNextRmw)
    change nextIn.2.2.2.1.1 = _ at hR
    rw [hOhEq, hRead, hSrc1, hF3Lo2, csrRmw_tracked_eq] at hR; exact hR
  have hWrFire : csrWrFireOf nextIn = BitVec.ofBool (kind.isWrite arg5) := by
    unfold csrWrFireOf; dsimp only
    rw [hNextEffM, hNextExe.1, hNextExe.2, hIsCsr, hWrOp]
    have hUle : ∀ x : BitVec 2, BitVec.ule x (asBv2 Arch.VexRiscv.PrivMode.machine.toQ) = true :=
      by decide
    rw [hUle]; simp [bv1_one_and, bv1_and_one]
  obtain ⟨hCsr', hNoIrq', hPipe⟩ :=
    csrTrapNext_tracked_step nextIn d.csrs c (kind.isWrite arg5) hNextNoRst (hNextSt ▸ hAgree)
      (hNextSt ▸ hNoIrq) hNextEffM hNextNoTrap (hNextSt ▸ hOhEq) hWrFire hClean
      hExtIn (hNextSt ▸ hExtPrev)
  have hPipeVal : (CsrMicroRec.ofQ (csrTrapNextMod.eval nextIn).2.1).pipelinedRead =
      d.csrs.read c.addr12 := by rw [hPipe hMemNotStuck, hNextEarly]; exact hRead
  have hRdMux : evalQFns memResultMuxFn
      (({ memValid := 1#1, shCtrl := (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.shiftCtrl,
          isDiv := (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.isDiv,
          isCsr := (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.isCsr,
          shiftRight := 0#32, exRfData := 0#32, divResult := 0#32,
          csrRead := (CsrMicroRec.ofQ (csrTrapNextMod.eval nextIn).2.1).pipelinedRead } :
        MemResultMuxIn)).toQ = d.csrs.read c.addr12 := by rw [hIsCsr, hPipeVal]; rfl
  have hRegIf : (if (Rv32DecodedRec.ofQ (rv32DecodeEval w)).ctrl.rfWe = 1#1 then
      d.regs.set rd (d.csrs.read c.addr12) else d.regs) = d.regs.set rd (d.csrs.read c.addr12) := by
    rw [hRfWe]; by_cases h0 : rd = .x0
    · subst h0; simp [RegFile.set_x0]
    · simp [reg_bne_x0_of_ne h0]
  have hOpMatch :
      let csrs' := if kind.isWrite arg5 then d.csrs.write c.addr12 nextIn.2.2.2.1.1 else d.csrs
      Operation.interp .rv32imacM ins.op p d next jmp =
        next { regs := d.regs.set rd (d.csrs.read c.addr12), dmem := d.dmem, csrs := csrs' } := by
    have hRs1Bne : ∀ r : Reg, (r != .x0) = (r.toBitVec5 != 0#5) ∧
        (r == .x0) = !(r.toBitVec5 != 0#5) := fun r => by
      have h1 : (r != .x0) = (r.toBitVec5 != 0#5) := by
        rw [← reg_ofBitVec5_bne_x0 r.toBitVec5, Reg.ofBitVec5_toBitVec5]
      exact ⟨h1, by rw [← h1]; cases r <;> decide⟩
    have hUimmBne : ∀ u : Nat, (BitVec.ofNat 5 u).toNat = u % 32 ∧
        (u % 32 != 0) = (BitVec.ofNat 5 u != 0#5) ∧
        (u % 32 == 0) = !(BitVec.ofNat 5 u != 0#5) := fun u => by
      have hMod : (BitVec.ofNat 5 u).toNat = u % 32 := by simp [BitVec.toNat_ofNat]
      have hBne : (u % 32 != 0) = (BitVec.ofNat 5 u != 0#5) := by
        by_cases h0 : u % 32 = 0
        · have hbv : BitVec.ofNat 5 u = 0#5 := BitVec.eq_of_toNat_eq (by simpa [hMod] using h0)
          simp [h0, hbv]
        · have hbv : BitVec.ofNat 5 u ≠ 0#5 := fun h => h0 (by
            simpa [hMod] using congrArg BitVec.toNat h)
          simp [bne_iff_ne.mpr h0, bne_iff_ne.mpr hbv]
      exact ⟨hMod, hBne, by rw [← hBne]; simp [bne]⟩
    have hBoolIf : ∀ (b : Bool) (c' : CsrFile 32),
        let d1 : MachineData 32 := { regs := d.regs, dmem := d.dmem, csrs := c' }
        let s1 := if (!b) = true then d else d1
        next { regs := s1.regs.set rd (d.csrs.read c.addr12), dmem := s1.dmem, csrs := s1.csrs } =
        next { regs := d.regs.set rd (d.csrs.read c.addr12), dmem := d.dmem
             , csrs := if b = true then c' else d.csrs } := fun b c' => by cases b <;> rfl
    rcases zicsrClassify?_elim hCls with
      ⟨rs1, hOp, rfl, rfl, rfl⟩ | ⟨rs1, hOp, rfl, rfl, rfl⟩ | ⟨rs1, hOp, rfl, rfl, rfl⟩ |
      ⟨uimm1, hOp, rfl, rfl, rfl⟩ | ⟨uimm1, hOp, rfl, rfl, rfl⟩ | ⟨uimm1, hOp, rfl, rfl, rfl⟩
    · rw [hOp]; dsimp only [ZicsrOpKind.isWrite] at hAcc
      dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits, MachineData.setReg,
        ZicsrOpKind.isWrite]
      rw [hAcc, hWdata]; dsimp only [ZicsrOpKind.eval]
      rw [ite_eq_right Bool.false_ne_true, Reg.ofBitVec5_toBitVec5]; rfl
    · rw [hOp]; dsimp only [ZicsrOpKind.isWrite] at hAcc
      dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits, MachineData.setReg,
        ZicsrOpKind.isWrite]
      obtain ⟨hB, hE⟩ := hRs1Bne rs1; rw [hB, hAcc, hWdata, hE]
      dsimp only [ZicsrOpKind.eval]; rw [ite_eq_right Bool.false_ne_true, Reg.ofBitVec5_toBitVec5]
      exact hBoolIf _ _
    · rw [hOp]; dsimp only [ZicsrOpKind.isWrite] at hAcc
      dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits, MachineData.setReg,
        ZicsrOpKind.isWrite]
      obtain ⟨hB, hE⟩ := hRs1Bne rs1; rw [hB, hAcc, hWdata, hE]
      dsimp only [ZicsrOpKind.eval]; rw [ite_eq_right Bool.false_ne_true, Reg.ofBitVec5_toBitVec5]
      exact hBoolIf _ _
    · rw [hOp]; dsimp only [ZicsrOpKind.isWrite] at hAcc
      dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits, MachineData.setReg,
        ZicsrOpKind.isWrite]
      rw [hAcc, hWdata]; dsimp only [ZicsrOpKind.eval]; rw [ite_eq_left rfl]; rfl
    · rw [hOp]; dsimp only [ZicsrOpKind.isWrite] at hAcc
      dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits, MachineData.setReg,
        ZicsrOpKind.isWrite]
      obtain ⟨hM, hB, hE⟩ := hUimmBne uimm1; rw [hB, hAcc, hWdata, hE, hM]
      dsimp only [ZicsrOpKind.eval]; rw [ite_eq_left rfl]; exact hBoolIf _ _
    · rw [hOp]; dsimp only [ZicsrOpKind.isWrite] at hAcc
      dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits, MachineData.setReg,
        ZicsrOpKind.isWrite]
      obtain ⟨hM, hB, hE⟩ := hUimmBne uimm1; rw [hB, hAcc, hWdata, hE, hM]
      dsimp only [ZicsrOpKind.eval]; rw [ite_eq_left rfl]; exact hBoolIf _ _
  exact ⟨_, hOpMatch, by rw [hRdMux, hRegIf], rfl, hCsr', hNoIrq'⟩

/-! ## 6. Boot0 CSR Configuration Corollaries & M-Mode Trap / `MRET` Bridges -/

/-- **Boot0 CSR Hardware-State Projection (`csrsAgree32_boot0_irq_enabled`):**
Parameterized over any `mtvecVal : BitVec 32` (works for POR `0x6000_0000#32`, `_start`
`0x6000_045a#32`, and `EarlyInitComplete` `_start_trap_aligned = 0x6000_22ce#32`), projecting
`tvecBase`/`tvecMode`, `mstatus.mie = 1#1`, `irqCsrs.mie[2] = 1#1`, and `mExtIrqMask[13] = 1`
directly onto live `CsrTrap.CsrFileRec` flip-flops. -/
theorem csrsAgree32_boot0_irq_enabled {hw : CsrTrap.CsrFile.interp} {kr : Kraken.RISCV.CsrFile 32}
    (mtvecVal : BitVec 32)
    (hAgree : csrsAgree32 hw kr) (hMtvec : kr.mtvec = mtvecVal)
    (hMieBit : (kr.mstatus &&& 0x8#32) = 0x8#32) (hMeieBit : (kr.mie &&& 0x800#32) = 0x800#32)
    (hMim13 : (kr.mim &&& 0x2000#32) = 0x2000#32) :
    let f := CsrFileRec.ofQ hw
    hwPackMtvec f.mTrap = mtvecVal ∧
    f.mTrap.tvecBase = mtvecVal.extractLsb' 2 30 ∧
    f.mTrap.tvecMode = mtvecVal.extractLsb' 0 2 ∧
    hwPackMtvecBase f.mTrap = (mtvecVal &&& MTVEC_BASE_MASK) ∧
    f.mstatus.mie = 1#1 ∧
    f.irqCsrs.mie.extractLsb' 2 1 = 1#1 ∧
    (f.irqCsrs.mExtIrqMask &&& 0x2000#32) = 0x2000#32 := by
  have hTv : hwPackMtvec (CsrFileRec.ofQ hw).mTrap = mtvecVal := by
    rw [← hAgree.mtvecEq, hMtvec]
  have hExt : (hwPackMtvec (CsrFileRec.ofQ hw).mTrap).extractLsb' 2 30 =
      (CsrFileRec.ofQ hw).mTrap.tvecBase ∧
      (hwPackMtvec (CsrFileRec.ofQ hw).mTrap).extractLsb' 0 2 =
      (CsrFileRec.ofQ hw).mTrap.tvecMode := by
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
    · simp only [hwPackMtvec, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
        BitVec.getLsbD_append, hi, decide_true, Bool.true_and, show ¬(2 + i < 2) by omega,
        show 2 + i - 2 = i by omega, ↓reduceIte]
    · simp only [hwPackMtvec, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
        BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  refine ⟨hTv, by rw [← hTv]; exact hExt.1.symm, by rw [← hTv]; exact hExt.2.symm,
    by rw [← hAgree.mtvecBaseEq, hMtvec], ?_, ?_, by rw [← hAgree.mimEq, hMim13]⟩
  · have h3 := congrArg (fun v : BitVec 32 => v.getLsbD 3) hAgree.mstatusEq
    have hk3 := congrArg (fun v : BitVec 32 => v.getLsbD 3) hMieBit
    rw [hwPackMstatus_bit _ 3 (by decide)] at h3
    simp only [BitVec.getLsbD_and, show MSTATUS_WARL_MASK.getLsbD 3 = true by decide,
      show (0x8#32 : BitVec 32).getLsbD 3 = true by decide, Bool.and_true,
      show (3 : Nat) ≠ 1 by decide, ↓reduceIte] at h3 hk3
    rw [hk3] at h3
    apply BitVec.eq_of_getLsbD_eq; intro i hi; obtain rfl : i = 0 := (by omega); exact h3.symm
  · have h11 := congrArg (fun v : BitVec 32 => v.getLsbD 11) hAgree.mieEq
    have hk11 := congrArg (fun v : BitVec 32 => v.getLsbD 11) hMeieBit
    rw [hwPackMie, hwPackMie_bit _ _ 11 (by decide)] at h11
    simp only [BitVec.getLsbD_and, show MIE_WARL_MASK.getLsbD 11 = true by decide,
      show (0x800#32 : BitVec 32).getLsbD 11 = true by decide, Bool.and_true,
      show (11 : Nat) ≠ 1 by decide, show (11 : Nat) ≠ 3 by decide, show (11 : Nat) ≠ 5 by decide,
      show (11 : Nat) ≠ 7 by decide, show (11 : Nat) ≠ 9 by decide, ↓reduceIte] at h11 hk11
    rw [hk11] at h11
    apply BitVec.eq_of_getLsbD_eq; intro i hi; obtain rfl : i = 0 := (by omega)
    simpa [BitVec.getLsbD_extractLsb'] using h11.symm

/-- Specialization of `csrsAgree32_boot0_irq_enabled` at `EarlyInitComplete`
(`mtvec = 0x6000_22ce#32 = _start_trap_aligned`). -/
theorem csrsAgree32_boot0_irq_enabled_startTrap {hw : CsrTrap.CsrFile.interp}
    {kr : Kraken.RISCV.CsrFile 32} (hAgree : csrsAgree32 hw kr)
    (hMtvec : kr.mtvec = 0x6000_22ce#32)
    (hMieBit : (kr.mstatus &&& 0x8#32) = 0x8#32) (hMeieBit : (kr.mie &&& 0x800#32) = 0x800#32)
    (hMim13 : (kr.mim &&& 0x2000#32) = 0x2000#32) :
    let f := CsrFileRec.ofQ hw
    f.mTrap.tvecBase = (0x6000_22ce#32 : BitVec 32).extractLsb' 2 30 ∧
    f.mTrap.tvecMode = (0x6000_22ce#32 : BitVec 32).extractLsb' 0 2 ∧
    f.mstatus.mie = 1#1 ∧ f.irqCsrs.mie.extractLsb' 2 1 = 1#1 ∧
    (f.irqCsrs.mExtIrqMask &&& 0x2000#32) = 0x2000#32 :=
  let h := csrsAgree32_boot0_irq_enabled 0x6000_22ce#32 hAgree hMtvec hMieBit hMeieBit hMim13
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Specialization of `csrsAgree32_boot0_irq_enabled` at POR `mtvec = 0x6000_0000#32`. -/
private theorem csrsAgree32_boot0_irq_enabled_por {hw : CsrTrap.CsrFile.interp}
    {kr : Kraken.RISCV.CsrFile 32} (hAgree : csrsAgree32 hw kr)
    (hMtvec : kr.mtvec = 0x6000_0000#32)
    (hMieBit : (kr.mstatus &&& 0x8#32) = 0x8#32) (hMeieBit : (kr.mie &&& 0x800#32) = 0x800#32)
    (hMim13 : (kr.mim &&& 0x2000#32) = 0x2000#32) :
    let f := CsrFileRec.ofQ hw
    hwPackMtvec f.mTrap = 0x6000_0000#32 ∧ f.mstatus.mie = 1#1 ∧
    f.irqCsrs.mie.extractLsb' 2 1 = 1#1 ∧ (f.irqCsrs.mExtIrqMask &&& 0x2000#32) = 0x2000#32 :=
  let h := csrsAgree32_boot0_irq_enabled 0x6000_0000#32 hAgree hMtvec hMieBit hMeieBit hMim13
  ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Unit-Level Synchronous M-Mode Trap Refinement (`bao1x_mModeTrap_refines_kraken`):**
Links `csrTrapNextMod.eval` to `Kraken.RISCV.mModeTrap` parameterized over `hTval : excBadAddr =
tval` (noting RTL `CsrTrap.lean:892-893` latches `exe.inst`/`dec.inst` on `ECALL`/`EBREAK`/illegal
decode while Kraken `MmioSem` supplies `0`/`pcWord`), under quiet external IRQ pins
(`extIrqPending = 0`, `(extIrq &&& cpuIrqPinMask) = 0`). -/
theorem bao1x_mModeTrap_refines_kraken (arg : CsrTrapNextIn.interp)
    (orig : Kraken.RISCV.MachineState 32) (cause : BitVec 4) (tval : BitVec 32)
    (hNoRst : arg.1 = 0#1) (hNoWr : csrWrFireOf arg = 0#1)
    (hAgree : csrsAgree32 arg.2.1.1 orig.data.csrs)
    (hEffM : arg.2.2.1.1 = Arch.VexRiscv.PrivMode.machine.toQ)
    (hMT : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 1#1)
    (hNoST : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoMR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hHadExc : (CsrMicroRec.ofQ arg.2.1.2.1).excPipe.hadException = 1#1)
    (hCode : (CsrMicroRec.ofQ arg.2.1.2.1).excPipe.excCode = cause)
    (hTval : (CsrMicroRec.ofQ arg.2.1.2.1).excPipe.excBadAddr = tval)
    (hWbPc : (CsrWbNextInRec.ofQ arg.2.2.2.2.2.2.2.2.1).pc = orig.pc.toBitVec.setWidth 32)
    (hExtIn : (arg.2.2.2.2.2.1 &&& cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32) :
    let f' := (csrTrapNextMod.eval arg).1
    let trapped := mModeTrap orig cause.toNat tval
    csrsAgree32 f' trapped.data.csrs ∧
    trapped.pc =
      Int64.ofBitVec ((hwPackMtvecBase (CsrFileRec.ofQ arg.2.1.1).mTrap).zeroExtend 64) := by
  have hSpec := (csrTrap_eventPatchMerge_spec arg hNoRst hNoWr).2.2.1 hNoMR hNoSR hMT hNoST
  have hIrq := csrTrapNext_irq_proj arg
  generalize csrTrapNextMod.eval arg = st' at hSpec hIrq ⊢
  rcases hSpec with ⟨hPriv', hMst', hSatp', _, hMTrap', _⟩
  rw [hNoRst, hNoWr, hExtIn] at hIrq
  simp only [bv1_zero_and, bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte] at hIrq
  have hMstRec : (CsrFileRec.ofQ st'.1).mstatus =
      { (CsrFileRec.ofQ arg.2.1.1).mstatus with
          mpp := Arch.VexRiscv.PrivMode.machine, mie := 0#1,
          mpie := (CsrFileRec.ofQ arg.2.1.1).mstatus.mie } := by
    have h' := congrArg MstatusStateRec.ofQ hMst'; rw [hEffM] at h'; exact h'
  have hMstTrap :
      let ms := orig.data.csrs.mstatus
      let mie := (ms.ushiftRight 3) &&& 1#32
      let ms' := (ms &&& ~~~0x1888#32) ||| (mie <<< 7) ||| 0x1800#32
      (ms' &&& MSTATUS_WARL_MASK) = hwPackMstatus (CsrFileRec.ofQ st'.1).mstatus ∧
      (ms' &&& ~~~MSTATUS_WARL_MASK) = 0#32 := by
    have hOrigEq : orig.data.csrs.mstatus = hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus :=
      bv32_eq_of_mask_zero hAgree.mstatusEq hAgree.mstatusCanon
    dsimp only; rw [hMstRec, hOrigEq]
    have hClr : ∀ j : Fin 32, (~~~0x1888#32 : BitVec 32).getLsbD j.val =
        !decide (j.val = 3 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12) := by decide
    have hSet : ∀ j : Fin 32, (0x1800#32 : BitVec 32).getLsbD j.val =
        decide (j.val = 11 ∨ j.val = 12) := by decide
    have hBit : ∀ (i : Nat) (hi : i < 32),
        let ms0 := hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus
        (((ms0 &&& ~~~0x1888#32) ||| (((ms0.ushiftRight 3) &&& 1#32) <<< 7)) |||
          0x1800#32).getLsbD i =
        (hwPackMstatus { (CsrFileRec.ofQ arg.2.1.1).mstatus with
          mpp := Arch.VexRiscv.PrivMode.machine, mie := 0#1,
          mpie := (CsrFileRec.ofQ arg.2.1.1).mstatus.mie }).getLsbD i := by
      intro i hi; dsimp only
      rw [hwPackMstatus_bit _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and,
        hClr ⟨i, hi⟩, hSet ⟨i, hi⟩]
      by_cases h7 : i = 7
      · subst h7
        have h3b := hwPackMstatus_bit (CsrFileRec.ofQ arg.2.1.1).mstatus 3 (by decide)
        simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte] at h3b
        simp; simpa using h3b
      · have hSh0 :
            let ms0 := hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus
            (((ms0.ushiftRight 3) &&& 1#32) <<< 7).getLsbD i = false := by
          dsimp only; rw [BitVec.getLsbD_shiftLeft]
          by_cases hlt : i < 7; · simp [hlt]
          · rw [BitVec.getLsbD_and]
            have h1 : (1#32 : BitVec 32).getLsbD (i - 7) = false := by
              change (1 : Nat).testBit (i - 7) = false
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [h1]
        rw [hSh0, Bool.or_false, hwPackMstatus_bit _ i hi]
        by_cases h3 : i = 3; · subst h3; simp
        by_cases h11 : i = 11; · subst h11; simp [asBv2]; rfl
        by_cases h12 : i = 12; · subst h12; simp [asBv2]; rfl
        simp [h3, h7, h11, h12]
    rw [BitVec.eq_of_getLsbD_eq hBit]; exact hwPackMstatus_and_mask _
  have hMTrapRec : (CsrFileRec.ofQ st'.1).mTrap =
      { (CsrFileRec.ofQ arg.2.1.1).mTrap with
          epc := orig.pc.toBitVec.setWidth 32, causeIrq := 0#1,
          causeCode := cause, tval := tval } := by
    have h' := congrArg TrapRegsRec.ofQ hMTrap'
    have hE1 : arg.2.1.2.1.2.2.1.2.2.2.1 = 1#1 := hHadExc
    have hC' : arg.2.1.2.1.2.2.1.2.1 = cause := hCode
    have hT' : arg.2.1.2.1.2.2.1.2.2.1 = tval := hTval
    have hP' : arg.2.2.2.2.2.2.2.2.1.2.2.1 = orig.pc.toBitVec.setWidth 32 := hWbPc
    simp only [TrapRegsRec.ofQ, is1, hE1, hC', hT', hP', bv1_one_ne_zero, ↓reduceIte] at h'
    simpa [CsrFileRec.ofQ, TrapRegsRec.ofQ] using h'
  have hCau : (BitVec.ofNat 32 cause.toNat &&& MCAUSE_WARL_MASK) =
      hwPackMcause (CsrFileRec.ofQ st'.1).mTrap ∧
      (BitVec.ofNat 32 cause.toNat &&& ~~~MCAUSE_WARL_MASK) = 0#32 := by
    rw [hMTrapRec]
    have hM : ∀ j : Fin 32, MCAUSE_WARL_MASK.getLsbD j.val =
        decide (j.val < 4 ∨ j.val = 31) := by decide
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
    · rw [BitVec.getLsbD_and, hM ⟨i, hi⟩, hwPackMcause, hwPackMcause_bit _ _ i hi]
      by_cases h4 : i < 4; · simp [h4, hi]
      · by_cases h31 : i = 31; · subst h31; simp
        · simp [h4, h31]
    · rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hM ⟨i, hi⟩]
      by_cases h4 : i < 4; · simp [h4]
      · simp [h4, hi, BitVec.getLsbD_of_ge cause i (by omega)]
  have hPrivRec : (CsrFileRec.ofQ st'.1).privilege = Arch.VexRiscv.PrivMode.machine := by
    change Arch.VexRiscv.PrivMode.ofQ st'.1.1 = Arch.VexRiscv.PrivMode.machine; rw [hPriv']; rfl
  refine ⟨⟨hPrivRec, by rw [← hAgree.satpZero]; exact congrArg SatpStateRec.ofQ hSatp',
    hMstTrap.1,
    by rw [hwPackMie, hIrq.2.2.2.1, hIrq.2.2.2.2.2.1]; exact hAgree.mieEq,
    by rw [hMTrapRec]; exact hAgree.mtvecBaseEq, by rw [hMTrapRec]; exact hAgree.mtvecEq,
    by rw [hMTrapRec]; exact hAgree.mscratchEq, by rw [hMTrapRec]; rfl, hCau.1,
    by rw [hMTrapRec]; rfl, by rw [hIrq.2.1]; exact hAgree.mimEq,
    by show orig.data.csrs.mip = (_ &&& _); rw [hAgree.mipEq, hExtPrev, hIrq.1, BitVec.zero_and,
         BitVec.zero_and],
    hMstTrap.2, hAgree.mieCanon, hCau.2⟩, ?_⟩
  change Int64.ofBitVec ((orig.data.csrs.mtvec &&& ~~~3#32).zeroExtend 64) = _
  rw [show orig.data.csrs.mtvec &&& ~~~3#32 = hwPackMtvecBase (CsrFileRec.ofQ arg.2.1.1).mTrap
    from hAgree.mtvecBaseEq]

/-- **`MRET` CSR Update Bridge (`bao1x_mret_updates_csrs`):**
Proves single-event `MRET` from `mstatus.mpp = .machine` stays in `.machine`, restores
`mie := mpie`, sets `mpie := 1#1`, preserves `mprv`/`satp`/`mTrap`, and clears `mstatus.mpp :=
.user` (`0#2`, RISC-V Priv Spec §3.1.6.1 when U-mode is implemented). -/
theorem bao1x_mret_updates_csrs (arg : CsrTrapNextIn.interp)
    (hNoRst : arg.1 = 0#1) (hNoWr : csrWrFireOf arg = 0#1)
    (hMppM : (CsrFileRec.ofQ arg.2.1.1).mstatus.mpp = Arch.VexRiscv.PrivMode.machine)
    (hMR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 1#1)
    (hNoSR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMT : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoST : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1) :
    let f  := CsrFileRec.ofQ arg.2.1.1
    let f' := CsrFileRec.ofQ (csrTrapNextMod.eval arg).1
    f'.privilege = Arch.VexRiscv.PrivMode.machine ∧
    f'.mstatus.mie = f.mstatus.mpie ∧ f'.mstatus.mpie = 1#1 ∧
    f'.mstatus.mprv = f.mstatus.mprv ∧ f'.satp = f.satp ∧ f'.mTrap = f.mTrap ∧
    f'.mstatus.mpp = Arch.VexRiscv.PrivMode.user := by
  have hSpec := (csrTrap_eventPatchMerge_spec arg hNoRst hNoWr).1 hMR hNoSR hNoMT hNoST
  generalize csrTrapNextMod.eval arg = st' at hSpec ⊢
  rcases hSpec with ⟨hP, hMst, hSatp, _, hMT, _⟩
  have hMppM' : asBv2 arg.2.1.1.2.1.1 = 3#2 := hwPriv_eq_3_of_ofQ hMppM
  rw [hMppM', show ((3#2 : BitVec 2) != 3#2) = false by decide] at hMst
  simp only [Bool.false_eq_true, ↓reduceIte] at hMst
  have hPrivRec : (CsrFileRec.ofQ st'.1).privilege = Arch.VexRiscv.PrivMode.machine := by
    change Arch.VexRiscv.PrivMode.ofQ st'.1.1 = Arch.VexRiscv.PrivMode.machine
    rw [hP]; exact hMppM
  have hMppU : (CsrFileRec.ofQ st'.1).mstatus.mpp = Arch.VexRiscv.PrivMode.user := by
    change Arch.VexRiscv.PrivMode.ofQ st'.1.2.1.1 = Arch.VexRiscv.PrivMode.user
    rw [congrArg Prod.fst hMst]; rfl
  exact ⟨hPrivRec, congrArg (fun t => t.2.2.1) hMst, congrArg (fun t => t.2.2.2.1) hMst,
    congrArg (fun t => t.2.2.2.2.2.2.2.2.1) hMst, congrArg SatpStateRec.ofQ hSatp,
    congrArg TrapRegsRec.ofQ hMT, hMppU⟩

/-- **Full `MRET` Refinement Against `Kraken.RISCV.Operation.interp .rv32imacM .MRET` (`<= std3`):**
Proves that on any M-mode `MRET` from a post-trap state (`mstatus.mpp = .machine`, 2-byte aligned
`mepc` `epc.getLsbD 0 = false`) with quiet external IRQ pins, live `csrTrapNextMod.eval arg` stays
in `.machine`, clears `mstatus.mpp = .user`, preserves FULL `csrsAgree32` against Kraken's updated
`mstatus` (`(ms &&& ~~~0x1888#32) ||| (mpie <<< 3) ||| 0x80#32`), and agrees identically with
`Operation.interp .rv32imacM .MRET` jumping to hardware's unmasked `csrJumpPc = f.mTrap.epc`
(`f.mTrap.epc &&& ~~~1#32 = f.mTrap.epc`)! -/
theorem bao1x_mret_refines_kraken [Kraken.Labels]
    (arg : CsrTrapNextIn.interp) (p : Std.Rco Int64) (d : MachineData 32)
    (next : MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp : Int64 → MachineData 32 → Kraken.RISCV.Effects 32)
    (hNoRst : arg.1 = 0#1) (hNoWr : csrWrFireOf arg = 0#1)
    (hAgree : csrsAgree32 arg.2.1.1 d.csrs)
    (hMppM : (CsrFileRec.ofQ arg.2.1.1).mstatus.mpp = Arch.VexRiscv.PrivMode.machine)
    (hEpcEven : (CsrFileRec.ofQ arg.2.1.1).mTrap.epc.getLsbD 0 = false)
    (hMR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 1#1)
    (hNoSR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMT : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoST : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hExtIn : (arg.2.2.2.2.2.1 &&& cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32) :
    let f  := CsrFileRec.ofQ arg.2.1.1
    let f' := CsrFileRec.ofQ (csrTrapNextMod.eval arg).1
    let ms := d.csrs.mstatus
    let mpie := (ms.ushiftRight 7) &&& 1#32
    let krCsrs' : Kraken.RISCV.CsrFile 32 :=
      { d.csrs with mstatus := (ms &&& ~~~0x1888#32) ||| (mpie <<< 3) ||| 0x80#32 }
    let d' : MachineData 32 := { d with csrs := krCsrs' }
    let tgt64 : Int64 := Int64.ofBitVec (f.mTrap.epc.zeroExtend 64)
    f'.privilege = Arch.VexRiscv.PrivMode.machine ∧
    f'.mstatus.mpp = Arch.VexRiscv.PrivMode.user ∧
    csrsAgree32 (csrTrapNextMod.eval arg).1 krCsrs' ∧
    (f.mTrap.epc &&& ~~~1#32) = f.mTrap.epc ∧
    Operation.interp .rv32imacM .MRET p d next jmp = jmp tgt64 d' := by
  have hSpec := (csrTrap_eventPatchMerge_spec arg hNoRst hNoWr).1 hMR hNoSR hNoMT hNoST
  have hIrq := csrTrapNext_irq_proj arg
  generalize csrTrapNextMod.eval arg = st' at hSpec hIrq ⊢
  rcases hSpec with ⟨hP, hMst, hSatp, _, hMTrap, _⟩
  rw [hNoRst, hNoWr, hExtIn] at hIrq
  simp only [bv1_zero_and, bv1_zero_ne_zero, Bool.false_eq_true, ↓reduceIte] at hIrq
  have hMppM' : asBv2 arg.2.1.1.2.1.1 = 3#2 := hwPriv_eq_3_of_ofQ hMppM
  rw [hMppM', show ((3#2 : BitVec 2) != 3#2) = false by decide] at hMst
  simp only [Bool.false_eq_true, ↓reduceIte] at hMst
  have hPrivRec : (CsrFileRec.ofQ st'.1).privilege = Arch.VexRiscv.PrivMode.machine := by
    change Arch.VexRiscv.PrivMode.ofQ st'.1.1 = Arch.VexRiscv.PrivMode.machine
    rw [hP]; exact hMppM
  have hMstRec : (CsrFileRec.ofQ st'.1).mstatus =
      { (CsrFileRec.ofQ arg.2.1.1).mstatus with
          mpp := Arch.VexRiscv.PrivMode.user,
          mie := (CsrFileRec.ofQ arg.2.1.1).mstatus.mpie,
          mpie := 1#1 } :=
    congrArg MstatusStateRec.ofQ hMst
  have hMppU : (CsrFileRec.ofQ st'.1).mstatus.mpp = Arch.VexRiscv.PrivMode.user := by
    rw [hMstRec]
  have hOrigEq : d.csrs.mstatus = hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus :=
    bv32_eq_of_mask_zero hAgree.mstatusEq hAgree.mstatusCanon
  have hMstMret :
      let ms := d.csrs.mstatus
      let mpie := (ms.ushiftRight 7) &&& 1#32
      let ms' := (ms &&& ~~~0x1888#32) ||| (mpie <<< 3) ||| 0x80#32
      (ms' &&& MSTATUS_WARL_MASK) = hwPackMstatus (CsrFileRec.ofQ st'.1).mstatus ∧
      (ms' &&& ~~~MSTATUS_WARL_MASK) = 0#32 := by
    dsimp only; rw [hMstRec, hOrigEq]
    have hClr : ∀ j : Fin 32, (~~~0x1888#32 : BitVec 32).getLsbD j.val =
        !decide (j.val = 3 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12) := by decide
    have hSet : ∀ j : Fin 32, (0x80#32 : BitVec 32).getLsbD j.val =
        decide (j.val = 7) := by decide
    have hBit : ∀ (i : Nat) (hi : i < 32),
        let ms0 := hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus
        (((ms0 &&& ~~~0x1888#32) ||| (((ms0.ushiftRight 7) &&& 1#32) <<< 3)) |||
          0x80#32).getLsbD i =
        (hwPackMstatus { (CsrFileRec.ofQ arg.2.1.1).mstatus with
          mpp := Arch.VexRiscv.PrivMode.user,
          mie := (CsrFileRec.ofQ arg.2.1.1).mstatus.mpie,
          mpie := 1#1 }).getLsbD i := by
      intro i hi; dsimp only
      rw [hwPackMstatus_bit _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_and,
        hClr ⟨i, hi⟩, hSet ⟨i, hi⟩]
      by_cases h3 : i = 3
      · subst h3
        have h7b := hwPackMstatus_bit (CsrFileRec.ofQ arg.2.1.1).mstatus 7 (by decide)
        simp only [show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 3 by decide,
          show (7 : Nat) ≠ 5 by decide, ↓reduceIte] at h7b
        simp; simpa using h7b
      · have hSh0 :
            let ms0 := hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus
            (((ms0.ushiftRight 7) &&& 1#32) <<< 3).getLsbD i = false := by
          dsimp only; rw [BitVec.getLsbD_shiftLeft]
          by_cases hlt : i < 3; · simp [hlt]
          · rw [BitVec.getLsbD_and]
            have h1 : (1#32 : BitVec 32).getLsbD (i - 3) = false := by
              change (1 : Nat).testBit (i - 3) = false
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [h1]
        rw [hSh0, Bool.or_false, hwPackMstatus_bit _ i hi]
        by_cases h7 : i = 7; · subst h7; simp
        by_cases h11 : i = 11; · subst h11; simp [asBv2]; rfl
        by_cases h12 : i = 12; · subst h12; simp [asBv2]; rfl
        simp [h3, h7, h11, h12]
    rw [BitVec.eq_of_getLsbD_eq hBit]; exact hwPackMstatus_and_mask _
  have hMTrapRec : (CsrFileRec.ofQ st'.1).mTrap = (CsrFileRec.ofQ arg.2.1.1).mTrap :=
    congrArg TrapRegsRec.ofQ hMTrap
  have hAgree' : csrsAgree32 st'.1
      { d.csrs with
          mstatus := (d.csrs.mstatus &&& ~~~0x1888#32) |||
            (((d.csrs.mstatus.ushiftRight 7) &&& 1#32) <<< 3) ||| 0x80#32 } :=
    ⟨hPrivRec, by rw [← hAgree.satpZero]; exact congrArg SatpStateRec.ofQ hSatp,
     hMstMret.1,
     by rw [hwPackMie, hIrq.2.2.2.1, hIrq.2.2.2.2.2.1]; exact hAgree.mieEq,
     by rw [hMTrapRec]; exact hAgree.mtvecBaseEq, by rw [hMTrapRec]; exact hAgree.mtvecEq,
     by rw [hMTrapRec]; exact hAgree.mscratchEq, by rw [hMTrapRec]; exact hAgree.mepcEq,
     by rw [hMTrapRec]; exact hAgree.mcauseEq, by rw [hMTrapRec]; exact hAgree.mtvalEq,
     by rw [hIrq.2.1]; exact hAgree.mimEq,
     by show d.csrs.mip = (_ &&& _); rw [hAgree.mipEq, hExtPrev, hIrq.1, BitVec.zero_and,
          BitVec.zero_and],
     hMstMret.2, hAgree.mieCanon, hAgree.mcauseCanon⟩
  have hEpcMask : (CsrFileRec.ofQ arg.2.1.1).mTrap.epc &&& ~~~1#32 =
      (CsrFileRec.ofQ arg.2.1.1).mTrap.epc := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    cases i with
    | zero => rw [hEpcEven, Bool.false_and]
    | succ k =>
      have h1f : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
        change (1 : Nat).testBit (k + 1) = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [BitVec.getLsbD_not, decide_eq_true hi, h1f, Bool.not_false, Bool.and_true, Bool.and_true]
  have hMpp3 : ((d.csrs.mstatus.ushiftRight 11) &&& 3#32) = 3#32 := by
    rw [hOrigEq]
    have h11 := hwPackMstatus_bit (CsrFileRec.ofQ arg.2.1.1).mstatus 11 (by decide)
    have h12 := hwPackMstatus_bit (CsrFileRec.ofQ arg.2.1.1).mstatus 12 (by decide)
    simp only [show (11 : Nat) ≠ 1 by decide, show (11 : Nat) ≠ 3 by decide,
      show (11 : Nat) ≠ 5 by decide, show (11 : Nat) ≠ 7 by decide, show (11 : Nat) ≠ 8 by decide,
      show (12 : Nat) ≠ 1 by decide, show (12 : Nat) ≠ 3 by decide, show (12 : Nat) ≠ 5 by decide,
      show (12 : Nat) ≠ 7 by decide, show (12 : Nat) ≠ 8 by decide, show (12 : Nat) ≠ 11 by decide,
      ↓reduceIte, hMppM] at h11 h12
    generalize hwPackMstatus (CsrFileRec.ofQ arg.2.1.1).mstatus = w at h11 h12 ⊢
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    change ((w >>> 11).getLsbD i && (3#32).getLsbD i) = (3#32).getLsbD i
    rw [BitVec.getLsbD_ushiftRight]
    cases i with
    | zero => change w.getLsbD 11 && true = true; rw [h11]; rfl
    | succ k =>
      cases k with
      | zero => change w.getLsbD 12 && true = true; rw [h12]; rfl
      | succ m =>
        have h3f : (3#32 : BitVec 32).getLsbD (m + 2) = false := by
          change (3 : Nat).testBit (m + 2) = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h3f, Bool.and_false]
  refine ⟨hPrivRec, hMppU, hAgree', hEpcMask, ?_⟩
  dsimp only [Operation.interp, Config.rv32imacM, Config.bits, Xlen.bits]
  rw [hMpp3, show ((3#32 : BitVec 32) != 3#32) = false by decide,
    hAgree.mepcEq, hEpcMask]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## 7. Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.csrTrapEarly_readWord_eq_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms csrTrapEarly_readWord_eq_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.csrRmw_tracked_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms csrRmw_tracked_eq

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.irqArb_zero_of_noActiveIrq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms irqArb_zero_of_noActiveIrq

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_csr_step_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_csr_step_refines_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.csrsAgree32_boot0_irq_enabled'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms csrsAgree32_boot0_irq_enabled

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mModeTrap_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mModeTrap_refines_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mret_updates_csrs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mret_updates_csrs

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mret_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mret_refines_kraken

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
