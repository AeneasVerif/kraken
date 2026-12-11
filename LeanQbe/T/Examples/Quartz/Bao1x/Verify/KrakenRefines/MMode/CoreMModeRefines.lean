/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.CoreCsrBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.CoreBoot0OpsBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.MmioFabricBridge
import Kraken.RISCV.CTByteSem
import Kraken.RISCV.Regs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Unified Baochip-1x M-Mode Core Refinement (`CoreMModeRefines`, `<= std3`)

Composes Milestone 2A (`CoreCsrBridge`, `CoreBoot0OpsBridge`, `MmioFabricBridge`) and Milestone 3
(`WbToKraken`, `CoreCpuStepView`) with ZERO direct `Core.stepCpuAclk` peeling:
1. **`MModeStepView` (`stepCpuAclk_mmodeView`):** Projects all 5 M-mode hooks (`decomp`, `csrTrap`,
   `icacheFlush`, `dcacheFlush`/`amoAlu`, `dbusAxi` IO-vs-M2 split) from `CoreCpuStepView`.
2. **Per-Class `MmioByteStep .rv32imacM` Bridges:** Zicsr (6 ops × 9 CSRs), `MRET`, synchronous
   `mModeTrap`, 16-bit RVC (`+2` PC), M0/M1 IO `LW`/`SW`, `FENCE_I`/`CFLUSH_D_L1`, M2 `AMO_W`, M3.
3. **Unified Step & Trace Refinement (`Bao1xCoreMModeRel`, `bao1xCore_mmode_step_refines_kraken`,
   `bao1xCore_mmode_trace_refines_kraken`):** Every step stutters or advances `MmioByteStep` +1.
4. **Zero-Hypothesis Non-Vacuity (`coreMModeRefines_nonvacuous`):** Concrete live 2-cycle (`n=2`,
   `k=2`) Boot0-entry trace (`cflush.d.l1` + `jal x0, +0x300`) plus live `.rv32imStutter`. -/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch Soc.AddrMap Soc.AxiTypes VexRiscv VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel KrakenRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
  DecodeSpecs CoreStageSpecs CacheSpecs DebugSpecs CsrMmuSpecs RtlBridgeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete CoreRefinesStep

/-! ## 0. Private BitVec, `MmioByteStep`, & `CsrTrap` Preservation Helpers -/
local macro "qdsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dsimp only [$ts,*, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
    QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse, QFns.interp])
public abbrev pc64 (x : BitVec 32) : Int64 := Int64.ofBitVec (x.zeroExtend 64)
private theorem pc64_toNat' (x : BitVec 32) : (pc64 x).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
private theorem pc64_setWidth32' (x : BitVec 32) : (pc64 x).toBitVec.setWidth 32 = x :=
  BitVec.eq_of_toNat_eq (by
    rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt])
private theorem extract01_even_iff (pc : BitVec 32) :
    pc.extractLsb' 0 1 = 0#1 ↔ pc.toNat % 2 = 0 :=
  ⟨fun h => by simpa [BitVec.extractLsb'_toNat] using congrArg BitVec.toNat h,
   fun h => BitVec.eq_of_toNat_eq (by simpa [BitVec.extractLsb'_toNat] using h)⟩
private theorem pcAligned2_and_not1 (x : BitVec 32) : pcAligned2 (x &&& ~~~1#32) := by
  rw [pcAligned2]; apply BitVec.eq_of_getLsbD_eq; intro i hi; obtain rfl : i = 0 := (by omega); simp
private theorem pcAligned2_and_not3 (x : BitVec 32) : pcAligned2 (x &&& ~~~3#32) := by
  rw [pcAligned2]; apply BitVec.eq_of_getLsbD_eq; intro i hi; obtain rfl : i = 0 := (by omega); simp
private theorem regFileWrite_at_x0 (regs : Fin 32 → BitVec 32) (rd : Fin 32) (v : BitVec 32) :
    regFileWrite regs rd v ⟨0, by decide⟩ = regs ⟨0, by decide⟩ := by
  unfold regFileWrite; split; · next h => exact absurd (congrArg Fin.val h.1.symm) h.2
  · rfl
private theorem regsAgree32_set_m {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) (r : Reg) (v : BitVec 32) :
    regsAgree32 (regFileWrite regs r.toFin v) (kr.set r v) := by
  intro r'; rw [RegFile.get_set, regFileWrite]
  have hNz : (r ≠ .x0) ↔ (r.toFin.val ≠ 0) := by cases r <;> decide
  by_cases hr : r' = r
  · rcases hr with rfl; by_cases h0 : r' = .x0
    · subst h0; simp [h .x0, show Reg.x0.toFin = 0 by decide]
    · simp [h0, hNz.mp h0]
  · simp [Ne.symm hr, show r'.toFin ≠ r.toFin from fun e => hr (Reg.toFin_inj.mp e), h r']
private theorem evalEffectsMmio_require_read {w : Nat} (priv : Kraken.RISCV.PrivMode)
    (env : MmioEnv w) (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    (a sz : BitVec w) (k : Unit → Effects w) (uC : Nat) :
    evalEffectsMmio priv env orig tick log (Kraken.require_access .require_read_access a sz k) uC =
      evalEffectsMmio priv env orig tick log (k ()) uC := by
  dsimp only [Kraken.require_access]; split <;> rfl
private theorem evalEffectsMmio_require_write {w : Nat} (priv : Kraken.RISCV.PrivMode)
    (env : MmioEnv w) (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    (a sz : BitVec w) (k : Unit → Effects w) (uC : Nat) :
    evalEffectsMmio priv env orig tick log (Kraken.require_access .require_write_access a sz k) uC =
      evalEffectsMmio priv env orig tick log (k ()) uC := by
  dsimp only [Kraken.require_access]; split <;> rfl
private theorem stepB_eq_execDecoded_of_fetchDecode {img : ByteArray} {baseAddr : BitVec 32}
    {st : MachineState 32} {len : Nat} {ins : Instr}
    (hFd : fetchDecode .rv32imacM img baseAddr st.pc = some (len, ins)) :
    pcInImage baseAddr img.size st.pc ∧ (len = 2 ∨ len = 4) ∧
    stepB .rv32imacM img baseAddr st .done = execDecoded .rv32imacM st len ins .done := by
  unfold fetchDecode at hFd; unfold stepB
  by_cases hIn : pcInImage baseAddr img.size st.pc
  · refine ⟨hIn, ?_⟩; simp only [hIn, ↓reduceIte] at hFd ⊢
    by_cases hAl : st.pc.toUInt64.toNat % Config.rv32imacM.ialign = 0
    · simp only [hAl, ↓reduceIte] at hFd ⊢
      by_cases h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hFd ⊢
        by_cases h32 : ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2
            == 3#2) = true
        · simp only [h32, ↓reduceIte] at hFd ⊢
          by_cases h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hFd ⊢
            cases hD : decode32 Config.rv32imacM.xlen
                (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hD] at hFd; cases hFd
            | some i => rw [hD] at hFd; cases hFd; exact ⟨Or.inr rfl, rfl⟩
          · simp only [h4, ↓reduceIte] at hFd; cases hFd
        · simp only [h32, Config.rv32imacM] at hFd ⊢
          cases hD : decode16 .RV32 (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
          | none => rw [hD] at hFd; cases hFd
          | some i => rw [hD] at hFd; cases hFd; exact ⟨Or.inl rfl, rfl⟩
      · simp only [h2, ↓reduceIte] at hFd; cases hFd
    · simp only [hAl, ↓reduceIte] at hFd; cases hFd
  · simp only [hIn, ↓reduceIte] at hFd; cases hFd
private theorem mmioByteStep_of_fetch32_all {img : ByteArray} {baseAddr pc w : BitVec 32}
    {env : MmioEnv 32} {ms : MmioState 32} {ins : Instr} {mach' : MachineState 32}
    (hM2 : InM2Aperture baseAddr img.size) (hPcEq : ms.mach.pc = pc64 pc) (hAl2 : pcAligned2 pc)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = w) (hDec : decode32 .RV32 w = some ins)
    (hExec : (execDecoded .rv32imacM (withExtMip env ms) 4 ins .done).All (fun s => s = mach')) :
    MmioByteStep .rv32imacM img baseAddr env ms
      { mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 } := by
  have hPcNat : ms.mach.pc.toUInt64.toNat = pc.toNat := by rw [hPcEq, pc64_toNat']
  have hIn : pcInImage baseAddr img.size ms.mach.pc := by
    unfold pcInImage; rw [hPcNat]; have := hM2.no_wrap; exact ⟨by omega, hLo, by omega⟩
  have hAl : ms.mach.pc.toUInt64.toNat % Config.rv32imacM.ialign = 0 :=
    hPcNat.symm ▸ (extract01_even_iff pc).mp hAl2
  let stIn := withExtMip env ms
  have hS1 : byteStep1 .rv32imacM img baseAddr stIn (fun s => s = mach') :=
    byteStep1_of_fetch32 hIn hAl (hPcNat.symm ▸ h4) (by rw [hPcNat, hImgW]; exact hDec) hExec
  obtain ⟨ks', hEv, hEq⟩ := evalEffectsMmio_of_all Config.rv32imacM.priv env stIn ms.tick
    ms.mmioLog (unalignedCauseOfStep .rv32imacM img baseAddr stIn.pc) hS1
    (CT.stepB_deterministic .rv32imacM img baseAddr stIn)
  subst hEq; exact ⟨hIn, by dsimp only; rw [hEv]⟩
private theorem csrTrapNext_irq_noWr (arg : CsrTrap.CsrTrapNextIn.interp) (hNoRst : arg.1 = 0#1)
    (hNoWr : csrWrFireOf arg = 0#1) (hExtIn : (arg.2.2.2.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrTrap.CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32) :
    let ic := (CsrTrap.CsrFileRec.ofQ arg.2.1.1).irqCsrs
    let ic' := (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).irqCsrs
    ic'.extIrqPending = 0#32 ∧ ic'.mExtIrqMask = ic.mExtIrqMask ∧ ic'.sExtIrqMask = ic.sExtIrqMask ∧
    ic'.mie = ic.mie ∧ ic'.sie = ic.sie ∧ ic'.mip = 0#3 ∧
    ic'.sip = BitVec.cast (by decide : 1 + 3 = 4) (0#1 ++ ic.sip.extractLsb' 0 3) := by
  have hRaw :
      let cf := arg.2.1.1; let oh := arg.2.1.2.1.2.2.2.1; let ic := cf.2.2.2.2.2.2.1
      let wr := csrWrFireOf arg; let wdata := arg.2.2.2.1.1; let r := arg.1
      let w159 := BitVec.cast (by decide : 1 + (1 + 1) = 3)
        (wdata.extractLsb' 9 1 ++ (wdata.extractLsb' 5 1 ++ wdata.extractLsb' 1 1))
      let w37b := BitVec.cast (by decide : 1 + (1 + 1) = 3)
        (wdata.extractLsb' 11 1 ++ (wdata.extractLsb' 7 1 ++ wdata.extractLsb' 3 1))
      let ic' := (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).irqCsrs
      ic'.extIrqPending = (arg.2.2.2.2.2.1 &&& CsrTrap.cpuIrqPinMask) ∧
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
  dsimp only at hRaw ⊢; rw [hNoRst, hNoWr, hExtIn] at hRaw
  rw [show arg.2.1.1.2.2.2.2.2.2.1.1 = 0#32 from hExtPrev] at hRaw
  simp only [show (0#1 != 0#1) = false by decide, BitVec.zero_and,
    show (0#32 == 0#32) = true by decide, show BitVec.ofBool true = 1#1 by decide,
    show (1#1 == 0#1) = false by decide, show BitVec.ofBool false = 0#1 by decide,
    Bool.false_eq_true, ↓reduceIte] at hRaw
  exact ⟨hRaw.1, hRaw.2.1, hRaw.2.2.1, hRaw.2.2.2.1, hRaw.2.2.2.2.2.1, hRaw.2.2.2.2.1,
    hRaw.2.2.2.2.2.2⟩
private theorem csrTrapNext_mTrap_raw (arg : CsrTrap.CsrTrapNextIn.interp) :
    let cf := arg.2.1.1; let cm := arg.2.1.2.1; let mt := cf.2.2.2.2.1
    let oh := cm.2.2.2.1; let ep := cm.2.2.1; let pi := cm.1
    let mTrapE := arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1; let wr := csrWrFireOf arg
    let wdata := arg.2.2.2.1.1; let r := arg.1; let wbPc := arg.2.2.2.2.2.2.2.2.1.2.2.1
    let trapCode4 := if (ep.2.2.2.1 != 0#1) = true then ep.2.1
      else BitVec.cast (by decide : 3 + 1 = 4) (asBv3 pi.2.2.1 ++ 1#1)
    (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.1 =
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
       if ((wr &&& oh.extractLsb' 15 1) != 0#1) = true then wdata else mt.2.2.2.2.2.2.1, ()) := rfl
private theorem csrTrapNext_noEvent_preserves_agree_and_noIrq (arg : CsrTrap.CsrTrapNextIn.interp)
    (kr : Kraken.RISCV.CsrFile 32) (hNoRst : arg.1 = 0#1) (hNoWr : csrWrFireOf arg = 0#1)
    (hAgree : csrsAgree32 arg.2.1.1 kr) (hNoIrq : NoActiveIrq arg.2.1)
    (hNoTrap : let wt := arg.2.2.1.2.2.2.2.2.2.2.1
      wt.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.2.1 = 0#1)
    (hExtIn : (arg.2.2.2.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrTrap.CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32)
    (hPending0 : (CsrTrap.CsrMicroRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).2.1).pendingIrq.valid =
      0#1) :
    csrsAgree32 (CsrTrap.csrTrapNextMod.eval arg).1 kr ∧
    NoActiveIrq (CsrTrap.csrTrapNextMod.eval arg) := by
  have hFile := csrTrapNext_file_noEvent arg hNoRst hNoWr hNoTrap.2.2.1 hNoTrap.2.2.2
    hNoTrap.1 hNoTrap.2.1
  have hMT : (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).mTrap =
      (CsrTrap.CsrFileRec.ofQ arg.2.1.1).mTrap := by
    have hRaw := csrTrapNext_mTrap_raw arg
    dsimp only at hRaw; rw [hNoRst, hNoWr, hNoTrap.1] at hRaw
    simp only [bv1_zero_and, show (0#1 != 0#1) = false by decide, Bool.false_eq_true,
      ↓reduceIte] at hRaw
    exact congrArg CsrTrap.TrapRegsRec.ofQ hRaw
  have hIrq := csrTrapNext_irq_noWr arg hNoRst hNoWr hExtIn hExtPrev
  have hPriv : (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).privilege =
      Arch.VexRiscv.PrivMode.machine := by
    change Arch.VexRiscv.PrivMode.ofQ (CsrTrap.csrTrapNextMod.eval arg).1.1 = _
    rw [hFile.1]; exact hAgree.privM
  have hMst : (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).mstatus =
      (CsrTrap.CsrFileRec.ofQ arg.2.1.1).mstatus := congrArg CsrTrap.MstatusStateRec.ofQ hFile.2.1
  have hSatp : (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).satp =
      (CsrTrap.CsrFileRec.ofQ arg.2.1.1).satp := congrArg CsrTrap.SatpStateRec.ofQ hFile.2.2.1
  have hSip0' : (CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1).irqCsrs.sip = 0#4 := by
    rw [hIrq.2.2.2.2.2.2, hNoIrq.sipZero]; decide
  refine ⟨⟨hPriv, by rw [hSatp]; exact hAgree.satpZero, by rw [hMst]; exact hAgree.mstatusEq,
    by rw [hwPackMie, hIrq.2.2.2.1, hIrq.2.2.2.2.1]; exact hAgree.mieEq,
    by rw [hMT]; exact hAgree.mtvecBaseEq, by rw [hMT]; exact hAgree.mtvecEq,
    by rw [hMT]; exact hAgree.mscratchEq, by rw [hMT]; exact hAgree.mepcEq,
    by rw [hMT]; exact hAgree.mcauseEq, by rw [hMT]; exact hAgree.mtvalEq,
    by rw [hIrq.2.1]; exact hAgree.mimEq,
    by rw [hIrq.1, BitVec.zero_and, hAgree.mipEq, hExtPrev, BitVec.zero_and],
    hAgree.mstatusCanon, hAgree.mieCanon, hAgree.mcauseCanon⟩,
    ⟨hPriv, hPending0, Or.inl (by rw [hIrq.1, BitVec.zero_and]),
     Or.inr (by rw [hIrq.2.2.2.2.2.1, BitVec.zero_and]),
     by rw [hIrq.2.2.2.2.2.1]; decide, by rw [hIrq.2.2.1]; exact hNoIrq.sExtMaskZero, hSip0'⟩⟩

public section
/-- Quiet external-IRQ refresh helper: when `extIrqPending = 0#32` and `newMip = 0#32`,
`{ kr with mip := newMip } = kr` and `csrsAgree32` is preserved verbatim. -/
theorem csrsAgree32_withExtMip_of_quiet {hw : CsrTrap.CsrFile.interp}
    {kr : Kraken.RISCV.CsrFile 32} {newMip : BitVec 32} (hAgree : csrsAgree32 hw kr)
    (hExt0 : (CsrTrap.CsrFileRec.ofQ hw).irqCsrs.extIrqPending = 0#32) (hMip0 : newMip = 0#32) :
    { kr with mip := newMip } = kr ∧ csrsAgree32 hw { kr with mip := newMip } := by
  have hOld : kr.mip = 0#32 := by rw [hAgree.mipEq, hExt0, BitVec.zero_and]
  have hEq : { kr with mip := newMip } = kr := by cases kr; simp_all
  exact ⟨hEq, hEq ▸ hAgree⟩

/-! ## 1. `CoreCpuStepView` M-Mode Hook Projection (`MModeStepView`) & IO-vs-M2 Split -/
/-- **O(N) DAG-Preserving M-Mode Core Hook View (`MModeStepViewAt`):**
Projects the 5 M-mode hooks (`decomp`, `csrTrap`, `icacheFlush`, `dcacheFlush`/`amoAlu`,
`dbusAxi` IO-vs-M2 split) directly from `CoreCpuStepView.stepCpuAclk_canonView` with ZERO direct
`Core.stepCpuAclk` peeling. -/
structure MModeStepViewAt (st : CpuAclkState.interp) (inp : CpuAclkIn.interp)
    (cpuN : CpuAclkState.interp) (coreO : VexCoreOut.interp) where
  stitch : Fetch.RvcStitchOut.interp
  dec : Decode.Rv32Decoded.interp
  dIn : Fetch.DecompStepIn.interp
  srcOut : AluBranchShift.SrcOut.qtype.interp
  exAluOut : BitVec 32
  exBrOut : AluBranchShift.BranchOut.qtype.interp
  memRfComb : BitVec 32
  csrEIn : CsrTrap.CsrTrapEarlyIn.interp
  csrEarly : CsrTrap.CsrTrapEarlyOut.interp
  csrRmw : CsrTrap.CsrRmwOut.interp
  csrNextIn : CsrTrap.CsrTrapNextIn.interp
  icMmu : ICache.ICacheMmuLatch.interp
  icRes : ICache.ICacheLookupOut.interp
  icFlush : BitVec 1
  icNextIn : ICache.ICacheNextModIn.interp
  dcWbValid : BitVec 1
  dcComb : DataCache.DCacheWbCombOut.interp
  dcIn : DataCache.DCacheNextIn.interp
  wbOut : RegFile.WbStageOut.interp
  wbCommit : PipeArb.WbCommit.interp
  forceDp : BitVec 1
  ptwShare : BitVec 1
  axiOut : DbusAxi.DbusAxiOut.interp
  axiNextIn : DbusAxi.DbusAxiIn.interp
  hDecomp :
    cpuDecomp cpuN = (Fetch.qDecompStep.stepFn (cpuDecomp st) (inp.1, inp.2.1, dIn, ())).1 ∧
    dec = Decode.rv32Decode.eval stitch.2.2.2.2.2.2.2.1 ∧
    dIn.1 = icRes.2.2.1 ∧ dIn.2.2.2.2.2.2.2.2.1 = stitch.1 ∧
    dIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.1 ∧
    dIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = stitch.2.2.2.2.2.2.1 ∧
    (let ex := StageRegs.ExStageRec.ofQ (cpuStages st).1
     let mem := StageRegs.MemStageRec.ofQ (cpuStages st).2.1
     srcOut = evalQFns AluBranchShift.srcPluginFn (ex.isRvc, ex.rs1, ex.rs2, ex.pc,
       ex.inst.extractLsb' 7 25, ex.ctrl.src1Ctrl, ex.ctrl.src2Ctrl, ex.ctrl.src2ForceZero,
       ex.ctrl.srcLessUns, ex.ctrl.srcUseSubLess, ()) ∧
     exAluOut = evalQFns AluBranchShift.intAluFn (ex.ctrl.aluCtrl, ex.ctrl.aluBwCtrl, srcOut, ()) ∧
     exBrOut = evalQFns AluBranchShift.branchUnitFn (ex.ctrl.branchCtrl, ex.ctrl.predBranched,
       ex.isRvc, ex.rs1, ex.pc.extractLsb' 1 31, ex.inst.extractLsb' 7 25, srcOut, ()) ∧
     memRfComb = evalQFns AluBranchShift.memResultMuxFn (mem.valid, mem.ctrl.shiftCtrl,
       mem.ctrl.isDiv, mem.ctrl.isCsr, mem.shiftRight, mem.rfData, (cpuMulDiv st).1.2.2.1,
       csrEarly.2.2.2.2.1, ()))
  hCsrTrap :
    csrEarly = CsrTrap.csrTrapEarlyMod.eval csrEIn ∧ csrEIn.1 = cpuCsrTrap st ∧
    csrEIn.2.2.2.2.1 = ((cpuStages st).2.2.1.1, (cpuStages st).2.2.1.2.2.2.1.2.2.2.1,
      dcComb.1.2.2.2.2.2.2.2.2.2.2.1, (cpuStages st).2.2.1.2.2.2.1.1, (cpuStages st).2.2.1.2.2.1.1,
      dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
    csrRmw = CsrTrap.csrRmwMod.eval ((cpuCsrTrap st).2.1.2.2.2.1,
      (cpuCsrTrap st).1.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1.extractLsb' 2 1, csrEarly.2.2.2.1, srcOut.1,
      (cpuStages st).1.2.2.1.extractLsb' 12 2, ()) ∧
    cpuCsrTrap cpuN = CsrTrap.csrTrapNextMod.eval csrNextIn ∧
    csrNextIn.1 = inp.1 ∧ csrNextIn.2.1 = cpuCsrTrap st ∧ csrNextIn.2.2.1 = csrEarly ∧
    csrNextIn.2.2.2.1 = csrRmw ∧ csrNextIn.2.2.2.2.2.1 = inp.2.2.1 ∧
    csrNextIn.2.2.2.2.2.2.2.1 = ((cpuStages st).1.1, (cpuStages st).1.2.2.2.2.1.1.2.2.1,
      (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.1, (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.1,
      (cpuStages st).1.2.2.2.2.1.1.1.1, (cpuStages st).1.2.2.1, ()) ∧
    csrNextIn.2.2.2.2.2.2.2.2.1 = ((cpuStages st).2.2.1.1,
      (cpuStages st).2.2.1.2.2.2.1.2.2.2.2.2.1, (cpuStages st).2.2.1.2.1,
      (cpuStages st).2.2.1.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.1, dcComb.1.2.2.2.2.2.2.2.1, ()) ∧
    qget(coreO.privilege) = csrEarly.1 ∧ qget(coreO.inWfi) = csrEarly.2.2.1
  hICache :
    icRes = evalQFns ICache.icacheLookupFn (cpuICache st, 0#1, (cpuFetch st).2.2.1, icMmu,
      inp.2.2.2.2.2.1.1, inp.2.2.2.2.2.1.2.1, ()) ∧
    icFlush = (stitch.2.2.2.2.2.1 &&& DecodeSpecs.isFenceI stitch.2.2.2.2.2.2.2.1) ∧
    cpuICache cpuN = (evalQFns ICache.icacheNextFn icNextIn).1 ∧
    icNextIn.1 = inp.1 ∧ icNextIn.2.1 = cpuICache st ∧ icNextIn.2.2.2.2.1.1 = icFlush ∧
    qget(coreO.sramCmd.icacheBanks) = (evalQFns ICache.icacheNextFn icNextIn).2.1 ∧
    qget(coreO.sramCmd.icacheTags) = (evalQFns ICache.icacheNextFn icNextIn).2.2
  hDCache :
    dcWbValid = (((cpuStages st).2.2.1.1 &&& (cpuStages st).2.2.1.2.2.2.1.2.2.2.1) |||
      (cpuStages st).2.2.2.1.2.1) ∧
    dcComb = DataCache.dcacheWbCombMod.eval (cpuDCache st, dcWbValid,
      (cpuStages st).2.2.1.2.2.2.2.2.1, axiOut.1, axiOut.2.1.1, axiOut.2.1.2.2.1,
      axiOut.2.1.2.1, ()) ∧
    cpuDCache cpuN = (DataCache.dcacheNextMod.eval dcIn).1 ∧
    dcIn.1 = inp.1 ∧ dcIn.2.1 = cpuDCache st ∧ dcIn.2.2.1 = dcComb.2.2.1 ∧
    dcIn.2.2.2.2.2.2.1.1 = ((cpuStages st).1.1 &&&
      (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (forceDp = 0#1 → ptwShare = 0#1 →
      dcIn.2.2.2.1 = (((cpuStages st).1.1 &&& (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.1),
        srcOut.2.2.1.extractLsb' 0 12,
        ((cpuStages st).1.2.2.2.2.1.1.1.2.2.2.2.2.1, (cpuStages st).1.2.2.1.extractLsb' 12 2,
         (cpuStages st).1.2.2.2.2.1.1.1.2.2.2.2.1,
         (cpuStages st).1.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         ((cpuStages st).1.2.2.1.extractLsb' 27 5).extractLsb' 0 1,
         ((cpuStages st).1.2.2.1.extractLsb' 27 5).extractLsb' 2 3, ()), ())) ∧
    wbCommit = coreWbCommit st ∧
    cpuRegFile cpuN = (RegFile.qRegFileNext.stepFn (cpuRegFile st)
      (inp.1, (cpuStages st).2.2.1.2.2.1.2.2.1, wbOut.1, wbOut.2.2.2.2.1, ())).1 ∧
    qget(coreO.sramCmd.dcache) = (DataCache.dcacheNextMod.eval dcIn).2.1
  hDbusAxi :
    axiOut = DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st) ∧ qget(coreO.dbusAxi) = axiOut ∧
    cpuDbusAxi cpuN = DbusAxi.dbusAxiNext.eval (inp.1, (cpuDbusAxi st, axiNextIn)) ∧
    axiNextIn.1 = dcComb.2.1.1 ∧
    axiNextIn.2.1 = (dcComb.2.1.2.1, dcComb.2.1.2.2.2.1, dcComb.2.1.2.2.2.2.1,
      dcComb.2.1.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.1, dcComb.2.1.2.2.2.2.2.2.2.1, ())
/-- `MModeStepViewAt` instantiated at live `CoreBridge.cpuAclkStepFn st inp`. -/
abbrev MModeStepView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :=
  MModeStepViewAt st inp (cpuAclkStepFn st inp).1 (cpuAclkStepFn st inp).2
/-- **Canonical M-Mode Hook Projection (`stepCpuAclk_mmodeView`):**
Projects all 5 M-mode hooks (`decomp`, `csrTrap`, `icacheFlush`, `dcacheFlush`/`amoAlu`,
`dbusAxi` IO-vs-M2 split) directly from `CoreCpuStepView.stepCpuAclk_canonView`. -/
theorem stepCpuAclk_mmodeView (st : CpuAclkState.interp) (inp : CpuAclkIn.interp) :
    Nonempty (MModeStepView st inp) := by
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView st inp
  rcases v.hW1 with ⟨hAxiOut, hDcWbV, hDcComb, hCsrEarly, hCsrEIn, _, _⟩
  rcases v.hW2 with ⟨_, hIcRes, _, _, hDec, hIcFlush, _⟩
  rcases v.hDp2 with ⟨hSrc, hAlu, hBr, _, _, hRmw, hMemRf⟩
  rcases v.hW3 with ⟨hWbCom, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases v.hW4Front with ⟨_, hDecN, hIcN, _, hDIn, hIcNextIn⟩
  rcases v.hW4Pipe with ⟨_, _, _, hRfN, _, _⟩
  rcases v.hW4PrivMem with ⟨hCsrN, hCsrNextIn, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hDcN, hDcIn1, hDcIn21, hDcIn221, _, _, hDcExec0, _, _, hDcFl, _, hAxiN, hAxiNextIn⟩
  rcases v.hCoreOut with ⟨_, hPrivO, hWfiO, _, _, _, hAxiO, hIcBO, hIcTO, hDcO⟩
  have hWbCommitEq : v.wbCommit = coreWbCommit st := by
    rw [hWbCom]; dsimp only [coreWbCommit, QPath.get, QType.structGetAt]
    rw [show v.dcComb = DataCache.dcacheWbCombMod.eval
        (cpuDCache st, ((st.2.2.1.2.2.1.1 &&& st.2.2.1.2.2.1.2.2.2.1.2.2.2.1) |||
          st.2.2.1.2.2.2.1.2.1), st.2.2.1.2.2.1.2.2.2.2.2.1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.2.1,
         (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi st)).2.1.2.1, ()) by
      rw [hDcComb, hDcWbV, hAxiOut]; rfl]; congr 1
  refine ⟨{
    stitch := v.stitch, dec := v.dec, dIn := v.dIn, srcOut := v.srcOut, exAluOut := v.exAluOut,
    exBrOut := v.exBrOut, memRfComb := v.memRfComb, csrEIn := v.csrEIn, csrEarly := v.csrEarly,
    csrRmw := v.csrRmw, csrNextIn := v.csrNextIn, icMmu := v.icMmu, icRes := v.icRes,
    icFlush := v.icFlush, icNextIn := v.icNextIn, dcWbValid := v.dcWbValid, dcComb := v.dcComb,
    dcIn := v.dcIn, wbOut := v.wbOut, wbCommit := v.wbCommit, forceDp := v.forceDp,
    ptwShare := v.ptwShare, axiOut := v.axiOut, axiNextIn := v.axiNextIn,
    hDecomp := ⟨hDecN, hDec, by rw [hDIn], by rw [hDIn], by rw [hDIn], by rw [hDIn],
      hSrc, hAlu, hBr, hMemRf⟩,
    hCsrTrap := ⟨hCsrEarly, by rw [hCsrEIn], by rw [hCsrEIn], hRmw, hCsrN, by rw [hCsrNextIn],
      by rw [hCsrNextIn], by rw [hCsrNextIn], by rw [hCsrNextIn], by rw [hCsrNextIn],
      by rw [hCsrNextIn], by rw [hCsrNextIn], hPrivO, hWfiO⟩,
    hICache := ⟨hIcRes, by rw [hIcFlush]; rfl, hIcN, by rw [hIcNextIn], by rw [hIcNextIn],
      by rw [hIcNextIn], hIcBO, hIcTO⟩,
    hDCache := ⟨hDcWbV, hDcComb, hDcN, hDcIn1, hDcIn21, hDcIn221, by rw [hDcFl], hDcExec0,
      hWbCommitEq, hRfN, hDcO⟩,
    hDbusAxi := ⟨hAxiOut, hAxiO, hAxiN, by rw [hAxiNextIn], by rw [hAxiNextIn]⟩ }⟩

/-- Hardware PMA IO-range predicate evaluates to `1#1` on M0 (`0x4000_0000..0x5FFF_FFFF`). -/
theorem hwIsIoRange_eq_one_of_inM0 {pa : BitVec 32} (hM0 : InM0Addr pa) : hwIsIoRange pa = 1#1 :=
  (isIoRange_matches_spec pa).mpr
    ((m0Aperture_extract_top4 pa hM0).elim Or.inl (fun h => Or.inr (Or.inl h)))
/-- Hardware PMA IO-range predicate evaluates to `1#1` on M1 (`0xE000_0000..0xE003_FFFF`). -/
theorem hwIsIoRange_eq_one_of_inM1 {pa : BitVec 32} (hM1 : InM1CsrAddr pa) :
    hwIsIoRange pa = 1#1 :=
  (isIoRange_matches_spec pa).mpr
    (Or.inr (Or.inr (by rw [(m1CsrAperture_extract pa hM1).1]; decide)))
/-- **Exact `DbusAxi` IO-vs-M2 Aperture Split (`dbus_aperture_partition`):**
M2 RAM/RRAM drives `isIoRange = 0#1`; M0 (`p_axi_*`) and M1 (`CsrSubsys`) drive `1#1`. -/
theorem dbus_aperture_partition (pa : BitVec 32) :
    (InM2Addr pa → hwIsIoRange pa = 0#1) ∧
    ((InM0Addr pa ∨ InM1CsrAddr pa) → hwIsIoRange pa = 1#1) :=
  ⟨hwIsIoRange_eq_zero_of_inM2,
   fun h => h.elim hwIsIoRange_eq_one_of_inM0 hwIsIoRange_eq_one_of_inM1⟩
private theorem csrTrapEarly_noTrap_wires (inp : CsrTrap.CsrTrapEarlyIn.interp)
    (hHad0 : inp.1.2.1.2.2.1.2.2.2.1 = 0#1) (hPend0 : inp.1.2.1.1.1 = 0#1)
    (hNoXret : inp.2.2.2.2.1.1 = 0#1 ∨ asBv3 inp.2.2.2.2.1.2.2.2.1 ≠ EnvCtrl.xret.toQ) :
    let wt := (CsrTrap.csrTrapEarlyMod.eval inp).2.2.2.2.2.2.2.1
    wt.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.2.1 = 0#1 := by
  let wt := (CsrTrap.csrTrapEarlyMod.eval inp).2.2.2.2.2.2.2.1
  have hAny0 : wt.2.2.1 = 0#1 := by
    change (inp.1.2.1.2.2.1.2.2.2.1 ||| ((inp.1.2.1.1.1 &&& _) &&& _)) = 0#1
    rw [hHad0, hPend0]; simp
  have hXr0 : wt.2.2.2.2.2.1 = 0#1 := by
    change (inp.2.2.2.2.1.1 &&&
      BitVec.ofBool (asBv3 inp.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
    rcases hNoXret with h0 | hNe; · rw [h0]; simp
    · rw [beq_false_of_ne hNe]; simp
  exact ⟨by change (wt.2.2.1 &&& _) = 0#1; rw [hAny0]; simp,
    by change (wt.2.2.1 &&& _) = 0#1; rw [hAny0]; simp,
    by change ((wt.2.2.2.2.2.1 &&& _) &&& _) = 0#1; rw [hXr0]; simp,
    by change ((wt.2.2.2.2.2.1 &&& _) &&& _) = 0#1; rw [hXr0]; simp⟩

/-- Quiet-CSR cycle pre-state / input contract on live `(s, inp, s')` (no reset, `extIrq` masked
to 0, no EX CSR write, no pending trap/xret, and post-step `pendingIrq.valid = 0`). -/
structure CoreQuietCsrStep (s : CoreBridge.CoreWithRams) (inp : Core.CpuAclkIn.interp)
    (s' : CoreBridge.CoreWithRams) : Prop where
  noRst : qget(inp.rst) = 0#1
  extIrqZero : (inp.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32
  extPrev : (CsrTrap.CsrFileRec.ofQ (cpuCsrTrap s.1).1).irqCsrs.extIrqPending = 0#32
  noCsrWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1 ∨
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.isCsr = 0#1
  hadExcZero : qget((cpuCsrTrap s.1) .micro.excPipe.hadException) = 0#1
  pendZero : qget((cpuCsrTrap s.1) .micro.pendingIrq.valid) = 0#1
  noXret : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.envCtrl ≠ EnvCtrl.xret.toQ
  pendZero' : qget((cpuCsrTrap s'.1) .micro.pendingIrq.valid) = 0#1
private theorem CoreQuietCsrStep.feedBus {s s' : CoreBridge.CoreWithRams} {env : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} (hQ : CoreQuietCsrStep s inp s') :
    CoreQuietCsrStep s (feedCoreBusEnv env inp) s' :=
  ⟨by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hQ.noRst,
   by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hQ.extIrqZero,
   hQ.extPrev, hQ.noCsrWr, hQ.hadExcZero, hQ.pendZero, hQ.noXret, hQ.pendZero'⟩

/-- **Live-RTL CSR Preservation via `MModeStepView` (`coreWithRamsStep_quietCsr_preserves`):**
Consumes `hStep : CoreWithRamsStep s inp s'` through `stepCpuAclk_mmodeView` and derives
`csrsAgree32 (cpuCsrTrap s'.1).1 kr ∧ NoActiveIrq (cpuCsrTrap s'.1) ∧ extIrqPending' = 0#32`
without assuming post-state CSR agreement. -/
theorem coreWithRamsStep_quietCsr_preserves {s s' : CoreBridge.CoreWithRams}
    {inp : Core.CpuAclkIn.interp} {kr : Kraken.RISCV.CsrFile 32}
    (hStep : CoreBridge.CoreWithRamsStep s inp s') (hQ : CoreQuietCsrStep s inp s')
    (hAgree : csrsAgree32 (cpuCsrTrap s.1).1 kr) (hNoIrq : NoActiveIrq (cpuCsrTrap s.1)) :
    csrsAgree32 (cpuCsrTrap s'.1).1 kr ∧ NoActiveIrq (cpuCsrTrap s'.1) ∧
    (CsrTrap.CsrFileRec.ofQ (cpuCsrTrap s'.1).1).irqCsrs.extIrqPending = 0#32 := by
  let fullIn := feedRamsToCpuAclk s.2 inp
  obtain ⟨v⟩ := stepCpuAclk_mmodeView s.1 fullIn
  rcases v.hCsrTrap with ⟨hCsrE, hCsrESt, hCsrEWb, _, hCsrN, hRstN, hStN, hEN, _, hExtN, hExN, _,
    _, _⟩
  have hRstEff : fullIn.1 = 0#1 := by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hQ.noRst
  have hExtEff : (fullIn.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32 := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hQ.extIrqZero
  have hNoWr : csrWrFireOf v.csrNextIn = 0#1 := by
    unfold csrWrFireOf; rw [hExN]; rcases hQ.noCsrWr with h0 | h0
    · rw [show (cpuStages s.1).1.1 = 0#1 from h0]; simp
    · rw [show (cpuStages s.1).1.2.2.2.2.1.1.2.2.1 = 0#1 from h0]; simp
  have hNoTrap := csrTrapEarly_noTrap_wires v.csrEIn (by rw [hCsrESt]; exact hQ.hadExcZero)
    (by rw [hCsrESt]; exact hQ.pendZero) (by rw [hCsrEWb]; exact hQ.noXret)
  have hPend' :
      (CsrTrap.CsrMicroRec.ofQ (CsrTrap.csrTrapNextMod.eval v.csrNextIn).2.1).pendingIrq.valid =
      0#1 := by rw [← hCsrN, ← hStep.1]; exact hQ.pendZero'
  have hPres := csrTrapNext_noEvent_preserves_agree_and_noIrq v.csrNextIn kr
    (hRstN.trans hRstEff) hNoWr (hStN ▸ hAgree) (hStN ▸ hNoIrq) (by rw [hEN, hCsrE]; exact hNoTrap)
    (by rw [hExtN]; exact hExtEff) (hStN ▸ hQ.extPrev) hPend'
  have hExt' := (csrTrapNext_irq_noWr v.csrNextIn (hRstN.trans hRstEff) hNoWr
    (by rw [hExtN]; exact hExtEff) (hStN ▸ hQ.extPrev)).1
  rw [hStep.1, hCsrN]; exact ⟨hPres.1, hPres.2, hExt'⟩

/-- **Live-RTL Register-File Preservation (`coreWithRamsStep_noRfWrite_preserves_regs`):**
Consumes `hStep : CoreWithRamsStep s inp s'` through `CoreCpuStepView.stepCpuAclk_canonView`
when `bootX0Clr = 0#1` and WB does not write a register (`wb.valid = 0 ∨ wb.ctrl.rfWe = 0`). -/
theorem coreWithRamsStep_noRfWrite_preserves_regs {s s' : CoreBridge.CoreWithRams}
    {inp : Core.CpuAclkIn.interp} (hStep : CoreBridge.CoreWithRamsStep s inp s')
    (hClr0 : (RegFile.RegFileStateRec.ofQ (cpuRegFile s.1)).bootX0Clr = 0#1)
    (hNoWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.rfWe = 0#1) :
    qvecGet (cpuRegFile s'.1).2.2.1 = qvecGet (cpuRegFile s.1).2.2.1 := by
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView s.1 (feedRamsToCpuAclk s.2 inp)
  rcases v.hW2 with ⟨_, _, _, _, _, _, hWbOut⟩; rcases v.hW4Pipe with ⟨_, _, _, hRfN, _, _⟩
  have hFire0 : v.wbOut.2.2.2.2.1 = 0#1 := by
    rw [hWbOut]
    change (qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.2.2.2.1 &&&
      (qget(s.1 .stages).2.2.1.1 &&& _)) = 0#1
    rcases hNoWr with h0 | h0
    · rw [show qget(s.1 .stages).2.2.1.1 = 0#1 from h0]; simp
    · rw [show qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 0#1 from h0]; simp
  have hRfEq : (cpuRegFile s'.1).2.2.1 = (cpuRegFile s.1).2.2.1 := by
    change qget(s'.1 .regFile).2.2.1 = qget(s.1 .regFile).2.2.1; rw [hStep.1, hRfN, hFire0]
    change (if ((qget(s.1 .regFile).1 ||| 0#1) != 0#1) = true then _ else
      qget(s.1 .regFile).2.2.1) = qget(s.1 .regFile).2.2.1
    rw [show qget(s.1 .regFile).1 = 0#1 from hClr0]; rfl
  rw [hRfEq]

/-! ## 2. Per-Class M-Mode `MmioByteStep .rv32imacM` Refinement Bridges -/
private theorem withExtMip_eq_mach {env : MmioEnv 32} {ms : MmioState 32}
    {hw : CsrTrap.CsrFile.interp} (hAgree : csrsAgree32 hw ms.mach.data.csrs)
    (hExt0 : (CsrTrap.CsrFileRec.ofQ hw).irqCsrs.extIrqPending = 0#32)
    (hMip0 : env.extMip ms.tick = 0#32) : withExtMip env ms = ms.mach := by
  have h := (csrsAgree32_withExtMip_of_quiet hAgree hExt0 hMip0).1
  rcases ms with ⟨⟨⟨_, _, _⟩, _⟩, _, _⟩; dsimp only [withExtMip] at h ⊢; rw [h]
private theorem isAlignedW32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  have hLo2 : a.extractLsb' 0 2 = 0#2 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]; exact h)
  simp [isAligned, hLo2]

/-- **Zicsr `MmioByteStep .rv32imacM` Refinement (`bao1x_zicsr_refines_mmioStep`):** -/
theorem bao1x_zicsr_refines_mmioStep
    (img : ByteArray) (baseAddr pc w : BitVec 32) (ins : Instr) (kind : ZicsrOpKind)
    (isImm : Bool) (rd : Reg) (arg5 : BitVec 5) (c : TrackedCsr) (regs0 : Fin 32 → BitVec 32)
    (mem0 : PhysMem) (env : MmioEnv 32) (ms : MmioState 32) (csrSt : CsrTrap.CsrTrapState.interp)
    (earlyIn : CsrTrap.CsrTrapEarlyIn.interp) (nextIn : CsrTrap.CsrTrapNextIn.interp)
    (hM2 : InM2Aperture baseAddr img.size) (hPcEq : ms.mach.pc = pc64 pc) (hAl2 : pcAligned2 pc)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = w) (hDec : decode32 .RV32 w = some ins)
    (hCls : zicsrClassify? ins.op = some (kind, isImm, rd, arg5, c.addr12))
    (hAcc : csrAccessible .M c.addr12 (kind.isWrite arg5) = true)
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hAgree : csrsAgree32 csrSt.1 ms.mach.data.csrs) (hNoIrq : NoActiveIrq csrSt)
    (hExtMip0 : env.extMip ms.tick = 0#32)
    (hOh : (CsrTrap.CsrMicroRec.ofQ csrSt.2.1).csrDecOh = zicsrDecode37Eval (w.extractLsb' 20 12))
    (hEarlySt : earlyIn.1 = csrSt) (hNextNoRst : nextIn.1 = 0#1) (hNextSt : nextIn.2.1 = csrSt)
    (hNextEarly : nextIn.2.2.1 = CsrTrap.csrTrapEarlyMod.eval earlyIn)
    (hNextEffM : nextIn.2.2.1.1 = Arch.VexRiscv.PrivMode.machine.toQ)
    (hNextNoTrap : let wt := nextIn.2.2.1.2.2.2.2.2.2.2.1
      wt.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.2.1 = 0#1)
    (hNextRmw :
      let dc := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      let src1Val := (evalQFns AluBranchShift.srcPluginFn
        (0#1, ms.mach.data.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)), 0#32, pc,
         w.extractLsb' 7 25, dc.src1Ctrl.toQ, dc.src2Ctrl.toQ, dc.src2ForceZero, dc.srcLessUns,
         dc.srcUseSubLess, ())).1
      nextIn.2.2.2.1 = CsrTrap.csrRmwMod.eval ((CsrTrap.CsrMicroRec.ofQ csrSt.2.1).csrDecOh,
        (CsrTrap.CsrFileRec.ofQ csrSt.1).irqCsrs.sip.extractLsb' 2 1,
        (CsrTrap.CsrTrapEarlyOutRec.ofQ (CsrTrap.csrTrapEarlyMod.eval earlyIn)).csrReadWord,
        src1Val, w.extractLsb' 12 2, ()))
    (hNextExe : let dc := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
      nextIn.2.2.2.2.1.2.2.1 = 0#1 ∧
      nextIn.2.2.2.2.2.2.2.1 = (1#1, dc.isCsr, dc.csrRdOp, dc.csrWrOp, dc.envCtrl.toQ, w, ()))
    (hMemNotStuck : nextIn.2.2.2.2.1.2.2.2.1 = 0#1)
    (hExtIn : (nextIn.2.2.2.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrTrap.CsrFileRec.ofQ csrSt.1).irqCsrs.extIrqPending = 0#32)
    (hClean : kind.isWrite arg5 = true → WarlWriteClean c.addr12 nextIn.2.2.2.1.1) :
    let dc := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    let csrSt' := CsrTrap.csrTrapNextMod.eval nextIn
    let rdVal := evalQFns AluBranchShift.memResultMuxFn
      (({ memValid := 1#1, shCtrl := dc.shiftCtrl, isDiv := dc.isDiv, isCsr := dc.isCsr,
          shiftRight := 0#32, exRfData := 0#32, divResult := 0#32,
          csrRead := (CsrTrap.CsrMicroRec.ofQ csrSt'.2.1).pipelinedRead } :
        AluBranchShift.MemResultMuxIn)).toQ
    ∃ ms', MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 (if dc.rfWe = 1#1 then regFileWrite regs0 rd.toFin rdVal else regs0)
        ms'.mach.data.regs ∧ memAgrees32 mem0 ms'.mach.data.dmem ∧
      csrsAgree32 csrSt'.1 ms'.mach.data.csrs ∧ NoActiveIrq csrSt' ∧
      ms'.mach.pc = pc64 (pc + 4#32) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let nextPc64 : Int64 := pc64 (pc + 4#32); let p4 : Std.Rco Int64 := ⟨pc64 pc, nextPc64⟩
  obtain ⟨d', hOp, hRegs', hDmem', hCsr', hNoIrq'⟩ := bao1x_csr_step_refines_kraken w ins p4 pc
    kind isImm rd arg5 c ms.mach.data (fun d1 => .done ⟨d1, nextPc64⟩)
    (fun tgt d1 => let tw : BitVec 32 := tgt.toBitVec.setWidth 32
      if tw.toNat % 2 = 0 then .done ⟨d1, pc64 tw⟩ else .gp_unaligned tw 2)
    csrSt earlyIn nextIn hDec hCls hAcc hAgree hNoIrq hOh hEarlySt hNextNoRst hNextSt hNextEarly
    hNextEffM hNextNoTrap hNextRmw hNextExe hMemNotStuck hExtIn hExtPrev hClean
  let mach' : MachineState 32 := ⟨d', nextPc64⟩
  refine ⟨{ mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 },
    mmioByteStep_of_fetch32_all hM2 hPcEq hAl2 hLo h4 hImgW hDec (by
      rw [withExtMip_eq_mach hAgree hExtPrev hExtMip0]; unfold execDecoded Instr.interp
      dsimp only [Config.rv32imacM, Config.bits, Config.ialign, Xlen.bits]
      simp only [↓reduceIte, hPcEq, pc64_setWidth32']
      show (Operation.interp .rv32imacM ins.op p4 ms.mach.data _ _).All (fun s => s = mach')
      rw [hOp]; rfl),
    rfl, rfl, by dsimp only [mach']; rw [hRegs']; split; exact regsAgree32_set_m hRegs rd _
                 exact hRegs,
    hDmem' ▸ hMem, hCsr', hNoIrq', rfl⟩

/-- **Synchronous M-Mode Trap `MmioByteStep .rv32imacM` (`bao1x_mModeTrap_refines_mmioStep`):** -/
theorem bao1x_mModeTrap_refines_mmioStep
    (img : ByteArray) (baseAddr pc w : BitVec 32) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (env : MmioEnv 32) (ms : MmioState 32) (arg : CsrTrap.CsrTrapNextIn.interp) (cause : BitVec 4)
    (tval : BitVec 32) (hM2 : InM2Aperture baseAddr img.size) (hPcEq : ms.mach.pc = pc64 pc)
    (hAl2 : pcAligned2 pc) (hLo : baseAddr.toNat ≤ pc.toNat)
    (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = w)
    (hTrapWord : (w = 0x0000_0073#32 ∧ cause = 11#4 ∧ tval = 0#32) ∨
      (w = 0x0010_0073#32 ∧ cause = 3#4 ∧ tval = pc) ∨
      (w.extractLsb' 0 2 = 3#2 ∧ decode32 .RV32 w = none ∧ cause = 2#4 ∧ tval = 0#32))
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hAgree : csrsAgree32 arg.2.1.1 ms.mach.data.csrs) (hExtMip0 : env.extMip ms.tick = 0#32)
    (hNoRst : arg.1 = 0#1) (hNoWr : csrWrFireOf arg = 0#1)
    (hEffM : arg.2.2.1.1 = Arch.VexRiscv.PrivMode.machine.toQ)
    (hMT : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 1#1)
    (hNoST : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoMR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hHadExc : (CsrTrap.CsrMicroRec.ofQ arg.2.1.2.1).excPipe.hadException = 1#1)
    (hCode : (CsrTrap.CsrMicroRec.ofQ arg.2.1.2.1).excPipe.excCode = cause)
    (hTval : (CsrTrap.CsrMicroRec.ofQ arg.2.1.2.1).excPipe.excBadAddr = tval)
    (hWbPc : (CsrTrap.CsrWbNextInRec.ofQ arg.2.2.2.2.2.2.2.2.1).pc = pc)
    (hExtIn : (arg.2.2.2.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrTrap.CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32) :
    let f' := (CsrTrap.csrTrapNextMod.eval arg).1
    let trapPc32 := hwPackMtvecBase (CsrTrap.CsrFileRec.ofQ arg.2.1.1).mTrap
    ∃ ms', MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 regs0 ms'.mach.data.regs ∧ memAgrees32 mem0 ms'.mach.data.dmem ∧
      csrsAgree32 f' ms'.mach.data.csrs ∧ ms'.mach.pc = pc64 trapPc32 ∧ pcAligned2 trapPc32 := by
  have hStIn := withExtMip_eq_mach hAgree hExtPrev hExtMip0
  have hPcNat : ms.mach.pc.toUInt64.toNat = pc.toNat := by rw [hPcEq, pc64_toNat']
  have hIn : pcInImage baseAddr img.size ms.mach.pc := by
    unfold pcInImage; rw [hPcNat]; have := hM2.no_wrap; exact ⟨by omega, hLo, by omega⟩
  obtain ⟨hCsr', hTrapPc⟩ := bao1x_mModeTrap_refines_kraken arg ms.mach cause tval hNoRst hNoWr
    hAgree hEffM hMT hNoST hNoMR hNoSR hHadExc hCode hTval
    (by rw [hPcEq, pc64_setWidth32']; exact hWbPc) hExtIn hExtPrev
  have hTrapAl2 : pcAligned2 (hwPackMtvecBase (CsrTrap.CsrFileRec.ofQ arg.2.1.1).mTrap) := by
    rw [← hAgree.mtvecBaseEq]; exact pcAligned2_and_not3 _
  let trapped := mModeTrap ms.mach cause.toNat tval
  have hEv : evalEffectsMmio Config.rv32imacM.priv env ms.mach ms.tick ms.mmioLog
      (stepB .rv32imacM img baseAddr ms.mach .done)
      (unalignedCauseOfStep .rv32imacM img baseAddr ms.mach.pc) = some (trapped, ms.mmioLog) := by
    have hLo32' : (readU16LE img (pc.toNat - baseAddr.toNat)).extractLsb' 0 2 =
        w.extractLsb' 0 2 := by rw [readU16LE_extractLsb'_0_2_eq_readU32LE, hImgW]
    have hPcEven : pc.toNat % 2 = 0 := (extract01_even_iff pc).mp hAl2
    have h2'' : pc.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
    rcases hTrapWord with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hLo3, hDecNone, rfl, rfl⟩
    · unfold stepB; simp only [hIn, hPcNat, h2'', h4, hLo32', hImgW,
        show decode32 .RV32 0x0000_0073#32 = some ⟨.ECALL⟩ by decide,
        show (0x0000_0073#32 : BitVec 32).extractLsb' 0 2 = 3#2 by decide,
        beq_self_eq_true, ↓reduceIte, Config.rv32imacM]
      unfold execDecoded Instr.interp
      dsimp only [Config.bits, Config.ialign, Xlen.bits, Kraken.require_access]
      simp only [hPcEq, pc64_setWidth32', hPcEven, ↓reduceIte]
      dsimp only [Operation.interp, evalEffectsMmio]; rfl
    · unfold stepB; simp only [hIn, hPcNat, h2'', h4, hLo32', hImgW,
        show decode32 .RV32 0x0010_0073#32 = some ⟨.EBREAK⟩ by decide,
        show (0x0010_0073#32 : BitVec 32).extractLsb' 0 2 = 3#2 by decide,
        beq_self_eq_true, ↓reduceIte, Config.rv32imacM]
      unfold execDecoded Instr.interp
      dsimp only [Config.bits, Config.ialign, Xlen.bits, Kraken.require_access]
      simp only [hPcEq, pc64_setWidth32', hPcEven, ↓reduceIte]
      dsimp only [Operation.interp, evalEffectsMmio]
      simp only [show ("ebreak" == "ecall") = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, hPcEq, pc64_setWidth32']; rfl
    · unfold stepB; simp only [hIn, hPcNat, h2'', h4, hLo32', hLo3, hImgW, hDecNone,
        beq_self_eq_true, ↓reduceIte, Config.rv32imacM]; unfold evalEffectsMmio
      have hLenNe : ∀ (b tgt : String), tgt.length < 27 →
          ("stepB: illegal 32-bit word " ++ b == tgt) = false := fun b tgt hlt => by
        rw [beq_eq_false_iff_ne]; intro heq
        have hL := congrArg String.length heq; rw [String.length_append] at hL
        have : ("stepB: illegal 32-bit word ").length = 27 := (by decide); omega
      let sRest := toString w.toNat ++ (" at offset " ++ toString (pc.toNat - baseAddr.toNat))
      have hNe1 : (s!"stepB: illegal 32-bit word {w.toNat} at offset {pc.toNat - baseAddr.toNat}"
          == "ecall") = false := hLenNe sRest "ecall" (by decide)
      have hNe2 : (s!"stepB: illegal 32-bit word {w.toNat} at offset {pc.toNat - baseAddr.toNat}"
          == "ebreak") = false := hLenNe sRest "ebreak" (by decide)
      dsimp only [Config.ialign]; simp only [hPcEven, hNe1, hNe2, Bool.false_eq_true, ↓reduceIte]
      rfl
  refine ⟨{ mach := trapped, mmioLog := ms.mmioLog, tick := ms.tick + 1 },
    ⟨hIn, by dsimp only; rw [show ⟨{ ms.mach.data with csrs :=
      { ms.mach.data.csrs with mip := env.extMip ms.tick } }, ms.mach.pc⟩ = ms.mach from hStIn,
      hEv]⟩, rfl, rfl, hRegs, hMem, hCsr', hTrapPc, hTrapAl2⟩

/-- **MRET (`0x3020_0073`) `MmioByteStep .rv32imacM` (`bao1x_mret_refines_mmioStep`):**
Lifts `bao1x_mret_updates_csrs` + `bao1x_mret_refines_kraken` (`~~~0x1888#32`, `csrsAgree32`). -/
theorem bao1x_mret_refines_mmioStep
    (img : ByteArray) (baseAddr pc : BitVec 32) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (env : MmioEnv 32) (ms : MmioState 32) (arg : CsrTrap.CsrTrapNextIn.interp)
    (hM2 : InM2Aperture baseAddr img.size) (hPcEq : ms.mach.pc = pc64 pc) (hAl2 : pcAligned2 pc)
    (hLo : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hImgW : readU32LE img (pc.toNat - baseAddr.toNat) = 0x3020_0073#32)
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hAgree : csrsAgree32 arg.2.1.1 ms.mach.data.csrs) (hExtMip0 : env.extMip ms.tick = 0#32)
    (hExtIn : (arg.2.2.2.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32)
    (hExtPrev : (CsrTrap.CsrFileRec.ofQ arg.2.1.1).irqCsrs.extIrqPending = 0#32)
    (hNoRst : arg.1 = 0#1) (hNoWr : csrWrFireOf arg = 0#1)
    (hMppM : (CsrTrap.CsrFileRec.ofQ arg.2.1.1).mstatus.mpp = Arch.VexRiscv.PrivMode.machine)
    (hMR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 1#1)
    (hNoSR : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMT : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoST : arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1) :
    let f := CsrTrap.CsrFileRec.ofQ arg.2.1.1
    let f' := CsrTrap.CsrFileRec.ofQ (CsrTrap.csrTrapNextMod.eval arg).1
    let tgtPc := f.mTrap.epc &&& ~~~1#32
    f'.privilege = Arch.VexRiscv.PrivMode.machine ∧ f'.mstatus.mie = f.mstatus.mpie ∧
    f'.mstatus.mpie = 1#1 ∧ f'.mstatus.mprv = f.mstatus.mprv ∧ f'.satp = f.satp ∧
    f'.mTrap = f.mTrap ∧ f'.mstatus.mpp = Arch.VexRiscv.PrivMode.user ∧
    ∃ ms', MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 regs0 ms'.mach.data.regs ∧ memAgrees32 mem0 ms'.mach.data.dmem ∧
      csrsAgree32 (CsrTrap.csrTrapNextMod.eval arg).1 ms'.mach.data.csrs ∧
      ms'.mach.pc = pc64 tgtPc ∧ pcAligned2 tgtPc := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hHw := bao1x_mret_updates_csrs arg hNoRst hNoWr hMppM hMR hNoSR hNoMT hNoST
  let ms0 := ms.mach.data.csrs.mstatus; let mpie := (ms0.ushiftRight 7) &&& 1#32
  let ms' := (ms0 &&& ~~~0x1888#32) ||| (mpie <<< 3) ||| 0x80#32
  let tgtPc := (CsrTrap.CsrFileRec.ofQ arg.2.1.1).mTrap.epc &&& ~~~1#32
  let nextPc64 : Int64 := pc64 (pc + 4#32); let p4 : Std.Rco Int64 := ⟨pc64 pc, nextPc64⟩
  let mach' : MachineState 32 :=
    ⟨{ ms.mach.data with csrs := { ms.mach.data.csrs with mstatus := ms' } }, pc64 tgtPc⟩
  obtain ⟨_, _, hCsr', hOp⟩ := bao1x_mret_refines_kraken arg p4 ms.mach.data
    (fun d1 => .done ⟨d1, nextPc64⟩)
    (fun tgt d1 => let tw : BitVec 32 := tgt.toBitVec.setWidth 32
      if tw.toNat % 2 = 0 then .done ⟨d1, pc64 tw⟩ else .gp_unaligned tw 2)
    hNoRst hNoWr hAgree hMppM hMR hNoSR hNoMT hNoST hExtIn hExtPrev
  refine ⟨hHw.1, hHw.2.1, hHw.2.2.1, hHw.2.2.2.1, hHw.2.2.2.2.1, hHw.2.2.2.2.2.1,
    hHw.2.2.2.2.2.2, { mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 }, ?_, rfl, rfl,
    hRegs, hMem, hCsr', rfl, pcAligned2_and_not1 _⟩
  refine mmioByteStep_of_fetch32_all hM2 hPcEq hAl2 hLo h4 hImgW (by decide : decode32 .RV32 _ =
    some ⟨.MRET⟩) ?_
  rw [withExtMip_eq_mach hAgree hExtPrev hExtMip0]; unfold execDecoded Instr.interp
  dsimp only [Config.rv32imacM, Config.bits, Config.ialign, Xlen.bits]
  simp only [↓reduceIte, hPcEq, pc64_setWidth32']
  show (Operation.interp .rv32imacM .MRET p4 ms.mach.data _ _).All (fun s => s = mach')
  rw [hOp]; have hEv : ((CsrTrap.CsrFileRec.ofQ arg.2.1.1).mTrap.epc &&& ~~~1#32).toNat % 2 = 0 :=
    (extract01_even_iff _).mp (pcAligned2_and_not1 _)
  simp only [pc64_setWidth32', hEv, ↓reduceIte]; rfl

/-- **16-Bit RVC `MmioByteStep .rv32imacM` (`bao1x_rvc_step_refines_mmioStep`):** -/
theorem bao1x_rvc_step_refines_mmioStep
    (img : ByteArray) (baseAddr pc : BitVec 32) (codeMem : PhysMem) (s : CoreBridge.CoreWithRams)
    (resetVec injectInst exp32 : BitVec 32) (ins : Instr) (env : MmioEnv 32) (ms : MmioState 32)
    (mach' : MachineState 32) (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size) (hPipe : PipeRvcInv codeMem s)
    (hPcDef : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = pc)
    (hPcEq : ms.mach.pc = pc64 pc) (hLo : baseAddr.toNat ≤ pc.toNat)
    (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hExp : expandRvc .RV32 (readU16LE img (pc.toNat - baseAddr.toNat)) = some exp32)
    (hDec32 : decode32 .RV32 exp32 = some ins)
    (hMem : bao1xMemWordMapped exp32 pc (withExtMip env ms).data)
    (hDpOk : let nextPc64 := pc64 (pc + 2#32)
      (bao1xDatapathStepRvc 1#1 exp32 pc (withExtMip env ms).data (fun d' => .done ⟨d', nextPc64⟩)
        (fun tgt32 d' => if tgt32.toNat % 2 = 0 then .done ⟨d', pc64 tgt32⟩
          else .gp_unaligned tgt32 2)).All (fun st => st = mach')) :
    let ft := Fetch.FetchStateRec.ofQ (cpuFetch s.1)
    let dec := Fetch.DecompStateRec.ofQ (cpuDecomp s.1)
    let rspInst := codeMem.readWord32 (wordAlign32 ft.s2Pc)
    let sw := rvcStitchEval dec (ft.s2Pc.extractLsb' 1 1) rspInst injectInst
    let dec' := decompStepEval dec resetVec rspInst sw
    sw.decodeIsRvc = 1#1 ∧ sw.decodeInst = exp32 ∧ DecodeSpecs.rv32LegalEval exp32 = 1#1 ∧
    dec'.decodePc = pc + 2#32 ∧ pcAligned2 dec'.decodePc ∧
    MmioByteStep .rv32imacM img baseAddr env ms
      { mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 } := by
  let stIn := withExtMip env ms
  obtain ⟨_, hRvc, hInst, hLeg, hPc', hAl', hStepB⟩ :=
    bao1x_rvc_fetch_refines_kraken img baseAddr pc codeMem s resetVec injectInst exp32 ins stIn
      hImg hM2 hPipe hPcDef hPcEq hLo h2 hExp hDec32 hMem
  have hIn : pcInImage baseAddr img.size ms.mach.pc := by
    unfold pcInImage; rw [hPcEq, pc64_toNat']; have := hM2.no_wrap; exact ⟨by omega, hLo, by omega⟩
  have hAll : byteStep1 .rv32imacM img baseAddr stIn (fun st => st = mach') := by
    unfold byteStep1; rw [hStepB]; exact hDpOk
  obtain ⟨ks', hEv, hEq⟩ := evalEffectsMmio_of_all Config.rv32imacM.priv env stIn ms.tick
    ms.mmioLog (unalignedCauseOfStep .rv32imacM img baseAddr stIn.pc) hAll
    (CT.stepB_deterministic .rv32imacM img baseAddr stIn)
  subst hEq; exact ⟨hRvc, hInst, hLeg, hPc', hAl', ⟨hIn, by dsimp only; rw [hEv]⟩⟩

/-- **Uncached M0/M1 IO 32-Bit Load `MmioByteStep` (`bao1x_mmioLoad32_refines_mmioStep`):** -/
theorem bao1x_mmioLoad32_refines_mmioStep
    (img : ByteArray) (baseAddr pc : BitVec 32) (len : Nat) (rd rs1 : Reg) (off : Int64)
    (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem) (env : MmioEnv 32) (ms : MmioState 32)
    (hPcEq : ms.mach.pc = pc64 pc)
    (hFd : fetchDecode .rv32imacM img baseAddr ms.mach.pc =
      some (len, ⟨.LW rd { base := rs1, offset := .int64 off }⟩))
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hIo : InM0Addr (regs0 rs1.toFin + off.toBitVec.setWidth 32) ∨
      InM1CsrAddr (regs0 rs1.toFin + off.toBitVec.setWidth 32))
    (hAl4 : (regs0 rs1.toFin + off.toBitVec.setWidth 32).toNat % 4 = 0)
    (hUnmapped : Mem.loadInt ms.mach.data.dmem (regs0 rs1.toFin + off.toBitVec.setWidth 32) 4 =
      none) :
    let addr := regs0 rs1.toFin + off.toBitVec.setWidth 32; let val := env.mmioRead ms.tick addr 32
    hwIsIoRange addr = 1#1 ∧
    ∃ ms', MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = MmioEvent.read addr val 32 :: ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 (regFileWrite regs0 rd.toFin val) ms'.mach.data.regs ∧
      memAgrees32 mem0 ms'.mach.data.dmem ∧
      ms'.mach.data.csrs = { ms.mach.data.csrs with mip := env.extMip ms.tick } ∧
      ms'.mach.pc = pc64 (pc + BitVec.ofNat 32 len) := by
  let addr := regs0 rs1.toFin + off.toBitVec.setWidth 32; let val := env.mmioRead ms.tick addr 32
  refine ⟨(dbus_aperture_partition addr).2 hIo, ?_⟩
  obtain ⟨hIn, _, hStepB⟩ := stepB_eq_execDecoded_of_fetchDecode (st := withExtMip env ms) hFd
  let mach' : MachineState 32 := ⟨⟨ms.mach.data.regs.set rd val, ms.mach.data.dmem,
    { ms.mach.data.csrs with mip := env.extMip ms.tick }⟩, pc64 (pc + BitVec.ofNat 32 len)⟩
  refine ⟨⟨mach', MmioEvent.read addr val 32 :: ms.mmioLog, ms.tick + 1⟩, ⟨hIn, ?_⟩, rfl, rfl,
    regsAgree32_set_m hRegs rd val, hMem, rfl, rfl⟩
  dsimp only; rw [show stepB .rv32imacM img baseAddr (withExtMip env ms) .done = _ from hStepB]
  unfold execDecoded Instr.interp
  dsimp only [Config.rv32imacM, Config.bits, Config.ialign, Xlen.bits, withExtMip]
  letI : Kraken.Labels := ⟨fun _ => none⟩; unfold evalEffectsMmio
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.load,
    MachineData.setReg, MemWidth.bytes, MemWidth.bits]
  simp only [show ms.mach.data.regs.get rs1 + off.toBitVec.setWidth 32 = addr by rw [hRegs rs1],
    show isAligned .W32 addr = true from isAlignedW32_of_mod4 hAl4, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, evalEffectsMmio_require_read,
    show ms.mach.data.dmem.loadInt addr 4 = none from hUnmapped]
  unfold evalEffectsMmio; dsimp only [Config.rv32imacM, Config.bits, Xlen.bits]
  simp only [show BitVec.signExtend 32 val = val from BitVec.eq_of_getLsbD_eq (fun _ hi => by
    simp [hi]), show BitVec.zeroExtend 32 val = val from BitVec.eq_of_getLsbD_eq (fun _ hi => by
    simp [BitVec.zeroExtend, hi]), hPcEq, pc64_setWidth32', pc64, val, addr]
  unfold evalEffectsMmio; rfl

/-- **Uncached M0/M1 IO 32-Bit Store `MmioByteStep` (`bao1x_mmioStore32_refines_mmioStep`):** -/
theorem bao1x_mmioStore32_refines_mmioStep
    (img : ByteArray) (baseAddr pc : BitVec 32) (len : Nat) (rs1 rs2 : Reg) (off : Int64)
    (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem) (env : MmioEnv 32) (ms : MmioState 32)
    (hPcEq : ms.mach.pc = pc64 pc)
    (hFd : fetchDecode .rv32imacM img baseAddr ms.mach.pc =
      some (len, ⟨.SW rs2 { base := rs1, offset := .int64 off }⟩))
    (hRegs : regsAgree32 regs0 ms.mach.data.regs) (hMem : memAgrees32 mem0 ms.mach.data.dmem)
    (hIo : InM0Addr (regs0 rs1.toFin + off.toBitVec.setWidth 32) ∨
      InM1CsrAddr (regs0 rs1.toFin + off.toBitVec.setWidth 32))
    (hAl4 : (regs0 rs1.toFin + off.toBitVec.setWidth 32).toNat % 4 = 0)
    (hUnmapped : Mem.loadInt ms.mach.data.dmem (regs0 rs1.toFin + off.toBitVec.setWidth 32) 4 =
      none) :
    let addr := regs0 rs1.toFin + off.toBitVec.setWidth 32; let val := regs0 rs2.toFin
    hwIsIoRange addr = 1#1 ∧
    ∃ ms', MmioByteStep .rv32imacM img baseAddr env ms ms' ∧
      ms'.mmioLog = MmioEvent.write addr val 32 :: ms.mmioLog ∧ ms'.tick = ms.tick + 1 ∧
      regsAgree32 regs0 ms'.mach.data.regs ∧ memAgrees32 mem0 ms'.mach.data.dmem ∧
      ms'.mach.data.csrs = { ms.mach.data.csrs with mip := env.extMip ms.tick } ∧
      ms'.mach.pc = pc64 (pc + BitVec.ofNat 32 len) := by
  let addr := regs0 rs1.toFin + off.toBitVec.setWidth 32; let val := regs0 rs2.toFin
  refine ⟨(dbus_aperture_partition addr).2 hIo, ?_⟩
  obtain ⟨hIn, _, hStepB⟩ := stepB_eq_execDecoded_of_fetchDecode (st := withExtMip env ms) hFd
  let mach' : MachineState 32 := ⟨⟨ms.mach.data.regs, ms.mach.data.dmem,
    { ms.mach.data.csrs with mip := env.extMip ms.tick }⟩, pc64 (pc + BitVec.ofNat 32 len)⟩
  refine ⟨⟨mach', MmioEvent.write addr val 32 :: ms.mmioLog, ms.tick + 1⟩, ⟨hIn, ?_⟩, rfl, rfl,
    hRegs, hMem, rfl, rfl⟩
  dsimp only; rw [show stepB .rv32imacM img baseAddr (withExtMip env ms) .done = _ from hStepB]
  unfold execDecoded Instr.interp
  dsimp only [Config.rv32imacM, Config.bits, Config.ialign, Xlen.bits, withExtMip]
  letI : Kraken.Labels := ⟨fun _ => none⟩; unfold evalEffectsMmio
  dsimp only [Operation.interp, MemExpr.eval, ConstExpr.interp!, MachineData.store,
    MemWidth.bytes, MemWidth.bits]
  simp only [show ms.mach.data.regs.get rs1 + off.toBitVec.setWidth 32 = addr by rw [hRegs rs1],
    show ms.mach.data.regs.get rs2 = val from hRegs rs2,
    show isAligned .W32 addr = true from isAlignedW32_of_mod4 hAl4, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, evalEffectsMmio_require_write,
    show ms.mach.data.dmem.loadInt addr 4 = none from hUnmapped]
  unfold evalEffectsMmio
  simp only [show BitVec.setWidth 32 val = val from BitVec.eq_of_getLsbD_eq (fun _ hi => by
    simp [hi]), hPcEq, pc64_setWidth32', pc64, val, addr]
  unfold evalEffectsMmio; rfl

/-! ## 3. Unified `Bao1xCoreMModeRel`, `CoreMModeStep`, & Step/Trace Refinement -/
/-- **Unified M-Mode Core-to-Kraken Coupling Relation (`Bao1xCoreMModeRel`):**
Combines `PipeRvcInv` (2-byte PC alignment + RVC stitcher buffer), `regsAgree32`/`memAgrees32`,
`csrsAgree32` (9 WARL-masked M-mode CSRs), `NoActiveIrq` (allowing Boot0's `MIE=MEIE=MIM[13]=1`),
and parameterized `ICacheFlushCohInv ∧ DCacheFlushCohInv` across `.normal | .flushing cnt`. -/
structure Bao1xCoreMModeRel (img : ByteArray) (baseAddr : BitVec 32)
    (s : CoreBridge.CoreWithRams) (busEnv : Bao1xBusEnvState) (g : PipeGhost)
    (ms : Kraken.RISCV.MmioState 32) : Prop where
  pipeRvc        : PipeRvcInv busEnv.codeMem s
  codeMemHasImg  : PhysMemHasBytes busEnv.codeMem baseAddr img
  regsEq         : regsAgree32 g.archReg0 ms.mach.data.regs
  x0Zero         : g.archReg0 ⟨0, by decide⟩ = 0#32
  memEq          : memAgrees32 g.archMem0 ms.mach.data.dmem
  pcEq           : ms.mach.pc = pc64 (absPc s.1)
  absPcAligned2  : pcAligned2 (absPc s.1)
  csrsEq         : csrsAgree32 (cpuCsrTrap s.1).1 ms.mach.data.csrs
  noActiveIrq    : NoActiveIrq (cpuCsrTrap s.1)
  icacheFlushCoh : ICacheFlushCohInv img baseAddr (icacheFlushPhase (cpuICache s.1)) s
  dcacheFlushCoh : DCacheFlushCohInv (applyPendingDbusWrites (cpuDbusAxi s.1) busEnv.extMem)
                     (dcacheFlushPhase (cpuDCache s.1)) s

/-- Project M3's `Bao1xKrakenRel` directly from `Bao1xCoreMModeRel`. -/
theorem Bao1xCoreMModeRel.toBao1xKrakenRel {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {busEnv : Bao1xBusEnvState} {g : PipeGhost}
    {ms : MmioState 32} (h : Bao1xCoreMModeRel img baseAddr s busEnv g ms) :
    Bao1xKrakenRel s busEnv g ms.mach := ⟨h.regsEq, h.memEq, h.pcEq, h.x0Zero⟩
/-- Project Boot0's CPU IRQ-enabled CSR flip-flop invariants directly from `Bao1xCoreMModeRel`
via `CoreCsrBridge.csrsAgree32_boot0_irq_enabled`. -/
theorem Bao1xCoreMModeRel.boot0IrqCsrs {img : ByteArray} {baseAddr : BitVec 32}
    {s : CoreBridge.CoreWithRams} {busEnv : Bao1xBusEnvState} {g : PipeGhost}
    {ms : MmioState 32} (mtvecVal : BitVec 32) (h : Bao1xCoreMModeRel img baseAddr s busEnv g ms)
    (hMtvec : ms.mach.data.csrs.mtvec = mtvecVal)
    (hMie : (ms.mach.data.csrs.mstatus &&& 0x8#32) = 0x8#32)
    (hMeie : (ms.mach.data.csrs.mie &&& 0x800#32) = 0x800#32)
    (hMim13 : (ms.mach.data.csrs.mim &&& 0x2000#32) = 0x2000#32) :
    let f := CsrTrap.CsrFileRec.ofQ (cpuCsrTrap s.1).1
    hwPackMtvec f.mTrap = mtvecVal ∧ f.mTrap.tvecBase = mtvecVal.extractLsb' 2 30 ∧
    f.mTrap.tvecMode = mtvecVal.extractLsb' 0 2 ∧
    hwPackMtvecBase f.mTrap = (mtvecVal &&& MTVEC_BASE_MASK) ∧ f.mstatus.mie = 1#1 ∧
    f.irqCsrs.mie.extractLsb' 2 1 = 1#1 ∧ (f.irqCsrs.mExtIrqMask &&& 0x2000#32) = 0x2000#32 :=
  csrsAgree32_boot0_irq_enabled mtvecVal h.csrsEq hMtvec hMie hMeie hMim13
/-- Classification of M-mode hardware stutter cycles (`ms` unchanged). -/
inductive CoreMModeStutterKind where
  | rv32imPipeStutter | icacheFlushSweep (cnt : BitVec 8) | dcacheFlushSweep (cnt : BitVec 8)
  | amoPhase1Wait | mmioFabricWait (pa : BitVec 32) deriving DecidableEq
/-- Classification of M-mode architectural commit cycles (`MmioByteStep .rv32imacM` +1). -/
inductive CoreMModeCommitKind where
  | rv32imM2 | rvc16 | cacheFlush | amoM2 | zicsr | mModeTrap
  | mmioLoad (len : Nat) (pa : BitVec 32) | mmioStore (len : Nat) (pa : BitVec 32)
  deriving DecidableEq
/-- Post-step hardware hygiene bundle carried into the next cycle of `CoreMModeStep`. -/
structure CoreMModePostHw (img : ByteArray) (baseAddr : BitVec 32)
    (s' : CoreBridge.CoreWithRams) (busEnv' : Bao1xBusEnvState) : Prop where
  pipeRvc' : PipeRvcInv busEnv'.codeMem s'
  codeMemHasImg' : PhysMemHasBytes busEnv'.codeMem baseAddr img
  icFlushCoh' : ICacheFlushCohInv img baseAddr (icacheFlushPhase (cpuICache s'.1)) s'
  dcFlushCoh' : DCacheFlushCohInv (applyPendingDbusWrites (cpuDbusAxi s'.1) busEnv'.extMem)
    (dcacheFlushPhase (cpuDCache s'.1)) s'

/-- Hardware pre-state / input contract for live Zicsr execution in `Execute` (`ex`). -/
structure ZicsrCommitWitness (img : ByteArray) (baseAddr : BitVec 32) (mEnv : MmioEnv 32)
    (ms : MmioState 32) (s s' : CoreBridge.CoreWithRams) (g g' : PipeGhost)
    (inp : Core.CpuAclkIn.interp) : Type where
  w : BitVec 32
  ins : Instr
  kind : ZicsrOpKind
  isImm : Bool
  rd : Reg
  arg5 : BitVec 5
  csr : TrackedCsr
  hM2 : InM2Aperture baseAddr img.size
  hLo : baseAddr.toNat ≤ (absPc s.1).toNat
  h4 : (absPc s.1).toNat - baseAddr.toNat + 4 ≤ img.size
  hImgW : readU32LE img ((absPc s.1).toNat - baseAddr.toNat) = w
  hDec : decode32 .RV32 w = some ins
  hCls : zicsrClassify? ins.op = some (kind, isImm, rd, arg5, csr.addr12)
  hAcc : csrAccessible .M csr.addr12 (kind.isWrite arg5) = true
  hExtMip0 : mEnv.extMip ms.tick = 0#32
  hNoRst : qget(inp.rst) = 0#1
  hExtIn : (inp.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32
  hExtPrev : (CsrTrap.CsrFileRec.ofQ (cpuCsrTrap s.1).1).irqCsrs.extIrqPending = 0#32
  hOh : (CsrTrap.CsrMicroRec.ofQ (cpuCsrTrap s.1).2.1).csrDecOh =
    zicsrDecode37Eval (w.extractLsb' 20 12)
  hHadExc0 : qget((cpuCsrTrap s.1) .micro.excPipe.hadException) = 0#1
  hPend0 : qget((cpuCsrTrap s.1) .micro.pendingIrq.valid) = 0#1
  hNoXret : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.envCtrl ≠ EnvCtrl.xret.toQ
  hExMatch :
    let ex := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex
    let dc := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    ex.valid = 1#1 ∧ ex.isRvc = 0#1 ∧ ex.inst = w ∧
    ex.rs1 = ms.mach.data.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) ∧
    ex.ctrl.src1Ctrl = dc.src1Ctrl.toQ ∧ ex.ctrl.mem.wb.envCtrl = dc.envCtrl.toQ ∧
    ex.ctrl.mem.isCsr = dc.isCsr ∧ ex.ctrl.csrRdOp = dc.csrRdOp ∧ ex.ctrl.csrWrOp = dc.csrWrOp
  hNotStuck : ∀ v : MModeStepView s.1 (feedRamsToCpuAclk s.2 inp),
    v.csrNextIn.2.2.2.2.1.2.2.1 = 0#1 ∧ v.csrNextIn.2.2.2.2.1.2.2.2.1 = 0#1
  hClean : kind.isWrite arg5 = true →
    ∀ v : MModeStepView s.1 (feedRamsToCpuAclk s.2 inp), WarlWriteClean csr.addr12 v.csrRmw.1
  hArch' :
    let dc := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl
    let rdVal := evalQFns AluBranchShift.memResultMuxFn
      (({ memValid := 1#1, shCtrl := dc.shiftCtrl, isDiv := dc.isDiv, isCsr := dc.isCsr,
          shiftRight := 0#32, exRfData := 0#32, divResult := 0#32,
          csrRead := (CsrTrap.CsrMicroRec.ofQ (cpuCsrTrap s'.1).2.1).pipelinedRead } :
        AluBranchShift.MemResultMuxIn)).toQ
    g'.archReg0 = (if dc.rfWe = 1#1 then regFileWrite g.archReg0 rd.toFin rdVal else g.archReg0) ∧
    g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1 + 4#32

/-- Hardware pre-state / input contract for synchronous M-mode trap (`ECALL`/`EBREAK`/illegal). -/
structure MModeTrapWitness (img : ByteArray) (baseAddr : BitVec 32) (mEnv : MmioEnv 32)
    (ms : MmioState 32) (s s' : CoreBridge.CoreWithRams) (g g' : PipeGhost)
    (inp : Core.CpuAclkIn.interp) : Type where
  w : BitVec 32
  cause : BitVec 4
  tval : BitVec 32
  hM2 : InM2Aperture baseAddr img.size
  hLo : baseAddr.toNat ≤ (absPc s.1).toNat
  h4 : (absPc s.1).toNat - baseAddr.toNat + 4 ≤ img.size
  hImgW : readU32LE img ((absPc s.1).toNat - baseAddr.toNat) = w
  hTrapWord :
    (w = 0x0000_0073#32 ∧ cause = 11#4 ∧ tval = 0#32) ∨
    (w = 0x0010_0073#32 ∧ cause = 3#4 ∧ tval = absPc s.1) ∨
    (w.extractLsb' 0 2 = 3#2 ∧ decode32 .RV32 w = none ∧ cause = 2#4 ∧ tval = 0#32)
  hExtMip0 : mEnv.extMip ms.tick = 0#32
  hNoRst : qget(inp.rst) = 0#1
  hNoCsrWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1 ∨
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.ctrl.mem.isCsr = 0#1
  hNoXret : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.envCtrl ≠ EnvCtrl.xret.toQ
  hHadExc : (CsrTrap.CsrMicroRec.ofQ (cpuCsrTrap s.1).2.1).excPipe.hadException = 1#1
  hCode : (CsrTrap.CsrMicroRec.ofQ (cpuCsrTrap s.1).2.1).excPipe.excCode = cause
  hTval : (CsrTrap.CsrMicroRec.ofQ (cpuCsrTrap s.1).2.1).excPipe.excBadAddr = tval
  hWbPc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.pc = absPc s.1
  hExtIn : (inp.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32
  hExtPrev : (CsrTrap.CsrFileRec.ofQ (cpuCsrTrap s.1).1).irqCsrs.extIrqPending = 0#32
  hNoRfWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
    (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.rfWe = 0#1
  hRfLink : g.archReg0 = qvecGet (cpuRegFile s.1).2.2.1 ∧
    g'.archReg0 = qvecGet (cpuRegFile s'.1).2.2.1
  hMemPc' : g'.archMem0 = g.archMem0 ∧
    absPc s'.1 = hwPackMtvecBase (CsrTrap.CsrFileRec.ofQ (cpuCsrTrap s.1).1).mTrap
  hNoIrq' : NoActiveIrq (cpuCsrTrap s'.1)

/-- **Unified M-Mode Core Transition Relation (`CoreMModeStep`):**
Every constructor genuinely consumes its live `CoreBusStep` / `CoreWithRamsStep` through
`MModeStepView` (`stepCpuAclk_mmodeView`) and `CoreCpuStepView`:
- **`rv32imStutter`, `rv32imM2Commit`:** derive ALL post-state architectural registers, memory, PC,
  and CSRs directly from live `CoreBusStep` via M3 `WbToKraken` +
  `coreWithRamsStep_quietCsr_preserves`.
- **`zicsrCommit`, `mModeTrapCommit`:** derive live `cpuCsrTrap s'.1`, `csrEarly`, `csrRmw`,
  `effPriv = M`, and trap/xret strobes directly from `CoreWithRamsStep` via `stepCpuAclk_mmodeView`
  + `CoreCsrBridge` (plus live `cpuRegFile` preservation on traps); `hArch'`/`hMemPc'` packages the
  multi-stage `PipeGhost` retirement contract (`rdVal` / `dmem` / `pc'`).
- **`hwStutter`, `cacheFlushCommit`, `mmioStoreCommit`:** derive BOTH live `cpuCsrTrap s'.1`
  preservation AND live `cpuRegFile s'.1` preservation (`g'.archReg0 = g.archReg0`) directly from
  `CoreWithRamsStep` via `MModeStepView` + `CoreBoot0OpsBridge` / `MmioFabricBridge`; `hMemPc'`
  packages the `PipeGhost` memory/PC retirement contract.
- **`rvc16Commit`, `amoM2Commit`, `mmioLoadCommit`:** derive live `cpuCsrTrap s'.1` preservation
  directly from `CoreWithRamsStep` via `MModeStepView` and compose `CoreBoot0OpsBridge` /
  `MmioFabricBridge`, with explicit `PipeGhost` retirement contracts `hArch'`/`hRel'`. -/
inductive CoreMModeStep (img : ByteArray) (baseAddr : BitVec 32) (mEnv : MmioEnv 32)
    (ms : MmioState 32) (s : CoreBridge.CoreWithRams) (busEnv : Bao1xBusEnvState) (g : PipeGhost)
    (inp : Core.CpuAclkIn.interp) (s' : CoreBridge.CoreWithRams) (busEnv' : Bao1xBusEnvState)
    (g' : PipeGhost) : Prop where
  | rv32imStutter (hInv : PipeGhostInv img baseAddr s busEnv g)
      (hInv' : PipeGhostInv img baseAddr s' busEnv' g')
      (hStep : CoreBusStep s busEnv inp s' busEnv')
      (hNoRst : qget(inp.rst) = 0#1) (hDbg : DebugMooreQuiescent qget(inp.dbgMoore))
      (hStut : qget((coreWbCommit s.1) .fire) = 0#1)
      (hDec : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
        IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
      (hQuietCsr : CoreQuietCsrStep s inp s') (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | hwStutter (kind : CoreMModeStutterKind) (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hNoFire : qget((coreWbCommit s.1) .fire) = 0#1)
      (hKindOk : match kind with
        | .rv32imPipeStutter => True
        | .icacheFlushSweep cnt => icacheFlushPhase (cpuICache s.1) = .flushing cnt ∧
            icLdrFlushCounter (icLoader (cpuICache s'.1)) = cnt + 1#8
        | .dcacheFlushSweep cnt => dcacheFlushPhase (cpuDCache s.1) = .flushing cnt ∧
            dcCtrlFlusherCounter (dcCtrl (cpuDCache s'.1)) = cnt + 1#8
        | .amoPhase1Wait =>
            (DataCache.DCacheCtrlRec.ofQ (dcCtrl (cpuDCache s.1))).amoResultValid = 0#1 ∧
            (DataCache.DCacheCtrlRec.ofQ (dcCtrl (cpuDCache s'.1))).amoResultValid = 1#1
        | .mmioFabricWait pa => InM0Addr pa ∨ InM1CsrAddr pa)
      (hQuietCsr : CoreQuietCsrStep s inp s')
      (hNoRfWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.rfWe = 0#1)
      (hRfLink : g.archReg0 = qvecGet (cpuRegFile s.1).2.2.1 ∧
        g'.archReg0 = qvecGet (cpuRegFile s'.1).2.2.1)
      (hMemPcEq : g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | rv32imM2Commit (hM2 : InM2Aperture baseAddr img.size)
      (hInv : PipeGhostInv img baseAddr s busEnv g)
      (hInv' : PipeGhostInv img baseAddr s' busEnv' g')
      (hStep : CoreBusStep s busEnv inp s' busEnv')
      (hNoRst : qget(inp.rst) = 0#1) (hDbg : DebugMooreQuiescent qget(inp.dbgMoore))
      (hCommit : qget((coreWbCommit s.1) .fire) = 1#1)
      (hDec : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
        qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
        IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
      (hRange : AddrInRange baseAddr img.size (absPc s.1))
      (hSafe : byteStep1 .rv32im img baseAddr (withExtMip mEnv ms) (fun _ => True))
      (hExtMip0 : mEnv.extMip ms.tick = 0#32) (hQuietCsr : CoreQuietCsrStep s inp s')
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | rvc16Commit (resetVec injectInst exp32 : BitVec 32) (ins : Instr) (mach' : MachineState 32)
      (hStep : CoreBridge.CoreWithRamsStep s inp s') (hM2 : InM2Aperture baseAddr img.size)
      (hPcDef : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = absPc s.1)
      (hLo : baseAddr.toNat ≤ (absPc s.1).toNat)
      (h2 : (absPc s.1).toNat - baseAddr.toNat + 2 ≤ img.size)
      (hExp : expandRvc .RV32 (readU16LE img ((absPc s.1).toNat - baseAddr.toNat)) = some exp32)
      (hDec32 : decode32 .RV32 exp32 = some ins)
      (hMem : bao1xMemWordMapped exp32 (absPc s.1) (withExtMip mEnv ms).data)
      (hDpOk :
        let nextPc64 := pc64 (absPc s.1 + 2#32)
        (bao1xDatapathStepRvc 1#1 exp32 (absPc s.1) (withExtMip mEnv ms).data
          (fun d' => .done ⟨d', nextPc64⟩)
          (fun tgt32 d' => if tgt32.toNat % 2 = 0 then .done ⟨d', pc64 tgt32⟩
            else .gp_unaligned tgt32 2)).All (fun st => st = mach'))
      (hExtMip0 : mEnv.extMip ms.tick = 0#32)
      (hCsrSame : mach'.data.csrs = (withExtMip mEnv ms).data.csrs)
      (hQuietCsr : CoreQuietCsrStep s inp s') (hPost : CoreMModePostHw img baseAddr s' busEnv')
      (hRel' : regsAgree32 g'.archReg0 mach'.data.regs ∧ g'.archReg0 ⟨0, by decide⟩ = 0#32 ∧
        memAgrees32 g'.archMem0 mach'.data.dmem ∧ mach'.pc = pc64 (absPc s'.1) ∧
        pcAligned2 (absPc s'.1))
  | cacheFlushCommit (w : BitVec 32) (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hWord : w = 0x0000_100f#32 ∨ w = 0x0000_500f#32) (hM2 : InM2Aperture baseAddr img.size)
      (hLo : baseAddr.toNat ≤ (absPc s.1).toNat)
      (h4 : (absPc s.1).toNat - baseAddr.toNat + 4 ≤ img.size)
      (hImgW : readU32LE img ((absPc s.1).toNat - baseAddr.toNat) = w)
      (hExtMip0 : mEnv.extMip ms.tick = 0#32) (hQuietCsr : CoreQuietCsrStep s inp s')
      (hNoRfWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.rfWe = 0#1)
      (hRfLink : g.archReg0 = qvecGet (cpuRegFile s.1).2.2.1 ∧
        g'.archReg0 = qvecGet (cpuRegFile s'.1).2.2.1)
      (hMemPc' : g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1 + 4#32)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | amoM2Commit (w oldVal : BitVec 32) (amo : AmoOp) (rd rs1 rs2 : Reg)
      (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hDec : decode32 .RV32 w = some ⟨.AMO_W amo rd rs1 rs2⟩)
      (hM2 : InM2Aperture baseAddr img.size) (hLo : baseAddr.toNat ≤ (absPc s.1).toNat)
      (h4 : (absPc s.1).toNat - baseAddr.toNat + 4 ≤ img.size)
      (hImgW : readU32LE img ((absPc s.1).toNat - baseAddr.toNat) = w)
      (hAddrM2 : InM2Addr (g.archReg0 rs1.toFin)) (hAddrAl4 : (g.archReg0 rs1.toFin).toNat % 4 = 0)
      (hMapped : readWord32? ms.mach.data.dmem (g.archReg0 rs1.toFin) = some oldVal)
      (hExtMip0 : mEnv.extMip ms.tick = 0#32) (hQuietCsr : CoreQuietCsrStep s inp s')
      (hArch' : g'.archReg0 = regFileWrite g.archReg0 rd.toFin oldVal ∧
        g'.archMem0 = g.archMem0.writeMasked32 (g.archReg0 rs1.toFin)
          (amo.eval oldVal (g.archReg0 rs2.toFin)) 0xF#4 ∧ absPc s'.1 = absPc s.1 + 4#32)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | zicsrCommit (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hWit : ZicsrCommitWitness img baseAddr mEnv ms s s' g g' inp)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | mModeTrapCommit (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hWit : MModeTrapWitness img baseAddr mEnv ms s s' g g' inp)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | mmioLoadCommit (len : Nat) (rd rs1 : Reg) (off : Int64)
      (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hFd : fetchDecode .rv32imacM img baseAddr ms.mach.pc =
        some (len, ⟨.LW rd { base := rs1, offset := .int64 off }⟩))
      (hIo : InM0Addr (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32) ∨
        InM1CsrAddr (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32))
      (hAl4 : (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32).toNat % 4 = 0)
      (hUnmapped : Mem.loadInt ms.mach.data.dmem
        (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32) 4 = none)
      (hExtMip0 : mEnv.extMip ms.tick = 0#32) (hQuietCsr : CoreQuietCsrStep s inp s')
      (hArch' : let addr := g.archReg0 rs1.toFin + off.toBitVec.setWidth 32
        g'.archReg0 = regFileWrite g.archReg0 rd.toFin (mEnv.mmioRead ms.tick addr 32) ∧
        g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1 + BitVec.ofNat 32 len)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
  | mmioStoreCommit (len : Nat) (rs1 rs2 : Reg) (off : Int64)
      (hStep : CoreBridge.CoreWithRamsStep s inp s')
      (hFd : fetchDecode .rv32imacM img baseAddr ms.mach.pc =
        some (len, ⟨.SW rs2 { base := rs1, offset := .int64 off }⟩))
      (hIo : InM0Addr (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32) ∨
        InM1CsrAddr (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32))
      (hAl4 : (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32).toNat % 4 = 0)
      (hUnmapped : Mem.loadInt ms.mach.data.dmem
        (g.archReg0 rs1.toFin + off.toBitVec.setWidth 32) 4 = none)
      (hExtMip0 : mEnv.extMip ms.tick = 0#32) (hQuietCsr : CoreQuietCsrStep s inp s')
      (hNoRfWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
        (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.rfWe = 0#1)
      (hRfLink : g.archReg0 = qvecGet (cpuRegFile s.1).2.2.1 ∧
        g'.archReg0 = qvecGet (cpuRegFile s'.1).2.2.1)
      (hMemPc' : g'.archMem0 = g.archMem0 ∧ absPc s'.1 = absPc s.1 + BitVec.ofNat 32 len)
      (hPost : CoreMModePostHw img baseAddr s' busEnv')
private theorem mkRelFromPost {img : ByteArray} {baseAddr : BitVec 32}
    {s' : CoreBridge.CoreWithRams} {busEnv' : Bao1xBusEnvState} {g' : PipeGhost}
    {ms' : MmioState 32} (hPost : CoreMModePostHw img baseAddr s' busEnv')
    (hRegs : regsAgree32 g'.archReg0 ms'.mach.data.regs) (hX0 : g'.archReg0 ⟨0, by decide⟩ = 0#32)
    (hMem : memAgrees32 g'.archMem0 ms'.mach.data.dmem) (hPc : ms'.mach.pc = pc64 (absPc s'.1))
    (hAl2 : pcAligned2 (absPc s'.1)) (hCsrs : csrsAgree32 (cpuCsrTrap s'.1).1 ms'.mach.data.csrs)
    (hNoIrq : NoActiveIrq (cpuCsrTrap s'.1)) :
    Bao1xCoreMModeRel img baseAddr s' busEnv' g' ms' :=
  { pipeRvc := hPost.pipeRvc', codeMemHasImg := hPost.codeMemHasImg', regsEq := hRegs,
    x0Zero := hX0, memEq := hMem, pcEq := hPc, absPcAligned2 := hAl2, csrsEq := hCsrs,
    noActiveIrq := hNoIrq, icacheFlushCoh := hPost.icFlushCoh',
    dcacheFlushCoh := hPost.dcFlushCoh' }
private theorem pcAligned2_add_len {pc : BitVec 32} {len : Nat} (hAl : pcAligned2 pc)
    (hLen : len = 2 ∨ len = 4) : pcAligned2 (pc + BitVec.ofNat 32 len) := by
  rcases hLen with rfl | rfl; · exact pcAligned2_add2 hAl
  · exact pcAligned2_add4 hAl
private theorem priv3_of_agree {hw : CsrTrap.CsrFile.interp} {kr : Kraken.RISCV.CsrFile 32}
    (hAgree : csrsAgree32 hw kr) : hw.1 = 3#2 := by
  have hp := hAgree.privM
  change Arch.VexRiscv.PrivMode.ofQ hw.1 = Arch.VexRiscv.PrivMode.machine at hp
  rcases bv2_cases hw.1 with h0 | h1 | h2 | h3
  · rw [h0] at hp; cases hp
  · rw [h1] at hp; cases hp
  · rw [h2] at hp; cases hp
  · exact h3
private theorem csrTrapEarly_mTrap_wires (inp : CsrTrap.CsrTrapEarlyIn.interp)
    (hPriv3 : inp.1.1.1 = 3#2) (hHad1 : inp.1.2.1.2.2.1.2.2.2.1 = 1#1)
    (hNoXret : inp.2.2.2.2.1.1 = 0#1 ∨ asBv3 inp.2.2.2.2.1.2.2.2.1 ≠ EnvCtrl.xret.toQ) :
    let e := CsrTrap.csrTrapEarlyMod.eval inp; let wt := e.2.2.2.2.2.2.2.1
    e.1 = 3#2 ∧ wt.2.2.2.1 = 1#1 ∧ wt.2.2.2.2.1 = 0#1 ∧
    wt.2.2.2.2.2.2.1 = 0#1 ∧ wt.2.2.2.2.2.2.2.1 = 0#1 := by
  rcases inp with ⟨⟨⟨p, _, _, _, _, _, _, _, _, _, ⟨⟩⟩,
    ⟨_, _, ⟨_, _, _, he, _, ⟨⟩⟩, _, _, ⟨⟩⟩, ⟨⟩⟩,
    ⟨_, _, gm, _, _, ⟨⟩⟩, _, _, ⟨wbV, _, _, wbEnv, _, _, _, _, ⟨⟩⟩, ⟨⟩⟩
  dsimp only at hPriv3 hHad1 hNoXret; subst hPriv3 hHad1
  have hXr : (wbV &&& BitVec.ofBool (asBv3 wbEnv == EnvCtrl.xret.toQ)) = 0#1 := by
    rcases hNoXret with h0 | hNe; · rw [h0]; simp
    · rw [beq_false_of_ne hNe]; simp
  have hGe : ∀ (x : BitVec 2), BitVec.ule x 3#2 = true := by decide
  rcases bv1_cases gm with rfl | rfl <;>
    refine ⟨by qdsimp [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
        CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype,
        Arch.VexRiscv.PrivMode.toQ]; exact ite_self 3#2, ?_, ?_,
      by change (((wbV &&& BitVec.ofBool (asBv3 wbEnv == EnvCtrl.xret.toQ)) &&& _) &&& _) = 0#1
         rw [hXr]; simp,
      by change (((wbV &&& BitVec.ofBool (asBv3 wbEnv == EnvCtrl.xret.toQ)) &&& _) &&& _) = 0#1
         rw [hXr]; simp⟩
  all_goals
    qdsimp [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
      CsrTrap.csrTrapEarlyBody, CsrTrap.trapDetectBody, CsrTrap.CsrTrapEarlyOut,
      CsrTrap.CsrTrapEarlyOutRec.qtype, CsrTrap.TrapDetectIn, CsrTrap.TrapDetectInRec.qtype,
      CsrTrap.TrapDetectOut, CsrTrap.TrapDetectOutRec.qtype, Arch.VexRiscv.PrivMode.qtype,
      Arch.VexRiscv.PrivMode.toQ, QType.interp]
    simp [hGe, bv1_one_or]
private theorem zicsrCommit_step_aux {img : ByteArray} {baseAddr : BitVec 32} {mEnv : MmioEnv 32}
    {ms : MmioState 32} {s s' : CoreBridge.CoreWithRams} {busEnv busEnv' : Bao1xBusEnvState}
    {g g' : PipeGhost} {inp : Core.CpuAclkIn.interp}
    (hRel : Bao1xCoreMModeRel img baseAddr s busEnv g ms)
    (hWStep : CoreBridge.CoreWithRamsStep s inp s')
    (hW : ZicsrCommitWitness img baseAddr mEnv ms s s' g g' inp)
    (hPost : CoreMModePostHw img baseAddr s' busEnv') :
    ∃ ms', MmioByteStep .rv32imacM img baseAddr mEnv ms ms' ∧
      Bao1xCoreMModeRel img baseAddr s' busEnv' g' ms' := by
  let fullIn := feedRamsToCpuAclk s.2 inp; obtain ⟨v⟩ := stepCpuAclk_mmodeView s.1 fullIn
  rcases v.hDecomp with ⟨_, _, _, _, _, _, hSrc, _, _, _⟩
  rcases v.hCsrTrap with ⟨hCsrE, hCsrESt, hCsrEWb, hRmw, hCsrN, hRstN, hStN, hEN, hRmwN, hExtN,
    hExN, _, _, _⟩
  have hRstEff : fullIn.1 = 0#1 := by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hW.hNoRst
  have hExtEff : (fullIn.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32 := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hW.hExtIn
  have hEffM : v.csrNextIn.2.2.1.1 = Arch.VexRiscv.PrivMode.machine.toQ := by
    rw [hEN, hCsrE]; change (if _ then 3#2 else v.csrEIn.1.1.1) = 3#2
    rw [hCsrESt, priv3_of_agree hRel.csrsEq]; split <;> rfl
  have hNoTrap := csrTrapEarly_noTrap_wires v.csrEIn (by rw [hCsrESt]; exact hW.hHadExc0)
    (by rw [hCsrESt]; exact hW.hPend0) (by rw [hCsrEWb]; exact hW.hNoXret)
  have hEx := hW.hExMatch
  let dc := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval hW.w)).ctrl
  have hSrcEq : v.srcOut.1 = (evalQFns AluBranchShift.srcPluginFn
      (0#1, ms.mach.data.regs.get (Reg.ofBitVec5 (hW.w.extractLsb' 15 5)), 0#32, absPc s.1,
       hW.w.extractLsb' 7 25, dc.src1Ctrl.toQ, dc.src2Ctrl.toQ, dc.src2ForceZero, dc.srcLessUns,
       dc.srcUseSubLess, ())).1 := by
    rw [hSrc]; qdsimp [evalQFns, AluBranchShift.srcPluginFn, AluBranchShift.srcPluginCore,
      AluBranchShift.SrcOut, AluBranchShift.SrcOut.qtype, AluBranchShift.SrcPluginIn,
      AluBranchShift.SrcPluginIn.qtype]
    rw [show (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).isRvc = 0#1 from hEx.2.1,
      show (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).inst = hW.w from hEx.2.2.1,
      show (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).rs1 = _ from hEx.2.2.2.1,
      show (StageRegs.ExStageRec.ofQ (cpuStages s.1).1).ctrl.src1Ctrl = _ from hEx.2.2.2.2.1]; rfl
  have hCsrStep : cpuCsrTrap s'.1 = CsrTrap.csrTrapNextMod.eval v.csrNextIn := by
    rw [hWStep.1]; exact hCsrN
  obtain ⟨ms', hMmio, _, _, hRegs', hMem', hCsr', hNoIrq', hPc'⟩ :=
    bao1x_zicsr_refines_mmioStep img baseAddr (absPc s.1) hW.w hW.ins hW.kind hW.isImm hW.rd
      hW.arg5 hW.csr g.archReg0 g.archMem0 mEnv ms (cpuCsrTrap s.1) v.csrEIn v.csrNextIn
      hW.hM2 hRel.pcEq hRel.absPcAligned2 hW.hLo hW.h4 hW.hImgW hW.hDec hW.hCls hW.hAcc
      hRel.regsEq hRel.memEq hRel.csrsEq hRel.noActiveIrq hW.hExtMip0 hW.hOh hCsrESt
      (hRstN.trans hRstEff) hStN (hEN.trans hCsrE) hEffM (by rw [hEN, hCsrE]; exact hNoTrap)
      (by rw [hRmwN, hRmw, hCsrE, hSrcEq, show (cpuStages s.1).1.2.2.1 = hW.w from hEx.2.2.1]; rfl)
      ⟨(hW.hNotStuck v).1, by rw [hExN, show (cpuStages s.1).1.1 = 1#1 from hEx.1,
        show (cpuStages s.1).1.2.2.1 = hW.w from hEx.2.2.1,
        show (cpuStages s.1).1.2.2.2.2.1.1.1.1 = _ from hEx.2.2.2.2.2.1,
        show (cpuStages s.1).1.2.2.2.2.1.1.2.2.1 = _ from hEx.2.2.2.2.2.2.1,
        show (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.1 = _ from hEx.2.2.2.2.2.2.2.1,
        show (cpuStages s.1).1.2.2.2.2.1.2.2.2.2.2.2.1 = _ from hEx.2.2.2.2.2.2.2.2]; rfl⟩
      (hW.hNotStuck v).2 (by rw [hExtN]; exact hExtEff) hW.hExtPrev
      (fun hw => by rw [hRmwN]; exact hW.hClean hw v)
  exact ⟨ms', hMmio, mkRelFromPost hPost
    (by have hA := hW.hArch'.1; rw [hCsrStep] at hA; rw [hA]; exact hRegs')
    (by rw [hW.hArch'.1]; split
        · exact (regFileWrite_at_x0 _ _ _).trans hRel.x0Zero
        · exact hRel.x0Zero)
    (hW.hArch'.2.1 ▸ hMem') (hW.hArch'.2.2 ▸ hPc')
    (hW.hArch'.2.2 ▸ pcAligned2_add4 hRel.absPcAligned2)
    (by rw [hCsrStep]; exact hCsr') (by rw [hCsrStep]; exact hNoIrq')⟩
private theorem mModeTrapCommit_step_aux {img : ByteArray} {baseAddr : BitVec 32}
    {mEnv : MmioEnv 32} {ms : MmioState 32} {s s' : CoreBridge.CoreWithRams}
    {busEnv busEnv' : Bao1xBusEnvState} {g g' : PipeGhost} {inp : Core.CpuAclkIn.interp}
    (hRel : Bao1xCoreMModeRel img baseAddr s busEnv g ms)
    (hWStep : CoreBridge.CoreWithRamsStep s inp s')
    (hW : MModeTrapWitness img baseAddr mEnv ms s s' g g' inp)
    (hPost : CoreMModePostHw img baseAddr s' busEnv') :
    ∃ ms', MmioByteStep .rv32imacM img baseAddr mEnv ms ms' ∧
      Bao1xCoreMModeRel img baseAddr s' busEnv' g' ms' := by
  let fullIn := feedRamsToCpuAclk s.2 inp; obtain ⟨v⟩ := stepCpuAclk_mmodeView s.1 fullIn
  rcases v.hCsrTrap with ⟨hCsrE, hCsrESt, hCsrEWb, _, hCsrN, hRstN, hStN, hEN, _, hExtN,
    hExN, hWbN, _, _⟩
  have hRstEff : fullIn.1 = 0#1 := by rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hW.hNoRst
  have hExtEff : (fullIn.2.2.1 &&& CsrTrap.cpuIrqPinMask) = 0#32 := by
    rcases inp with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩; exact hW.hExtIn
  have hNoWr : csrWrFireOf v.csrNextIn = 0#1 := by
    unfold csrWrFireOf; rw [hExN]; rcases hW.hNoCsrWr with h0 | h0
    · rw [show (cpuStages s.1).1.1 = 0#1 from h0]; simp
    · rw [show (cpuStages s.1).1.2.2.2.2.1.1.2.2.1 = 0#1 from h0]; simp
  have hWires := csrTrapEarly_mTrap_wires v.csrEIn
    (by rw [hCsrESt]; exact priv3_of_agree hRel.csrsEq)
    (by rw [hCsrESt]; exact hW.hHadExc) (by rw [hCsrEWb]; exact hW.hNoXret)
  have hRegsEq := hW.hRfLink.2.trans ((coreWithRamsStep_noRfWrite_preserves_regs hWStep
    hRel.pipeRvc.bootX0ClrZero hW.hNoRfWr).trans hW.hRfLink.1.symm)
  obtain ⟨ms', hMmio, _, _, hRegs', hMem', hCsr', hPc', hAl2'⟩ :=
    bao1x_mModeTrap_refines_mmioStep img baseAddr (absPc s.1) hW.w g.archReg0 g.archMem0 mEnv ms
      v.csrNextIn hW.cause hW.tval hW.hM2 hRel.pcEq hRel.absPcAligned2 hW.hLo hW.h4 hW.hImgW
      hW.hTrapWord hRel.regsEq hRel.memEq (hStN ▸ hRel.csrsEq) hW.hExtMip0 (hRstN.trans hRstEff)
      hNoWr (by rw [hEN, hCsrE]; exact hWires.1) (by rw [hEN, hCsrE]; exact hWires.2.1)
      (by rw [hEN, hCsrE]; exact hWires.2.2.1) (by rw [hEN, hCsrE]; exact hWires.2.2.2.1)
      (by rw [hEN, hCsrE]; exact hWires.2.2.2.2) (hStN ▸ hW.hHadExc) (hStN ▸ hW.hCode)
      (hStN ▸ hW.hTval) (by rw [hWbN]; exact hW.hWbPc) (by rw [hExtN]; exact hExtEff)
      (hStN ▸ hW.hExtPrev)
  exact ⟨ms', hMmio, mkRelFromPost hPost (hRegsEq ▸ hRegs') (hRegsEq ▸ hRel.x0Zero)
    (hW.hMemPc'.1 ▸ hMem') (by rw [hW.hMemPc'.2, ← hStN]; exact hPc')
    (by rw [hW.hMemPc'.2, ← hStN]; exact hAl2') (by rw [hWStep.1, hCsrN]; exact hCsr') hW.hNoIrq'⟩

/-- **Headline 1: Unified M-Mode Core Step Refinement (`bao1xCore_mmode_step_refines_kraken`):**
Every live `CoreMModeStep` either **stutters** (preserving `Bao1xCoreMModeRel` on the same `ms`) OR
**advances `Kraken.RISCV.MmioByteStep .rv32imacM` by 1 step** across all 8 M-mode commit classes,
consuming live `Core.stepCpuAclk` through `MModeStepView` (`stepCpuAclk_mmodeView`). -/
theorem bao1xCore_mmode_step_refines_kraken
    (img : ByteArray) (baseAddr : BitVec 32) (mEnv : MmioEnv 32) (ms : MmioState 32)
    (s s' : CoreBridge.CoreWithRams) (busEnv busEnv' : Bao1xBusEnvState)
    (g g' : PipeGhost) (inp : Core.CpuAclkIn.interp)
    (hRel : Bao1xCoreMModeRel img baseAddr s busEnv g ms)
    (hStep : CoreMModeStep img baseAddr mEnv ms s busEnv g inp s' busEnv' g') :
    Bao1xCoreMModeRel img baseAddr s' busEnv' g' ms ∨
    (∃ ms', MmioByteStep .rv32imacM img baseAddr mEnv ms ms' ∧
      Bao1xCoreMModeRel img baseAddr s' busEnv' g' ms') := by
  cases hStep with
  | rv32imStutter hInv hInv' hBus hNoRst hDbg hStut hDec hQuietCsr hPost =>
    have hK' := coreBusStep_stutter_preserves_kraken_rel img baseAddr s s' busEnv busEnv' inp g g'
      ms.mach hInv hInv' hBus hNoRst hDbg hStut hDec hInv'.bareMMode.hadExcZero
      hInv'.bareMMode.excValidsZero hRel.toBao1xKrakenRel
    have hCsr' := coreWithRamsStep_quietCsr_preserves hBus.1 hQuietCsr.feedBus
      hRel.csrsEq hRel.noActiveIrq
    have hAl2' : pcAligned2 (absPc s'.1) := by
      have hPcEq : absPc s'.1 = absPc s.1 := by
        simpa [pc64_setWidth32'] using congrArg (fun x : Int64 => x.toBitVec.setWidth 32)
          (hK'.pcEq.symm.trans hRel.pcEq)
      exact hPcEq ▸ hRel.absPcAligned2
    exact Or.inl (mkRelFromPost hPost hK'.regsEq hK'.x0Zero hK'.memEq hK'.pcEq hAl2'
      hCsr'.1 hCsr'.2.1)
  | hwStutter _ hWStep _ _ hQuietCsr hNoRfWr hRfLink hMemPcEq hPost =>
    have hCsr' := coreWithRamsStep_quietCsr_preserves hWStep hQuietCsr hRel.csrsEq hRel.noActiveIrq
    have hRegsEq := hRfLink.2.trans ((coreWithRamsStep_noRfWrite_preserves_regs hWStep
      hRel.pipeRvc.bootX0ClrZero hNoRfWr).trans hRfLink.1.symm)
    exact Or.inl (mkRelFromPost hPost (hRegsEq ▸ hRel.regsEq) (hRegsEq ▸ hRel.x0Zero)
      (hMemPcEq.1 ▸ hRel.memEq) (hMemPcEq.2 ▸ hRel.pcEq) (hMemPcEq.2 ▸ hRel.absPcAligned2)
      hCsr'.1 hCsr'.2.1)
  | rv32imM2Commit hM2 hInv hInv' hBus hNoRst hDbg hCommit hDec hRange hSafe hExtMip0 hQuietCsr
      hPost =>
    obtain ⟨ms', hMmio, _, _, hCsrEq, hK'⟩ := coreBusStep_rv32im_m2_refines_mmioStep img baseAddr
      s s' busEnv busEnv' inp g g' mEnv ms hM2 hInv hInv' hBus hNoRst hDbg hCommit hDec
      hInv'.bareMMode.hadExcZero hInv'.bareMMode.excValidsZero hRange hRel.toBao1xKrakenRel hSafe
    have hMipEq := (csrsAgree32_withExtMip_of_quiet hRel.csrsEq hQuietCsr.extPrev hExtMip0).1
    have hCsr' := coreWithRamsStep_quietCsr_preserves hBus.1 hQuietCsr.feedBus
      hRel.csrsEq hRel.noActiveIrq
    have hAl2' : pcAligned2 (absPc s'.1) := pcAligned2_of_aligned4 (by
      rw [hInv'.absPcEq]; unfold ghostOldestPc
      cases hW : g'.wbG with
      | some w => exact (hInv'.stageSpec.wbSpec w hW).pcAligned
      | none => cases hM : g'.memG with
        | some m => exact (hInv'.stageSpec.memSpec m hM).pcAligned
        | none => cases hE : g'.exG with
          | some e => exact (hInv'.stageSpec.exSpec e hE).pcAligned
          | none => exact hInv'.bareMMode.decodePcAligned)
    exact Or.inr ⟨ms', hMmio, mkRelFromPost hPost hK'.regsEq hK'.x0Zero hK'.memEq hK'.pcEq hAl2'
      (by rw [hCsrEq, hMipEq]; exact hCsr'.1) hCsr'.2.1⟩
  | rvc16Commit resetVec injectInst exp32 ins mach' hWStep hM2 hPcDef hLo h2 hExp hDec32 hMem hDpOk
      hExtMip0 hCsrSame hQuietCsr hPost hRel' =>
    have hR := (bao1x_rvc_step_refines_mmioStep img baseAddr (absPc s.1) busEnv.codeMem s resetVec
      injectInst exp32 ins mEnv ms mach' hRel.codeMemHasImg hM2 hRel.pipeRvc hPcDef hRel.pcEq
      hLo h2 hExp hDec32 hMem hDpOk).2.2.2.2.2
    have hMipEq := (csrsAgree32_withExtMip_of_quiet hRel.csrsEq hQuietCsr.extPrev hExtMip0).1
    have hCsr' := coreWithRamsStep_quietCsr_preserves hWStep hQuietCsr hRel.csrsEq hRel.noActiveIrq
    exact Or.inr ⟨{ mach := mach', mmioLog := ms.mmioLog, tick := ms.tick + 1 }, hR,
      mkRelFromPost hPost hRel'.1 hRel'.2.1 hRel'.2.2.1 hRel'.2.2.2.1 hRel'.2.2.2.2
        (by rw [hCsrSame]; dsimp only [withExtMip]; rw [hMipEq]; exact hCsr'.1) hCsr'.2.1⟩
  | cacheFlushCommit w hWStep hWord hM2 hLo h4 hImgW hExtMip0 hQuietCsr hNoRfWr hRfLink hMemPc'
      hPost =>
    have hMmio := (bao1x_cacheFlush_refines_kraken_nop img baseAddr (absPc s.1) w mEnv ms
      hWord hM2 hRel.pcEq hRel.absPcAligned2 hLo h4 hImgW).2.2.2.2.2.2
    have hMipEq := (csrsAgree32_withExtMip_of_quiet hRel.csrsEq hQuietCsr.extPrev hExtMip0).1
    have hCsr' := coreWithRamsStep_quietCsr_preserves hWStep hQuietCsr hRel.csrsEq hRel.noActiveIrq
    have hRegsEq := hRfLink.2.trans ((coreWithRamsStep_noRfWrite_preserves_regs hWStep
      hRel.pipeRvc.bootX0ClrZero hNoRfWr).trans hRfLink.1.symm)
    exact Or.inr ⟨_, hMmio, mkRelFromPost hPost (hRegsEq ▸ hRel.regsEq) (hRegsEq ▸ hRel.x0Zero)
      (hMemPc'.1 ▸ hRel.memEq) (hMemPc'.2 ▸ rfl) (hMemPc'.2 ▸ pcAligned2_add4 hRel.absPcAligned2)
      (by dsimp only; rw [hMipEq]; exact hCsr'.1) hCsr'.2.1⟩
  | amoM2Commit w oldVal amo rd rs1 rs2 hWStep hDec hM2 hLo h4 hImgW hAddrM2 hAddrAl4 hMapped
      hExtMip0 hQuietCsr hArch' hPost =>
    obtain ⟨_, _, ms', hMmio, _, _, hRegs', hMem', hCsrEq, hPc'⟩ := bao1x_amoM2_refines_kraken img
      baseAddr (absPc s.1) w amo rd rs1 rs2 g.archReg0 g.archMem0 mEnv ms oldVal hDec hM2 hRel.pcEq
      hRel.absPcAligned2 hLo h4 hImgW hRel.regsEq hRel.memEq hAddrM2 hAddrAl4 hMapped
    have hMipEq := (csrsAgree32_withExtMip_of_quiet hRel.csrsEq hQuietCsr.extPrev hExtMip0).1
    have hCsr' := coreWithRamsStep_quietCsr_preserves hWStep hQuietCsr hRel.csrsEq hRel.noActiveIrq
    exact Or.inr ⟨ms', hMmio, mkRelFromPost hPost (hArch'.1 ▸ hRegs')
      (by rw [hArch'.1]; exact (regFileWrite_at_x0 _ _ _).trans hRel.x0Zero) (hArch'.2.1 ▸ hMem')
      (hArch'.2.2 ▸ hPc') (hArch'.2.2 ▸ pcAligned2_add4 hRel.absPcAligned2)
      (by rw [hCsrEq, hMipEq]; exact hCsr'.1) hCsr'.2.1⟩
  | zicsrCommit hWStep hW hPost => exact Or.inr (zicsrCommit_step_aux hRel hWStep hW hPost)
  | mModeTrapCommit hWStep hW hPost => exact Or.inr (mModeTrapCommit_step_aux hRel hWStep hW hPost)
  | mmioLoadCommit len rd rs1 off hWStep hFd hIo hAl4 hUnmapped hExtMip0 hQuietCsr hArch' hPost =>
    obtain ⟨_, hLen, _⟩ := stepB_eq_execDecoded_of_fetchDecode hFd
    obtain ⟨_, ms', hMmio, _, _, hRegs', hMem', hCsrEq, hPc'⟩ := bao1x_mmioLoad32_refines_mmioStep
      img baseAddr (absPc s.1) len rd rs1 off g.archReg0 g.archMem0 mEnv ms hRel.pcEq hFd
      hRel.regsEq hRel.memEq hIo hAl4 hUnmapped
    have hMipEq := (csrsAgree32_withExtMip_of_quiet hRel.csrsEq hQuietCsr.extPrev hExtMip0).1
    have hCsr' := coreWithRamsStep_quietCsr_preserves hWStep hQuietCsr hRel.csrsEq hRel.noActiveIrq
    exact Or.inr ⟨ms', hMmio, mkRelFromPost hPost (hArch'.1 ▸ hRegs')
      (by rw [hArch'.1]; exact (regFileWrite_at_x0 _ _ _).trans hRel.x0Zero) (hArch'.2.1 ▸ hMem')
      (hArch'.2.2 ▸ hPc') (hArch'.2.2 ▸ pcAligned2_add_len hRel.absPcAligned2 hLen)
      (by rw [hCsrEq, hMipEq]; exact hCsr'.1) hCsr'.2.1⟩
  | mmioStoreCommit len rs1 rs2 off hWStep hFd hIo hAl4 hUnmapped hExtMip0 hQuietCsr hNoRfWr
      hRfLink hMemPc' hPost =>
    obtain ⟨_, hLen, _⟩ := stepB_eq_execDecoded_of_fetchDecode hFd
    obtain ⟨_, ms', hMmio, _, _, hRegs', hMem', hCsrEq, hPc'⟩ := bao1x_mmioStore32_refines_mmioStep
      img baseAddr (absPc s.1) len rs1 rs2 off g.archReg0 g.archMem0 mEnv ms hRel.pcEq hFd
      hRel.regsEq hRel.memEq hIo hAl4 hUnmapped
    have hMipEq := (csrsAgree32_withExtMip_of_quiet hRel.csrsEq hQuietCsr.extPrev hExtMip0).1
    have hCsr' := coreWithRamsStep_quietCsr_preserves hWStep hQuietCsr hRel.csrsEq hRel.noActiveIrq
    have hRegsEq := hRfLink.2.trans ((coreWithRamsStep_noRfWrite_preserves_regs hWStep
      hRel.pipeRvc.bootX0ClrZero hNoRfWr).trans hRfLink.1.symm)
    exact Or.inr ⟨ms', hMmio, mkRelFromPost hPost (hRegsEq ▸ hRegs') (hRegsEq ▸ hRel.x0Zero)
      (hMemPc'.1 ▸ hMem') (hMemPc'.2 ▸ hPc')
      (hMemPc'.2 ▸ pcAligned2_add_len hRel.absPcAligned2 hLen)
      (by rw [hCsrEq, hMipEq]; exact hCsr'.1) hCsr'.2.1⟩

/-- **Multi-Cycle M-Mode Core Trace (`CoreMModeTrace`):** `n` consecutive `CoreMModeStep`s. -/
inductive CoreMModeTrace (img : ByteArray) (baseAddr : BitVec 32) (mEnv : MmioEnv 32) :
    Nat → CoreBridge.CoreWithRams → Bao1xBusEnvState → PipeGhost → MmioState 32 →
    CoreBridge.CoreWithRams → Bao1xBusEnvState → PipeGhost → MmioState 32 → Prop where
  | refl (s : CoreBridge.CoreWithRams) (b : Bao1xBusEnvState) (g : PipeGhost) (ms : MmioState 32) :
      CoreMModeTrace img baseAddr mEnv 0 s b g ms s b g ms
  | stepStutter {n : Nat} {s0 s1 s2 : CoreBridge.CoreWithRams} {b0 b1 b2 : Bao1xBusEnvState}
      {g0 g1 g2 : PipeGhost} {ms0 ms2 : MmioState 32} (inp : Core.CpuAclkIn.interp)
      (hStep : CoreMModeStep img baseAddr mEnv ms0 s0 b0 g0 inp s1 b1 g1)
      (hStut : Bao1xCoreMModeRel img baseAddr s1 b1 g1 ms0)
      (hRest : CoreMModeTrace img baseAddr mEnv n s1 b1 g1 ms0 s2 b2 g2 ms2) :
      CoreMModeTrace img baseAddr mEnv (n + 1) s0 b0 g0 ms0 s2 b2 g2 ms2
  | stepCommit {n : Nat} {s0 s1 s2 : CoreBridge.CoreWithRams} {b0 b1 b2 : Bao1xBusEnvState}
      {g0 g1 g2 : PipeGhost} {ms0 ms1 ms2 : MmioState 32} (inp : Core.CpuAclkIn.interp)
      (hStep : CoreMModeStep img baseAddr mEnv ms0 s0 b0 g0 inp s1 b1 g1)
      (hAdv : MmioByteStep .rv32imacM img baseAddr mEnv ms0 ms1)
      (hRel1 : Bao1xCoreMModeRel img baseAddr s1 b1 g1 ms1)
      (hRest : CoreMModeTrace img baseAddr mEnv n s1 b1 g1 ms1 s2 b2 g2 ms2) :
      CoreMModeTrace img baseAddr mEnv (n + 1) s0 b0 g0 ms0 s2 b2 g2 ms2

/-- **Headline 2: Multi-Step M-Mode Trace Refinement (`bao1xCore_mmode_trace_refines_kraken`):** -/
theorem bao1xCore_mmode_trace_refines_kraken {img : ByteArray} {baseAddr : BitVec 32}
    {mEnv : MmioEnv 32} {n : Nat} {s0 sN : CoreBridge.CoreWithRams} {b0 bN : Bao1xBusEnvState}
    {g0 gN : PipeGhost} {ms0 msN : MmioState 32}
    (hRel0 : Bao1xCoreMModeRel img baseAddr s0 b0 g0 ms0)
    (hTr : CoreMModeTrace img baseAddr mEnv n s0 b0 g0 ms0 sN bN gN msN) :
    ∃ k : Nat, k ≤ n ∧ MmioByteSteps .rv32imacM img baseAddr mEnv k ms0 msN ∧
      Bao1xCoreMModeRel img baseAddr sN bN gN msN ∧
      (∃ pfx, msN.mmioLog = pfx ++ ms0.mmioLog) := by
  induction hTr with
  | refl s b g ms => exact ⟨0, Nat.le_refl 0, .refl (cfg := .rv32imacM) ms, hRel0, ⟨[], rfl⟩⟩
  | stepStutter _ _ hStut _ ih =>
    obtain ⟨k, hle, hS, hR, hL⟩ := ih hStut; exact ⟨k, Nat.le_succ_of_le hle, hS, hR, hL⟩
  | stepCommit _ _ hAdv hRel1 _ ih =>
    obtain ⟨k, hle, hS, hR, ⟨pfx, hL⟩⟩ := ih hRel1; obtain ⟨pfx1, hL1⟩ := hAdv.log_extends
    exact ⟨k + 1, Nat.succ_le_succ hle, .step hAdv hS, hR,
      ⟨pfx ++ pfx1, by rw [hL, hL1, List.append_assoc]⟩⟩

/-- **Cycle-Driven Trace Lifting (`bao1xCore_mmode_steps_to_trace`):** -/
theorem bao1xCore_mmode_steps_to_trace (img : ByteArray) (baseAddr : BitVec 32) (mEnv : MmioEnv 32)
    (n : Nat) (s : Nat → CoreBridge.CoreWithRams) (b : Nat → Bao1xBusEnvState)
    (g : Nat → PipeGhost) (inps : Nat → Core.CpuAclkIn.interp) (ms0 : MmioState 32)
    (hRel0 : Bao1xCoreMModeRel img baseAddr (s 0) (b 0) (g 0) ms0)
    (hAll : ∀ i < n, ∀ ms, Bao1xCoreMModeRel img baseAddr (s i) (b i) (g i) ms →
      CoreMModeStep img baseAddr mEnv ms (s i) (b i) (g i) (inps i)
        (s (i + 1)) (b (i + 1)) (g (i + 1))) :
    ∃ k msN, k ≤ n ∧ MmioByteSteps .rv32imacM img baseAddr mEnv k ms0 msN ∧
      Bao1xCoreMModeRel img baseAddr (s n) (b n) (g n) msN := by
  induction n with
  | zero => exact ⟨0, ms0, Nat.le_refl 0, .refl (cfg := .rv32imacM) ms0, hRel0⟩
  | succ m ih =>
    obtain ⟨k, msM, hle, hSM, hRM⟩ := ih (fun i hi => hAll i (Nat.lt_succ_of_lt hi))
    rcases bao1xCore_mmode_step_refines_kraken img baseAddr mEnv msM (s m) (s (m + 1)) (b m)
        (b (m + 1)) (g m) (g (m + 1)) (inps m) hRM (hAll m (Nat.lt_succ_self m) msM hRM)
        with hSt | ⟨ms', hA, hR'⟩
    · exact ⟨k, msM, Nat.le_succ_of_le hle, hSM, hSt⟩
    · exact ⟨k + 1, ms', Nat.succ_le_succ hle, hSM.trans (.step hA (.refl (cfg := .rv32imacM) ms')),
        hR'⟩

end
/-! ## 4. Zero-Hypothesis Concrete Non-Vacuity Witness at Boot0 Entry (`0x6000_0000`) -/
/-- Concrete 8-byte Boot0 entry image at `0x6000_0000`:
`0x6000_0000: 0x0000_500f` (`cflush.d.l1`, non-M3) and
`0x6000_0004: 0x3000_006f` (`jal x0, +0x300`, M3). -/
private def nvBoot0EntryImg : ByteArray :=
  ByteArray.mk #[0x0f, 0x50, 0x00, 0x00, 0x6f, 0x00, 0x00, 0x30]
private def nvDummyImg : ByteArray := ByteArray.mk #[0x13, 0x00, 0x00, 0x00, 0x6f, 0x00, 0x00, 0x30]
private def nvCodeMem : PhysMem := fun a =>
  if a = 0x6000_0000#32 then 0x0f#8 else if a = 0x6000_0001#32 then 0x50#8
  else if a = 0x6000_0004#32 then 0x6f#8 else if a = 0x6000_0007#32 then 0x30#8 else 0x00#8
private def nvDummyCodeMem : PhysMem := fun a =>
  if a = 0x6000_0000#32 then 0x13#8 else if a = 0x6000_0004#32 then 0x6f#8
  else if a = 0x6000_0007#32 then 0x30#8 else 0x00#8
private def nvZeroMem : PhysMem := fun _ => 0x00#8
private def nvZeroRams : CacheRams16 :=
  { icacheBanks := fun _ => { mem := fun _ => 0#64, rdReg := 0#64 },
    icacheTags := fun _ => { mem := fun _ => 0#22, rdReg := 0#22 },
    dcacheTags := fun _ => { mem := fun _ => 0#22, rdReg := 0#22 },
    dcacheData := fun _ => { mem := fun _ => 0#32, rdReg := 0#32 } }
private def nvNopEntry : StageGhostEntry :=
  { pc := BOOT0_RESET_PC, inst := 0x0000_0013#32, rs1Val := 0#32, rs2Val := 0#32, wbData := 0#32,
    nextPc := 0x6000_0004#32, isStore := false, storeAddr := 0#32, storeData := 0#32 }
private def nvJalEntry : StageGhostEntry :=
  { pc := 0x6000_0004#32, inst := 0x3000_006f#32, rs1Val := 0#32, rs2Val := 0#32,
    wbData := 0x6000_0008#32, nextPc := 0x6000_0304#32, isStore := false, storeAddr := 0#32,
    storeData := 0#32 }
private def nvMkCpuState (wbV memV : BitVec 1) (pcDec : BitVec 32) : CpuAclkState.interp :=
  let wbCtrl : StageRegs.WbCtrlRec := ⟨EnvCtrl.none.toQ, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
  let dcJal := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x3000_006f#32)).ctrl
  let ft : Fetch.FetchStateRec :=
    { pcReg := pcDec, inc := 0#1, booted := 1#1, s1InValid := 0#1, s2Valid := 0#1, s2Pc := pcDec }
  let dec : Fetch.DecompStateRec :=
    { decodePc := pcDec, bufData := 0#16, bufValid := 0#1, bufValidLatch := 0#1,
      throw2Latch := 0#1, throw2Reg := 0#1 }
  let mem : StageRegs.MemStageRec :=
    { valid := memV, pc := 0x6000_0004#32, inst := ⟨0#2, 0#2, 0#2, 0#3, 0#5⟩,
      ctrl := ⟨wbCtrl, dcJal.bypMem, 0#1, 0#1, ShiftCtrl.disable.toQ⟩, rs1 := 0#32, branchDo := 0#1,
      rfData := 0x6000_0008#32, storeData := 0#32, shiftRight := 0#32,
      branchCalcHi31 := (0x6000_0008#32 : BitVec 32).extractLsb' 1 31 }
  let wb : StageRegs.WbStageRec :=
    { valid := wbV, pc := BOOT0_RESET_PC, inst := ⟨0#2, 0#3, 0#5⟩, ctrl := wbCtrl, rfData := 0#32,
      storeData := 0#32 }
  let stgs : StageRegs.PipeStagesStateRec :=
    ⟨StageRegs.ExStageRec.ofQ (QType.default _), mem, wb, ⟨0#1, 0#1⟩⟩
  let rf : RegFile.RegFileStateRec := ⟨0#1, ⟨0#1, 0#5, 0#32⟩, QVec.replicate 32 0#32⟩
  let cf : CsrTrap.CsrFileRec :=
    { privilege := Arch.VexRiscv.PrivMode.machine,
      mstatus := ⟨Arch.VexRiscv.PrivMode.machine, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩,
      satp := ⟨0#1, 0#9, 0#22⟩, medeleg := 0#12,
      mTrap := ⟨BOOT0_RESET_PC.extractLsb' 2 30, 0#2, 0#32, 0#1, 0#4, 0#32, 0#32⟩,
      sTrap := CsrTrap.TrapRegsRec.ofQ (QType.default _),
      irqCsrs := CsrTrap.IrqCsrsStateRec.ofQ (QType.default _),
      misa := CsrTrap.MisaStateRec.ofQ (QType.default _), mcycle := 0#64, minstret := 0#64 }
  let ic : ICache.ICacheStateRec :=
    ⟨ICache.ICacheDecodeStateRec.ofQ (QType.default _),
      ⟨0#1, 0#27, 0#1, 0#1, 0x80#8, 1#1, 0#1, 0#2, 0#2⟩⟩
  let dc : DataCache.DataCacheStateRec :=
    ⟨DataCache.DCacheStageARec.ofQ (QType.default _),
      DataCache.DCacheMmuRspRec.ofQ (QType.default _),
      DataCache.DCacheStageBRec.ofQ (QType.default _),
      ⟨0#32, 0#1, 0#1, 0x80#8, 0#1, 0#1, 0#1, 0#1, 0#3, 1#4, 0#1, 0#1⟩⟩
  let axi : DbusAxi.DbusAxiStateRec :=
    ⟨DbusAxi.DbusCmdStageRec.ofQ (QType.default _), DbusAxi.DbusCmdStageRec.ofQ (QType.default _),
      0#3, 0#1, 1#1, 1#1, DbusAxi.DbusRspRec.ofQ (QType.default _)⟩
  (ft.toQ, dec.toQ, stgs.toQ, rf.toQ, QType.default _, QType.default _,
   (cf.toQ, (CsrTrap.CsrMicroRec.ofQ (QType.default _)).toQ, ()), QType.default _,
   ic.toQ, dc.toQ, axi.toQ, ())
private def nvCore0 : CoreBridge.CoreWithRams := (nvMkCpuState 1#1 1#1 0x6000_0304#32, nvZeroRams)
private def nvEmptyCore0 : CoreBridge.CoreWithRams :=
  (nvMkCpuState 0#1 0#1 0x6000_0304#32, nvZeroRams)
private def nvBus0 : Bao1xBusEnvState := Bao1xBusEnvState.init nvCodeMem nvZeroMem
private def nvDummyBus0 : Bao1xBusEnvState := Bao1xBusEnvState.init nvDummyCodeMem nvZeroMem
private def nvGhost0 : PipeGhost :=
  ⟨none, some nvJalEntry, some nvNopEntry, fun _ => 0#32, nvZeroMem⟩
private def nvEmptyGhost0 : PipeGhost := ⟨none, none, none, fun _ => 0#32, nvZeroMem⟩
private def nvCpuIn0 : Core.CpuAclkIn.interp :=
  (0#1, BOOT0_RESET_PC, 0#32, QType.default _, QType.default _, QType.default _,
   QType.default _, 0#1, ())
private def nvMmioEnv0 : MmioEnv 32 := ⟨fun _ _ b => 0#b, fun _ => 0#32⟩
private def nvMmioState0 : MmioState 32 :=
  ⟨⟨⟨{}, {}, { mstatus := 0x0000_1800#32, mtvec := BOOT0_RESET_PC }⟩, pc64 BOOT0_RESET_PC⟩, [], 0⟩
private def nvEmptyMmioState : MmioState 32 :=
  ⟨⟨nvMmioState0.mach.data, pc64 0x6000_0304#32⟩, [], 0⟩
private theorem nv_hasBytes8 {m : PhysMem} {img : ByteArray} (hSz : img.size = 8)
    (hAll : ∀ k : Fin 8, m (BOOT0_RESET_PC + BitVec.ofNat 32 k.val) =
      (img[k.val]'(by omega)).toBitVec) : PhysMemHasBytes m BOOT0_RESET_PC img :=
  fun i hi => hAll ⟨i, hSz ▸ hi⟩
private theorem nv_codeMem_hasImg : PhysMemHasBytes nvCodeMem BOOT0_RESET_PC nvBoot0EntryImg :=
  nv_hasBytes8 rfl (by decide)
private theorem nv_dummyMem_hasImg : PhysMemHasBytes nvDummyCodeMem BOOT0_RESET_PC nvDummyImg :=
  nv_hasBytes8 rfl (by decide)
private theorem nv_mkBare (wbV memV : BitVec 1) :
    let s : CoreBridge.CoreWithRams := (nvMkCpuState wbV memV 0x6000_0304#32, nvZeroRams)
    CoreBareMModeInv s ∧ qvecGet (cpuRegFile s.1).2.2.1 = (fun _ => 0#32) ∧
    (∀ b : Bao1xBusEnvState, b.extMem = nvZeroMem →
      applyPendingDbusWrites (cpuDbusAxi s.1) b.extMem = nvZeroMem) ∧
    ICacheCodeCoherent nvBoot0EntryImg BOOT0_RESET_PC s ∧
    ICacheCodeCoherent nvDummyImg BOOT0_RESET_PC s ∧
    (∀ fl, DCacheMemCoherent s nvZeroMem fl) := by
  intro s
  have hEx0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1 := rfl
  have hS2V0 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1 := rfl
  have hS2m0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).s2m.valid = 0#1 := rfl
  have hM2s0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).m2s.valid = 0#1 := rfl
  have hBare : CoreBareMModeInv s :=
    { coreInv := CoreInvBundle.holds_intro coreInvConcrete s
        ⟨fun _ => by dsimp only [s, nvMkCpuState, cpuFetch, Fetch.FetchStateRec.ofQ,
           Fetch.FetchStateRec.toQ, QPath.get, QType.structGetAt]; decide, fun ⟨h, _⟩ => by cases h⟩
        ⟨fun h => (by rw [hEx0] at h; cases h), fun _ h => (by cases h), fun _ h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        ⟨fun _ => rfl, fun h => (by cases h)⟩
        (by dsimp only [coreInvConcrete, concreteMulDivInv, s, nvMkCpuState, cpuMulDiv,
              QType.default, QType.defaultStruct, QPath.get, QType.structGetAt]; decide)
        (fun _ h => by cases h)
        ⟨by simp [privBitsIsArch, s, nvMkCpuState, cpuCsrTrap, CsrTrap.CsrFileRec.toQ,
              Arch.VexRiscv.PrivMode.toQ, Arch.VexRiscv.PrivMode.ofQ, Arch.VexRiscv.PrivMode.isArch,
              QPath.get, QType.structGetAt],
         by simp [privBitsIsArch, s, nvMkCpuState, cpuCsrTrap, CsrTrap.CsrFileRec.toQ,
              CsrTrap.MstatusStateRec.toQ, Arch.VexRiscv.PrivMode.toQ, Arch.VexRiscv.PrivMode.ofQ,
              Arch.VexRiscv.PrivMode.isArch, QPath.get, QType.structGetAt],
         fun h => (by cases h), Or.inl rfl⟩
        ⟨by dsimp only [ptwStateIsArchBv, asPtwBv3, s, nvMkCpuState, cpuMmu, QType.default,
              QType.defaultStruct, QPath.get, QType.structGetAt]; decide, fun h => absurd rfl h⟩
        ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩,
         by dsimp only [isOneHot4, s, nvMkCpuState, cpuDCache, dcCtrl, dcCtrlLoaderWays,
              DataCache.DataCacheStateRec.toQ, DataCache.DCacheCtrlRec.toQ, QPath.get,
              QType.structGetAt]; decide,
         fun _ => ⟨rfl, rfl⟩, fun h => (by cases h), fun _ _ _ _ _ _ h => (by cases h),
         fun _ _ _ _ _ h => (by cases h)⟩
        ⟨⟨fun h => (by rw [hM2s0] at h; cases h), Or.inl rfl,
          by dsimp only [s, nvMkCpuState, cpuDbusAxi, DbusAxi.DbusAxiStateRec.ofQ,
               DbusAxi.DbusAxiStateRec.toQ, QPath.get, QType.structGetAt]; decide⟩,
         ⟨rfl, fun h => (by rw [hS2m0] at h; cases h), fun h => (by rw [hM2s0] at h; cases h)⟩⟩
        (fun h => by rw [hEx0] at h; cases h),
      aesMutex := ⟨fun h => (by rw [hEx0] at h; cases h), fun _ h => (by cases h),
        fun _ h => (by cases h)⟩,
      bootX0ClrZero := rfl, fetchBooted := rfl, privMachine := rfl, satpBare := rfl,
      mieZero := rfl, sieZero := rfl, hadExcZero := rfl, excValidsZero := rfl,
      pendingIrqZero := rfl, decompBufZero := rfl, decompThrow2Zero := rfl,
      pcRegAligned := by dsimp only [s, nvMkCpuState, cpuFetch, Fetch.FetchStateRec.ofQ,
        Fetch.FetchStateRec.toQ, QPath.get, QType.structGetAt]; decide,
      s2PcAligned := by dsimp only [s, nvMkCpuState, cpuFetch, Fetch.FetchStateRec.ofQ,
        Fetch.FetchStateRec.toQ, QPath.get, QType.structGetAt]; decide,
      decodePcAligned := by dsimp only [s, nvMkCpuState, cpuDecomp, Fetch.DecompStateRec.ofQ,
        Fetch.DecompStateRec.toQ, QPath.get, QType.structGetAt]; decide,
      dcFlushWaitDoneZero := rfl, dcFlushStartZero := rfl,
      dcFlushDone := by dsimp only [s, nvMkCpuState, cpuDCache, dcCtrl, dcCtrlFlusherCounter,
        DataCache.DataCacheStateRec.toQ, DataCache.DCacheCtrlRec.toQ, QPath.get,
        QType.structGetAt]; decide,
      icFlushPendZero := rfl,
      icFlushDone := by dsimp only [s, nvMkCpuState, cpuICache, icLoader, icLdrFlushCounter,
        ICache.ICacheStateRec.toQ, ICache.ICacheLoaderStateRec.toQ, QPath.get,
        QType.structGetAt]; decide,
      icFlushReadyPrevOne := rfl, ptwIdle := rfl, ptwShareZero := ⟨rfl, rfl⟩,
      dbusForkEnOne := ⟨rfl, rfl⟩, icDecTlbBypass := fun h => (by rw [hS2V0] at h; cases h) }
  refine ⟨hBare, by funext ⟨i, hi⟩; exact
      (by decide : ∀ k : Fin 32, qvecGet (QVec.replicate 32 0#32) k = 0#32) ⟨i, hi⟩,
    fun b hb => by unfold applyPendingDbusWrites applyDbusCmdStage; simp [
      show qget((qget((cpuDbusAxi s.1) .m2s)) .valid) = 0#1 from hM2s0,
      show qget((qget((cpuDbusAxi s.1) .s2m)) .valid) = 0#1 from hS2m0, hb],
    ⟨fun _ _ _ h => (by cases h), fun h => (by cases h), fun h _ => (by rw [hS2V0] at h; cases h)⟩,
    ⟨fun _ _ _ h => (by cases h), fun h => (by cases h), fun h _ => (by rw [hS2V0] at h; cases h)⟩,
    fun _ => ⟨fun _ _ _ h => (by cases h), fun h => (by cases h),
      fun h => (by rw [hS2m0] at h; cases h), fun h => (by rw [hM2s0] at h; cases h)⟩⟩
private theorem nv_nop_exec :
    InstExecMatchesDatapath BOOT0_RESET_PC 0x0000_0013#32 (fun _ => 0#32) nvZeroMem
      nvNopEntry.rd nvNopEntry.wbData nvNopEntry.nextPc (nvNopEntry.applyMem nvZeroMem) := by
  refine ⟨by unfold IsBareMModeRv32imInst; decide, ?_⟩
  dsimp only [nvNopEntry, StageGhostEntry.rd, StageGhostEntry.applyMem, StageGhostEntry.ctrl,
    StageGhostEntry.decoded]
  rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x0000_0013#32)).ctrl.memEn =
    0#1 by decide]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
  exact ⟨by decide, by decide, by decide, rfl⟩
private theorem nv_jal_exec :
    InstExecMatchesDatapath 0x6000_0004#32 0x3000_006f#32 (fun _ => 0#32) nvZeroMem
      nvJalEntry.rd nvJalEntry.wbData nvJalEntry.nextPc (nvJalEntry.applyMem nvZeroMem) := by
  refine ⟨by unfold IsBareMModeRv32imInst; decide, ?_⟩
  dsimp only [nvJalEntry, StageGhostEntry.rd, StageGhostEntry.applyMem, StageGhostEntry.ctrl,
    StageGhostEntry.decoded]
  rw [show (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval 0x3000_006f#32)).ctrl.memEn =
    0#1 by decide]; simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte]
  exact ⟨by decide, by decide, by decide, rfl⟩
private theorem nv_dummyPipeInv0 :
    PipeGhostInv nvDummyImg BOOT0_RESET_PC nvCore0 nvDummyBus0 nvGhost0 := by
  obtain ⟨hBare, hReg0, hPend, _, hIcCoh, hDcCoh⟩ := nv_mkBare 1#1 1#1
  have hP0 := hPend nvDummyBus0 rfl
  have hR0 : nvDummyBus0.codeMem.readWord32 BOOT0_RESET_PC = 0x0000_0013#32 := by
    dsimp only [nvDummyBus0, Bao1xBusEnvState.init]
    unfold PhysMem.readWord32 nvDummyCodeMem BOOT0_RESET_PC; decide
  have hR4 : nvDummyBus0.codeMem.readWord32 0x6000_0004#32 = 0x3000_006f#32 := by
    dsimp only [nvDummyBus0, Bao1xBusEnvState.init]
    unfold PhysMem.readWord32 nvDummyCodeMem; decide
  exact
    { bareMMode := hBare, icacheCoherent := hIcCoh, dcacheCoherent := hP0 ▸ hDcCoh false,
      codeMemHasImg := nv_dummyMem_hasImg, awPendingFalse := rfl, archReg0Eq := hReg0.symm,
      archMem0Eq := hP0.symm,
      wbPresence := by dsimp only [nvGhost0, nvCore0, nvMkCpuState, cpuStages,
        StageRegs.PipeStagesStateRec.ofQ, StageRegs.PipeStagesStateRec.toQ,
        StageRegs.WbStageRec.ofQ, StageRegs.WbStageRec.toQ, QPath.get, QType.structGetAt]; decide,
      memPresence := by dsimp only [nvGhost0, nvCore0, nvMkCpuState, cpuStages,
        StageRegs.PipeStagesStateRec.ofQ, StageRegs.PipeStagesStateRec.toQ,
        StageRegs.MemStageRec.ofQ, StageRegs.MemStageRec.toQ, QPath.get, QType.structGetAt]; decide,
      exPresence := by dsimp only [nvGhost0, nvCore0, nvMkCpuState, cpuStages,
        StageRegs.PipeStagesStateRec.ofQ, StageRegs.PipeStagesStateRec.toQ,
        StageRegs.ExStageRec.ofQ, StageRegs.ExStageRec.toQ, QType.default, QType.defaultStruct,
        QPath.get, QType.structGetAt]; decide,
      stageSpec :=
        { wbSpec := fun w hw => by
            cases hw; exact
              { fetchedCode := hR0, pcAligned := rfl, nextPcAligned := rfl, rs1Match := rfl,
                rs2Match := rfl, isStoreDef := by decide, execMatch := nv_nop_exec, pcMatch := rfl,
                funct3Match := rfl, rdMatch := rfl,
                ctrlMatch := ⟨rfl, rfl, by decide, by decide, fun h => (by cases h), by decide,
                  by decide⟩,
                mulDataMatch := fun h => (by cases h), aluDataMatch := fun _ _ => rfl,
                memStageBMatch := fun h => (by cases h) },
          memSpec := fun m hm => by
            cases hm; refine
              { fetchedCode := hR4, pcAligned := rfl, nextPcAligned := rfl, rs1Match := rfl,
                rs2Match := rfl, isStoreDef := by decide, execMatch := nv_jal_exec,
                stageMatch := ?_, mulStage1Match := fun h => (by cases h),
                divDoneMatch := fun h => (by cases h) }
            dsimp only [nvJalEntry, nvCore0, nvMkCpuState, cpuStages, StageGhostEntry.ctrl,
              StageGhostEntry.decoded, StageRegs.PipeStagesStateRec.ofQ,
              StageRegs.PipeStagesStateRec.toQ, StageRegs.MemStageRec.ofQ,
              StageRegs.MemStageRec.toQ, StageRegs.MemInstFieldsRec.ofQ,
              StageRegs.MemInstFieldsRec.toQ, StageRegs.MemCtrlRec.ofQ, StageRegs.MemCtrlRec.toQ,
              StageRegs.WbCtrlRec.ofQ, StageRegs.WbCtrlRec.toQ, QPath.get, QType.structGetAt]
            exact ⟨rfl, by decide, by decide, rfl, rfl, by decide, by decide,
              fun h => (by cases h), by decide, by decide, rfl, rfl, by decide, rfl, rfl,
              by decide, by decide, by decide, by decide, by decide, fun h => (by cases h)⟩,
          exSpec := fun _ h => (by cases h),
          pcChain := ⟨fun w hw => (by cases hw; rfl), fun m hm => (by cases hm; intro _; rfl),
            fun _ h => (by cases h)⟩ },
      absPcEq := by
        rw [absPc_of_bareMMode nvCore0 hBare]
        dsimp only [ghostOldestPc, nvGhost0, nvNopEntry, nvCore0, nvMkCpuState, cpuStages,
          StageRegs.PipeStagesStateRec.ofQ, StageRegs.PipeStagesStateRec.toQ,
          StageRegs.WbStageRec.ofQ, StageRegs.WbStageRec.toQ, QPath.get, QType.structGetAt]; simp }
private structure NvIdleCaches (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState) : Prop where
  icTags0 : ∀ (w : Fin 4) (set : BitVec 7), tagWordValid ((s.2.icacheTags w).mem set) = 0#1
  icRd0 : ∀ w : Fin 4, tagWordValid (s.2.icacheTags w).rdReg = 0#1
  decHit0 : (ICache.ICacheDecodeStateRec.ofQ (icDecode (cpuICache s.1))).hitValid = 0#1
  dcTags0 : ∀ (w : Fin 4) (set : BitVec 7), tagWordValid ((s.2.dcacheTags w).mem set) = 0#1
  icIdle : icLdrValid (icLoader (cpuICache s.1)) = 0#1
  dcIdle : dcCtrlLoaderValid (dcCtrl (cpuDCache s.1)) = 0#1
  s2m0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).s2m.valid = 0#1
  m2s0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).m2s.valid = 0#1
  rsp0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).rsp.valid = 0#1
  burst0 : env.burstActive = false
  envR0 : env.rValid = 0#1
  envB0 : env.bValid = 0#1
private theorem nv_cohs_of_idle {s : CoreBridge.CoreWithRams} {b : Bao1xBusEnvState}
    {pc : BitVec 32} (hBare : CoreBareMModeInv s) (hC : NvIdleCaches s b)
    (hImg : PhysMemHasBytes b.codeMem BOOT0_RESET_PC nvBoot0EntryImg)
    (hS2Pc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc = pc)
    (hDecPc : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = pc) :
    ICacheCodeCoherent nvBoot0EntryImg BOOT0_RESET_PC s ∧
    (∀ fl, DCacheMemCoherent s (applyPendingDbusWrites (cpuDbusAxi s.1) b.extMem) fl) ∧
    CoreMModePostHw nvBoot0EntryImg BOOT0_RESET_PC s b := by
  have hIc : ICacheCodeCoherent nvBoot0EntryImg BOOT0_RESET_PC s :=
    ⟨fun _ _ _ h => (by rw [hC.icTags0] at h; cases h), fun h => (by rw [hC.icIdle] at h; cases h),
     fun _ hHit => (by exfalso; rw [show qget((icDecode (cpuICache s.1)) .hitValid) = 0#1 from
       hC.decHit0] at hHit; cases hHit)⟩
  have hDc : ∀ fl, DCacheMemCoherent s (applyPendingDbusWrites (cpuDbusAxi s.1) b.extMem) fl :=
    fun _ => ⟨fun _ _ _ h => (by rw [hC.dcTags0] at h; cases h),
      fun h => (by rw [hC.dcIdle] at h; cases h), fun h => (by rw [hC.s2m0] at h; cases h),
      fun h => (by rw [hC.m2s0] at h; cases h)⟩
  exact ⟨hIc, hDc, ⟨pipeRvcInv_of_bareMMode b.codeMem hBare (by rw [hS2Pc, hDecPc]), hImg,
    ⟨by simp [icacheFlushPhase, hBare.icFlushDone], hIc,
      fun _ h => by simp [icacheFlushPhase, hBare.icFlushDone] at h⟩,
    ⟨by simp [dcacheFlushPhase, hBare.dcFlushDone], hDc true,
      fun _ h => by simp [dcacheFlushPhase, hBare.dcFlushDone] at h⟩⟩⟩
private theorem nv_stitch_valid_zero {s : CoreBridge.CoreWithRams} {fullIn : Core.CpuAclkIn.interp}
    {ibusV : BitVec 1} {icData : BitVec 32} (hIbus0 : ibusV = 0#1)
    (hDbgFsm : fullIn.2.2.2.2.2.2.1.2.2.1.1 = Debug.InjectFsm.idle.toQ) :
    (Fetch.rvcStitcher (var := QType.interp) (fn := QType.interpFn)
      (Decode.rvcDecomp.body QType.interp QType.interpFn).interp (.var qget(s.1 .decomp))
      (.var (qget(s.1 .fetch).2.2.2.2.2.1.extractLsb' 1 1)) (.var ibusV) (.var icData)
      (.var fullIn.2.2.2.2.2.2.1.2.2.1.1) (.var fullIn.2.2.2.2.2.2.1.2.2.1.2.2.1)
      (.var fullIn.2.2.2.2.2.2.1.2.2.1.2.1)).interp.2.2.2.2.2.1 = 0#1 := by
  rw [hIbus0, hDbgFsm]
  qdsimp [Fetch.rvcStitcher, Fetch.RvcStitchOut, Fetch.RvcStitchOutRec.qtype,
    Fetch.DecompState, Fetch.DecompStateRec.qtype, Debug.InjectFsm.toQ]; simp
private theorem nv_memAct0 {s : CoreBridge.CoreWithRams}
    (hWb : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.memEn = 0#1 ∧
       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.envCtrl = EnvCtrl.none.toQ)) :
    (qget(s.1 .stages).2.2.1.1 &&& qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.1) = 0#1 := by
  rcases hWb with hW0 | ⟨hM0, _⟩
  · rw [show qget(s.1 .stages).2.2.1.1 = 0#1 from hW0]; simp
  · rw [show qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.1 = 0#1 from hM0]; simp
private theorem nv_idle_caches_step {s s' : CoreBridge.CoreWithRams} {env env' : Bao1xBusEnvState}
    {inp : Core.CpuAclkIn.interp} (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1) (hDbg : DebugMooreQuiescent qget(inp.dbgMoore))
    (hBare : CoreBareMModeInv s) (hS2V0 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1)
    (hEx0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1)
    (hWbQuiet : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.memEn = 0#1 ∧
       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.envCtrl = EnvCtrl.none.toQ))
    (hAw0 : env.awPending = false) (hC : NvIdleCaches s env) :
    NvIdleCaches s' env' ∧ env'.codeMem = env.codeMem ∧ env'.extMem = env.extMem := by
  rcases inp with ⟨iRst, iRv, iExt, iIb, iDb, iSr, iDbg, iJt, ⟨⟩⟩
  let effIn := feedCoreBusEnv env (iRst, iRv, iExt, iIb, iDb, iSr, iDbg, iJt, ())
  let fullIn := feedRamsToCpuAclk s.2 effIn
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView s.1 fullIn
  rcases v.hW1 with ⟨hAxiOut, hDcWbV, hDcComb, _, _, _, _⟩
  rcases v.hW2 with ⟨_, hIcRes, hIbusCls, hStitch, _, hIcFl, _⟩
  rcases v.hW4Front with ⟨_, _, hIcN, _, _, hIcNextIn⟩
  rcases v.hW4PrivMem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hDcN, hDcIn1, hDcIn21, hDcIn221, _, _, _, _, _, hDcFl, _, hAxiN, hAxiNextIn⟩
  rcases v.hCoreOut with ⟨_, _, _, _, _, hIbusCmd, hDbusO, _, hIcTagsO, hDcCmdO⟩
  have hCpuEq : s'.1 = (cpuAclkStepFn s.1 fullIn).1 := hStep.1.1
  have hRstEff : fullIn.1 = 0#1 := hNoRst; have hS2V0' : qget(s.1 .fetch).2.2.2.2.1 = 0#1 := hS2V0
  have hDcWbV0 : v.dcWbValid = 0#1 := by
    rw [hDcWbV, nv_memAct0 hWbQuiet,
      show qget(s.1 .stages).2.2.2.1.2.1 = 0#1 from hBare.ptwShareZero.2]; rfl
  have hIbusV0 : v.ibusCls.2.2.2.1 = 0#1 := by rw [hIbusCls, hS2V0']; change (0#1 &&& _) = 0#1; simp
  have hIcFl0 : v.icFlush = 0#1 := by
    rw [hIcFl, hStitch, nv_stitch_valid_zero hIbusV0 hDbg.2.1]; simp
  have hIcHit0 : v.icRes.2.2.2.2.2.2.2.2.2.2.2.1.1 = 0#1 := by
    rw [hIcRes]
    qdsimp [fullIn, effIn, feedRamsToCpuAclk, feedCoreBusEnv, qvec4OfFn, QPath.plug, evalQFns,
      ICache.icacheLookupFn, ICache.icacheLookup, ICache.icacheWayHit, ICache.ICacheLookupOut,
      ICache.ICacheLookupOutRec.qtype, ICache.ICacheHitOut, ICache.ICacheHitOutRec.qtype,
      CacheCommon.icacheCfg, CacheCommon.wayHits4, CacheCommon.tagHit, CacheCommon.tagValid,
      QVec.getD]
    simp [show (s.2.icacheTags 0).rdReg.extractLsb' 0 1 = 0#1 from hC.icRd0 0,
      show (s.2.icacheTags 1).rdReg.extractLsb' 0 1 = 0#1 from hC.icRd0 1,
      show (s.2.icacheTags 2).rdReg.extractLsb' 0 1 = 0#1 from hC.icRd0 2,
      show (s.2.icacheTags 3).rdReg.extractLsb' 0 1 = 0#1 from hC.icRd0 3]
  have hIcLdr0 : icLdrValid (icLoader (cpuICache s'.1)) = 0#1 ∧
      (ICache.ICacheDecodeStateRec.ofQ (icDecode (cpuICache s'.1))).hitValid = 0#1 ∧
      (∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get (evalQFns ICache.icacheNextFn v.icNextIn).2.2 w)) =
        0#1) := by
    have hR0 : v.icNextIn.1 = 0#1 := by rw [hIcNextIn, hRstEff]
    have hIcSt : v.icNextIn.2.1 = cpuICache s.1 := by rw [hIcNextIn]
    have hHitV0 : v.icNextIn.2.2.1.1 = 0#1 := by rw [hIcNextIn]; exact hIcHit0
    have hFl0 : v.icNextIn.2.2.2.2.1.1 = 0#1 := by rw [hIcNextIn, hIcFl0]
    have hFill0 : v.icNextIn.2.2.2.2.1.2.2.2.2.2.1 = 0#1 := by rw [hIcNextIn, hS2V0']; simp
    have hRsp0 : v.icNextIn.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 := by
      rw [hIcNextIn]; dsimp only [fullIn, effIn, feedRamsToCpuAclk, feedCoreBusEnv,
        Bao1xBusEnvState.ibusRsp, IBusMemRspInRec.toQ, QPath.upd, QType.structUpdAt, QPath.plug]
      simp [hC.burst0]
    rcases hIcNextIn' : v.icNextIn with ⟨r, ⟨⟨dFd, dMm, dHv, dHe, ⟨⟩⟩,
      ⟨lv, la, he, fp, fc, fr, cs, wa, wi, ⟨⟩⟩, ⟨⟩⟩, ⟨hv, hw', herr, ⟨⟩⟩, mmu,
      ⟨fl, ppc, fv, fst, dst, fvl, mcr, mrv, mrd, mre, ⟨⟩⟩, ⟨⟩⟩
    rw [hIcNextIn'] at hR0 hIcSt hHitV0 hFl0 hFill0 hRsp0
    have hLv0 : lv = 0#1 := by have h := hC.icIdle; rw [← hIcSt] at h; exact h
    have hFp0 : fp = 0#1 := by have h := hBare.icFlushPendZero; rw [← hIcSt] at h; exact h
    have hFc1 : fc.extractLsb' 7 1 = 1#1 := by
      have h := hBare.icFlushDone; rw [← hIcSt] at h; exact h
    have hDHv0 : dHv = 0#1 := by have h := hC.decHit0; rw [← hIcSt] at h; exact h
    dsimp only at hR0 hHitV0 hFl0 hFill0 hRsp0; subst r fl fvl mrv lv fp hv dHv
    change icLdrValid (icLoader qget(s'.1 .icache)) = 0#1 ∧
      (ICache.ICacheDecodeStateRec.ofQ (icDecode qget(s'.1 .icache))).hitValid = 0#1 ∧ _
    rw [hCpuEq, hIcN, hIcNextIn']
    qdsimp [evalQFns, ICache.icacheNextFn, ICache.icacheNext, icLoader, icLdrValid, icDecode,
      ICache.ICacheDecodeStateRec.ofQ, ICache.ICacheState, ICache.ICacheStateRec.qtype,
      ICache.ICacheLoaderState, ICache.ICacheLoaderStateRec.qtype, ICache.ICacheDecodeState,
      ICache.ICacheDecodeStateRec.qtype, CacheCommon.icacheCfg, CacheCommon.beatLast,
      CacheCommon.stepFlushCounter, CacheCommon.victimStep, CacheCommon.beatStep,
      CacheCommon.victimWayMask4, CacheCommon.tagWriteMux, CacheCommon.mkTagWord,
      CacheCommon.mkWayRamFanout4, CacheCommon.mkRamCmd, QType.interp]
    simp only [hFc1, show (0#1 != 0#1) = false by decide, show (1#1 == 0#1) = false by decide,
      bv1_zero_and, bv1_and_zero, bv1_or_zero, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by by_cases h : (dst != 0#1) = true <;> simp [h],
      fun ⟨wv, hw⟩ => match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => rfl⟩
  have hDcCombSpec : v.dcComb.2.1.1 = 0#1 ∧ v.dcComb.2.2.1.2.2.1 = 0#1 := by
    have hInv := dcacheWbComb_invalid_spec (cpuDCache s.1, 0#1, (cpuStages s.1).2.2.1.2.2.2.2.2.1,
      v.axiOut.1, v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ()) rfl
    rw [hDcComb, hDcWbV0]; exact ⟨hInv.1, by change (0#1 &&& _) = 0#1; simp⟩
  have hDcLdr0 : dcCtrlLoaderValid (dcCtrl (cpuDCache s'.1)) = 0#1 ∧
      (∀ w : Fin 4, ramWrEn (ramCmdWr (qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w)) =
        0#1) := by
    have hR0 : v.dcIn.1 = 0#1 := hDcIn1.trans hRstEff
    have hSb0 : v.dcIn.2.2.1.2.2.1 = 0#1 := by rw [hDcIn221]; exact hDcCombSpec.2
    have hFlV0 : v.dcIn.2.2.2.2.2.2.1.1 = 0#1 := by
      rw [hDcFl, show qget(s.1 .stages).1.1 = 0#1 from hEx0]; simp
    rcases hDcIn' : v.dcIn with ⟨r, ⟨sA, sBM, sB,
      ⟨aR, aV, flW, flC, flS, lrsc, mS, lV, lC, lW, lE, lVP, ⟨⟩⟩, ⟨⟩⟩,
      ⟨w1, w2, sbL, w4, w5, w6, w7, ⟨⟩⟩, exI, memI, wbCI, ⟨fV, fSl, fL, fR, fRV, fRD, fRE, ⟨⟩⟩,
      sRd, ⟨⟩⟩
    rw [hDcIn'] at hR0 hDcIn21 hSb0 hFlV0; have hDSt : cpuDCache s.1 = _ := hDcIn21.symm
    have hLV0 : lV = 0#1 := by have h := hC.dcIdle; rw [hDSt] at h; exact h
    have hFS0 : flS = 0#1 := by have h := hBare.dcFlushStartZero; rw [hDSt] at h; exact h
    have hFW0 : flW = 0#1 := by have h := hBare.dcFlushWaitDoneZero; rw [hDSt] at h; exact h
    have hFC1 : flC.extractLsb' 7 1 = 1#1 := by have h := hBare.dcFlushDone; rw [hDSt] at h; exact h
    dsimp only at hR0 hSb0 hFlV0; subst r sbL fV lV flW flS
    change dcCtrlLoaderValid (dcCtrl qget(s'.1 .dcache)) = 0#1 ∧ _
    rw [hCpuEq, hDcN, hDcIn']
    qdsimp [QCombModule.eval, DataCache.dcacheNextMod, DataCache.dcacheNextFn,
      DataCache.dcacheNextBody, dcCtrl, dcCtrlLoaderValid, DataCache.DataCacheState,
      DataCache.DataCacheStateRec.qtype, DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
      DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype, DataCache.DCacheSramCmds,
      DataCache.DCacheSramCmdsRec.qtype, CacheCommon.dcacheCfg, CacheCommon.beatLast,
      CacheCommon.stepFlushCounter, CacheCommon.tagWriteMux, CacheCommon.mkTagWord,
      CacheCommon.mkWayRamFanout4, CacheCommon.mkRamCmd, QType.interp]
    simp only [hFC1, show (0#1 != 0#1) = false by decide, show (1#1 == 0#1) = false by decide,
      bv1_zero_and, bv1_and_zero, bv1_or_zero, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun ⟨wv, hw⟩ => match wv, hw with | 0, _ | 1, _ | 2, _ | 3, _ => rfl⟩
  have hIcCmdEq : ∀ w : Fin 4, (projCmdsFromCoreOut (cpuAclkStepFn s.1 fullIn).2).icacheTags w =
      qvec4Get (evalQFns ICache.icacheNextFn v.icNextIn).2.2 w := fun w => by
    dsimp only [projCmdsFromCoreOut]; rw [hIcTagsO]
  have hAxi' : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).s2m.valid = 0#1 ∧
      (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).m2s.valid = 0#1 ∧
      (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s'.1)).rsp.valid = 0#1 := by
    have hC0 : v.axiNextIn.1 = 0#1 := by rw [hAxiNextIn, hDcCombSpec.1]
    have hRV0 : v.axiNextIn.2.2.2.2.2.2.1 = 0#1 := by
      rw [hAxiNextIn]; dsimp only [fullIn, effIn, feedRamsToCpuAclk, feedCoreBusEnv,
        Bao1xBusEnvState.dbusAxiRsp, DBusAxiRspInRec.toQ, QPath.upd, QType.structUpdAt, QPath.plug]
      exact hC.envR0
    change (DbusAxi.DbusAxiStateRec.ofQ qget(s'.1 .dbusAxi)).s2m.valid = 0#1 ∧
      (DbusAxi.DbusAxiStateRec.ofQ qget(s'.1 .dbusAxi)).m2s.valid = 0#1 ∧
      (DbusAxi.DbusAxiStateRec.ofQ qget(s'.1 .dbusAxi)).rsp.valid = 0#1
    rw [hCpuEq, hAxiN, hRstEff]
    rcases hASt : qget(s.1 .dbusAxi) with ⟨⟨mV, mP, ⟨⟩⟩, ⟨sV, sP, ⟨⟩⟩, pw, ib, fa, fd, rsp, ⟨⟩⟩
    rcases hAIn : v.axiNextIn with ⟨cV, cP, awR, wR, bV, arR, rV, rRp, rD, ⟨⟩⟩
    have hASt' : cpuDbusAxi s.1 = _ := hASt
    have hSV0 : sV = 0#1 := by have h := hC.s2m0; rw [hASt'] at h; exact h
    have hMV0 : mV = 0#1 := by have h := hC.m2s0; rw [hASt'] at h; exact h
    rw [hAIn] at hC0 hRV0; dsimp only at hC0 hRV0; subst cV rV sV mV
    qdsimp [QCombModule.eval, mkCombE, DbusAxi.dbusAxiNext, DbusAxi.dbusAxiNextBody,
      DbusAxi.haltWhen, DbusAxi.stepFork2, DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe,
      DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype, DbusAxi.DbusAxiStateRec.ofQ,
      DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype, DbusAxi.DbusCmdStageRec.ofQ,
      DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, DbusAxi.DbusRspRec.ofQ, QType.interp]; simp
  have hBus' : env'.burstActive = false ∧ env'.rValid = 0#1 ∧ env'.bValid = 0#1 ∧
      env'.codeMem = env.codeMem ∧ env'.extMem = env.extMem := by
    have hIbusCmdV0 : (busCmdOfCoreOut (cpuAclkStepFn s.1 fullIn).2).ibusCmdValid = 0#1 := by
      change (qget((cpuAclkStepFn s.1 fullIn).2 .ibusCmd)).1 = 0#1; rw [hIbusCmd, hIcRes]
      change (qget(s.1 .icache).2.1.1 &&& _) = 0#1
      rw [show qget(s.1 .icache).2.1.1 = 0#1 from hC.icIdle]; simp
    have hDbusIdle : (busCmdOfCoreOut (cpuAclkStepFn s.1 fullIn).2).awValid = 0#1 ∧
        (busCmdOfCoreOut (cpuAclkStepFn s.1 fullIn).2).wValid = 0#1 ∧
        (busCmdOfCoreOut (cpuAclkStepFn s.1 fullIn).2).arValid = 0#1 := by
      change qget((qget((cpuAclkStepFn s.1 fullIn).2 .dbusAxi)) .axiAw.valid) = 0#1 ∧
        qget((qget((cpuAclkStepFn s.1 fullIn).2 .dbusAxi)) .axiW.valid) = 0#1 ∧
        qget((qget((cpuAclkStepFn s.1 fullIn).2 .dbusAxi)) .axiAr.valid) = 0#1
      rw [hDbusO, hAxiOut]; have hS2m0 : qget(s.1 .dbusAxi).2.1.1 = 0#1 := hC.s2m0
      exact ⟨by change (((qget(s.1 .dbusAxi).2.1.1 &&& _) &&& _) &&& _) = 0#1; rw [hS2m0]; simp,
        by change ((qget(s.1 .dbusAxi).2.1.1 &&& _) &&& _) = 0#1; rw [hS2m0]; simp,
        by change (((qget(s.1 .dbusAxi).2.1.1 &&& _) &&& _) &&& _) = 0#1; rw [hS2m0]; simp⟩
    rw [hStep.2]; unfold Bao1xBusEnvState.step; dsimp only [fullIn, effIn] at hIbusCmdV0 hDbusIdle
    simp [hC.burst0, hAw0, hC.envR0, hC.envB0, hIbusCmdV0, hDbusIdle.1, hDbusIdle.2.1,
      hDbusIdle.2.2]
  exact ⟨⟨fun w set => by
      have hRam := (hStep.1.2.2.1 w).1 set; rw [hIcCmdEq w, hIcLdr0.2.2 w] at hRam
      simp at hRam; rw [hRam]; exact hC.icTags0 w set,
    fun w => by
      rcases bv1_cases (ramRdEn (ramCmdRd
          ((projCmdsFromCoreOut (cpuAclkStepFn s.1 fullIn).2).icacheTags w))) with hR0 | hR1
      · rw [(hStep.1.2.2.1 w).2.1 hR0]; exact hC.icRd0 w
      · rw [(hStep.1.2.2.1 w).2.2 hR1 (by rw [hIcCmdEq w, hIcLdr0.2.2 w]; simp)]
        exact hC.icTags0 w _,
    hIcLdr0.2.1, fun w set => by
      have hRam := (hStep.1.2.2.2.1 w).1 set
      rw [show (projCmdsFromCoreOut (cpuAclkStepFn s.1 fullIn).2).dcacheTags w =
        qvec4Get (DataCache.dcacheNextMod.eval v.dcIn).2.1.2.1 w by
        change qvec4Get (qget((cpuAclkStepFn s.1 fullIn).2 .sramCmd.dcache)).2.1 w = _
        rw [hDcCmdO], hDcLdr0.2 w] at hRam
      simp at hRam; rw [hRam]; exact hC.dcTags0 w set,
    hIcLdr0.1, hDcLdr0.1, hAxi'.1, hAxi'.2.1, hAxi'.2.2, hBus'.1, hBus'.2.1, hBus'.2.2.1⟩,
    hBus'.2.2.2.1, hBus'.2.2.2.2⟩
private theorem nv_stageRegsNext_valids (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hEx0 : st.1.1 = 0#1) (hStV0 : arb.1 = 0#1) (hMemSt0 : arb.2.2.2.2.2.1 = 0#1)
    (hWbSt0 : arb.2.2.2.2.2.2.2.2.1 = 0#1) (hMemEn : arb.2.2.2.2.2.2.1 = 1#1) :
    let st' := (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    st'.1.1 = 0#1 ∧ st'.2.1.1 = 0#1 ∧ st'.2.2.1.1 = st.2.1.1 := by
  rcases st with ⟨⟨eV, _, _, _, _, _, _, ⟨⟩⟩, ⟨mV, _⟩, ⟨wV, _⟩, _, ⟨⟩⟩
  rcases arb with ⟨a1, _, _, _, _, a6, a7, _, a9, _, _, ⟨⟩⟩
  dsimp only at hEx0 hStV0 hMemSt0 hWbSt0 hMemEn; subst hEx0 hStV0 hMemSt0 hWbSt0 hMemEn
  qdsimp [StageRegs.qStageRegsStep, QSeqModule.stepFn, mkSeq, StageRegs.stageRegsNext,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage,
    StageRegs.ExStageRec.qtype, StageRegs.MemStage, StageRegs.MemStageRec.qtype, StageRegs.WbStage,
    StageRegs.WbStageRec.qtype]
  simp only [show (0#1 != 0#1) = false by decide, show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true
    by decide, Bool.false_eq_true, ↓reduceIte, bv1_zero_and, bv1_and_zero, bv1_and_one]
  exact ⟨by split <;> rfl, trivial, trivial⟩
private theorem nv_stageRegsNext_wb_shift (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrl.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hWbSt0 : arb.2.2.2.2.2.2.2.2.1 = 0#1) (hWbExc0 : arb.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let m0 := (StageRegs.PipeStagesStateRec.ofQ st).mem
    let w' := (StageRegs.PipeStagesStateRec.ofQ
      (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1).wb
    w'.pc = m0.pc ∧ w'.inst.funct3 = m0.inst.funct3 ∧ w'.inst.rd = m0.inst.rd ∧
    w'.ctrl = m0.ctrl.wb ∧ w'.rfData = dp.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases st with ⟨_, ⟨_, _, ⟨_, _, _, _, _, ⟨⟩⟩, ⟨_, _, _, _, _, ⟨⟩⟩,
    _, _, _, _, _, _, ⟨⟩⟩, _, _, ⟨⟩⟩
  rcases arb with ⟨_, _, _, _, _, _, _, _, a9, _, a11, ⟨⟩⟩
  rcases dp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  dsimp only at hWbSt0 hWbExc0; subst hWbSt0 hWbExc0
  qdsimp [StageRegs.PipeStagesStateRec.ofQ, StageRegs.WbStageRec.ofQ,
    StageRegs.WbInstFieldsRec.ofQ, StageRegs.WbCtrlRec.ofQ, StageRegs.MemStageRec.ofQ,
    StageRegs.MemInstFieldsRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.qStageRegsStep,
    QSeqModule.stepFn, mkSeq, StageRegs.stageRegsNext, StageRegs.sliceWbInst,
    StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype, StageRegs.WbStage,
    StageRegs.WbStageRec.qtype, StageRegs.WbInstFields, StageRegs.WbInstFieldsRec.qtype,
    StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype]; simp
private theorem nv_fetchNext_keep_pc (ft : Fetch.FetchState.interp) (rvc : BitVec 32)
    (fIn : Fetch.FetchStepIn.interp) (pc : BitVec 32) (hInc0 : ft.2.1 = 0#1) (hPc : ft.2.2.1 = pc)
    (hPcAl : pc.extractLsb' 0 1 = 0#1) (hS1V0 : ft.2.2.2.1 = 0#1) (hS2V0 : ft.2.2.2.2.1 = 0#1)
    (hRedo0 : fIn.2.2.2.2.2.2.2.2.2.1 = 0#1) (hJmp0 : fIn.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let f' := (Fetch.qFetchStep.stepFn ft (0#1, rvc, fIn, ())).1
    f'.2.2.1 = pc ∧ f'.2.2.2.2.1 = 0#1 := by
  rcases ft with ⟨_, inc, pr, s1, s2, _, ⟨⟩⟩
  rcases fIn with ⟨_, _, _, _, _, _, _, _, _, i10, i11, _, ⟨⟩⟩
  dsimp only at hInc0 hPc hS1V0 hS2V0 hRedo0 hJmp0; subst hInc0 hPc hS1V0 hS2V0 hRedo0 hJmp0
  have hPcEven : BitVec.cast (by decide : 31 + 1 = 32) (pr.extractLsb' 1 31 ++ 0#1) = pr := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    cases i with
    | zero => simpa [BitVec.getLsbD_extractLsb'] using (congrArg (·.getLsbD 0) hPcAl).symm
    | succ k => simp [show k < 31 by omega, show 1 + k = k + 1 by omega]
  have hAdd0 : pr + BitVec.cast (by decide : 29 + (1 + 2) = 32)
      (0#29 ++ BitVec.cast (by decide : 1 + 2 = 3) (0#1 ++ 0#2)) = pr := by
    rw [show BitVec.cast (by decide : 29 + (1 + 2) = 32)
      (0#29 ++ BitVec.cast (by decide : 1 + 2 = 3) (0#1 ++ 0#2)) = 0#32 by decide, BitVec.add_zero]
  qdsimp [Fetch.qFetchStep, QSeqModule.stepFn, mkSeq, Fetch.fetchNext, Fetch.nextPc,
    Fetch.FetchState, Fetch.FetchStateRec.qtype]
  simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, hAdd0, hPcEven,
    bv1_zero_and, bv1_and_zero]; exact ⟨by split <;> rfl, by split <;> rfl⟩
private theorem nv_idle_pipe_step {s s' : CoreBridge.CoreWithRams}
    {env env' : Bao1xBusEnvState} {inp : Core.CpuAclkIn.interp} {pc : BitVec 32}
    (hStep : CoreBusStep s env inp s' env') (hNoRst : qget(inp.rst) = 0#1)
    (hDbg : DebugMooreQuiescent qget(inp.dbgMoore)) (hBare : CoreBareMModeInv s)
    (hS2V0 : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 0#1)
    (hPcReg : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg = pc)
    (hS2Pc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc = pc)
    (hDecPc : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = pc)
    (hEx0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1)
    (hMemQuiet : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 0#1 ∨
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.branchDo = 0#1 ∧
       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.isDiv = 0#1 ∧
       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.isCsr = 0#1 ∧
       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.ctrl.shiftCtrl =
         ShiftCtrl.disable.toQ))
    (hWbQuiet : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1 ∨
      ((StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.memEn = 0#1 ∧
       (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.ctrl.envCtrl = EnvCtrl.none.toQ)) :
    let m0 := (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem
    let p' := StageRegs.PipeStagesStateRec.ofQ (cpuStages s'.1)
    (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Pc = pc ∧
    (Fetch.DecompStateRec.ofQ (cpuDecomp s'.1)).decodePc = pc ∧
    p'.ex.valid = 0#1 ∧ p'.mem.valid = 0#1 ∧ p'.wb.valid = m0.valid ∧
    (m0.valid = 1#1 → p'.wb.pc = m0.pc ∧ p'.wb.inst.funct3 = m0.inst.funct3 ∧
      p'.wb.inst.rd = m0.inst.rd ∧ p'.wb.ctrl = m0.ctrl.wb ∧ p'.wb.rfData = m0.rfData) ∧
    ((Fetch.FetchStateRec.ofQ (cpuFetch s.1)).inc = 0#1 →
      (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s1InValid = 0#1 →
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).pcReg = pc ∧
      (Fetch.FetchStateRec.ofQ (cpuFetch s'.1)).s2Valid = 0#1) := by
  rcases inp with ⟨iRst, iRv, iExt, iIb, iDb, iSr, iDbg, iJt, ⟨⟩⟩
  let effIn := feedCoreBusEnv env (iRst, iRv, iExt, iIb, iDb, iSr, iDbg, iJt, ())
  let fullIn := feedRamsToCpuAclk s.2 effIn
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView s.1 fullIn
  rcases v.hW1 with ⟨_, _, _, hCsrE, hCsrEIn, _, _⟩
  rcases v.hW2 with ⟨_, _, hIbusCls, hStitch, _, _, _⟩
  rcases v.hDp2 with ⟨_, _, _, _, _, _, hMemRf⟩
  rcases v.hW3 with ⟨hWbCom, _, _, _, hArbOut, hJumpOut, _, _, _, _, _, _, _⟩
  rcases v.hJmpDet with ⟨hJ1, hJ21, _, hJ221, hJ2221, hJ2222⟩
  rcases v.hW4Front with ⟨hFtN, hDecN, _, hFIn, hDIn, _⟩
  rcases v.hW4Pipe with ⟨hStgN, hStgArb, hStgDp, _, _, _⟩
  have hCpuEq : s'.1 = (cpuAclkStepFn s.1 fullIn).1 := hStep.1.1
  have hRstEff : fullIn.1 = 0#1 := hNoRst; have hS2V0' : qget(s.1 .fetch).2.2.2.2.1 = 0#1 := hS2V0
  have hEx0' : qget(s.1 .stages).1.1 = 0#1 := hEx0; have hMemAct0 := nv_memAct0 hWbQuiet
  have hMemBr0 : (qget(s.1 .stages).2.1.1 &&& qget(s.1 .stages).2.1.2.2.2.2.2.1) = 0#1 := by
    rcases hMemQuiet with h0 | ⟨hBr0, _, _, _⟩
    · rw [show qget(s.1 .stages).2.1.1 = 0#1 from h0]; simp
    · rw [show qget(s.1 .stages).2.1.2.2.2.2.2.1 = 0#1 from hBr0]; simp
  have hMemDiv0 : (qget(s.1 .stages).2.1.1 &&& qget(s.1 .stages).2.1.2.2.2.1.2.2.2.1) = 0#1 := by
    rcases hMemQuiet with h0 | ⟨_, hD0, _, _⟩
    · rw [show qget(s.1 .stages).2.1.1 = 0#1 from h0]; simp
    · rw [show qget(s.1 .stages).2.1.2.2.2.1.2.2.2.1 = 0#1 from hD0]; simp
  have hIbusCls0 : v.ibusCls.2.2.2.1 = 0#1 ∧ v.ibusCls.2.1 = 0#1 := by
    rw [hIbusCls, hS2V0']
    exact ⟨by change (0#1 &&& _) = 0#1; simp, by change (0#1 &&& _) = 0#1; simp⟩
  have hStV0 : v.stitch.2.2.2.2.2.1 = 0#1 := by
    rw [hStitch]; exact nv_stitch_valid_zero hIbusCls0.1 hDbg.2.1
  have hWbCom0 : v.wbCommit.2.1 = 0#1 ∧ v.wbCommit.2.2.1 = 0#1 ∧ v.wbCommit.2.2.2.1 = 0#1 := by
    rw [hWbCom]
    exact ⟨by change ((qget(s.1 .stages).2.2.1.1 &&&
        qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.1) &&& _) = 0#1; rw [hMemAct0]; simp,
      by change ((qget(s.1 .stages).2.2.1.1 &&&
        qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.1) &&& _) = 0#1; rw [hMemAct0]; simp,
      by change (_ &&& ((qget(s.1 .stages).2.2.1.1 &&& qget(s.1 .stages).2.2.1.2.2.2.1.2.2.2.1) |||
        qget(s.1 .stages).2.2.2.1.2.1)) = 0#1
         rw [hMemAct0, show qget(s.1 .stages).2.2.2.1.2.1 = 0#1 from hBare.ptwShareZero.2]; simp⟩
  have hTrap0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 ∧
      v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 := by
    rw [hCsrE]; refine ⟨?_, ?_⟩
    · change (v.csrEIn.1.2.1.2.2.1.2.2.2.1 ||| ((v.csrEIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
      rw [hCsrEIn, show qget(s.1 .csrTrap).2.1.2.2.1.2.2.2.1 = 0#1 from hBare.hadExcZero,
        show qget(s.1 .csrTrap).2.1.1.1 = 0#1 from hBare.pendingIrqZero]; simp
    · change (v.csrEIn.2.2.2.2.1.1 &&&
        BitVec.ofBool (asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
      rw [hCsrEIn]; rcases hWbQuiet with hW0 | ⟨_, hEnv⟩
      · rw [show qget(s.1 .stages).2.2.1.1 = 0#1 from hW0]; simp
      · rw [show asBv3 qget(s.1 .stages).2.2.1.2.2.2.1.1 = EnvCtrl.none.toQ from hEnv]
        simp [EnvCtrl.toQ]
  have hJmp0 : v.jumpOut.1 = 0#1 := by
    rw [hJumpOut]
    have h1 : v.jumpIn.1.1 = 0#1 := by rw [hJ1, hWbCom0.1]
    have h2 : v.jumpIn.2.1.1 = 0#1 := by rw [hJ21, hTrap0.1, hTrap0.2]; rfl
    have h3 : v.jumpIn.2.2.1.1 = 0#1 := by rw [hJ221, hMemBr0]
    have h4 : v.jumpIn.2.2.2.1.1 = 0#1 := by
      rw [hJ2221]; unfold CoreCpuStepView.canonReschedNxt CoreCpuStepView.canonCsrWriteSatp
      rw [hEx0']; simp
    have h5 : v.jumpIn.2.2.2.2.1.1 = 0#1 := by rw [hJ2222, hStV0]; simp
    rcases hJ : v.jumpIn with ⟨⟨j1, p1, ⟨⟩⟩, ⟨j2, p2, ⟨⟩⟩, ⟨j3, p3, ⟨⟩⟩, ⟨j4, p4, ⟨⟩⟩,
      ⟨j5, p5, ⟨⟩⟩, ⟨⟩⟩
    rw [hJ] at h1 h2 h3 h4 h5; dsimp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5
    exact (PipeArbFetchRegSpecs.jumpArb_priority_spec
      ⟨⟨0#1, p1⟩, ⟨0#1, p2⟩, ⟨0#1, p3⟩, ⟨0#1, p4⟩, ⟨0#1, p5⟩⟩).1.trans (by simp)
  have hArb : v.arbOut.1.2.2.2.2.2.1 = 0#1 ∧ v.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
      v.arbOut.2.2.1.2.2.2.1 = 0#1 ∧ v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by
    rw [hArbOut, v.hArbDet]
    have hMSt0 : (qget(s.1 .stages).2.1.1 &&& (qget(s.1 .stages).2.1.2.2.2.1.2.2.2.1 &&&
        BitVec.ofBool (qget(s.1 .mulDiv).1.2.2.2.2.1 == 0#1))) = 0#1 := by
      rw [← BitVec.and_assoc, hMemDiv0]; simp
    refine ⟨by change (v.stitch.2.2.2.2.2.1 &&& _) = 0#1; rw [hStV0]; simp,
      by change (v.wbCommit.2.2.2.1 ||| 0#1) = 0#1; rw [hWbCom0.2.2]; rfl,
      by change ((_ &&& (_ &&& _)) ||| (0#1 ||| (v.wbCommit.2.2.2.1 ||| 0#1))) = 0#1
         rw [hMSt0, hWbCom0.2.2]; rfl, ?_⟩
    change (BitVec.ofBool (((_ &&& (_ &&& _)) ||| (0#1 ||| (v.wbCommit.2.2.2.1 ||| 0#1))) == 0#1)
      &&& BitVec.ofBool ((0#1 ||| ((v.wbCommit.2.1 ||| (v.wbCommit.2.2.1 |||
      (v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 ||| v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1))) |||
      (0#1 ||| 0#1))) == 0#1)) = 1#1
    rw [hMSt0, hWbCom0.1, hWbCom0.2.1, hWbCom0.2.2, hTrap0.1, hTrap0.2]; rfl
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      (qget(s.1 .csrTrap).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    rw [hWbCom0.1, hWbCom0.2.1, show qget(s.1 .csrTrap).2.1.2.2.1.1 = 0#4 from hBare.excValidsZero]
    rfl
  have hVal := nv_stageRegsNext_valids qget(s.1 .stages) v.stgArb v.stgDp hEx0'
    (by rw [hStgArb]; exact hStV0) (by rw [hStgArb]; exact hArb.2.2.1)
    (by rw [hStgArb]; exact hArb.2.1) (by rw [hStgArb]; exact hArb.2.2.2)
  refine ⟨by change qget(s'.1 .fetch).2.2.2.2.2.1 = pc; rw [hCpuEq, hFtN]
             change (if _ then qget(s.1 .fetch).2.2.1 else qget(s.1 .fetch).2.2.2.2.2.1) = pc
             rw [show qget(s.1 .fetch).2.2.1 = pc from hPcReg,
               show qget(s.1 .fetch).2.2.2.2.2.1 = pc from hS2Pc]; split <;> rfl,
    by change qget(s'.1 .decomp).1 = pc; rw [hCpuEq, hDecN, hRstEff, hDIn, hJmp0, hArb.1]
       change (if (0#1 != 0#1) = true then fullIn.2.1 else if ((0#1 &&& _) != 0#1) = true then
         v.jumpOut.2.1 else if ((0#1 &&& _) != 0#1) = true then qget(s.1 .decomp).1 + _
         else qget(s.1 .decomp).1) = pc; simp [show qget(s.1 .decomp).1 = pc from hDecPc],
    by change qget(s'.1 .stages).1.1 = 0#1; rw [hCpuEq, hStgN, hRstEff]; exact hVal.1,
    by change qget(s'.1 .stages).2.1.1 = 0#1; rw [hCpuEq, hStgN, hRstEff]; exact hVal.2.1,
    by change qget(s'.1 .stages).2.2.1.1 = qget(s.1 .stages).2.1.1; rw [hCpuEq, hStgN, hRstEff]
       exact hVal.2.2, fun hMV1 => ?_, fun hInc0 hS1V0 => ?_⟩
  · rcases hMemQuiet with h0 | ⟨_, hD0, hC0, hSh0⟩
    · rw [h0] at hMV1; cases hMV1
    · have hRfEq : v.memRfComb = (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.rfData := by
        rw [hMemRf]
        dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.MemStageRec.ofQ,
          StageRegs.MemCtrlRec.ofQ, cpuStages, QPath.get, QType.structGetAt]
          at hMV1 hC0 hD0 hSh0 ⊢
        qdsimp [evalQFns, AluBranchShift.memResultMuxFn, AluBranchShift.memResultMuxCore,
          AluBranchShift.shiftStage2Core, AluBranchShift.MemResultMuxIn,
          AluBranchShift.MemResultMuxIn.qtype, AluBranchShift.ShiftStage2In,
          AluBranchShift.ShiftStage2In.qtype]
        rw [hMV1, hC0, hD0, hSh0]; simp [ShiftCtrl.toQ]
      have hSh := nv_stageRegsNext_wb_shift qget(s.1 .stages) v.stgArb v.stgDp
        (by rw [hStgArb]; exact hArb.2.1) (by rw [hStgArb]; exact hWbExc0)
      dsimp only at hSh
      change (StageRegs.PipeStagesStateRec.ofQ qget(s'.1 .stages)).wb.pc = _ ∧
        (StageRegs.PipeStagesStateRec.ofQ qget(s'.1 .stages)).wb.inst.funct3 = _ ∧
        (StageRegs.PipeStagesStateRec.ofQ qget(s'.1 .stages)).wb.inst.rd = _ ∧
        (StageRegs.PipeStagesStateRec.ofQ qget(s'.1 .stages)).wb.ctrl = _ ∧
        (StageRegs.PipeStagesStateRec.ofQ qget(s'.1 .stages)).wb.rfData = _
      rw [hCpuEq, hStgN, hRstEff]
      exact ⟨hSh.1, hSh.2.1, hSh.2.2.1, hSh.2.2.2.1, by rw [hSh.2.2.2.2, hStgDp]; exact hRfEq⟩
  · have hKeep := nv_fetchNext_keep_pc qget(s.1 .fetch) fullIn.2.1 v.fIn pc hInc0 hPcReg
      (bv32_extract01_of_extract02 pc (hPcReg ▸ hBare.pcRegAligned)).1 hS1V0 hS2V0'
      (by rw [hFIn]; exact hIbusCls0.2) (by rw [hFIn]; exact hJmp0)
    change qget(s'.1 .fetch).2.2.1 = pc ∧ qget(s'.1 .fetch).2.2.2.2.1 = 0#1
    rw [hCpuEq, hFtN, hRstEff]; exact hKeep
private theorem nv_build_empty_pipe {s : CoreBridge.CoreWithRams} {b : Bao1xBusEnvState}
    {pc : BitVec 32} (hBare : CoreBareMModeInv s) (hAw : b.awPending = false)
    (hImg : PhysMemHasBytes b.codeMem BOOT0_RESET_PC nvBoot0EntryImg) (hC : NvIdleCaches s b)
    (hS2Pc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Pc = pc)
    (hDecPc : (Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).decodePc = pc)
    (hEx : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1)
    (hMem : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).mem.valid = 0#1)
    (hWb : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 0#1) :
    let g : PipeGhost := ⟨none, none, none, qvecGet (cpuRegFile s.1).2.2.1,
      applyPendingDbusWrites (cpuDbusAxi s.1) b.extMem⟩
    PipeGhostInv nvBoot0EntryImg BOOT0_RESET_PC s b g ∧
    CoreMModePostHw nvBoot0EntryImg BOOT0_RESET_PC s b ∧ absPc s.1 = pc := by
  intro g
  have hAbs : absPc s.1 = pc := by rw [absPc_of_bareMMode s hBare]; simp [hWb, hMem, hEx, hDecPc]
  obtain ⟨hIcCoh, hDcCoh, hPost⟩ := nv_cohs_of_idle hBare hC hImg hS2Pc hDecPc
  exact ⟨⟨hBare, hIcCoh, hDcCoh false, hImg, hAw, rfl, rfl, by simp [g, hWb], by simp [g, hMem],
    by simp [g, hEx], ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩,
    by rw [hAbs]; simp [ghostOldestPc, g, hDecPc]⟩, hPost, hAbs⟩
private theorem nv_csrEq0 (wbV memV : BitVec 1) :
    csrsAgree32 (cpuCsrTrap (nvMkCpuState wbV memV 0x6000_0304#32)).1 nvMmioState0.mach.data.csrs ∧
    NoActiveIrq (cpuCsrTrap (nvMkCpuState wbV memV 0x6000_0304#32)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [csrsAgree32, nvMkCpuState, nvMmioState0, cpuCsrTrap, CsrTrap.CsrFileRec.ofQ,
      CsrTrap.CsrFileRec.toQ, CsrTrap.MstatusStateRec.ofQ, CsrTrap.MstatusStateRec.toQ,
      CsrTrap.TrapRegsRec.ofQ, CsrTrap.TrapRegsRec.toQ, CsrTrap.SatpStateRec.ofQ,
      CsrTrap.SatpStateRec.toQ, CsrTrap.IrqCsrsStateRec.ofQ, CsrTrap.IrqCsrsStateRec.toQ,
      QType.default, QType.defaultStruct, QPath.get, QType.structGetAt,
      Arch.VexRiscv.PrivMode.toQ, BOOT0_RESET_PC]
    exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl,
      by decide, by decide, by decide, by decide⟩
  · dsimp only [NoActiveIrq, nvMkCpuState, cpuCsrTrap, CsrTrap.CsrFileRec.ofQ,
      CsrTrap.CsrFileRec.toQ, CsrTrap.MstatusStateRec.ofQ, CsrTrap.MstatusStateRec.toQ,
      CsrTrap.CsrMicroRec.ofQ, CsrTrap.CsrMicroRec.toQ, CsrTrap.IrqCsrsStateRec.ofQ,
      CsrTrap.IrqCsrsStateRec.toQ, QType.default, QType.defaultStruct, QPath.get, QType.structGetAt,
      Arch.VexRiscv.PrivMode.toQ]
    exact ⟨rfl, rfl, Or.inl (by decide), Or.inl rfl, by decide, rfl, rfl⟩
private theorem nv_mmioStep_tick {img : ByteArray} {b : BitVec 32} {e : MmioEnv 32}
    {m0 m1 : MmioState 32} (h : MmioByteStep .rv32imacM img b e m0 m1) : m1.tick = m0.tick + 1 := by
  rcases h with ⟨_, hm⟩; dsimp only at hm
  cases hev : evalEffectsMmio _ _ _ _ _ _ _ with
  | none => rw [hev] at hm; exact False.elim hm
  | some _ => rw [hev] at hm; rw [hm]
private theorem nv_mkRel0 {wbV memV : BitVec 1} {g : PipeGhost} {pc : BitVec 32}
    {ms : MmioState 32} (hRg : g.archReg0 = fun _ => 0#32)
    (hData : ms.mach.data = nvMmioState0.mach.data) (hMsPc : ms.mach.pc = pc64 pc)
    (hAl2 : pcAligned2 pc) (hAbs : absPc (nvMkCpuState wbV memV 0x6000_0304#32) = pc) :
    Bao1xCoreMModeRel nvBoot0EntryImg BOOT0_RESET_PC
      (nvMkCpuState wbV memV 0x6000_0304#32, nvZeroRams) nvBus0 g ms := by
  obtain ⟨hBare, _, hPend, hIc, _, hDc⟩ := nv_mkBare wbV memV
  exact ⟨pipeRvcInv_of_bareMMode nvBus0.codeMem hBare rfl, nv_codeMem_hasImg,
    fun r => by rw [hData, hRg]; cases r <;> rfl, by rw [hRg],
    fun a b h => by rw [hData] at h; simp [nvMmioState0] at h, by rw [hMsPc, hAbs],
    by rw [hAbs]; exact hAl2, by rw [hData]; exact (nv_csrEq0 wbV memV).1, (nv_csrEq0 wbV memV).2,
    ⟨by simp [icacheFlushPhase, hBare.icFlushDone], hIc,
      fun _ h => by simp [icacheFlushPhase, hBare.icFlushDone] at h⟩,
    ⟨by simp [dcacheFlushPhase, hBare.dcFlushDone], (hPend nvBus0 rfl).symm ▸ hDc true,
      fun _ h => by simp [dcacheFlushPhase, hBare.dcFlushDone] at h⟩⟩
private theorem nv_stutter_witness :
    ∃ (st1 : CoreBridge.CoreWithRams) (bs1 : Bao1xBusEnvState) (gs1 : PipeGhost),
      CoreMModeStep nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 nvEmptyMmioState
        nvEmptyCore0 nvBus0 nvEmptyGhost0 nvCpuIn0 st1 bs1 gs1 ∧
      Bao1xCoreMModeRel nvBoot0EntryImg BOOT0_RESET_PC st1 bs1 gs1 nvEmptyMmioState := by
  obtain ⟨hBareE, hRegE, hPendE, _, _, _⟩ := nv_mkBare 0#1 0#1
  have hCE0 : NvIdleCaches nvEmptyCore0 nvBus0 :=
    ⟨fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hPipeE', _, hAbsE⟩ := nv_build_empty_pipe hBareE rfl nv_codeMem_hasImg hCE0
    (pc := 0x6000_0304#32) rfl rfl rfl rfl rfl
  have hPipeE : PipeGhostInv nvBoot0EntryImg BOOT0_RESET_PC nvEmptyCore0 nvBus0 nvEmptyGhost0 :=
    (show (⟨none, none, none, qvecGet (cpuRegFile nvEmptyCore0.1).2.2.1,
      applyPendingDbusWrites (cpuDbusAxi nvEmptyCore0.1) nvBus0.extMem⟩ : PipeGhost) =
      nvEmptyGhost0 by dsimp only [nvEmptyCore0, nvEmptyGhost0]; rw [hRegE, hPendE nvBus0 rfl]) ▸
      hPipeE'
  have hRelE := nv_mkRel0 (wbV := 0#1) (memV := 0#1) (g := nvEmptyGhost0) (pc := 0x6000_0304#32)
    (ms := nvEmptyMmioState) rfl rfl rfl rfl hAbsE
  obtain ⟨st1, bs1, hBusE⟩ := CoreBusStep.exists_next nvEmptyCore0 nvBus0 nvCpuIn0
  have hDbg0 : DebugMooreQuiescent qget(nvCpuIn0.dbgMoore) := ⟨rfl, rfl, rfl⟩
  obtain ⟨hCE1, hCodeMemE, _⟩ := nv_idle_caches_step hBusE rfl hDbg0 hBareE rfl rfl (Or.inl rfl)
    rfl hCE0
  obtain ⟨hS2PcE, hDecPcE, hExE, hMemE, hWbE, _, _⟩ :=
    nv_idle_pipe_step hBusE rfl hDbg0 hBareE rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hBareE1, hAwE1⟩ := pipeGhostInv_preserve_bareMMode nvBoot0EntryImg BOOT0_RESET_PC
    nvEmptyCore0 st1 nvBus0 bs1 nvCpuIn0 nvEmptyGhost0 hPipeE hBusE rfl hDbg0 (fun _ => rfl)
    (fun h => by cases h) (fun h => by cases h)
    (fun _ _ _ _ _ _ h => by rw [hCE1.icTags0] at h; cases h)
    (fun _ _ _ _ _ h => by rw [hCE1.dcTags0] at h; cases h)
  obtain ⟨hPipeE1, hPostE1, _⟩ := nv_build_empty_pipe hBareE1 hAwE1
    (hCodeMemE.symm ▸ nv_codeMem_hasImg) hCE1 hS2PcE hDecPcE hExE hMemE hWbE
  let gs1 : PipeGhost := ⟨none, none, none, qvecGet (cpuRegFile st1.1).2.2.1,
    applyPendingDbusWrites (cpuDbusAxi st1.1) bs1.extMem⟩
  have hStepE : CoreMModeStep nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 nvEmptyMmioState
      nvEmptyCore0 nvBus0 nvEmptyGhost0 nvCpuIn0 st1 bs1 gs1 :=
    .rv32imStutter hPipeE hPipeE1 hBusE rfl hDbg0
      (by change ((StageRegs.PipeStagesStateRec.ofQ
            (cpuStages nvEmptyCore0.1)).wb.valid &&& _) = 0#1; rfl)
      (fun h => by cases h)
      ⟨rfl, by decide, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl, hBareE1.pendingIrqZero⟩ hPostE1
  refine ⟨st1, bs1, gs1, hStepE, ?_⟩
  rcases bao1xCore_mmode_step_refines_kraken nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0
    nvEmptyMmioState nvEmptyCore0 st1 nvBus0 bs1 nvEmptyGhost0 gs1 nvCpuIn0 hRelE hStepE
    with hStut | ⟨_, ⟨hIn, _⟩, _⟩
  · exact hStut
  · exfalso; unfold pcInImage at hIn
    rw [show nvEmptyMmioState.mach.pc = pc64 0x6000_0304#32 from rfl, pc64_toNat'] at hIn
    rcases hIn with ⟨_, _, hLt⟩
    have hSz : nvBoot0EntryImg.size = 8 := rfl; have hB : BOOT0_RESET_PC.toNat = 0x6000_0000 := rfl
    have hP : (0x6000_0304#32 : BitVec 32).toNat = 0x6000_0304 := rfl; omega

public section
/-- **Headline 3: Zero-Hypothesis Concrete Non-Vacuity Witness (`coreMModeRefines_nonvacuous`):**
Constructs concrete hardware states at Boot0 entry `0x6000_0000` (`nvBoot0EntryImg`:
`0x0000_500f` = `cflush.d.l1`, `0x3000_006f` = `jal x0, +0x300`) and executes a live 2-cycle
(`n = 2`), 2-ISA-step (`k = 2`) `CoreMModeTrace` (Cycle 0→1 non-M3 `.cacheFlushCommit` deriving
live CSR + RF preservation via `MModeStepView`, Cycle 1→2 M3 `.rv32imM2Commit`) plus a live
`.rv32imStutter` step, inhabiting all headlines with ZERO hypotheses. -/
theorem coreMModeRefines_nonvacuous :
    ∃ (img : ByteArray) (s0 s1 s2 st0 st1 : CoreBridge.CoreWithRams)
      (b0 b1 b2 bs0 bs1 : Bao1xBusEnvState) (g0 g1 g2 gs0 gs1 : PipeGhost)
      (inp0 : Core.CpuAclkIn.interp) (mEnv : MmioEnv 32)
      (ms0 ms1 ms2 msStut : MmioState 32) (k : Nat),
      img.size = 8 ∧ readU32LE img 0 = 0x0000_500f#32 ∧ readU32LE img 4 = 0x3000_006f#32 ∧
      Nonempty (MModeStepView s0.1 (feedRamsToCpuAclk s0.2 (feedCoreBusEnv b0 inp0))) ∧
      Bao1xCoreMModeRel img BOOT0_RESET_PC s0 b0 g0 ms0 ∧
      absPc s0.1 = BOOT0_RESET_PC ∧ ms0.tick = 0 ∧ ms0.mach.pc = pc64 BOOT0_RESET_PC ∧
      CoreMModeTrace img BOOT0_RESET_PC mEnv 2 s0 b0 g0 ms0 s2 b2 g2 ms2 ∧
      k = 2 ∧ MmioByteSteps .rv32imacM img BOOT0_RESET_PC mEnv k ms0 ms2 ∧
      Bao1xCoreMModeRel img BOOT0_RESET_PC s2 b2 g2 ms2 ∧
      Bao1xCoreMModeRel img BOOT0_RESET_PC s1 b1 g1 ms1 ∧
      ms1.tick = 1 ∧ ms1.mach.pc = pc64 0x6000_0004#32 ∧ absPc s1.1 = 0x6000_0004#32 ∧
      ms2.tick = 2 ∧ ms2.mach.pc = pc64 0x6000_0304#32 ∧ absPc s2.1 = 0x6000_0304#32 ∧
      CoreMModeStep img BOOT0_RESET_PC mEnv msStut st0 bs0 gs0 inp0 st1 bs1 gs1 ∧
      Bao1xCoreMModeRel img BOOT0_RESET_PC st1 bs1 gs1 msStut := by
  have hM2 : InM2Aperture BOOT0_RESET_PC nvBoot0EntryImg.size :=
    ⟨by decide, by change 0x6000_0000 + 8 ≤ 0x8000_0000; omega⟩
  obtain ⟨hBare0, hReg0, _, _, _, _⟩ := nv_mkBare 1#1 1#1
  have hC0 : NvIdleCaches nvCore0 nvBus0 :=
    ⟨fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAbs0 : absPc nvCore0.1 = BOOT0_RESET_PC := by
    rw [absPc_of_bareMMode nvCore0 hBare0]
    dsimp only [nvCore0, nvMkCpuState, cpuStages, StageRegs.PipeStagesStateRec.ofQ,
      StageRegs.PipeStagesStateRec.toQ, StageRegs.WbStageRec.ofQ, StageRegs.WbStageRec.toQ,
      QPath.get, QType.structGetAt]; simp
  have hRel0 := nv_mkRel0 (wbV := 1#1) (memV := 1#1) (g := nvGhost0) (pc := BOOT0_RESET_PC)
    (ms := nvMmioState0) rfl rfl rfl rfl hAbs0
  obtain ⟨s1, b1, hBus01⟩ := CoreBusStep.exists_next nvCore0 nvBus0 nvCpuIn0
  have hDbg0 : DebugMooreQuiescent qget(nvCpuIn0.dbgMoore) := ⟨rfl, rfl, rfl⟩
  obtain ⟨hC1, hCodeMem1, hExtMem1⟩ := nv_idle_caches_step hBus01 rfl hDbg0 hBare0 rfl rfl
    (Or.inr ⟨rfl, rfl⟩) rfl hC0
  obtain ⟨hS2Pc1, hDecPc1, hEx1, hMem1, hWb1, hWbShift1, hPc1S2V1⟩ :=
    nv_idle_pipe_step hBus01 rfl hDbg0 hBare0 rfl rfl rfl rfl rfl
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hPcReg1, hS2V1⟩ := hPc1S2V1 rfl rfl
  obtain ⟨hWbPc1, hWbF31, hWbRd1, hWbCtrl1, hWbRfD1⟩ := hWbShift1 rfl
  obtain ⟨hBare1, hAwD⟩ := pipeGhostInv_preserve_bareMMode nvDummyImg BOOT0_RESET_PC nvCore0 s1
    nvDummyBus0 _ nvCpuIn0 nvGhost0 nv_dummyPipeInv0 ⟨hBus01.1, rfl⟩ rfl hDbg0 (fun _ => rfl)
    (fun h => by cases h) (fun h => by cases h)
    (fun _ _ _ _ _ _ h => by rw [hC1.icTags0] at h; cases h)
    (fun _ _ _ _ _ h => by rw [hC1.dcTags0] at h; cases h)
  have hAw1 : b1.awPending = false := by rw [hBus01.2]; exact hAwD
  have hReg1 : qvecGet (cpuRegFile s1.1).2.2.1 = fun _ => 0#32 :=
    (coreWithRamsStep_noRfWrite_preserves_regs hBus01.1 hBare0.bootX0ClrZero
      (Or.inr rfl)).trans hReg0
  have hPend1 : applyPendingDbusWrites (cpuDbusAxi s1.1) b1.extMem = nvZeroMem := by
    unfold applyPendingDbusWrites applyDbusCmdStage
    simp [show qget((qget((cpuDbusAxi s1.1) .m2s)) .valid) = 0#1 from hC1.m2s0,
      show qget((qget((cpuDbusAxi s1.1) .s2m)) .valid) = 0#1 from hC1.s2m0,
      hExtMem1, nvBus0, Bao1xBusEnvState.init]
  let g1 : PipeGhost := ⟨none, none, some nvJalEntry, qvecGet (cpuRegFile s1.1).2.2.1,
    applyPendingDbusWrites (cpuDbusAxi s1.1) b1.extMem⟩
  have hWb1' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s1.1)).wb.valid = 1#1 := hWb1
  have hAbsPc1 : absPc s1.1 = 0x6000_0004#32 := by
    rw [absPc_of_bareMMode s1 hBare1]; simp [hWb1', hWbPc1]; rfl
  obtain ⟨hIcCoh1, hDcCoh1, hPost1⟩ :=
    nv_cohs_of_idle hBare1 hC1 (hCodeMem1.symm ▸ nv_codeMem_hasImg) hS2Pc1 hDecPc1
  have hQCsr01 : CoreQuietCsrStep nvCore0 (feedCoreBusEnv nvBus0 nvCpuIn0) s1 :=
    ⟨rfl, by decide, rfl, Or.inl rfl, rfl, rfl, Or.inr (by dsimp only [nvCore0, nvMkCpuState,
      cpuStages, StageRegs.PipeStagesStateRec.ofQ, StageRegs.PipeStagesStateRec.toQ,
      StageRegs.WbStageRec.ofQ, StageRegs.WbStageRec.toQ, StageRegs.WbCtrlRec.ofQ,
      StageRegs.WbCtrlRec.toQ, EnvCtrl.toQ, QPath.get, QType.structGetAt]; decide),
      hBare1.pendingIrqZero⟩
  have hCsr1 := coreWithRamsStep_quietCsr_preserves hBus01.1 hQCsr01 hRel0.csrsEq hRel0.noActiveIrq
  have hStep01 : CoreMModeStep nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 nvMmioState0
      nvCore0 nvBus0 nvGhost0 (feedCoreBusEnv nvBus0 nvCpuIn0) s1 b1 g1 :=
    .cacheFlushCommit 0x0000_500f#32 hBus01.1 (Or.inr rfl) hM2 (by rw [hAbs0]; exact Nat.le_refl _)
      (by rw [hAbs0]; decide) (by rw [hAbs0]; decide) rfl hQCsr01 (Or.inr rfl)
      ⟨hReg0.symm, rfl⟩ ⟨hPend1, by rw [hAbsPc1, hAbs0]; rfl⟩ hPost1
  have ⟨ms1, hAdv01, hRel1⟩ : ∃ ms1,
      MmioByteStep .rv32imacM nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 nvMmioState0 ms1 ∧
      Bao1xCoreMModeRel nvBoot0EntryImg BOOT0_RESET_PC s1 b1 g1 ms1 := by
    rcases bao1xCore_mmode_step_refines_kraken nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0
      nvMmioState0 nvCore0 s1 nvBus0 b1 nvGhost0 g1 (feedCoreBusEnv nvBus0 nvCpuIn0) hRel0 hStep01
      with hBad | hGood
    · exfalso; have := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hBad.pcEq.symm
      dsimp only [nvMmioState0] at this; rw [hAbsPc1, pc64_setWidth32', pc64_setWidth32'] at this
      exact absurd this (by decide)
    · exact hGood
  have hTick1 : ms1.tick = 1 := nv_mmioStep_tick hAdv01
  have hPc1 : ms1.mach.pc = pc64 0x6000_0004#32 := by rw [hRel1.pcEq, hAbsPc1]
  have hRead4 : b1.codeMem.readWord32 0x6000_0004#32 = 0x3000_006f#32 := by
    rw [hCodeMem1]; dsimp only [nvBus0, Bao1xBusEnvState.init]
    unfold PhysMem.readWord32 nvCodeMem; decide
  have hPipe1 : PipeGhostInv nvBoot0EntryImg BOOT0_RESET_PC s1 b1 g1 :=
    { bareMMode := hBare1, icacheCoherent := hIcCoh1, dcacheCoherent := hDcCoh1 false,
      codeMemHasImg := hCodeMem1.symm ▸ nv_codeMem_hasImg, awPendingFalse := hAw1,
      archReg0Eq := rfl, archMem0Eq := rfl, wbPresence := by simp [g1, hWb1'],
      memPresence := by simp [g1, hMem1], exPresence := by simp [g1, hEx1],
      stageSpec :=
        { wbSpec := fun w hw => by
            cases hw; exact
              { fetchedCode := hRead4, pcAligned := rfl, nextPcAligned := rfl,
                rs1Match := by dsimp only [g1]; rw [hReg1]; rfl,
                rs2Match := by dsimp only [g1]; rw [hReg1]; rfl, isStoreDef := by decide,
                execMatch := by dsimp only [g1]; rw [hReg1, hPend1]; exact nv_jal_exec,
                pcMatch := hWbPc1, funct3Match := by rw [hWbF31]; decide,
                rdMatch := by rw [hWbRd1]; decide, ctrlMatch := by rw [hWbCtrl1]; exact ⟨rfl, rfl,
                  by decide, by decide, fun h => (by cases h), by decide, by decide⟩,
                mulDataMatch := fun h => (by cases h), aluDataMatch := fun _ _ => hWbRfD1,
                memStageBMatch := fun h => (by cases h) },
          memSpec := fun _ h => (by cases h), exSpec := fun _ h => (by cases h),
          pcChain := ⟨fun w hw => (by cases hw; rw [hDecPc1]; rfl), fun _ h => (by cases h),
            fun _ h => (by cases h)⟩ },
      absPcEq := by rw [hAbsPc1]; simp [ghostOldestPc, g1, nvJalEntry] }
  obtain ⟨s2, b2, hBus12⟩ := CoreBusStep.exists_next s1 b1 nvCpuIn0
  obtain ⟨hC2, hCodeMem2, _⟩ := nv_idle_caches_step hBus12 rfl hDbg0 hBare1 hS2V1 hEx1
    (Or.inr ⟨by rw [hWbCtrl1]; rfl, by rw [hWbCtrl1]; rfl⟩) hAw1 hC1
  obtain ⟨hS2Pc2, hDecPc2, hEx2, hMem2, hWb2, _, _⟩ :=
    nv_idle_pipe_step hBus12 rfl hDbg0 hBare1 hS2V1 hPcReg1 hS2Pc1 hDecPc1 hEx1 (Or.inl hMem1)
      (Or.inr ⟨by rw [hWbCtrl1]; rfl, by rw [hWbCtrl1]; rfl⟩)
  have hWb2' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s2.1)).wb.valid = 0#1 := by
    rw [hWb2, hMem1]
  obtain ⟨hBare2, hAw2⟩ := pipeGhostInv_preserve_bareMMode nvBoot0EntryImg BOOT0_RESET_PC s1 s2
    b1 b2 nvCpuIn0 g1 hPipe1 hBus12 rfl hDbg0 (fun _ => hC1.burst0)
    (fun h => by rw [hS2V1] at h; cases h) (fun h => by rw [hEx1] at h; cases h)
    (fun _ _ _ _ _ _ h => by rw [hC2.icTags0] at h; cases h)
    (fun _ _ _ _ _ h => by rw [hC2.dcTags0] at h; cases h)
  obtain ⟨hPipe2, hPost2, hAbsPc2⟩ := nv_build_empty_pipe hBare2 hAw2
    (hCodeMem2.symm ▸ hPipe1.codeMemHasImg) hC2 hS2Pc2 hDecPc2 hEx2 hMem2 hWb2'
  let g2 : PipeGhost := ⟨none, none, none, qvecGet (cpuRegFile s2.1).2.2.1,
    applyPendingDbusWrites (cpuDbusAxi s2.1) b2.extMem⟩
  have hFire1 : qget((coreWbCommit s1.1) .fire) = 1#1 := by
    change (qget(s1.1 .stages).2.2.1.1 &&& BitVec.ofBool ((((qget(s1.1 .stages).2.2.1.1 &&&
      qget(s1.1 .stages).2.2.1.2.2.2.1.2.2.2.1) &&& _) ||| (((qget(s1.1 .stages).2.2.1.1 &&&
      qget(s1.1 .stages).2.2.1.2.2.2.1.2.2.2.1) &&& _) ||| (_ &&& ((qget(s1.1 .stages).2.2.1.1 &&&
      qget(s1.1 .stages).2.2.1.2.2.2.1.2.2.2.1) |||
      qget(s1.1 .stages).2.2.2.1.2.1)))) == 0#1)) = 1#1
    rw [show qget(s1.1 .stages).2.2.1.1 = 1#1 from hWb1',
      show qget(s1.1 .stages).2.2.1.2.2.2.1.2.2.2.1 = 0#1 from congrArg StageRegs.WbCtrlRec.memEn
        hWbCtrl1, show qget(s1.1 .stages).2.2.2.1.2.1 = 0#1 from hBare1.ptwShareZero.2]; simp
  have hSafe1 : byteStep1 .rv32im nvBoot0EntryImg BOOT0_RESET_PC
      (withExtMip nvMmioEnv0 ms1) (fun _ => True) := by
    have hPcW1 : (withExtMip nvMmioEnv0 ms1).pc = pc64 0x6000_0004#32 := hPc1
    have hIn1 : pcInImage BOOT0_RESET_PC nvBoot0EntryImg.size (withExtMip nvMmioEnv0 ms1).pc := by
      unfold pcInImage; rw [hPcW1, pc64_toNat']
      have : nvBoot0EntryImg.size = 8 := rfl; have : BOOT0_RESET_PC.toNat = 0x6000_0000 := rfl
      have : (0x6000_0004#32 : BitVec 32).toNat = 0x6000_0004 := rfl
      have : 2 ^ Config.rv32im.bits = 2 ^ 32 := rfl; omega
    have hOff1 : (withExtMip nvMmioEnv0 ms1).pc.toUInt64.toNat - BOOT0_RESET_PC.toNat = 4 := by
      rw [hPcW1, pc64_toNat']; decide
    refine byteStep1_of_fetch32 hIn1 (by rw [hPcW1, pc64_toNat']; decide) (by rw [hOff1]; decide)
      (by rw [hOff1]; decide : decode32 .RV32 (readU32LE nvBoot0EntryImg _) =
        some ⟨.JAL .x0 (.int64 0x300)⟩) ?_
    unfold execDecoded Instr.interp
    dsimp only [Config.rv32im, Config.bits, Config.ialign, Xlen.bits]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget, MachineData.setReg,
      Kraken.Effects.All]; rw [hPcW1]
    have hAl4 : ((pc64 0x6000_0004#32 + 0x300).toBitVec.setWidth 32).toNat % 4 = 0 := by decide
    change Kraken.Effects.All (fun _ => True)
      (if ((pc64 0x6000_0004#32 + 0x300).toBitVec.setWidth 32).toNat % 4 = 0 then _ else _)
    simp only [hAl4, ↓reduceIte]; trivial
  have hQCsr12 : CoreQuietCsrStep s1 nvCpuIn0 s2 :=
    ⟨rfl, by decide, hCsr1.2.2, Or.inl hEx1, hBare1.hadExcZero, hBare1.pendingIrqZero,
      Or.inr (by rw [hWbCtrl1]; dsimp only [nvCore0, nvMkCpuState, cpuStages,
        StageRegs.PipeStagesStateRec.ofQ, StageRegs.PipeStagesStateRec.toQ,
        StageRegs.MemStageRec.ofQ, StageRegs.MemStageRec.toQ, StageRegs.MemCtrlRec.ofQ,
        StageRegs.MemCtrlRec.toQ, StageRegs.WbCtrlRec.ofQ, StageRegs.WbCtrlRec.toQ,
        EnvCtrl.toQ, QPath.get, QType.structGetAt]; decide), hBare2.pendingIrqZero⟩
  have hStep12 : CoreMModeStep nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 ms1
      s1 b1 g1 nvCpuIn0 s2 b2 g2 :=
    .rv32imM2Commit hM2 hPipe1 hPipe2 hBus12 rfl hDbg0 hFire1 (fun h => by rw [hS2V1] at h; cases h)
      (by rw [hAbsPc1]; refine ⟨by decide, by decide⟩) hSafe1 rfl hQCsr12 hPost2
  have ⟨ms2, hAdv12, hRel2⟩ : ∃ ms2,
      MmioByteStep .rv32imacM nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 ms1 ms2 ∧
      Bao1xCoreMModeRel nvBoot0EntryImg BOOT0_RESET_PC s2 b2 g2 ms2 := by
    rcases bao1xCore_mmode_step_refines_kraken nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0
      ms1 s1 s2 b1 b2 g1 g2 nvCpuIn0 hRel1 hStep12 with hBad | hGood
    · exfalso
      have := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) (hBad.pcEq.symm.trans hPc1)
      rw [hAbsPc2, pc64_setWidth32', pc64_setWidth32'] at this; exact absurd this (by decide)
    · exact hGood
  have hTr : CoreMModeTrace nvBoot0EntryImg BOOT0_RESET_PC nvMmioEnv0 2
      nvCore0 nvBus0 nvGhost0 nvMmioState0 s2 b2 g2 ms2 :=
    .stepCommit (feedCoreBusEnv nvBus0 nvCpuIn0) hStep01 hAdv01 hRel1
      (.stepCommit nvCpuIn0 hStep12 hAdv12 hRel2 (.refl s2 b2 g2 ms2))
  obtain ⟨st1, bs1, gs1, hStepE, hRelE1⟩ := nv_stutter_witness
  obtain ⟨_, _, _, hRelEnd, _⟩ := bao1xCore_mmode_trace_refines_kraken hRel0 hTr
  exact ⟨nvBoot0EntryImg, nvCore0, s1, s2, nvEmptyCore0, st1, nvBus0, b1, b2, nvBus0, bs1,
    nvGhost0, g1, g2, nvEmptyGhost0, gs1, nvCpuIn0, nvMmioEnv0, nvMmioState0, ms1, ms2,
    nvEmptyMmioState, 2, rfl, by decide, by decide,
    stepCpuAclk_mmodeView nvCore0.1 (feedRamsToCpuAclk nvCore0.2 (feedCoreBusEnv nvBus0 nvCpuIn0)),
    hRel0, hAbs0, rfl, rfl, hTr, rfl, .step hAdv01 (.step hAdv12 (.refl (cfg := .rv32imacM) ms2)),
    hRelEnd, hRel1, hTick1, hPc1, hAbsPc1, by rw [nv_mmioStep_tick hAdv12, hTick1],
    by rw [hRel2.pcEq, hAbsPc2]; rfl, hAbsPc2, hStepE, hRelE1⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.stepCpuAclk_mmodeView'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stepCpuAclk_mmodeView
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_zicsr_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_zicsr_refines_mmioStep
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mModeTrap_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mModeTrap_refines_mmioStep
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mret_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mret_refines_mmioStep
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_rvc_step_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_rvc_step_refines_mmioStep
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mmioLoad32_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mmioLoad32_refines_mmioStep
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1x_mmioStore32_refines_mmioStep'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1x_mmioStore32_refines_mmioStep
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1xCore_mmode_step_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xCore_mmode_step_refines_kraken
/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.bao1xCore_mmode_trace_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bao1xCore_mmode_trace_refines_kraken
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.coreMModeRefines_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coreMModeRefines_nonvacuous
end
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
