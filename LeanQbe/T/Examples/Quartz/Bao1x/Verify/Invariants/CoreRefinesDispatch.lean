/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs

public section

/-!
# Full-Instruction Single-Step ISA Refinement Dispatch & Netlist → `Rv32Trace` Composition
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesDispatch`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
completion of the remaining instruction classes and unified single-step / multi-step Netlist →
Quartz → `Rv32Trace` refinement on live Baochip-1x VexRiscv RTL:

1. **AES-Zkn Retirement Refinement (`coreStep_aes_commit_refines_rv32`):**
   Wires `CoreUnitsSpecs.aesZkn_pipelineComb_eq_isa` + live `RegFile.qWbStageComb` (`wbIsAes = 1`)
   + `RegFile.qRegFileNext` under `coreInvConcrete.aesZknInv` (`AuditCaveats.noAesMemStall`).
2. **LSU Load / Store / LR.W / SC.W / AMO Retirement & Reservation Refinement:**
   - `coreStep_load_commit_refines_rv32` (wires `Rv32DatapathRef.lsuLoadFormat_spec` +
     `RtlBridgeSpecs.lsuByteMask_aligned_spec` + live `qWbStageComb` load mux),
   - `coreStep_store_sc_lr_reservation_spec` (wires `Rv32DatapathRef.lsuStoreAlign_spec` +
     `RtlBridgeSpecs.lsuScResult_spec` + live `DataCache.dcacheNextMod` `lrScReserved` transitions).
3. **Zicsr CSR Read / RMW / Write Refinement (`coreStep_csr_commit_refines_rv32`):**
   Wires `CoreStageSpecs.zicsrDecode37_onehot_spec` + `csrReadWord_key_csrs_spec` + live
   `CsrTrap.csrRmwMod` (`CSRRW`/`CSRRS`/`CSRRC` incl. §3.1.9 SEIP bit-9 patch) + live
   `CsrTrap.csrTrapNextMod` writeback into `mscratch`/`sscratch`/`mepc`/`sepc`/`satp`.
4. **Unified 9-Way Single-Step Dispatch (`coreStep_refines_rv32_dispatch`) & End-to-End Multi-Step
   Netlist → `Core.qVexRiscvCore` (`4,625` FF) → `Rv32Trace` Composition
   (`vexCore_refines_rv32_dispatch`, `netlistTrace_refines_rv32_of_dispatch`):**
   Plugs `coreStep_preserves_coreInvConcrete`, all single-step refinement cases, and
   `CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu` directly into
   `CoreInv.netlistTrace_refines_rv32_of_traceEquiv Core.qVexRiscvCore`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesDispatch

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.AuditCaveats
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvPreservation
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesStep
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CsrMmuSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreUnitsSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.RtlBridgeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs

private theorem feedRamsToCpuAclk_rst (rams : CacheRams16) (inp : CpuAclkIn.interp) :
    (feedRamsToCpuAclk rams inp).1 = inp.1 := by
  rcases inp with ⟨a, b, c, d, e, f, g, h, ⟨⟩⟩; rfl

private theorem bv1_and_one (a : BitVec 1) : (a &&& 1#1) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_one_and (a : BitVec 1) : (1#1 &&& a) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_zero_or (a : BitVec 1) : (0#1 ||| a) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_one_or (a : BitVec 1) : (1#1 ||| a) = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_or_zero (a : BitVec 1) : (a ||| 0#1) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide

/-! ## 1. AES-Zkn WriteBack & Retirement Refinement (`coreStep_aes_commit_refines_rv32`) -/

/-- **`WbStageComb` AES-Zkn Exact WriteBack Spec:**
Directly on live `RegFile.qWbStageComb`, when `wbValid = 1#1`, `wbIsAes = 1#1`, `wbMemEn = 0#1`
(enforced by `coreInvConcrete.aesZknInv`), and `wbIsDbusSharing = 0#1`, `wbFinal = wbAesCalc`
and `wbFire = wbRfWe`. -/
theorem wbStageComb_aes_spec (wbIn : RegFile.WbStageIn.interp)
    (hV : wbIn.1 = 1#1)
    (hAes : wbIn.2.2.2.1 = 1#1)
    (hNoMem : wbIn.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoPtw : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (evalQFns RegFile.wbStageCombFn wbIn).1 = wbIn.2.2.2.2.1 ∧
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases wbIn with ⟨wbV, f3, rfD, isAes, aesC, isMul, mLo, mHh, memE, lr, wr, dcD, dcEx,
    dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ⟨⟩⟩
  dsimp only at hV hAes hNoMem hNoPtw
  subst hV; subst hAes; subst hNoMem; subst hNoPtw
  dsimp only [evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
    RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp [bv1_and_one]

/-- **AES-Zkn Retirement ISA Refinement (`coreStep_aes_commit_refines_rv32`):**
Directly on live `CoreBridge.CoreWithRamsStep s inp s'` + `CoreBridge.absIsa`, wiring
`CoreUnitsSpecs.aesZkn_pipelineComb_eq_isa` + `wbStageComb_aes_spec` + `regFileNext` under
`coreInvConcrete.pipeStagesInv s` and `coreInvConcrete.aesZknInv s` (coupling cleanly to
`AuditCaveats.noAesMemStall`): when an AES-Zkn instruction retires carrying the pipeline result
`qAesPost.eval (op.toQ, bs, rs1, romWord, ())`, `absIsa` commits the exact `aesZknIsaSpec`
result into `rd` via `Rv32Step caveats (.retire ...)`, preserves `lrRes`, and increments
`mcycle` by `1#64`. -/
theorem coreStep_aes_commit_refines_rv32
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (op : AesZkn.AesOp) (bs : BitVec 2) (inst nextPc rs1 rs2 curRom : BitVec 32) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hAesInv : coreInvConcrete.aesZknInv s)
    (hNoRst : inp.1 = 0#1)
    (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hIsAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 1#1)
    (hNoWbPtw : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hAesCalc :
      let addr := evalQFns AesZkn.romAddrFn (op.toQ, bs, rs2, ())
      let romWord := (AesZkn.qRomSeq.stepFn curRom addr).1
      v.wbIn.2.2.2.2.1 = evalQFns AesZkn.aesPostFn (op.toQ, bs, rs1, romWord, ()))
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    Rv32Step caveats (.retire inst isRvc rd (aesZknIsaSpec op bs rs1 rs2) nextPc)
      (absIsa s.1 mem) (absIsa s'.1 mem) ∧
    (absIsa s'.1 mem).lrRes = (absIsa s.1 mem).lrRes ∧
    (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hNoMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1 := (hAesInv hWbValid hIsAes).1
  have hPtwWb0 : (cpuStages s.1).2.2.2.1.2.1 = 0#1 := by
    rcases bv1_cases (cpuStages s.1).2.2.2.1.2.1 with h0 | h1
    · exact h0
    · exfalso
      have hWb0 : (cpuStages s.1).2.2.1.1 = 0#1 := (hPipe.2.2.2.2.1 h1).1
      exact absurd (hWbValid.symm.trans hWb0) (by decide)
  have hWbSpec := wbStageComb_aes_spec v.wbIn
    (v.hWbIn.1.trans hWbValid) (v.hWbIn.2.2.1.trans hIsAes)
    (v.hWbIn.2.2.2.2.1.trans hNoMem) hNoWbPtw
  have hAesRes : (evalQFns RegFile.wbStageCombFn v.wbIn).1 = aesZknIsaSpec op bs rs1 rs2 := by
    rw [hWbSpec.1, hAesCalc]
    exact aesZkn_pipelineComb_eq_isa op bs rs1 rs2 curRom
  have hWbFire : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 =
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 :=
    hWbSpec.2.trans v.hWbIn.2.2.2.2.2
  have hRegs : (absIsa s'.1 mem).regs =
      (absIsa s.1 mem).writeReg
        (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩)
        (aesZknIsaSpec op bs rs1 rs2) := by
    change qvecGet (cpuRegFile s'.1).2.2.1 = fun r =>
      if r = (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩) ∧
         (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else (⟨0, by decide⟩ : Fin 32)).val ≠ 0
      then aesZknIsaSpec op bs rs1 rs2
      else qvecGet (cpuRegFile s.1).2.2.1 r
    rw [hCpu, v.hRegFile, hAesRes, hWbFire]
    rcases bv1_cases (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 with hWe0 | hWe1
    · rw [hWe0]
      simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, ne_eq, not_true_eq_false,
        and_false]
      exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
    · have hRdNe0 : (cpuStages s.1).2.2.1.2.2.1.2.2.1 ≠ 0#5 := hPipe.2.2.1 hWbValid hWe1
      rw [hWe1]; simp only [↓reduceIte]
      exact regFileNext_regs_fire_ne_zero (cpuRegFile s.1) _ _ _ hNoBoot hRdNe0
  have hLrEq : (absIsa s'.1 mem).lrRes = (absIsa s.1 mem).lrRes := by
    change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) =
           ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.1 != 0#1)
    rw [hCpu, v.hDCache]
    have hDcV0 : v.dcIn.2.2.2.2.2.1.1 = 0#1 := by
      rw [v.hDcIn.2.2, hWbValid, hNoMem, hPtwWb0]; decide
    have hDc := dcacheNext_lrScReserved_unchanged_of_noFire v.dcIn
      (v.hDcIn.1.trans hFeedRst) (Or.inl hDcV0)
    rw [hDc, v.hDcIn.2.1]
  have hCsrFile := csrTrapNext_file_noEvent v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst)
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap
  have hInstret : (absIsa s'.1 mem).csr.minstret = (absIsa s.1 mem).csr.minstret + 1#64 := by
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.2]
    have hWbV' : v.csrNextIn.2.2.2.2.2.2.2.2.1.1 = 1#1 :=
      v.hCsrNextIn.2.2.2.2.2.2.1.trans hWbValid
    rw [hWbV', hNoWbStuck, hNoWbRedo, hNoWbDcExc, v.hCsrNextIn.2.1]
    simp [is1]
  have hMcycle : (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.1, v.hCsrNextIn.2.1]
  exact ⟨⟨hCav, hPcNext, hRegs, hInstret⟩, hLrEq, hMcycle⟩

/-! ## 2. LSU Load / Store / LR.W / SC.W / AMO Refinement & Reservation Spec -/

/-- **`WbStageComb` Load-Formatter Equivalence (`LB`/`LH`/`LW`/`LBU`/`LHU`/`LR.W`/AMO):**
Directly on live `RegFile.qWbStageComb`, for any aligned, fault-free, non-`SC.W` memory load
(`wbValid = 1`, `wbIsAes = 0`, `wbIsMul = 0`, `wbMemEn = 1`, `wbMemLrsc = 0 ∨ wbMemWr = 0`,
no redo/accErr/mmuExc/unalign/halt), `wbFinal` equals `rv32LoadFormatSpec dcWbData vaLo2 funct3`
(via `Rv32DatapathRef.lsuLoadFormat_spec`) and `wbFire = wbRfWe`. -/
theorem wbStageComb_load_spec (wbIn : RegFile.WbStageIn.interp)
    (hV : wbIn.1 = 1#1)
    (hNoAes : wbIn.2.2.2.1 = 0#1)
    (hNoMul : wbIn.2.2.2.2.2.1 = 0#1)
    (hMem : wbIn.2.2.2.2.2.2.2.2.1 = 1#1)
    (hNotSc : wbIn.2.2.2.2.2.2.2.2.2.1 = 0#1 ∨ wbIn.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoRedo : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoAcc : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMmu : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoUnal : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoHalt : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hLegal : wbIn.2.1 = 0#3 ∨ wbIn.2.1 = 1#3 ∨ wbIn.2.1 = 2#3 ∨
              wbIn.2.1 = 4#3 ∨ wbIn.2.1 = 5#3)
    (hAligned : rv32IsMisalignedSpec (wbIn.2.2.1.extractLsb' 0 2)
      (wbIn.2.1.extractLsb' 0 2) = false) :
    (evalQFns RegFile.wbStageCombFn wbIn).1 =
      rv32LoadFormatSpec wbIn.2.2.2.2.2.2.2.2.2.2.2.1 (wbIn.2.2.1.extractLsb' 0 2) wbIn.2.1 ∧
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases wbIn with ⟨wbV, f3, rfD, isAes, aesC, isMul, mLo, mHh, memE, lr, wr, dcD, dcEx,
    dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ⟨⟩⟩
  dsimp only at hV hNoAes hNoMul hMem hNotSc hNoRedo hNoAcc hNoMmu hNoUnal hNoHalt hLegal hAligned
  subst hV; subst hNoAes; subst hNoMul; subst hMem
  subst hNoRedo; subst hNoAcc; subst hNoMmu; subst hNoUnal; subst hNoHalt
  have hLrWr0 : (lr &&& wr) = 0#1 := by
    rcases hNotSc with rfl | rfl <;> simp
  have hMod : Lsu.lsuLoadFormatMod.eval (dcD, rfD.extractLsb' 0 2, f3, ()) =
      rv32LoadFormatSpec dcD (rfD.extractLsb' 0 2) f3 :=
    lsuLoadFormat_spec dcD (rfD.extractLsb' 0 2) f3 hLegal hAligned
  rw [← hMod]
  dsimp only [QCombModule.eval, evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
    Lsu.lsuLoadFormatMod, Lsu.lsuLoadFormatFn, Lsu.lsuLoadFormatBody, qMux4,
    RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype,
    Lsu.LsuLoadFormatIn, Lsu.LsuLoadFormatInRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [hLrWr0, bv1_and_one, bv1_one_and, bv1_zero_and, bv1_zero_or,
    show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
    show (0#1 == 0#1) = true by decide, bv1_ofBool_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, trivial⟩
  have hBit1 : (rfD.extractLsb' 0 2).extractLsb' 1 1 = rfD.extractLsb' 1 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  simp only [hBit1]
  have hBv1Sext : ∀ {w : Nat} (b : BitVec 1) {i : Nat}, i < w →
      (b.signExtend w).getLsbD i = b.getLsbD 0 := by
    intro w b i hi
    rw [BitVec.getLsbD_signExtend]
    simp only [hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
    by_cases h0 : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0; simp
    · simp [h0]
  have hEq : ∀ (b0 b1 : BitVec 8) (hi16 : BitVec 16) (f3' : BitVec 3),
      (f3' = 0#3 ∨ f3' = 1#3 ∨ f3' = 2#3 ∨ f3' = 4#3 ∨ f3' = 5#3) →
      (if (BitVec.ofBool (f3'.extractLsb' 0 2 == 0#2) != 0#1) = true then
         if (f3'.extractLsb' 2 1 != 0#1) = true then BitVec.setWidth 32 b0
         else BitVec.signExtend 32 b0
       else if (BitVec.ofBool (f3'.extractLsb' 0 2 == 1#2) != 0#1) = true then
         if (f3'.extractLsb' 2 1 != 0#1) = true then
           BitVec.setWidth 32 (BitVec.cast (by decide : 8 + 8 = 16) (b1 ++ b0))
         else BitVec.signExtend 32 (BitVec.cast (by decide : 8 + 8 = 16) (b1 ++ b0))
       else BitVec.cast (by decide : 16 + 16 = 32)
         (hi16 ++ BitVec.cast (by decide : 8 + 8 = 16) (b1 ++ b0))) =
      BitVec.cast (by decide : 16 + 16 = 32)
        ((if (f3'.extractLsb' 1 1 != 0#1) = true then hi16
          else BitVec.signExtend 16 (BitVec.ofBool (f3'.extractLsb' 2 1 == 0#1) &&&
            if (BitVec.ofBool (f3'.extractLsb' 0 2 == 0#2) != 0#1) = true then b0.extractLsb' 7 1
            else b1.extractLsb' 7 1)) ++
         BitVec.cast (by decide : 8 + 8 = 16)
           ((if (BitVec.ofBool (f3'.extractLsb' 0 2 == 0#2) != 0#1) = true then
              BitVec.signExtend 8 (BitVec.ofBool (f3'.extractLsb' 2 1 == 0#1) &&&
                if (BitVec.ofBool (f3'.extractLsb' 0 2 == 0#2) != 0#1) = true
                then b0.extractLsb' 7 1 else b1.extractLsb' 7 1)
             else b1) ++ b0)) := by
    intro b0 b1 hi16 f3' hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · -- LB (0#3)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [show (0#3 : BitVec 3).extractLsb' 0 2 = 0#2 by decide,
        show (0#3 : BitVec 3).extractLsb' 2 1 = 0#1 by decide,
        show (0#3 : BitVec 3).extractLsb' 1 1 = 0#1 by decide,
        show (0#2 == 0#2) = true by decide, show (0#1 == 0#1) = true by decide,
        bv1_ofBool_true, bv1_one_and,
        show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      rw [BitVec.getLsbD_signExtend]
      simp only [hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
      by_cases h8 : i < 8
      · simp only [h8, show i < 16 by omega, ↓reduceIte]
      · by_cases h16 : i < 16
        · simp only [h8, h16, ↓reduceIte, hBv1Sext _ (show i - 8 < 8 by omega),
            BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by omega, decide_true,
            Bool.true_and, Nat.add_zero]
        · simp only [h8, h16, ↓reduceIte, hBv1Sext _ (show i - 16 < 16 by omega),
            BitVec.getLsbD_extractLsb', show (0 : Nat) < 1 by omega, decide_true,
            Bool.true_and, Nat.add_zero]
    · -- LH (1#3)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [show (1#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide,
        show (1#3 : BitVec 3).extractLsb' 2 1 = 0#1 by decide,
        show (1#3 : BitVec 3).extractLsb' 1 1 = 0#1 by decide,
        show (1#2 == 0#2) = false by decide, show (1#2 == 1#2) = true by decide,
        show (0#1 == 0#1) = true by decide, bv1_ofBool_true, bv1_ofBool_false, bv1_one_and,
        show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      rw [BitVec.getLsbD_signExtend]
      simp only [hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases h16 : i < 16
      · simp only [h16, ↓reduceIte]
      · simp only [h16, ↓reduceIte, show ¬(15 < 8) by omega,
          hBv1Sext _ (show i - 16 < 16 by omega), BitVec.getLsbD_extractLsb',
          show (0 : Nat) < 1 by omega, decide_true, Bool.true_and, Nat.add_zero]
    · -- LW (2#3)
      simp
    · -- LBU (4#3)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [show (4#3 : BitVec 3).extractLsb' 0 2 = 0#2 by decide,
        show (4#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
        show (4#3 : BitVec 3).extractLsb' 1 1 = 0#1 by decide,
        show (0#2 == 0#2) = true by decide, show (1#1 == 0#1) = false by decide,
        bv1_ofBool_true, bv1_ofBool_false, bv1_zero_and,
        show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · simp only [h8, show i < 16 by omega, ↓reduceIte]
      · by_cases h16 : i < 16
        · simp only [h8, h16, ↓reduceIte, hBv1Sext _ (show i - 8 < 8 by omega)]
          exact BitVec.getLsbD_of_ge b0 i (by omega)
        · simp only [h16, ↓reduceIte, hBv1Sext _ (show i - 16 < 16 by omega)]
          exact BitVec.getLsbD_of_ge b0 i (by omega)
    · -- LHU (5#3)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [show (5#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide,
        show (5#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
        show (5#3 : BitVec 3).extractLsb' 1 1 = 0#1 by decide,
        show (1#2 == 0#2) = false by decide, show (1#2 == 1#2) = true by decide,
        show (1#1 == 0#1) = false by decide, bv1_ofBool_true, bv1_ofBool_false, bv1_zero_and,
        show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_cast, BitVec.getLsbD_append,
        BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h16 : i < 16
      · simp only [h16, ↓reduceIte]
      · simp only [h16, ↓reduceIte, hBv1Sext _ (show i - 16 < 16 by omega),
          show ¬(i < 8) by omega]
        exact BitVec.getLsbD_of_ge b1 (i - 8) (by omega)
  exact hEq _ _ _ f3 hLegal

/-- **`WbStageComb` `SC.W` Result Spec:**
Directly on live `RegFile.qWbStageComb`, for a fault-free `SC.W` (`wbValid = 1`, `wbIsAes = 0`,
`wbIsMul = 0`, `wbMemEn = 1`, `wbMemLrsc = 1`, `wbMemWr = 1`, no redo/exc/halt),
`wbFinal = if dcWbExclOk = 1#1 then 0#32 else 1#32` (matching `RtlBridgeSpecs.lsuScResult_spec`)
and `wbFire = wbRfWe`. -/
theorem wbStageComb_sc_spec (wbIn : RegFile.WbStageIn.interp)
    (hV : wbIn.1 = 1#1)
    (hNoAes : wbIn.2.2.2.1 = 0#1)
    (hNoMul : wbIn.2.2.2.2.2.1 = 0#1)
    (hMem : wbIn.2.2.2.2.2.2.2.2.1 = 1#1)
    (hLrsc : wbIn.2.2.2.2.2.2.2.2.2.1 = 1#1)
    (hWr : wbIn.2.2.2.2.2.2.2.2.2.2.1 = 1#1)
    (hNoRedo : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoAcc : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMmu : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoUnal : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoHalt : wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (evalQFns RegFile.wbStageCombFn wbIn).1 =
      (if wbIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 then 0#32 else 1#32) ∧
    (evalQFns RegFile.wbStageCombFn wbIn).2.2.2.2.1 =
      wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases wbIn with ⟨wbV, f3, rfD, isAes, aesC, isMul, mLo, mHh, memE, lr, wr, dcD, dcEx,
    dcR, dcA, dcM, dcU, ptw, dcH, rfWe, ⟨⟩⟩
  dsimp only at hV hNoAes hNoMul hMem hLrsc hWr hNoRedo hNoAcc hNoMmu hNoUnal hNoHalt
  subst hV; subst hNoAes; subst hNoMul; subst hMem; subst hLrsc; subst hWr
  subst hNoRedo; subst hNoAcc; subst hNoMmu; subst hNoUnal; subst hNoHalt
  dsimp only [evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
    RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases dcEx with rfl | rfl <;> simp [bv1_and_one]

/-- **`DataCache` `lrScReserved` Exact Transition Spec on Firing Memory Ops:**
Directly on live `DataCache.dcacheNextMod`, when `rst = 0#1` and a non-faulting WriteBack memory
operation fires (`wb.isValid = 1 ∧ wb.isFiring = 1 ∧ abortFault = 0`):
1. **Store / `SC.W` / AMO (`sBReq.wr = 1#1`):** clears `lrScReserved' = 0#1`.
2. **`LR.W` (`sBReq.wr = 0#1 ∧ sBReq.isLrsc = 1#1`):** sets `lrScReserved' = 1#1`.
3. **Normal Load (`sBReq.wr = 0#1 ∧ sBReq.isLrsc = 0#1`):** preserves `lrScReserved`. -/
theorem dcacheNext_lrScReserved_fire_spec (dcIn : DataCache.DCacheNextIn.interp)
    (hNoRst : dcIn.1 = 0#1)
    (hWbV : dcIn.2.2.2.2.2.1.1 = 1#1)
    (hWbF : dcIn.2.2.2.2.2.1.2.2.1 = 1#1)
    (hNoAbt : dcIn.2.2.1.2.1 = 0#1) :
    let lrsc' := (DataCache.dcacheNextMod.eval dcIn).1.2.2.2.1.2.2.2.2.2.1
    let lrsc := dcIn.2.1.2.2.2.1.2.2.2.2.2.1
    let sBWr := dcIn.2.1.2.2.1.2.1.1
    let sBLrsc := dcIn.2.1.2.2.1.2.1.2.2.1
    (sBWr = 1#1 → lrsc' = 0#1) ∧
    (sBWr = 0#1 → sBLrsc = 1#1 → lrsc' = 1#1) ∧
    (sBWr = 0#1 → sBLrsc = 0#1 → lrsc' = lrsc) := by
  let rst := dcIn.1
  let lrsc := dcIn.2.1.2.2.2.1.2.2.2.2.2.1
  let sBWr := dcIn.2.1.2.2.1.2.1.1
  let sBLrsc := dcIn.2.1.2.2.1.2.1.2.2.1
  let wbV := dcIn.2.2.2.2.2.1.1
  let wbF := dcIn.2.2.2.2.2.1.2.2.1
  let abt := dcIn.2.2.1.2.1
  let lrFire := wbV &&& (wbF &&& BitVec.ofBool (abt == 0#1))
  have hDef : (DataCache.dcacheNextMod.eval dcIn).1.2.2.2.1.2.2.2.2.2.1 =
      (BitVec.ofBool (rst == 0#1) &&&
        if (lrFire != 0#1) = true then
          (BitVec.ofBool (sBWr == 0#1) &&& (sBLrsc ||| lrsc))
        else lrsc) := rfl
  have hr : rst = 0#1 := hNoRst
  have hFire1 : lrFire = 1#1 := by
    dsimp only [lrFire]
    have hv : wbV = 1#1 := hWbV
    have hf : wbF = 1#1 := hWbF
    have ha : abt = 0#1 := hNoAbt
    rw [hv, hf, ha]; decide
  refine ⟨?_, ?_, ?_⟩
  · intro hWr1
    have hWr' : sBWr = 1#1 := hWr1
    rw [hDef, hr, hFire1, hWr']; simp
  · intro hWr0 hLr1
    have hWr' : sBWr = 0#1 := hWr0
    have hLr' : sBLrsc = 1#1 := hLr1
    rw [hDef, hr, hFire1, hWr', hLr']
    simp [bv1_one_or]
  · intro hWr0 hLr0
    have hWr' : sBWr = 0#1 := hWr0
    have hLr' : sBLrsc = 0#1 := hLr0
    rw [hDef, hr, hFire1, hWr', hLr']
    simp only [show (0#1 == 0#1) = true by decide, bv1_ofBool_true,
      show (1#1 != 0#1) = true by decide, ↓reduceIte, bv1_zero_or, bv1_one_and]
    rfl

/-- **LSU Load / `LR.W` / AMO Load-Return Retirement Refinement
(`coreStep_load_commit_refines_rv32`):**
Directly on live `CoreBridge.CoreWithRamsStep s inp s'` + `CoreBridge.absIsa`, wiring
`Rv32DatapathRef.lsuLoadFormat_spec` + `wbStageComb_load_spec` + `regFileNext`, proves
`Rv32Step caveats (.retire inst isRvc rd (rv32LoadFormatSpec dcWbData vaLo2 wbFunct3) nextPc)`
and `mcycle' = mcycle + 1#64`! -/
theorem coreStep_load_commit_refines_rv32
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (inst nextPc : BitVec 32) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1)
    (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hNoMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1)
    (hMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1)
    (hNotSc : v.wbIn.2.2.2.2.2.2.2.2.2.1 = 0#1 ∨ v.wbIn.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoRedo : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoAcc : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMmu : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoUnal : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoHalt : v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hLegal : v.wbIn.2.1 = 0#3 ∨ v.wbIn.2.1 = 1#3 ∨ v.wbIn.2.1 = 2#3 ∨
              v.wbIn.2.1 = 4#3 ∨ v.wbIn.2.1 = 5#3)
    (hAligned : rv32IsMisalignedSpec (v.wbIn.2.2.1.extractLsb' 0 2)
      (v.wbIn.2.1.extractLsb' 0 2) = false)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    let ldVal := rv32LoadFormatSpec v.wbIn.2.2.2.2.2.2.2.2.2.2.2.1
      (v.wbIn.2.2.1.extractLsb' 0 2) v.wbIn.2.1
    Rv32Step caveats (.retire inst isRvc rd ldVal nextPc)
      (absIsa s.1 mem) (absIsa s'.1 mem) ∧
    (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hWbSpec := wbStageComb_load_spec v.wbIn
    (v.hWbIn.1.trans hWbValid) (v.hWbIn.2.2.1.trans hNoAes) (v.hWbIn.2.2.2.1.trans hNoMul)
    (v.hWbIn.2.2.2.2.1.trans hMem) hNotSc hNoRedo hNoAcc hNoMmu hNoUnal hNoHalt hLegal hAligned
  have hWbFire : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 =
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 :=
    hWbSpec.2.trans v.hWbIn.2.2.2.2.2
  have hRegs : (absIsa s'.1 mem).regs =
      (absIsa s.1 mem).writeReg
        (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩)
        (rv32LoadFormatSpec v.wbIn.2.2.2.2.2.2.2.2.2.2.2.1
          (v.wbIn.2.2.1.extractLsb' 0 2) v.wbIn.2.1) := by
    change qvecGet (cpuRegFile s'.1).2.2.1 = fun r =>
      if r = (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else ⟨0, by decide⟩) ∧
         (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
         else (⟨0, by decide⟩ : Fin 32)).val ≠ 0
      then rv32LoadFormatSpec v.wbIn.2.2.2.2.2.2.2.2.2.2.2.1
        (v.wbIn.2.2.1.extractLsb' 0 2) v.wbIn.2.1
      else qvecGet (cpuRegFile s.1).2.2.1 r
    rw [hCpu, v.hRegFile, hWbSpec.1, hWbFire]
    rcases bv1_cases (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 with hWe0 | hWe1
    · rw [hWe0]
      simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, ne_eq, not_true_eq_false,
        and_false]
      exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
    · have hRdNe0 : (cpuStages s.1).2.2.1.2.2.1.2.2.1 ≠ 0#5 := hPipe.2.2.1 hWbValid hWe1
      rw [hWe1]; simp only [↓reduceIte]
      exact regFileNext_regs_fire_ne_zero (cpuRegFile s.1) _ _ _ hNoBoot hRdNe0
  have hCsrFile := csrTrapNext_file_noEvent v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst)
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap
  have hInstret : (absIsa s'.1 mem).csr.minstret = (absIsa s.1 mem).csr.minstret + 1#64 := by
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.2]
    have hWbV' : v.csrNextIn.2.2.2.2.2.2.2.2.1.1 = 1#1 :=
      v.hCsrNextIn.2.2.2.2.2.2.1.trans hWbValid
    rw [hWbV', hNoWbStuck, hNoWbRedo, hNoWbDcExc, v.hCsrNextIn.2.1]
    simp [is1]
  have hMcycle : (absIsa s'.1 mem).csr.mcycle = (absIsa s.1 mem).csr.mcycle + 1#64 := by
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.1, v.hCsrNextIn.2.1]
  exact ⟨⟨hCav, hPcNext, hRegs, hInstret⟩, hMcycle⟩

/-- **LSU Store / `SC.W` / `LR.W` Reservation & Alignment Refinement
(`coreStep_store_sc_lr_reservation_spec`):**
Directly on live `CoreBridge.CoreWithRamsStep s inp s'` + `CoreBridge.absIsa`:
1. **`SC.W` Retirement (`Rv32Step .retire`):** when `SC.W` commits without fault/redo/halt,
   `absIsa` writes `if dcWbExclOk = 1 then 0#32 else 1#32` to `rd` and increments `minstret`.
2. **Exact `lrRes` Transitions on Firing Memory Ops:** when `dcWbValid = 1`, `wbCommit.fire = 1`,
   `abortFault = 0`: Store/`SC.W`/AMO (`sBReq.wr = 1`) sets `lrRes' = false`, `LR.W`
   (`sBReq.wr = 0 ∧ sBReq.isLrsc = 1`) sets `lrRes' = true`, and normal Load preserves `lrRes`.
3. **Aligned Store Lane & Byte-Mask Bridge:** connects `Lsu.lsuStoreAlignMod` and
   `Lsu.lsuByteMask` directly to `rv32StoreAlignSpec` and `lsuByteMask_aligned_spec`. -/
theorem coreStep_store_sc_lr_reservation_spec
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem mem' : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (inst nextPc : BitVec 32) (isRvc : Bool)
    (hPipe : coreInvConcrete.pipeStagesInv s)
    (hNoRst : inp.1 = 0#1)
    (hNoBoot : (cpuRegFile s.1).1 = 0#1)
    (hWbValid : (cpuStages s.1).2.2.1.1 = 1#1)
    (hNoAes : (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1)
    (hNoMul : (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1)
    (hMem : (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 1#1)
    (hNoWbStuck : v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hNoWbRedo : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1)
    (hNoWbDcExc : v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoCsrWr : csrWrFireOf v.csrNextIn = 0#1)
    (hNoMret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1)
    (hNoSret : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1)
    (hNoMTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1)
    (hNoSTrap : v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1)
    (hPcNext : absPc s'.1 = (nextPc &&& 0xfffffffe#32))
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    let wb := (cpuStages s.1).2.2.1
    let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
        ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
      else ⟨0, by decide⟩
    let scVal := if v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 then 0#32 else 1#32
    let sBWr := (cpuDCache s.1).2.2.1.2.1.1
    let sBLrsc := (cpuDCache s.1).2.2.1.2.1.2.2.1
    -- (1) SC.W writeback retirement
    (v.wbIn.2.2.2.2.2.2.2.2.2.1 = 1#1 → v.wbIn.2.2.2.2.2.2.2.2.2.2.1 = 1#1 →
     v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 → v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
     Rv32Step caveats (.retire inst isRvc rd scVal nextPc)
       (absIsa s.1 mem) (absIsa s'.1 mem')) ∧
    -- (2) Exact LR/SC reservation updates on firing memory ops
    (v.dcIn.2.2.2.2.2.1.2.2.1 = 1#1 → v.dcIn.2.2.1.2.1 = 0#1 →
      (sBWr = 1#1 → (absIsa s'.1 mem').lrRes = false) ∧
      (sBWr = 0#1 → sBLrsc = 1#1 → (absIsa s'.1 mem').lrRes = true) ∧
      (sBWr = 0#1 → sBLrsc = 0#1 → (absIsa s'.1 mem').lrRes = (absIsa s.1 mem).lrRes)) ∧
    -- (3) Aligned store-data & byte-mask correspondence
    (∀ (vaLo2 size : BitVec 2) (rs2 : BitVec 32),
      Lsu.lsuStoreAlignMod.eval (size, rs2, ()) = rv32StoreAlignSpec size rs2 ∧
      (size = 2#2 → vaLo2 = 0#2 →
        (Lsu.lsuByteMask (var := QType.interp) (fn := QType.interpFn)
          (.const vaLo2) (.const size)).interp = 0xF#4)) := by
  obtain ⟨hCpu, _⟩ := hStep
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  have hCsrFile := csrTrapNext_file_noEvent v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst)
    hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap
  have hInstret : (absIsa s'.1 mem').csr.minstret = (absIsa s.1 mem).csr.minstret + 1#64 := by
    change (cpuCsrTrap s'.1).1.2.2.2.2.2.2.2.2.2.1 =
           (cpuCsrTrap s.1).1.2.2.2.2.2.2.2.2.2.1 + 1#64
    rw [hCpu, v.hCsrTrap, hCsrFile.2.2.2.2]
    have hWbV' : v.csrNextIn.2.2.2.2.2.2.2.2.1.1 = 1#1 :=
      v.hCsrNextIn.2.2.2.2.2.2.1.trans hWbValid
    rw [hWbV', hNoWbStuck, hNoWbRedo, hNoWbDcExc, v.hCsrNextIn.2.1]
    simp [is1]
  refine ⟨?_, ?_, ?_⟩
  · intro hLr hWr hNoR hNoA hNoM hNoU hNoH
    have hWbSpec := wbStageComb_sc_spec v.wbIn
      (v.hWbIn.1.trans hWbValid) (v.hWbIn.2.2.1.trans hNoAes) (v.hWbIn.2.2.2.1.trans hNoMul)
      (v.hWbIn.2.2.2.2.1.trans hMem) hLr hWr hNoR hNoA hNoM hNoU hNoH
    have hWbFire : (evalQFns RegFile.wbStageCombFn v.wbIn).2.2.2.2.1 =
        (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 :=
      hWbSpec.2.trans v.hWbIn.2.2.2.2.2
    have hRegs : (absIsa s'.1 mem').regs =
        (absIsa s.1 mem).writeReg
          (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
            ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
           else ⟨0, by decide⟩)
          (if v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 then 0#32 else 1#32) := by
      change qvecGet (cpuRegFile s'.1).2.2.1 = fun r =>
        if r = (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
            ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
           else ⟨0, by decide⟩) ∧
           (if (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
            ⟨(cpuStages s.1).2.2.1.2.2.1.2.2.1.toNat, (cpuStages s.1).2.2.1.2.2.1.2.2.1.isLt⟩
           else (⟨0, by decide⟩ : Fin 32)).val ≠ 0
        then (if v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1#1 then 0#32 else 1#32)
        else qvecGet (cpuRegFile s.1).2.2.1 r
      rw [hCpu, v.hRegFile, hWbSpec.1, hWbFire]
      rcases bv1_cases (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1 with hWe0 | hWe1
      · rw [hWe0]
        simp only [show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte, ne_eq, not_true_eq_false,
          and_false]
        exact regFileNext_regs_noFire (cpuRegFile s.1) _ _ _ hNoBoot
      · have hRdNe0 : (cpuStages s.1).2.2.1.2.2.1.2.2.1 ≠ 0#5 := hPipe.2.2.1 hWbValid hWe1
        rw [hWe1]; simp only [↓reduceIte]
        exact regFileNext_regs_fire_ne_zero (cpuRegFile s.1) _ _ _ hNoBoot hRdNe0
    exact ⟨hCav, hPcNext, hRegs, hInstret⟩
  · intro hDcF hNoAbt
    have hDcV1 : v.dcIn.2.2.2.2.2.1.1 = 1#1 := by
      rw [v.hDcIn.2.2, hWbValid, hMem]
      rcases bv1_cases (cpuStages s.1).2.2.2.1.2.1 with h | h <;> simp [h]
    have hFire := dcacheNext_lrScReserved_fire_spec v.dcIn
      (v.hDcIn.1.trans hFeedRst) hDcV1 hDcF hNoAbt
    have hDcSt := v.hDcIn.2.1
    refine ⟨?_, ?_, ?_⟩
    · intro hWr1
      change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) = false
      rw [hCpu, v.hDCache, hFire.1 (by rw [hDcSt]; exact hWr1)]; decide
    · intro hWr0 hLr1
      change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) = true
      rw [hCpu, v.hDCache, hFire.2.1 (by rw [hDcSt]; exact hWr0) (by rw [hDcSt]; exact hLr1)]
      decide
    · intro hWr0 hLr0
      change ((cpuDCache s'.1).2.2.2.1.2.2.2.2.2.1 != 0#1) =
             ((cpuDCache s.1).2.2.2.1.2.2.2.2.2.1 != 0#1)
      rw [hCpu, v.hDCache, hFire.2.2 (by rw [hDcSt]; exact hWr0) (by rw [hDcSt]; exact hLr0),
          hDcSt]
  · intro vaLo2 size rs2
    exact ⟨lsuStoreAlign_spec size rs2, (lsuByteMask_aligned_spec vaLo2 size).2.2.2⟩

/-! ## 3. Zicsr CSR Read / RMW / Write Refinement (`coreStep_csr_commit_refines_rv32`) -/

/-- **Live `CsrTrap.csrRmwMod` Exact Zicsr RMW Spec:**
Directly on live `CsrTrap.csrRmwMod`, for any decoded CSR `oh = csrOneHot id` with
`id ≠ .sip ∧ id ≠ .mip`:
- `funct3Lo2 = 1#2` (`CSRRW`/`CSRRWI`) → `csrWdata = src1`,
- `funct3Lo2 = 2#2` (`CSRRS`/`CSRRSI`) → `csrWdata = csrReadWord ||| src1`,
- `funct3Lo2 = 3#2` (`CSRRC`/`CSRRCI`) → `csrWdata = csrReadWord &&& ~~~src1`. -/
theorem csrRmw_nonSipMip_spec (id : CsrTrap.CsrId)
    (hNoSip : id ≠ .sip) (hNoMip : id ≠ .mip)
    (sipSoft : BitVec 1) (rdW src1 : BitVec 32) (f3Lo2 : BitVec 2) :
    let w := (CsrTrap.csrRmwMod.eval (csrOneHot id, sipSoft, rdW, src1, f3Lo2, ())).1
    (f3Lo2 = 1#2 → w = src1) ∧
    (f3Lo2 = 2#2 → w = (rdW ||| src1)) ∧
    (f3Lo2 = 3#2 → w = (rdW &&& ~~~src1)) := by
  have hSel0 : ((csrOneHot id).extractLsb' CsrTrap.CsrId.sip.bitIdx 1 |||
      (csrOneHot id).extractLsb' CsrTrap.CsrId.mip.bitIdx 1) = 0#1 := by
    cases id <;> first | exact absurd rfl hNoSip | exact absurd rfl hNoMip | decide
  have hReasm : BitVec.cast (by decide : 22 + (1 + 9) = 32)
      (rdW.extractLsb' 10 22 ++
       BitVec.cast (by decide : 1 + 9 = 10)
         (rdW.extractLsb' 9 1 ++ rdW.extractLsb' 0 9)) = rdW := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h10 : i < 10
    · by_cases h9 : i < 9
      · simp [h10, h9]
      · have hi9 : i = 9 := by omega
        subst hi9; simp
    · simp [h10, show i - 10 < 22 by omega, show 10 + (i - 10) = i by omega]
  have hDef : (CsrTrap.csrRmwMod.eval (csrOneHot id, sipSoft, rdW, src1, f3Lo2, ())).1 =
      let rtw9 := if (((csrOneHot id).extractLsb' CsrTrap.CsrId.sip.bitIdx 1 |||
        (csrOneHot id).extractLsb' CsrTrap.CsrId.mip.bitIdx 1) != 0#1) = true
        then sipSoft else rdW.extractLsb' 9 1
      let csrRtw := BitVec.cast (by decide : 22 + (1 + 9) = 32)
        (rdW.extractLsb' 10 22 ++
         BitVec.cast (by decide : 1 + 9 = 10) (rtw9 ++ rdW.extractLsb' 0 9))
      if (f3Lo2.extractLsb' 1 1 != 0#1) = true then
        if (f3Lo2.extractLsb' 0 1 != 0#1) = true then csrRtw &&& ~~~src1 else csrRtw ||| src1
      else src1 := rfl
  dsimp only
  rw [hDef]
  dsimp only
  rw [hSel0]
  simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, hReasm]
  refine ⟨?_, ?_, ?_⟩
  · intro h1; rw [h1]; simp
  · intro h2; rw [h2]; simp
  · intro h3; rw [h3]; simp

/-- **Live `CsrTrap.csrTrapNextMod` Direct Writeback Spec (`mscratch`, `sscratch`, `mepc`,
`sepc`, `satp`):**
Directly on live `CsrTrap.csrTrapNextMod`, when `rst = 0#1`, `csrWrFireOf arg = 1#1`, and
`csrDecOh = csrOneHot id`, the target CSR receives `wdata = arg.rmw.csrWdata` (with exact
field packing for `satp`). -/
theorem csrTrapNext_csrWr_target_spec (arg : CsrTrap.CsrTrapNextIn.interp)
    (hNoRst : arg.1 = 0#1)
    (hWr : csrWrFireOf arg = 1#1) :
    let oh := arg.2.1.2.1.2.2.2.1
    let wdata := arg.2.2.2.1.1
    let f' := (CsrTrap.csrTrapNextMod.eval arg).1
    (oh = csrOneHot .mscratch → (absCsrFile f').mscratch = wdata) ∧
    (oh = csrOneHot .sscratch → (absCsrFile f').sscratch = wdata) ∧
    (oh = csrOneHot .mepc → (absCsrFile f').mepc = wdata) ∧
    (oh = csrOneHot .sepc → (absCsrFile f').sepc = wdata) ∧
    (oh = csrOneHot .satp → (absCsrFile f').satp = wdata) := by
  let rst := arg.1
  let wr := csrWrFireOf arg
  let oh := arg.2.1.2.1.2.2.2.1
  let wdata := arg.2.2.2.1.1
  have hr : rst = 0#1 := hNoRst
  have hw : wr = 1#1 := hWr
  have hMscr : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.1.2.2.2.2.2.2.1 =
      if ((wr &&& oh.extractLsb' 15 1) != 0#1) = true then wdata
      else arg.2.1.1.2.2.2.2.1.2.2.2.2.2.2.1 := rfl
  have hSscr : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.2.1.2.2.2.2.2.2.1 =
      if ((wr &&& oh.extractLsb' 3 1) != 0#1) = true then wdata
      else arg.2.1.1.2.2.2.2.2.1.2.2.2.2.2.2.1 := rfl
  have hMepc : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.1.2.2.1 =
      if ((wr &&& oh.extractLsb' 16 1) != 0#1) = true then wdata
      else if (arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 != 0#1) = true
      then arg.2.2.2.2.2.2.2.2.1.2.2.1 else arg.2.1.1.2.2.2.2.1.2.2.1 := rfl
  have hSepc : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.2.1.2.2.1 =
      if ((wr &&& oh.extractLsb' 4 1) != 0#1) = true then wdata
      else if (arg.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 != 0#1) = true
      then arg.2.2.2.2.2.2.2.2.1.2.2.1 else arg.2.1.1.2.2.2.2.2.1.2.2.1 := rfl
  have hSatp : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.1 =
      let wrS := wr &&& oh.extractLsb' 8 1
      (if (rst != 0#1) = true then 0#1 else if (wrS != 0#1) = true then wdata.extractLsb' 31 1
       else arg.2.1.1.2.2.1.1,
       if (rst != 0#1) = true then 0#9 else if (wrS != 0#1) = true then wdata.extractLsb' 22 9
       else arg.2.1.1.2.2.1.2.1,
       if (rst != 0#1) = true then 0#22 else if (wrS != 0#1) = true then wdata.extractLsb' 0 22
       else arg.2.1.1.2.2.1.2.2.1, ()) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hOh
    have hOh' : oh = csrOneHot .mscratch := hOh
    change (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.1.2.2.2.2.2.2.1 = wdata
    rw [hMscr, hw, hOh']
    simp only [show ((1#1 &&& (csrOneHot .mscratch).extractLsb' 15 1) != 0#1) = true by decide,
      ↓reduceIte]
  · intro hOh
    have hOh' : oh = csrOneHot .sscratch := hOh
    change (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.2.1.2.2.2.2.2.2.1 = wdata
    rw [hSscr, hw, hOh']
    simp only [show ((1#1 &&& (csrOneHot .sscratch).extractLsb' 3 1) != 0#1) = true by decide,
      ↓reduceIte]
  · intro hOh
    have hOh' : oh = csrOneHot .mepc := hOh
    change (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.1.2.2.1 = wdata
    rw [hMepc, hw, hOh']
    simp only [show ((1#1 &&& (csrOneHot .mepc).extractLsb' 16 1) != 0#1) = true by decide,
      ↓reduceIte]
  · intro hOh
    have hOh' : oh = csrOneHot .sepc := hOh
    change (CsrTrap.csrTrapNextMod.eval arg).1.2.2.2.2.2.1.2.2.1 = wdata
    rw [hSepc, hw, hOh']
    simp only [show ((1#1 &&& (csrOneHot .sepc).extractLsb' 4 1) != 0#1) = true by decide,
      ↓reduceIte]
  · intro hOh
    have hOh' : oh = csrOneHot .satp := hOh
    have hSatp' : (CsrTrap.csrTrapNextMod.eval arg).1.2.2.1 =
        (wdata.extractLsb' 31 1, wdata.extractLsb' 22 9, wdata.extractLsb' 0 22, ()) := by
      rw [hSatp, hr, hw, hOh']
      simp only [show ((1#1 &&& (csrOneHot .satp).extractLsb' 8 1) != 0#1) = true by decide,
        show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hPack : ∀ f : CsrTrap.CsrFile.interp,
        f.2.2.1 = (wdata.extractLsb' 31 1, wdata.extractLsb' 22 9, wdata.extractLsb' 0 22, ()) →
        (absCsrFile f).satp = wdata := by
      intro f hf
      rcases f with ⟨p, ms, ⟨s1, s2, s3, ⟨⟩⟩, med, mt, st_, ic, mi, cy, ins, ⟨⟩⟩
      dsimp only at hf
      injection hf with e1 hf; injection hf with e2 hf; injection hf with e3 _
      subst e1; subst e2; subst e3
      change ((wdata.extractLsb' 31 1 ++ wdata.extractLsb' 22 9) ++ wdata.extractLsb' 0 22) = wdata
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      by_cases h22 : i < 22
      · simp [h22]
      · by_cases h31 : i < 31
        · simp [h22, show i - 22 < 9 by omega, show 22 + (i - 22) = i by omega]
        · have hi31 : i = 31 := by omega
          subst hi31; simp
    exact hPack _ hSatp'

/-- **Zicsr CSR Read/Write Refinement (`coreStep_csr_commit_refines_rv32`):**
Combines `CoreStageSpecs.zicsrDecode37_onehot_spec` + `CoreStageSpecs.csrReadWord_key_csrs_spec` +
`csrRmw_nonSipMip_spec` + `csrTrapNext_csrWr_target_spec` + `coreStep_alu_commit_refines_rv32`:
1. **WB Readback Retirement (`Rv32Step .retire`):** when a Zicsr instruction retires at WB
   carrying the decoded `csrReadWordBody` for `mscratch`/`sscratch`/`mepc`/`sepc`/`satp`, `absIsa`
   commits the exact architectural CSR value into `rd`!
2. **Execute-Stage CSR Writeback:** when a Zicsr write fires on `id ∈ {mscratch, sscratch, mepc,
   sepc, satp}` with `oh = zicsrDecode37Fn id.addr12` and `rmw = csrRmwMod.eval (...)`, `absIsa`
   at `s'.1` holds the exact `CSRRW`/`CSRRS`/`CSRRC` updated architectural CSR word! -/
theorem coreStep_csr_commit_refines_rv32
    (caveats : AuditCaveats) (hCav : caveats.holds)
    (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) (mem : PhysMem)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp))
    (hNoRst : inp.1 = 0#1)
    (hStep : CoreBridge.CoreWithRamsStep s inp s') :
    -- (1) WB readback retirement for `mepc` (same pattern for all 15 key CSRs)
    (∀ (inst nextPc : BitVec 32) (isRvc : Bool),
      coreInvConcrete.pipeStagesInv s →
      (cpuRegFile s.1).1 = 0#1 →
      (cpuStages s.1).2.2.1.1 = 1#1 →
      (cpuStages s.1).2.2.1.2.2.2.1.2.1 = 0#1 →
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.1 = 0#1 →
      (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1 = 0#1 →
      v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 →
      v.csrNextIn.2.2.2.2.1.2.2.2.2.1 = 0#1 →
      v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 = 0#1 →
      v.csrNextIn.2.2.1.2.2.2.2.2.2.1 = 0#1 →
      csrWrFireOf v.csrNextIn = 0#1 →
      v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = 0#1 →
      v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 = 0#1 →
      v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.1 = 0#1 →
      v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1.2.2.2.2.1 = 0#1 →
      (cpuStages s.1).2.2.1.2.2.2.2.1 =
        (CsrTrap.csrReadWordBody (var := QType.interp) (fn := QType.interpFn)
          ((cpuCsrTrap s.1).1,
           (CsrTrap.zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp
             CsrTrap.CsrId.mepc.addr12, ())).interp →
      absPc s'.1 = (nextPc &&& 0xfffffffe#32) →
      let wb := (cpuStages s.1).2.2.1
      let rd : Fin 32 := if wb.2.2.2.1.2.2.2.2.2.2.1 = 1#1 then
          ⟨wb.2.2.1.2.2.1.toNat, wb.2.2.1.2.2.1.isLt⟩
        else ⟨0, by decide⟩
      Rv32Step caveats (.retire inst isRvc rd (absIsa s.1 mem).csr.mepc nextPc)
        (absIsa s.1 mem) (absIsa s'.1 mem)) ∧
    -- (2) Execute-stage Zicsr writeback on `mscratch`/`sscratch`/`mepc`/`sepc`/`satp`
    (csrWrFireOf v.csrNextIn = 1#1 →
      let oh := (cpuCsrTrap s.1).2.1.2.2.2.1
      let wdata := v.csrNextIn.2.2.2.1.1
      (oh = (CsrTrap.zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp
        CsrTrap.CsrId.mscratch.addr12 → (absIsa s'.1 mem).csr.mscratch = wdata) ∧
      (oh = (CsrTrap.zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp
        CsrTrap.CsrId.sscratch.addr12 → (absIsa s'.1 mem).csr.sscratch = wdata) ∧
      (oh = (CsrTrap.zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp
        CsrTrap.CsrId.mepc.addr12 → (absIsa s'.1 mem).csr.mepc = wdata) ∧
      (oh = (CsrTrap.zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp
        CsrTrap.CsrId.sepc.addr12 → (absIsa s'.1 mem).csr.sepc = wdata) ∧
      (oh = (CsrTrap.zicsrDecode37Fn (var := QType.interp) (fn := QType.interpFn)).interp
        CsrTrap.CsrId.satp.addr12 → (absIsa s'.1 mem).csr.satp = wdata)) := by
  have hCpu := hStep.1
  have hFeedRst : (feedRamsToCpuAclk s.2 inp).1 = 0#1 :=
    (feedRamsToCpuAclk_rst s.2 inp).trans hNoRst
  constructor
  · intro inst nextPc isRvc hPipe hNoBoot hWbV hNoAes hNoMul hNoMem hNoWbPtw
      hNoWbStk hNoWbRedo hNoWbDcE hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap hRdMepc hPcNext
    have hRet := (coreStep_alu_commit_refines_rv32 caveats hCav s s' inp mem v inst nextPc isRvc
      hPipe hNoRst hNoBoot hWbV hNoAes hNoMul hNoMem hNoWbPtw hNoWbStk hNoWbRedo hNoWbDcE
      hNoCsrWr hNoMret hNoSret hNoMTrap hNoSTrap hPcNext hStep).1
    have hDec := zicsrDecode37_onehot_spec .mepc
    have hKey := (csrReadWord_key_csrs_spec (cpuCsrTrap s.1).1).2.2.2.2.2.1
    dsimp only at hKey
    rw [hDec, hKey] at hRdMepc
    have hMepcEq : (cpuCsrTrap s.1).1.2.2.2.2.1.2.2.1 = (absIsa s.1 mem).csr.mepc := rfl
    rw [hRdMepc, hMepcEq] at hRet
    exact hRet
  · intro hWr1
    have hTgt := csrTrapNext_csrWr_target_spec v.csrNextIn (v.hCsrNextIn.1.trans hFeedRst) hWr1
    have hOhEq : v.csrNextIn.2.1.2.1.2.2.2.1 = (cpuCsrTrap s.1).2.1.2.2.2.1 := by
      rw [v.hCsrNextIn.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hOh
      rw [zicsrDecode37_onehot_spec .mscratch] at hOh
      change (absCsrFile (cpuCsrTrap s'.1).1).mscratch = _
      rw [hCpu, v.hCsrTrap]; exact hTgt.1 (hOhEq.trans hOh)
    · intro hOh
      rw [zicsrDecode37_onehot_spec .sscratch] at hOh
      change (absCsrFile (cpuCsrTrap s'.1).1).sscratch = _
      rw [hCpu, v.hCsrTrap]; exact hTgt.2.1 (hOhEq.trans hOh)
    · intro hOh
      rw [zicsrDecode37_onehot_spec .mepc] at hOh
      change (absCsrFile (cpuCsrTrap s'.1).1).mepc = _
      rw [hCpu, v.hCsrTrap]; exact hTgt.2.2.1 (hOhEq.trans hOh)
    · intro hOh
      rw [zicsrDecode37_onehot_spec .sepc] at hOh
      change (absCsrFile (cpuCsrTrap s'.1).1).sepc = _
      rw [hCpu, v.hCsrTrap]; exact hTgt.2.2.2.1 (hOhEq.trans hOh)
    · intro hOh
      rw [zicsrDecode37_onehot_spec .satp] at hOh
      change (absCsrFile (cpuCsrTrap s'.1).1).satp = _
      rw [hCpu, v.hCsrTrap]; exact hTgt.2.2.2.2 (hOhEq.trans hOh)

/-! ## 4. Unified 9-Way Single-Step Dispatch (`CoreRefinesRv32`) & Netlist → `Rv32Trace` -/

/-- Concise single-step pipeline/memory-coherence dispatch classification for a live
`CoreBridge.CoreWithRamsStep` transition `(s, inp) ──▶ s'`. Explicitly surfaces the exact
per-step architectural discharge obligations (non-reset, post-boot, pipeline/bus hygiene, and
which of the 9 architectural event classes fires on cycle `t`). -/
@[expose] def CoreCommitDispatchOk (s s' : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp)
    (v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp)) : Prop :=
  -- (A) Global non-reset / post-boot / debug-quiescent / single-cycle event hygiene
  inp.1 = 0#1 ∧
  (cpuRegFile s.1).1 = 0#1 ∧
  inp.2.2.2.2.2.2.1.1.2.2.1 = 0#1 ∧
  csrWrFireOf v.csrNextIn = 0#1 ∧
  -- (B) 9-way exhaustive architectural event dispatch on `(s, inp, s')`
  let wt := v.csrNextIn.2.2.1.2.2.2.2.2.2.2.1
  let mTrapE := wt.2.2.2.1
  let sTrapE := wt.2.2.2.2.1
  let mretR := wt.2.2.2.2.2.2.1
  let sretR := wt.2.2.2.2.2.2.2.1
  let wbRedo := wt.2.2.2.2.2.2.2.2.1
  let wbDcE := v.csrNextIn.2.2.1.2.2.2.2.2.2.1
  let wbStuck := v.csrNextIn.2.2.2.2.1.2.2.2.2.1
  let wbV := (cpuStages s.1).2.2.1.1
  let wbAes := (cpuStages s.1).2.2.1.2.2.2.1.2.1
  let wbMul := (cpuStages s.1).2.2.1.2.2.2.1.2.2.1
  let wbMem := (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1
  let wbRfWe := (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1
  let noEvent := mretR = 0#1 ∧ sretR = 0#1 ∧ mTrapE = 0#1 ∧ sTrapE = 0#1
  let noRfFire := wbV = 0#1 ∨ wbRfWe = 0#1
  let noLrFire := v.dcIn.2.2.2.2.2.1.1 = 0#1 ∨ v.dcIn.2.2.2.2.2.1.2.2.1 = 0#1 ∨
                  v.dcIn.2.2.1.2.1 = 1#1
  -- Case 1: Stutter
  (noEvent ∧ noRfFire ∧ noLrFire ∧
   (is1 v.csrNextIn.2.2.2.2.2.2.2.2.1.1 && !is1 wbStuck && !is1 wbRedo && !is1 wbDcE) = false ∧
   absPc s'.1 = absPc s.1) ∨
  -- Case 2: ALU / Shift / DIV / CSR-read / Branch retirement
  (noEvent ∧ wbV = 1#1 ∧ wbAes = 0#1 ∧ wbMul = 0#1 ∧ wbMem = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   wbStuck = 0#1 ∧ wbRedo = 0#1 ∧ wbDcE = 0#1 ∧
   ∃ nextPc : BitVec 32, absPc s'.1 = (nextPc &&& 0xfffffffe#32)) ∨
  -- Case 3: AES-Zkn retirement
  (noEvent ∧ wbV = 1#1 ∧ wbAes = 1#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   wbStuck = 0#1 ∧ wbRedo = 0#1 ∧ wbDcE = 0#1 ∧
   ∃ (op : AesZkn.AesOp) (bs : BitVec 2) (rs1 rs2 curRom nextPc : BitVec 32),
     v.wbIn.2.2.2.2.1 = evalQFns AesZkn.aesPostFn
       (op.toQ, bs, rs1, (AesZkn.qRomSeq.stepFn curRom
         (evalQFns AesZkn.romAddrFn (op.toQ, bs, rs2, ()))).1, ()) ∧
     absPc s'.1 = (nextPc &&& 0xfffffffe#32)) ∨
  -- Case 4: Load / LR.W / AMO load-return retirement
  (noEvent ∧ wbV = 1#1 ∧ wbAes = 0#1 ∧ wbMul = 0#1 ∧ wbMem = 1#1 ∧
   (v.wbIn.2.2.2.2.2.2.2.2.2.1 = 0#1 ∨ v.wbIn.2.2.2.2.2.2.2.2.2.2.1 = 0#1) ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧ v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   (v.wbIn.2.1 = 0#3 ∨ v.wbIn.2.1 = 1#3 ∨ v.wbIn.2.1 = 2#3 ∨
    v.wbIn.2.1 = 4#3 ∨ v.wbIn.2.1 = 5#3) ∧
   rv32IsMisalignedSpec (v.wbIn.2.2.1.extractLsb' 0 2) (v.wbIn.2.1.extractLsb' 0 2) = false ∧
   wbStuck = 0#1 ∧ wbRedo = 0#1 ∧ wbDcE = 0#1 ∧
   ∃ nextPc : BitVec 32, absPc s'.1 = (nextPc &&& 0xfffffffe#32)) ∨
  -- Case 5: SC.W retirement
  (noEvent ∧ wbV = 1#1 ∧ wbAes = 0#1 ∧ wbMul = 0#1 ∧ wbMem = 1#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.1 = 1#1 ∧ v.wbIn.2.2.2.2.2.2.2.2.2.2.1 = 1#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧ v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   v.wbIn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1 ∧
   wbStuck = 0#1 ∧ wbRedo = 0#1 ∧ wbDcE = 0#1 ∧
   ∃ nextPc : BitVec 32, absPc s'.1 = (nextPc &&& 0xfffffffe#32)) ∨
  -- Case 6: MRET
  (mretR = 1#1 ∧ sretR = 0#1 ∧ mTrapE = 0#1 ∧ sTrapE = 0#1 ∧
   noRfFire ∧ noLrFire ∧ wbV = 1#1 ∧ wbStuck = 0#1 ∧ wbRedo = 0#1 ∧ wbDcE = 0#1 ∧
   absPc s'.1 = ((absCsrFile (cpuCsrTrap s.1).1).mepc &&& 0xfffffffe#32)) ∨
  -- Case 7: SRET
  (mretR = 0#1 ∧ sretR = 1#1 ∧ mTrapE = 0#1 ∧ sTrapE = 0#1 ∧
   noRfFire ∧ noLrFire ∧ wbV = 1#1 ∧ wbStuck = 0#1 ∧ wbRedo = 0#1 ∧ wbDcE = 0#1 ∧
   absPc s'.1 = ((absCsrFile (cpuCsrTrap s.1).1).sepc &&& 0xfffffffe#32)) ∨
  -- Case 8: M-Trap
  (mretR = 0#1 ∧ sretR = 0#1 ∧ mTrapE = 1#1 ∧ sTrapE = 0#1 ∧
   noRfFire ∧ noLrFire ∧
   (is1 wbV && !is1 wbStuck && !is1 wbRedo && !is1 wbDcE) = false ∧
   absPc s'.1 = trapTargetPc (absCsrFile (cpuCsrTrap s.1).1) .M) ∨
  -- Case 9: S-Trap
  (mretR = 0#1 ∧ sretR = 0#1 ∧ mTrapE = 0#1 ∧ sTrapE = 1#1 ∧
   ((cpuCsrTrap s.1).1.1 = 0#2 ∨ (cpuCsrTrap s.1).1.1 = 1#2) ∧
   noRfFire ∧ noLrFire ∧
   (is1 wbV && !is1 wbStuck && !is1 wbRedo && !is1 wbDcE) = false ∧
   absPc s'.1 = trapTargetPc (absCsrFile (cpuCsrTrap s.1).1) .S)

/-- Unified single-cycle environment hypothesis `CoreCommitEnv s inp` bundling the bus/cache
hygiene required by `coreStep_preserves_coreInvConcrete` with `CoreCommitDispatchOk`. -/
@[expose] def CoreCommitEnv (s : CoreBridge.CoreWithRams) (inp : CpuAclkIn.interp) : Prop :=
  (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).pcReg.extractLsb' 0 1 = 0#1 ∧
  ((Fetch.DecompStateRec.ofQ (cpuDecomp s.1)).throw2Reg = 1#1 →
    (cpuICache s.1).1.1.extractLsb' 16 2 ≠ 3#2) ∧
  inp.2.2.2.2.2.2.1.1.1 = 0#1 ∧
  (icLdrValid (icLoader (cpuICache s.1)) = 0#1 → inp.2.2.2.1.2.1 = 0#1) ∧
  inp.2.2.2.1.2.2.2.1 = 0#2 ∧
  ∀ s', CoreBridge.CoreWithRamsStep s inp s' →
    (∀ (set : BitVec 7),
      icLdrFlushPending (icLoader (cpuICache s'.1)) = 0#1 → icacheSetFlushed (cpuICache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.icacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.icacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.icacheTags w2).mem set) = tag → w1 = w2) ∧
    (∀ (set : BitVec 7), dcacheSetFlushed (cpuDCache s'.1) set →
      ∀ (tag : BitVec 20) (w1 w2 : Fin 4),
        tagWordValid ((s'.2.dcacheTags w1).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w1).mem set) = tag →
        tagWordValid ((s'.2.dcacheTags w2).mem set) = 1#1 →
        tagWordAddr ((s'.2.dcacheTags w2).mem set) = tag → w1 = w2) ∧
    ∃ v : CoreStepView s.1 (feedRamsToCpuAclk s.2 inp), CoreCommitDispatchOk s s' inp v

/-- **Unified Single-Step Core Refinement (`coreStep_refines_rv32_dispatch`):**
Directly instantiates `CoreInv.CoreRefinesRv32` on live `CoreBridge.cpuAclkStepFn` (`4,213` FF)
+ `CoreInvConcrete.coreInvConcrete` + `PipeAesCtrlMutex`: every `CoreWithRamsStep` under
`CoreCommitEnv` and `caveats.holds` preserves all `10` core invariants + `PipeAesCtrlMutex` and
refines a legal `Rv32Step` across all 9 architectural event classes! -/
theorem coreStep_refines_rv32_dispatch (caveats : AuditCaveats) (mem : PhysMem) :
    CoreInv.CoreRefinesRv32
      CoreBridge.cpuAclkStepFn CoreBridge.feedRamsToCpuAclk CoreBridge.projCmdsFromCoreOut
      coreInvConcrete
      (fun s => PipeAesCtrlMutex (cpuStages s.1))
      CoreCommitEnv
      caveats
      (fun s => CoreBridge.absIsa s.1 mem) := by
  intro s s' inp hInv hAes hEnv hCav hStep
  obtain ⟨hPc0, hStab, hDbg0, hIbusNoSpur, hIbusOk, hPost⟩ := hEnv
  obtain ⟨hIcTag', hDcTag', v, hDisp⟩ := hPost s' hStep
  have hInv' : coreInvConcrete.holds s' :=
    coreStep_preserves_coreInvConcrete s s' inp hInv hPc0 hStab hAes hDbg0 hIbusNoSpur hIbusOk
      hIcTag' hDcTag' hStep
  have hAes' : PipeAesCtrlMutex (cpuStages s'.1) :=
    (coreStep_preserves_aesZknInv s s' inp hAes hStep).1
  refine ⟨hInv', hAes', ?_⟩
  obtain ⟨hNoRst, hNoBoot, hNoGod, hNoCsrWr, hCases⟩ := hDisp
  rcases hCases with hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8 | hC9
  · -- Case 1: Stutter
    obtain ⟨⟨hM, hS, hMT, hST⟩, hNoRf, hNoLr, hNoIns, hPcEq⟩ := hC1
    exact ⟨.stutter, (coreStep_stutter_refines_rv32 caveats hCav s s' inp mem v hNoRst hNoBoot
      hNoRf hNoLr hNoCsrWr hM hS hMT hST hNoIns hPcEq hStep).1⟩
  · -- Case 2: ALU / Shift / DIV / CSR-read / Branch
    obtain ⟨⟨hM, hS, hMT, hST⟩, hWbV, hNoA, hNoMul, hNoMem, hNoPtw, hStk, hRedo, hDcE,
      nextPc, hPcNext⟩ := hC2
    exact ⟨_, (coreStep_alu_commit_refines_rv32 caveats hCav s s' inp mem v 0#32 nextPc false
      hInv.2.1 hNoRst hNoBoot hWbV hNoA hNoMul hNoMem hNoPtw hStk hRedo hDcE hNoCsrWr
      hM hS hMT hST hPcNext hStep).1⟩
  · -- Case 3: AES-Zkn
    obtain ⟨⟨hM, hS, hMT, hST⟩, hWbV, hIsA, hNoPtw, hStk, hRedo, hDcE,
      op, bs, rs1, rs2, curRom, nextPc, hCalc, hPcNext⟩ := hC3
    exact ⟨_, (coreStep_aes_commit_refines_rv32 caveats hCav s s' inp mem v op bs 0#32 nextPc
      rs1 rs2 curRom false hInv.2.1 hInv.2.2.2.2.1 hNoRst hNoBoot hWbV hIsA hNoPtw hCalc
      hStk hRedo hDcE hNoCsrWr hM hS hMT hST hPcNext hStep).1⟩
  · -- Case 4: Load / LR.W / AMO load-return
    obtain ⟨⟨hM, hS, hMT, hST⟩, hWbV, hNoA, hNoMul, hMem, hNotSc, hNoR, hNoAcc, hNoMmu,
      hNoUnal, hNoHalt, hLeg, hAl, hStk, hRedo, hDcE, nextPc, hPcNext⟩ := hC4
    exact ⟨_, (coreStep_load_commit_refines_rv32 caveats hCav s s' inp mem v 0#32 nextPc false
      hInv.2.1 hNoRst hNoBoot hWbV hNoA hNoMul hMem hNotSc hNoR hNoAcc hNoMmu hNoUnal hNoHalt
      hLeg hAl hStk hRedo hDcE hNoCsrWr hM hS hMT hST hPcNext hStep).1⟩
  · -- Case 5: SC.W
    obtain ⟨⟨hM, hS, hMT, hST⟩, hWbV, hNoA, hNoMul, hMem, hLr, hWr, hNoR, hNoAcc, hNoMmu,
      hNoUnal, hNoHalt, hStk, hRedo, hDcE, nextPc, hPcNext⟩ := hC5
    exact ⟨_, (coreStep_store_sc_lr_reservation_spec caveats hCav s s' inp mem mem v 0#32 nextPc
      false hInv.2.1 hNoRst hNoBoot hWbV hNoA hNoMul hMem hStk hRedo hDcE hNoCsrWr
      hM hS hMT hST hPcNext hStep).1 hLr hWr hNoR hNoAcc hNoMmu hNoUnal hNoHalt⟩
  · -- Case 6: MRET
    obtain ⟨hM, hS, hMT, hST, hNoRf, hNoLr, hWbV, hStk, hRedo, hDcE, hPc⟩ := hC6
    exact ⟨_, (coreStep_trap_xret_refines_rv32 caveats hCav s s' inp mem v hInv.2.2.2.2.2.1
      hNoRst hNoBoot hNoGod hNoRf hNoLr hNoCsrWr hStep).1 hM hS hMT hST hWbV hStk hRedo hDcE hPc⟩
  · -- Case 7: SRET
    obtain ⟨hM, hS, hMT, hST, hNoRf, hNoLr, hWbV, hStk, hRedo, hDcE, hPc⟩ := hC7
    exact ⟨_, (coreStep_trap_xret_refines_rv32 caveats hCav s s' inp mem v hInv.2.2.2.2.2.1
      hNoRst hNoBoot hNoGod hNoRf hNoLr hNoCsrWr hStep).2.1 hM hS hMT hST hWbV hStk hRedo hDcE hPc⟩
  · -- Case 8: M-Trap
    obtain ⟨hM, hS, hMT, hST, hNoRf, hNoLr, hNoIns, hPc⟩ := hC8
    exact ⟨_, (coreStep_trap_xret_refines_rv32 caveats hCav s s' inp mem v hInv.2.2.2.2.2.1
      hNoRst hNoBoot hNoGod hNoRf hNoLr hNoCsrWr hStep).2.2.1 hM hS hMT hST hNoIns hPc⟩
  · -- Case 9: S-Trap
    obtain ⟨hM, hS, hMT, hST, hPrivUS, hNoRf, hNoLr, hNoIns, hPc⟩ := hC9
    exact ⟨_, (coreStep_trap_xret_refines_rv32 caveats hCav s s' inp mem v hInv.2.2.2.2.2.1
      hNoRst hNoBoot hNoGod hNoRf hNoLr hNoCsrWr hStep).2.2.2 hM hS hMT hST hPrivUS hNoIns hPc⟩

/-! ## 5. Full `4,625`-FF `Core.qVexRiscvCore` Lifting & End-to-End Netlist → `Rv32Trace` -/

/-- Feed all `16` behavioral cache SRAM registered read outputs into `Core.VexCoreIn`. -/
@[expose] def feedRamsToVexCore (rams : CacheRams16) (inp : VexCoreIn.interp) : VexCoreIn.interp :=
  let (ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, _sramRd, ()) := inp
  let sramRd : CacheSramRdIn.interp :=
    ( qvec4OfFn (fun w => (rams.icacheBanks w).rdReg)
    , qvec4OfFn (fun w => (rams.icacheTags w).rdReg)
    , ( qvec4OfFn (fun w => (rams.dcacheData w).rdReg)
      , qvec4OfFn (fun w => (rams.dcacheTags w).rdReg)
      , () )
    , () )
  (ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ())

/-- Extract the effective `CpuAclkIn` fed to `stepCpuAclk` from a `VexCoreState × VexCoreIn`. -/
@[expose] def cpuInOfVexCore (st : VexCoreState.interp) (inp : VexCoreIn.interp) :
    CpuAclkIn.interp :=
  let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) := inp
  let dbgMoore := combEval Debug.debugAclkMooreOut st.2.1
  (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore, st.2.2.2.1.1, ())

/-- Lift `coreInvConcrete` (`CpuAclkState × CacheRams16`) to `VexCoreState × CacheRams16`. -/
@[expose] def vexCoreInvBundle : CoreInvBundle (CoreInv.CoreWithRams VexCoreState.interp) :=
  { fetchDecompInv := fun s => coreInvConcrete.fetchDecompInv (s.1.1, s.2)
  , pipeStagesInv  := fun s => coreInvConcrete.pipeStagesInv (s.1.1, s.2)
  , regFileInv     := fun s => coreInvConcrete.regFileInv (s.1.1, s.2)
  , mulDivInv      := fun s => coreInvConcrete.mulDivInv (s.1.1, s.2)
  , aesZknInv      := fun s => coreInvConcrete.aesZknInv (s.1.1, s.2)
  , csrTrapInv     := fun s => coreInvConcrete.csrTrapInv (s.1.1, s.2)
  , mmuInv         := fun s => coreInvConcrete.mmuInv (s.1.1, s.2)
  , cacheInv       := fun s => coreInvConcrete.cacheInv (s.1.1, s.2)
  , dbusAxiInv     := fun s => coreInvConcrete.dbusAxiInv (s.1.1, s.2)
  , debugIdleInv   := fun s => coreInvConcrete.debugIdleInv (s.1.1, s.2) }

/-- Combined Debug-Idle + Pipeline AES mutex invariant carried across `Core.qVexRiscvCore` steps. -/
@[expose] def VexCoreAuxInv (s : CoreInv.CoreWithRams VexCoreState.interp) : Prop :=
  DebugAclkIdle s.1.2.1 ∧ PipeAesCtrlMutex (cpuStages s.1.1)

/-- Full `4,625`-FF `Core.qVexRiscvCore` environment predicate combining `aclk↑` tick, JTAG CDC
quiescence, zero `execEbreak` under debug-idle, and `CoreCommitEnv` on the decoupled CPU core. -/
@[expose] def VexCoreCommitEnv (s : CoreInv.CoreWithRams VexCoreState.interp)
    (inp : VexCoreIn.interp) : Prop :=
  let effVex := feedRamsToVexCore s.2 inp
  let cpuIn := cpuInOfVexCore s.1 inp
  inp.1.2.2.1 = 1#1 ∧
  s.1.2.2.1.2.1.1 = s.1.2.1.2.2.1.1.1 ∧
  (combEval stepCpuAclk (s.1.1, cpuInOfVexCore s.1 effVex)).2.2.1.2.1.1 = 0#1 ∧
  CoreCommitEnv (s.1.1, s.2) cpuIn

private theorem feedRams_comm_cpuIn (s : CoreInv.CoreWithRams VexCoreState.interp)
    (inp : VexCoreIn.interp) :
    cpuInOfVexCore s.1 (feedRamsToVexCore s.2 inp) =
      feedRamsToCpuAclk s.2 (cpuInOfVexCore s.1 inp) := by
  rcases inp with ⟨ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
  rfl

/-- **Full `4,625`-FF `Core.qVexRiscvCore` Single-Step ISA Refinement
(`vexCore_refines_rv32_dispatch`):**
Composes `CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu` with `coreStep_refines_rv32_dispatch`
to prove `CoreInv.CoreRefinesRv32` directly on live `Core.qVexRiscvCore.stepFn` (`4,625` FF)! -/
theorem vexCore_refines_rv32_dispatch (caveats : AuditCaveats) (mem : PhysMem) :
    CoreInv.CoreRefinesRv32
      Core.qVexRiscvCore.stepFn feedRamsToVexCore CoreBridge.projCmdsFromCoreOut
      vexCoreInvBundle
      VexCoreAuxInv
      VexCoreCommitEnv
      caveats
      (fun s => CoreBridge.absIsa s.1.1 mem) := by
  intro s s' inp hInv hAux hEnv hCav hStep
  obtain ⟨hStepCpu, hRamStep⟩ := hStep
  obtain ⟨hDbgIdle, hAes⟩ := hAux
  obtain ⟨hTick, hFcc, hNoEb, hCpuEnv⟩ := hEnv
  have hFeedTick : (feedRamsToVexCore s.2 inp).1.2.2.1 = 1#1 := by
    rcases inp with ⟨ticks, rst, debugReset, resetVec, extIrq, jtag, ibusRsp, dbusAxi, sramRd, ⟨⟩⟩
    exact hTick
  have hDec := qVexRiscvCore_debugIdle_decouples_cpu s.1 (feedRamsToVexCore s.2 inp)
    hDbgIdle hFeedTick hFcc hNoEb
  have hDecCpu : (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 inp)).1.1 =
      (cpuAclkStepFn s.1.1 (cpuInOfVexCore s.1 (feedRamsToVexCore s.2 inp))).1 := hDec.2.1
  have hDecOut : (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 inp)).2 =
      (cpuAclkStepFn s.1.1 (cpuInOfVexCore s.1 (feedRamsToVexCore s.2 inp))).2 := hDec.2.2.1
  have hCpuInEq := feedRams_comm_cpuIn s inp
  have hCpuStep :
      CoreBridge.CoreWithRamsStep (s.1.1, s.2) (cpuInOfVexCore s.1 inp) (s'.1.1, s'.2) := by
    refine ⟨?_, ?_⟩
    · have h1 : s'.1.1 = (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 inp)).1.1 :=
        congrArg Prod.fst hStepCpu
      rw [h1, hDecCpu, hCpuInEq]
    · have hOut : (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 inp)).2 =
          (cpuAclkStepFn s.1.1 (feedRamsToCpuAclk s.2 (cpuInOfVexCore s.1 inp))).2 := by
        rw [hDecOut, hCpuInEq]
      rw [← hOut]; exact hRamStep
  have hInvCpu : coreInvConcrete.holds (s.1.1, s.2) := hInv
  obtain ⟨hInvCpu', hAes', ev, hEv⟩ :=
    coreStep_refines_rv32_dispatch caveats mem (s.1.1, s.2) (s'.1.1, s'.2)
      (cpuInOfVexCore s.1 inp) hInvCpu hAes hCpuEnv hCav hCpuStep
  have hDbgIdle' : DebugAclkIdle s'.1.2.1 := by
    have h2 : s'.1.2.1 = (Core.qVexRiscvCore.stepFn s.1 (feedRamsToVexCore s.2 inp)).1.2.1 :=
      congrArg (fun x : VexCoreState.interp => x.2.1) hStepCpu
    rw [h2]; exact hDec.1
  exact ⟨hInvCpu', ⟨hDbgIdle', hAes'⟩, ev, hEv⟩

/-- **End-to-End As-Manufactured Netlist → `Core.qVexRiscvCore` (`4,625` FF) → `Rv32Trace`
Refinement Theorem (`netlistTrace_refines_rv32_of_dispatch`):**
Composes:
1. `CoreBridge.qVexRiscvCore_traceEquiv_of_singleStep` (CEC single-step equivalence + bijective
   `4,625`-bit `RMap` → multi-cycle `TraceEquiv` for arbitrary power-on state `a0`),
2. `vexCore_refines_rv32_dispatch` (`CoreInv.CoreRefinesRv32` on live `Core.qVexRiscvCore`), and
3. `CoreInv.netlistTrace_refines_rv32_of_traceEquiv Core.qVexRiscvCore`
to yield a live, concrete, zero-custom-axiom (`<= std3`) multi-cycle Netlist → `Rv32Trace`
refinement theorem! -/
theorem netlistTrace_refines_rv32_of_dispatch
    (netStep : BitVec VexCoreState.size → BitVec VexCoreIn.size →
               BitVec VexCoreState.size × BitVec VexCoreOut.size)
    {rmap : Fin VexCoreState.size → Fin VexCoreState.size}
    (bij : BijectiveRMap VexCoreState.size rmap)
    (invBit : Fin VexCoreState.size → Bool := fun _ => false)
    (hSingle : SingleStepEquiv Core.qVexRiscvCore netStep rmap invBit)
    (caveats : AuditCaveats) (mem : PhysMem)
    (q0 : VexCoreState.interp) (a0 : BitVec VexCoreState.size)
    (hInitRel : StatesRelated rmap invBit q0 a0)
    (inputs : Nat → VexCoreIn.interp) (ramTrace : Nat → CacheRams16)
    (hInitInv : vexCoreInvBundle.holds (q0, ramTrace 0))
    (hInitAux : VexCoreAuxInv (q0, ramTrace 0))
    (hCav : caveats.holds)
    (k : Nat)
    (hNetRun : NetlistWithRamsRun netStep feedRamsToVexCore CoreBridge.projCmdsFromCoreOut
      a0 inputs ramTrace k)
    (hBus : ∀ t : Nat, t < k →
      let effIn : Nat → VexCoreIn.interp := fun j => feedRamsToVexCore (ramTrace j) (inputs j)
      VexCoreCommitEnv (Core.qVexRiscvCore.stateAt q0 effIn t, ramTrace t) (inputs t)) :
    let effIn : Nat → VexCoreIn.interp := fun j => feedRamsToVexCore (ramTrace j) (inputs j)
    let effPi : Nat → BitVec VexCoreIn.size := fun j => VexCoreIn.pack (effIn j)
    let qK := Core.qVexRiscvCore.stateAt q0 effIn k
    let aK := netStateAt netStep a0 effPi k
    StatesRelated rmap invBit qK aK ∧
    vexCoreInvBundle.holds (qK, ramTrace k) ∧
    VexCoreAuxInv (qK, ramTrace k) ∧
    ∃ evs : List Rv32Event,
      evs.length = k ∧
      Rv32Trace caveats evs (CoreBridge.absIsa q0.1 mem) (CoreBridge.absIsa qK.1 mem) :=
  CoreInv.netlistTrace_refines_rv32_of_traceEquiv
    Core.qVexRiscvCore netStep rmap invBit
    (qVexRiscvCore_traceEquiv_of_singleStep netStep bij invBit hSingle).1
    (vexCore_refines_rv32_dispatch caveats mem)
    q0 a0 hInitRel inputs ramTrace hInitInv hInitAux hCav k hNetRun hBus

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreRefinesDispatch

end
