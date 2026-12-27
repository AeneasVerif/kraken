/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngineBase
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Parametric 4-Core Control-Flow & Device `CoreIoExec` Engine (`Ed25519_4Bio.StepEngine`)

Control-flow (`jal`, `jalr`, branches), event wait (`evWait`), clock read (`readClk`), halt trap,
and park self-loop wrappers built on `Ed25519_4Bio.StepEngineBase`. Imported privately so ZERO
`Kraken` types leak into exported theorem signatures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne
   fifoReg regToFifoId? bv32_even_and_not1 imemAgreeOutside imemAgreeOutside_writeWord)
open Kraken.RISCV

@[expose] public section

/-! ## 4. Single-Instruction `CoreIoExec` Wrappers (Control Flow, `evWait`, `readClk`, `halt`, Park)
-/

def checkJal4At (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc < coreTextBytes cid &&
  (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rd &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .JAL rd' (.int64 ofs') => rd' == rd && ofs' == ofs
      | _ => false
  | none => false

def checkJalr4At (cid : CoreId) (pc : Nat) (rs1 : Reg) : Bool :=
  pc % 2 == 0 && pc < coreTextBytes cid &&
  (pc + 2 < coreTextBytes cid || (coreHwAt cid (pc / 2)).extractLsb' 0 2 != 3#2) &&
  isSReg rs1 &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d &&
      match d.instr.op with
      | .JALR .x0 r1 (.int64 ofs') => r1 == rs1 && ofs' == 0
      | _ => false
  | none => false

/-- Check branch at `pc`: `kind`: `0 = BEQ`, `1 = BNE`, `2 = BLT`, `3 = BGE`. -/
def checkBranch4At (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < coreTextBytes cid && isSReg rs1 && isSReg rs2 &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match kind, d.instr.op with
      | 0, .BEQ r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 1, .BNE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | 2, .BLT r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _ + 3, .BGE r1 r2 (.int64 o) => r1 == rs1 && r2 == rs2 && o == ofs
      | _, _ => false
  | none => false

def checkEvWait4At (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < coreTextBytes cid && isWritableSReg rd &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD r .x0 s => r == rd && s == .x30
      | .ADDI r s (.int64 imm) => r == rd && s == .x30 && imm == 0
      | _ => false
  | none => false

def checkReadClk4At (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) : Bool :=
  pc % 2 == 0 && pc + 2 < coreTextBytes cid && isWritableSReg rd &&
  match coreDecodeAt cid pc with
  | some d => bioWellFormedInstr d && noGpioDecoded d && (d.size == sz) &&
      match d.instr.op with
      | .ADD r .x0 s => r == rd && s == .x31
      | _ => false
  | none => false

def checkHalt4At (cid : CoreId) (pc : Nat) : Bool :=
  pc % 2 == 0 && pc < coreTextBytes cid &&
  (coreHwAt cid (pc / 2) == 0#16)

end

private theorem int64_add_setWidth32 (a : BitVec 32) (ofs : Int64) :
    (Int64.ofBitVec (a.zeroExtend 64) + ofs).toBitVec.setWidth 32 =
      a + ofs.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.zeroExtend]
  have ha := a.isLt
  have ho := ofs.toBitVec.isLt
  omega

private theorem stepCoreCleanOp_jal4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd : Reg) (ofs : Int64) (sz : Nat) (hrd : isSReg rd = true) :
    let pc32 := c.pc &&& ~~~1#32
    let link := (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
    let tgt := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid c sh env (.JAL rd (.int64 ofs)) sz =
      ({ setSReg c rd link with pc := tgt }, sh, .stepped) := by
  have hcw := sreg_no_wb hrd sh env
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL rd (.int64 ofs)) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, setSReg,
      int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · have hrdW : isWritableSReg rd = true := by
      unfold isWritableSReg
      simp [bne, reg_beq_false4 h0, hrd]
    have hdw := sreg_applyDeviceWrite hrdW c sh
    simp only [reg_beq_false4 h0, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ h0 _, hcw, hdw, int64_setWidth32_zeroExtend, int64_add_setWidth32,
      bv32_mask_not1_idem]

private theorem stepCoreCleanOp_jalr4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rs1 : Reg) (sz : Nat) (h1 : isSReg rs1 = true) :
    stepCoreCleanOp cid c sh env (.JALR .x0 rs1 (.int64 0)) sz =
      ({ c with pc := getSReg c rs1 &&& ~~~1#32 }, sh, .stepped) := by
  have hm := sreg_no_fifo h1
  have he := sreg_no_event h1
  have hrb : checkArchReadBlock c sh (.JALR .x0 rs1 (.int64 0)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd
    dsimp only [opSrcRegs]
    simp only [hm, he]
    rfl
  have ham : archFifoRdMask (.JALR .x0 rs1 (.int64 0)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have hg1 := archEvalRegs_get_sreg_1 cid c sh env (op := .JALR .x0 rs1 (.int64 0)) rfl h1
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
    ConstExpr.interp!, Config.bits, Xlen.bits, isFenceOp]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, hg1,
    int64_setWidth32_zeroExtend, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    BitVec.add_zero, bv32_mask_not1_idem]

private def branchOpOfKind (kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) : Operation :=
  match kind with
  | 0 => .BEQ rs1 rs2 (.int64 ofs)
  | 1 => .BNE rs1 rs2 (.int64 ofs)
  | 2 => .BLT rs1 rs2 (.int64 ofs)
  | _ + 3 => .BGE rs1 rs2 (.int64 ofs)

private theorem stepCoreCleanOp_branch4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (kind : Nat) (rs1 rs2 : Reg) (ofs : Int64) (sz : Nat) (op : Operation)
    (h1 : isSReg rs1 = true) (h2 : isSReg rs2 = true)
    (hop : op = branchOpOfKind kind rs1 rs2 ofs) :
    let pc32 := c.pc &&& ~~~1#32
    let taken : Bool := match kind with
      | 0 => getSReg c rs1 == getSReg c rs2
      | 1 => getSReg c rs1 != getSReg c rs2
      | 2 => (getSReg c rs1).slt (getSReg c rs2)
      | _ + 3 => !((getSReg c rs1).slt (getSReg c rs2))
    let tgt := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    let fall := (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid c sh env op sz = ({ c with pc := if taken then tgt else fall }, sh,
      .stepped) := by
  have hm1 := sreg_no_fifo h1
  have hm2 := sreg_no_fifo h2
  have he1 := sreg_no_event h1
  have he2 := sreg_no_event h2
  have hFinish : ∀ (op' : Operation) (hs : opSrcRegs op' = (some rs1, some rs2)),
      checkArchReadBlock c sh op' = none ∧ archFifoRdMask op' = 0#4 ∧
      (archEvalRegs cid c sh env op').get rs1 = getSReg c rs1 ∧
      (archEvalRegs cid c sh env op').get rs2 = getSReg c rs2 := fun op' hs =>
    ⟨by unfold checkArchReadBlock archFifoRdMask archEventRd; rw [hs]; simp only [hm1, hm2, he1,
      he2]; rfl,
     by unfold archFifoRdMask; rw [hs]; dsimp only; rw [hm1, hm2]; rfl,
     archEvalRegs_get_sreg_2 cid c sh env hs h1 h2⟩
  rcases kind with _ | _ | _ | k
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BEQ rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c rs1 == getSReg c rs2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map_none,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BNE rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp, bne]
    simp only [hg1, hg2]
    cases (getSReg c rs1 == getSReg c rs2) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        Option.map_none, int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BLT rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c rs1).slt (getSReg c rs2) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects, Option.map_none,
        int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]
  · subst hop
    obtain ⟨hrb, ham, hg1, hg2⟩ := hFinish (.BGE rs1 rs2 (.int64 ofs)) rfl
    unfold stepCoreCleanOp branchOpOfKind
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
    unfold execBioDatapathOp
    dsimp only [Operation.interp, evalBioEffects, opArchRd, bioDestReg, ConstExpr.interp!,
      ConstExpr.evalBranchTarget, Config.bits, Xlen.bits, isFenceOp]
    simp only [hg1, hg2]
    cases (getSReg c rs1).slt (getSReg c rs2) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        Option.map_none, int64_setWidth32_zeroExtend, int64_add_setWidth32, bv32_mask_not1_idem]

private theorem op_add_x0_of_eq {op : Operation} {rd r2 : Reg}
    (h : (match op with | .ADD r .x0 s => r == rd && s == r2 | _ => false) = true) :
    op = .ADD rd .x0 r2 := by
  cases op <;> try cases h
  rename_i r s1 s2
  cases s1 <;> try cases h
  simp only [Bool.and_eq_true] at h
  rw [reg_beq_eq4 h.1, reg_beq_eq4 h.2]

public section

theorem coreIoExec_jal4_tgt (cid : CoreId) (pc : Nat) (rd : Reg) (ofs : Int64) (sz : Nat)
    (link tgt : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkJal4At cid pc rd ofs sz = true)
    (hlink : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { setSReg c0 rd link with pc := tgt } ∧ im = im0) := by
  unfold checkJal4At at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq := reg_beq_eq4 hopm.1
        subst hrdEq
        have hofsEq : ofs' = ofs := hopm.2
        subst hofsEq
        have htb := coreTextBytes_lt_0x1000 cid
        refine CoreIoExec.single ?_
        rintro c im sh ⟨hce, hime⟩ him
        rw [hime] at him
        rw [hce]
        have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
        have hpcE : c0.pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
          hpc ▸ bv32_even_and_not1 heven (by omega)
        have hsz24 := bioDecode_size_2_or_4 hd
        rw [hsz] at hsz24
        have hlinkE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = link := by
          rw [hpc, pc_next_even cid heven hsz24 hlt, hlink]
        have hst : ∀ env : BioCoreEnv,
            stepCore cid c0 sh env = ({ setSReg c0 rd' link with pc := tgt }, sh, .stepped) := by
          intro env
          rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hop, hsz,
            stepCoreCleanOp_jal4 cid c0 sh env rd' ofs' sz hrd, hlinkE, hpcE, htgt]
        have hpcLt : c0.pc.toNat < coreTextBytes cid := by
          rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
        refine ⟨hpc, hnt, hnp, hime ▸ hload, hpcLt,
          noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          noGpioAccess_of_decoded hnt hnp hdecReal hng,
          fun env => ⟨_, im0, ?_, rfl, rfl⟩⟩
        rw [hst env, ← him, vec4_set_get_same]
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem coreIoExec_jalr4 (cid : CoreId) (pc : Nat) (rs1 : Reg) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkJalr4At cid pc rs1 = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := getSReg c0 rs1 &&& ~~~1#32 } ∧ im = im0) := by
  unfold checkJalr4At at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, h1⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨⟨hwf, hng⟩, hopm⟩
    cases hop : d.instr.op with
    | JALR rd r1 ce =>
      rw [hop] at hopm
      cases rd <;> try cases hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hr1 := reg_beq_eq4 hopm.1
        subst hr1
        have ho0 : ofs' = 0 := hopm.2
        subst ho0
        refine CoreIoExec.single ?_
        rintro c im sh ⟨hce, hime⟩ him
        rw [hime] at him
        rw [hce]
        have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
        have hst : ∀ env : BioCoreEnv,
            stepCore cid c0 sh env =
              ({ c0 with pc := getSReg c0 r1 &&& ~~~1#32 }, sh, .stepped) := fun env => by
          rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hop,
            stepCoreCleanOp_jalr4 cid c0 sh env r1 d.size h1]
        have hpcLt : c0.pc.toNat < coreTextBytes cid := by
          have htb := coreTextBytes_lt_0x1000 cid
          rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
        refine ⟨hpc, hnt, hnp, hime ▸ hload, hpcLt,
          noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          noGpioAccess_of_decoded hnt hnp hdecReal hng,
          fun env => ⟨_, im0, ?_, rfl, rfl⟩⟩
        rw [hst env, ← him, vec4_set_get_same]
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem coreIoExec_branch4_tgt (cid : CoreId) (pc kind : Nat) (rs1 rs2 : Reg) (ofs : Int64)
    (sz : Nat) (tgt fall : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkBranch4At cid pc kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pc + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = fall)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    let taken : Bool := match kind with
      | 0 => getSReg c0 rs1 == getSReg c0 rs2
      | 1 => getSReg c0 rs1 != getSReg c0 rs2
      | 2 => (getSReg c0 rs1).slt (getSReg c0 rs2)
      | _ + 3 => !((getSReg c0 rs1).slt (getSReg c0 rs2))
    CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with pc := if taken then tgt else fall } ∧ im = im0) := by
  unfold checkBranch4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h1⟩, h2⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    have hsz24 := bioDecode_size_2_or_4 hd
    rw [hsz] at hsz24
    have htb := coreTextBytes_lt_0x1000 cid
    have hpcE : c0.pc &&& ~~~1#32 = BitVec.ofNat 32 pc :=
      hpc ▸ bv32_even_and_not1 heven (by omega)
    have hfallE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = fall := by
      rw [hpc, pc_next_even cid heven hsz24 (by omega), hfall]
    have hgo : d.instr.op = branchOpOfKind kind rs1 rs2 ofs →
        CoreIoExec cid [(BitVec.ofNat 32 pc, .pure)]
          (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = { c0 with pc := if (match kind with
            | 0 => getSReg c0 rs1 == getSReg c0 rs2
            | 1 => getSReg c0 rs1 != getSReg c0 rs2
            | 2 => (getSReg c0 rs1).slt (getSReg c0 rs2)
            | _ + 3 => !((getSReg c0 rs1).slt (getSReg c0 rs2))) then tgt else fall } ∧
            im = im0) := by
      intro hop
      refine CoreIoExec.single ?_
      rintro c im sh ⟨hce, hime⟩ him
      rw [hime] at him
      rw [hce]
      have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
        rw [hpc, bioDecode_core cid (him ▸ hload) heven (by omega) (.inl hlt), hd]
      have hst : ∀ env : BioCoreEnv,
          stepCore cid c0 sh env =
            ({ c0 with pc := if (match kind with
              | 0 => getSReg c0 rs1 == getSReg c0 rs2
              | 1 => getSReg c0 rs1 != getSReg c0 rs2
              | 2 => (getSReg c0 rs1).slt (getSReg c0 rs2)
              | _ + 3 => !((getSReg c0 rs1).slt (getSReg c0 rs2))) then tgt else fall },
             sh, .stepped) := fun env => by
        rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hsz,
          stepCoreCleanOp_branch4 cid c0 sh env kind rs1 rs2 ofs sz d.instr.op h1 h2 hop,
          hfallE, hpcE, htgt]
        rcases kind with _ | _ | _ | k <;> rfl
      have hpcLt : c0.pc.toNat < coreTextBytes cid := by
        have htb := coreTextBytes_lt_0x1000 cid
        rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨hpc, hnt, hnp, hime ▸ hload, hpcLt,
        noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
          (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
        noGpioAccess_of_decoded hnt hnp hdecReal hng,
        fun env => ⟨_, im0, ?_, rfl, rfl⟩⟩
      rw [hst env, ← him, vec4_set_get_same]
    rcases kind with _ | _ | _ | k
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop
    · cases hop : d.instr.op <;> rw [hop] at hopm <;> try cases hopm
      rename_i ce
      cases ce <;> try cases hopm
      simp only [Bool.and_eq_true, beq_iff_eq] at hopm
      rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2] at hop
      exact hgo hop

/-- Event wait (`mv rd, x30`) yielding `CoreIoExec cid [(pc, .evWait c0.eventMask)]` with
postcondition quantifying over ANY returned `aggVal : BitVec 32` written to `rd`! -/
theorem coreIoExec_evWait4 (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) (nextPc : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkEvWait4At cid pc rd sz = true)
    (hnext : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = nextPc)
    (hmask : c0.eventMask ≠ 0#32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .evWait c0.eventMask)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ aggVal : BitVec 32, c = { setSReg c0 rd aggVal with pc := nextPc }) ∧
        im = im0) := by
  unfold checkEvWait4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    have hsz24 := bioDecode_size_2_or_4 hd
    rw [hsz] at hsz24
    have hopEv : d.instr.op = .ADD rd .x0 .x30 ∨ d.instr.op = .ADDI rd .x30 (.int64 0) := by
      cases hop : d.instr.op with
      | ADD r1 r2 r3 =>
        rw [hop] at hopm
        cases r2 <;> try cases hopm
        simp only [Bool.and_eq_true] at hopm
        left; rw [reg_beq_eq4 hopm.1, reg_beq_eq4 hopm.2]
      | ADDI r1 r2 ce =>
        rw [hop] at hopm
        cases ce <;> try cases hopm
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        right; rw [reg_beq_eq4 hopm.1.1, reg_beq_eq4 hopm.1.2, hopm.2]
      | _ => rw [hop] at hopm; cases hopm
    refine CoreIoExec.single ?_
    rintro c im sh ⟨hce, hime⟩ him
    rw [hime] at him
    rw [hce]
    have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_core cid (him ▸ hload) heven (by omega) (.inl hlt), hd]
    have hnextE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = nextPc := by
      rw [hpc, pc_next_even cid heven hsz24 (by omega), hnext]
    have hrd0 := wsreg_ne_x0 hrd
    have hrdne := wsreg_beq_x0_false hrd
    have hcw := sreg_no_wb (wsreg_isSReg hrd) sh
    have hdw := sreg_applyDeviceWrite hrd c0 sh
    have hst : ∀ env : BioCoreEnv,
        stepCore cid c0 sh env =
          if (c0.eventMask &&& sh.aggregatedEvents) == 0#32 then
            (c0, sh, .blocked .event)
          else
            ({ setSReg c0 rd sh.aggregatedEvents with pc := nextPc }, sh, .stepped) := by
      intro env
      rcases hopEv with hadd | haddi
      · rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hadd, hsz]
        unfold stepCoreCleanOp
        have hrb : checkArchReadBlock c0 sh (.ADD rd .x0 .x30) =
            if (c0.eventMask &&& sh.aggregatedEvents) == 0#32 then some .event else none := by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
          simp [bne_iff_ne, hmask, show (Reg.x30 == Reg.x30) = true from rfl]
        rw [hrb]
        cases hcond : ((c0.eventMask &&& sh.aggregatedEvents) == 0#32) with
        | true => simp only [↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ham : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := by
            unfold archFifoRdMask; dsimp only [opSrcRegs]; rfl
          rw [ham, show popMaskedFifos sh 0#4 = sh from rfl]
          unfold execBioDatapathOp
          dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
            isFenceOp]
          have hg0 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x30)).get .x0 = 0#32 := by
            dsimp only [archEvalRegs, opSrcRegs]
            simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x30 ≥ 16 by decide,
              ↓reduceIte]
            rw [RegFile.get_set_of_ne _ (by decide)]; rfl
          have hg30 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x30)).get .x30 =
              sh.aggregatedEvents := by
            dsimp only [archEvalRegs, opSrcRegs]
            simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x30 ≥ 16 by decide,
              ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; rfl
          simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
            RegFile.get_set_same _ hrd0 _, hg0, hg30, int64_setWidth32_zeroExtend,
            bv32_mask_not1_idem, BitVec.zero_add, hcw env, hdw]
          rw [hnextE]
      · rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, haddi, hsz]
        unfold stepCoreCleanOp
        have hrb : checkArchReadBlock c0 sh (.ADDI rd .x30 (.int64 0)) =
            if (c0.eventMask &&& sh.aggregatedEvents) == 0#32 then some .event else none := by
          unfold checkArchReadBlock archFifoRdMask archEventRd
          dsimp only [opSrcRegs, fifoMaskOfReg, firstEmptyFifo]
          simp [bne_iff_ne, hmask, show (Reg.x30 == Reg.x30) = true from rfl]
        rw [hrb]
        cases hcond : ((c0.eventMask &&& sh.aggregatedEvents) == 0#32) with
        | true => simp only [↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ham : archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 := by
            unfold archFifoRdMask; dsimp only [opSrcRegs]; rfl
          rw [ham, show popMaskedFifos sh 0#4 = sh from rfl]
          unfold execBioDatapathOp
          dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg, evalBioEffects,
            opArchRd, bioDestReg, isFenceOp]
          have hg30 : (archEvalRegs cid c0 sh env (.ADDI rd .x30 (.int64 0))).get .x30 =
              sh.aggregatedEvents := by
            dsimp only [archEvalRegs, opSrcRegs]
            simp only [show Reg.toNat .x30 ≥ 16 by decide, ↓reduceIte]
            rw [RegFile.get_set_same _ (by decide)]; rfl
          simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
            RegFile.get_set_same _ hrd0 _, hg30, int64_setWidth32_zeroExtend,
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
            bv32_mask_not1_idem, hcw env, hdw]
          rw [hnextE]
    have hpcLt : c0.pc.toNat < coreTextBytes cid := by
      have htb := coreTextBytes_lt_0x1000 cid
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨hpc, hnt, hnp, hime ▸ hload, hpcLt,
      noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
        (by rw [hst]; cases (c0.eventMask &&& sh.aggregatedEvents == 0#32) <;> (intro h; cases h))
        (by rw [hst]; cases (c0.eventMask &&& sh.aggregatedEvents == 0#32) <;> (intro h; cases h)),
      noGpioAccess_of_decoded hnt hnp hdecReal hng,
      fun hz env => by rw [hst env, beq_iff_eq.mpr hz]; rfl,
      fun hnz env => ⟨_, by rw [hst env, beq_false_of_ne hnz]; rfl,
        ⟨sh.aggregatedEvents, rfl⟩, him⟩⟩

/-- Clock read (`mv rd, x31`) yielding `CoreIoExec cid [(pc, .readClk)]` with postcondition
quantifying over ANY `clkVal : BitVec 32` written to `rd`. -/
theorem coreIoExec_readClk4 (cid : CoreId) (pc : Nat) (rd : Reg) (sz : Nat) (nextPc : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkReadClk4At cid pc rd sz = true)
    (hnext : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = nextPc)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .readClk)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ clkVal : BitVec 32, c = { setSReg c0 rd clkVal with pc := nextPc }) ∧
        im = im0) := by
  unfold checkReadClk4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨heven, hlt⟩, hrd⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    have hsz24 := bioDecode_size_2_or_4 hd
    rw [hsz] at hsz24
    have hadd : d.instr.op = .ADD rd .x0 .x31 := op_add_x0_of_eq hopm
    refine CoreIoExec.single ?_
    rintro c im sh ⟨hce, hime⟩ him
    rw [hime] at him
    rw [hce]
    have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
      rw [hpc, bioDecode_core cid (him ▸ hload) heven (by omega) (.inl hlt), hd]
    have hnextE : ((c0.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = nextPc := by
      rw [hpc, pc_next_even cid heven hsz24 (by omega), hnext]
    have hrd0 := wsreg_ne_x0 hrd
    have hrdne := wsreg_beq_x0_false hrd
    have hcw := sreg_no_wb (wsreg_isSReg hrd) sh
    have hdw := sreg_applyDeviceWrite hrd c0 sh
    have hst : ∀ env : BioCoreEnv,
        stepCore cid c0 sh env =
          ({ setSReg c0 rd (readBioReg cid c0 sh env .x31) with pc := nextPc }, sh, .stepped) := by
      intro env
      rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hadd, hsz]
      unfold stepCoreCleanOp
      have hrb : checkArchReadBlock c0 sh (.ADD rd .x0 .x31) = none := by
        unfold checkArchReadBlock archFifoRdMask archEventRd
        dsimp only [opSrcRegs]
        rfl
      have ham : archFifoRdMask (.ADD rd .x0 .x31) = 0#4 := by
        unfold archFifoRdMask
        dsimp only [opSrcRegs]
        rfl
      rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl]
      unfold execBioDatapathOp
      dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg,
        isFenceOp]
      have hg0 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x31)).get .x0 = 0#32 := by
        dsimp only [archEvalRegs, opSrcRegs]
        simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide,
          ↓reduceIte]
        rw [RegFile.get_set_of_ne _ (by decide)]
        rfl
      have hg31 : (archEvalRegs cid c0 sh env (.ADD rd .x0 .x31)).get .x31 =
          readBioReg cid c0 sh env .x31 := by
        dsimp only [archEvalRegs, opSrcRegs]
        simp only [show ¬(Reg.toNat .x0 ≥ 16) by decide, show Reg.toNat .x31 ≥ 16 by decide,
          ↓reduceIte]
        rw [RegFile.get_set_same _ (by decide)]
      simp only [hrdne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        RegFile.get_set_same _ hrd0 _, hg0, hg31, int64_setWidth32_zeroExtend,
        bv32_mask_not1_idem, BitVec.zero_add, hcw env, hdw]
      rw [hnextE]
    have hpcLt : c0.pc.toNat < coreTextBytes cid := by
      have htb := coreTextBytes_lt_0x1000 cid
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨hpc, hnt, hnp, hime ▸ hload, hpcLt,
      noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
        (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
      noGpioAccess_of_decoded hnt hnp hdecReal hng,
      fun env => ⟨_, hst env, ⟨readBioReg cid c0 sh env .x31, rfl⟩, him⟩⟩

/-- Weakening a single `fifoPush fid v` step into `fifoPushAny fid` (used for C0's cycle count). -/
theorem coreIoExec_fifoPush_to_any {cid : CoreId} {pc : BitVec 32} {fid : FifoId} {v : BitVec 32}
    {P Q : BioCoreState → Imem → Prop}
    (h : CoreIoExec cid [(pc, .fifoPush fid v)] P Q) :
    CoreIoExec cid [(pc, .fifoPushAny fid)] P Q := by
  cases h with
  | step hs hrest =>
    cases hrest with
    | nil hMQ =>
      exact CoreIoExec.single fun c im sh hp him =>
        let ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, hio⟩ := hs c im sh hp him
        ⟨hpc, hnt, hnp, hld, hlt, hnq, hng, hio.1, fun hw env =>
          let ⟨c', hst, hm⟩ := hio.2 hw env
          ⟨c', v, hst, hMQ c' _ hm⟩⟩

/-- Intentional `0x0000` BIO halt trap (`CoreIoExec cid [(pc, .halt)]`). -/
theorem coreIoExec_halt4 (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkHalt4At cid pc = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreIoExec cid [(BitVec.ofNat 32 pc, .halt)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { c0 with trapped := true } ∧ im = im0) := by
  unfold checkHalt4At at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨heven, hlt⟩, hhw0⟩
  refine CoreIoExec.single ?_
  rintro c im sh ⟨hce, hime⟩ him
  rw [hime] at him
  rw [hce]
  have hlo : bioFetchHalf cid sh (c0.pc &&& ~~~1#32) = 0#16 := by
    rw [hpc, bioFetchHalf_core cid (him ▸ hload) heven hlt, hhw0]
  have hdecNone : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = none := by
    rw [hlo]
    rfl
  have hst : ∀ env : BioCoreEnv,
      stepCore cid c0 sh env = ({ c0 with trapped := true }, sh, .trapped) := fun env => by
    unfold stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
  have hpcLt : c0.pc.toNat < coreTextBytes cid := by
    have htb := coreTextBytes_lt_0x1000 cid
    rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt
  refine ⟨hpc, hnt, hnp, hime ▸ hload, hpcLt,
    noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
      (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h), ?_,
    fun env => ⟨hst env, rfl, him⟩⟩
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]

/-- Self-loop park instruction (`j .Lc{1,2,3}_done`: `JAL x0, 0`) satisfies `CoreEndState`. -/
theorem coreEndState_selfLoop (cid : CoreId) (hne0 : cid ≠ 0) (pc : Nat) (sz : Nat)
    (c0 : BioCoreState) (im0 : Imem)
    (hchk : checkJal4At cid pc .x0 0 sz = true)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) :
    CoreEndState cid c0 im0 := by
  unfold CoreEndState
  simp only [hne0, ↓reduceIte]
  refine ⟨hnt, fun sh him => ?_⟩
  unfold checkJal4At at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heven, hlt⟩, h16⟩, _⟩, hmatch⟩
  cases hd : coreDecodeAt cid pc with
  | none => rw [hd] at hmatch; cases hmatch
  | some d =>
    rw [hd] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨⟨hwf, hng⟩, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | JAL rd' ce =>
      rw [hop] at hopm
      cases ce with
      | int64 ofs' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hopm
        have hrdEq := reg_beq_eq4 hopm.1
        subst hrdEq
        have hofsEq : ofs' = 0 := hopm.2
        subst hofsEq
        have htb := coreTextBytes_lt_0x1000 cid
        have hdecReal : bioDecode (bioFetchHalf cid sh (c0.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c0.pc &&& ~~~1#32)) = some d := by
          rw [hpc, bioDecode_core cid (him ▸ hload) heven hlt h16, hd]
        have hpcE : c0.pc &&& ~~~1#32 = c0.pc := hpc ▸ bv32_even_and_not1 heven (by omega)
        have hst : ∀ env : BioCoreEnv, stepCore cid c0 sh env = (c0, sh, .stepped) := fun env => by
          rw [stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hdecReal hwf, hop, hsz,
            stepCoreCleanOp_jal4 cid c0 sh env .x0 0 sz (by decide)]
          simp only [setSReg, hpcE, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]
        exact ⟨noQuantumAccess_of_stepCore_nonQuantum cid c0 sh 0#30
            (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h),
          noGpioAccess_of_decoded hnt hnp hdecReal hng, hst⟩
      | _ => cases hopm
    | _ => rw [hop] at hopm; cases hopm

theorem readWord_writeWord_ite (im : Imem) (i j : BitVec 10) (v : BitVec 32) :
    (im.writeWord i v).readWord j = if j == i then v else im.readWord j := by
  by_cases h : j = i
  · subst h; simp [WordMem.readWord, WordMem.writeWord]
  · simp [beq_false_of_ne h, WordMem.readWord, WordMem.writeWord, List.lookup]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
