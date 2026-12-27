/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.PicoPrecond
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 3. Per-Step Prefix Safety (`Batch4LaneFrame`, `Imem`, `sp`) & `qPicoRv32` Lift (ALL 12) -/

/-- Helper: any non-store, non-FIFO-pop, non-`evWait`, well-formed instruction writing at most a
general-purpose register `rd < 16` with `rd ≠ x2` preserves `sh` identically, keeps
`pendingWb = none`, and preserves `sp (x2)`! -/
private def checkNoShNoSp (d : DecodedBioInstr) : Bool :=
  bioWellFormedInstr d &&
  decide (archFifoRdMask d.instr.op = 0#4) &&
  decide (archEventRd d.instr.op = false) &&
  (match d.instr.op with
   | .SB _ _ | .SH _ _ | .SW _ _ => false
   | _ => true) &&
  (match opArchRd d.instr.op with
   | none => true
   | some rd => decide (rd.toNat < 16) && decide (rd ≠ .x2))

/-- Direct `execBioDatapathOp` shared-state preservation for non-store operations used in
`k41BioHaltFullPcs p`: every `LUI`, `ADDI`, `ANDI`, `SRLI`, `AUIPC`, `JAL`, `JALR`, `BEQ`,
`LW`, and `ADD rd x0 x31` leaves `sh` 100% unchanged! -/
theorem execBioDatapathOp_noSh {cid : CoreId} {sh : BioSharedState}
    {evalRegs : RegFile 32} {pc32 : BitVec 32} {op : Operation} {sz : Nat} {rd? : Option Reg}
    {nextPc : BitVec 32} {wbVal? : Option (BitVec 32)} {sh' : BioSharedState}
    (hns : match op with
      | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
      | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .LW _ _ | .ADD _ _ _ => True
      | _ => False)
    (hex : execBioDatapathOp cid sh evalRegs pc32 op sz rd? = some (nextPc, wbVal?, sh')) :
    sh' = sh := by
  have hfb : ∀ (p : Std.Rco Int64) (npc : BitVec 32),
      execMisalignedFallback cid sh evalRegs p npc op = some (nextPc, wbVal?, sh') →
      sh' = sh := fun p npc h => by
    unfold execMisalignedFallback at h
    cases op with
    | LW _ _ =>
      cases h
      rfl
    | LUI _ _ | AUIPC _ _ | ADDI _ _ _ | ANDI _ _ _ | SRLI _ _ _
    | JAL _ _ | JALR _ _ _ | BEQ _ _ _ | ADD _ _ _ => cases h
    | _ => cases hns
  unfold execBioDatapathOp at hex
  cases op with
  | LUI _ _ | AUIPC _ _ | ADDI _ _ _ | ANDI _ _ _ | JAL _ _ | JALR _ _ _ | ADD _ _ _ =>
    dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
      evalBioEffects] at hex
    cases hex
    rfl
  | SRLI _ _ _ =>
    dsimp only [Operation.interp] at hex
    cases hev : evalBioEffects cid sh _ with
    | none =>
      rw [hev] at hex
      exact hfb _ _ hex
    | some p' =>
      rw [hev] at hex
      cases hex
      split at hev
      · cases hev
      · cases hev
        rfl
  | BEQ _ _ _ =>
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget] at hex
    cases hev : evalBioEffects cid sh _ with
    | none =>
      rw [hev] at hex
      exact hfb _ _ hex
    | some p' =>
      rw [hev] at hex
      cases hex
      split at hev
      · cases hev
        rfl
      · cases hev
        rfl
  | LW _ _ =>
    dsimp only [Operation.interp, MachineData.load, Config.bits, Xlen.bits,
      MemWidth.bytes, MemWidth.bits] at hex
    cases hev : evalBioEffects cid sh _ with
    | none =>
      rw [hev] at hex
      exact hfb _ _ hex
    | some p' =>
      rw [hev] at hex
      cases hex
      split at hev
      · cases hev
      · dsimp only [Kraken.require_access] at hev
        split at hev <;>
          · dsimp only [evalBioEffects] at hev
            split at hev <;>
              · dsimp only [MachineData.setReg, evalBioEffects] at hev
                cases hev
                rfl
  | _ => cases hns

private theorem stepCore_noSh_noSp {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (e : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hfm : archFifoRdMask d.instr.op = 0#4) (hev : archEventRd d.instr.op = false)
    (hns : match d.instr.op with
      | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
      | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .LW _ _ | .ADD _ _ _ => True
      | _ => False)
    (hrd : match opArchRd d.instr.op with
      | none => True
      | some rd => rd.toNat < 16 ∧ rd ≠ .x2) :
    let r := stepCore cid c sh e
    r.1.pendingWb = none ∧ r.2.1 = sh ∧ r.1.regs.get .sp = c.regs.get .sp := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf]
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock c sh d.instr.op = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask d.instr.op) = sh := by
    rw [hfm]
    cases sh
    rfl
  rw [hrb, hpf]
  dsimp only
  cases hex : execBioDatapathOp cid sh (archEvalRegs cid c sh e d.instr.op)
      (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
  | none => exact ⟨hnp, rfl, rfl⟩
  | some triple =>
    rcases triple with ⟨nextPc, wbVal?, sh'⟩
    have hshEq : sh' = sh := execBioDatapathOp_noSh hns hex
    rw [hshEq]
    cases hord : opArchRd d.instr.op with
    | none => exact ⟨hnp, rfl, rfl⟩
    | some rd =>
      rw [hord] at hrd
      cases wbVal? with
      | none => exact ⟨hnp, rfl, rfl⟩
      | some wdata =>
        have hcw : checkWriteBlock sh e rd = none := by
          cases rd with
          | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
          | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
          | _ => exact absurd hrd.1 (by decide)
        dsimp only
        rw [hcw]
        dsimp only
        have hdw : (applyDeviceWrite c sh rd wdata).2 = sh ∧
            (applyDeviceWrite c sh rd wdata).1.pendingWb = none ∧
            (applyDeviceWrite c sh rd wdata).1.regs.get .sp = c.regs.get .sp := by
          cases rd with
          | x0 => exact ⟨rfl, hnp, rfl⟩
          | x2 => exact absurd rfl hrd.2
          | x1 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
            exact ⟨rfl, hnp, rfl⟩
          | _ => exact absurd hrd.1 (by decide)
        exact ⟨hdw.2.1, hdw.1, hdw.2.2⟩

private def checkHaltNoShNoSp (d : DecodedBioInstr) : Bool :=
  bioWellFormedInstr d &&
  decide (archFifoRdMask d.instr.op = 0#4) &&
  decide (archEventRd d.instr.op = false) &&
  (match d.instr.op with
   | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
   | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .LW _ _ | .ADD _ _ _ => true
   | _ => false) &&
  (match opArchRd d.instr.op with
   | none => true
   | some rd => decide (rd.toNat < 16) && decide (rd ≠ .x2))

/-- Complete per-step preservation along ALL 32 PCs of `k41BioHaltFullPcs p`:
proves `pendingWb = none`, `ImemMatchesImage`, `Batch4LaneFrame cid sh r.2.1`, and `sp`
tracking (`0x1000` after `0x0000`, `k41BioSpBase` after `0x0004` and preserved forever after)! -/
theorem stepCore_k41Bio_halt_step (p : MlKem1BioParam) (cid : CoreId)
    {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hpc : c.pc ∈ k41BioHaltFullPcs p)
    (hsp1 : c.pc = 0x0004#32 → c.regs.get .sp = 0x1000#32)
    (hsp2 : c.pc ≠ 0x0000#32 → c.pc ≠ 0x0004#32 → c.regs.get .sp = k41BioSpBase) :
    let e : BioCoreEnv := { quantum := false, clkCount := clk }
    let r := stepCore cid c sh e
    r.1.pendingWb = none ∧
    ImemMatchesImage (r.2.1.imems.get cid) (k41BioImg p cid) ∧
    Batch4LaneFrame cid sh r.2.1 ∧
    (c.pc = 0x0000#32 → r.1.regs.get .sp = 0x1000#32) ∧
    (c.pc ≠ 0x0000#32 → r.1.regs.get .sp = k41BioSpBase) := by
  intro e r
  dsimp only [r]
  have hSubS := (k41Bio_driver_subimages p cid).1
  have hSubC := (k41Bio_driver_subimages p cid).2.2.1
  have hStartPureAll : ([8, 12, 16, 20, 28, 32, 36, 40] : List Nat).all (fun off =>
      match bioDecode (readU16LE (subrStart44 p) off)
          (readU16LE (subrStart44 p) (off + 2) ++ readU16LE (subrStart44 p) off) with
      | some d => checkHaltNoShNoSp d | none => false) = true := by cases p <;> decide
  have hCmdPureAll : ([2, 4, 10, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] : List Nat).all
      (fun off =>
      match bioDecode (readU16LE (subrCmdLoop64 p cid) off)
          (readU16LE (subrCmdLoop64 p cid) (off + 2) ++ readU16LE (subrCmdLoop64 p cid) off) with
      | some d => checkHaltNoShNoSp d | none => false) = true := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hPureUse : ∀ {d : DecodedBioInstr},
      bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
      checkHaltNoShNoSp d = true → c.pc ≠ 0x0000#32 → c.pc ≠ 0x0004#32 →
      let r := stepCore cid c sh e
      r.1.pendingWb = none ∧ ImemMatchesImage (r.2.1.imems.get cid) (k41BioImg p cid) ∧
      Batch4LaneFrame cid sh r.2.1 ∧
      (c.pc = 0x0000#32 → r.1.regs.get .sp = 0x1000#32) ∧
      (c.pc ≠ 0x0000#32 → r.1.regs.get .sp = k41BioSpBase) := by
    intro d hdec hchk hne0 hne4
    unfold checkHaltNoShNoSp at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hns : match d.instr.op with
        | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
        | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .LW _ _ | .ADD _ _ _ => True
        | _ => False := by
      cases ho : d.instr.op <;> rw [ho] at hchk <;> first | trivial | cases hchk.1.2
    have hrd : match opArchRd d.instr.op with
        | none => True | some rd => rd.toNat < 16 ∧ rd ≠ .x2 := by
      cases hord : opArchRd d.instr.op with
      | none => trivial
      | some rd =>
        have h2 := hchk.2
        rw [hord] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h2
    have ⟨hpw, hsh, hspEq⟩ := stepCore_noSh_noSp e hnt hnp hdec hchk.1.1.1.1 hchk.1.1.1.2
      hchk.1.1.2 hns hrd
    exact ⟨hpw, hsh.symm ▸ him, hsh.symm ▸ .refl cid sh, fun h0 => absurd h0 hne0,
      fun _ => hspEq.trans (hsp2 hne0 hne4)⟩
  have hszS : (subrStart44 p).size = 44 := by cases p <;> rfl
  have hFitS0 : (0#32 : BitVec 32).toNat + (subrStart44 p).size ≤ 0x1000 := by
    rw [hszS]
    decide
  have hbEvC : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
  have hszC : (subrCmdLoop64 p cid).size = 64 := by cases p <;> rfl
  have hFitC0 : (k41BioLayout p).cmdLoopPc.toNat + (subrCmdLoop64 p cid).size ≤ 0x1000 := by
    rw [hszC]
    cases p <;> decide
  have hStartPure : ∀ off ∈ ([8, 12, 16, 20, 28, 32, 36, 40] : List Nat),
      c.pc = BitVec.ofNat 32 off →
      let r := stepCore cid c sh e
      r.1.pendingWb = none ∧ ImemMatchesImage (r.2.1.imems.get cid) (k41BioImg p cid) ∧
      Batch4LaneFrame cid sh r.2.1 ∧
      (c.pc = 0x0000#32 → r.1.regs.get .sp = 0x1000#32) ∧
      (c.pc ≠ 0x0000#32 → r.1.regs.get .sp = k41BioSpBase) := by
    intro off hoff hpcOff
    have hchk := List.all_eq_true.mp hStartPureAll off hoff
    have hEv : off % 2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hFit : off + 4 ≤ (subrStart44 p).size := by
      rw [hszS]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hdec := bioDecode_of_sub him hSubS off (by simpa using hEv) hFit hFitS0
    cases hd : bioDecode (readU16LE (subrStart44 p) off)
        (readU16LE (subrStart44 p) (off + 2) ++ readU16LE (subrStart44 p) off) with
    | none =>
      rw [hd] at hchk
      cases hchk
    | some d =>
      rw [hd] at hdec hchk
      have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
        rw [hpcOff]
        simpa using hdec
      refine hPureUse hdec' hchk ?_ ?_
      · rw [hpcOff]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [hpcOff]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hCmdPure :
      ∀ off ∈ ([2, 4, 10, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] : List Nat),
      c.pc = (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off →
      let r := stepCore cid c sh e
      r.1.pendingWb = none ∧ ImemMatchesImage (r.2.1.imems.get cid) (k41BioImg p cid) ∧
      Batch4LaneFrame cid sh r.2.1 ∧
      (c.pc = 0x0000#32 → r.1.regs.get .sp = 0x1000#32) ∧
      (c.pc ≠ 0x0000#32 → r.1.regs.get .sp = k41BioSpBase) := by
    intro off hoff hpcOff
    have hchk := List.all_eq_true.mp hCmdPureAll off hoff
    have hEv : off % 2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
    have hFit : off + 4 ≤ (subrCmdLoop64 p cid).size := by
      rw [hszC]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
    have hdec := bioDecode_of_sub him hSubC off (by omega) hFit hFitC0
    cases hd : bioDecode (readU16LE (subrCmdLoop64 p cid) off)
        (readU16LE (subrCmdLoop64 p cid) (off + 2) ++ readU16LE (subrCmdLoop64 p cid) off) with
    | none =>
      rw [hd] at hchk
      cases hchk
    | some d =>
      rw [hd] at hdec hchk
      refine hPureUse (hpcOff.symm ▸ hdec) hchk ?_ ?_
      · rw [hpcOff]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> cases p <;> decide
      · rw [hpcOff]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> cases p <;> decide
  have hSwStep : ∀ {subr : ByteArray} {subrBase : BitVec 32} {off : Nat} {rs2 : Reg} {imm : Int64}
      {sz widx : Nat},
      SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase →
      (subrBase.toNat + off) % 2 = 0 → off + 4 ≤ subr.size → subrBase.toNat + subr.size ≤ 0x1000 →
      c.pc = subrBase + BitVec.ofNat 32 off →
      c.pc ≠ 0x0000#32 → c.pc ≠ 0x0004#32 →
      checkSubInstr subr off (.SW rs2 ⟨.x2, .int64 imm⟩) sz = true →
      rs2.toNat < 16 → (k41BioSpBase + imm.toBitVec.setWidth 32).toNat % 4 = 0 →
      (k41BioSpBase + imm.toBitVec.setWidth 32).toNat < 0x1000 →
      (k41BioSpBase + imm.toBitVec.setWidth 32).toNat / 4 = widx → 756 ≤ widx → widx < 1024 →
      let r := stepCore cid c sh e
      r.1.pendingWb = none ∧ ImemMatchesImage (r.2.1.imems.get cid) (k41BioImg p cid) ∧
      Batch4LaneFrame cid sh r.2.1 ∧
      (c.pc = 0x0000#32 → r.1.regs.get .sp = 0x1000#32) ∧
      (c.pc ≠ 0x0000#32 → r.1.regs.get .sp = k41BioSpBase) := by
    intro subr subrBase off rs2 imm sz widx hsub hEv hF1 hF2 hpcEq hne0 hne4 hchk
      hrs2 hal hlt hw hlo hhi
    obtain ⟨d, hd, ho, _, hwF, hgF⟩ := decode_of_checkSubInstr him hsub hEv hF1 hF2 hchk
    have hspEq : c.regs.get .x2 = k41BioSpBase := hsp2 hne0 hne4
    have hio := coreIoExec_sw_local (c := c) (sh := sh) clk hnt hnp
      (hpcEq.symm ▸ hd) hwF hgF ho (by decide) hrs2 (hspEq.symm ▸ ⟨hal, hlt⟩)
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 widx) (c.regs.get rs2)
    have hstepEq :
        (stepCore cid c sh e).1 =
          { c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 } ∧
        (stepCore cid c sh e).2.1 = { sh with imems := sh.imems.set cid im' } := by
      have hrun := hio.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid c sh e with ⟨c', sh', _⟩
      rw [hst] at hrun
      have h1 := congrArg Prod.fst hrun
      have h2 := congrArg Prod.snd hrun
      dsimp only at h1 h2
      rw [hspEq, hw] at h2
      exact ⟨h1, h2⟩
    refine ⟨hstepEq.1.symm ▸ hnp, ?_, ?_, fun h0 => absurd h0 hne0,
      fun _ => hstepEq.1.symm ▸ hspEq⟩
    · rw [hstepEq.2, Vec4.get_set_same]
      exact imemMatchesImage_writeWord_stack him hlo hhi _
    · rw [hstepEq.2]
      exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun o ho => Vec4.get_set_of_ne _ ho.symm _⟩
  -- Dispatch over all 32 PCs of `k41BioHaltFullPcs p`:
  simp only [k41BioHaltFullPcs, k41BioProloguePcs, k41BioDispatchHaltPcs, k41BioDispatchFoPcs,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- 0x0000: LUI x2, 1
    obtain ⟨d, hd, ho, _, hw, hg⟩ := decode_of_checkSubInstr him hSubS (off := 0) (by decide)
      (by omega) hFitS0 (by cases p <;> decide :
        checkSubInstr (subrStart44 p) 0 (.LUI .x2 (.int64 1)) 4 = true)
    have hd' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [h]
      simpa using hd
    have hio := step_lui (c := c) (sh := sh) clk hnt hnp hd' hw hg ho (by decide) (by decide)
    have hrun := hio.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
    rcases hst : stepCore cid c sh e with ⟨c', sh', _⟩
    rw [hst] at hrun
    have h1 : c' = _ := congrArg Prod.fst hrun
    have h2 : sh' = sh := congrArg Prod.snd hrun
    rw [h1, h2]
    refine ⟨hnp, him, .refl cid sh, fun _ => ?_, fun hne => absurd h hne⟩
    change (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32
    decide
  · -- 0x0004: ADDI x2, x2, -1072
    obtain ⟨d, hd, ho, _, hw, hg⟩ := decode_of_checkSubInstr him hSubS (off := 4) (by decide)
      (by omega) hFitS0 (by cases p <;> decide :
        checkSubInstr (subrStart44 p) 4 (.ADDI .x2 .x2 (.int64 (-1072))) 4 = true)
    have hd' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [h]
      simpa using hd
    have hio := step_alu1 (c := c) (sh := sh) (rd := .x2) (rs := .x2)
      (f := fun x => x + (-1072 : Int64).toBitVec.setWidth 32) clk hnt hnp
      hd' hw hg (by decide) (by decide) (by decide) (.inl ⟨-1072, ho, rfl⟩)
    have hrun := hio.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
    rcases hst : stepCore cid c sh e with ⟨c', sh', _⟩
    rw [hst] at hrun
    have h1 : c' = _ := congrArg Prod.fst hrun
    have h2 : sh' = sh := congrArg Prod.snd hrun
    rw [h1, h2]
    refine ⟨hnp, him, .refl cid sh, fun h0 => absurd (h.symm.trans h0) (by decide), fun _ => ?_⟩
    change c.regs.get .x2 + (-1072 : Int64).toBitVec.setWidth 32 = k41BioSpBase
    rw [hsp1 h]
    decide
  · exact hStartPure 8 (by decide) h
  · exact hStartPure 12 (by decide) h
  · exact hStartPure 16 (by decide) h
  · exact hStartPure 32 (by decide) h
  · exact hStartPure 36 (by decide) h
  · exact hStartPure 40 (by decide) h
  · exact hStartPure 20 (by decide) h
  · -- 0x0018: c.swsp x11, 32(sp)
    exact hSwStep hSubS (off := 24) (rs2 := .x11) (imm := 32) (sz := 2) (widx := 764)
      (by decide) (by omega) hFitS0 (by simpa using h)
      (h.symm ▸ by decide) (h.symm ▸ by decide) (by cases p <;> decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 0x001a: c.swsp x0, 8(sp)
    exact hSwStep hSubS (off := 26) (rs2 := .x0) (imm := 8) (sz := 2) (widx := 758)
      (by decide) (by omega) hFitS0 (by simpa using h)
      (h.symm ▸ by decide) (h.symm ▸ by decide) (by cases p <;> decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hStartPure 28 (by decide) h
  · -- cmdLoopPc + 0: c.mv x10, x(16+cid) (fifoPop cid, or blocked if empty)
    obtain ⟨d, hd, ho, _, hw, hg⟩ := decode_of_checkSubInstr him hSubC (off := 0) (by omega)
      (by omega) hFitC0
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide :
        checkSubInstr (subrCmdLoop64 p cid) 0 (.ADD .x10 .x0 (fifoReg cid)) 2 = true)
    have hne0 : c.pc ≠ 0x0000#32 := by
      rw [h]
      cases p <;> decide
    have hne4 : c.pc ≠ 0x0004#32 := by
      rw [h]
      cases p <;> decide
    have hd' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
      rw [h]
      simpa using hd
    cases hfe : (sh.fifos.get cid).entries with
    | nil =>
      have hst : stepCore cid c sh e = (c, sh, .blocked (.fifoEmpty cid)) := by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hd' hw, ho]
        unfold stepCoreCleanOp checkArchReadBlock
        have hfm : archFifoRdMask (.ADD .x10 .x0 (fifoReg cid)) = 1#4 <<< cid.val := by
          rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
        have hr : (sh.fifos.get cid).readable = false := by simp [BioFifo.readable, hfe]
        rw [hfm]
        rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
          simp [firstEmptyFifo, hr, show (3 : Fin 4).val = 3 from rfl]
      rw [hst]
      exact ⟨hnp, him, .refl cid sh, fun h0 => absurd h0 hne0, fun _ => hsp2 hne0 hne4⟩
    | cons v rest =>
      have hio := coreIoExec_cmv_fifoPop (c := c) (sh := sh) (fid := cid) (rd := .x10)
        clk hnt hnp hd' hw hg ho (by decide) (by decide) hfe
      have hrun := hio.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid c sh e with ⟨c', sh', _⟩
      rw [hst] at hrun
      have h1 : c' = _ := congrArg Prod.fst hrun
      have h2 : sh' = _ := congrArg Prod.snd hrun
      rw [h1, h2]
      exact ⟨hnp, him, ⟨fun f hf => Vec4.get_set_of_ne _ hf.symm _, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => rfl⟩, fun h0 => absurd h0 hne0, fun _ => hsp2 hne0 hne4⟩
  · exact hCmdPure 2 (by decide) h
  · exact hCmdPure 4 (by decide) h
  · -- cmdLoopPc + 8: c.swsp x11, 0(sp)
    exact hSwStep hSubC (off := 8) (rs2 := .x11) (imm := 0) (sz := 2) (widx := 756)
      (by omega) (by omega) hFitC0 h
      (h.symm ▸ by cases p <;> decide) (h.symm ▸ by cases p <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hCmdPure 10 (by decide) h
  · -- cmdLoopPc + 12: c.swsp x10, 4(sp)
    exact hSwStep hSubC (off := 12) (rs2 := .x10) (imm := 4) (sz := 2) (widx := 757)
      (by omega) (by omega) hFitC0 h
      (h.symm ▸ by cases p <;> decide) (h.symm ▸ by cases p <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hCmdPure 14 (by decide) h
  · exact hCmdPure 16 (by decide) h
  · exact hCmdPure 18 (by decide) h
  · exact hCmdPure 20 (by decide) h
  · exact hCmdPure 24 (by decide) h
  · exact hCmdPure 28 (by decide) h
  · exact hCmdPure 32 (by decide) h
  · exact hCmdPure 36 (by decide) h
  · exact hCmdPure 40 (by decide) h
  · exact hCmdPure 44 (by decide) h
  · exact hCmdPure 48 (by decide) h
  · exact hCmdPure 52 (by decide) h
  · exact hCmdPure 56 (by decide) h
  · -- cmdLoopPc + 60: .hword 0x0000 trap
    have hdec : bioDecode (bioFetchHalf cid sh (((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32))
        (bioFetchWord32 cid sh (((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32)) = none :=
      (bioDecode_of_sub him hSubC 60 (by omega) (by omega) hFitC0).trans
        (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hst : stepCore cid c sh e = ({ c with trapped := true }, sh, .trapped) := by
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, h, hdec]
    have hne0 : c.pc ≠ 0x0000#32 := by
      rw [h]
      cases p <;> decide
    have hne4 : c.pc ≠ 0x0004#32 := by
      rw [h]
      cases p <;> decide
    rw [hst]
    exact ⟨hnp, him, .refl cid sh, fun h0 => absurd h0 hne0, fun _ => hsp2 hne0 hne4⟩

/-- Exact inductive prefix invariant for `k41Bio_halt_full_exec`: for EVERY `k ≤ 32` and ANY
clock list `clks` of length `32`, the intermediate state `(ck, shk)` at step `k` satisfies
`pendingWb = none`, `ImemMatchesImage`, `Batch4LaneFrame cid sh₀ shk`, exact `sp` tracking, and
`StepPrecondStream cid ck shk e`! -/
theorem k41Bio_halt_prefix_inv (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hfifo : (sh₀.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word]) :
    ∀ k, k ≤ 32 →
      let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
      ck.pendingWb = none ∧
      ImemMatchesImage (shk.imems.get cid) (k41BioImg p cid) ∧
      Batch4LaneFrame cid sh₀ shk ∧
      (k = 1 → ck.regs.get .sp = 0x1000#32) ∧
      (2 ≤ k → ck.regs.get .sp = k41BioSpBase) ∧
      (∀ e : BioCoreEnv, StepPrecondStream cid ck shk e) := by
  obtain ⟨cEnd, shEnd, ops, hIo, _, _, htrEnd, _, _⟩ :=
    k41Bio_halt_full_exec p cid flags c₀ sh₀ clks hclks hnt hnp hpc him hfifo
  have hBase : ∀ k, k ≤ 32 →
      let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))
      ck.pendingWb = none ∧
      ImemMatchesImage (shk.imems.get cid) (k41BioImg p cid) ∧
      Batch4LaneFrame cid sh₀ shk ∧
      (k = 1 → ck.regs.get .sp = 0x1000#32) ∧
      (2 ≤ k → ck.regs.get .sp = k41BioSpBase) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, nonQuantumEnvs, List.map_nil, bioCoreSteps]
      exact ⟨hnp, him, .refl cid sh₀, fun h => by omega, fun h => by omega⟩
    | succ m ih =>
      have hmLt : m < 32 := by omega
      obtain ⟨hnpM, himM, hfrM, hsp1M, hsp2M⟩ := ih (by omega)
      have hntM : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take m))).1.trapped = false :=
        (hIo.prefix_safe m (by omega)).1
      have hmLtP : m < (k41BioHaltFullPcs p).length :=
        (k41BioHaltFullPcs_length p).symm ▸ hmLt
      have hpcM : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take m))).1.pc =
          (k41BioHaltFullPcs p)[m]'hmLtP :=
        hIo.pcs_at m (by omega)
      have hpcMem : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take m))).1.pc ∈
          k41BioHaltFullPcs p := by
        rw [hpcM]
        exact List.getElem_mem _
      have htk : clks.take (m + 1) = clks.take m ++ [clks[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hstep : bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take (m + 1))) =
          let (cm, shm) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take m))
          let r := stepCore cid cm shm { quantum := false, clkCount := clks[m]'(by omega) }
          (r.1, r.2.1) := by
        have hnv : nonQuantumEnvs (clks.take (m + 1)) =
            nonQuantumEnvs (clks.take m) ++
              [{ quantum := false, clkCount := clks[m]'(by omega) }] := by
          unfold nonQuantumEnvs
          rw [htk, List.map_append]
          rfl
        rw [hnv, bioCoreSteps_append]
        rfl
      have hpc0iff : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take m))).1.pc = 0x0000#32 ↔
          m = 0 := by
        rw [hpcM]
        have hall : (List.range 32).all (fun i =>
            decide ((k41BioHaltFullPcs p).getD i 0#32 = 0x0000#32) == decide (i = 0)) = true := by
          cases p <;> decide
        have h := beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr hmLt))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmLtP] at h
        simpa using congrArg (· = true) h
      have hpc4iff : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take m))).1.pc = 0x0004#32 ↔
          m = 1 := by
        rw [hpcM]
        have hall : (List.range 32).all (fun i =>
            decide ((k41BioHaltFullPcs p).getD i 0#32 = 0x0004#32) == decide (i = 1)) = true := by
          cases p <;> decide
        have h := beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr hmLt))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmLtP] at h
        simpa using congrArg (· = true) h
      have ⟨hnp', him', hfr', hsp1', hsp2'⟩ :=
        stepCore_k41Bio_halt_step p cid (clks[m]'(by omega))
          hntM hnpM himM hpcMem (fun h4 => hsp1M (hpc4iff.mp h4))
          (fun h0 h4 => hsp2M (by
            have hm0 : m ≠ 0 := fun hm => h0 (hpc0iff.mpr hm)
            have hm1 : m ≠ 1 := fun hm => h4 (hpc4iff.mpr hm)
            omega))
      rw [hstep]
      exact ⟨hnp', him', hfrM.trans hfr',
        fun hm1 => hsp1' (hpc0iff.mpr (by omega)),
        fun hm2 => hsp2' (fun h0 => by
          have hm0 := hpc0iff.mp h0
          omega)⟩
  intro k hk
  obtain ⟨hnpK, himK, hfrK, hsp1K, hsp2K⟩ := hBase k hk
  refine ⟨hnpK, himK, hfrK, hsp1K, hsp2K, fun e => ?_⟩
  by_cases hlt : k < 32
  · have hntK : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.trapped = false :=
      (hIo.prefix_safe k (by omega)).1
    have hkLtP : k < (k41BioHaltFullPcs p).length :=
      (k41BioHaltFullPcs_length p).symm ▸ hlt
    have hpcK : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc =
        (k41BioHaltFullPcs p)[k]'hkLtP :=
      hIo.pcs_at k (by omega)
    have hpcMem : (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take k))).1.pc ∈
        k41BioHaltFullPcs p := by
      rw [hpcK]
      exact List.getElem_mem _
    refine k41Bio_halt_stepPrecondStream_of_pc p cid _ _ e hntK hnpK himK hpcMem (fun hst => ?_)
    have hkGe2 : 2 ≤ k := by
      by_cases h2 : 2 ≤ k
      · exact h2
      · exfalso
        have h01 : k = 0 ∨ k = 1 := by omega
        have h0LtP : 0 < (k41BioHaltFullPcs p).length :=
          (k41BioHaltFullPcs_length p).symm ▸ (by decide)
        have h1LtP : 1 < (k41BioHaltFullPcs p).length :=
          (k41BioHaltFullPcs_length p).symm ▸ (by decide)
        have hpc0 : (k41BioHaltFullPcs p)[0]'h0LtP = 0x0000#32 := by cases p <;> rfl
        have hpc1 : (k41BioHaltFullPcs p)[1]'h1LtP = 0x0004#32 := by cases p <;> rfl
        rcases h01 with rfl | rfl
        · rw [hpcK, hpc0] at hst
          rcases hst with h | h | h | h <;> cases p <;> simp_all [k41BioLayout]
        · rw [hpcK, hpc1] at hst
          rcases hst with h | h | h | h <;> cases p <;> simp_all [k41BioLayout]
    exact hsp2K hkGe2
  · have hk32 : k = 32 := by omega
    subst hk32
    have htk : clks.take 32 = clks := List.take_of_length_le (by omega)
    rw [htk, hIo.run_eq]
    unfold StepPrecondStream StepPrecond
    simp [htrEnd]

/-- **Direct Fabricated `1,202`-FF Quartz `qPicoRv32` Lift From Active-Low Reset (ALL 12):**
Lifts `k41Bio_halt_full_exec` from `rstInp.resetn = 0#1` onto `runPicoCoreStream` under
arbitrary `BusLive readys` wait states and arbitrary non-quantum streaming `envs`, discharging
EVERY `StepPrecondStream` obligation across ALL 12 concrete `k4_1bio_{512,768,1024}_c{0..3}`
binaries! -/
theorem k41Bio_halt_qPicoRv32_from_reset (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get cid) (k41BioImg p cid))
    (hfifo : (shared.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word]) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 32 ∧ stepEnvs.length = 32 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.trapped = true ∧ core'.pc = (k41BioLayout p).trapPc ∧
      ImemMatchesImage (shared'.imems.get cid) (k41BioImg p cid) ∧
      (shared'.fifos.get cid).entries = [] := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (k : Nat) (pre : List (BitVec 30)),
      k ≤ 32 ∧ pre.length = k ∧
      bioCoreSteps cid (BioCoreState.reset core0) shared (nonQuantumEnvs pre) = (c, sh)
  let Post : BioCoreState → BioSharedState → Prop := fun c sh =>
    c.trapped = true ∧ c.pc = (k41BioLayout p).trapPc ∧
    ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid) ∧ (sh.fifos.get cid).entries = []
  have hExec : ∀ clks : List (BitVec 30), clks.length = 32 →
      ∃ c' sh' ops pcs,
        CoreIoExec cid (BioCoreState.reset core0) shared clks c' sh' ops pcs ∧ Post c' sh' := by
    intro clks hlen
    obtain ⟨c', sh', ops, hIo, _, hpc', htr', him', hf'⟩ :=
      k41Bio_halt_full_exec p cid flags (BioCoreState.reset core0) shared clks hlen rfl rfl rfl
        him hfifo
    exact ⟨c', sh', ops, k41BioHaltFullPcs p, hIo, htr', hpc', him', hf'⟩
  have hInv0 : Inv (BioCoreState.reset core0) shared := ⟨0, [], by decide, rfl, rfl⟩
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t) := by
    rintro c sh t ⟨k, pre, hkLe, hpreL, hrun⟩
    let full := pre ++ List.replicate (32 - k) 0#30
    have hfullL : full.length = 32 := by
      simp [full, hpreL]
      omega
    have htk : full.take k = pre := by simp [full, ← hpreL]
    have hinv := (k41Bio_halt_prefix_inv p cid flags (BioCoreState.reset core0) shared full hfullL
      rfl rfl rfl him hfifo k hkLe).2.2.2.2.2 (envs t)
    rwa [htk, hrun] at hinv
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨k, pre, hkLe, hpreL, hrun⟩
    dsimp only
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : k < 32
    · refine ⟨k + 1, pre ++ [e.clkCount], by omega, by simp [hpreL], ?_⟩
      have hEnv1 : nonQuantumEnvs (pre ++ [e.clkCount]) = nonQuantumEnvs pre ++ [e] := by
        simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil]
        congr 2
        dsimp only [e]
        rw [hNoQEnv tWb]
      rw [hEnv1, bioCoreSteps_append, hrun]
      rfl
    · have hkEq : pre.length = 32 := by omega
      obtain ⟨c', sh', _, _, hIo, hPost⟩ := hExec pre hkEq
      have hEq := hIo.run_eq
      rw [hrun] at hEq
      have hcEq : c = c' := congrArg Prod.fst hEq
      have htrC : c.trapped = true := hcEq ▸ hPost.1
      have htr : stepCore cid c sh e = (c, sh, .blocked .trapped) := by
        unfold stepCore
        simp only [htrC, ↓reduceIte]
      rw [htr]
      exact ⟨k, pre, hkLe, hpreL, hrun⟩
  have hRes := coreIoExec_from_reset_to_qPicoRv32 cid q0 core0 shared rstInp envs readys t0 32
    hlive hregs0 hnqr0 hrst (k41Bio_noQuantaRdAt_zero p cid shared him) hNoQEnv Inv Post
    hInv0 hInvPre hInvNext hExec
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', htr', hpc', him', hf'⟩ := hRes
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', htr', hpc', him', hf'⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
