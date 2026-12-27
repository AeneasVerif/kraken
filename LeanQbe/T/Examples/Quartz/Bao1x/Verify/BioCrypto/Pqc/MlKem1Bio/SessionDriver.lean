/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Complete From-Reset `k4_1bio` Session Execution (`Pqc.MlKem1Bio.SessionDriver`)

Composes `Driver.k41Bio_prologue_exec` with `.Lcmd_loop` dispatch, `CMD 5` (`fo_reset`),
`.Lcmd_done` (`x31` cycle delta + `batch4FifoEmptyMask32 cid` HW FIFO-empty wait), and
`CMD ≥ 7` (`halt` trap) across ALL **12** concrete `k4_1bio_{512,768,1024}_c{0..3}` binaries:

1. `k41Bio_dispatch_prefix_exec`: 6-step `.Lcmd_loop` prefix popping `cmd.word` from private
   FIFO `cid`, reading `x31` `startClk`, storing `startClk` to `sp[0]` and `flags` to `sp[4]`.
2. `k41Bio_foReset_full_exec`: complete **40-step** from-reset `CoreIoExec` (`0x0000` →
   `evWaitPc p`) across ALL 12 binaries, emitting `[0#32, clkDelta]` into FIFO `cid`, arming
   `eventMask = batch4FifoEmptyMask32 cid`, preserving `ImemMatchesImage`, with every IO op
   satisfying `Batch4LaneOp cid`!
3. `k41Bio_halt_full_exec`: complete **32-step** from-reset `CoreIoExec` (`0x0000` → clean
   `trapped = true` at `trapPc p`) for ANY 24-bit `flags` in `K41BioCmd.halt 7#8 flags`,
   with secret-independent PC trace `k41BioHaltFullPcs p` across ALL 12 binaries!
4. `k41Bio_evWait_blocked` & `k41Bio_evWait_release`: exact hardware FIFO-empty event stall
   while unread output sits in FIFO `cid`, and 2-step return to `.Lcmd_loop` once drained!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

@[expose] public section

/-! ## 1. Parameterized Sub-Image Instruction Decoders (`cmdLoop`, `foReset`, `cmdDone`) -/

private def cmdBeqImm (p : MlKem1BioParam) (idx : Nat) : Int64 :=
  match p, idx with
  | .k512,  0 => 50  | .k512,  1 => 114 | .k512,  2 => 376 | .k512,  3 => 724
  | .k512,  4 => 764 | .k512,  5 => 880 | .k512,  _ => 944
  | .k768,  0 => 50  | .k768,  1 => 98  | .k768,  2 => 356 | .k768,  3 => 700
  | .k768,  4 => 740 | .k768,  5 => 856 | .k768,  _ => 920
  | .k1024, 0 => 50  | .k1024, 1 => 98  | .k1024, 2 => 356 | .k1024, 3 => 696
  | .k1024, 4 => 736 | .k1024, 5 => 852 | .k1024, _ => 916

private def cmdDoneEvLuiImm (cid : CoreId) : Int64 :=
  match cid.val with
  | 0 => 4096 | 1 => 16384 | 2 => 65536 | _ => 262144

private def cmdDoneLoopBackImm : MlKem1BioParam → Int64
  | .k512 => -1046 | .k768 => -1022 | .k1024 => -1018

private theorem decode_cmdLoop_chk {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {off : Nat} {op : Operation} {sz : Nat}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (heven : off % 2 = 0) (hoff : off + 4 ≤ 64)
    (hchk : checkSubInstr (subrCmdLoop64 p cid) off op sz = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh
          (((k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off) &&& ~~~1#32))
        (bioFetchWord32 cid sh
          (((k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off) &&& ~~~1#32)) = some d ∧
      d.instr.op = op ∧ d.size = sz ∧ bioWellFormedInstr d = true ∧ decodedNoGpio1Bio d = true := by
  have hsub := (k41Bio_driver_subimages p cid).2.2.1
  have hsz : (subrCmdLoop64 p cid).size = 64 := by cases p <;> rfl
  have hbase : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
  have hfit : (k41BioLayout p).cmdLoopPc.toNat + (subrCmdLoop64 p cid).size ≤ 0x1000 := by
    rw [hsz]
    cases p <;> decide
  exact decode_of_checkSubInstr him hsub (by omega) (by omega) hfit hchk

private theorem decode_foReset_chk {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {off : Nat} {op : Operation} {sz : Nat}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (heven : off % 2 = 0) (hoff : off + 4 ≤ 16)
    (hchk : checkSubInstr (subrFoReset16 cid) off op sz = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh
          (((k41BioLayout p).doFoCtrlPc + BitVec.ofNat 32 off) &&& ~~~1#32))
        (bioFetchWord32 cid sh
          (((k41BioLayout p).doFoCtrlPc + BitVec.ofNat 32 off) &&& ~~~1#32)) = some d ∧
      d.instr.op = op ∧ d.size = sz ∧ bioWellFormedInstr d = true ∧ decodedNoGpio1Bio d = true := by
  have hsub := (k41Bio_driver_subimages p cid).2.2.2.1
  have hsz : (subrFoReset16 cid).size = 16 := rfl
  have hbase : (k41BioLayout p).doFoCtrlPc.toNat % 2 = 0 := by cases p <;> decide
  have hfit : (k41BioLayout p).doFoCtrlPc.toNat + (subrFoReset16 cid).size ≤ 0x1000 := by
    rw [hsz]
    cases p <;> decide
  exact decode_of_checkSubInstr him hsub (by omega) (by omega) hfit hchk

private theorem decode_cmdDone_chk {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {off : Nat} {op : Operation} {sz : Nat}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (heven : off % 2 = 0) (hoff : off + 4 ≤ 20)
    (hchk : checkSubInstr (subrCmdDone20 p cid) off op sz = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh
          (((k41BioLayout p).cmdDonePc + BitVec.ofNat 32 off) &&& ~~~1#32))
        (bioFetchWord32 cid sh
          (((k41BioLayout p).cmdDonePc + BitVec.ofNat 32 off) &&& ~~~1#32)) = some d ∧
      d.instr.op = op ∧ d.size = sz ∧ bioWellFormedInstr d = true ∧ decodedNoGpio1Bio d = true := by
  have hsub := (k41Bio_driver_subimages p cid).2.2.2.2
  have hsz : (subrCmdDone20 p cid).size = 20 := by cases p <;> rfl
  have hbase : (k41BioLayout p).cmdDonePc.toNat % 2 = 0 := by cases p <;> decide
  have hfit : (k41BioLayout p).cmdDonePc.toNat + (subrCmdDone20 p cid).size ≤ 0x1000 := by
    rw [hsz]
    cases p <;> decide
  exact decode_of_checkSubInstr him hsub (by omega) (by omega) hfit hchk

private theorem pc_base_add_step {base : BitVec 32} (hbase : base.toNat % 2 = 0) (a b : Nat)
    (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (((base + BitVec.ofNat 32 a) &&& ~~~1#32) + BitVec.ofNat 32 b) &&& ~~~1#32 =
    base + BitVec.ofNat 32 (a + b) := by
  have h1 : (base + BitVec.ofNat 32 a).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm : (base.toNat + a % 2 ^ 32) % 2 ^ 32 % 2 = (base.toNat + a % 2 ^ 32) % 2 :=
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)
    have ha2 : a % 2 ^ 32 % 2 = a % 2 := Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)
    rw [hm, Nat.add_mod, ha2]
    omega
  have h2 : (BitVec.ofNat 32 b).toNat % 2 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
    exact hb
  rw [pc_even_step h1 h2, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 2. Shared `.Lcmd_loop` Dispatch Prefix (6 Steps, ALL 12 Binaries) -/

private theorem bioRegs_set_x12_same (r : BioRegs) (a b : BitVec 32) :
    (r.set .x12 a).set .x12 b = r.set .x12 b := by
  cases r
  rfl

/-- Executes the 6-step `.Lcmd_loop` prefix (`+0..+12`): pops `cmd.word` from private FIFO `cid`,
reads `startClk` from `x31`, splits `x12 := cmd.opcode` and `x10 := cmd.flags`, and stores
`startClk` to `sp[0]` (`word 756`) and `flags` to `sp[4]` (`word 757`), preserving
`ImemMatchesImage`! -/
theorem k41Bio_dispatch_prefix_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (cmd : K41BioCmd)
    (rest : List (BitVec 32)) (clks : List (BitVec 30)) (hclks : clks.length = 6)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = (k41BioLayout p).cmdLoopPc) (hsp : c₀.regs.get .sp = k41BioSpBase)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hfifo : (sh₀.fifos.get cid).entries = cmd.word :: rest) :
    let startClk := (BitVec.ofNat 2 cid.val) ++ (clks.getD 1 0#30)
    let im1 := ((sh₀.imems.get cid).writeWord (BitVec.ofNat 10 756) startClk).writeWord
      (BitVec.ofNat 10 757) (cmd.flags.zeroExtend 32)
    let sh' := { sh₀ with
      fifos := sh₀.fifos.set cid (sh₀.fifos.get cid).pop.2
      imems := sh₀.imems.set cid im1 }
    let b := (k41BioLayout p).cmdLoopPc
    ∃ c' : BioCoreState,
      CoreIoExec cid c₀ sh₀ clks c' sh'
        [.fifoPop cid cmd.word, .clkRead startClk]
        [b, b + 2#32, b + 4#32, b + 8#32, b + 10#32, b + 12#32] ∧
      c'.pc = b + 14#32 ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.eventMask = c₀.eventMask ∧
      c'.regs.get .sp = k41BioSpBase ∧
      c'.regs.get .x12 = cmd.opcode.zeroExtend 32 ∧
      ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5], _ =>
    have hbEv : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
    have hstep : ∀ a sz, a % 2 = 0 → sz % 2 = 0 →
        ((((k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 a) &&& ~~~1#32) + BitVec.ofNat 32 sz) &&&
          ~~~1#32 = (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 (a + sz) :=
      fun a sz ha hsz => pc_base_add_step hbEv a sz ha hsz
    -- Step 0: c.mv x10, x(16+c) (fifoPop cid)
    obtain ⟨d0, hd0, ho0, hs0, hw0, hg0⟩ := decode_cmdLoop_chk him (off := 0)
      (op := .ADD .x10 .x0 (fifoReg cid)) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let sh1 : BioSharedState := { sh₀ with fifos := sh₀.fifos.set cid (sh₀.fifos.get cid).pop.2 }
    let c1 : BioCoreState :=
      { c₀ with pc := (k41BioLayout p).cmdLoopPc + 2#32, regs := c₀.regs.set .x10 cmd.word }
    have h0 : CoreIoExec cid c₀ sh₀ [k0] c1 sh1 [.fifoPop cid cmd.word]
        [(k41BioLayout p).cmdLoopPc] := by
      have hd0' : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d0 := by
        rw [hpc]
        simpa using hd0
      have hs := coreIoExec_cmv_fifoPop (c := c₀) (sh := sh₀) (fid := cid) (rd := .x10)
        k0 hnt hnp hd0' hw0 hg0 ho0 (by decide) (by decide) hfifo
      have hp0 := pc_even_step hbEv (by decide : (2#32 : BitVec 32).toNat % 2 = 0)
      simpa only [hpc, hs0, hp0, c1, sh1] using hs
    -- Step 1: c.mv x11, x31 (clkRead)
    let startClk := (BitVec.ofNat 2 cid.val) ++ k1
    obtain ⟨d1, hd1, ho1, hs1, hw1, hg1⟩ := decode_cmdLoop_chk (sh := sh1) him (off := 2)
      (op := .ADD .x11 .x0 .x31) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c2 : BioCoreState :=
      { c1 with pc := (k41BioLayout p).cmdLoopPc + 4#32, regs := c1.regs.set .x11 startClk }
    have h1 : CoreIoExec cid c1 sh1 [k1] c2 sh1 [.clkRead startClk]
        [(k41BioLayout p).cmdLoopPc + 2#32] := by
      have hs := coreIoExec_cmv_clkRead (c := c1) (sh := sh1) (rd := .x11)
        k1 hnt hnp hd1 hw1 hg1 ho1 (by decide) (by decide)
      simpa only [c1, c2, hs1, hstep 2 2 (by decide) (by decide)] using hs
    -- Step 2: andi x12, x10, 255
    obtain ⟨d2, hd2, ho2, hs2, hw2, hg2⟩ := decode_cmdLoop_chk (sh := sh1) him (off := 4)
      (op := .ANDI .x12 .x10 (.int64 255)) (sz := 4) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c3 : BioCoreState :=
      { c2 with pc := (k41BioLayout p).cmdLoopPc + 8#32,
                regs := c2.regs.set .x12 (cmd.opcode.zeroExtend 32) }
    have h2 : CoreIoExec cid c2 sh1 [k2] c3 sh1 [] [(k41BioLayout p).cmdLoopPc + 4#32] := by
      have hx10 : c2.regs.get .x10 = cmd.word := rfl
      have hs := step_alu1 (c := c2) (sh := sh1) (rd := .x12) (rs := .x10)
        (f := fun x => x &&& (255 : Int64).toBitVec.setWidth 32) k2 hnt hnp hd2 hw2 hg2
        (by decide) (by decide) (by decide) (.inr (.inl ⟨255, ho2, rfl⟩))
      simpa only [c2, c3, hs2, hstep 4 4 (by decide) (by decide), hx10,
        show (255 : Int64).toBitVec.setWidth 32 = 255#32 from rfl, k41BioCmd_word_low8] using hs
    -- Step 3: c.swsp x11, 0(sp) -> word 756
    obtain ⟨d3, hd3, ho3, hs3, hw3, hg3⟩ := decode_cmdLoop_chk (sh := sh1) him (off := 8)
      (op := .SW .x11 ⟨.x2, .int64 0⟩) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let imA := (sh₀.imems.get cid).writeWord (BitVec.ofNat 10 756) startClk
    let sh2 : BioSharedState := { sh1 with imems := sh1.imems.set cid imA }
    let c4 : BioCoreState := { c3 with pc := (k41BioLayout p).cmdLoopPc + 10#32 }
    have h3 : CoreIoExec cid c3 sh1 [k3] c4 sh2 [] [(k41BioLayout p).cmdLoopPc + 8#32] := by
      have hsp3 : c3.regs.get .x2 = k41BioSpBase := hsp
      have hx11 : c3.regs.get .x11 = startClk := rfl
      have ha3 : (c3.regs.get .x2 + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c3.regs.get .x2 + (0 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp3]
        decide
      have hs := coreIoExec_sw_local (c := c3) (sh := sh1) k3 hnt hnp hd3 hw3 hg3 ho3
        (by decide) (by decide) ha3
      simpa only [c3, c4, hs3, hstep 8 2 (by decide) (by decide), hsp3, hx11, sh1, sh2, imA,
        show (k41BioSpBase + (0 : Int64).toBitVec.setWidth 32).toNat / 4 = 756 by decide] using hs
    have himA : ImemMatchesImage (sh2.imems.get cid) (k41BioImg p cid) := by
      simpa only [sh2, Vec4.get_set_same] using
        imemMatchesImage_writeWord_stack him (by decide) (by decide) startClk
    -- Step 4: c.srli x10, 8
    obtain ⟨d4, hd4, ho4, hs4, hw4, hg4⟩ := decode_cmdLoop_chk (sh := sh2) himA (off := 10)
      (op := .SRLI .x10 .x10 8) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c5 : BioCoreState :=
      { c4 with pc := (k41BioLayout p).cmdLoopPc + 12#32,
                regs := c4.regs.set .x10 (cmd.flags.zeroExtend 32) }
    have h4 : CoreIoExec cid c4 sh2 [k4] c5 sh2 [] [(k41BioLayout p).cmdLoopPc + 10#32] := by
      have hx10 : c4.regs.get .x10 = cmd.word := rfl
      have hs := step_alu1 (c := c4) (sh := sh2) (rd := .x10) (rs := .x10)
        (f := fun x => x >>> 8) k4 hnt hnp hd4 hw4 hg4
        (by decide) (by decide) (by decide) (.inr (.inr ⟨8, by decide, ho4, rfl⟩))
      simpa only [c4, c5, hs4, hstep 10 2 (by decide) (by decide), hx10,
        k41BioCmd_word_srli8] using hs
    -- Step 5: c.swsp x10, 4(sp) -> word 757
    obtain ⟨d5, hd5, ho5, hs5, hw5, hg5⟩ := decode_cmdLoop_chk (sh := sh2) himA (off := 12)
      (op := .SW .x10 ⟨.x2, .int64 4⟩) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let imB := imA.writeWord (BitVec.ofNat 10 757) (cmd.flags.zeroExtend 32)
    let sh3 : BioSharedState := { sh1 with imems := sh1.imems.set cid imB }
    let c6 : BioCoreState := { c5 with pc := (k41BioLayout p).cmdLoopPc + 14#32 }
    have h5 : CoreIoExec cid c5 sh2 [k5] c6 sh3 [] [(k41BioLayout p).cmdLoopPc + 12#32] := by
      have hsp5 : c5.regs.get .x2 = k41BioSpBase := hsp
      have hx10 : c5.regs.get .x10 = cmd.flags.zeroExtend 32 := rfl
      have ha5 : (c5.regs.get .x2 + (4 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c5.regs.get .x2 + (4 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp5]
        decide
      have hs := coreIoExec_sw_local (c := c5) (sh := sh2) k5 hnt hnp hd5 hw5 hg5 ho5
        (by decide) (by decide) ha5
      simpa only [c5, c6, hs5, hstep 12 2 (by decide) (by decide), hsp5, hx10, sh2, sh3, imB,
        Vec4.get_set_same, vec4_set_set_same,
        show (k41BioSpBase + (4 : Int64).toBitVec.setWidth 32).toNat / 4 = 757 by decide] using hs
    have himB : ImemMatchesImage (sh3.imems.get cid) (k41BioImg p cid) := by
      simpa only [sh3, Vec4.get_set_same] using
        imemMatchesImage_writeWord_stack
          (imemMatchesImage_writeWord_stack him (by decide) (by decide) startClk)
          (by decide) (by decide) (cmd.flags.zeroExtend 32)
    have hAll := h0.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
    refine ⟨c6, ?_, rfl, hnt, hnp, rfl, hsp, rfl, himB⟩
    have hgd : ([k0, k1, k2, k3, k4, k5] : List (BitVec 30)).getD 1 0#30 = k1 := rfl
    simpa only [hgd, List.append_nil, List.cons_append, List.nil_append] using hAll

/-! ## 3. Dispatch Branching (`CMD 5` `fo_ctrl` & `CMD 7` `halt` Trap) -/

/-- Helper: one `(BEQ not-taken; ADDI x12, x12, -1)` 2-step fallthrough in `.Lcmd_loop`,
flattening `regs.set .x12` to prevent nested `let` blowup! -/
private theorem dispatch_fallthrough_2 {p : MlKem1BioParam} {cid : CoreId}
    {c₀ : BioCoreState} {sh : BioSharedState} {off szB szA idx : Nat}
    {kB kA : BitVec 30} {v vNext : BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hnz : v ≠ 0#32) (hdecV : v + (-1 : Int64).toBitVec.setWidth 32 = vNext)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hoEv : off % 2 = 0) (hsbEv : szB % 2 = 0) (hsaEv : szA % 2 = 0)
    (hoFitB : off + 4 ≤ 64) (hoFitA : off + szB + 4 ≤ 64)
    (hchkB : checkSubInstr (subrCmdLoop64 p cid) off
      (.BEQ .x12 .x0 (.int64 (cmdBeqImm p idx))) szB = true)
    (hchkA : checkSubInstr (subrCmdLoop64 p cid) (off + szB)
      (.ADDI .x12 .x12 (.int64 (-1))) szA = true) :
    let b := (k41BioLayout p).cmdLoopPc
    CoreIoExec cid
      { c₀ with pc := b + BitVec.ofNat 32 off, regs := c₀.regs.set .x12 v } sh [kB, kA]
      { c₀ with pc := b + BitVec.ofNat 32 (off + szB + szA), regs := c₀.regs.set .x12 vNext }
      sh [] [b + BitVec.ofNat 32 off, b + BitVec.ofNat 32 (off + szB)] := by
  have hbEv : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
  obtain ⟨dB, hdB, hoB, hsB, hwB, hgB⟩ := decode_cmdLoop_chk him hoEv hoFitB hchkB
  let cStart : BioCoreState :=
    { c₀ with pc := (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off, regs := c₀.regs.set .x12 v }
  let cMid : BioCoreState :=
    { c₀ with pc := (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 (off + szB),
              regs := c₀.regs.set .x12 v }
  have hB : CoreIoExec cid cStart sh [kB] cMid sh []
      [(k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off] := by
    have hs := step_branch_zero (c := cStart) (sh := sh) (isEq := true) kB hnt hnp
      hdB hwB hgB hoB (by decide)
    simpa only [cStart, cMid, hsB, show (c₀.regs.set .x12 v).get .x12 = v from rfl, hnz, ↓reduceIte,
      pc_base_add_step hbEv off szB hoEv hsbEv] using hs
  obtain ⟨dA, hdA, hoA, hsA, hwA, hgA⟩ := decode_cmdLoop_chk him (by omega) hoFitA hchkA
  have hA : CoreIoExec cid cMid sh [kA]
      { c₀ with pc := (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 (off + szB + szA),
                regs := c₀.regs.set .x12 vNext }
      sh [] [(k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 (off + szB)] := by
    have hs := step_alu1 (c := cMid) (sh := sh) (rd := .x12) (rs := .x12)
      (f := fun x => x + (-1 : Int64).toBitVec.setWidth 32) kA hnt hnp hdA hwA hgA
      (by decide) (by decide) (by decide) (.inl ⟨-1, hoA, rfl⟩)
    simpa only [cMid, hsA, show (c₀.regs.set .x12 v).get .x12 = v from rfl, hdecV,
      bioRegs_set_x12_same, pc_base_add_step hbEv (off + szB) szA (by omega) hsaEv] using hs
  exact hB.trans hA

private theorem bioCoreState_eq_set_x12 {c : BioCoreState} {pc v : BitVec 32}
    (hpc : c.pc = pc) (hv : c.regs.get .x12 = v) :
    { c with pc := pc, regs := c.regs.set .x12 v } = c := by
  cases c with
  | mk cpc regs gm em tr pw =>
    cases regs
    simp only at hpc hv
    subst hpc
    subst hv
    rfl

/-- Executes the 11-step `.Lcmd_loop` dispatch chain (`+14..+48`) for `CMD 5` (`fo_ctrl`),
arriving at `(k41BioLayout p).doFoCtrlPc` across ALL 12 binaries! -/
theorem k41Bio_dispatch_fo_tail_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 11)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = (k41BioLayout p).cmdLoopPc + 14#32)
    (hx12 : c₀.regs.get .x12 = 5#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid)) :
    let b := (k41BioLayout p).cmdLoopPc
    ∃ c' : BioCoreState,
      CoreIoExec cid c₀ sh₀ clks c' sh₀ []
        [b + 14#32, b + 16#32, b + 18#32, b + 20#32, b + 24#32, b + 28#32,
         b + 32#32, b + 36#32, b + 40#32, b + 44#32, b + 48#32] ∧
      c'.pc = (k41BioLayout p).doFoCtrlPc ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.eventMask = c₀.eventMask ∧ c'.regs.get .sp = c₀.regs.get .sp := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
    have h01 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 14) (szB := 2) (szA := 2)
      (idx := 0) (kB := k0) (kA := k1) (v := 5#32) (vNext := 4#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h23 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 18) (szB := 2) (szA := 4)
      (idx := 1) (kB := k2) (kA := k3) (v := 4#32) (vNext := 3#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h45 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 24) (szB := 4) (szA := 4)
      (idx := 2) (kB := k4) (kA := k5) (v := 3#32) (vNext := 2#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h67 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 32) (szB := 4) (szA := 4)
      (idx := 3) (kB := k6) (kA := k7) (v := 2#32) (vNext := 1#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h89 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 40) (szB := 4) (szA := 4)
      (idx := 4) (kB := k8) (kA := k9) (v := 1#32) (vNext := 0#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c5 := { c₀ with pc := (k41BioLayout p).cmdLoopPc + 48#32, regs := c₀.regs.set .x12 0#32 }
    obtain ⟨d10, hd10, ho10, _, hw10, hg10⟩ := decode_cmdLoop_chk him (off := 48)
      (op := .BEQ .x12 .x0 (.int64 (cmdBeqImm p 5))) (sz := 4) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have htgt : ((((k41BioLayout p).cmdLoopPc + 48#32) &&& ~~~1#32) +
        (cmdBeqImm p 5).toBitVec.setWidth 32) &&& ~~~1#32 =
        (k41BioLayout p).doFoCtrlPc := by cases p <;> decide
    have h10 : CoreIoExec cid c5 sh₀ [k10] { c5 with pc := (k41BioLayout p).doFoCtrlPc }
        sh₀ [] [(k41BioLayout p).cmdLoopPc + 48#32] := by
      have hs := step_branch_zero (c := c5) (sh := sh₀) (isEq := true) k10 hnt hnp hd10 hw10 hg10
        ho10 (by decide)
      simpa only [c5, show (c₀.regs.set .x12 0#32).get .x12 = 0#32 from rfl,
        ↓reduceIte, htgt] using hs
    have h01' : CoreIoExec cid c₀ sh₀ [k0, k1]
        { c₀ with pc := (k41BioLayout p).cmdLoopPc + 18#32, regs := c₀.regs.set .x12 4#32 }
        sh₀ [] [(k41BioLayout p).cmdLoopPc + 14#32, (k41BioLayout p).cmdLoopPc + 16#32] := by
      simpa only [bioCoreState_eq_set_x12 hpc hx12] using h01
    have hAll := h01'.trans (h23.trans (h45.trans (h67.trans (h89.trans h10))))
    refine ⟨{ c5 with pc := (k41BioLayout p).doFoCtrlPc }, ?_, rfl, hnt, hnp, rfl, rfl⟩
    simpa only [List.append_nil, List.cons_append, List.nil_append] using hAll

/-- Executes the 14-step `.Lcmd_loop` dispatch + `.hword 0x0000` halt trap (`+14..+60`) for
`CMD 7` (`halt`), cleanly reaching `trapped = true` at `(k41BioLayout p).trapPc` across ALL 12
binaries! -/
theorem k41Bio_dispatch_halt_tail_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 14)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = (k41BioLayout p).cmdLoopPc + 14#32)
    (hx12 : c₀.regs.get .x12 = 7#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid)) :
    let b := (k41BioLayout p).cmdLoopPc
    ∃ c' : BioCoreState,
      CoreIoExec cid c₀ sh₀ clks c' sh₀ [.halt]
        [b + 14#32, b + 16#32, b + 18#32, b + 20#32, b + 24#32, b + 28#32,
         b + 32#32, b + 36#32, b + 40#32, b + 44#32, b + 48#32,
         b + 52#32, b + 56#32, b + 60#32] ∧
      c'.pc = (k41BioLayout p).trapPc ∧ c'.trapped = true ∧ c'.pendingWb = none := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13], _ =>
    have hbEv : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
    have h01 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 14) (szB := 2) (szA := 2)
      (idx := 0) (kB := k0) (kA := k1) (v := 7#32) (vNext := 6#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h23 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 18) (szB := 2) (szA := 4)
      (idx := 1) (kB := k2) (kA := k3) (v := 6#32) (vNext := 5#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h45 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 24) (szB := 4) (szA := 4)
      (idx := 2) (kB := k4) (kA := k5) (v := 5#32) (vNext := 4#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h67 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 32) (szB := 4) (szA := 4)
      (idx := 3) (kB := k6) (kA := k7) (v := 4#32) (vNext := 3#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h89 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 40) (szB := 4) (szA := 4)
      (idx := 4) (kB := k8) (kA := k9) (v := 3#32) (vNext := 2#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have h1011 := dispatch_fallthrough_2 (c₀ := c₀) (sh := sh₀) (off := 48) (szB := 4) (szA := 4)
      (idx := 5) (kB := k10) (kA := k11) (v := 2#32) (vNext := 1#32) hnt hnp (by decide) (by decide)
      him (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c6 := { c₀ with pc := (k41BioLayout p).cmdLoopPc + 56#32, regs := c₀.regs.set .x12 1#32 }
    obtain ⟨d12, hd12, ho12, hs12, hw12, hg12⟩ := decode_cmdLoop_chk him (off := 56)
      (op := .BEQ .x12 .x0 (.int64 (cmdBeqImm p 6))) (sz := 4) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c7 := { c6 with pc := (k41BioLayout p).cmdLoopPc + 60#32 }
    have h12 : CoreIoExec cid c6 sh₀ [k12] c7 sh₀ [] [(k41BioLayout p).cmdLoopPc + 56#32] := by
      have hs := step_branch_zero (c := c6) (sh := sh₀) (isEq := true) k12 hnt hnp hd12 hw12 hg12
        ho12 (by decide)
      simpa only [c6, c7, hs12, show (c₀.regs.set .x12 1#32).get .x12 = 1#32 from rfl,
        show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte,
        pc_base_add_step hbEv 56 4 (by decide) (by decide)] using hs
    have htrapDec : bioDecode (bioFetchHalf cid sh₀
          (((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32))
        (bioFetchWord32 cid sh₀ (((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32)) = none := by
      have hsub := (k41Bio_driver_subimages p cid).2.2.1
      have hsz : (subrCmdLoop64 p cid).size = 64 := by cases p <;> rfl
      have hfit : (k41BioLayout p).cmdLoopPc.toNat + (subrCmdLoop64 p cid).size ≤ 0x1000 := by
        rw [hsz]
        cases p <;> decide
      have hle64 : 60 + 4 ≤ (subrCmdLoop64 p cid).size := by
        rw [hsz]
        decide
      have hd := bioDecode_of_sub him hsub 60 (by omega) hle64 hfit
      have hnone : bioDecode (readU16LE (subrCmdLoop64 p cid) 60)
          (readU16LE (subrCmdLoop64 p cid) (60 + 2) ++
            readU16LE (subrCmdLoop64 p cid) 60) = none := by
        cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
      exact hd.trans hnone
    have h13 : CoreIoExec cid c7 sh₀ [k13] { c7 with trapped := true } sh₀ [.halt]
        [(k41BioLayout p).cmdLoopPc + 60#32] :=
      coreIoExec_halt_trap k13 hnt hnp htrapDec
    have h01' : CoreIoExec cid c₀ sh₀ [k0, k1]
        { c₀ with pc := (k41BioLayout p).cmdLoopPc + 18#32, regs := c₀.regs.set .x12 6#32 }
        sh₀ [] [(k41BioLayout p).cmdLoopPc + 14#32, (k41BioLayout p).cmdLoopPc + 16#32] := by
      simpa only [bioCoreState_eq_set_x12 hpc hx12] using h01
    have hAll := h01'.trans (h23.trans (h45.trans (h67.trans (h89.trans (h1011.trans
      (h12.trans h13))))))
    have htrPc : (k41BioLayout p).cmdLoopPc + 60#32 = (k41BioLayout p).trapPc := by
      cases p <;> decide
    refine ⟨{ c7 with trapped := true }, ?_, htrPc, rfl, hnp⟩
    simpa only [List.append_nil, List.cons_append, List.nil_append] using hAll

/-! ## 4. `CMD 5` (`fo_reset`) + `.Lcmd_done` → `evWaitPc p` (11 Steps, ALL 12 Binaries) -/

/-- Executes `.Ldo_fo_ctrl` (`flags = 0`) + `.Lcmd_done` (11 steps) across ALL 12 binaries:
writes `sp[8] := 0#32`, pushes `[0#32, clkDelta]` to private FIFO `cid`, arms
`eventMask = batch4FifoEmptyMask32 cid`, and parks at `pc = (k41BioLayout p).evWaitPc`! -/
theorem k41Bio_foReset_body_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (startClk : BitVec 32)
    (clks : List (BitVec 30)) (hclks : clks.length = 11)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = (k41BioLayout p).doFoCtrlPc) (hsp : c₀.regs.get .sp = k41BioSpBase)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hsp0 : (sh₀.imems.get cid).readWord (BitVec.ofNat 10 756) = startClk)
    (hsp4 : (sh₀.imems.get cid).readWord (BitVec.ofNat 10 757) = 0#32)
    (hcap : (sh₀.fifos.get cid).entries.length + 2 ≤ bioFifoDepth) :
    let endClk := (BitVec.ofNat 2 cid.val) ++ (clks.getD 5 0#30)
    let delta := endClk - startClk
    let f1 := ((sh₀.fifos.get cid).push 0#32).push delta
    let im' := (sh₀.imems.get cid).writeWord (BitVec.ofNat 10 758) 0#32
    let sh' := { sh₀ with fifos := sh₀.fifos.set cid f1, imems := sh₀.imems.set cid im' }
    ∃ c' : BioCoreState,
      CoreIoExec cid c₀ sh₀ clks c' sh'
        [.fifoPush cid 0#32, .clkRead endClk, .fifoPush cid delta]
        (k41BioFoResetBodyPcs p) ∧
      c'.pc = (k41BioLayout p).evWaitPc ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.eventMask = batch4FifoEmptyMask32 cid ∧
      ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
    have hfEv : (k41BioLayout p).doFoCtrlPc.toNat % 2 = 0 := by cases p <;> decide
    have hdEv : (k41BioLayout p).cmdDonePc.toNat % 2 = 0 := by cases p <;> decide
    -- Step 0: c.lwsp x10, 4(sp) (= 0#32)
    obtain ⟨d0, hd0, ho0, hs0, hw0, hg0⟩ := decode_foReset_chk him (off := 0)
      (op := .LW .x10 ⟨.x2, .int64 4⟩) (sz := 2) (by decide) (by decide)
      (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c1 : BioCoreState :=
      { c₀ with pc := (k41BioLayout p).doFoCtrlPc + 2#32, regs := c₀.regs.set .x10 0#32 }
    have h0 : CoreIoExec cid c₀ sh₀ [k0] c1 sh₀ [] [(k41BioLayout p).doFoCtrlPc] := by
      have hd0' : bioDecode (bioFetchHalf cid sh₀ (c₀.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₀ (c₀.pc &&& ~~~1#32)) = some d0 := by
        rw [hpc]
        simpa using hd0
      have ha0 : (c₀.regs.get .x2 + (4 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c₀.regs.get .x2 + (4 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp]
        decide
      have hs := coreIoExec_lw_local (c := c₀) (sh := sh₀) k0 hnt hnp hd0' hw0 hg0 ho0
        (by decide) (by decide) (by decide) ha0
      have hp0 := pc_even_step hfEv (by decide : (2#32 : BitVec 32).toNat % 2 = 0)
      simpa only [hpc, hs0, hp0, hsp,
        show (k41BioSpBase + (4 : Int64).toBitVec.setWidth 32).toNat / 4 = 757 by decide,
        hsp4, c1] using hs
    -- Step 1: c.bnez x10, +14 (not taken, x10 = 0)
    obtain ⟨d1, hd1, ho1, hs1, hw1, hg1⟩ := decode_foReset_chk him (off := 2)
      (op := .BNE .x10 .x0 (.int64 14)) (sz := 2) (by decide) (by decide)
      (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c2 : BioCoreState := { c1 with pc := (k41BioLayout p).doFoCtrlPc + 4#32 }
    have h1 : CoreIoExec cid c1 sh₀ [k1] c2 sh₀ [] [(k41BioLayout p).doFoCtrlPc + 2#32] := by
      have hs := step_branch_zero (c := c1) (sh := sh₀) (isEq := false) k1 hnt hnp hd1 hw1 hg1
        ho1 (by decide)
      simpa only [c1, c2, hs1, show c1.regs.get .x10 = 0#32 from rfl, Bool.false_eq_true, ne_eq,
        not_true_eq_false, ↓reduceIte, pc_base_add_step hfEv 2 2 (by decide) (by decide)] using hs
    -- Step 2: sw x0, 8(x2) -> word 758 := 0
    obtain ⟨d2, hd2, ho2, hs2, hw2, hg2⟩ := decode_foReset_chk him (off := 4)
      (op := .SW .x0 ⟨.x2, .int64 8⟩) (sz := 4) (by decide) (by decide)
      (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let im' := (sh₀.imems.get cid).writeWord (BitVec.ofNat 10 758) 0#32
    let sh1 : BioSharedState := { sh₀ with imems := sh₀.imems.set cid im' }
    let c3 : BioCoreState := { c2 with pc := (k41BioLayout p).doFoCtrlPc + 8#32 }
    have h2 : CoreIoExec cid c2 sh₀ [k2] c3 sh1 [] [(k41BioLayout p).doFoCtrlPc + 4#32] := by
      have hsp2 : c2.regs.get .x2 = k41BioSpBase := hsp
      have ha2 : (c2.regs.get .x2 + (8 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c2.regs.get .x2 + (8 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp2]
        decide
      have hs := coreIoExec_sw_local (c := c2) (sh := sh₀) k2 hnt hnp hd2 hw2 hg2 ho2
        (by decide) (by decide) ha2
      simpa only [c2, c3, hs2, pc_base_add_step hfEv 4 4 (by decide) (by decide), hsp2,
        BioRegs.get_x0, sh1, im',
        show (k41BioSpBase + (8 : Int64).toBitVec.setWidth 32).toNat / 4 = 758 by decide] using hs
    have him' : ImemMatchesImage (sh1.imems.get cid) (k41BioImg p cid) := by
      simpa only [sh1, Vec4.get_set_same] using
        imemMatchesImage_writeWord_stack him (by decide) (by decide) 0#32
    -- Step 3: addi x(16+c), x0, 0 -> fifoPush cid 0#32
    obtain ⟨d3, hd3, ho3, hs3, hw3, _⟩ := decode_foReset_chk (sh := sh1) him' (off := 8)
      (op := .ADDI (fifoReg cid) .x0 (.int64 0)) (sz := 4) (by decide) (by decide)
      (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hwF0 : (sh1.fifos.get cid).writable = true := by
      simp only [sh1, BioFifo.writable, decide_eq_true_eq]
      omega
    let fA := (sh₀.fifos.get cid).push 0#32
    let sh2 : BioSharedState := { sh1 with fifos := sh1.fifos.set cid fA }
    let c4 : BioCoreState := { c3 with pc := (k41BioLayout p).doFoCtrlPc + 12#32 }
    have h3 : CoreIoExec cid c3 sh1 [k3] c4 sh2 [.fifoPush cid 0#32]
        [(k41BioLayout p).doFoCtrlPc + 8#32] := by
      have hs := coreIoExec_fifoPush (c := c3) (sh := sh1) (fid := cid) (rs := .x0)
        k3 hnt hnp hd3 hw3 ho3 (by decide) hwF0
      simpa only [c3, c4, hs3, pc_base_add_step hfEv 8 4 (by decide) (by decide), BioRegs.get_x0,
        sh1, sh2, fA] using hs
    -- Step 4: j .Lcmd_done (+88)
    obtain ⟨d4, hd4, ho4, _, hw4, hg4⟩ := decode_foReset_chk (sh := sh2) him' (off := 12)
      (op := .JAL .x0 (.int64 88)) (sz := 4) (by decide) (by decide)
      (by rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hjd : ((((k41BioLayout p).doFoCtrlPc + 12#32) &&& ~~~1#32) +
        (88 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = (k41BioLayout p).cmdDonePc := by
      cases p <;> decide
    let c5 : BioCoreState := { c4 with pc := (k41BioLayout p).cmdDonePc }
    have h4 : CoreIoExec cid c4 sh2 [k4] c5 sh2 [] [(k41BioLayout p).doFoCtrlPc + 12#32] := by
      have hs := step_jal (c := c4) (sh := sh2) k4 hnt hnp hd4 hw4 hg4 ho4 (by decide)
      simpa only [c4, c5, hjd, ↓reduceIte] using hs
    -- Step 5: c.mv x10, x31 (clkRead endClk)
    let endClk := (BitVec.ofNat 2 cid.val) ++ k5
    obtain ⟨d5, hd5, ho5, hs5, hw5, hg5⟩ := decode_cmdDone_chk (sh := sh2) him' (off := 0)
      (op := .ADD .x10 .x0 .x31) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c6 : BioCoreState :=
      { c5 with pc := (k41BioLayout p).cmdDonePc + 2#32, regs := c5.regs.set .x10 endClk }
    have h5 : CoreIoExec cid c5 sh2 [k5] c6 sh2 [.clkRead endClk] [(k41BioLayout p).cmdDonePc] := by
      have hs := coreIoExec_cmv_clkRead (c := c5) (sh := sh2) (rd := .x10)
        k5 hnt hnp (by simpa using hd5) hw5 hg5 ho5 (by decide) (by decide)
      have hp5 := pc_even_step hdEv (by decide : (2#32 : BitVec 32).toNat % 2 = 0)
      simpa only [c5, c6, hs5, hp5] using hs
    -- Step 6: c.lwsp x11, 0(sp) (= startClk, unchanged by word 758 write!)
    obtain ⟨d6, hd6, ho6, hs6, hw6, hg6⟩ := decode_cmdDone_chk (sh := sh2) him' (off := 2)
      (op := .LW .x11 ⟨.x2, .int64 0⟩) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hsp0' : (sh2.imems.get cid).readWord (BitVec.ofNat 10 756) = startClk := by
      simp only [sh2, sh1, Vec4.get_set_same, im']
      rw [WordMem.readWord_writeWord_ne _ (by decide : BitVec.ofNat 10 758 ≠ BitVec.ofNat 10 756)]
      exact hsp0
    let c7 : BioCoreState :=
      { c6 with pc := (k41BioLayout p).cmdDonePc + 4#32, regs := c6.regs.set .x11 startClk }
    have h6 : CoreIoExec cid c6 sh2 [k6] c7 sh2 [] [(k41BioLayout p).cmdDonePc + 2#32] := by
      have hsp6 : c6.regs.get .x2 = k41BioSpBase := hsp
      have ha6 : (c6.regs.get .x2 + (0 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c6.regs.get .x2 + (0 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp6]
        decide
      have hs := coreIoExec_lw_local (c := c6) (sh := sh2) k6 hnt hnp hd6 hw6 hg6 ho6
        (by decide) (by decide) (by decide) ha6
      simpa only [c6, c7, hs6, pc_base_add_step hdEv 2 2 (by decide) (by decide), hsp6,
        show (k41BioSpBase + (0 : Int64).toBitVec.setWidth 32).toNat / 4 = 756 by decide,
        hsp0'] using hs
    -- Step 7: c.sub x10, x11 (delta := endClk - startClk)
    let delta := endClk - startClk
    obtain ⟨d7, hd7, ho7, hs7, hw7, hg7⟩ := decode_cmdDone_chk (sh := sh2) him' (off := 4)
      (op := .SUB .x10 .x10 .x11) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    let c8 : BioCoreState :=
      { c7 with pc := (k41BioLayout p).cmdDonePc + 6#32, regs := c7.regs.set .x10 delta }
    have h7 : CoreIoExec cid c7 sh2 [k7] c8 sh2 [] [(k41BioLayout p).cmdDonePc + 4#32] := by
      have hs := step_sub (c := c7) (sh := sh2) k7 hnt hnp hd7 hw7 hg7 ho7
        (by decide) (by decide) (by decide) (by decide)
      simpa only [c7, c8, hs7, pc_base_add_step hdEv 4 2 (by decide) (by decide),
        show c7.regs.get .x10 = endClk from rfl, show c7.regs.get .x11 = startClk from rfl] using hs
    -- Step 8: c.mv x(16+c), x10 (fifoPush cid delta)
    obtain ⟨d8, hd8, ho8, hs8, hw8, hg8⟩ := decode_cmdDone_chk (sh := sh2) him' (off := 6)
      (op := .ADD (fifoReg cid) .x0 .x10) (sz := 2) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hwF1 : (sh2.fifos.get cid).writable = true := by
      have hwOrig : (sh₀.fifos.get cid).writable = true := by
        simp only [BioFifo.writable, decide_eq_true_eq]
        omega
      have hlenA : fA.entries.length = (sh₀.fifos.get cid).entries.length + 1 := by
        simp only [fA, BioFifo.push, hwOrig, ↓reduceIte, List.length_append,
          List.length_cons, List.length_nil]
      simp only [sh2, Vec4.get_set_same, BioFifo.writable, decide_eq_true_eq, hlenA]
      omega
    let fB := fA.push delta
    let sh3 : BioSharedState :=
      { sh₀ with fifos := sh₀.fifos.set cid fB, imems := sh₀.imems.set cid im' }
    let c9 : BioCoreState := { c8 with pc := (k41BioLayout p).cmdDonePc + 8#32 }
    have h8 : CoreIoExec cid c8 sh2 [k8] c9 sh3 [.fifoPush cid delta]
        [(k41BioLayout p).cmdDonePc + 6#32] := by
      have hs := coreIoExec_cmv_fifoPush (c := c8) (sh := sh2) (fid := cid) (rs := .x10)
        k8 hnt hnp hd8 hw8 hg8 ho8 (by decide) hwF1
      simpa only [c8, c9, hs8, pc_base_add_step hdEv 6 2 (by decide) (by decide),
        show c8.regs.get .x10 = delta from rfl, sh2, sh1, sh3, fB, Vec4.get_set_same,
        vec4_set_set_same] using hs
    have him3 : ImemMatchesImage (sh3.imems.get cid) (k41BioImg p cid) := him'
    -- Step 9: lui x12, evHi (= batch4FifoEmptyMask32 cid)
    obtain ⟨d9, hd9, ho9, hs9, hw9, hg9⟩ := decode_cmdDone_chk (sh := sh3) him3 (off := 8)
      (op := .LUI .x12 (.int64 (cmdDoneEvLuiImm cid))) (sz := 4) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hmaskEq : (cmdDoneEvLuiImm cid).toBitVec.setWidth 32 <<< 12 =
        batch4FifoEmptyMask32 cid := by
      rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
    let c10 : BioCoreState :=
      { c9 with pc := (k41BioLayout p).cmdDonePc + 12#32,
                regs := c9.regs.set .x12 (batch4FifoEmptyMask32 cid) }
    have h9 : CoreIoExec cid c9 sh3 [k9] c10 sh3 [] [(k41BioLayout p).cmdDonePc + 8#32] := by
      have hs := step_lui (c := c9) (sh := sh3) k9 hnt hnp hd9 hw9 hg9 ho9 (by decide) (by decide)
      simpa only [c9, c10, hs9, pc_base_add_step hdEv 8 4 (by decide) (by decide), hmaskEq] using hs
    -- Step 10: addi x27, x12, 0 (setEvMask := batch4FifoEmptyMask32 cid)
    obtain ⟨d10, hd10, ho10, hs10, hw10, _⟩ := decode_cmdDone_chk (sh := sh3) him3 (off := 12)
      (op := .ADDI .x27 .x12 (.int64 0)) (sz := 4) (by decide) (by decide)
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hevPc : (k41BioLayout p).cmdDonePc + 16#32 = (k41BioLayout p).evWaitPc := by
      cases p <;> decide
    let c11 : BioCoreState :=
      { c10 with pc := (k41BioLayout p).evWaitPc, eventMask := batch4FifoEmptyMask32 cid }
    have h10 : CoreIoExec cid c10 sh3 [k10] c11 sh3 [] [(k41BioLayout p).cmdDonePc + 12#32] := by
      have hs := coreIoExec_setEvMask (c := c10) (sh := sh3) (rs := .x12)
        k10 hnt hnp hd10 hw10 ho10 (by decide)
      simpa only [c10, c11, hs10, pc_base_add_step hdEv 12 4 (by decide) (by decide), hevPc,
        show c10.regs.get .x12 = batch4FifoEmptyMask32 cid from rfl] using hs
    have hAll := h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans
      (h6.trans (h7.trans (h8.trans (h9.trans h10)))))))))
    have hgd5 : ([k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] : List (BitVec 30)).getD 5 0#30 =
        k5 := rfl
    refine ⟨c11, ?_, rfl, hnt, hnp, rfl, him3⟩
    simpa only [k41BioFoResetBodyPcs, hgd5, List.append_nil, List.cons_append, List.nil_append]
      using hAll

/-! ## 5. Complete From-Reset Sessions (`fo_reset` 40 steps & `halt` 32 steps) + `evWait` -/

/-- **Complete 40-Step From-Reset `fo_reset` `CoreIoExec` (ALL 12 `k4_1bio` Binaries):**
From reset (`pc = 0#32`, `trapped = false`, `pendingWb = none`) with `ImemMatchesImage` and
FIFO `cid` holding `[cmdFoResetWord]`, executes 40 steps through `_start`, `.Lcmd_loop`,
`CMD 5` (`fo_reset`), and `.Lcmd_done` to `pc = (k41BioLayout p).evWaitPc`:
- pushes exact `[0#32, clkDelta]` into FIFO `cid` (depth 2 ≤ 9),
- arms `eventMask = batch4FifoEmptyMask32 cid`,
- preserves `ImemMatchesImage`, and emits strictly `Batch4LaneOp cid` ops! -/
theorem k41Bio_foReset_full_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 40)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hfifo : (sh₀.fifos.get cid).entries = [cmdFoResetWord]) :
    let startClk := (BitVec.ofNat 2 cid.val) ++ (clks.getD 13 0#30)
    let endClk := (BitVec.ofNat 2 cid.val) ++ (clks.getD 34 0#30)
    let delta := endClk - startClk
    ∃ c' sh' ops,
      CoreIoExec cid c₀ sh₀ clks c' sh' ops (k41BioFoResetFullPcs p) ∧
      (∀ op ∈ ops, Batch4LaneOp cid op) ∧
      c'.pc = (k41BioLayout p).evWaitPc ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.eventMask = batch4FifoEmptyMask32 cid ∧
      ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) ∧
      (sh'.fifos.get cid).entries = [0#32, delta] := by
  let clksA := clks.take 12
  let clksB := (clks.drop 12).take 6
  let clksC := (clks.drop 18).take 11
  let clksD := clks.drop 29
  have hsplit : clks = clksA ++ clksB ++ clksC ++ clksD := by
    simp only [clksA, clksB, clksC, clksD]
    have h1 : clks.take 12 ++ clks.drop 12 = clks := List.take_append_drop 12 clks
    have h2 : (clks.drop 12).take 6 ++ (clks.drop 12).drop 6 = clks.drop 12 :=
      List.take_append_drop 6 _
    have h3 : (clks.drop 18).take 11 ++ (clks.drop 18).drop 11 = clks.drop 18 :=
      List.take_append_drop 11 _
    simp only [List.drop_drop] at h2 h3
    rw [List.append_assoc, List.append_assoc, h3, h2, h1]
  have hLA : clksA.length = 12 := by simp [clksA, hclks]
  have hLB : clksB.length = 6 := by simp [clksB, hclks]
  have hLC : clksC.length = 11 := by simp [clksC, hclks]
  have hLD : clksD.length = 11 := by simp [clksD, hclks]
  obtain ⟨c1, hA, hpc1, hnt1, hnp1, _, hsp1, _, him1⟩ :=
    k41Bio_prologue_exec p cid c₀ sh₀ clksA hLA hnt hnp hpc him
  obtain ⟨c2, hB, hpc2, hnt2, hnp2, _, hsp2, hx12, him2⟩ :=
    k41Bio_dispatch_prefix_exec p cid c1 _ (.foCtrl 0#24) [] clksB hLB hnt1 hnp1 hpc1 hsp1 him1
      hfifo
  have hx12' : c2.regs.get .x12 = 5#32 := by
    rw [hx12]
    decide
  obtain ⟨c3, hC, hpc3, hnt3, hnp3, _, hsp3⟩ :=
    k41Bio_dispatch_fo_tail_exec p cid c2 _ clksC hLC hnt2 hnp2 hpc2 hx12' him2
  have hcap3 : ((sh₀.fifos.set cid (sh₀.fifos.get cid).pop.2).get cid).entries.length + 2 ≤
      bioFifoDepth := by
    have he : (sh₀.fifos.get cid).pop.2.entries = [] := by
      cases hf : sh₀.fifos.get cid with
      | mk es lr =>
        simp only [hf] at hfifo
        simp [BioFifo.pop, hfifo]
    simp only [Vec4.get_set_same, he, List.length_nil]
    decide
  have hsp0 : (((sh₀.imems.set cid
      (((sh₀.imems.get cid).writeWord (BitVec.ofNat 10 764) k41BioQInv32).writeWord
        (BitVec.ofNat 10 758) 0#32)).get cid |>.writeWord (BitVec.ofNat 10 756)
      ((BitVec.ofNat 2 cid.val) ++ clksB.getD 1 0#30) |>.writeWord
      (BitVec.ofNat 10 757) ((0#24 : BitVec 24).zeroExtend 32))).readWord (BitVec.ofNat 10 756) =
      (BitVec.ofNat 2 cid.val) ++ clksB.getD 1 0#30 := by
    rw [WordMem.readWord_writeWord_ne _ (by decide : BitVec.ofNat 10 757 ≠ BitVec.ofNat 10 756),
      WordMem.readWord_writeWord_same]
  have hsp4 : (((sh₀.imems.set cid
      (((sh₀.imems.get cid).writeWord (BitVec.ofNat 10 764) k41BioQInv32).writeWord
        (BitVec.ofNat 10 758) 0#32)).get cid |>.writeWord (BitVec.ofNat 10 756)
      ((BitVec.ofNat 2 cid.val) ++ clksB.getD 1 0#30) |>.writeWord
      (BitVec.ofNat 10 757) ((0#24 : BitVec 24).zeroExtend 32))).readWord (BitVec.ofNat 10 757) =
      0#32 := by
    rw [WordMem.readWord_writeWord_same]
    rfl
  obtain ⟨c4, hD, hpc4, hnt4, hnp4, hev4, him4⟩ :=
    k41Bio_foReset_body_exec p cid c3 _ ((BitVec.ofNat 2 cid.val) ++ clksB.getD 1 0#30)
      clksD hLD hnt3 hnp3 hpc3 (hsp3.trans hsp2) him2
      (by simpa only [Vec4.get_set_same, K41BioCmd.flags] using hsp0)
      (by simpa only [Vec4.get_set_same, K41BioCmd.flags] using hsp4) hcap3
  have hAll := ((hA.trans hB).trans hC).trans hD
  have hk13 : clksB.getD 1 0#30 = clks.getD 13 0#30 := by
    simp only [clksB, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    have : 1 < 6 := by decide
    simp [this]
  have hk34 : clksD.getD 5 0#30 = clks.getD 34 0#30 := by
    simp only [clksD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hfOut : ((((sh₀.fifos.get cid).pop.2).push 0#32).push
      (((BitVec.ofNat 2 cid.val) ++ clksD.getD 5 0#30) -
        ((BitVec.ofNat 2 cid.val) ++ clksB.getD 1 0#30))).entries =
      [0#32, ((BitVec.ofNat 2 cid.val) ++ clks.getD 34 0#30) -
        ((BitVec.ofNat 2 cid.val) ++ clks.getD 13 0#30)] := by
    have he : (sh₀.fifos.get cid).pop.2.entries = [] := by
      cases hf : sh₀.fifos.get cid with
      | mk es lr =>
        simp only [hf] at hfifo
        simp [BioFifo.pop, hfifo]
    rw [hk13, hk34]
    simp [BioFifo.push, BioFifo.writable, bioFifoDepth, he]
  have hPcs : (k41BioProloguePcs ++
      [(k41BioLayout p).cmdLoopPc, (k41BioLayout p).cmdLoopPc + 2#32,
       (k41BioLayout p).cmdLoopPc + 4#32, (k41BioLayout p).cmdLoopPc + 8#32,
       (k41BioLayout p).cmdLoopPc + 10#32, (k41BioLayout p).cmdLoopPc + 12#32]) ++
      [(k41BioLayout p).cmdLoopPc + 14#32, (k41BioLayout p).cmdLoopPc + 16#32,
       (k41BioLayout p).cmdLoopPc + 18#32, (k41BioLayout p).cmdLoopPc + 20#32,
       (k41BioLayout p).cmdLoopPc + 24#32, (k41BioLayout p).cmdLoopPc + 28#32,
       (k41BioLayout p).cmdLoopPc + 32#32, (k41BioLayout p).cmdLoopPc + 36#32,
       (k41BioLayout p).cmdLoopPc + 40#32, (k41BioLayout p).cmdLoopPc + 44#32,
       (k41BioLayout p).cmdLoopPc + 48#32] ++ k41BioFoResetBodyPcs p = k41BioFoResetFullPcs p := by
    simp only [k41BioFoResetFullPcs, k41BioDispatchFoPcs, List.append_assoc, List.cons_append,
      List.nil_append]
  rw [← hsplit, hPcs] at hAll
  refine ⟨c4, _, _, hAll, ?_, hpc4, hnt4, hnp4, hev4, him4, ?_⟩
  · intro op hop
    simp only [List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simpa only [Vec4.get_set_same, vec4_set_set_same] using hfOut

/-- **Complete 32-Step From-Reset `halt` `CoreIoExec` (ALL 12 Binaries, Arbitrary Flags):**
For ANY 24-bit `flags : BitVec 24`, executes 32 steps from `pc = 0#32` through `_start`,
`.Lcmd_loop`, and `.hword 0x0000` to clean `trapped = true` at `(k41BioLayout p).trapPc` with a
strictly `flags`-independent PC trace `k41BioHaltFullPcs p`! -/
theorem k41Bio_halt_full_exec (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid))
    (hfifo : (sh₀.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word]) :
    ∃ c' sh' ops,
      CoreIoExec cid c₀ sh₀ clks c' sh' ops (k41BioHaltFullPcs p) ∧
      (∀ op ∈ ops, Batch4LaneOp cid op) ∧
      c'.pc = (k41BioLayout p).trapPc ∧ c'.trapped = true ∧
      ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) ∧
      (sh'.fifos.get cid).entries = [] := by
  let clksA := clks.take 12
  let clksB := (clks.drop 12).take 6
  let clksC := clks.drop 18
  have hsplit : clks = clksA ++ clksB ++ clksC := by
    simp only [clksA, clksB, clksC]
    have h1 : clks.take 12 ++ clks.drop 12 = clks := List.take_append_drop 12 clks
    have h2 : (clks.drop 12).take 6 ++ (clks.drop 12).drop 6 = clks.drop 12 :=
      List.take_append_drop 6 _
    simp only [List.drop_drop] at h2
    rw [List.append_assoc, h2, h1]
  have hLA : clksA.length = 12 := by simp [clksA, hclks]
  have hLB : clksB.length = 6 := by simp [clksB, hclks]
  have hLC : clksC.length = 14 := by simp [clksC, hclks]
  obtain ⟨c1, hA, hpc1, hnt1, hnp1, _, hsp1, _, him1⟩ :=
    k41Bio_prologue_exec p cid c₀ sh₀ clksA hLA hnt hnp hpc him
  obtain ⟨c2, hB, hpc2, hnt2, hnp2, _, _, hx12, him2⟩ :=
    k41Bio_dispatch_prefix_exec p cid c1 _ (.halt 7#8 flags) [] clksB hLB hnt1 hnp1 hpc1 hsp1 him1
      hfifo
  have hx12' : c2.regs.get .x12 = 7#32 := by
    rw [hx12]
    change (7#8 : BitVec 8).zeroExtend 32 = 7#32
    decide
  obtain ⟨c3, hC, hpc3, htr3, _⟩ :=
    k41Bio_dispatch_halt_tail_exec p cid c2 _ clksC hLC hnt2 hnp2 hpc2 hx12' him2
  have hAll := (hA.trans hB).trans hC
  have he : (sh₀.fifos.get cid).pop.2.entries = [] := by
    cases hf : sh₀.fifos.get cid with
    | mk es lr =>
      simp only [hf] at hfifo
      simp [BioFifo.pop, hfifo]
  have hPcs : (k41BioProloguePcs ++
      [(k41BioLayout p).cmdLoopPc, (k41BioLayout p).cmdLoopPc + 2#32,
       (k41BioLayout p).cmdLoopPc + 4#32, (k41BioLayout p).cmdLoopPc + 8#32,
       (k41BioLayout p).cmdLoopPc + 10#32, (k41BioLayout p).cmdLoopPc + 12#32]) ++
      [(k41BioLayout p).cmdLoopPc + 14#32, (k41BioLayout p).cmdLoopPc + 16#32,
       (k41BioLayout p).cmdLoopPc + 18#32, (k41BioLayout p).cmdLoopPc + 20#32,
       (k41BioLayout p).cmdLoopPc + 24#32, (k41BioLayout p).cmdLoopPc + 28#32,
       (k41BioLayout p).cmdLoopPc + 32#32, (k41BioLayout p).cmdLoopPc + 36#32,
       (k41BioLayout p).cmdLoopPc + 40#32, (k41BioLayout p).cmdLoopPc + 44#32,
       (k41BioLayout p).cmdLoopPc + 48#32, (k41BioLayout p).cmdLoopPc + 52#32,
       (k41BioLayout p).cmdLoopPc + 56#32, (k41BioLayout p).cmdLoopPc + 60#32] =
      k41BioHaltFullPcs p := by
    simp only [k41BioHaltFullPcs, k41BioDispatchHaltPcs, k41BioDispatchFoPcs, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [← hsplit, hPcs] at hAll
  refine ⟨c3, _, _, hAll, ?_, hpc3, htr3, him2, by simpa [Vec4.get_set_same] using he⟩
  · intro op hop
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> trivial

/-- **Hardware FIFO-Empty `evWait` Stall at `evWaitPc p` (ALL 12 Binaries):**
While FIFO `cid` holds unread output (`entries ≠ []`, `entries.length < 16`) under
`sh.fifoEvents = batch4FifoEmptyCfg` and `c.eventMask = batch4FifoEmptyMask32 cid`,
`stepCore cid` cleanly stalls `(c, sh, .blocked .event)` with ZERO side effects! -/
theorem k41Bio_evWait_blocked (p : MlKem1BioParam) (cid : CoreId)
    (c : BioCoreState) (sh : BioSharedState) (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = (k41BioLayout p).evWaitPc)
    (hmask : c.eventMask = batch4FifoEmptyMask32 cid)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hcfg : sh.fifoEvents = batch4FifoEmptyCfg)
    (hne : (sh.fifos.get cid).entries ≠ [])
    (hcap : (sh.fifos.get cid).entries.length < 16) :
    stepCore cid c sh env = (c, sh, .blocked .event) := by
  obtain ⟨d, hd, ho, _, hw, _⟩ := decode_cmdDone_chk him (off := 16)
    (op := .ADD .x13 .x0 .x30) (sz := 2) (by decide) (by decide)
    (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
  have hpcEq : (k41BioLayout p).cmdDonePc + 16#32 = (k41BioLayout p).evWaitPc := by
    cases p <;> decide
  have hmNe : c.eventMask ≠ 0#32 := by
    rw [hmask]
    rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hbit := batch4_fifoEmpty_bit_iff sh cid hcfg hcap
  have hev0 : c.eventMask &&& sh.aggregatedEvents = 0#32 :=
    Classical.byContradiction fun hne0 => hne (hbit.mp (hmask ▸ hne0))
  have hd' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, ← hpcEq]
    exact hd
  exact stepCore_cmv_evWait_blocked env hnt hnp hd' hw ho hmNe hev0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
