/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01SlotOps
import Kraken.RISCV.Regs
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 0 & Core 1 `run_bc` Bytecode Interpreter (`Ecdsa4Bio.Core01PointOps`)

Verifies the compact RVC bytecode interpreter `run_bc` (`c0: 0x069c`, `c1: 0x0674`) **ONCE**
for both `p256_4core_c0` and `p256_4core_c1`: generic `c01_run_bc_io` handling ANY
`0xFFFF`-terminated 16-bit bytecode list `ops : List (BitVec 16)` in `.rodata` (covering
`bc_dbl`, `bc_mmadd`, `bc_xyzz_add`, `bc_e8_c0_p`, `bc_e8_c0_q`, `bc_e8_c0_x` in one shot).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 3. Generic `run_bc` Bytecode Interpreter (`c0: 0x069c`, `c1: 0x0674`) -/

/-- Entry offset of `run_bc` on Core 0 (`0x069c`) and Core 1 (`0x0674`). -/
def runBcBase (cid : CoreId) : Nat :=
  if cid.val = 0 then 0x69c else 0x674

/-- Decode a 16-bit bytecode instruction into `(opc, dst, a, b)`. -/
def decodeBcOp (w : BitVec 16) : Nat × Fin 8 × Fin 8 × Fin 8 :=
  ( (w.toNat >>> 12) % 4,
    ⟨(w.toNat >>> 8) % 8, Nat.mod_lt _ (by decide)⟩,
    ⟨(w.toNat >>> 4) % 8, Nat.mod_lt _ (by decide)⟩,
    ⟨w.toNat % 8, Nat.mod_lt _ (by decide)⟩ )

/-- Well-formedness of a bytecode op: `opc ∈ {0, 1, 2}` and all 3 slot indices `< 8` (bit 15 = 0).
-/
def bcOpValid (w : BitVec 16) : Bool :=
  let opc := w.toNat >>> 12
  let dst := (w.toNat >>> 8) % 16
  let a := (w.toNat >>> 4) % 16
  let b := w.toNat % 16
  decide (opc ≤ 2 ∧ dst < 8 ∧ a < 8 ∧ b < 8)

/-- Pure functional 8-slot bytecode evaluator matching `run_bc`. -/
def evalBcSlots : List (BitVec 16) → (Fin 8 → List (BitVec 32)) → (Fin 8 → List (BitVec 32))
  | [], s => s
  | w :: rest, s =>
    let (opc, dst, a, b) := decodeBcOp w
    evalBcSlots rest (slotsSet s dst (bcOpWords opc (s a) (s b)))

/-- Exact secret-independent PC trace of `run_bc` on bytecode list `ops`. -/
noncomputable def runBcLoopPcs (cid : CoreId) : List (BitVec 16) → List (BitVec 32)
  | [] =>
    let b := runBcBase cid
    ([0x0c, 0x0e, 0x12, 0x4c, 0x4e, 0x50]).map fun d => BitVec.ofNat 32 (b + d)
  | w :: rest =>
    let b := runBcBase cid
    let (opc, _, _, _) := decodeBcOp w
    let head := ([0x0c, 0x0e, 0x12, 0x16, 0x18, 0x1a, 0x1c, 0x20, 0x24, 0x26, 0x2a, 0x2e,
      0x30, 0x34, 0x36, 0x38, 0x3a]).map fun d => BitVec.ofNat 32 (b + d)
    let disp :=
      match opc with
      | 0 => [BitVec.ofNat 32 (b + 0x3c)] ++ bcOpPcs 0 ++ [BitVec.ofNat 32 (b + 0x3e)]
      | 1 => [BitVec.ofNat 32 (b + 0x40), BitVec.ofNat 32 (b + 0x42),
              BitVec.ofNat 32 (b + 0x48)] ++ bcOpPcs 1 ++ [BitVec.ofNat 32 (b + 0x4a)]
      | _ => [BitVec.ofNat 32 (b + 0x40), BitVec.ofNat 32 (b + 0x42),
              BitVec.ofNat 32 (b + 0x44)] ++ bcOpPcs 2 ++ [BitVec.ofNat 32 (b + 0x46)]
    head ++ disp ++ runBcLoopPcs cid rest

/-- Exact secret-independent PC trace of `run_bc` (prologue + loop + epilogue). -/
noncomputable def runBcPcs (cid : CoreId) (ops : List (BitVec 16)) : List (BitVec 32) :=
  let b := runBcBase cid
  ([0x00, 0x02, 0x04, 0x06, 0x08, 0x0a]).map (fun d => BitVec.ofNat 32 (b + d)) ++
  runBcLoopPcs cid ops

/-- Exact private-FIFO I/O trace of `run_bc` on bytecode list `ops`. -/
def runBcIoOps (fid : FifoId) : List (BitVec 16) → (Fin 8 → List (BitVec 32)) → List BioIoOp
  | [], _ => []
  | w :: rest, s =>
    let (opc, dst, a, b) := decodeBcOp w
    bcOpIoOps fid opc (s a) (s b) ++
      runBcIoOps fid rest (slotsSet s dst (bcOpWords opc (s a) (s b)))

private def runBcProInsns : List (Nat × Instr) :=
  [ (2, ⟨.LUI .a5 (.int64 1)⟩),
    (2, ⟨.ADD .a0 .a0 .a5⟩),
    (2, ⟨.ADDI .sp .sp (.int64 (-8))⟩),
    (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩),
    (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩),
    (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

private noncomputable def runBcHeadInsns : List (Nat × Instr) :=
  [ (2, ⟨.LW .a5 ⟨.sp, .int64 4⟩⟩),
    (4, ⟨.LH .a3 ⟨.a5, .int64 0⟩⟩) ]

private noncomputable def runBcDecInsns : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a5 .a5 (.int64 2)⟩),
    (2, ⟨.SW .a5 ⟨.sp, .int64 4⟩⟩),
    (2, ⟨.ADDI .a5 .sp (.int64 8)⟩),
    (4, ⟨.SRLI .a0 .a3 3⟩),
    (4, ⟨.ANDI .a0 .a0 (.int64 480)⟩),
    (2, ⟨.ADD .a0 .a0 .a5⟩),
    (4, ⟨.SLLI .a1 .a3 1⟩),
    (4, ⟨.ANDI .a1 .a1 (.int64 480)⟩),
    (2, ⟨.ADD .a1 .a1 .a5⟩),
    (4, ⟨.ANDI .a2 .a3 (.int64 15)⟩),
    (2, ⟨.SLLI .a2 .a2 5⟩),
    (2, ⟨.ADD .a2 .a2 .a5⟩),
    (2, ⟨.SRLI .a3 .a3 12⟩) ]

private noncomputable def runBcEpiInsns : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩),
    (2, ⟨.ADDI .sp .sp (.int64 8)⟩) ]

private def runBcPureOffs : List Nat :=
  [0x00, 0x02, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x12, 0x16, 0x18, 0x1a, 0x1c, 0x20, 0x24,
   0x26, 0x2a, 0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a, 0x3c, 0x3e, 0x40, 0x42, 0x44, 0x46, 0x48,
   0x4a, 0x4c, 0x4e, 0x50]

private theorem c01_runBc_checks {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) :
    let b := runBcBase cid
    let mulOff : Int64 := if cid.val = 0 then -1304 else -1264
    let subOff : Int64 := if cid.val = 0 then -1568 else -1528
    let addOff : Int64 := if cid.val = 0 then -1648 else -1608
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 b) runBcProInsns =
      true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x0c))
      runBcHeadInsns = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x12)) =
      some (4, ⟨.BLT .a3 .x0 (.int64 58)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x16))
      runBcDecInsns = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x3a)) =
      some (2, ⟨.BNE .a3 .x0 (.int64 6)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x3c)) =
      some (2, ⟨.JAL .ra (.int64 mulOff)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x3e)) =
      some (2, ⟨.JAL .x0 (.int64 (-50))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x40)) =
      some (2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x42)) =
      some (2, ⟨.BEQ .a3 .x0 (.int64 6)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x44)) =
      some (2, ⟨.JAL .ra (.int64 subOff)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x46)) =
      some (2, ⟨.JAL .x0 (.int64 (-58))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x48)) =
      some (2, ⟨.JAL .ra (.int64 addOff)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x4a)) =
      some (2, ⟨.JAL .x0 (.int64 (-62))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x4c))
      runBcEpiInsns = true ∧
    fetchDecode Config.rv32imc (c01TextBytes cid) 0#32 (pcAt 0#32 (b + 0x50)) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    (runBcPureOffs.map fun d => BitVec.ofNat 32 (b + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨c01_sl_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      c01_sl_of_half (by decide) (by decide +kernel),
      c01_fd_of_half (by decide) (by decide +kernel),
      by decide +kernel⟩

private theorem bcOp_bit_decode (w : BitVec 16) (hval : bcOpValid w = true) :
    let (opc, dst, a, b) := decodeBcOp w
    let w32 := w.signExtend 32
    w32.slt 0#32 = false ∧
    ((w32 >>> 3) &&& 480#32) = BitVec.ofNat 32 (32 * dst.val) ∧
    ((w32 <<< 1) &&& 480#32) = BitVec.ofNat 32 (32 * a.val) ∧
    ((w32 &&& 15#32) <<< 5) = BitVec.ofNat 32 (32 * b.val) ∧
    (w32 >>> 12) = BitVec.ofNat 32 opc ∧ opc ≤ 2 := by
  unfold bcOpValid at hval
  rw [decide_eq_true_eq] at hval
  rcases hval with ⟨hopc, hdst, ha, hb⟩
  unfold decodeBcOp
  have hwLt : w.toNat < 2 ^ 15 := by
    have := w.isLt
    omega
  have hw32 : (w.signExtend 32).toNat = w.toNat := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 32)]
    · rw [BitVec.msb_eq_decide]
      simp [hwLt]
  have hwEq : w.signExtend 32 = BitVec.ofNat 32 w.toNat :=
    BitVec.eq_of_toNat_eq (by rw [hw32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hAnd15 : ∀ n : Nat, (BitVec.ofNat 32 n &&& 15#32) = BitVec.ofNat 32 (n % 16) := fun n => by
    apply BitVec.eq_of_toNat_eq
    have h15 : (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    have hd : 2 ^ 4 ∣ 2 ^ 32 := by decide
    have hlt : n % 16 < 2 ^ 32 := by omega
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_of_lt hlt]
  have hAnd480 : ∀ n : Nat,
      (BitVec.ofNat 32 n &&& 480#32) = BitVec.ofNat 32 (32 * ((n / 32) % 16)) := fun n => by
    have h480 : (480#32 : BitVec 32) = 15#32 <<< 5 := rfl
    have hsh : (BitVec.ofNat 32 n &&& (15#32 <<< 5)) =
        ((BitVec.ofNat 32 n >>> 5) &&& 15#32) <<< 5 := by wnf_omega
    rw [h480, hsh]
    have hsr : BitVec.ofNat 32 n >>> 5 = BitVec.ofNat 32 ((n % 2 ^ 32) / 32) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [hsr, hAnd15]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hmod : (n % 4294967296) / 32 % 16 = (n / 32) % 16 := by omega
    have hpow : (2 ^ 32 : Nat) = 4294967296 := rfl
    rw [hpow, Nat.mod_eq_of_lt (by omega : n % 4294967296 / 32 % 16 < 4294967296), hmod]
    omega
  simp only [Nat.shiftRight_eq_div_pow] at hopc hdst ha
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [BitVec.slt_eq_decide]
    have h1 : (w.signExtend 32).toInt = (w.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, hw32, ite_eq_left (by omega)]
    rw [h1]; simp
  · rw [hwEq]
    have hsr : BitVec.ofNat 32 w.toNat >>> 3 = BitVec.ofNat 32 (w.toNat / 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [hsr, hAnd480]
    congr 1
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  · rw [hwEq]
    have hsl : BitVec.ofNat 32 w.toNat <<< 1 = BitVec.ofNat 32 (w.toNat * 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      omega
    rw [hsl, hAnd480]
    congr 1
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  · rw [hwEq, hAnd15]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hw32, Nat.shiftRight_eq_div_pow]
    omega

private theorem runBc_pure_sub {cid : CoreId} (hcid : cid = 0 ∨ cid = 1) (xs : List Nat)
    (hxs : ∀ d ∈ xs, d ∈ runBcPureOffs) :
    (xs.map fun d => BitVec.ofNat 32 (runBcBase cid + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
  have hpAll := (c01_runBc_checks hcid).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.all_eq_true]
  intro pc hpc
  rw [List.mem_map] at hpc
  rcases hpc with ⟨d, hd, rfl⟩
  exact (List.all_eq_true.mp hpAll) _ (List.mem_map.mpr ⟨d, hxs d hd, rfl⟩)

private theorem runBc_end_step {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {sp ra bcPtr st0 st1 st2 : BitVec 32} {sCur : Fin 8 → List (BitVec 32)} {Rext : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (hpc : ks.pc = pcAt 0#32 (runBcBase cid + 0x0c))
    (hspC : ks.data.regs.get .sp = sp + (-8#32))
    (halSp : isAligned .W32 sp = true) (halBcC : isAligned .W16 bcPtr = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmemC : ks.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp + (-4#32))) ⋆
      Slots8At sp sCur ⋆ HalfsAt bcPtr [0xFFFF#16] ⋆ Rext)
    (hfifC : (sh.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (runBcLoopPcs cid []).length →
        CoreIoExec cid c sh clks c' sh' [] (runBcLoopPcs cid [])) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks.data.dmem) ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  let b := runBcBase cid
  let sp' := sp + (-8#32)
  have hsp'p4 : sp' + 4#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have hsp'p8 : sp' + 8#32 = sp := by dsimp only [sp']; wnf_omega
  have halSp' : isAligned .W32 sp' = true := by
    have h8 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by dsimp only [sp']; congr 1
    rw [h8]; exact isAligned_w32_add halSp (2 ^ 32 - 8) (by decide)
  obtain ⟨_, hcHead, hfdBlt, _, _, _, _, _, _, _, _, _, _, hcEpi, hfdRet,
    _⟩ := c01_runBc_checks hcid
  let LEnd : LeakTrace 32 :=
    [ .fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
      .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16,
      .fetch (BitVec.ofNat 32 (b + 0x12)) 4, .branch true,
      .fetch (BitVec.ofNat 32 (b + 0x4c)) 2, .load sp' .W32,
      .fetch (BitVec.ofNat 32 (b + 0x4e)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x50)) 2, .jalr ra ]
  have hpcsEnd : fetchPcsOfLeak LEnd = runBcLoopPcs cid [] := by
    simp [LEnd, fetchPcsOfLeak, runBcLoopPcs, b]
  obtain ⟨c', sh', ks', hE, hrel', hP, hdom', hoff', hfif'⟩ :=
    step_pure_ev (L := LEnd) (pcs := runBcLoopPcs cid [])
      (P := fun ks' =>
        ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra)
      hrel hloc hpcsEnd (by
        dsimp only [runBcLoopPcs]; exact runBc_pure_sub hcid _ (by decide)) (by
        rcases hks : ks with ⟨⟨rfC, dmC, csrsC⟩, pcC⟩
        rw [hks] at hpc hspC hmemC
        dsimp only at hpc hspC hmemC
        subst hpc
        have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x12) ∧ st.ms.data.dmem = dmC ∧
              st.ms.data.regs.get .a3 = (0xFFFF#16 : BitVec 16).signExtend 32 ∧
              st.ms.data.regs.get .sp = sp' ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
                .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16])
            ⟨⟨⟨rfC, dmC, csrsC⟩, pcAt 0#32 (b + 0x0c)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcHead (by
            unfold runBcHeadInsns
            refine sl_lw (a := sp + (-4#32)) (v := bcPtr)
              (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt bcPtr [0xFFFF#16] ⋆ Rext)
              (by rw [hspC]; exact hsp'p4) (by ecancel)
              (hsp'p4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun r1 hr1 => ?_
            refine sl_lh (a := bcPtr) (v := 0xFFFF#16)
              (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Eq ((UInt32.ofBitVec bcPtr).At (sp + (-4#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt (bcPtr + 2#32) [] ⋆ Rext)
              (by rw [hr1, RegFile.get_set_same _ (by decide),
                show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
              (by unfold HalfsAt at hmemC; ecancel) halBcC fun r2 hr2 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_⟩
            · rw [hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hspC]
            · simp [b, Nat.add_assoc, BitVec.zero_add])
        refine eventually_trans _ _ _ _ h1 fun st ⟨hp, hdm, ha3, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp hdm ha3 hsp' hl
        rw [hp, hdm, hl]
        have hlt : (rf1.get .a3).slt (rf1.get .x0) = true := by
          rw [ha3, RegFile.get_x0]; decide
        refine byteStepCT_blt_step (tgtOff := b + 0x4c) hfdBlt
          (by rcases hcid with rfl | rfl <;> decide)
          (by rcases hcid with rfl | rfl <;> decide) (fun _ => ?_)
          (fun hf => by rw [hlt] at hf; cases hf)
        have h2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st2 => st2.ms.pc = pcAt 0#32 (b + 0x50) ∧ st2.ms.data.dmem = dmC ∧
              st2.ms.data.regs.get .sp = sp ∧ st2.ms.data.regs.get .ra = ra ∧
              st2.leak = [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
                .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16,
                .fetch (BitVec.ofNat 32 (b + 0x12)) 4, .branch true,
                .fetch (BitVec.ofNat 32 (b + 0x4c)) 2, .load sp' .W32,
                .fetch (BitVec.ofNat 32 (b + 0x4e)) 2])
            ⟨⟨⟨rf1, dmC, csrs1⟩, pcAt 0#32 (b + 0x4c)⟩,
              [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
                .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16] ++
              [.fetch (0#32 + BitVec.ofNat 32 (b + 0x12)) 4, .branch true]⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcEpi (by
            unfold runBcEpiInsns
            refine sl_lw (a := sp') (v := ra)
              (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec bcPtr).At (sp + (-4#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt bcPtr [0xFFFF#16] ⋆ Rext)
              (by
                rw [hsp', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
                BitVec.add_zero]) (by dsimp only [sp']; ecancel) halSp' fun r1 hr1 => ?_
            refine sl_addi (v := sp) (by
              rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp']; exact hsp'p8) fun r2 hr2 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_⟩
            · rw [hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · simp [b, Nat.add_assoc, BitVec.zero_add])
        refine eventually_trans _ _ _ _ h2 fun st2 ⟨hp2, hdm2, hsp2, hra2, hl2⟩ => ?_
        rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
        dsimp only at hp2 hdm2 hsp2 hra2 hl2
        rw [hp2, hdm2, hl2]
        refine byteStepCT_jr_done hfdRet hra2 hraEven ?_
        refine ⟨⟨rfl, rfl, hsp2, hra2⟩, ?_⟩
        simp [LEnd, b, BitVec.zero_add])
  rcases hP with ⟨hpc', hdm', hsp', hra'⟩
  exact ⟨c', sh', ks', hE, hrel', hpc', hdm', hsp', hra',
    by rw [hfif']; exact hfifC, fun _ _ => by rw [hfif'], hdom', hoff'⟩

private def runBcDispOffs (opc : Nat) : List Nat :=
  [0x0c, 0x0e, 0x12, 0x16, 0x18, 0x1a, 0x1c, 0x20, 0x24, 0x26, 0x2a, 0x2e,
   0x30, 0x34, 0x36, 0x38, 0x3a] ++
  match opc with
  | 0 => [0x3c]
  | 1 => [0x40, 0x42, 0x48]
  | _ => [0x40, 0x42, 0x44]

private def runBcRetOff (cid : CoreId) (opc : Nat) : Nat :=
  runBcBase cid + match opc with | 0 => 0x3e | 1 => 0x4a | _ => 0x46

private def runBcJmpImm (opc : Nat) : Int64 :=
  match opc with | 0 => -50 | 1 => -62 | _ => -58

private def runBcTailLeak (b opc : Nat) : LeakTrace 32 :=
  match opc with
  | 0 => [.fetch (BitVec.ofNat 32 (b + 0x3a)) 2, .branch false,
          .fetch (BitVec.ofNat 32 (b + 0x3c)) 2, .jump]
  | 1 => [.fetch (BitVec.ofNat 32 (b + 0x3a)) 2, .branch true,
          .fetch (BitVec.ofNat 32 (b + 0x40)) 2,
          .fetch (BitVec.ofNat 32 (b + 0x42)) 2, .branch true,
          .fetch (BitVec.ofNat 32 (b + 0x48)) 2, .jump]
  | _ => [.fetch (BitVec.ofNat 32 (b + 0x3a)) 2, .branch true,
          .fetch (BitVec.ofNat 32 (b + 0x40)) 2,
          .fetch (BitVec.ofNat 32 (b + 0x42)) 2, .branch false,
          .fetch (BitVec.ofNat 32 (b + 0x44)) 2, .jump]

private theorem runBc_disp_step {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {sp ra bcPtr st0 st1 st2 : BitVec 32} {w : BitVec 16} {rest : List (BitVec 16)}
    {sCur : Fin 8 → List (BitVec 32)} {Rext : Mem 32 → Prop}
    {opc : Nat} {dst a bIdx : Fin 8}
    (hrel : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks)
    (hloc : BioLocalSramDom ks.data.dmem)
    (hpc : ks.pc = pcAt 0#32 (runBcBase cid + 0x0c))
    (hwVal : bcOpValid w = true) (hdecW : decodeBcOp w = (opc, dst, a, bIdx))
    (hspC : ks.data.regs.get .sp = sp + (-8#32))
    (halSp : isAligned .W32 sp = true) (halBcC : isAligned .W16 bcPtr = true)
    (hmemC : ks.data.dmem =⋆
      Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp + (-4#32))) ⋆
      Slots8At sp sCur ⋆ HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext) :
    ∃ (cA : BioCoreState) (shA : BioSharedState) (ksA : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (runBcDispOffs opc).length →
        CoreIoExec cid c sh clks cA shA []
          ((runBcDispOffs opc).map fun d => BitVec.ofNat 32 (runBcBase cid + d))) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 cA shA ksA ∧
      ksA.pc = Int64.ofBitVec ((bcOpEntryPc opc).zeroExtend 64) ∧
      (ksA.data.dmem =⋆
        Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp + (-4#32))) ⋆
        Slots8At sp sCur ⋆ HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext) ∧
      ksA.data.regs.get .a0 = slotAddr sp dst ∧
      ksA.data.regs.get .a1 = slotAddr sp a ∧
      ksA.data.regs.get .a2 = slotAddr sp bIdx ∧
      ksA.data.regs.get .sp = sp + (-8#32) ∧
      ksA.data.regs.get .ra = BitVec.ofNat 32 (runBcRetOff cid opc) ∧
      (∀ addr : BitVec 32, addr ∈ ksA.data.dmem ↔ addr ∈ ks.data.dmem) ∧
      bioOffDmemPreserved cid ks.data.dmem sh shA ∧ shA.fifos = sh.fifos := by
  let b := runBcBase cid
  let sp' := sp + (-8#32)
  have hsp'p4 : sp' + 4#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have hsp'p8 : sp' + 8#32 = sp := by dsimp only [sp']; wnf_omega
  have halSp' : isAligned .W32 sp' = true := by
    have h8 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by dsimp only [sp']; congr 1
    rw [h8]; exact isAligned_w32_add halSp (2 ^ 32 - 8) (by decide)
  obtain ⟨_, hcHead, hfdBlt, hcDec, hfdBne, hfdMul, _, hfdSub1, hfdBeq,
      hfdSub, _, hfdAdd, _, _, _, _⟩ := c01_runBc_checks hcid
  have hDec := bcOp_bit_decode w hwVal
  rw [hdecW] at hDec
  rcases hDec with ⟨hSlt, hDstBit, hABit, hBBit, hOpcBit, hOpcLe⟩
  let LHead : LeakTrace 32 :=
    [ .fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
      .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16,
      .fetch (BitVec.ofNat 32 (b + 0x12)) 4, .branch false,
      .fetch (BitVec.ofNat 32 (b + 0x16)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x18)) 2, .store (sp + (-4#32)) .W32,
      .fetch (BitVec.ofNat 32 (b + 0x1a)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x1c)) 4, .fetch (BitVec.ofNat 32 (b + 0x20)) 4,
      .fetch (BitVec.ofNat 32 (b + 0x24)) 2, .fetch (BitVec.ofNat 32 (b + 0x26)) 4,
      .fetch (BitVec.ofNat 32 (b + 0x2a)) 4, .fetch (BitVec.ofNat 32 (b + 0x2e)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x30)) 4, .fetch (BitVec.ofNat 32 (b + 0x34)) 2,
      .fetch (BitVec.ofNat 32 (b + 0x36)) 2, .fetch (BitVec.ofNat 32 (b + 0x38)) 2 ]
  have hpcsDisp : fetchPcsOfLeak (LHead ++ runBcTailLeak b opc) =
      (runBcDispOffs opc).map fun d => BitVec.ofNat 32 (b + d) := by
    match opc, hOpcLe with
    | 0, _ | 1, _ | 2, _ =>
      simp [LHead, runBcTailLeak, runBcDispOffs, fetchPcsOfLeak, b]
  have hpPureDisp : ((runBcDispOffs opc).map fun d => BitVec.ofNat 32 (b + d)).all
      (checkPurePcAt (c01TextWords cid) 0#32) = true := by
    match opc, hOpcLe with
    | 0, _ => exact runBc_pure_sub hcid _ (by decide)
    | 1, _ => exact runBc_pure_sub hcid _ (by decide)
    | 2, _ => exact runBc_pure_sub hcid _ (by decide)
  obtain ⟨cA, shA, ksA, hEA, hrelA, hPA, hdomA, hoffA, hfifA⟩ :=
    step_pure_ev (L := LHead ++ runBcTailLeak b opc)
      (pcs := (runBcDispOffs opc).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks' =>
        ks'.pc = Int64.ofBitVec ((bcOpEntryPc opc).zeroExtend 64) ∧
        (ks'.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp + (-4#32))) ⋆
          Slots8At sp sCur ⋆ HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext) ∧
        ks'.data.regs.get .a0 = slotAddr sp dst ∧
        ks'.data.regs.get .a1 = slotAddr sp a ∧
        ks'.data.regs.get .a2 = slotAddr sp bIdx ∧
        ks'.data.regs.get .sp = sp' ∧
        ks'.data.regs.get .ra = BitVec.ofNat 32 (runBcRetOff cid opc))
      hrel hloc hpcsDisp hpPureDisp (by
        rcases hks : ks with ⟨⟨rfC, dmC, csrsC⟩, pcC⟩
        rw [hks] at hpc hspC hmemC
        dsimp only at hpc hspC hmemC
        subst hpc
        have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 (b + 0x12) ∧ st.ms.data.dmem = dmC ∧
              st.ms.data.regs.get .a3 = w.signExtend 32 ∧
              st.ms.data.regs.get .a5 = bcPtr ∧ st.ms.data.regs.get .sp = sp' ∧
              st.leak = [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
                .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16])
            ⟨⟨⟨rfC, dmC, csrsC⟩, pcAt 0#32 (b + 0x0c)⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcHead (by
            unfold runBcHeadInsns
            refine sl_lw (a := sp + (-4#32)) (v := bcPtr)
              (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext)
              (by rw [hspC]; exact hsp'p4) (by ecancel)
              (hsp'p4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun r1 hr1 => ?_
            refine sl_lh (a := bcPtr) (v := w)
              (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Eq ((UInt32.ofBitVec bcPtr).At (sp + (-4#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt (bcPtr + 2#32) (rest ++ [0xFFFF#16]) ⋆ Rext)
              (by rw [hr1, RegFile.get_set_same _ (by decide),
                show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
              (by rw [List.cons_append, HalfsAt] at hmemC; ecancel) halBcC fun r2 hr2 => ?_
            refine ⟨by congr 1, rfl, ?_, ?_, ?_, ?_⟩
            · rw [hr2, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_same _ (by decide)]
            · rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hspC]
            · simp [b, Nat.add_assoc, BitVec.zero_add])
        refine eventually_trans _ _ _ _ h1 fun st ⟨hp, hdm, ha3, ha5, hsp', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp hdm ha3 ha5 hsp' hl
        rw [hp, hdm, hl]
        have hSlt1 : (rf1.get .a3).slt (rf1.get .x0) = false := by
          rw [ha3, RegFile.get_x0]; exact hSlt
        refine byteStepCT_blt_step (tgtOff := b + 0x4c) hfdBlt
          (by rcases hcid with rfl | rfl <;> decide)
          (by rcases hcid with rfl | rfl <;> decide)
          (fun ht => by rw [hSlt1] at ht; cases ht) (fun _ => ?_)
        have h2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
            (fun ms2 => ms2.ms.pc = pcAt 0#32 (b + 0x3a) ∧
              (ms2.ms.data.dmem =⋆
                Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp + (-4#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext) ∧
              ms2.ms.data.regs.get .a0 = slotAddr sp dst ∧
              ms2.ms.data.regs.get .a1 = slotAddr sp a ∧
              ms2.ms.data.regs.get .a2 = slotAddr sp bIdx ∧
              ms2.ms.data.regs.get .a3 = BitVec.ofNat 32 opc ∧
              ms2.ms.data.regs.get .sp = sp' ∧ ms2.leak = LHead)
            ⟨⟨⟨rf1, dmC, csrs1⟩, pcAt 0#32 (b + 0x16)⟩,
              [.fetch (BitVec.ofNat 32 (b + 0x0c)) 2, .load (sp + (-4#32)) .W32,
                .fetch (BitVec.ofNat 32 (b + 0x0e)) 4, .load bcPtr .W16] ++
              [.fetch (0#32 + BitVec.ofNat 32 (b + 0x12)) 4, .branch false]⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcDec (by
            unfold runBcDecInsns
            refine sl_addi (v := bcPtr + 2#32) (by rw [ha5]; rfl) fun r1 hr1 => ?_
            refine sl_sw (a := sp + (-4#32)) (val := bcPtr + 2#32) (old := bcPtr)
              (R := Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
                Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
                Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
                Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
                Slots8At sp sCur ⋆ HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext)
              (by rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp']; exact hsp'p4)
              (by rw [hr1, RegFile.get_set_same _ (by decide)])
              (by ecancel) (hsp'p4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun dm2 hdm2 => ?_
            refine sl_addi (v := sp) (by
              rw [hr1, RegFile.get_set_of_ne _ (by decide), hsp']; exact hsp'p8) fun r2 hr2 => ?_
            have hr2a3 : r2.get .a3 = w.signExtend 32 := by
              rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), ha3]
            have hr2a5 : r2.get .a5 = sp := by rw [hr2, RegFile.get_set_same _ (by decide)]
            have hr2sp : r2.get .sp = sp' := by
              rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
                RegFile.get_set_of_ne _ (by decide), hsp']
            refine sl_srli (v := (w.signExtend 32) >>> 3) (by decide) (by rw [hr2a3]) fun r3 hr3 =>
              ?_
            refine sl_andi (v := BitVec.ofNat 32 (32 * dst.val)) (by
              rw [hr3, RegFile.get_set_same _ (by decide)]; exact hDstBit) fun r4 hr4 => ?_
            refine sl_add (v := slotAddr sp dst) (by
              rw [hr4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
                hr3, RegFile.get_set_of_ne _ (by decide), hr2a5, BitVec.add_comm]; rfl)
              fun r5 hr5 => ?_
            have hr5a0 : r5.get .a0 = slotAddr sp dst := by
              rw [hr5, RegFile.get_set_same _ (by decide)]
            have hr5o : ∀ r : Reg, r ≠ .a0 → r5.get r = r2.get r := fun r hr => by
              rw [hr5, RegFile.get_set_of_ne _ hr.symm, hr4, RegFile.get_set_of_ne _ hr.symm,
                hr3, RegFile.get_set_of_ne _ hr.symm]
            refine sl_slli (v := (w.signExtend 32) <<< 1) (by decide)
              (by rw [hr5o .a3 (by decide), hr2a3]) fun r6 hr6 => ?_
            refine sl_andi (v := BitVec.ofNat 32 (32 * a.val)) (by
              rw [hr6, RegFile.get_set_same _ (by decide)]; exact hABit) fun r7 hr7 => ?_
            refine sl_add (v := slotAddr sp a) (by
              rw [hr7, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
                hr6, RegFile.get_set_of_ne _ (by decide), hr5o .a5 (by decide), hr2a5,
                BitVec.add_comm]; rfl) fun r8 hr8 => ?_
            have hr8a1 : r8.get .a1 = slotAddr sp a := by
              rw [hr8, RegFile.get_set_same _ (by decide)]
            have hr8o : ∀ r : Reg, r ≠ .a1 → r8.get r = r5.get r := fun r hr => by
              rw [hr8, RegFile.get_set_of_ne _ hr.symm, hr7, RegFile.get_set_of_ne _ hr.symm,
                hr6, RegFile.get_set_of_ne _ hr.symm]
            refine sl_andi (v := (w.signExtend 32) &&& 15#32) (by
              rw [hr8o .a3 (by decide), hr5o .a3 (by decide), hr2a3]; rfl) fun r9 hr9 => ?_
            refine sl_slli (v := BitVec.ofNat 32 (32 * bIdx.val)) (by
              decide) (by
              rw [hr9, RegFile.get_set_same _ (by decide)]; exact hBBit) fun r10 hr10 => ?_
            refine sl_add (v := slotAddr sp bIdx) (by
              rw [hr10, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
                hr9, RegFile.get_set_of_ne _ (by decide), hr8o .a5 (by decide),
                hr5o .a5 (by decide), hr2a5, BitVec.add_comm]; rfl) fun r11 hr11 => ?_
            refine sl_srli (v := BitVec.ofNat 32 opc) (by
              decide) (by
              rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10,
                RegFile.get_set_of_ne _ (by decide),
                hr9, RegFile.get_set_of_ne _ (by decide), hr8o .a3 (by decide),
                hr5o .a3 (by decide), hr2a3]; exact hOpcBit) fun r12 hr12 => ?_
            refine ⟨by congr 1, by ecancel, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hr12, RegFile.get_set_of_ne _ (by decide), hr11,
                RegFile.get_set_of_ne _ (by decide),
                hr10, RegFile.get_set_of_ne _ (by decide), hr9, RegFile.get_set_of_ne _ (by decide),
                hr8o .a0 (by decide), hr5a0]
            · rw [hr12, RegFile.get_set_of_ne _ (by decide), hr11,
                RegFile.get_set_of_ne _ (by decide),
                hr10, RegFile.get_set_of_ne _ (by decide), hr9, RegFile.get_set_of_ne _ (by decide),
                hr8a1]
            · rw [hr12, RegFile.get_set_of_ne _ (by decide), hr11,
                RegFile.get_set_same _ (by decide)]
            · rw [hr12, RegFile.get_set_same _ (by decide)]
            · rw [hr12, RegFile.get_set_of_ne _ (by decide), hr11,
                RegFile.get_set_of_ne _ (by decide),
                hr10, RegFile.get_set_of_ne _ (by decide), hr9, RegFile.get_set_of_ne _ (by decide),
                hr8o .sp (by decide), hr5o .sp (by decide), hr2sp]
            · simp [LHead, b, Nat.add_assoc, BitVec.zero_add])
        refine eventually_trans _ _ _ _ h2 fun ms2 ⟨hp2, hdm2, ha02, ha12, ha22, ha32, hsp2,
          hl2⟩ => ?_
        rcases ms2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
        dsimp only at hp2 hdm2 ha02 ha12 ha22 ha32 hsp2 hl2
        rw [hp2, hl2]
        have hopc3 : opc = 0 ∨ opc = 1 ∨ opc = 2 := by omega
        rcases hopc3 with rfl | rfl | rfl
        · have heq0 : rf2.get .a3 = rf2.get .x0 := by rw [ha32, RegFile.get_x0]
          refine byteStepCT_bne_step (tgtOff := b + 0x40) hfdBne
            (by rcases hcid with rfl | rfl <;> decide)
            (by rcases hcid with rfl | rfl <;> decide)
            (fun hne => absurd heq0 hne) (fun _ => ?_)
          refine byteStepCT_jal_step (tgtOff := 0x1c0) hfdMul
            (by rcases hcid with rfl | rfl <;> decide) (by decide) ?_
          refine .done _ ⟨⟨by simp only [pcAt, bcOpEntryPc, BitVec.zero_add], hdm2,
            by rw [RegFile.get_set_of_ne _ (by decide), ha02],
            by rw [RegFile.get_set_of_ne _ (by decide), ha12],
            by rw [RegFile.get_set_of_ne _ (by decide), ha22],
            by rw [RegFile.get_set_of_ne _ (by decide), hsp2],
            by rw [RegFile.get_set_same _ (by decide)]; simp [runBcRetOff, b]⟩,
            by simp [runBcTailLeak, b, BitVec.zero_add]⟩
        · have hne0 : rf2.get .a3 ≠ rf2.get .x0 := by rw [ha32, RegFile.get_x0]; decide
          refine byteStepCT_bne_step (tgtOff := b + 0x40) hfdBne
            (by rcases hcid with rfl | rfl <;> decide)
            (by rcases hcid with rfl | rfl <;> decide) (fun _ => ?_)
            (fun heq => absurd heq hne0)
          have h3 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st3 => st3.ms.pc = pcAt 0#32 (b + 0x42) ∧
                st3.ms.data = ⟨rf2.set .a3 0#32, dm2, csrs2⟩ ∧
                st3.leak = LHead ++ [.fetch (BitVec.ofNat 32 (b + 0x3a)) 2, .branch true,
                  .fetch (BitVec.ofNat 32 (b + 0x40)) 2])
              ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 (b + 0x40)⟩,
                LHead ++ [.fetch (0#32 + BitVec.ofNat 32 (b + 0x3a)) 2, .branch true]⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc)
              (block := [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)])
              (by unfold checkStraightLineBlock; dsimp only [b]; rw [hfdSub1]; rfl)
              (sl_addi (v := 0#32) (by rw [ha32]; rfl) fun r' hr' => by
                rw [hr']; exact ⟨by congr 1, rfl, by simp [b, BitVec.zero_add]⟩)
          refine eventually_trans _ _ _ _ h3 fun st3 ⟨hp3, hd3, hl3⟩ => ?_
          rcases st3 with ⟨⟨d3, pc3⟩, tr3⟩
          dsimp only at hp3 hd3 hl3
          rw [hp3, hd3, hl3]
          have heq1 : (rf2.set .a3 0#32).get .a3 = (rf2.set .a3 0#32).get .x0 := by
            rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_x0]
          refine byteStepCT_beq_step (tgtOff := b + 0x48) hfdBeq
            (by rcases hcid with rfl | rfl <;> decide)
            (by rcases hcid with rfl | rfl <;> decide) (fun _ => ?_)
            (fun hne => absurd heq1 hne)
          refine byteStepCT_jal_step (tgtOff := 0x074) hfdAdd
            (by rcases hcid with rfl | rfl <;> decide) (by decide) ?_
          refine .done _ ⟨⟨by simp only [pcAt, bcOpEntryPc, BitVec.zero_add], hdm2,
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha02],
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha12],
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha22],
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2],
            by rw [RegFile.get_set_same _ (by decide)]; simp [runBcRetOff, b]⟩,
            by simp [runBcTailLeak, b, BitVec.zero_add]⟩
        · have hne0 : rf2.get .a3 ≠ rf2.get .x0 := by rw [ha32, RegFile.get_x0]; decide
          refine byteStepCT_bne_step (tgtOff := b + 0x40) hfdBne
            (by rcases hcid with rfl | rfl <;> decide)
            (by rcases hcid with rfl | rfl <;> decide) (fun _ => ?_)
            (fun heq => absurd heq hne0)
          have h3 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes cid) 0#32)
              (fun st3 => st3.ms.pc = pcAt 0#32 (b + 0x42) ∧
                st3.ms.data = ⟨rf2.set .a3 1#32, dm2, csrs2⟩ ∧
                st3.leak = LHead ++ [.fetch (BitVec.ofNat 32 (b + 0x3a)) 2, .branch true,
                  .fetch (BitVec.ofNat 32 (b + 0x40)) 2])
              ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 (b + 0x40)⟩,
                LHead ++ [.fetch (0#32 + BitVec.ofNat 32 (b + 0x3a)) 2, .branch true]⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc)
              (block := [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)])
              (by unfold checkStraightLineBlock; dsimp only [b]; rw [hfdSub1]; rfl)
              (sl_addi (v := 1#32) (by rw [ha32]; rfl) fun r' hr' => by
                rw [hr']; exact ⟨by congr 1, rfl, by simp [b, BitVec.zero_add]⟩)
          refine eventually_trans _ _ _ _ h3 fun st3 ⟨hp3, hd3, hl3⟩ => ?_
          rcases st3 with ⟨⟨d3, pc3⟩, tr3⟩
          dsimp only at hp3 hd3 hl3
          rw [hp3, hd3, hl3]
          have hne1 : (rf2.set .a3 1#32).get .a3 ≠ (rf2.set .a3 1#32).get .x0 := by
            rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
              RegFile.get_x0]; decide
          refine byteStepCT_beq_step (tgtOff := b + 0x48) hfdBeq
            (by rcases hcid with rfl | rfl <;> decide)
            (by rcases hcid with rfl | rfl <;> decide)
            (fun heq => absurd heq hne1) (fun _ => ?_)
          refine byteStepCT_jal_step (tgtOff := 0x0c0) hfdSub
            (by rcases hcid with rfl | rfl <;> decide) (by decide) ?_
          refine .done _ ⟨⟨by simp only [pcAt, bcOpEntryPc, BitVec.zero_add], hdm2,
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha02],
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha12],
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), ha22],
            by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp2],
            by rw [RegFile.get_set_same _ (by decide)]; simp [runBcRetOff, b]⟩,
            by simp [runBcTailLeak, b, BitVec.zero_add]⟩)
  rcases hPA with ⟨hpcA, hmemA, ha0A, ha1A, ha2A, hspA, hraA⟩
  exact ⟨cA, shA, ksA, fun clks hlen => hEA clks (by simpa using hlen), hrelA, hpcA, hmemA,
    ha0A, ha1A, ha2A, hspA, hraA, hdomA, hoffA, hfifA⟩

/-- **Generic `run_bc` (`c0: 0x069c`, `c1: 0x0674`) `CoreIoExec` + `BioKrakenRelScratch` Theorem.**
Executes ANY `0xFFFF`-terminated bytecode sequence `ops` in `.rodata` on the 8 XYZZ slots at
`[sp, sp + 256)`, using 20 bytes of scratch stack `[sp - 20, sp)`. -/
theorem c01_run_bc_io {cid : CoreId} (hcid : cid = 0 ∨ cid = 1)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {bcLo sp ra : BitVec 32} {ops : List (BitVec 16)}
    {s : Fin 8 → List (BitVec 32)}
    {stk0 stk1 stk2 stk3 stk4 : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (runBcBase cid))
    (hsWf : Slots8Wf s)
    (hopsValid : ops.all bcOpValid = true)
    (ha0 : ks₀.data.regs.get .a0 = bcLo)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (halBc : isAligned .W16 (bcLo + 0x1000#32) = true)
    (halSp : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
      Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
      Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
      Eq ((UInt32.ofBitVec stk3).At (sp + (-8#32))) ⋆
      Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
      Slots8At sp s ⋆ HalfsAt (bcLo + 0x1000#32) (ops ++ [0xFFFF#16]) ⋆ R)
    (hfifEmpty : (sh₀.fifos.get (c01PrivFifo cid)).entries = []) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (stk0' stk1' stk2' stk4' : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (runBcPcs cid ops).length →
        CoreIoExec cid c₀ sh₀ clks c' sh'
          (runBcIoOps (c01PrivFifo cid) ops s) (runBcPcs cid ops)) ∧
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        Eq ((UInt32.ofBitVec stk0').At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec stk1').At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec stk2').At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec stk4').At (sp + (-4#32))) ⋆
        Slots8At sp (evalBcSlots ops s) ⋆ HalfsAt (bcLo + 0x1000#32) (ops ++ [0xFFFF#16]) ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
      (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh₀.fifos.get f) ∧
      (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh' := by
  let b := runBcBase cid
  let sp' := sp + (-8#32)
  have hsp'12 : sp' + (-12#32) = sp + (-20#32) := by dsimp only [sp']; wnf_omega
  have hsp'8 : sp' + (-8#32) = sp + (-16#32) := by dsimp only [sp']; wnf_omega
  have hsp'4 : sp' + (-4#32) = sp + (-12#32) := by dsimp only [sp']; wnf_omega
  have hsp'p4 : sp' + 4#32 = sp + (-4#32) := by dsimp only [sp']; wnf_omega
  have halSp' : isAligned .W32 sp' = true := by
    have h8 : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by dsimp only [sp']; congr 1
    rw [h8]; exact isAligned_w32_add halSp (2 ^ 32 - 8) (by decide)
  obtain ⟨hcPro, _, _, _, _, _, hfdJmpM, _, _, _, hfdJmpS, _, hfdJmpA, _, _, _⟩ :=
    c01_runBc_checks hcid
  -- 1. Prologue (`b .. b + 0x0c`)
  let bcPtr0 := bcLo + 0x1000#32
  let LPro : LeakTrace 32 :=
    [ .fetch (BitVec.ofNat 32 b) 2, .fetch (BitVec.ofNat 32 (b + 2)) 2,
      .fetch (BitVec.ofNat 32 (b + 4)) 2,
      .fetch (BitVec.ofNat 32 (b + 6)) 2, .store sp' .W32,
      .fetch (BitVec.ofNat 32 (b + 8)) 2, .store (sp + (-4#32)) .W32,
      .fetch (BitVec.ofNat 32 (b + 10)) 2 ]
  have hpcsPro : fetchPcsOfLeak LPro =
      ([0x00, 0x02, 0x04, 0x06, 0x08, 0x0a]).map fun d => BitVec.ofNat 32 (b + d) := by
    simp [LPro, fetchPcsOfLeak]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hP1, hdom1, hoff1, hfif1⟩ :=
    step_pure_block (L := LPro)
      (pcs := ([0x00, 0x02, 0x04, 0x06, 0x08, 0x0a]).map fun d => BitVec.ofNat 32 (b + d))
      (P := fun ks =>
        ks.pc = pcAt 0#32 (b + 0x0c) ∧
        (ks.data.dmem =⋆
          Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec bcPtr0).At (sp + (-4#32))) ⋆
          Slots8At sp s ⋆ HalfsAt bcPtr0 (ops ++ [0xFFFF#16]) ⋆ R) ∧
        ks.data.regs.get .sp = sp')
      hrel₀ hlocal₀ hpcsPro (runBc_pure_sub hcid _ (by decide)) (by rw [hpc₀]; exact hcPro) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ ha0 hsp hra hmem
        dsimp only at hpc₀ ha0 hsp hra hmem
        subst hpc₀
        unfold runBcProInsns
        refine sl_lui (v := 0x1000#32) (by decide) fun r1 hr1 => ?_
        refine sl_add (v := bcPtr0) (by
          rw [hr1, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha0])
          fun r2 hr2 => ?_
        refine sl_addi (v := sp') (by
          rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
            hsp]; rfl) fun r3 hr3 => ?_
        refine sl_sw (a := sp') (val := ra) (old := stk3)
          (R := Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
            Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
            Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
            Eq ((UInt32.ofBitVec stk4).At (sp + (-4#32))) ⋆
            Slots8At sp s ⋆ HalfsAt bcPtr0 (ops ++ [0xFFFF#16]) ⋆ R)
          (by rw [hr3, RegFile.get_set_same _ (by decide),
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
          (by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
            RegFile.get_set_of_ne _ (by decide),
            hr1, RegFile.get_set_of_ne _ (by decide), hra])
          (by dsimp only [sp', bcPtr0]; ecancel) halSp' fun dm1 hdm1 => ?_
        refine sl_sw (a := sp + (-4#32)) (val := bcPtr0) (old := stk4)
          (R := Eq ((UInt32.ofBitVec stk0).At (sp + (-20#32))) ⋆
            Eq ((UInt32.ofBitVec stk1).At (sp + (-16#32))) ⋆
            Eq ((UInt32.ofBitVec stk2).At (sp + (-12#32))) ⋆
            Eq ((UInt32.ofBitVec ra).At sp') ⋆
            Slots8At sp s ⋆ HalfsAt bcPtr0 (ops ++ [0xFFFF#16]) ⋆ R)
          (by rw [hr3, RegFile.get_set_same _ (by decide)]; exact hsp'p4)
          (by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2,
            RegFile.get_set_same _ (by decide)])
          (by ecancel) (hsp'p4 ▸ isAligned_w32_add halSp' 4 (by decide)) fun dm2 hdm2 => ?_
        refine sl_addi (v := 0#32) (by rfl) fun r4 hr4 => ?_
        refine ⟨⟨by congr 1, by dsimp only [sp'] at hdm2; ecancel, ?_⟩, ?_⟩
        · rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide)]
        · simp [LPro, b, Nat.add_assoc, BitVec.zero_add])
  rcases hP1 with ⟨hpc1, hmem1, hsp1⟩
  have hlocal1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom1
  -- 2. Inductive loop lemma over `rem : List (BitVec 16)`
  have hLoop : ∀ (rem : List (BitVec 16)) (bcPtr : BitVec 32)
      (sCur : Fin 8 → List (BitVec 32)) (st0 st1 st2 : BitVec 32)
      (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (Rext : Mem 32 → Prop),
      BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c sh ks →
      BioLocalSramDom ks.data.dmem →
      ks.pc = pcAt 0#32 (b + 0x0c) →
      Slots8Wf sCur → rem.all bcOpValid = true →
      ks.data.regs.get .sp = sp' →
      isAligned .W16 bcPtr = true →
      (ks.data.dmem =⋆
        Eq ((UInt32.ofBitVec st0).At (sp + (-20#32))) ⋆
        Eq ((UInt32.ofBitVec st1).At (sp + (-16#32))) ⋆
        Eq ((UInt32.ofBitVec st2).At (sp + (-12#32))) ⋆
        Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
        Eq ((UInt32.ofBitVec bcPtr).At (sp + (-4#32))) ⋆
        Slots8At sp sCur ⋆ HalfsAt bcPtr (rem ++ [0xFFFF#16]) ⋆ Rext) →
      (sh.fifos.get (c01PrivFifo cid)).entries = [] →
      ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
        (st0' st1' st2' st4' : BitVec 32),
        (∀ clks : List (BitVec 30), clks.length = (runBcLoopPcs cid rem).length →
          CoreIoExec cid c sh clks c' sh'
            (runBcIoOps (c01PrivFifo cid) rem sCur) (runBcLoopPcs cid rem)) ∧
        BioKrakenRelScratch cid (c01TextBytes cid) 0#32 c' sh' ks' ∧
        ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (ks'.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0').At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec st1').At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec st2').At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec st4').At (sp + (-4#32))) ⋆
          Slots8At sp (evalBcSlots rem sCur) ⋆ HalfsAt bcPtr (rem ++ [0xFFFF#16]) ⋆ Rext) ∧
        ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
        (sh'.fifos.get (c01PrivFifo cid)).entries = [] ∧
        (∀ f : FifoId, f ≠ c01PrivFifo cid → sh'.fifos.get f = sh.fifos.get f) ∧
        (∀ addr : BitVec 32, addr ∈ ks'.data.dmem ↔ addr ∈ ks.data.dmem) ∧
        bioOffDmemPreserved cid ks.data.dmem sh sh' := by
    intro rem
    induction rem with
    | nil =>
      intro bcPtr sCur st0 st1 st2 c sh ks Rext hrel hloc hpc _ _ hspC halBcC hmemC hfifC
      obtain ⟨c', sh', ks', hE, hrel', hpc', hdm', hsp', hra', hfif', hfoth', hdom', hoff'⟩ :=
        runBc_end_step hcid hrel hloc hpc hspC halSp halBcC hraEven hmemC hfifC
      exact ⟨c', sh', ks', st0, st1, st2, bcPtr, hE, hrel', hpc', hdm' ▸ hmemC, hsp', hra',
        hfif', hfoth', hdom', hoff'⟩
    | cons w rest ih =>
      intro bcPtr sCur st0 st1 st2 c sh ks Rext hrel hloc hpc hsW hvalAll hspC halBcC hmemC hfifC
      simp only [List.all_cons, Bool.and_eq_true] at hvalAll
      obtain ⟨hwVal, hrestVal⟩ := hvalAll
      rcases hdecW : decodeBcOp w with ⟨opc, dst, a, bIdx⟩
      have hOpcLe : opc ≤ 2 := by
        have h := bcOp_bit_decode w hwVal
        rw [hdecW] at h
        exact h.2.2.2.2.2
      -- A. Decode + dispatch
      obtain ⟨cA, shA, ksA, hEA, hrelA, hpcA, hmemA, ha0A, ha1A, ha2A, hspA, hraA,
          hdomA, hoffA, hfifA⟩ :=
        runBc_disp_step hcid hrel hloc hpc hwVal hdecW hspC halSp halBcC hmemC
      have hlocalA : BioLocalSramDom ksA.data.dmem := bioLocalSramDom_of_iff hloc hdomA
      -- B. Execute field operation `opc`
      have hretEven : (BitVec.ofNat 32 (runBcRetOff cid opc)).getLsbD 0 = false := by
        match opc, hOpcLe with | 0, _ | 1, _ | 2, _ => rcases hcid with rfl | rfl <;> decide
      have hmemA' : ksA.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0).At (sp' + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec st1).At (sp' + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec st2).At (sp' + (-4#32))) ⋆
          Slots8At sp sCur ⋆
          (Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
            Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp + (-4#32))) ⋆
            HalfsAt bcPtr ((w :: rest) ++ [0xFFFF#16]) ⋆ Rext) := by
        rw [hsp'12, hsp'8, hsp'4]; ecancel
      obtain ⟨cB, shB, ksB, st0B, st1B, st2B, hEB, hrelB, hpcB, hmemB, _, hspB, _, hfifB, hfothB,
          hdomB, hoffB⟩ :=
        c01_slot_op_io hcid hrelA hlocalA hpcA hsW ha0A ha1A ha2A hspA hraA
          (hslotNe0 a) halSp halSp' hretEven hmemA' (by rw [hfifA]; exact hfifC)
      -- C. Loop back `j .Lbc_loop`
      have hJmpFd : fetchDecode Config.rv32imc (c01TextBytes cid) 0#32
            (pcAt 0#32 (runBcRetOff cid opc)) =
          some (2, ⟨.JAL .x0 (.int64 (runBcJmpImm opc))⟩) := by
        match opc, hOpcLe with
        | 0, _ => exact hfdJmpM
        | 1, _ => exact hfdJmpA
        | 2, _ => exact hfdJmpS
      obtain ⟨cC, shC, ksC, hEC, hrelC, hPC, hdomC, hoffC, hfifC'⟩ :=
        step_pure_ev (L := [.fetch (BitVec.ofNat 32 (runBcRetOff cid opc)) 2, .jump])
          (pcs := [BitVec.ofNat 32 (runBcRetOff cid opc)])
          (P := fun ks' => ks'.pc = pcAt 0#32 (b + 0x0c) ∧ ks'.data.dmem = ksB.data.dmem ∧
            ks'.data.regs.get .sp = sp')
          hrelB (bioLocalSramDom_of_iff hlocalA hdomB) (by rfl)
          (by match opc, hOpcLe with
            | 0, _ => exact runBc_pure_sub hcid [0x3e] (by decide)
            | 1, _ => exact runBc_pure_sub hcid [0x4a] (by decide)
            | 2, _ => exact runBc_pure_sub hcid [0x46] (by decide))
          (by
            rcases hksB : ksB with ⟨⟨rfB, dmB, csrsB⟩, pcB⟩
            rw [hksB] at hpcB hspB
            dsimp only at hpcB hspB
            have hpcB' : pcB = pcAt 0#32 (runBcRetOff cid opc) := by
              rw [hpcB]; unfold pcAt; rw [BitVec.zero_add]
            rw [hpcB']
            refine byteStepCT_jal_step (tgtOff := b + 0x0c) hJmpFd
              (by
                match opc, hOpcLe with
                | 0, _ | 1, _ | 2, _ => rcases hcid with rfl | rfl <;> decide)
              (by rcases hcid with rfl | rfl <;> decide) ?_
            refine .done _ ⟨⟨rfl, rfl, by rw [RegFile.set_x0]; exact hspB⟩,
              by simp [BitVec.zero_add]⟩)
      rcases hPC with ⟨hpcC, hdmC, hspC'⟩
      -- D. Inductive call on `rest`
      let sNext := slotsSet sCur dst (bcOpWords opc (sCur a) (sCur bIdx))
      have hmemC' : ksC.data.dmem =⋆
          Eq ((UInt32.ofBitVec st0B).At (sp + (-20#32))) ⋆
          Eq ((UInt32.ofBitVec st1B).At (sp + (-16#32))) ⋆
          Eq ((UInt32.ofBitVec st2B).At (sp + (-12#32))) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + (-8#32))) ⋆
          Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp + (-4#32))) ⋆
          Slots8At sp sNext ⋆ HalfsAt (bcPtr + 2#32) (rest ++ [0xFFFF#16]) ⋆
          (Eq ((UInt16.ofBitVec w).At bcPtr) ⋆ Rext) := by
        rw [hdmC]
        rw [hsp'12, hsp'8, hsp'4] at hmemB
        dsimp only [List.cons_append, HalfsAt, sNext] at hmemB ⊢
        ecancel
      obtain ⟨c', sh', ks', st0', st1', st2', st4', hER, hrel', hpc', hmem', hsp', hra',
          hfif', hfoth', hdom', hoff'⟩ :=
        ih (bcPtr + 2#32) sNext st0B st1B st2B cC shC ksC
          (Eq ((UInt16.ofBitVec w).At bcPtr) ⋆ Rext) hrelC
          (bioLocalSramDom_of_iff (bioLocalSramDom_of_iff hlocalA hdomB) hdomC) hpcC
          (slots8Wf_set hsW (bcOpWords_length opc (hsW a) (hsW bIdx))) hrestVal hspC'
          (isAligned_w16_add2 halBcC) hmemC' (by rw [hfifC']; exact hfifB)
      have hEA' : ∀ clks : List (BitVec 30),
          clks.length = ((runBcDispOffs opc).map fun d => BitVec.ofNat 32 (b + d)).length →
          CoreIoExec cid c sh clks cA shA []
            ((runBcDispOffs opc).map fun d => BitVec.ofNat 32 (b + d)) := fun clks hl =>
        hEA clks (by simpa using hl)
      have hEall := coreIoExec_forall_trans (coreIoExec_forall_trans
        (coreIoExec_forall_trans hEA' hEB) hEC) hER
      have hflt : ∀ {ca cb sha shb ops pcs},
          (∀ clks : List (BitVec 30), clks.length = pcs.length →
            CoreIoExec cid ca sha clks cb shb ops pcs) → shb.filter = sha.filter := fun h =>
        ((h (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1).trans
          (applyBioIoOps_filter _ _)
      have hdomAB : ∀ addr, addr ∈ ksB.data.dmem ↔ addr ∈ ks.data.dmem := fun addr =>
        (hdomB addr).trans (hdomA addr)
      have hdomAC : ∀ addr, addr ∈ ksC.data.dmem ↔ addr ∈ ks.data.dmem := fun addr =>
        (hdomC addr).trans (hdomAB addr)
      have hoffAll : bioOffDmemPreserved cid ks.data.dmem sh sh' :=
        bioOffDmemPreserved_trans hdomAC ((hflt hEC).trans ((hflt hEB).trans (hflt hEA')))
          (bioOffDmemPreserved_trans hdomAB ((hflt hEB).trans (hflt hEA'))
            (bioOffDmemPreserved_trans hdomA (hflt hEA') hoffA hoffB) hoffC) hoff'
      have hPcsEq : ((runBcDispOffs opc).map fun d => BitVec.ofNat 32 (b + d)) ++
          bcOpPcs opc ++ [BitVec.ofNat 32 (runBcRetOff cid opc)] ++ runBcLoopPcs cid rest =
          runBcLoopPcs cid (w :: rest) := by
        dsimp only [runBcLoopPcs]
        rw [hdecW]
        match opc, hOpcLe with
        | 0, _ | 1, _ | 2, _ =>
          simp [runBcDispOffs, runBcRetOff, b, List.append_assoc]
      refine ⟨c', sh', ks', st0', st1', st2', st4', ?_, hrel', hpc', ?_, hsp', hra', hfif',
        fun f hf => (hfoth' f hf).trans (by rw [hfifC', hfothB f hf, hfifA]),
        fun addr => (hdom' addr).trans (hdomAC addr), hoffAll⟩
      · intro clks hlen
        have hIoEq : [] ++ bcOpIoOps (c01PrivFifo cid) opc (sCur a) (sCur bIdx) ++ [] ++
            runBcIoOps (c01PrivFifo cid) rest sNext =
            runBcIoOps (c01PrivFifo cid) (w :: rest) sCur := by
          dsimp only [runBcIoOps, sNext]
          rw [hdecW]
          simp
        rw [← hIoEq, ← hPcsEq]
        exact hEall clks (by simpa only [List.append_assoc, ← hPcsEq] using hlen)
      · dsimp only [evalBcSlots, List.cons_append, HalfsAt]
        rw [hdecW]
        dsimp only [sNext] at hmem' ⊢
        ecancel
  -- 3. Combine prologue + loop
  obtain ⟨c', sh', ks', st0', st1', st2', st4', hEL, hrel', hpc', hmem', hsp', hra',
      hfif', hfoth', hdom', hoff'⟩ :=
    hLoop ops bcPtr0 s stk0 stk1 stk2 c1 sh1 ks1 R hrel1 hlocal1 hpc1 hsWf hopsValid hsp1
      halBc hmem1 (by rw [hfif1]; exact hfifEmpty)
  have hEall := coreIoExec_forall_trans hE1 hEL
  have hflt1 : sh1.filter = sh₀.filter :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.2.2.1
  refine ⟨c', sh', ks', st0', st1', st2', st4', ?_, hrel', hpc', hmem', hsp', hra', hfif',
    fun f hf => (hfoth' f hf).trans (by rw [hfif1]),
    fun addr => (hdom' addr).trans (hdom1 addr),
    bioOffDmemPreserved_trans hdom1 hflt1 hoff1 hoff'⟩
  simpa only [runBcPcs, b, List.nil_append] using hEall

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01
