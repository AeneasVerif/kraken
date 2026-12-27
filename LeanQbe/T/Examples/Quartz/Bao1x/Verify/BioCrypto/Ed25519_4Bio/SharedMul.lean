/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedMulCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SharedFifoAddSub
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Shared 4-Core `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` (`Ed25519_4Bio.SharedMul`)

Zero-Kraken-TCB verified `CoreIoExec` specifications across **all 4 cores**
(`c0 0x00fc`, `c1 0x00fc`, `c2 0x0250`, `c3 0x0020`), chaining `SharedMulCore.p1Loop7_exec_all`
and `SharedMulCore.p2Loop8_exec_all` with the shared peeled `j = 0` prologue and `.Lreduce512`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg)

@[expose] public section

/-! ## 1. Base Addresses & Exact IO Traces for `fe_mul`, `fe_sqr`, `fe_mul_a_fifo` -/

/-- Base PC of `fe_mul` for core `cid` (`0x00fc`, `0x00fc`, `0x0250`, `0x0020`). -/
def feMulBase (cid : CoreId) : Nat :=
  match cid.val with | 0 => 0x00fc | 1 => 0x00fc | 2 => 0x0250 | _ => 0x0020

/-- Base PC of `.Lreduce512` head (`mv gp, t0`) for core `cid`. -/
def redHeadBase (cid : CoreId) : Nat :=
  match cid.val with | 0 => 0x04b4 | 1 => 0x04b4 | 2 => 0x0604 | _ => 0x03d8

/-- Base PC of `RED_STEP_REG 4` (`mul a5, gp, s0`) for core `cid`. -/
def redRegBase (cid : CoreId) : Nat :=
  match cid.val with | 0 => 0x051c | 1 => 0x051c | 2 => 0x06b4 | _ => 0x0440

/-- `MUL_A_FIFO` FIFO id for Cores 0 (`x18=2`), 1 (`x19=3`), 3 (`x17=1`). -/
def mulAFifoId (cid : CoreId) : FifoId :=
  match cid.val with | 0 => 2 | 1 => 3 | _ => 1

/-- `MUL_A_FIFO_EV` 24-bit event mask for Cores 0 (`16`), 1 (`32`), 3 (`8`). -/
def mulAFifoEv (cid : CoreId) : BitVec 24 :=
  match cid.val with | 0 => 16#24 | 1 => 32#24 | _ => 8#24

/-- Exact pure-PC IO trace of `.Lreduce512 .. ret` for core `cid`. -/
def red512Tr (cid : CoreId) : List (BitVec 32 × BioIoOp) :=
  let hb := redHeadBase cid
  let rb := redRegBase cid
  let head := [0, 2, 4, 6, 8, 10, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48, 52]
  let mid : List Nat :=
    if cid = 2 then
      [56, 58, 60, 64, 68, 70, 72, 76, 80, 82, 84,
       86, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114,
       116, 118, 120, 124, 128, 130, 132, 136, 140, 142, 144,
       146, 148, 152, 156, 158, 160, 164, 166, 168, 172, 174]
    else
      [56, 58, 60] ++
        (List.replicate 4 [64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98, 100]).flatten
  let tail := [0, 4, 8, 10, 12, 16, 18, 20, 24, 26,
    28, 32, 36, 38, 40, 44, 46, 48, 52, 54,
    56, 60, 64, 66, 68, 72, 74, 76, 80, 82,
    84, 86, 88, 90]
  purePcs ((head ++ mid).map (fun o => BitVec.ofNat 32 (hb + o)) ++
    tail.map (fun o => BitVec.ofNat 32 (rb + o)))

end

/-! ## 2. Shared `.Lreduce512 .. ret` Across ALL 4 Cores -/

private theorem rvMulhu_eq_bv32Mulhu (a b : BitVec 32) :
    Kraken.RISCV.rvMulhu a b = bv32Mulhu a b := rfl

private theorem fin4_cases' (cid : CoreId) : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

private noncomputable def redHead1Ops (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b, .bin .add .x3 .x0 .x5, 2), (b + 2, .bin .add .x27 .x0 .x6, 2),
   (b + 4, .bin .add .x6 .x0 .x7, 2), (b + 6, .bin .add .x13 .x0 .x26, 2),
   (b + 8, .lw .x10 .x2 52, 2), (b + 10, .lw .x1 .x2 48, 2)]

private noncomputable def redHead2Ops (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 12, .imm .addi .x8 .x0 38, 4), (b + 16, .bin .mul .x15 .x13 .x8, 4),
   (b + 20, .bin .mulhu .x5 .x13 .x8, 4), (b + 24, .lw .x14 .x2 28, 2),
   (b + 26, .bin .add .x14 .x14 .x15, 2), (b + 28, .bin .sltu .x7 .x14 .x15, 4),
   (b + 32, .bin .add .x5 .x5 .x7, 2), (b + 34, .imm .slli .x5 .x5 1, 2)]

private noncomputable def redHead3Ops (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 36, .imm .srli .x13 .x14 31, 4), (b + 40, .bin .or .x5 .x5 .x13, 4),
   (b + 44, .imm .slli .x14 .x14 1, 2), (b + 46, .imm .addi .x15 .x0 19, 2),
   (b + 48, .imm .srli .x12 .x14 1, 4), (b + 52, .bin .mul .x5 .x5 .x15, 4)]

private noncomputable def red1xSetupOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 56, .bin .add .x11 .x0 .x2, 2), (b + 58, .bin .add .x13 .x0 .x10, 2),
   (b + 60, .imm .addi .x4 .x2 16, 4)]

private noncomputable def red1xAOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 64, .lw .x15 .x11 32, 2), (b + 66, .lw .x14 .x11 0, 2),
   (b + 68, .bin .mul .x7 .x15 .x8, 4), (b + 72, .bin .mulhu .x9 .x15 .x8, 4),
   (b + 76, .bin .add .x7 .x7 .x5, 2), (b + 78, .bin .add .x14 .x14 .x7, 2),
   (b + 80, .bin .sltu .x5 .x7 .x5, 4)]

private noncomputable def red1xBOps (b : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(b + 84, .bin .sltu .x7 .x14 .x7, 4), (b + 88, .bin .add .x5 .x5 .x9, 2),
   (b + 90, .bin .add .x5 .x5 .x7, 2), (b + 92, .sw .x14 .x13 0, 2),
   (b + 94, .imm .addi .x11 .x11 4, 2), (b + 96, .imm .addi .x13 .x13 4, 2),
   (b + 98, .nop, 2)]

private noncomputable def redAOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 (ofs + 32), 2), (pc + 2, .lw .x14 .x2 ofs, 2),
   (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
   (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
   (pc + 28, .sw .x14 .x10 ofs, 2)]

private noncomputable def redBOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 (ofs + 32), 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
   (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 ofs, 2),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
   (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 ofs, 2),
   (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
   (pc + 28, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redRegOps (pc : Nat) (ofs : Int64) (reg : Kraken.RISCV.Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x15 reg .x8, 4), (pc + 4, .bin .mulhu .x9 reg .x8, 4),
   (pc + 8, .lw .x14 .x2 ofs, 2), (pc + 10, .bin .add .x15 .x15 .x5, 2),
   (pc + 12, .bin .sltu .x5 .x15 .x5, 4), (pc + 16, .bin .add .x14 .x14 .x15, 2),
   (pc + 18, .sw .x14 .x10 ofs, 2), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redTailOps (r : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(r + 84, .bin .add .x12 .x12 .x5, 2), (r + 86, .sw .x12 .x10 28, 2),
   (r + 88, .imm .addi .x2 .x2 64, 2)]

set_option maxRecDepth 2000 in
private theorem redHead_dec (cid : CoreId) :
    let hb := redHeadBase cid
    let rb := redRegBase cid
    decodeSLBlock4 cid hb 6 = some (redHead1Ops hb) ∧
    decodeSLBlock4 cid (hb + 12) 8 = some (redHead2Ops hb) ∧
    decodeSLBlock4 cid (hb + 36) 6 = some (redHead3Ops hb) ∧
    decodeSLBlock4 cid rb 10 = some (redRegOps rb 16 .x3) ∧
    decodeSLBlock4 cid (rb + 28) 10 = some (redRegOps (rb + 28) 20 .x27) ∧
    decodeSLBlock4 cid (rb + 56) 10 = some (redRegOps (rb + 56) 24 .x6) ∧
    decodeSLBlock4 cid (rb + 84) 3 = some (redTailOps rb) ∧
    checkJalr4At cid (rb + 90) .x1 = true := by
  rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2000 in
private theorem red1x_dec (cid : CoreId) (hne : cid ≠ 2) :
    let hb := redHeadBase cid
    decodeSLBlock4 cid (hb + 56) 3 = some (red1xSetupOps hb) ∧
    decodeSLBlock4 cid (hb + 64) 7 = some (red1xAOps hb) ∧
    decodeSLBlock4 cid (hb + 84) 7 = some (red1xBOps hb) ∧
    checkBranch4At cid (hb + 100) 1 .x11 .x4 (-36) 4 = true := by
  rcases fin4_cases' cid with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd rfl hne
  · exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 2000 in
private theorem redC2_dec :
    decodeSLBlock4 2 0x63c 11 = some (redAOps 0x63c 0) ∧
    decodeSLBlock4 2 0x65a 11 = some (redBOps 0x65a 4) ∧
    decodeSLBlock4 2 0x678 11 = some (redAOps 0x678 8) ∧
    decodeSLBlock4 2 0x696 11 = some (redBOps 0x696 12) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem redHead_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (redHeadBase cid))
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let hb := redHeadBase cid
    let outPtr := im0.readWord ((c0.regs.X2 + 52#32).extractLsb' 2 10)
    let retAddr := im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10)
    let t7 := im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)
    let t15 := c0.gpioMask
    let pLo := t15 * 38#32
    let pHi := bv32Mulhu t15 38#32
    let a4 := t7 + pLo
    let c0b : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
    let top := ((pHi + c0b) <<< 1) ||| a4.ushiftRight 31
    let a2 := (a4 <<< 1).ushiftRight 1
    let cin0 := top * 19#32
    ∃ cH : BioCoreState,
      CoreIoExec cid (purePcs ([0, 2, 4, 6, 8, 10, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40,
        44, 46, 48, 52].map fun o => BitVec.ofNat 32 (hb + o)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = cH ∧ im = im0) ∧
      cH.trapped = false ∧ cH.pendingWb = none ∧ cH.pc = BitVec.ofNat 32 (hb + 56) ∧
      cH.regs.X1 = retAddr ∧ cH.regs.X2 = c0.regs.X2 ∧ cH.regs.X3 = c0.regs.X5 ∧
      cH.regs.X5 = cin0 ∧ cH.regs.X6 = c0.regs.X7 ∧ cH.regs.X8 = 38#32 ∧
      cH.regs.X10 = outPtr ∧ cH.regs.X12 = a2 ∧ cH.eventMask = c0.regs.X6 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, t12, t13, t14, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    t15, em, tr, pw⟩
  dsimp only at hnt hnp hpc hspLo hspHi hspAl ⊢
  subst tr; subst pw; subst pc'
  have hdec := redHead_dec cid
  let hb := redHeadBase cid
  have h19 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h38 : (38 : Int64).toBitVec.setWidth 32 = 38#32 := by decide
  have h48 : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52 : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let outPtr := im0.readWord ((x2 + 52#32).extractLsb' 2 10)
  let retAddr := im0.readWord ((x2 + 48#32).extractLsb' 2 10)
  let t7 := im0.readWord ((x2 + 28#32).extractLsb' 2 10)
  have h1 := coreIoExec_of_slBlock4 cid 6 hb (redHead1Ops hb)
    ⟨BitVec.ofNat 32 hb, ⟨x1, x2, x3, x4, t12, t13, t14, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     t15, em, false, none⟩ im0 [] hdec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, redHead1Ops, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h52, h48]
      exact ⟨trivial, trivial, trivial, trivial,
        isLocalWordAddr_add (by omega) hspAl (by decide),
        isLocalWordAddr_add (by omega) hspAl (by decide), trivial⟩)
  dsimp only [evalSLBlock4, redHead1Ops, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at h1
  rcases h1 with ⟨hex1, _, _, _, _⟩
  have hpc12 : BitVec.ofNat 32 hb + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (hb + 12) := by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc12, h52, h48, BitVec.zero_add] at hex1
  let c1 : BioCoreState :=
    ⟨BitVec.ofNat 32 (hb + 12), ⟨retAddr, x2, t12, x4, t12, t14, t14, x8, x9, outPtr, x11, x12,
      t15, x14, x15⟩, t15, t13, false, none⟩
  have h2 := coreIoExec_of_slBlock4 cid 8 (hb + 12) (redHead2Ops hb) c1 im0 [] hdec.2.1 hload
    rfl rfl rfl (by
      dsimp only [SLBlock4Pre, redHead2Ops, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c1]
      rw [h28]
      exact ⟨trivial, trivial, trivial, isLocalWordAddr_add (by omega) hspAl (by decide),
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, redHead2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c1] at h2
  rcases h2 with ⟨hex2, _, _, _, _⟩
  have hpc36 : BitVec.ofNat 32 (hb + 12) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (hb + 36) := by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc36, h38, h28, BitVec.zero_add, rvMulhu_eq_bv32Mulhu,
    show (1 : Int64).toBitVec.toNat = 1 from rfl] at hex2
  let pLo := t15 * 38#32
  let pHi := bv32Mulhu t15 38#32
  let a4 := t7 + pLo
  let c0b : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
  let c2 : BioCoreState :=
    ⟨BitVec.ofNat 32 (hb + 36), ⟨retAddr, x2, t12, x4, (pHi + c0b) <<< 1, t14, c0b, 38#32, x9,
      outPtr, x11, x12, t15, a4, pLo⟩, t15, t13, false, none⟩
  have h3 := coreIoExec_of_slBlock4 cid 6 (hb + 36) (redHead3Ops hb) c2 im0 [] hdec.2.2.1 hload
    rfl rfl rfl (by dsimp only [SLBlock4Pre, redHead3Ops, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, redHead3Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c2] at h3
  rcases h3 with ⟨hex3, _, _, _, _⟩
  have hpc56 : BitVec.ofNat 32 (hb + 36) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (hb + 56) := by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide
  simp only [hpc56, h19, BitVec.zero_add,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl] at hex3
  let top := ((pHi + c0b) <<< 1) ||| a4.ushiftRight 31
  let cH : BioCoreState :=
    ⟨BitVec.ofNat 32 (hb + 56), ⟨retAddr, x2, t12, x4, top * 19#32, t14, c0b, 38#32, x9,
      outPtr, x11, (a4 <<< 1).ushiftRight 1, a4.ushiftRight 31, a4 <<< 1, 19#32⟩,
     t15, t13, false, none⟩
  have hcomp : CoreIoExec cid (purePcs ([0, 2, 4, 6, 8, 10, 12, 16, 20, 24, 26, 28, 32, 34, 36,
      40, 44, 46, 48, 52].map fun o => BitVec.ofNat 32 (hb + o)))
      (fun c im => c = ⟨BitVec.ofNat 32 hb, ⟨x1, x2, x3, x4, t12, t13, t14, x8, x9, x10, x11,
        x12, x13, x14, x15⟩, t15, em, false, none⟩ ∧ im = im0)
      (fun c im => c = cH ∧ im = im0) := by
    have h := (hex1.trans hex2).trans hex3
    have htr : [(BitVec.ofNat 32 hb, BioIoOp.pure), (BitVec.ofNat 32 (hb + 2), .pure),
        (BitVec.ofNat 32 (hb + 4), .pure), (BitVec.ofNat 32 (hb + 6), .pure),
        (BitVec.ofNat 32 (hb + 8), .pure), (BitVec.ofNat 32 (hb + 10), .pure)] ++
      [(BitVec.ofNat 32 (hb + 12), .pure), (BitVec.ofNat 32 (hb + 16), .pure),
        (BitVec.ofNat 32 (hb + 20), .pure), (BitVec.ofNat 32 (hb + 24), .pure),
        (BitVec.ofNat 32 (hb + 26), .pure), (BitVec.ofNat 32 (hb + 28), .pure),
        (BitVec.ofNat 32 (hb + 32), .pure), (BitVec.ofNat 32 (hb + 34), .pure)] ++
      [(BitVec.ofNat 32 (hb + 36), .pure), (BitVec.ofNat 32 (hb + 40), .pure),
        (BitVec.ofNat 32 (hb + 44), .pure), (BitVec.ofNat 32 (hb + 46), .pure),
        (BitVec.ofNat 32 (hb + 48), .pure), (BitVec.ofNat 32 (hb + 52), .pure)] =
      purePcs ([0, 2, 4, 6, 8, 10, 12, 16, 20, 24, 26, 28, 32, 34, 36,
        40, 44, 46, 48, 52].map fun o => BitVec.ofNat 32 (hb + o)) := by
      simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Nat.add_zero]
    rw [htr] at h
    exact h
  exact ⟨cH, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem red1xStep_exec (cid : CoreId) (hne : cid ≠ 2) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (redHeadBase cid + 64)) (h38 : c0.regs.X8 = 38#32)
    (hLo : isLocalWordAddr c0.regs.X11) (hHi : isLocalWordAddr (c0.regs.X11 + 32#32))
    (hOut : isCoreStackAddr cid c0.regs.X13) :
    let hb := redHeadBase cid
    let lo := im0.readWord (c0.regs.X11.extractLsb' 2 10)
    let hi := im0.readWord ((c0.regs.X11 + 32#32).extractLsb' 2 10)
    let st := red512Step lo hi c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (purePcs ([64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98,
        100].map fun o => BitVec.ofNat 32 (hb + o)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X13.extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (if (c0.regs.X11 + 4#32 != c0.regs.X4) then BitVec.ofNat 32 (hb + 64)
        else BitVec.ofNat 32 (hb + 104)) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X4 = c0.regs.X4 ∧ c1.regs.X5 = st.2 ∧ c1.regs.X6 = c0.regs.X6 ∧
      c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 + 4#32 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.regs.X13 = c0.regs.X13 + 4#32 ∧
      c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, cin, x6, x7, x8, x9, x10, a1, x12, a3, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h38 hLo hHi hOut ⊢
  subst tr; subst pw; subst pc'; subst x8
  have hdec := red1x_dec cid hne
  let hb := redHeadBase cid
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h32_64 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have hA := coreIoExec_of_slBlock4 cid 7 (hb + 64) (red1xAOps hb)
    ⟨BitVec.ofNat 32 (hb + 64), ⟨x1, x2, x3, x4, cin, x6, x7, 38#32, x9, x10, a1, x12, a3,
      x14, x15⟩, gm, em, false, none⟩ im0 [] hdec.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, red1xAOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      simp only [h32_64, h0_64, BitVec.add_zero]
      exact ⟨hHi, hLo, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, red1xAOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hA
  rcases hA with ⟨hexA, _, _, _, _⟩
  have hpc84 : BitVec.ofNat 32 (hb + 64) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (hb + 84) := by
    rcases fin4_cases' cid with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl hne
    · decide
  simp only [hpc84, h32_64, h0_64, BitVec.add_zero, rvMulhu_eq_bv32Mulhu] at hexA
  let lo := im0.readWord (a1.extractLsb' 2 10)
  let hi := im0.readWord ((a1 + 32#32).extractLsb' 2 10)
  let pLo := hi * 38#32
  let pHi := bv32Mulhu hi 38#32
  let t2 := pLo + cin
  let c1b : BitVec 32 := if t2.ult cin then 1#32 else 0#32
  let a4 := lo + t2
  let cA : BioCoreState :=
    ⟨BitVec.ofNat 32 (hb + 84), ⟨x1, x2, x3, x4, c1b, x6, t2, 38#32, pHi, x10, a1, x12, a3,
      a4, hi⟩, gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 cid 7 (hb + 84) (red1xBOps hb) cA im0 [] hdec.2.2.1 hload
    rfl rfl rfl (by
      dsimp only [SLBlock4Pre, red1xBOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cA]
      simp only [h0_64, BitVec.add_zero]
      exact ⟨trivial, trivial, trivial, hOut, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, red1xBOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cA] at hB
  rcases hB with ⟨hexB, hld1, _, _, _⟩
  have hpc100 : BitVec.ofNat 32 (hb + 84) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (hb + 100) := by
    rcases fin4_cases' cid with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl hne
    · decide
  simp only [hpc100, h0_64, h4_64, BitVec.add_zero] at hexB hld1
  let c2b : BitVec 32 := if a4.ult t2 then 1#32 else 0#32
  let im1 := im0.writeWord (a3.extractLsb' 2 10) a4
  let cB : BioCoreState :=
    ⟨BitVec.ofNat 32 (hb + 100), ⟨x1, x2, x3, x4, c1b + pHi + c2b, x6, c2b, 38#32, pHi, x10,
      a1 + 4#32, x12, a3 + 4#32, a4, hi⟩, gm, em, false, none⟩
  have hBr := coreIoExec_branch4_tgt cid (hb + 100) 1 .x11 .x4 (-36) 4
    (BitVec.ofNat 32 (hb + 64)) (BitVec.ofNat 32 (hb + 104)) cB im1 hdec.2.2.2
    (by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    (by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide)
    hld1 rfl rfl rfl
  have hcomp : CoreIoExec cid (purePcs ([64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98,
      100].map fun o => BitVec.ofNat 32 (hb + o)))
      (fun c im => c = ⟨BitVec.ofNat 32 (hb + 64), ⟨x1, x2, x3, x4, cin, x6, x7, 38#32, x9,
        x10, a1, x12, a3, x14, x15⟩, gm, em, false, none⟩ ∧ im = im0)
      (fun c im => c = { cB with pc := (if (a1 + 4#32 != x4) = true then
        BitVec.ofNat 32 (hb + 64) else BitVec.ofNat 32 (hb + 104)) } ∧ im = im1) := by
    have h := (hexA.trans hexB).trans hBr
    have htr : [(BitVec.ofNat 32 (hb + 64), BioIoOp.pure), (BitVec.ofNat 32 (hb + 66), .pure),
        (BitVec.ofNat 32 (hb + 68), .pure), (BitVec.ofNat 32 (hb + 72), .pure),
        (BitVec.ofNat 32 (hb + 76), .pure), (BitVec.ofNat 32 (hb + 78), .pure),
        (BitVec.ofNat 32 (hb + 80), .pure)] ++
      [(BitVec.ofNat 32 (hb + 84), .pure), (BitVec.ofNat 32 (hb + 88), .pure),
        (BitVec.ofNat 32 (hb + 90), .pure), (BitVec.ofNat 32 (hb + 92), .pure),
        (BitVec.ofNat 32 (hb + 94), .pure), (BitVec.ofNat 32 (hb + 96), .pure),
        (BitVec.ofNat 32 (hb + 98), .pure)] ++
      [(BitVec.ofNat 32 (hb + 100), .pure)] =
      purePcs ([64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98,
        100].map fun o => BitVec.ofNat 32 (hb + o)) := by
      simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [htr] at h
    exact h
  exact ⟨_, im1, hcomp, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem redMid1x_exec (cid : CoreId) (hne : cid ≠ 2) (cH : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : cH.trapped = false) (hnp : cH.pendingWb = none)
    (hpc : cH.pc = BitVec.ofNat 32 (redHeadBase cid + 56)) (h38 : cH.regs.X8 = 38#32)
    (hspLo : coreStackBase cid ≤ cH.regs.X2.toNat) (hspHi : cH.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : cH.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ cH.regs.X10.toNat) (hOutHi : cH.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : cH.regs.X10.toNat % 4 = 0)
    (hDisj : cH.regs.X2.toNat + 64 ≤ cH.regs.X10.toNat ∨
      cH.regs.X10.toNat + 32 ≤ cH.regs.X2.toNat) :
    let hb := redHeadBase cid
    let sp := cH.regs.X2
    let out := cH.regs.X10
    let st0 := red512Step (im0.readWord ((sp + 0#32).extractLsb' 2 10))
      (im0.readWord ((sp + 32#32).extractLsb' 2 10)) cH.regs.X5
    let st1 := red512Step (im0.readWord ((sp + 4#32).extractLsb' 2 10))
      (im0.readWord ((sp + 36#32).extractLsb' 2 10)) st0.2
    let st2 := red512Step (im0.readWord ((sp + 8#32).extractLsb' 2 10))
      (im0.readWord ((sp + 40#32).extractLsb' 2 10)) st1.2
    let st3 := red512Step (im0.readWord ((sp + 12#32).extractLsb' 2 10))
      (im0.readWord ((sp + 44#32).extractLsb' 2 10)) st2.2
    ∃ (cM : BioCoreState) (im4 : Imem),
      CoreIoExec cid (purePcs (([56, 58, 60] ++ (List.replicate 4 [64, 66, 68, 72, 76, 78, 80,
        84, 88, 90, 92, 94, 96, 98, 100]).flatten).map fun o => BitVec.ofNat 32 (hb + o)))
        (fun c im => c = cH ∧ im = im0) (fun c im => c = cM ∧ im = im4) ∧
      im4 = (((im0.writeWord ((out + 0#32).extractLsb' 2 10) st0.1).writeWord
        ((out + 4#32).extractLsb' 2 10) st1.1).writeWord
        ((out + 8#32).extractLsb' 2 10) st2.1).writeWord
        ((out + 12#32).extractLsb' 2 10) st3.1 ∧
      coreImemLoaded cid im4 ∧ cM.trapped = false ∧ cM.pendingWb = none ∧
      cM.pc = BitVec.ofNat 32 (redRegBase cid) ∧
      cM.regs.X1 = cH.regs.X1 ∧ cM.regs.X2 = sp ∧ cM.regs.X3 = cH.regs.X3 ∧
      cM.regs.X5 = st3.2 ∧ cM.regs.X6 = cH.regs.X6 ∧ cM.regs.X8 = 38#32 ∧
      cM.regs.X10 = out ∧ cM.regs.X12 = cH.regs.X12 ∧ cM.eventMask = cH.eventMask := by
  rcases cH with ⟨pc', ⟨x1, sp, x3, x4, cin, x6, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h38 hspLo hspHi hspAl hOutLo hOutHi hOutAl hDisj ⊢
  subst tr; subst pw; subst pc'; subst x8
  have hdec := red1x_dec cid hne
  let hb := redHeadBase cid
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hSetup := coreIoExec_of_slBlock4 cid 3 (hb + 56) (red1xSetupOps hb)
    ⟨BitVec.ofNat 32 (hb + 56), ⟨x1, sp, x3, x4, cin, x6, x7, 38#32, x9, out, x11, x12, x13,
      x14, x15⟩, gm, em, false, none⟩ im0 [] hdec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, red1xSetupOps, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, red1xSetupOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hSetup
  rcases hSetup with ⟨hexS, _, _, _, _⟩
  have hpc64 : BitVec.ofNat 32 (hb + 56) + 2#32 + 2#32 + 4#32 = BitVec.ofNat 32 (hb + 64) := by
    rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  simp only [hpc64, h16, BitVec.zero_add] at hexS
  let cS : BioCoreState :=
    ⟨BitVec.ofNat 32 (hb + 64), ⟨x1, sp, x3, sp + 16#32, cin, x6, x7, 38#32, x9, out, sp, x12,
      out, x14, x15⟩, gm, em, false, none⟩
  have hNoClob : ∀ (i j : Nat), i < 4 → j < 16 →
      (out + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (sp + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj =>
    writeWord_idx_ne (by omega) hOutAl (by omega) hspAl (by rcases hDisj with h | h <;> omega)
  have hneSp : ∀ k : Nat, k < 3 → ((sp + BitVec.ofNat 32 (4 * (k + 1))) != (sp + 16#32)) = true :=
    by
    intro k hk
    have hne' : sp + BitVec.ofNat 32 (4 * (k + 1)) ≠ sp + 16#32 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [bv32_add_k_toNat sp (4 * (k + 1)) (by omega), bv32_add_k_toNat sp 16 (by omega)] at ht
      omega
    exact bne_iff_ne.mpr hne'
  have hAdd : ∀ (p : BitVec 32) (k : Nat), p + BitVec.ofNat 32 (4 * k) + 4#32 =
      p + BitVec.ofNat 32 (4 * (k + 1)) := fun p k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 4 unrolled iterations via `red1xStep_exec`
  have hS0 := red1xStep_exec cid hne cS im0 hload rfl rfl rfl rfl
    (by
      dsimp only [cS]; simpa [BitVec.add_zero] using isLocalWordAddr_add (p := sp) (k := 0) (by
        omega) hspAl (by decide))
    (by dsimp only [cS]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by
      dsimp only [cS]; simpa [BitVec.add_zero] using isCoreStackAddr_add (p := out) (k :=
        0) hOutLo (by omega) hOutAl (by decide))
  rcases hS0 with ⟨c1, im1, he0, him1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x3, h1x4, h1x5, h1x6,
    h1x8, h1x10, h1x11, h1x12, h1x13, h1em⟩
  dsimp only [cS] at him1 hpc1 h1x1 h1x2 h1x3 h1x4 h1x5 h1x6 h1x10 h1x11 h1x12 h1x13 h1em
  rw [show (sp + 4#32 != sp + 16#32) = true from hneSp 0 (by decide)] at hpc1
  have hS1 := red1xStep_exec cid hne c1 im1 hld1 hnt1 hnp1 (by simpa using hpc1) h1x8
    (by rw [h1x11]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by
      rw [h1x11, BitVec.add_assoc, show (4#32 : BitVec 32) + 32#32 =
        36#32 from rfl]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by rw [h1x13]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS1 with ⟨c2, im2, he1, him2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x3, h2x4, h2x5, h2x6,
    h2x8, h2x10, h2x11, h2x12, h2x13, h2em⟩
  simp only [h1x11, h1x13, h1x4, h1x5,
    show sp + 4#32 + 4#32 = sp + 8#32 from by rw [BitVec.add_assoc]; rfl,
    show out + 4#32 + 4#32 = out + 8#32 from by rw [BitVec.add_assoc]; rfl,
    show sp + 4#32 + 32#32 = sp + 36#32 from by rw [BitVec.add_assoc]; rfl,
    show (sp + 8#32 != sp + 16#32) = true from hneSp 1 (by decide)] at him2 hpc2 h2x5 h2x11 h2x13
  have hS2 := red1xStep_exec cid hne c2 im2 hld2 hnt2 hnp2 (by simpa using hpc2) h2x8
    (by rw [h2x11]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by
      rw [h2x11, BitVec.add_assoc, show (8#32 : BitVec 32) + 32#32 =
        40#32 from rfl]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by rw [h2x13]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS2 with ⟨c3, im3, he2, him3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x3, h3x4, h3x5, h3x6,
    h3x8, h3x10, h3x11, h3x12, h3x13, h3em⟩
  simp only [h2x11, h2x13, h2x4, h2x5, h1x4,
    show sp + 8#32 + 4#32 = sp + 12#32 from by rw [BitVec.add_assoc]; rfl,
    show out + 8#32 + 4#32 = out + 12#32 from by rw [BitVec.add_assoc]; rfl,
    show sp + 8#32 + 32#32 = sp + 40#32 from by rw [BitVec.add_assoc]; rfl,
    show (sp + 12#32 != sp + 16#32) = true from hneSp 2 (by decide)] at him3 hpc3 h3x5 h3x11 h3x13
  have hS3 := red1xStep_exec cid hne c3 im3 hld3 hnt3 hnp3 (by simpa using hpc3) h3x8
    (by rw [h3x11]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by
      rw [h3x11, BitVec.add_assoc, show (12#32 : BitVec 32) + 32#32 =
        44#32 from rfl]; exact isLocalWordAddr_add (by omega) hspAl (by decide))
    (by rw [h3x13]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS3 with ⟨c4, im4, he3, him4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x3, _, h4x5, h4x6,
    h4x8, h4x10, _, h4x12, _, h4em⟩
  simp only [h3x11, h3x13, h3x4, h3x5, h2x4, h1x4,
    show sp + 12#32 + 4#32 = sp + 16#32 from by rw [BitVec.add_assoc]; rfl,
    show sp + 12#32 + 32#32 = sp + 44#32 from by rw [BitVec.add_assoc]; rfl,
    show (sp + 16#32 != sp + 16#32) = false from bne_self_eq_false _] at him4 hpc4 h4x5
  -- Rewrite im1/im2/im3 reads of sp[1..3, 9..11] back to im0!
  have hspR : ∀ (k : Nat) (hk : k < 16),
      im1.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) ∧
      im2.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) ∧
      im3.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
    intro k hk
    have h0 := hNoClob 0 k (by decide) hk
    rw [show (4 * 0 : Nat) = 0 from rfl, BitVec.add_zero] at h0
    have h1 := hNoClob 1 k (by decide) hk
    have h2 := hNoClob 2 k (by decide) hk
    have hr1 : im1.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      rw [him1, readWord_writeWord_ite, beq_false_of_ne h0.symm]; rfl
    have hr2 : im2.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      rw [him2, readWord_writeWord_ite, beq_false_of_ne h1.symm]; exact hr1
    have hr3 : im3.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      rw [him3, readWord_writeWord_ite, beq_false_of_ne h2.symm]; exact hr2
    exact ⟨hr1, hr2, hr3⟩
  have hrbEq : BitVec.ofNat 32 (hb + 104) = BitVec.ofNat 32 (redRegBase cid) := by
    rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
  have hcomp : CoreIoExec cid (purePcs (([56, 58, 60] ++ (List.replicate 4 [64, 66, 68, 72, 76,
      78, 80, 84, 88, 90, 92, 94, 96, 98, 100]).flatten).map fun o => BitVec.ofNat 32 (hb + o)))
      (fun c im => c = ⟨BitVec.ofNat 32 (hb + 56), ⟨x1, sp, x3, x4, cin, x6, x7, 38#32, x9, out,
        x11, x12, x13, x14, x15⟩, gm, em, false, none⟩ ∧ im = im0)
      (fun c im => c = c4 ∧ im = im4) := by
    have h := hexS.trans (he0.trans (he1.trans (he2.trans he3)))
    dsimp only [hb] at h ⊢
    generalize [64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98, 100] = step at h ⊢
    have htr : [(BitVec.ofNat 32 (redHeadBase cid + 56), BioIoOp.pure),
        (BitVec.ofNat 32 (redHeadBase cid + 58), .pure),
        (BitVec.ofNat 32 (redHeadBase cid + 60), .pure)] ++
      (purePcs (step.map fun o => BitVec.ofNat 32 (redHeadBase cid + o)) ++
        (purePcs (step.map fun o => BitVec.ofNat 32 (redHeadBase cid + o)) ++
          (purePcs (step.map fun o => BitVec.ofNat 32 (redHeadBase cid + o)) ++
            purePcs (step.map fun o => BitVec.ofNat 32 (redHeadBase cid + o))))) =
      purePcs (([56, 58, 60] ++ (List.replicate 4 step).flatten).map fun o =>
        BitVec.ofNat 32 (redHeadBase cid + o)) := by
      simp only [purePcs, List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.map_append, List.map_cons, List.cons_append, List.nil_append]
    rw [htr] at h
    exact h
  have h1_1 : im1.readWord ((sp + 4#32).extractLsb' 2 10) =
    im0.readWord ((sp + 4#32).extractLsb' 2 10) := (hspR 1 (by decide)).1
  have h1_9 : im1.readWord ((sp + 36#32).extractLsb' 2 10) =
    im0.readWord ((sp + 36#32).extractLsb' 2 10) := (hspR 9 (by decide)).1
  have h2_2 : im2.readWord ((sp + 8#32).extractLsb' 2 10) =
    im0.readWord ((sp + 8#32).extractLsb' 2 10) := (hspR 2 (by decide)).2.1
  have h2_10 : im2.readWord ((sp + 40#32).extractLsb' 2 10) =
    im0.readWord ((sp + 40#32).extractLsb' 2 10) := (hspR 10 (by decide)).2.1
  have h3_3 : im3.readWord ((sp + 12#32).extractLsb' 2 10) =
    im0.readWord ((sp + 12#32).extractLsb' 2 10) := (hspR 3 (by decide)).2.2
  have h3_11 : im3.readWord ((sp + 44#32).extractLsb' 2 10) =
    im0.readWord ((sp + 44#32).extractLsb' 2 10) := (hspR 11 (by decide)).2.2
  simp only [h1_1, h1_9, h2_2, h2_10, h3_3, h3_11] at him2 him3 him4 h4x5
  refine ⟨c4, im4, hcomp, ?_, hld4, hnt4, hnp4, ?_,
    h4x1.trans (h3x1.trans (h2x1.trans h1x1)), h4x2.trans (h3x2.trans (h2x2.trans h1x2)),
    h4x3.trans (h3x3.trans (h2x3.trans h1x3)), ?_,
    h4x6.trans (h3x6.trans (h2x6.trans h1x6)), h4x8,
    h4x10.trans (h3x10.trans (h2x10.trans h1x10)),
    h4x12.trans (h3x12.trans (h2x12.trans h1x12)),
    h4em.trans (h3em.trans (h2em.trans h1em))⟩
  · simp only [him4, him3, him2, him1, BitVec.add_zero]
  · dsimp only [hb] at hrbEq
    simpa only [Bool.false_eq_true, ↓reduceIte, hrbEq] using hpc4
  · simpa only [BitVec.add_zero] using h4x5

private theorem redABStep_exec (isB : Bool) (pc : Nat) (ofs : Int64) (c0 : BioCoreState)
    (im0 : Imem)
    (hdec : decodeSLBlock4 2 pc 11 = some (if isB then redBOps pc ofs else redAOps pc ofs))
    (hpc30 : BitVec.ofNat 32 pc + 30#32 = BitVec.ofNat 32 (pc + 30))
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (h38 : c0.regs.X8 = 38#32)
    (hLo : isLocalWordAddr (c0.regs.X2 + ofs.toBitVec.setWidth 32))
    (hHi : isLocalWordAddr (c0.regs.X2 + (ofs + 32).toBitVec.setWidth 32))
    (hOut : isCoreStackAddr 2 (c0.regs.X10 + ofs.toBitVec.setWidth 32)) :
    let lo := im0.readWord ((c0.regs.X2 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let hi := im0.readWord ((c0.regs.X2 + (ofs + 32).toBitVec.setWidth 32).extractLsb' 2 10)
    let st := red512Step lo hi c0.regs.X5
    let ds := if isB then [0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28]
      else [0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28]
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (purePcs (ds.map fun d => BitVec.ofNat 32 (pc + d)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 2 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 30) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X12 = c0.regs.X12 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, cin, x6, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h38 hLo hHi hOut ⊢
  subst tr; subst pw; subst pc'; subst x8
  cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdec ⊢
  · have hB := coreIoExec_of_slBlock4 2 11 pc (redAOps pc ofs)
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, cin, x6, x7, 38#32, x9, out, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩ im0 [] hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, redAOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hHi, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hOut, trivial⟩)
    dsimp only [evalSLBlock4, redAOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hex, hld1, _, _, _⟩
    have hpcEq : BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 +
        2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc + 30) := by
      rw [← hpc30]; simp only [BitVec.add_assoc]; rfl
    simp only [hpcEq, rvMulhu_eq_bv32Mulhu] at hex
    have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 2), .pure),
        (BitVec.ofNat 32 (pc + 4), .pure), (BitVec.ofNat 32 (pc + 8), .pure),
        (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 14), .pure),
        (BitVec.ofNat 32 (pc + 16), .pure), (BitVec.ofNat 32 (pc + 20), .pure),
        (BitVec.ofNat 32 (pc + 24), .pure), (BitVec.ofNat 32 (pc + 26), .pure),
        (BitVec.ofNat 32 (pc + 28), .pure)] =
        purePcs ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map fun d => BitVec.ofNat 32 (pc + d)) :=
          by
      simp only [purePcs, List.map_cons, List.map_nil, Nat.add_zero]
    rw [htr] at hex
    exact ⟨_, _, hex, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hB := coreIoExec_of_slBlock4 2 11 pc (redBOps pc ofs)
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, cin, x6, x7, 38#32, x9, out, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩ im0 [] hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, redBOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hHi, trivial, trivial, hLo, trivial, trivial, trivial, hOut, trivial, trivial,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, redBOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hex, hld1, _, _, _⟩
    have hpcEq : BitVec.ofNat 32 pc + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
        4#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc + 30) := by
      rw [← hpc30]; simp only [BitVec.add_assoc]; rfl
    simp only [hpcEq, rvMulhu_eq_bv32Mulhu] at hex
    have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 2), .pure),
        (BitVec.ofNat 32 (pc + 6), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
        (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 14), .pure),
        (BitVec.ofNat 32 (pc + 18), .pure), (BitVec.ofNat 32 (pc + 20), .pure),
        (BitVec.ofNat 32 (pc + 22), .pure), (BitVec.ofNat 32 (pc + 26), .pure),
        (BitVec.ofNat 32 (pc + 28), .pure)] =
        purePcs ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map fun d => BitVec.ofNat 32 (pc + d)) :=
          by
      simp only [purePcs, List.map_cons, List.map_nil, Nat.add_zero]
    rw [htr] at hex
    exact ⟨_, _, hex, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem redMidC2_exec (cH : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : cH.trapped = false) (hnp : cH.pendingWb = none)
    (hpc : cH.pc = BitVec.ofNat 32 (redHeadBase 2 + 56)) (h38 : cH.regs.X8 = 38#32)
    (_hspLo : coreStackBase 2 ≤ cH.regs.X2.toNat) (hspHi : cH.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : cH.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase 2 ≤ cH.regs.X10.toNat) (hOutHi : cH.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : cH.regs.X10.toNat % 4 = 0)
    (hDisj : cH.regs.X2.toNat + 64 ≤ cH.regs.X10.toNat ∨
      cH.regs.X10.toNat + 32 ≤ cH.regs.X2.toNat) :
    let hb := redHeadBase 2
    let sp := cH.regs.X2
    let out := cH.regs.X10
    let st0 := red512Step (im0.readWord ((sp + 0#32).extractLsb' 2 10))
      (im0.readWord ((sp + 32#32).extractLsb' 2 10)) cH.regs.X5
    let st1 := red512Step (im0.readWord ((sp + 4#32).extractLsb' 2 10))
      (im0.readWord ((sp + 36#32).extractLsb' 2 10)) st0.2
    let st2 := red512Step (im0.readWord ((sp + 8#32).extractLsb' 2 10))
      (im0.readWord ((sp + 40#32).extractLsb' 2 10)) st1.2
    let st3 := red512Step (im0.readWord ((sp + 12#32).extractLsb' 2 10))
      (im0.readWord ((sp + 44#32).extractLsb' 2 10)) st2.2
    ∃ (cM : BioCoreState) (im4 : Imem),
      CoreIoExec 2 (purePcs ([56, 58, 60, 64, 68, 70, 72, 76, 80, 82, 84,
        86, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114,
        116, 118, 120, 124, 128, 130, 132, 136, 140, 142, 144,
        146, 148, 152, 156, 158, 160, 164, 166, 168, 172, 174].map fun o =>
          BitVec.ofNat 32 (hb + o)))
        (fun c im => c = cH ∧ im = im0) (fun c im => c = cM ∧ im = im4) ∧
      im4 = (((im0.writeWord ((out + 0#32).extractLsb' 2 10) st0.1).writeWord
        ((out + 4#32).extractLsb' 2 10) st1.1).writeWord
        ((out + 8#32).extractLsb' 2 10) st2.1).writeWord
        ((out + 12#32).extractLsb' 2 10) st3.1 ∧
      coreImemLoaded 2 im4 ∧ cM.trapped = false ∧ cM.pendingWb = none ∧
      cM.pc = BitVec.ofNat 32 (redRegBase 2) ∧
      cM.regs.X1 = cH.regs.X1 ∧ cM.regs.X2 = sp ∧ cM.regs.X3 = cH.regs.X3 ∧
      cM.regs.X5 = st3.2 ∧ cM.regs.X6 = cH.regs.X6 ∧ cM.regs.X8 = 38#32 ∧
      cM.regs.X10 = out ∧ cM.regs.X12 = cH.regs.X12 ∧ cM.eventMask = cH.eventMask := by
  have hdec := redC2_dec
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h32 : (0 + 32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h36 : (4 + 32 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h40 : (8 + 32 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44 : (12 + 32 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have hS0 := redABStep_exec false 0x63c 0 cH im0 hdec.1 (by decide) hload hnt hnp hpc h38
    (h0 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h32 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h0 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS0 with ⟨c1, im1, he0, him1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x3, h1x5, h1x6, h1x8,
    h1x10, h1x12, h1em⟩
  rw [h0, h32] at him1 h1x5
  have hS1 := redABStep_exec true 0x65a 4 c1 im1 hdec.2.1 (by decide) hld1 hnt1 hnp1 hpc1 h1x8
    (h4 ▸ h1x2 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h36 ▸ h1x2 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h4 ▸ h1x10 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS1 with ⟨c2, im2, he1, him2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x3, h2x5, h2x6, h2x8,
    h2x10, h2x12, h2em⟩
  simp only [h4, h36, h1x2, h1x10, h1x5] at him2 h2x5
  have hS2 := redABStep_exec false 0x678 8 c2 im2 hdec.2.2.1 (by decide) hld2 hnt2 hnp2 hpc2 h2x8
    (h8 ▸ h2x2.trans h1x2 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h40 ▸ h2x2.trans h1x2 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h8 ▸ h2x10.trans h1x10 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS2 with ⟨c3, im3, he2, him3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x3, h3x5, h3x6, h3x8,
    h3x10, h3x12, h3em⟩
  simp only [h8, h40, h2x2, h1x2, h2x10, h1x10, h2x5] at him3 h3x5
  have hS3 := redABStep_exec true 0x696 12 c3 im3 hdec.2.2.2 (by decide) hld3 hnt3 hnp3 hpc3 h3x8
    (h12 ▸ h3x2.trans (h2x2.trans h1x2) ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h44 ▸ h3x2.trans (h2x2.trans h1x2) ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h12 ▸ h3x10.trans (h2x10.trans h1x10) ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by
      decide))
  rcases hS3 with ⟨c4, im4, he3, him4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x3, h4x5, h4x6, h4x8,
    h4x10, h4x12, h4em⟩
  simp only [h12, h44, h3x2, h2x2, h1x2, h3x10, h2x10, h1x10, h3x5] at him4 h4x5
  have hNoClob : ∀ (i j : Nat), i < 4 → j < 16 →
      (cH.regs.X10 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (cH.regs.X2 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj =>
    writeWord_idx_ne (by omega) hOutAl (by omega) hspAl (by rcases hDisj with h | h <;> omega)
  have hspR : ∀ (k : Nat) (hk : k < 16),
      im1.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) ∧
      im2.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) ∧
      im3.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
    intro k hk
    have hr1 : im1.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      rw [him1, readWord_writeWord_ite, beq_false_of_ne (hNoClob 0 k (by decide) hk).symm]; rfl
    have hr2 : im2.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      rw [him2, readWord_writeWord_ite, beq_false_of_ne (hNoClob 1 k (by decide) hk).symm]
      exact hr1
    have hr3 : im3.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((cH.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      rw [him3, readWord_writeWord_ite, beq_false_of_ne (hNoClob 2 k (by decide) hk).symm]
      exact hr2
    exact ⟨hr1, hr2, hr3⟩
  have hcomp := he0.trans (he1.trans (he2.trans he3))
  simp only [Bool.false_eq_true, ↓reduceIte] at hcomp
  have htr : purePcs ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26,
    28].map fun d => BitVec.ofNat 32 (0x63c + d)) ++
      (purePcs ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map fun d =>
        BitVec.ofNat 32 (0x65a + d)) ++
        (purePcs ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map fun d =>
          BitVec.ofNat 32 (0x678 + d)) ++
          purePcs ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26,
            28].map fun d => BitVec.ofNat 32 (0x696 + d)))) =
      purePcs ([56, 58, 60, 64, 68, 70, 72, 76, 80, 82, 84,
        86, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114,
        116, 118, 120, 124, 128, 130, 132, 136, 140, 142, 144,
        146, 148, 152, 156, 158, 160, 164, 166, 168, 172, 174].map fun o =>
          BitVec.ofNat 32 (redHeadBase 2 + o)) := rfl
  rw [htr] at hcomp
  have h1_1 : im1.readWord ((cH.regs.X2 + 4#32).extractLsb' 2 10) =
    im0.readWord ((cH.regs.X2 + 4#32).extractLsb' 2 10) := (hspR 1 (by decide)).1
  have h1_9 : im1.readWord ((cH.regs.X2 + 36#32).extractLsb' 2 10) =
    im0.readWord ((cH.regs.X2 + 36#32).extractLsb' 2 10) := (hspR 9 (by decide)).1
  have h2_2 : im2.readWord ((cH.regs.X2 + 8#32).extractLsb' 2 10) =
    im0.readWord ((cH.regs.X2 + 8#32).extractLsb' 2 10) := (hspR 2 (by decide)).2.1
  have h2_10 : im2.readWord ((cH.regs.X2 + 40#32).extractLsb' 2 10) =
    im0.readWord ((cH.regs.X2 + 40#32).extractLsb' 2 10) := (hspR 10 (by decide)).2.1
  have h3_3 : im3.readWord ((cH.regs.X2 + 12#32).extractLsb' 2 10) =
    im0.readWord ((cH.regs.X2 + 12#32).extractLsb' 2 10) := (hspR 3 (by decide)).2.2
  have h3_11 : im3.readWord ((cH.regs.X2 + 44#32).extractLsb' 2 10) =
    im0.readWord ((cH.regs.X2 + 44#32).extractLsb' 2 10) := (hspR 11 (by decide)).2.2
  simp only [h1_1, h1_9, h2_2, h2_10, h3_3, h3_11] at him2 him3 him4 h4x5
  refine ⟨c4, im4, hcomp, ?_, hld4, hnt4, hnp4, hpc4,
    h4x1.trans (h3x1.trans (h2x1.trans h1x1)), h4x2.trans (h3x2.trans (h2x2.trans h1x2)),
    h4x3.trans (h3x3.trans (h2x3.trans h1x3)), h4x5,
    h4x6.trans (h3x6.trans (h2x6.trans h1x6)), h4x8,
    h4x10.trans (h3x10.trans (h2x10.trans h1x10)),
    h4x12.trans (h3x12.trans (h2x12.trans h1x12)),
    h4em.trans (h3em.trans (h2em.trans h1em))⟩
  · simp only [him4, him3, him2, him1]

private theorem redRegStep_exec (cid : CoreId) (pc : Nat) (ofs : Int64) (reg : Kraken.RISCV.Reg)
    (c0 : BioCoreState) (im0 : Imem) (hreg : reg = .x3 ∨ reg = .x27 ∨ reg = .x6)
    (hdec : decodeSLBlock4 cid pc 10 = some (redRegOps pc ofs reg))
    (hpc28 : BitVec.ofNat 32 pc + 28#32 = BitVec.ofNat 32 (pc + 28))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (h38 : c0.regs.X8 = 38#32)
    (hLo : isLocalWordAddr (c0.regs.X2 + ofs.toBitVec.setWidth 32))
    (hOut : isCoreStackAddr cid (c0.regs.X10 + ofs.toBitVec.setWidth 32)) :
    let lo := im0.readWord ((c0.regs.X2 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let hi := getSReg c0 reg
    let st := red512Step lo hi c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map fun d =>
        BitVec.ofNat 32 (pc + d)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 28) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X12 = c0.regs.X12 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, sp, x3, x4, cin, x6, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h38 hLo hOut ⊢
  subst tr; subst pw; subst pc'; subst x8
  have hpcEq : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 = BitVec.ofNat 32 (pc + 28) := by
    rw [← hpc28]; simp only [BitVec.add_assoc]; rfl
  rcases hreg with rfl | rfl | rfl <;> (
    have hB := coreIoExec_of_slBlock4 cid 10 pc (redRegOps pc ofs _)
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, cin, x6, x7, 38#32, x9, out, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩ im0 [] hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, redRegOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hOut, trivial, trivial, trivial,
          trivial⟩)
    dsimp only [evalSLBlock4, redRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hB
    rcases hB with ⟨hex, hld1, _, _, _⟩
    simp only [hpcEq, rvMulhu_eq_bv32Mulhu] at hex
    have htr : [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
        (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
        (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
        (BitVec.ofNat 32 (pc + 18), .pure), (BitVec.ofNat 32 (pc + 20), .pure),
        (BitVec.ofNat 32 (pc + 24), .pure), (BitVec.ofNat 32 (pc + 26), .pure)] =
        purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map fun d => BitVec.ofNat 32 (pc + d)) := by
      simp only [purePcs, List.map_cons, List.map_nil, Nat.add_zero]
    rw [htr] at hex
    exact ⟨_, _, hex, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem redRegTail_exec (cid : CoreId) (cM : BioCoreState) (im4 : Imem)
    (hload : coreImemLoaded cid im4) (hnt : cM.trapped = false) (hnp : cM.pendingWb = none)
    (hpc : cM.pc = BitVec.ofNat 32 (redRegBase cid)) (h38 : cM.regs.X8 = 38#32)
    (hspLo : coreStackBase cid ≤ cM.regs.X2.toNat) (hspHi : cM.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : cM.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ cM.regs.X10.toNat) (hOutHi : cM.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : cM.regs.X10.toNat % 4 = 0)
    (hDisj : cM.regs.X2.toNat + 64 ≤ cM.regs.X10.toNat ∨
      cM.regs.X10.toNat + 32 ≤ cM.regs.X2.toNat) :
    let rb := redRegBase cid
    let sp := cM.regs.X2
    let out := cM.regs.X10
    let st4 := red512Step (im4.readWord ((sp + 16#32).extractLsb' 2 10)) cM.regs.X3 cM.regs.X5
    let st5 := red512Step (im4.readWord ((sp + 20#32).extractLsb' 2 10)) cM.eventMask st4.2
    let st6 := red512Step (im4.readWord ((sp + 24#32).extractLsb' 2 10)) cM.regs.X6 st5.2
    ∃ (cF : BioCoreState) (im8 : Imem),
      CoreIoExec cid (purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26,
        28, 32, 36, 38, 40, 44, 46, 48, 52, 54,
        56, 60, 64, 66, 68, 72, 74, 76, 80, 82, 84, 86, 88, 90].map fun o =>
          BitVec.ofNat 32 (rb + o)))
        (fun c im => c = cM ∧ im = im4) (fun c im => c = cF ∧ im = im8) ∧
      im8 = (((im4.writeWord ((out + 16#32).extractLsb' 2 10) st4.1).writeWord
        ((out + 20#32).extractLsb' 2 10) st5.1).writeWord
        ((out + 24#32).extractLsb' 2 10) st6.1).writeWord
        ((out + 28#32).extractLsb' 2 10) (cM.regs.X12 + st6.2) ∧
      coreImemLoaded cid im8 ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = cM.regs.X1 &&& ~~~1#32 ∧ cF.regs.X1 = cM.regs.X1 ∧ cF.regs.X2 = sp + 64#32 ∧
      cF.regs.X10 = out := by
  have hdec := redHead_dec cid
  let rb := redRegBase cid
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have h64 : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have hS4 := redRegStep_exec cid rb 16 .x3 cM im4 (.inl rfl) hdec.2.2.2.1
    (by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide)
    hload hnt hnp hpc h38
    (h16 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h16 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS4 with ⟨c5, im5, he4, him5, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, _, h5x5, h5x6, h5x8,
    h5x10, h5x12, h5em⟩
  rw [h16] at him5 h5x5
  have hS5 := redRegStep_exec cid (rb + 28) 20 .x27 c5 im5 (.inr (.inl rfl)) hdec.2.2.2.2.1
    (by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide)
    hld5 hnt5 hnp5 hpc5 h5x8
    (h20 ▸ h5x2 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h20 ▸ h5x10 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS5 with ⟨c6, im6, he5, him6, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, _, h6x5, h6x6, h6x8,
    h6x10, h6x12, _⟩
  simp only [h20, h5x2, h5x10, h5x5] at him6 h6x5
  have hS6 := redRegStep_exec cid (rb + 56) 24 .x6 c6 im6 (.inr (.inr rfl)) hdec.2.2.2.2.2.1
    (by rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide)
    hld6 hnt6 hnp6 (by simpa [Nat.add_assoc] using hpc6) h6x8
    (h24 ▸ h6x2.trans h5x2 ▸ isLocalWordAddr_add (by omega) hspAl (by decide))
    (h24 ▸ h6x10.trans h5x10 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS6 with ⟨c7, im7, he6, him7, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, _, h7x5, _, _, h7x10,
    h7x12, _⟩
  simp only [h24, h6x2, h5x2, h6x10, h5x10, h6x5] at him7 h7x5
  have hNoClob : ∀ (i j : Nat), i < 8 → j < 16 →
      (cM.regs.X10 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (cM.regs.X2 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj =>
    writeWord_idx_ne (by omega) hOutAl (by omega) hspAl (by rcases hDisj with h | h <;> omega)
  have hr5 : im5.readWord ((cM.regs.X2 + 20#32).extractLsb' 2 10) =
      im4.readWord ((cM.regs.X2 + 20#32).extractLsb' 2 10) := by
    rw [him5, readWord_writeWord_ite, beq_false_of_ne (hNoClob 4 5 (by decide) (by decide)).symm]
    rfl
  have hr6 : im6.readWord ((cM.regs.X2 + 24#32).extractLsb' 2 10) =
      im4.readWord ((cM.regs.X2 + 24#32).extractLsb' 2 10) := by
    simp only [him6, him5, readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 5 6 (by decide) (by decide)).symm,
      beq_false_of_ne (hNoClob 4 6 (by decide) (by decide)).symm, Bool.false_eq_true, ↓reduceIte]
  simp only [hr6, hr5] at him7 h7x5
  simp only [hr5] at him6 h6x5
  have hT := coreIoExec_of_slBlock4 cid 3 (rb + 84) (redTailOps rb) c7 im7 []
    hdec.2.2.2.2.2.2.1 hld7 hnt7 hnp7 (by simpa [Nat.add_assoc] using hpc7) (by
      dsimp only [SLBlock4Pre, redTailOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h28, h7x10, h6x10, h5x10]
      exact ⟨trivial, isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, redTailOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hT
  rcases hT with ⟨hexT, hld8, _, _, _⟩
  have hpc90 : c7.pc + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (rb + 90) := by
    rw [show c7.pc = BitVec.ofNat 32 (rb + 84) by simpa [Nat.add_assoc] using hpc7]
    rcases fin4_cases' cid with rfl | rfl | rfl | rfl <;> decide
  let im8 := im7.writeWord ((cM.regs.X10 + 28#32).extractLsb' 2 10) (c7.regs.X12 + c7.regs.X5)
  let cPre : BioCoreState :=
    { c7 with
      pc := BitVec.ofNat 32 (rb + 90)
      regs := { c7.regs with
        X2 := cM.regs.X2 + 64#32
        X10 := cM.regs.X10
        X12 := c7.regs.X12 + c7.regs.X5 } }
  have hexT' : CoreIoExec cid
      [(BitVec.ofNat 32 (rb + 84), .pure), (BitVec.ofNat 32 (rb + 86), .pure),
       (BitVec.ofNat 32 (rb + 88), .pure)]
      (fun c im => c = c7 ∧ im = im7) (fun c im => c = cPre ∧ im = im8) := by
    simpa only [hpc90, h28, h64, h7x10, h6x10, h5x10, h7x2, h6x2, h5x2] using hexT
  have hld8' : coreImemLoaded cid im8 := by
    simpa only [im8, h28, h7x10, h6x10, h5x10] using hld8
  have hRet := coreIoExec_jalr4 cid (rb + 90) .x1 cPre im8 hdec.2.2.2.2.2.2.2 hld8' hnt7 hnp7 rfl
  let cF : BioCoreState := { cPre with pc := c7.regs.X1 &&& ~~~1#32 }
  have hRet' : CoreIoExec cid [(BitVec.ofNat 32 (rb + 90), .pure)]
      (fun c im => c = cPre ∧ im = im8) (fun c im => c = cF ∧ im = im8) := hRet
  have hcomp := he4.trans (he5.trans (he6.trans (hexT'.trans hRet')))
  have htr : purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24,
    26].map fun d => BitVec.ofNat 32 (rb + d)) ++
      (purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map fun d => BitVec.ofNat 32 (rb + 28 + d)) ++
        (purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map fun d =>
          BitVec.ofNat 32 (rb + 56 + d)) ++
          ([(BitVec.ofNat 32 (rb + 84), BioIoOp.pure), (BitVec.ofNat 32 (rb + 86), .pure),
            (BitVec.ofNat 32 (rb + 88), .pure)] ++ [(BitVec.ofNat 32 (rb + 90), .pure)]))) =
      purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26,
        28, 32, 36, 38, 40, 44, 46, 48, 52, 54,
        56, 60, 64, 66, 68, 72, 74, 76, 80, 82, 84, 86, 88, 90].map fun o =>
          BitVec.ofNat 32 (rb + o)) := by
    simp only [purePcs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Nat.add_assoc, Nat.add_zero]
  rw [htr] at hcomp
  refine ⟨cF, im8, hcomp, ?_, hld8', hnt7, hnp7, ?_, h7x1.trans (h6x1.trans h5x1), rfl, rfl⟩
  · simp only [im8, him7, him6, him5, h7x12, h6x12, h5x12, h7x5, h6x6, h5x6, h5em,
      getSReg, BioRegs.get]
  · change c7.regs.X1 &&& ~~~1#32 = _
    rw [h7x1, h6x1, h5x1]

public section

/-- **Shared `.Lreduce512 .. ret` Across ALL 4 Cores:**
Reads `t[0..11]` from `sp[0..47]`, `t[12..15]` from `(t0, t1, t2, x26)`, `retAddr` from `sp[48]`,
`outPtr` from `sp[52]`, writes `reduce512_8 t` to `outPtr[0..31]`, restores `sp := sp + 64`,
and returns to `retAddr &&& ~~~1#32`. -/
theorem red512_exec_all (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (t : List (BitVec 32)) (retAddr outPtr : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (redHeadBase cid))
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 64 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ outPtr.toNat) (hOutHi : outPtr.toNat + 32 ≤ 0x1000)
    (hOutAl : outPtr.toNat % 4 = 0)
    (hDisj : c0.regs.X2.toNat + 64 ≤ outPtr.toNat ∨ outPtr.toNat + 32 ≤ c0.regs.X2.toNat)
    (hRet : im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) = retAddr)
    (hOut : im0.readWord ((c0.regs.X2 + 52#32).extractLsb' 2 10) = outPtr)
    (hT12 : readWords im0 c0.regs.X2 12 ++ [c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.gpioMask] = t) :
    ∃ (cF : BioCoreState) (imF : Imem),
      CoreIoExec cid (red512Tr cid) (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cF ∧ im = imF) ∧
      readWords imF outPtr 8 = reduce512_8 t ∧
      imemAgreeOutside im0 imF (outPtr.toNat / 4) (outPtr.toNat / 4 + 8) ∧
      coreImemLoaded cid imF ∧ cF.trapped = false ∧ cF.pendingWb = none ∧
      cF.pc = retAddr &&& ~~~1#32 ∧ cF.regs.X1 = retAddr ∧ cF.regs.X2 = c0.regs.X2 + 64#32 ∧
      cF.regs.X10 = outPtr := by
  have hLen : t.length = 16 := by rw [← hT12, List.length_append, readWords_length]; rfl
  rcases t with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
    _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _ | ⟨t12, _ | ⟨t13, _ | ⟨t14, _ | ⟨t15,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hLen
  have htR : ∀ k (hk : k < 12),
      im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11][k]'(by simp; omega) := by
    have h12 : readWords im0 c0.regs.X2 12 = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11] :=
      by
      have h := congrArg (List.take 12) hT12
      rw [List.take_append_of_le_length (by rw [readWords_length]; omega),
        List.take_of_length_le (by rw [readWords_length]; omega)] at h
      exact h
    exact fun k hk => readWord_of_readWords h12 (by omega) hspAl k hk
  have hregs4 : [c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.gpioMask] = [t12, t13, t14, t15] := by
    have h := congrArg (List.drop 12) hT12
    rw [List.drop_append_of_le_length (by rw [readWords_length]; omega),
      List.drop_of_length_le (by rw [readWords_length]; omega), List.nil_append] at h
    exact h
  simp only [List.cons.injEq, and_true] at hregs4
  rcases hregs4 with ⟨ht12, ht13, ht14, ht15⟩
  have ⟨cH, hexH, hntH, hnpH, hpcH, hhx1, hhx2, hhx3, hhx5, hhx6, hhx8, hhx10, hhx12, hhem⟩ :=
    redHead_exec cid c0 im0 hload hnt hnp hpc hspLo hspHi hspAl
  rw [hRet] at hhx1
  rw [hOut] at hhx10
  rw [ht12] at hhx3
  rw [ht13] at hhem
  rw [ht14] at hhx6
  rw [ht15, htR 7 (by decide)] at hhx5 hhx12
  have hMid : ∃ (cM : BioCoreState) (im4 : Imem),
      CoreIoExec cid (purePcs ((if cid = 2 then
          [56, 58, 60, 64, 68, 70, 72, 76, 80, 82, 84,
           86, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114,
           116, 118, 120, 124, 128, 130, 132, 136, 140, 142, 144,
           146, 148, 152, 156, 158, 160, 164, 166, 168, 172, 174]
        else [56, 58, 60] ++
          (List.replicate 4 [64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98,
            100]).flatten).map
          fun o => BitVec.ofNat 32 (redHeadBase cid + o)))
        (fun c im => c = cH ∧ im = im0) (fun c im => c = cM ∧ im = im4) ∧
      let st0 := red512Step t0 t8 cH.regs.X5
      let st1 := red512Step t1 t9 st0.2
      let st2 := red512Step t2 t10 st1.2
      let st3 := red512Step t3 t11 st2.2
      im4 = (((im0.writeWord ((outPtr + 0#32).extractLsb' 2 10) st0.1).writeWord
        ((outPtr + 4#32).extractLsb' 2 10) st1.1).writeWord
        ((outPtr + 8#32).extractLsb' 2 10) st2.1).writeWord
        ((outPtr + 12#32).extractLsb' 2 10) st3.1 ∧
      coreImemLoaded cid im4 ∧ cM.trapped = false ∧ cM.pendingWb = none ∧
      cM.pc = BitVec.ofNat 32 (redRegBase cid) ∧
      cM.regs.X1 = retAddr ∧ cM.regs.X2 = c0.regs.X2 ∧ cM.regs.X3 = t12 ∧
      cM.regs.X5 = st3.2 ∧ cM.regs.X6 = t14 ∧ cM.regs.X8 = 38#32 ∧
      cM.regs.X10 = outPtr ∧ cM.regs.X12 = cH.regs.X12 ∧ cM.eventMask = t13 := by
    by_cases h2 : cid = 2
    · subst h2
      have h := redMidC2_exec cH im0 hload hntH hnpH hpcH hhx8
        (hhx2 ▸ hspLo) (hhx2 ▸ hspHi) (hhx2 ▸ hspAl)
        (hhx10 ▸ hOutLo) (hhx10 ▸ hOutHi) (hhx10 ▸ hOutAl) (hhx2 ▸ hhx10 ▸ hDisj)
      rcases h with ⟨cM, im4, he, him, hld, hntM, hnpM, hpcM, hx1, hx2, hx3, hx5, hx6, hx8, hx10,
        hx12, hem⟩
      simp only [hhx2, hhx10, htR 0 (by decide), htR 8 (by decide), htR 1 (by decide), htR 9 (by
        decide),
        htR 2 (by decide), htR 10 (by decide), htR 3 (by decide), htR 11 (by decide)] at him hx5
      exact ⟨cM, im4, by simpa using he, him, hld, hntM, hnpM, hpcM, hx1.trans hhx1, hx2.trans hhx2,
        hx3.trans hhx3, hx5, hx6.trans hhx6, hx8, hx10.trans hhx10, hx12, hem.trans hhem⟩
    · have h := redMid1x_exec cid h2 cH im0 hload hntH hnpH hpcH hhx8
        (hhx2 ▸ hspLo) (hhx2 ▸ hspHi) (hhx2 ▸ hspAl)
        (hhx10 ▸ hOutLo) (hhx10 ▸ hOutHi) (hhx10 ▸ hOutAl) (hhx2 ▸ hhx10 ▸ hDisj)
      rcases h with ⟨cM, im4, he, him, hld, hntM, hnpM, hpcM, hx1, hx2, hx3, hx5, hx6, hx8, hx10,
        hx12, hem⟩
      simp only [hhx2, hhx10, htR 0 (by decide), htR 8 (by decide), htR 1 (by decide), htR 9 (by
        decide),
        htR 2 (by decide), htR 10 (by decide), htR 3 (by decide), htR 11 (by decide)] at him hx5
      exact ⟨cM, im4, by simpa [h2] using he, him, hld, hntM, hnpM, hpcM, hx1.trans hhx1,
        hx2.trans hhx2,
        hx3.trans hhx3, hx5, hx6.trans hhx6, hx8, hx10.trans hhx10, hx12, hem.trans hhem⟩
  rcases hMid with ⟨cM, im4, hexM, him4, hld4, hntM, hnpM, hpcM, hmx1, hmx2, hmx3, hmx5, hmx6,
    hmx8, hmx10, hmx12, hmem⟩
  have ⟨cF, im8, hexT, him8, hld8, hntF, hnpF, hpcF, hfx1, hfx2, hfx10⟩ :=
    redRegTail_exec cid cM im4 hld4 hntM hnpM hpcM hmx8 (hmx2 ▸ hspLo) (hmx2 ▸ hspHi) (hmx2 ▸ hspAl)
      (hmx10 ▸ hOutLo) (hmx10 ▸ hOutHi) (hmx10 ▸ hOutAl) (hmx2 ▸ hmx10 ▸ hDisj)
  have hNoClob : ∀ (i j : Nat), i < 4 → j < 12 →
      (outPtr + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (c0.regs.X2 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := fun i j hi hj =>
    writeWord_idx_ne (by omega) hOutAl (by omega) hspAl (by rcases hDisj with h | h <;> omega)
  have hsp4 : ∀ k (hk : k < 12),
      im4.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    rw [him4]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 3 k (by decide) hk).symm,
      beq_false_of_ne (hNoClob 2 k (by decide) hk).symm,
      beq_false_of_ne (hNoClob 1 k (by decide) hk).symm,
      beq_false_of_ne (hNoClob 0 k (by decide) hk).symm, Bool.false_eq_true, ↓reduceIte]
  let pLo := t15 * 38#32
  let pHi := bv32Mulhu t15 38#32
  let a4 := t7 + pLo
  let c0b : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
  let cin0 := (((pHi + c0b) <<< 1) ||| a4.ushiftRight 31) * 19#32
  let a2 := (a4 <<< 1).ushiftRight 1
  rcases hst0 : red512Step t0 t8 cin0 with ⟨r0, k1⟩
  rcases hst1 : red512Step t1 t9 k1 with ⟨r1, k2⟩
  rcases hst2 : red512Step t2 t10 k2 with ⟨r2, k3⟩
  rcases hst3 : red512Step t3 t11 k3 with ⟨r3, k4⟩
  rcases hst4 : red512Step t4 t12 k4 with ⟨r4, k5⟩
  rcases hst5 : red512Step t5 t13 k5 with ⟨r5, k6⟩
  rcases hst6 : red512Step t6 t14 k6 with ⟨r6, k7⟩
  have hcinEq : cH.regs.X5 = cin0 := hhx5
  have ha2Eq : cH.regs.X12 = a2 := hhx12
  rw [hcinEq] at him4 hmx5
  rw [hst0] at him4 hmx5; dsimp only at him4 hmx5
  rw [hst1] at him4 hmx5; dsimp only at him4 hmx5
  rw [hst2] at him4 hmx5; dsimp only at him4 hmx5
  rw [hst3] at him4 hmx5; dsimp only at him4 hmx5
  rw [hmx2, hmx10, hmx3, hmx5, hmx6, hmx12, hmem, ha2Eq, hsp4 4 (by decide), hsp4 5 (by decide),
    hsp4 6 (by decide), htR 4 (by decide), htR 5 (by decide), htR 6 (by decide)] at him8
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at him8
  rw [hst4] at him8; dsimp only at him8
  rw [hst5] at him8; dsimp only at him8
  rw [hst6] at him8; dsimp only at him8
  have himW8 : im8 = writeWords8 im0 outPtr r0 r1 r2 r3 r4 r5 r6 (a2 + k7) := by
    rw [him8, him4]; rfl
  have hRedEq : [r0, r1, r2, r3, r4, r5, r6, a2 + k7] =
      reduce512_8 [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] := by
    unfold reduce512_8
    dsimp only [pLo, pHi, a4, c0b, cin0, a2] at hst0 ⊢
    rw [hst0, hst1, hst2, hst3, hst4, hst5, hst6]
  have ⟨hR8, hAg8⟩ := readWords_write8 im0 outPtr hOutHi hOutAl r0 r1 r2 r3 r4 r5 r6 (a2 + k7)
  have hFull := (hexH.trans hexM).trans hexT
  have htrEq : purePcs ([0, 2, 4, 6, 8, 10, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40,
      44, 46, 48, 52].map fun o => BitVec.ofNat 32 (redHeadBase cid + o)) ++
      purePcs ((if cid = 2 then
          [56, 58, 60, 64, 68, 70, 72, 76, 80, 82, 84,
           86, 88, 92, 96, 98, 100, 104, 106, 108, 112, 114,
           116, 118, 120, 124, 128, 130, 132, 136, 140, 142, 144,
           146, 148, 152, 156, 158, 160, 164, 166, 168, 172, 174]
        else [56, 58, 60] ++
          (List.replicate 4 [64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 94, 96, 98,
            100]).flatten).map
          fun o => BitVec.ofNat 32 (redHeadBase cid + o)) ++
      purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26,
        28, 32, 36, 38, 40, 44, 46, 48, 52, 54,
        56, 60, 64, 66, 68, 72, 74, 76, 80, 82, 84, 86, 88, 90].map fun o =>
          BitVec.ofNat 32 (redRegBase cid + o)) = red512Tr cid := by
    dsimp only [red512Tr, purePcs]
    simp only [List.map_append]
  refine ⟨cF, im8, htrEq ▸ hFull, hRedEq ▸ himW8.symm ▸ hR8, himW8.symm ▸ hAg8, hld8, hntF, hnpF,
    hmx1 ▸ hpcF, hfx1.trans hmx1, hmx2 ▸ hfx2, hfx10.trans hmx10⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
