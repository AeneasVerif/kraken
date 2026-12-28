/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0SafeGcdStep
import Kraken.RISCV.Regs

/-!
# Core 0 Comb Extractor & `.rodata` Bytecode Certs (`P256.Ecdsa3Bio.Core0Comb`)

Machine-code `C0Reach` (`CTByteSem` `CtProfile.bao1x`) and algebraic certificates for
`p256_3core_c0`:
1. `comb3c_extract` (`0x6dc..0x714`): 55-cycle constant-time signed 4-bit comb extractor
   (PC, memory addresses, and step count 100% independent of secret scalar slice words).
2. `.rodata` bytecode tables (`bc_dbl`, `bc_mmadd`, `bc_dbl_xzz`, `bc_xyzz_add`) exact match
   on `c0RodataWords` + algebraic equivalence to `P256CurveMath` XYZZ curve operations
   (`xyzzDblMont`, `xyzzMmadd`, `xyzzDblXzz`, `xyzzAddMont`, and straight-line `sl_xyzz_madd`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `comb3c_extract` (`0x6dc..0x714`, 55-Cycle Pure CT) -/

/-- Extract bit `b` from a 32-bit little-endian word list `sl`. -/
noncomputable def c0CombSliceBit (sl : List (BitVec 32)) (b : Nat) : BitVec 32 :=
  let w := sl.getD (b / 32) 0#32
  (w.ushiftRight (b % 32)) &&& 1#32

/-- 4-iteration comb accumulator matching `comb3c_extract` (`0x6dc..0x714`). -/
noncomputable def c0CombExtractAcc (sl : List (BitVec 32)) (stride : Nat) :
    Nat → Nat → BitVec 32 → BitVec 32
  | 0, _, acc => acc
  | n + 1, pos, acc =>
      c0CombExtractAcc sl stride n (pos - stride) ((acc <<< 1) ||| c0CombSliceBit sl pos)

/-- Exact `CtProfile.bao1x` leakage of one `comb3c_extract` loop iteration (`0x6e8..0x702`). -/
noncomputable def c0CombExtractIterLeak (slPtr : BitVec 32) (pos : Nat) (taken : Bool) :
    LeakTrace 32 :=
  let addr := slPtr + BitVec.ofNat 32 (4 * (pos / 32))
  [ .fetch 0x6e8#32 4, .fetch 0x6ec#32 2, .fetch 0x6ee#32 2
  , .fetch 0x6f0#32 2, .load addr .W32
  , .fetch 0x6f2#32 4, .fetch 0x6f6#32 2, .fetch 0x6f8#32 2, .fetch 0x6fa#32 2
  , .fetch 0x6fc#32 2, .fetch 0x6fe#32 2, .fetch 0x700#32 2, .branch taken ]

/-- Exact 55-instruction `CtProfile.bao1x` leakage trace of `comb3c_extract` (`0x6dc..0x714`).
Depends ONLY on public `(slPtr, bitPos, stride, retPc)` — zero dependence on secret `sl`. -/
noncomputable def c0CombExtractLeak (slPtr : BitVec 32) (bitPos stride : Nat)
    (retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x6dc#32 2, .fetch 0x6de#32 2, .fetch 0x6e0#32 4
  , .fetch 0x6e4#32 2, .fetch 0x6e6#32 2 ] ++
  c0CombExtractIterLeak slPtr (bitPos + 3 * stride) true ++
  c0CombExtractIterLeak slPtr (bitPos + 2 * stride) true ++
  c0CombExtractIterLeak slPtr (bitPos + stride) true ++
  c0CombExtractIterLeak slPtr bitPos false ++
  [ .fetch 0x702#32 4, .fetch 0x706#32 2, .fetch 0x708#32 4
  , .fetch 0x70c#32 2, .fetch 0x70e#32 2, .fetch 0x710#32 2, .jalr retPc ]

private noncomputable def c0CombExtractBlock : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x8 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x9 .x0 (.int64 4)⟩)
  , (4, ⟨.ADD .x13 .x12 .x12⟩), (2, ⟨.ADD .x13 .x13 .x12⟩), (2, ⟨.ADD .x11 .x11 .x13⟩)
  , (4, ⟨.SRLI .x13 .x11 5⟩), (2, ⟨.SLLI .x13 .x13 2⟩), (2, ⟨.ADD .x13 .x13 .x10⟩)
  , (2, ⟨.LW .x14 { base := .x13, offset := .int64 0 }⟩)
  , (4, ⟨.SRL .x14 .x14 .x11⟩), (2, ⟨.ANDI .x14 .x14 (.int64 1)⟩)
  , (2, ⟨.SLLI .x8 .x8 1⟩), (2, ⟨.OR .x8 .x8 .x14⟩)
  , (2, ⟨.SUB .x11 .x11 .x12⟩), (2, ⟨.ADDI .x9 .x9 (.int64 (-1))⟩)
  , (2, ⟨.BNE .x9 .x0 (.int64 (-24))⟩)
  , (4, ⟨.SRLI .x15 .x8 3⟩), (2, ⟨.ADDI .x15 .x15 (.int64 (-1))⟩)
  , (4, ⟨.XOR .x12 .x8 .x15⟩), (2, ⟨.ANDI .x12 .x12 (.int64 7)⟩)
  , (2, ⟨.ADD .x7 .x0 .x15⟩), (2, ⟨.JALR .x0 .x1 (.int64 0)⟩) ]

private noncomputable def c0CombProA : List (Nat × Operation) :=
  [(2, .ADDI .x8 .x0 (.int64 0)), (2, .ADDI .x9 .x0 (.int64 4))]

private noncomputable def c0CombProB : List (Nat × Operation) :=
  [(4, .ADD .x13 .x12 .x12), (2, .ADD .x13 .x13 .x12), (2, .ADD .x11 .x11 .x13)]

private noncomputable def c0CombPreOps : List (Nat × Operation) :=
  [(4, .SRLI .x13 .x11 5), (2, .SLLI .x13 .x13 2), (2, .ADD .x13 .x13 .x10)]

private noncomputable def c0CombPostA : List (Nat × Operation) :=
  [(4, .SRL .x14 .x14 .x11), (2, .ANDI .x14 .x14 (.int64 1)), (2, .SLLI .x8 .x8 1)]

private noncomputable def c0CombPostB : List (Nat × Operation) :=
  [(2, .OR .x8 .x8 .x14), (2, .SUB .x11 .x11 .x12), (2, .ADDI .x9 .x9 (.int64 (-1)))]

private noncomputable def c0CombEpiA : List (Nat × Operation) :=
  [(4, .SRLI .x15 .x8 3), (2, .ADDI .x15 .x15 (.int64 (-1))), (4, .XOR .x12 .x8 .x15)]

private noncomputable def c0CombEpiB : List (Nat × Operation) :=
  [(2, .ANDI .x12 .x12 (.int64 7)), (2, .ADD .x7 .x0 .x15)]

private theorem c0CombExtractBlock_ok :
    checkPureBlockHws (c0TextHws.drop (0x6dc / 2)) c0CombExtractBlock = true := by
  decide +kernel

private theorem c0CombProA_ok :
    checkPureBlockHws (c0TextHws.drop (0x6dc / 2)) (c0CombProA.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 0 2 (0x6dc / 2) rfl rfl

private theorem c0CombProB_ok :
    checkPureBlockHws (c0TextHws.drop (0x6e0 / 2)) (c0CombProB.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 2 3 (0x6e0 / 2) rfl rfl

private theorem c0CombPreOps_ok :
    checkPureBlockHws (c0TextHws.drop (0x6e8 / 2))
      (c0CombPreOps.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 5 3 (0x6e8 / 2) rfl rfl

private theorem c0CombPostA_ok :
    checkPureBlockHws (c0TextHws.drop (0x6f2 / 2))
      (c0CombPostA.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 9 3 (0x6f2 / 2) rfl rfl

private theorem c0CombPostB_ok :
    checkPureBlockHws (c0TextHws.drop (0x6fa / 2))
      (c0CombPostB.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 12 3 (0x6fa / 2) rfl rfl

private theorem c0CombEpiA_ok :
    checkPureBlockHws (c0TextHws.drop (0x702 / 2)) (c0CombEpiA.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 16 3 (0x702 / 2) rfl rfl

private theorem c0CombEpiB_ok :
    checkPureBlockHws (c0TextHws.drop (0x70c / 2)) (c0CombEpiB.map fun p => (p.1, ⟨p.2⟩)) = true :=
  c0_checkPureSubblock c0CombExtractBlock_ok 19 2 (0x70c / 2) rfl rfl

private theorem comb_fd (k pc : Nat)
    (hk : k < c0CombExtractBlock.length := by decide)
    (hpc : 2 * (0x6dc / 2) + blockOff c0CombExtractBlock k = pc := by decide)
    (hfit : pc < 2 ^ 32 := by decide) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) =
      some (c0CombExtractBlock[k]'hk) :=
  c0_fetch_nth (by rw [c0TextHws_length]; decide) c0CombExtractBlock_ok hk hpc hfit

private theorem bv32_ushr5_shl2 (pos : Nat) (hpos : pos < 96) :
    ((BitVec.ofNat 32 pos).ushiftRight 5) <<< 2 = BitVec.ofNat 32 (4 * (pos / 32)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((BitVec.ofNat 32 pos).ushiftRight 5).toNat = pos / 32 := by
    change ((BitVec.ofNat 32 pos) >>> 5).toNat = pos / 32
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have : pos % 2 ^ 32 = pos := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

private theorem comb_alu {d : MachineData 32} {regs' : RegFile 32} (i pcEnd : Nat)
    (ops : List (Nat × Operation))
    (hchk : checkPureBlockHws (c0TextHws.drop i) (ops.map fun p => (p.1, ⟨p.2⟩)) = true)
    (hev : c0EvalAluList ops d.regs = some regs')
    (hend : c0AluListEndPc (Int64.ofNat (2 * i)) ops = Int64.ofNat pcEnd)
    (hi : i ≤ c0TextHws.length := by rw [c0TextHws_length]; decide) :
    C0Reach ⟨d, Int64.ofNat (2 * i)⟩ ⟨{ d with regs := regs' }, Int64.ofNat pcEnd⟩
      (c0AluListLeak (Int64.ofNat (2 * i)) ops) :=
  (C0Reach.step_aluList hi hchk hev).cast (by rw [hend]) rfl

local macro "comb_endPc" : tactic =>
  `(tactic| (
    try simp only [c0CombPreOps, c0CombPostA, c0CombPostB, c0CombProA, c0CombProB,
      c0CombEpiA, c0CombEpiB]
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl))

local macro "comb_leak" : tactic =>
  `(tactic| (
    try simp only [c0CombPreOps, c0CombPostA, c0CombPostB, c0CombProA, c0CombProB,
      c0CombEpiA, c0CombEpiB]
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl))

private theorem c0CombExtract_step {d : MachineData 32} {slPtr : BitVec 32}
    {sl : List (BitVec 32)} {pos stride k : Nat} {acc : BitVec 32}
    (hlen : sl.length = 3) (hal : slPtr.toNat % 4 = 0)
    (hS : HasWords32 d.dmem slPtr sl)
    (ha0 : d.regs.get .x10 = slPtr) (ha1 : d.regs.get .x11 = BitVec.ofNat 32 pos)
    (ha2 : d.regs.get .x12 = BitVec.ofNat 32 stride)
    (hs0 : d.regs.get .x8 = acc) (hs1 : d.regs.get .x9 = BitVec.ofNat 32 (k + 1))
    (hpos : pos < 96) (hk : k < 4) :
    let acc' := (acc <<< 1) ||| c0CombSliceBit sl pos
    let pos' := BitVec.ofNat 32 pos - BitVec.ofNat 32 stride
    let nextPc := if k = 0 then 0x702 else 0x6e8
    ∃ r',
      r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x10 = slPtr ∧
      r'.get .x11 = pos' ∧ r'.get .x12 = BitVec.ofNat 32 stride ∧
      r'.get .x8 = acc' ∧ r'.get .x9 = BitVec.ofNat 32 k ∧
      C0Reach ⟨d, Int64.ofNat 0x6e8⟩ ⟨{ d with regs := r' }, Int64.ofNat nextPc⟩
        (c0CombExtractIterLeak slPtr pos (decide (k ≠ 0))) := by
  have hi : pos / 32 < 3 := by omega
  have hsh := bv32_ushr5_shl2 pos hpos
  have haddr : BitVec.ofNat 32 (4 * (pos / 32)) + slPtr =
      slPtr + BitVec.ofNat 32 (4 * (pos / 32)) := BitVec.add_comm _ _
  have hword : HasWord32 d.dmem (slPtr + BitVec.ofNat 32 (4 * (pos / 32)))
      (sl[pos / 32]'(by omega)) := hS.at_idx (by omega)
  have hgetD : sl.getD (pos / 32) 0#32 = sl[pos / 32]'(by omega) := by
    simp [List.getD, show pos / 32 < sl.length by omega]
  have halA : (slPtr + BitVec.ofNat 32 (4 * (pos / 32))).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let rPre := ((d.regs.set .x13 ((BitVec.ofNat 32 pos).ushiftRight 5)).set
    .x13 (BitVec.ofNat 32 (4 * (pos / 32)))).set .x13 (slPtr + BitVec.ofNat 32 (4 * (pos / 32)))
  have sPre := comb_alu (d := d) (regs' := rPre) (0x6e8 / 2) 0x6f0 c0CombPreOps c0CombPreOps_ok
    (by dsimp only [c0CombPreOps, c0EvalAluList, c0EvalAluOp, rPre]
        simp only [ha1, show (5 : Nat) < 32 by decide, show (2 : Nat) < 32 by decide, ↓reduceIte,
          RegFile.get_set_same _ (by decide : Reg.x13 ≠ .x0),
          RegFile.get_set_of_ne _ (by decide : Reg.x13 ≠ .x10), ha0, hsh, haddr])
    (by comb_endPc)
  have sLw := C0Reach.step_lw (d := { d with regs := rPre }) (comb_fd 8 0x6f0)
    (by simp [rPre]) hword halA
  let w := sl[pos / 32]'(by omega)
  let rLw := rPre.set .x14 w
  have hsrl : w.ushiftRight ((BitVec.ofNat 32 pos).toNat % 32) = w.ushiftRight (pos % 32) := by
    rw [show (BitVec.ofNat 32 pos).toNat % 32 = pos % 32 by simp only [BitVec.toNat_ofNat]; omega]
  let bit := (w.ushiftRight (pos % 32)) &&& 1#32
  have hbit : bit = c0CombSliceBit sl pos := by simp only [c0CombSliceBit, bit, w, hgetD]
  have hksub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  let rPA := ((rLw.set .x14 (w.ushiftRight (pos % 32))).set .x14 bit).set .x8 (acc <<< 1)
  have sPostA := comb_alu (d := { d with regs := rLw }) (regs' := rPA) (0x6f2 / 2) 0x6fa c0CombPostA
    c0CombPostA_ok
    (by dsimp only [c0CombPostA, c0EvalAluList, c0EvalAluOp, rPA]
        have h14 : rLw.get .x14 = w := by simp [rLw]
        have h11 : rLw.get .x11 = BitVec.ofNat 32 pos := by simp [rLw, rPre, ha1]
        have h8 : rLw.get .x8 = acc := by simp [rLw, rPre, hs0]
        simp only [h14, h11, hsrl,
          RegFile.get_set_same _ (by decide : Reg.x14 ≠ .x0),
          RegFile.get_set_of_ne _ (by decide : Reg.x14 ≠ .x8),
          show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide,
          show (1 : Nat) < 32 by decide, ↓reduceIte, h8, bit])
    (by comb_endPc)
  let rPost := ((rPA.set .x8 ((acc <<< 1) ||| bit)).set
    .x11 (BitVec.ofNat 32 pos - BitVec.ofNat 32 stride)).set .x9 (BitVec.ofNat 32 k)
  have sPostB := comb_alu (d := { d with regs := rPA }) (regs' := rPost) (0x6fa / 2) 0x700
    c0CombPostB c0CombPostB_ok
    (by dsimp only [c0CombPostB, c0EvalAluList, c0EvalAluOp, rPost]
        have h8 : rPA.get .x8 = acc <<< 1 := by simp [rPA]
        have h14 : rPA.get .x14 = bit := by simp [rPA]
        have h11 : rPA.get .x11 = BitVec.ofNat 32 pos := by simp [rPA, rLw, rPre, ha1]
        have h12 : rPA.get .x12 = BitVec.ofNat 32 stride := by simp [rPA, rLw, rPre, ha2]
        have h9 : rPA.get .x9 = BitVec.ofNat 32 (k + 1) := by simp [rPA, rLw, rPre, hs1]
        simp only [h8, h14, h11, h12, h9, hksub,
          RegFile.get_set_of_ne _ (by decide : Reg.x8 ≠ .x11),
          RegFile.get_set_of_ne _ (by decide : Reg.x8 ≠ .x12),
          RegFile.get_set_of_ne _ (by decide : Reg.x8 ≠ .x9),
          RegFile.get_set_of_ne _ (by decide : Reg.x11 ≠ .x9)])
    (by comb_endPc)
  have sBne := C0Reach.step_bne (d := { d with regs := rPost }) (comb_fd 15 0x700) (by decide)
  have hrP9 : rPost.get .x9 = BitVec.ofNat 32 k := by simp [rPost]
  have htaken : (rPost.get .x9 != rPost.get .x0) = decide (k ≠ 0) := by
    rw [hrP9, RegFile.get_x0]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide
  have hnpc : (if (rPost.get .x9 != rPost.get .x0) = true then
      Int64.ofBitVec (((Int64.ofNat 0x700 + -24).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((Int64.ofNat 0x700).toBitVec.setWidth 32 +
        BitVec.ofNat 32 2).zeroExtend 64)) = Int64.ofNat (if k = 0 then 0x702 else 0x6e8) := by
    rw [htaken]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide
  refine ⟨rPost, by simp [rPost, rPA, rLw, rPre], by simp [rPost, rPA, rLw, rPre],
    by simp [rPost, rPA, rLw, rPre], by simp [rPost, rPA, rLw, rPre, ha0],
    by simp [rPost], by simp [rPost, rPA, rLw, rPre, ha2],
    by simp [rPost, hbit], hrP9, ?_⟩
  have hLPre : c0AluListLeak (Int64.ofNat (2 * (0x6e8 / 2))) c0CombPreOps =
      [.fetch 0x6e8#32 4, .fetch 0x6ec#32 2, .fetch 0x6ee#32 2] := by comb_leak
  have hLPA : c0AluListLeak (Int64.ofNat (2 * (0x6f2 / 2))) c0CombPostA =
      [.fetch 0x6f2#32 4, .fetch 0x6f6#32 2, .fetch 0x6f8#32 2] := by comb_leak
  have hLPB : c0AluListLeak (Int64.ofNat (2 * (0x6fa / 2))) c0CombPostB =
      [.fetch 0x6fa#32 2, .fetch 0x6fc#32 2, .fetch 0x6fe#32 2] := by comb_leak
  have hchain := sPre.trans (sLw.trans_eq (c0_nextPc_eq_state (by decide))
    (sPostA.trans (sPostB.trans sBne)))
  refine hchain.cast (by simp only [hnpc]) ?_
  rw [hLPre, hLPA, hLPB]
  simp only [c0CombExtractIterLeak, htaken, List.cons_append, List.nil_append,
    show (Int64.ofNat 0x6f0).toBitVec.setWidth 32 = 0x6f0#32 from rfl,
    show (Int64.ofNat 0x700).toBitVec.setWidth 32 = 0x700#32 from rfl]

/-- **Verified `comb3c_extract` (`0x6dc..0x714`):** 55-cycle pure constant-time signed 4-bit
comb extractor. Computes `idx ∈ [0, 7]` in `a2 (x12)` and `neg_mask ∈ {0, -1}` in `t2 (x7)`
while preserving `dmem`, `ra (x1)`, `sp (x2)`, `t0 (x5)`, `a0 (x10)`. -/
theorem c0Comb3cExtract_reach {d : MachineData 32} {slPtr retPc : BitVec 32}
    {sl : List (BitVec 32)} {bitPos stride : Nat}
    (hlen : sl.length = 3) (hal : slPtr.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hS : HasWords32 d.dmem slPtr sl)
    (ha0 : d.regs.get .x10 = slPtr) (ha1 : d.regs.get .x11 = BitVec.ofNat 32 bitPos)
    (ha2 : d.regs.get .x12 = BitVec.ofNat 32 stride) (hra : d.regs.get .x1 = retPc)
    (hbound : bitPos + 3 * stride < 96) :
    let s0 := c0CombExtractAcc sl stride 4 (bitPos + 3 * stride) 0#32
    let mask := s0.ushiftRight 3 + 0xffffffff#32
    let idx := (s0 ^^^ mask) &&& 7#32
    ∃ r',
      r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧ r'.get .x5 = d.regs.get .x5 ∧
      r'.get .x10 = slPtr ∧ r'.get .x12 = idx ∧ r'.get .x7 = mask ∧
      C0Reach ⟨d, Int64.ofNat 0x6dc⟩
        ⟨{ d with regs := r' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (c0CombExtractLeak slPtr bitPos stride retPc) := by
  have hsubNat : ∀ a b : Nat, b ≤ a → a < 2 ^ 32 →
      BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := fun a b hba ha => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have h3s : BitVec.ofNat 32 bitPos +
      (BitVec.ofNat 32 stride + BitVec.ofNat 32 stride + BitVec.ofNat 32 stride) =
      BitVec.ofNat 32 (bitPos + 3 * stride) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨rProA, hrProA⟩ : ∃ r, (d.regs.set .x8 0#32).set .x9 4#32 = r := ⟨_, rfl⟩
  have sProA := comb_alu (d := d) (regs' := rProA) (0x6dc / 2) 0x6e0 c0CombProA c0CombProA_ok
    (by dsimp only [c0CombProA, c0EvalAluList, c0EvalAluOp]
        simp only [RegFile.get_x0, BitVec.zero_add,
          show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
          show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide, hrProA])
    (by comb_endPc)
  have hrPAKeep (r : Reg) (h8 : r ≠ .x8 := by decide) (h9 : r ≠ .x9 := by decide) :
      rProA.get r = d.regs.get r := by
    rw [← hrProA, RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h8.symm]
  obtain ⟨rPro, hrPro⟩ : ∃ r,
    ((rProA.set .x13 (BitVec.ofNat 32 stride + BitVec.ofNat 32 stride)).set
      .x13 (BitVec.ofNat 32 stride + BitVec.ofNat 32 stride + BitVec.ofNat 32 stride)).set
      .x11 (BitVec.ofNat 32 (bitPos + 3 * stride)) = r := ⟨_, rfl⟩
  have sProB := comb_alu (d := { d with regs := rProA }) (regs' := rPro) (0x6e0 / 2) 0x6e8
    c0CombProB c0CombProB_ok
    (by dsimp only [c0CombProB, c0EvalAluList, c0EvalAluOp]
        have h11 : rProA.get .x11 = BitVec.ofNat 32 bitPos := by rw [hrPAKeep .x11, ha1]
        have h12 : rProA.get .x12 = BitVec.ofNat 32 stride := by rw [hrPAKeep .x12, ha2]
        simp only [h11, h12, h3s,
          RegFile.get_set_same _ (by decide : Reg.x13 ≠ .x0),
          RegFile.get_set_of_ne _ (by decide : Reg.x13 ≠ .x12),
          RegFile.get_set_of_ne _ (by decide : Reg.x13 ≠ .x11), hrPro])
    (by comb_endPc)
  have hrProKeep (r : Reg) (h11 : r ≠ .x11 := by decide) (h13 : r ≠ .x13 := by decide) :
      rPro.get r = rProA.get r := by
    rw [← hrPro, RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h13.symm,
      RegFile.get_set_of_ne _ h13.symm]
  obtain ⟨ri1, hr1_1, hr1_2, hr1_5, hr1_10, hr1_11, hr1_12, hr1_8, hr1_9, l1⟩ :=
    c0CombExtract_step (d := { d with regs := rPro }) (pos := bitPos + 3 * stride)
      (stride := stride) (k := 3) (acc := 0#32) hlen hal hS
      (by rw [hrProKeep .x10, hrPAKeep .x10, ha0])
      (by rw [← hrPro]; exact RegFile.get_set_same _ (by decide : Reg.x11 ≠ .x0) _)
      (by rw [hrProKeep .x12, hrPAKeep .x12, ha2])
      (by rw [hrProKeep .x8, ← hrProA, RegFile.get_set_of_ne _ (by decide : Reg.x9 ≠ .x8)]
          exact RegFile.get_set_same _ (by decide : Reg.x8 ≠ .x0) _)
      (by rw [hrProKeep .x9, ← hrProA]; exact RegFile.get_set_same _ (by decide : Reg.x9 ≠ .x0) _)
      hbound (by decide)
  rw [hsubNat (bitPos + 3 * stride) stride (by omega) (by omega),
    show bitPos + 3 * stride - stride = bitPos + 2 * stride by omega] at hr1_11
  obtain ⟨ri2, hr2_1, hr2_2, hr2_5, hr2_10, hr2_11, hr2_12, hr2_8, hr2_9, l2⟩ :=
    c0CombExtract_step (d := { d with regs := ri1 }) hlen hal hS
      hr1_10 hr1_11 hr1_12 hr1_8 hr1_9 (by omega) (by decide)
  rw [hsubNat (bitPos + 2 * stride) stride (by omega) (by omega),
    show bitPos + 2 * stride - stride = bitPos + stride by omega] at hr2_11
  obtain ⟨ri3, hr3_1, hr3_2, hr3_5, hr3_10, hr3_11, hr3_12, hr3_8, hr3_9, l3⟩ :=
    c0CombExtract_step (d := { d with regs := ri2 }) hlen hal hS
      hr2_10 hr2_11 hr2_12 hr2_8 hr2_9 (by omega) (by decide)
  rw [hsubNat (bitPos + stride) stride (by omega) (by omega),
    show bitPos + stride - stride = bitPos by omega] at hr3_11
  obtain ⟨ri4, hr4_1, hr4_2, hr4_5, hr4_10, _, _, hr4_8, _, l4⟩ :=
    c0CombExtract_step (d := { d with regs := ri3 }) hlen hal hS
      hr3_10 hr3_11 hr3_12 hr3_8 hr3_9 (by omega) (by decide)
  have hs0_eq : ri4.get .x8 = c0CombExtractAcc sl stride 4 (bitPos + 3 * stride) 0#32 := by
    rw [hr4_8]
    simp only [c0CombExtractAcc, show bitPos + 3 * stride - stride = bitPos + 2 * stride by omega,
      show bitPos + 2 * stride - stride = bitPos + stride by omega,
      show bitPos + stride - stride = bitPos by omega]
  let s0 := c0CombExtractAcc sl stride 4 (bitPos + 3 * stride) 0#32
  let mask := s0.ushiftRight 3 + 0xffffffff#32
  let idx := (s0 ^^^ mask) &&& 7#32
  obtain ⟨rEA, hrEA⟩ : ∃ r,
    ((ri4.set .x15 (s0.ushiftRight 3)).set .x15 mask).set .x12 (s0 ^^^ mask) = r :=
    ⟨_, rfl⟩
  have sEpiA := comb_alu (d := { d with regs := ri4 }) (regs' := rEA) (0x702 / 2) 0x70c c0CombEpiA
    c0CombEpiA_ok
    (by dsimp only [c0CombEpiA, c0EvalAluList, c0EvalAluOp]
        simp only [hs0_eq, s0, show (3 : Nat) < 32 by decide, ↓reduceIte,
          RegFile.get_set_same _ (by decide : Reg.x15 ≠ .x0),
          RegFile.get_set_of_ne _ (by decide : Reg.x15 ≠ .x8),
          show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide, mask, hrEA])
    (by comb_endPc)
  obtain ⟨rEpi, hrEpi⟩ : ∃ r, (rEA.set .x12 idx).set .x7 mask = r := ⟨_, rfl⟩
  have sEpiB := comb_alu (d := { d with regs := rEA }) (regs' := rEpi) (0x70c / 2) 0x710 c0CombEpiB
    c0CombEpiB_ok
    (by dsimp only [c0CombEpiB, c0EvalAluList, c0EvalAluOp]
        have h12 : rEA.get .x12 = s0 ^^^ mask := by
          rw [← hrEA]; exact RegFile.get_set_same _ (by decide : Reg.x12 ≠ .x0) _
        have h15 : rEA.get .x15 = mask := by
          rw [← hrEA, RegFile.get_set_of_ne _ (by decide : Reg.x12 ≠ .x15),
            RegFile.get_set_same _ (by decide : Reg.x15 ≠ .x0)]
        simp only [h12, h15, show (7 : Int64).toBitVec.setWidth 32 = 7#32 by decide,
          RegFile.get_set_of_ne _ (by decide : Reg.x12 ≠ .x15), RegFile.get_x0, BitVec.zero_add,
          idx, hrEpi])
    (by comb_endPc)
  have hrEKeep (r : Reg) (h7 : r ≠ .x7 := by decide) (h12 : r ≠ .x12 := by decide)
      (h15 : r ≠ .x15 := by decide) : rEpi.get r = ri4.get r := by
    rw [← hrEpi, RegFile.get_set_of_ne _ h7.symm, RegFile.get_set_of_ne _ h12.symm,
      ← hrEA, RegFile.get_set_of_ne _ h12.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h15.symm]
  have hra_rEpi : rEpi.get .x1 = retPc := by
    rw [hrEKeep .x1, hr4_1, hr3_1, hr2_1, hr1_1, hrProKeep .x1, hrPAKeep .x1, hra]
  have sRet := C0Reach.step_jalr (d := { d with regs := rEpi }) (comb_fd 21 0x710)
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨rEpi, hra_rEpi,
    by rw [hrEKeep .x2, hr4_2, hr3_2, hr2_2, hr1_2, hrProKeep .x2, hrPAKeep .x2],
    by rw [hrEKeep .x5, hr4_5, hr3_5, hr2_5, hr1_5, hrProKeep .x5, hrPAKeep .x5],
    by rw [hrEKeep .x10, hr4_10],
    by rw [← hrEpi, RegFile.get_set_of_ne _ (by decide : Reg.x7 ≠ .x12),
      RegFile.get_set_same _ (by decide : Reg.x12 ≠ .x0)],
    by rw [← hrEpi]; exact RegFile.get_set_same _ (by decide : Reg.x7 ≠ .x0) _, ?_⟩
  have hLProA : c0AluListLeak (Int64.ofNat (2 * (0x6dc / 2))) c0CombProA =
      [.fetch 0x6dc#32 2, .fetch 0x6de#32 2] := by comb_leak
  have hLProB : c0AluListLeak (Int64.ofNat (2 * (0x6e0 / 2))) c0CombProB =
      [.fetch 0x6e0#32 4, .fetch 0x6e4#32 2, .fetch 0x6e6#32 2] := by comb_leak
  have hLEpiA : c0AluListLeak (Int64.ofNat (2 * (0x702 / 2))) c0CombEpiA =
      [.fetch 0x702#32 4, .fetch 0x706#32 2, .fetch 0x708#32 4] := by comb_leak
  have hLEpiB : c0AluListLeak (Int64.ofNat (2 * (0x70c / 2))) c0CombEpiB =
      [.fetch 0x70c#32 2, .fetch 0x70e#32 2] := by comb_leak
  have hall := sProA.trans (sProB.trans (l1.trans (l2.trans (l3.trans (l4.trans
    (sEpiA.trans (sEpiB.trans sRet)))))))
  refine hall.cast (by simp only [RegFile.set_x0, hra_rEpi, hretEq]) ?_
  rw [hLProA, hLProB, hLEpiA, hLEpiB]
  simp only [c0CombExtractLeak, hra_rEpi, hretEq, List.append_assoc, List.cons_append,
    List.nil_append, show decide (3 ≠ 0) = true from rfl, show decide (2 ≠ 0) = true from rfl,
    show decide (1 ≠ 0) = true from rfl, show decide (0 ≠ 0) = false from rfl,
    show (Int64.ofNat 0x710).toBitVec.setWidth 32 = 0x710#32 from rfl]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
