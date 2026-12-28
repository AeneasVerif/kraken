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

private theorem c0EvalAluList_cons {sz : Nat} {op : Operation} {rest : List (Nat × Operation)}
    {r r1 r2 : RegFile 32} (h1 : c0EvalAluOp op r = some r1)
    (h2 : c0EvalAluList rest r1 = some r2) :
    c0EvalAluList ((sz, op) :: rest) r = some r2 := by
  simp only [c0EvalAluList, h1, h2]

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
  have hpre : ∃ rPre, c0EvalAluList c0CombPreOps d.regs = some rPre ∧
      rPre.get .x13 = slPtr + BitVec.ofNat 32 (4 * (pos / 32)) ∧
      (∀ r, r ≠ .x13 → rPre.get r = d.regs.get r) := by
    generalize hr1 : d.regs.set .x13 ((BitVec.ofNat 32 pos).ushiftRight 5) = r1
    generalize hr2 : r1.set .x13 (BitVec.ofNat 32 (4 * (pos / 32))) = r2
    generalize hr3 : r2.set .x13 (slPtr + BitVec.ofNat 32 (4 * (pos / 32))) = r3
    have h1_13 : r1.get .x13 = (BitVec.ofNat 32 pos).ushiftRight 5 := by
      rw [← hr1]
      exact RegFile.get_set_same _ (by decide) _
    have h2_13 : r2.get .x13 = BitVec.ofNat 32 (4 * (pos / 32)) := by
      rw [← hr2]
      exact RegFile.get_set_same _ (by decide) _
    have h2_10 : r2.get .x10 = slPtr := by
      rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1, RegFile.get_set_of_ne _ (by decide),
        ha0]
    refine ⟨r3, ?_, by
      rw [← hr3]
      exact RegFile.get_set_same _ (by decide) _,
      fun r hr => by
        rw [← hr3, RegFile.get_set_of_ne _ hr.symm, ← hr2, RegFile.get_set_of_ne _ hr.symm,
          ← hr1, RegFile.get_set_of_ne _ hr.symm]⟩
    have h5lt : 5 < 32 := by decide
    have h2lt : 2 < 32 := by decide
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, ha1, h5lt, ↓reduceIte, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, h1_13, hsh, h2lt, ↓reduceIte, hr2])
        (c0EvalAluList_cons (r1 := r3)
          (by simp only [c0EvalAluOp, h2_13, h2_10, haddr, hr3]) rfl))
  obtain ⟨rPre, hevPre, hrPre13, hrPreKeep⟩ := hpre
  have sPre := C0Reach.step_aluList (d := d) (i := 0x6e8 / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombPreOps_ok hevPre
  have h0add : slPtr + BitVec.ofNat 32 (4 * (pos / 32)) + (0 : Int64).toBitVec.setWidth 32 =
      slPtr + BitVec.ofNat 32 (4 * (pos / 32)) := by
    change slPtr + BitVec.ofNat 32 (4 * (pos / 32)) + 0#32 = _
    exact BitVec.add_zero _
  have sLw := C0Reach.step_lw (d := { d with regs := rPre })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0CombExtractBlock_ok (k := 8) (pc := 0x6f0)
      (by decide) (by decide) (by decide))
    (by
      rw [hrPre13]
      exact h0add) hword halA
  let w := sl[pos / 32]'(by omega)
  generalize hrLw : rPre.set .x14 w = rLw
  have hsrl : w.ushiftRight ((BitVec.ofNat 32 pos).toNat % 32) = w.ushiftRight (pos % 32) := by
    have : (BitVec.ofNat 32 pos).toNat % 32 = pos % 32 := by
      simp only [BitVec.toNat_ofNat]
      omega
    rw [this]
  let bit := (w.ushiftRight (pos % 32)) &&& 1#32
  have hbit : bit = c0CombSliceBit sl pos := by simp only [c0CombSliceBit, bit, w, hgetD]
  have hksub : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hrLwKeep : ∀ r, r ≠ .x14 → rLw.get r = rPre.get r := fun r hr => by
    rw [← hrLw, RegFile.get_set_of_ne _ hr.symm]
  have hrLw11 : rLw.get .x11 = BitVec.ofNat 32 pos := by
    rw [hrLwKeep .x11 (by decide), hrPreKeep .x11 (by decide), ha1]
  have hrLw12 : rLw.get .x12 = BitVec.ofNat 32 stride := by
    rw [hrLwKeep .x12 (by decide), hrPreKeep .x12 (by decide), ha2]
  have hrLw8 : rLw.get .x8 = acc := by
    rw [hrLwKeep .x8 (by decide), hrPreKeep .x8 (by decide), hs0]
  have hrLw9 : rLw.get .x9 = BitVec.ofNat 32 (k + 1) := by
    rw [hrLwKeep .x9 (by decide), hrPreKeep .x9 (by decide), hs1]
  have hrLw14 : rLw.get .x14 = w := by
    rw [← hrLw]
    exact RegFile.get_set_same _ (by decide) _
  have hpostA : ∃ rPA, c0EvalAluList c0CombPostA rLw = some rPA ∧
      rPA.get .x14 = bit ∧ rPA.get .x8 = acc <<< 1 ∧
      (∀ r, r ≠ .x14 → r ≠ .x8 → rPA.get r = rLw.get r) := by
    generalize hr1 : rLw.set .x14 (w.ushiftRight (pos % 32)) = r1
    generalize hr2 : r1.set .x14 bit = r2
    generalize hr3 : r2.set .x8 (acc <<< 1) = r3
    have h1_14 : r1.get .x14 = w.ushiftRight (pos % 32) := by
      rw [← hr1]
      exact RegFile.get_set_same _ (by decide) _
    have h2_8 : r2.get .x8 = acc := by
      rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1, RegFile.get_set_of_ne _ (by decide),
        hrLw8]
    refine ⟨r3, ?_,
      by
        rw [← hr3, RegFile.get_set_of_ne _ (by decide), ← hr2]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hr3]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h14 h8 => by
        rw [← hr3, RegFile.get_set_of_ne _ h8.symm, ← hr2, RegFile.get_set_of_ne _ h14.symm,
          ← hr1, RegFile.get_set_of_ne _ h14.symm]⟩
    have h1lt : 1 < 32 := by decide
    have h1b : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, hrLw14, hrLw11, hsrl, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, h1_14, h1b, bit, hr2])
        (c0EvalAluList_cons (r1 := r3)
          (by simp only [c0EvalAluOp, h2_8, h1lt, ↓reduceIte, hr3]) rfl))
  obtain ⟨rPA, hevPA, hrPA14, hrPA8, hrPAKeep⟩ := hpostA
  have sPostA := C0Reach.step_aluList (d := { d with regs := rLw }) (i := 0x6f2 / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombPostA_ok hevPA
  have hrPA11 : rPA.get .x11 = BitVec.ofNat 32 pos := by
    rw [hrPAKeep .x11 (by decide) (by decide), hrLw11]
  have hrPA12 : rPA.get .x12 = BitVec.ofNat 32 stride := by
    rw [hrPAKeep .x12 (by decide) (by decide), hrLw12]
  have hrPA9 : rPA.get .x9 = BitVec.ofNat 32 (k + 1) := by
    rw [hrPAKeep .x9 (by decide) (by decide), hrLw9]
  have hpostB : ∃ rPost, c0EvalAluList c0CombPostB rPA = some rPost ∧
      rPost.get .x8 = (acc <<< 1) ||| bit ∧
      rPost.get .x9 = BitVec.ofNat 32 k ∧
      rPost.get .x11 = BitVec.ofNat 32 pos - BitVec.ofNat 32 stride ∧
      (∀ r, r ≠ .x8 → r ≠ .x11 → r ≠ .x9 → rPost.get r = rPA.get r) := by
    generalize hr1 : rPA.set .x8 ((acc <<< 1) ||| bit) = r1
    generalize hr2 : r1.set .x11 (BitVec.ofNat 32 pos - BitVec.ofNat 32 stride) = r2
    generalize hr3 : r2.set .x9 (BitVec.ofNat 32 k) = r3
    have h1_11 : r1.get .x11 = BitVec.ofNat 32 pos := by
      rw [← hr1, RegFile.get_set_of_ne _ (by decide), hrPA11]
    have h1_12 : r1.get .x12 = BitVec.ofNat 32 stride := by
      rw [← hr1, RegFile.get_set_of_ne _ (by decide), hrPA12]
    have h2_9 : r2.get .x9 = BitVec.ofNat 32 (k + 1) := by
      rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1, RegFile.get_set_of_ne _ (by decide),
        hrPA9]
    refine ⟨r3, ?_,
      by
        rw [← hr3, RegFile.get_set_of_ne _ (by decide), ← hr2, RegFile.get_set_of_ne _ (by decide),
          ← hr1]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hr3]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hr3, RegFile.get_set_of_ne _ (by decide), ← hr2]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h8 h11 h9 => by
        rw [← hr3, RegFile.get_set_of_ne _ h9.symm, ← hr2, RegFile.get_set_of_ne _ h11.symm,
          ← hr1, RegFile.get_set_of_ne _ h8.symm]⟩
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, hrPA8, hrPA14, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, h1_11, h1_12, hr2])
        (c0EvalAluList_cons (r1 := r3)
          (by simp only [c0EvalAluOp, h2_9, hksub, hr3]) rfl))
  obtain ⟨rPost, hevPB, hrP8, hrP9, hrP11, hrPKeep⟩ := hpostB
  have sPostB := C0Reach.step_aluList (d := { d with regs := rPA }) (i := 0x6fa / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombPostB_ok hevPB
  have sBne := C0Reach.step_bne (d := { d with regs := rPost })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0CombExtractBlock_ok (k := 15) (pc := 0x700)
      (by decide) (by decide) (by decide)) (by decide)
  have hrP0 : rPost.get .x0 = 0#32 := by
    rw [hrPKeep .x0 (by decide) (by decide) (by decide), hrPAKeep .x0 (by decide) (by decide),
      hrLwKeep .x0 (by decide), hrPreKeep .x0 (by decide), RegFile.get_x0]
  have htaken : (rPost.get .x9 != rPost.get .x0) = decide (k ≠ 0) := by
    rw [hrP9, hrP0]
    cases k with
    | zero => decide
    | succ k' =>
      simp only [Nat.succ_ne_zero, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
      intro h
      have hn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at hn
      omega
  have hnpc : (if (rPost.get .x9 != rPost.get .x0) = true then
      Int64.ofBitVec (((Int64.ofNat 0x700 + -24).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((Int64.ofNat 0x700).toBitVec.setWidth 32 +
        BitVec.ofNat 32 2).zeroExtend 64)) = Int64.ofNat (if k = 0 then 0x702 else 0x6e8) := by
    rw [htaken]
    by_cases hk0 : k = 0
    · subst hk0
      decide
    · have hdt : decide (k ≠ 0) = true := decide_eq_true hk0
      simp only [hdt, hk0, ↓reduceIte]
      decide
  have hkeep : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x8 → r ≠ .x11 → r ≠ .x9 →
      rPost.get r = d.regs.get r := fun r h13 h14 h8 h11 h9 => by
    rw [hrPKeep r h8 h11 h9, hrPAKeep r h14 h8, hrLwKeep r h14, hrPreKeep r h13]
  refine ⟨rPost, hkeep .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hkeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide), ha0],
    hrP11, by rw [hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide), ha2],
    by rw [hrP8, hbit], hrP9, ?_⟩
  have hpPre : c0AluListEndPc (Int64.ofNat (2 * (0x6e8 / 2))) c0CombPreOps =
      Int64.ofNat 0x6f0 := by
    unfold c0CombPreOps
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hpPA : c0AluListEndPc (Int64.ofNat (2 * (0x6f2 / 2))) c0CombPostA =
      Int64.ofNat (2 * (0x6fa / 2)) := by
    unfold c0CombPostA
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hpPB : c0AluListEndPc (Int64.ofNat (2 * (0x6fa / 2))) c0CombPostB =
      Int64.ofNat 0x700 := by
    unfold c0CombPostB
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLPre : c0AluListLeak (Int64.ofNat (2 * (0x6e8 / 2))) c0CombPreOps =
      [.fetch 0x6e8#32 4, .fetch 0x6ec#32 2, .fetch 0x6ee#32 2] := by
    unfold c0CombPreOps
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLPA : c0AluListLeak (Int64.ofNat (2 * (0x6f2 / 2))) c0CombPostA =
      [.fetch 0x6f2#32 4, .fetch 0x6f6#32 2, .fetch 0x6f8#32 2] := by
    unfold c0CombPostA
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLPB : c0AluListLeak (Int64.ofNat (2 * (0x6fa / 2))) c0CombPostB =
      [.fetch 0x6fa#32 2, .fetch 0x6fc#32 2, .fetch 0x6fe#32 2] := by
    unfold c0CombPostB
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hchain :=
    sPre.trans_eq (congrArg (fun p => ({ data := { d with regs := rPre }, pc := p } :
        MachineState 32)) hpPre)
    (sLw.trans_eq (by
      rw [hrLw]
      exact c0_nextPc_eq_state (by decide))
    (sPostA.trans_eq (congrArg (fun p => ({ data := { d with regs := rPA }, pc := p } :
        MachineState 32)) hpPA)
    (sPostB.trans_eq (congrArg (fun p => ({ data := { d with regs := rPost }, pc := p } :
        MachineState 32)) hpPB) sBne)))
  exact hchain.cast (congrArg (fun p => ({ data := { d with regs := rPost }, pc := p } :
      MachineState 32)) hnpc) (by
    rw [hLPre, hLPA, hLPB]
    simp only [c0CombExtractIterLeak, htaken, List.cons_append, List.nil_append,
      show (Int64.ofNat 0x6f0).toBitVec.setWidth 32 = 0x6f0#32 from rfl,
      show (Int64.ofNat 0x700).toBitVec.setWidth 32 = 0x700#32 from rfl])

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
  have hproA : ∃ rProA, c0EvalAluList c0CombProA d.regs = some rProA ∧
      rProA.get .x8 = 0#32 ∧ rProA.get .x9 = 4#32 ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → rProA.get r = d.regs.get r) := by
    generalize hr1 : d.regs.set .x8 0#32 = r1
    generalize hr2 : r1.set .x9 4#32 = r2
    refine ⟨r2, ?_,
      by
        rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hr2]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h8 h9 => by
        rw [← hr2, RegFile.get_set_of_ne _ h9.symm, ← hr1, RegFile.get_set_of_ne _ h8.symm]⟩
    have h0b : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4b : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, RegFile.get_x0, h0b, BitVec.zero_add, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, RegFile.get_x0, h4b, BitVec.zero_add, hr2]) rfl)
  obtain ⟨rProA, hevProA, hrPA8, hrPA9, hrPAKeep⟩ := hproA
  have sProA := C0Reach.step_aluList (d := d) (i := 0x6dc / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombProA_ok hevProA
  have hrPA11 : rProA.get .x11 = BitVec.ofNat 32 bitPos := by
    rw [hrPAKeep .x11 (by decide) (by decide), ha1]
  have hrPA12 : rProA.get .x12 = BitVec.ofNat 32 stride := by
    rw [hrPAKeep .x12 (by decide) (by decide), ha2]
  have hproB : ∃ rPro, c0EvalAluList c0CombProB rProA = some rPro ∧
      rPro.get .x11 = BitVec.ofNat 32 (bitPos + 3 * stride) ∧
      (∀ r, r ≠ .x13 → r ≠ .x11 → rPro.get r = rProA.get r) := by
    generalize hr1 : rProA.set .x13 (BitVec.ofNat 32 stride + BitVec.ofNat 32 stride) = r1
    generalize hr2 : r1.set .x13
      (BitVec.ofNat 32 stride + BitVec.ofNat 32 stride + BitVec.ofNat 32 stride) = r2
    generalize hr3 : r2.set .x11 (BitVec.ofNat 32 (bitPos + 3 * stride)) = r3
    have h1_13 : r1.get .x13 = BitVec.ofNat 32 stride + BitVec.ofNat 32 stride := by
      rw [← hr1]
      exact RegFile.get_set_same _ (by decide) _
    have h1_12 : r1.get .x12 = BitVec.ofNat 32 stride := by
      rw [← hr1, RegFile.get_set_of_ne _ (by decide), hrPA12]
    have h2_11 : r2.get .x11 = BitVec.ofNat 32 bitPos := by
      rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1, RegFile.get_set_of_ne _ (by decide),
        hrPA11]
    have h2_13 : r2.get .x13 =
        BitVec.ofNat 32 stride + BitVec.ofNat 32 stride + BitVec.ofNat 32 stride := by
      rw [← hr2]
      exact RegFile.get_set_same _ (by decide) _
    refine ⟨r3, ?_, by
      rw [← hr3]
      exact RegFile.get_set_same _ (by decide) _,
      fun r h13 h11 => by
        rw [← hr3, RegFile.get_set_of_ne _ h11.symm, ← hr2, RegFile.get_set_of_ne _ h13.symm,
          ← hr1, RegFile.get_set_of_ne _ h13.symm]⟩
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, hrPA12, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, h1_13, h1_12, hr2])
        (c0EvalAluList_cons (r1 := r3)
          (by simp only [c0EvalAluOp, h2_11, h2_13, h3s, hr3]) rfl))
  obtain ⟨rPro, hevProB, hrPro11, hrPBKeep⟩ := hproB
  have sProB := C0Reach.step_aluList (d := { d with regs := rProA }) (i := 0x6e0 / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombProB_ok hevProB
  have hrProKeep : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x13 → r ≠ .x11 →
      rPro.get r = d.regs.get r := fun r h8 h9 h13 h11 => by
    rw [hrPBKeep r h13 h11, hrPAKeep r h8 h9]
  have hrPro8 : rPro.get .x8 = 0#32 := by rw [hrPBKeep .x8 (by decide) (by decide), hrPA8]
  have hrPro9 : rPro.get .x9 = 4#32 := by rw [hrPBKeep .x9 (by decide) (by decide), hrPA9]
  obtain ⟨ri1, hr1_1, hr1_2, hr1_5, hr1_10, hr1_11, hr1_12, hr1_8, hr1_9, l1⟩ :=
    c0CombExtract_step (d := { d with regs := rPro }) hlen hal hS
      (by rw [hrProKeep .x10 (by decide) (by decide) (by decide) (by decide), ha0]) hrPro11
      (by rw [hrProKeep .x12 (by decide) (by decide) (by decide) (by decide), ha2]) hrPro8 hrPro9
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
  have hepiA : ∃ rEA, c0EvalAluList c0CombEpiA ri4 = some rEA ∧
      rEA.get .x15 = mask ∧ rEA.get .x12 = s0 ^^^ mask ∧
      (∀ r, r ≠ .x15 → r ≠ .x12 → rEA.get r = ri4.get r) := by
    generalize hr1 : ri4.set .x15 (s0.ushiftRight 3) = r1
    generalize hr2 : r1.set .x15 mask = r2
    generalize hr3 : r2.set .x12 (s0 ^^^ mask) = r3
    have h1_15 : r1.get .x15 = s0.ushiftRight 3 := by
      rw [← hr1]
      exact RegFile.get_set_same _ (by decide) _
    have h2_8 : r2.get .x8 = s0 := by
      rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1, RegFile.get_set_of_ne _ (by decide),
        hs0_eq]
    have h2_15 : r2.get .x15 = mask := by
      rw [← hr2]
      exact RegFile.get_set_same _ (by decide) _
    refine ⟨r3, ?_,
      by
        rw [← hr3, RegFile.get_set_of_ne _ (by decide), ← hr2]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hr3]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h15 h12 => by
        rw [← hr3, RegFile.get_set_of_ne _ h12.symm, ← hr2, RegFile.get_set_of_ne _ h15.symm,
          ← hr1, RegFile.get_set_of_ne _ h15.symm]⟩
    have h3lt : 3 < 32 := by decide
    have hneg1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, hs0_eq, s0, h3lt, ↓reduceIte, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, h1_15, hneg1, mask, hr2])
        (c0EvalAluList_cons (r1 := r3)
          (by simp only [c0EvalAluOp, h2_8, h2_15, hr3]) rfl))
  obtain ⟨rEA, hevEA, hrEA15, hrEA12, hrEAKeep⟩ := hepiA
  have sEpiA := C0Reach.step_aluList (d := { d with regs := ri4 }) (i := 0x702 / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombEpiA_ok hevEA
  have hepiB : ∃ rEpi, c0EvalAluList c0CombEpiB rEA = some rEpi ∧
      rEpi.get .x12 = idx ∧ rEpi.get .x7 = mask ∧
      (∀ r, r ≠ .x12 → r ≠ .x7 → rEpi.get r = rEA.get r) := by
    generalize hr1 : rEA.set .x12 idx = r1
    generalize hr2 : r1.set .x7 mask = r2
    have h1_15 : r1.get .x15 = mask := by
      rw [← hr1, RegFile.get_set_of_ne _ (by decide), hrEA15]
    refine ⟨r2, ?_,
      by
        rw [← hr2, RegFile.get_set_of_ne _ (by decide), ← hr1]
        exact RegFile.get_set_same _ (by decide) _,
      by
        rw [← hr2]
        exact RegFile.get_set_same _ (by decide) _,
      fun r h12 h7 => by
        rw [← hr2, RegFile.get_set_of_ne _ h7.symm, ← hr1, RegFile.get_set_of_ne _ h12.symm]⟩
    have h7b : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    refine c0EvalAluList_cons (r1 := r1)
      (by simp only [c0EvalAluOp, hrEA12, h7b, idx, hr1])
      (c0EvalAluList_cons (r1 := r2)
        (by simp only [c0EvalAluOp, RegFile.get_x0, h1_15, BitVec.zero_add, hr2]) rfl)
  obtain ⟨rEpi, hevEB, hrE12, hrE7, hrEBKeep⟩ := hepiB
  have sEpiB := C0Reach.step_aluList (d := { d with regs := rEA }) (i := 0x70c / 2)
    (by
        rw [c0TextHws_length]
        decide) c0CombEpiB_ok hevEB
  have hrEKeep : ∀ r, r ≠ .x15 → r ≠ .x12 → r ≠ .x7 → rEpi.get r = ri4.get r :=
    fun r h15 h12 h7 => by rw [hrEBKeep r h12 h7, hrEAKeep r h15 h12]
  have hra_rEpi : rEpi.get .x1 = retPc := by
    rw [hrEKeep .x1 (by decide) (by decide) (by decide), hr4_1, hr3_1, hr2_1, hr1_1,
      hrProKeep .x1 (by decide) (by decide) (by decide) (by decide), hra]
  have sRet := C0Reach.step_jalr (d := { d with regs := rEpi })
    (c0_fetch_nth (by
        rw [c0TextHws_length]
        decide) c0CombExtractBlock_ok (k := 21) (pc := 0x710)
      (by decide) (by decide) (by decide))
  refine ⟨rEpi, hra_rEpi,
    by rw [hrEKeep .x2 (by decide) (by decide) (by decide), hr4_2, hr3_2, hr2_2, hr1_2,
        hrProKeep .x2 (by decide) (by decide) (by decide) (by decide)],
    by rw [hrEKeep .x5 (by decide) (by decide) (by decide), hr4_5, hr3_5, hr2_5, hr1_5,
        hrProKeep .x5 (by decide) (by decide) (by decide) (by decide)],
    by rw [hrEKeep .x10 (by decide) (by decide) (by decide), hr4_10],
    hrE12, hrE7, ?_⟩
  have hpProA : c0AluListEndPc (Int64.ofNat (2 * (0x6dc / 2))) c0CombProA =
      Int64.ofNat (2 * (0x6e0 / 2)) := by
    unfold c0CombProA
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hpProB : c0AluListEndPc (Int64.ofNat (2 * (0x6e0 / 2))) c0CombProB =
      Int64.ofNat 0x6e8 := by
    unfold c0CombProB
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hpEpiA : c0AluListEndPc (Int64.ofNat (2 * (0x702 / 2))) c0CombEpiA =
      Int64.ofNat (2 * (0x70c / 2)) := by
    unfold c0CombEpiA
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hpEpiB : c0AluListEndPc (Int64.ofNat (2 * (0x70c / 2))) c0CombEpiB =
      Int64.ofNat 0x710 := by
    unfold c0CombEpiB
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLProA : c0AluListLeak (Int64.ofNat (2 * (0x6dc / 2))) c0CombProA =
      [.fetch 0x6dc#32 2, .fetch 0x6de#32 2] := by
    unfold c0CombProA
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLProB : c0AluListLeak (Int64.ofNat (2 * (0x6e0 / 2))) c0CombProB =
      [.fetch 0x6e0#32 4, .fetch 0x6e4#32 2, .fetch 0x6e6#32 2] := by
    unfold c0CombProB
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLEpiA : c0AluListLeak (Int64.ofNat (2 * (0x702 / 2))) c0CombEpiA =
      [.fetch 0x702#32 4, .fetch 0x706#32 2, .fetch 0x708#32 4] := by
    unfold c0CombEpiA
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hLEpiB : c0AluListLeak (Int64.ofNat (2 * (0x70c / 2))) c0CombEpiB =
      [.fetch 0x70c#32 2, .fetch 0x70e#32 2] := by
    unfold c0CombEpiB
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hall :=
    sProA.trans_eq (congrArg (fun p => ({ data := { d with regs := rProA }, pc := p } :
        MachineState 32)) hpProA)
    (sProB.trans_eq (congrArg (fun p => ({ data := { d with regs := rPro }, pc := p } :
        MachineState 32)) hpProB)
    (l1.trans_eq rfl
    (l2.trans_eq rfl
    (l3.trans_eq rfl
    (l4.trans_eq rfl
    (sEpiA.trans_eq (congrArg (fun p => ({ data := { d with regs := rEA }, pc := p } :
        MachineState 32)) hpEpiA)
    (sEpiB.trans_eq (congrArg (fun p => ({ data := { d with regs := rEpi }, pc := p } :
        MachineState 32)) hpEpiB) sRet)))))))
  have hretEven : retPc &&& ~~~1#32 = retPc := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (~~~1#32 : BitVec 32).toNat = 2 ^ 32 - 2 by decide]
    have hlt := retPc.isLt
    have hev : retPc.toNat = 2 * (retPc.toNat / 2) := by omega
    have hand : ∀ n : Nat, n < 2 ^ 31 → (2 * n) &&& (2 ^ 32 - 2) = 2 * n := fun n hn => by
      have h1 : 2 * n = n <<< 1 := by
        rw [Nat.shiftLeft_eq]
        omega
      have h2 : (2 ^ 32 - 2 : Nat) = (2 ^ 31 - 1) <<< 1 := by decide
      rw [h1, h2, ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hn]
    rw [hev]
    exact hand (retPc.toNat / 2) (by omega)
  refine hall.cast ?_ ?_
  · dsimp only
    simp only [RegFile.set_x0, hra_rEpi, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero, hretEven]
  · rw [hLProA, hLProB, hLEpiA, hLEpiB]
    simp only [c0CombExtractLeak, hra_rEpi, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero, hretEven, List.append_assoc, List.cons_append,
      List.nil_append, show decide (3 ≠ 0) = true from rfl, show decide (2 ≠ 0) = true from rfl,
      show decide (1 ≠ 0) = true from rfl, show decide (0 ≠ 0) = false from rfl,
      show (Int64.ofNat 0x710).toBitVec.setWidth 32 = 0x710#32 from rfl]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
