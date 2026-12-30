/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs

/-!
# Shared 2-Core Montgomery Reduction (`P256.Verify4Bio.SharedMulMasterRed`)

Exact `CoreIoExec` proof for the 190-instruction straight-line P-256 Montgomery reduction
shared instruction-for-instruction between Core 0 (`0x02f0..0x0570`, `F0`) and Core 2
(`0x03e8..0x0668`, `F1`), combining local low product `L[0..10]` (`0..40(sp)`) with the
13-word slave product `H[0..12]` popped from `DIST_FIFO`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem)
open Kraken.RISCV

@[expose] public section

def masterCid (isC0 : Bool) : CoreId := if isC0 then 0 else 2
def masterFid (isC0 : Bool) : FifoId := if isC0 then 0 else 1
def masterRedBase (isC0 : Bool) : Nat := if isC0 then 0x02f0 else 0x03e8

private theorem w32_add_w32 (a b : Nat) : w32 a + w32 b = w32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-! ## 1. Reusable Carry Arithmetic & Telescoping Montgomery Identity -/

private theorem bv32_xori_neg1_toNat (x : W32) :
    (x ^^^ (-1 : Int64).toBitVec.setWidth 32).toNat + x.toNat = 2 ^ 32 - 1 := by
  have hnot : x ^^^ (-1 : Int64).toBitVec.setWidth 32 = ~~~x := by
    rw [show (-1 : Int64).toBitVec.setWidth 32 = BitVec.allOnes 32 from by decide]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_allOnes, BitVec.getElem_not, Bool.xor_true]
  rw [hnot, BitVec.toNat_not]
  have hx := x.isLt
  omega

private theorem add_carry_nat (x y : W32) :
    (x + y).toNat + (if (x + y).ult y then (1#32 : W32) else 0#32).toNat * 2 ^ 32 =
      x.toNat + y.toNat := by
  have h := bv32_add_carry x y
  cases hb : (x + y).ult y <;> simp [hb] at h ⊢ <;> omega

private theorem sub_add_one_nat (x y : W32) :
    (x - y).toNat + (1#32 - if x.ult y then 1#32 else 0#32).toNat * 2 ^ 32 =
      x.toNat + (2 ^ 32 - y.toNat) := by
  have h := bv32_sub_borrow x y
  have hy := y.isLt
  cases hb : x.ult y <;> simp [hb] at h ⊢ <;> omega

theorem tele_montRed8 (B q0 q1 q2 q3 q4 q5 q6 q7 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    u0 u1 u2 u3 u4 u5 u6 u7 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 a4 : Int)
    (e3 : q3 + c3 * B = p3 + q0)
    (e4 : q4 + c4 * B = p4 + q1 + c3)
    (e5 : q5 + c5 * B = p5 + q2 + c4)
    (e6 : q6 + c6 * B = p6 + q3 + q0 + c5)
    (e7 : q7 + c7 * B = p7 + (B - q0) + q4 + q1 + c6)
    (e8 : u0 + c8 * B = p8 + c7 + (B - 1 - q1) + q5 + q2 + q0)
    (e9 : u1 + c9 * B = p9 + c8 + (B - 1 - q2) + q6 + q3 + q1)
    (e10 : u2 + c10 * B = p10 + c9 + (B - 1 - q3) + q7 + q4 + q2)
    (e11 : u3 + c11 * B = p11 + c10 + (B - 1 - q4) + q5 + q3)
    (e12 : u4 + c12 * B = p12 + c11 + (B - 1 - q5) + q6 + q4)
    (e13 : u5 + c13 * B = p13 + c12 + (B - 1 - q6) + q7 + q5)
    (e14 : u6 + c14 * B = p14 + c13 + (B - 1 - q7) + q6)
    (e15 : u7 + a4 * B + 1 = p15 + c14 + q7) :
    let P := q0 + B * (q1 + B * (q2 + B * (p3 + B * (p4 + B * (p5 + B * (p6 + B * (p7 +
      B * (p8 + B * (p9 + B * (p10 + B * (p11 + B * (p12 + B * (p13 + B * (p14 + B *
        p15))))))))))))))
    let Q := q0 + B * (q1 + B * (q2 + B * (q3 + B * (q4 + B * (q5 + B * (q6 + B * q7))))))
    let U := u0 + B * (u1 + B * (u2 + B * (u3 + B * (u4 + B * (u5 + B * (u6 + B * u7))))))
    P + Q * (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) = (U + a4 * B ^ 8) * B ^ 8 := by
  have hq3 : q3 = p3 + q0 - c3 * B := by omega
  have hq4 : q4 = p4 + q1 + c3 - c4 * B := by omega
  have hq5 : q5 = p5 + q2 + c4 - c5 * B := by omega
  have hq6 : q6 = p6 + q3 + q0 + c5 - c6 * B := by omega
  have hq7 : q7 = p7 + (B - q0) + q4 + q1 + c6 - c7 * B := by omega
  have hu0 : u0 = p8 + c7 + (B - 1 - q1) + q5 + q2 + q0 - c8 * B := by omega
  have hu1 : u1 = p9 + c8 + (B - 1 - q2) + q6 + q3 + q1 - c9 * B := by omega
  have hu2 : u2 = p10 + c9 + (B - 1 - q3) + q7 + q4 + q2 - c10 * B := by omega
  have hu3 : u3 = p11 + c10 + (B - 1 - q4) + q5 + q3 - c11 * B := by omega
  have hu4 : u4 = p12 + c11 + (B - 1 - q5) + q6 + q4 - c12 * B := by omega
  have hu5 : u5 = p13 + c12 + (B - 1 - q6) + q7 + q5 - c13 * B := by omega
  have hu6 : u6 = p14 + c13 + (B - 1 - q7) + q6 - c14 * B := by omega
  have hu7 : u7 = p15 + c14 + q7 - a4 * B - 1 := by omega
  clear e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  dsimp only
  have hp3 : p3 = q3 - q0 + c3 * B := by omega
  have hp4 : p4 = q4 - q1 - c3 + c4 * B := by omega
  have hp5 : p5 = q5 - q2 - c4 + c5 * B := by omega
  have hp6 : p6 = q6 - q3 - q0 - c5 + c6 * B := by omega
  have hp7 : p7 = q7 - (B - q0) - q4 - q1 - c6 + c7 * B := by omega
  rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hp3, hp4, hp5, hp6, hp7]
  clear hq3 hq4 hq5 hq6 hq7 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hp3 hp4 hp5 hp6 hp7
  grobner

/-! ## 2. Certified Micro-Block Definitions (`<= 15` Ops Each) -/

noncomputable def popAddLOps (pc : Nat) (f : FifoId) (spOff : Int64) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x14 .x2 spOff, 2), (pc + 0x02, .bin .add .x14 .x14 .x6, 2),
   (pc + 0x04, .bin .sltu .x1 .x14 .x6, 4), (pc + 0x08, .fifoPopAdd .x13 .x14 f, 4),
   (pc + 0x0c, .bin .sltu .x6 .x13 .x14, 4), (pc + 0x10, .bin .add .x6 .x6 .x1, 4)]

noncomputable def redChunk0Ops (b : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x00, .lw .x8 .x2 0, 2), (b + 0x02, .lw .x9 .x2 4, 2),
   (b + 0x04, .lw .x3 .x2 8, 2), (b + 0x06, .lw .x14 .x2 12, 2),
   (b + 0x08, .fifoPopAdd .x13 .x14 f, 4), (b + 0x0c, .bin .sltu .x6 .x13 .x14, 4),
   (b + 0x10, .bin .add .x4 .x13 .x8, 4), (b + 0x14, .bin .sltu .x5 .x4 .x8, 4)]

noncomputable def redCol12Ops (pc : Nat) (dst src : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add dst .x13 src, 4), (pc + 0x04, .bin .sltu .x14 dst src, 4),
   (pc + 0x08, .bin .add dst dst .x5, 4), (pc + 0x0c, .bin .sltu .x5 dst .x5, 4),
   (pc + 0x10, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redCol3Ops (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x11 .x13 .x4, 4), (pc + 0x04, .bin .sltu .x14 .x11 .x4, 4),
   (pc + 0x08, .bin .add .x11 .x11 .x8, 4), (pc + 0x0c, .bin .sltu .x15 .x11 .x8, 4),
   (pc + 0x10, .bin .add .x14 .x14 .x15, 2), (pc + 0x12, .bin .add .x11 .x11 .x5, 2),
   (pc + 0x14, .bin .sltu .x5 .x11 .x5, 4), (pc + 0x18, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redCol4OpsA (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .sub .x12 .x13 .x8, 4), (pc + 0x04, .bin .sltu .x15 .x13 .x8, 4),
   (pc + 0x08, .imm .addi .x14 .x0 1, 4), (pc + 0x0c, .bin .sub .x15 .x14 .x15, 4),
   (pc + 0x10, .bin .add .x12 .x12 .x26, 4), (pc + 0x14, .bin .sltu .x14 .x12 .x26, 4),
   (pc + 0x18, .bin .add .x15 .x15 .x14, 2)]

noncomputable def redCol4OpsB (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x12 .x12 .x9, 2), (pc + 0x02, .bin .sltu .x14 .x12 .x9, 4),
   (pc + 0x06, .bin .add .x15 .x15 .x14, 2), (pc + 0x08, .bin .add .x12 .x12 .x5, 2),
   (pc + 0x0a, .bin .sltu .x5 .x12 .x5, 4), (pc + 0x0e, .bin .add .x5 .x5 .x15, 4)]

noncomputable def redCol8910OpsA (pc : Nat) (notReg rA : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .imm .xori .x15 notReg (-1), 4), (pc + 0x04, .bin .add .x13 .x13 .x5, 4),
   (pc + 0x08, .bin .sltu .x5 .x13 .x5, 4), (pc + 0x0c, .bin .add .x13 .x13 .x15, 4),
   (pc + 0x10, .bin .sltu .x14 .x13 .x15, 4), (pc + 0x14, .bin .add .x5 .x5 .x14, 2),
   (pc + 0x16, .bin .add .x13 .x13 rA, 2), (pc + 0x18, .bin .sltu .x14 .x13 rA, 4),
   (pc + 0x1c, .bin .add .x5 .x5 .x14, 2)]

noncomputable def redCol8910OpsB (pc : Nat) (rB dst : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x13 .x13 rB, 2), (pc + 0x02, .bin .sltu .x14 .x13 rB, 4),
   (pc + 0x06, .bin .add .x5 .x5 .x14, 2), (pc + 0x08, .bin .add dst dst .x13, 2),
   (pc + 0x0a, .bin .sltu .x14 dst .x13, 4), (pc + 0x0e, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redPopAddCOps (pc : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .fifoPopAdd .x13 .x6 f, 4), (pc + 0x04, .bin .sltu .x6 .x13 .x6, 4)]

noncomputable def redAddDstOps (pc : Nat) (dst : Reg) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add dst dst .x13, 2), (pc + 0x02, .bin .sltu .x14 dst .x13, 4),
   (pc + 0x06, .bin .add .x5 .x5 .x14, 4)]

noncomputable def redCol14OpsA (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .imm .xori .x15 .x12 (-1), 4), (pc + 0x04, .bin .add .x13 .x13 .x5, 4),
   (pc + 0x08, .bin .sltu .x5 .x13 .x5, 4), (pc + 0x0c, .bin .add .x13 .x13 .x15, 4),
   (pc + 0x10, .bin .sltu .x14 .x13 .x15, 4), (pc + 0x14, .bin .add .x5 .x5 .x14, 2)]

noncomputable def redCol15Ops (pc : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .fifoPopAdd .x13 .x6 f, 4), (pc + 0x04, .bin .add .x13 .x13 .x5, 4),
   (pc + 0x08, .bin .sltu .x5 .x13 .x5, 4), (pc + 0x0c, .bin .add .x12 .x12 .x13, 4),
   (pc + 0x10, .bin .sltu .x14 .x12 .x13, 4), (pc + 0x14, .imm .sltiu .x15 .x12 1, 4),
   (pc + 0x18, .bin .add .x5 .x5 .x14, 2), (pc + 0x1a, .imm .addi .x12 .x12 (-1), 2),
   (pc + 0x1c, .bin .sub .x14 .x5 .x15, 4), (pc + 0x20, .lw .x1 .x2 44, 2),
   (pc + 0x22, .lw .x10 .x2 48, 2)]

/-! ## 3. Compact Decoding Certificates (`by decide` for C0 & C2) -/

theorem cert_red0 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0) 8 =
      some (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) := by cases isC0 <;> decide

theorem cert_popAddL (isC0 : Bool) (i : Fin 7) :
    let (off, spOff) := match i.1 with
      | 0 => (0x18, (16 : Int64)) | 1 => (0x40, 20) | 2 => (0x68, 24)
      | 3 => (0x98, 28) | 4 => (0xd8, 32) | 5 => (0x11c, 36) | _ => (0x160, 40)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 6 =
      some (popAddLOps (masterRedBase isC0 + off) (masterFid isC0) spOff) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => dsimp only; cases isC0 <;> decide

theorem cert_redCol12 (isC0 : Bool) (i : Fin 2) :
    let (off, dst, src) := match i.1 with
      | 0 => (0x2c, Reg.x26, Reg.x9) | _ => (0x54, Reg.x27, Reg.x3)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 5 =
      some (redCol12Ops (masterRedBase isC0 + off) dst src) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ => dsimp only; cases isC0 <;> decide

theorem cert_redCol3 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0x7c) 8 =
      some (redCol3Ops (masterRedBase isC0 + 0x7c)) := by cases isC0 <;> decide

theorem cert_redCol4A (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0xac) 7 =
      some (redCol4OpsA (masterRedBase isC0 + 0xac)) := by cases isC0 <;> decide

theorem cert_redCol4B (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0xc6) 6 =
      some (redCol4OpsB (masterRedBase isC0 + 0xc6)) := by cases isC0 <;> decide

theorem cert_redColA (isC0 : Bool) (i : Fin 6) :
    let (off, nr, rA) := match i.1 with
      | 0 => (0xec, Reg.x9, Reg.x27) | 1 => (0x130, Reg.x3, Reg.x11)
      | 2 => (0x174, Reg.x4, Reg.x12) | 3 => (0x1ac, Reg.x26, Reg.x27)
      | 4 => (0x1dc, Reg.x27, Reg.x11) | _ => (0x20c, Reg.x11, Reg.x12)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 9 =
      some (redCol8910OpsA (masterRedBase isC0 + off) nr rA) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => dsimp only; cases isC0 <;> decide

theorem cert_redCol8910B (isC0 : Bool) (i : Fin 3) :
    let (off, rB, dst) := match i.1 with
      | 0 => (0x10a, Reg.x3, Reg.x8) | 1 => (0x14e, Reg.x4, Reg.x9)
      | _ => (0x192, Reg.x26, Reg.x3)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 6 =
      some (redCol8910OpsB (masterRedBase isC0 + off) rB dst) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => dsimp only; cases isC0 <;> decide

theorem cert_redPopAddC (isC0 : Bool) (i : Fin 4) :
    let off := match i.1 with | 0 => 0x1a4 | 1 => 0x1d4 | 2 => 0x204 | _ => 0x234
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 2 =
      some (redPopAddCOps (masterRedBase isC0 + off) (masterFid isC0)) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only; cases isC0 <;> decide

theorem cert_redAddDst (isC0 : Bool) (i : Fin 4) :
    let (off, dst) := match i.1 with
      | 0 => (0x1ca, Reg.x4) | 1 => (0x1fa, Reg.x26)
      | 2 => (0x22a, Reg.x27) | _ => (0x252, Reg.x11)
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + off) 3 =
      some (redAddDstOps (masterRedBase isC0 + off) dst) := by
  rcases i with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only; cases isC0 <;> decide

theorem cert_redCol14A (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0x23c) 6 =
      some (redCol14OpsA (masterRedBase isC0 + 0x23c)) := by cases isC0 <;> decide

theorem cert_redCol15 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterRedBase isC0 + 0x25c) 11 =
      some (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) := by cases isC0 <;> decide

/-! ## 4. Micro-Block `CoreIoExec` Steps (Each `<= 11` Ops, Opaque Outputs) -/

theorem popAddL_exec (isC0 : Bool) (pc : Nat) (spOff : Int64)
    (hcert : decodeMegaBlock (masterCid isC0) pc 6 = some (popAddLOps pc (masterFid isC0) spOff))
    (c0 : CSt) (im0 : Imem) (sp lVal hVal cPin : W32)
    (hcPin : cPin.toNat ≤ 1)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h2 : getSReg c0 .x2 = sp) (h6 : getSReg c0 .x6 = cPin)
    (hloc : isLocalWordAddr (sp + spOff.toBitVec.setWidth 32))
    (hval : im0.readWord ((sp + spOff.toBitVec.setWidth 32).extractLsb' 2 10) = lVal) :
    ∃ tr c1 pVal cPout,
      commProj tr = [.fifoPop (masterFid isC0) hVal] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = pVal ∧ getSReg c1 .x6 = cPout ∧
      cPout.toNat ≤ 1 ∧ pVal.toNat + cPout.toNat * 2 ^ 32 = lVal.toNat + hVal.toNat + cPin.toNat ∧
      ∀ reg, reg ≠ .x14 → reg ≠ .x1 → reg ≠ .x13 → reg ≠ .x6 → getSReg c1 reg = getSReg c0 reg := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  have hpre : MegaBlockPre (masterCid isC0) (popAddLOps pc (masterFid isC0) spOff) c0 im0 [hVal] :=
    by
    simp [popAddLOps, MegaBlockPre, MegaMiniPre, execMegaMini, h2, hloc]
  let r := evalMegaBlock (popAddLOps pc (masterFid isC0) spOff) c0 im0 [hVal]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 6 pc (popAddLOps pc (masterFid isC0) spOff)
    hcert c0 im0 [hVal] hpc hnt hnp hld hpre
  dsimp only at hblk
  let s1 := lVal + cPin
  let k1 : W32 := if s1.ult cPin then 1#32 else 0#32
  let pVal := s1 + hVal
  let k2 : W32 := if pVal.ult s1 then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = lVal.toNat + cPin.toNat := add_carry_nat lVal cPin
  have he2 : pVal.toNat + k2.toNat * 2 ^ 32 = hVal.toNat + s1.toNat := by
    have h := add_carry_nat hVal s1; rwa [BitVec.add_comm hVal s1] at h
  have hltL := lVal.isLt; have hltH := hVal.isLt; have hltS := s1.isLt; have hltP := pVal.isLt
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult cPin = true <;> simp [h]
  have hk2le : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : pVal.ult s1 = true <;> simp [h]
  have hno : k2.toNat + k1.toNat ≤ 1 := by omega
  have hadd : (k2 + k1).toNat = k2.toNat + k1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : k2.toNat + k1.toNat < 2 ^ 32)]
  have hsum : pVal.toNat + (k2 + k1).toNat * 2 ^ 32 = lVal.toNat + hVal.toNat + cPin.toNat := by
    rw [hadd]; grind
  have hc1le : (k2 + k1).toNat ≤ 1 := by rw [hadd]; omega
  refine ⟨r.2.2.2, r.1, pVal, k2 + k1,
    by simp [r, popAddLOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm], hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (popAddLOps pc (masterFid isC0) spOff) =
      20 from rfl, w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, hc1le,
      hsum, ?_⟩
  · simp only [r, popAddLOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, List.headD, h2, h6, hval, s1, pVal]
  · simp only [r, popAddLOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, List.headD, h2, h6, hval, s1, pVal, k1,
        k2]
  · intro reg h14 h1 h13 hr6
    simp only [r, popAddLOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h14,
      hget _ _ _ _ h1, hget _ _ _ _ h13, hget _ _ _ _ hr6]

theorem redCol12_exec (isC0 : Bool) (pc : Nat) (dst src : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 5 = some (redCol12Ops pc dst src))
    (c0 : CSt) (im0 : Imem) (pVal srcVal cin : W32)
    (hdst : isWritableSReg dst = true)
    (hne : dst ≠ .x5 ∧ dst ≠ .x13 ∧ dst ≠ .x14 ∧ src ≠ dst ∧ src ≠ .x5 ∧ src ≠ .x13 ∧ src ≠ .x14)
    (hcin : cin.toNat ≤ 5)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = pVal) (hsrc : getSReg c0 src = srcVal) (h5 : getSReg c0 .x5 = cin) :
    ∃ tr c1 out cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 20) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 2 ∧ out.toNat + cout.toNat * 2 ^ 32 = pVal.toNat + srcVal.toNat + cin.toNat ∧
      ∀ reg, reg ≠ dst → reg ≠ .x14 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre (masterCid isC0) (redCol12Ops pc dst src) c0 im0 [] := by
    simp [redCol12Ops, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redCol12Ops pc dst src) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 5 pc (redCol12Ops pc dst src)
    hcert c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let s1 := pVal + srcVal
  let k1 : W32 := if s1.ult srcVal then 1#32 else 0#32
  let out := s1 + cin
  let k2 : W32 := if out.ult cin then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = pVal.toNat + srcVal.toNat := add_carry_nat pVal srcVal
  have he2 : out.toNat + k2.toNat * 2 ^ 32 = s1.toNat + cin.toNat := add_carry_nat s1 cin
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult srcVal = true <;> simp [h]
  have hk2le : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : out.ult cin = true <;> simp [h]
  have hadd : (k2 + k1).toNat = k2.toNat + k1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : k2.toNat + k1.toNat < 2 ^ 32)]
  have hcoutLe : (k2 + k1).toNat ≤ 2 := by rw [hadd]; omega
  have hsum : out.toNat + (k2 + k1).toNat * 2 ^ 32 = pVal.toNat + srcVal.toNat + cin.toNat := by
    rw [hadd]; grind
  refine ⟨r.2.2.2, r.1, out, k2 + k1, rfl, hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redCol12Ops pc dst src) = 20 from rfl,
      w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, hcoutLe,
      hsum, ?_⟩
  · simp only [r, redCol12Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hdst,
      reduceCtorEq, hne.1, hne.1.symm, hne.2.2.1, hne.2.2.2.1, hne.2.2.1.symm, ↓reduceIte,
      h13, hsrc, h5, s1, out]
  · simp only [r, redCol12Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hdst,
      reduceCtorEq, hne.1.symm, hne.2.2.1, hne.2.2.1.symm, hne.2.2.2.1, ↓reduceIte,
      h13, hsrc, h5, s1, out, k1, k2]
  · intro reg hd h14 hr5
    simp only [r, redCol12Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ hd,
      hget _ _ _ _ h14, hget _ _ _ _ hr5]

theorem redColA_exec (isC0 : Bool) (pc : Nat) (notReg rA : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 9 = some (redCol8910OpsA pc notReg rA))
    (c0 : CSt) (im0 : Imem) (pVal cin nVal aVal : W32)
    (hne : notReg ≠ .x13 ∧ notReg ≠ .x14 ∧ notReg ≠ .x15 ∧ notReg ≠ .x5 ∧
      rA ≠ .x13 ∧ rA ≠ .x14 ∧ rA ≠ .x15 ∧ rA ≠ .x5)
    (hcin : cin.toNat ≤ 6)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = pVal) (h5 : getSReg c0 .x5 = cin)
    (hnR : getSReg c0 notReg = nVal) (haR : getSReg c0 rA = aVal) :
    ∃ tr c1 acc cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 30) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = acc ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 3 ∧
      acc.toNat + cout.toNat * 2 ^ 32 =
        pVal.toNat + cin.toNat + (2 ^ 32 - 1 - nVal.toNat) + aVal.toNat ∧
      ∀ reg, reg ≠ .x15 → reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → getSReg c1 reg = getSReg c0 reg :=
        by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre (masterCid isC0) (redCol8910OpsA pc notReg rA) c0 im0 [] := by
    simp [redCol8910OpsA, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redCol8910OpsA pc notReg rA) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 9 pc (redCol8910OpsA pc notReg rA)
    hcert c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let nv := nVal ^^^ (-1 : Int64).toBitVec.setWidth 32
  let s1 := pVal + cin; let k1 : W32 := if s1.ult cin then 1#32 else 0#32
  let s2 := s1 + nv; let k2 : W32 := if s2.ult nv then 1#32 else 0#32
  let s3 := s2 + aVal; let k3 : W32 := if s3.ult aVal then 1#32 else 0#32
  have hnv : nv.toNat + nVal.toNat = 2 ^ 32 - 1 := bv32_xori_neg1_toNat nVal
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = pVal.toNat + cin.toNat := add_carry_nat pVal cin
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + nv.toNat := add_carry_nat s1 nv
  have he3 : s3.toNat + k3.toNat * 2 ^ 32 = s2.toNat + aVal.toNat := add_carry_nat s2 aVal
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult cin = true <;> simp [h]
  have hk2le : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : s2.ult nv = true <;> simp [h]
  have hk3le : k3.toNat ≤ 1 := by dsimp only [k3]; by_cases h : s3.ult aVal = true <;> simp [h]
  have hcEq : (k1 + k2 + k3).toNat = k1.toNat + k2.toNat + k3.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat + k3.toNat < 2 ^ 32)]
  have hsum : s3.toNat + (k1 + k2 + k3).toNat * 2 ^ 32 =
      pVal.toNat + cin.toNat + (2 ^ 32 - 1 - nVal.toNat) + aVal.toNat := by
    have hnLt := nVal.isLt; rw [hcEq]; grind
  have hcle : (k1 + k2 + k3).toNat ≤ 3 := by omega
  refine ⟨r.2.2.2, r.1, s3, k1 + k2 + k3, rfl, hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redCol8910OpsA pc notReg rA) = 30 from rfl,
      w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcle, hsum, ?_⟩
  · simp only [r, redCol8910OpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte,
      h13, h5, hnR, haR, nv, s1, s2, s3]
  · simp only [r, redCol8910OpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte,
      h13, h5, hnR, haR, nv, s1, s2, s3, k1, k2, k3]
  · intro reg h15 h13' hr5 h14
    simp only [r, redCol8910OpsA, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h15,
      hget _ _ _ _ h13', hget _ _ _ _ hr5, hget _ _ _ _ h14]

theorem redCol8910B_exec (isC0 : Bool) (pc : Nat) (rB dst : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 6 = some (redCol8910OpsB pc rB dst))
    (c0 : CSt) (im0 : Imem) (acc cin bVal dVal : W32)
    (hdst : isWritableSReg dst = true)
    (hne : rB ≠ .x13 ∧ rB ≠ .x14 ∧ rB ≠ .x5 ∧ rB ≠ dst ∧ dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x5)
    (hcin : cin.toNat ≤ 4)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = acc) (h5 : getSReg c0 .x5 = cin)
    (hbR : getSReg c0 rB = bVal) (hdR : getSReg c0 dst = dVal) :
    ∃ tr c1 out cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 18) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 6 ∧
      out.toNat + cout.toNat * 2 ^ 32 = acc.toNat + cin.toNat * 2 ^ 32 + bVal.toNat + dVal.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x5 → reg ≠ dst → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre (masterCid isC0) (redCol8910OpsB pc rB dst) c0 im0 [] := by
    simp [redCol8910OpsB, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redCol8910OpsB pc rB dst) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 6 pc (redCol8910OpsB pc rB dst)
    hcert c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let s1 := acc + bVal; let k1 : W32 := if s1.ult bVal then 1#32 else 0#32
  let out := dVal + s1; let k2 : W32 := if out.ult s1 then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = acc.toNat + bVal.toNat := add_carry_nat acc bVal
  have he2 : out.toNat + k2.toNat * 2 ^ 32 = dVal.toNat + s1.toNat := add_carry_nat dVal s1
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult bVal = true <;> simp [h]
  have hk2le : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : out.ult s1 = true <;> simp [h]
  have hcEq : (cin + k1 + k2).toNat = cin.toNat + k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : cin.toNat + k1.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : cin.toNat + k1.toNat + k2.toNat < 2 ^ 32)]
  have hsum : out.toNat + (cin + k1 + k2).toNat * 2 ^ 32 =
      acc.toNat + cin.toNat * 2 ^ 32 + bVal.toNat + dVal.toNat := by
    rw [hcEq]; grind
  have hcle : (cin + k1 + k2).toNat ≤ 6 := by omega
  refine ⟨r.2.2.2, r.1, out, cin + k1 + k2, rfl, hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redCol8910OpsB pc rB dst) = 18 from rfl,
      w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcle, hsum, ?_⟩
  · simp only [r, redCol8910OpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2,
      hne.2.2.2.2.1.symm, hne.2.2.2.2.2.2.symm, ↓reduceIte,
      h13, h5, hbR, hdR, s1, out]
  · simp only [r, redCol8910OpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hdst, reduceCtorEq, hne.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2,
      hne.2.2.2.2.1.symm, hne.2.2.2.2.2.2.symm, ↓reduceIte,
      h13, h5, hbR, hdR, s1, out, k1, k2]
  · intro reg h13' h14 hr5 hd
    simp only [r, redCol8910OpsB, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13',
      hget _ _ _ _ h14, hget _ _ _ _ hr5, hget _ _ _ _ hd]

theorem redPopAddC_exec (isC0 : Bool) (pc : Nat)
    (hcert : decodeMegaBlock (masterCid isC0) pc 2 = some (redPopAddCOps pc (masterFid isC0)))
    (c0 : CSt) (im0 : Imem) (hVal cPin : W32) (_hcPin : cPin.toNat ≤ 1)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0) (h6 : getSReg c0 .x6 = cPin) :
    ∃ tr c1 pVal cPout,
      commProj tr = [.fifoPop (masterFid isC0) hVal] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = pVal ∧ getSReg c1 .x6 = cPout ∧
      cPout.toNat ≤ 1 ∧ pVal.toNat + cPout.toNat * 2 ^ 32 = hVal.toNat + cPin.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x6 → getSReg c1 reg = getSReg c0 reg := by
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre (masterCid isC0) (redPopAddCOps pc (masterFid isC0)) c0 im0 [hVal] := by
    simp [redPopAddCOps, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redPopAddCOps pc (masterFid isC0)) c0 im0 [hVal]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 2 pc (redPopAddCOps pc (masterFid isC0))
    hcert c0 im0 [hVal] hpc hnt hnp hld hpre
  dsimp only at hblk
  let pVal := cPin + hVal
  let k1 : W32 := if pVal.ult cPin then 1#32 else 0#32
  have he := add_carry_nat hVal cPin
  rw [BitVec.add_comm hVal cPin] at he
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : pVal.ult cPin = true <;> simp [h]
  refine ⟨r.2.2.2, r.1, pVal, k1,
    by simp [r, redPopAddCOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm], hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redPopAddCOps pc (masterFid isC0)) = 8 from rfl,
      w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, hk1le, he,
      ?_⟩
  · simp only [r, redPopAddCOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      List.headD, h6, pVal]
  · simp only [r, redPopAddCOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      List.headD, h6, pVal, k1]
  · intro reg h13 hr6
    simp only [r, redPopAddCOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ hr6]

theorem redAddDst_exec (isC0 : Bool) (pc : Nat) (dst : Reg)
    (hcert : decodeMegaBlock (masterCid isC0) pc 3 = some (redAddDstOps pc dst))
    (c0 : CSt) (im0 : Imem) (acc cin dVal : W32)
    (hdst : isWritableSReg dst = true) (hne : dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x5)
    (hcin : cin.toNat ≤ 5)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = acc) (h5 : getSReg c0 .x5 = cin) (hdR : getSReg c0 dst = dVal) :
    ∃ tr c1 out cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (pc + 10) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 dst = out ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 6 ∧
      out.toNat + cout.toNat * 2 ^ 32 = acc.toNat + cin.toNat * 2 ^ 32 + dVal.toNat ∧
      ∀ reg, reg ≠ dst → reg ≠ .x14 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne' => getSReg_setSReg_ne c (Ne.symm hne') v
  have hpre : MegaBlockPre (masterCid isC0) (redAddDstOps pc dst) c0 im0 [] := by
    simp [redAddDstOps, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redAddDstOps pc dst) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 3 pc (redAddDstOps pc dst)
    hcert c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let out := dVal + acc; let k1 : W32 := if out.ult acc then 1#32 else 0#32
  have he : out.toNat + k1.toNat * 2 ^ 32 = dVal.toNat + acc.toNat := add_carry_nat dVal acc
  have hk1le : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : out.ult acc = true <;> simp [h]
  have hcEq : (cin + k1).toNat = cin.toNat + k1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : cin.toNat + k1.toNat < 2 ^ 32)]
  have hsum : out.toNat + (cin + k1).toNat * 2 ^ 32 = acc.toNat + cin.toNat * 2 ^ 32 + dVal.toNat :=
    by
    rw [hcEq]; grind
  have hcle : (cin + k1).toNat ≤ 6 := by omega
  refine ⟨r.2.2.2, r.1, out, cin + k1, rfl, hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redAddDstOps pc dst) = 10 from rfl, w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcle, hsum, ?_⟩
  · simp only [r, redAddDstOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hdst,
      reduceCtorEq, hne.1.symm, hne.2.1, hne.2.2, ↓reduceIte, h13, h5, hdR, out]
  · simp only [r, redAddDstOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hdst,
      reduceCtorEq, hne.1.symm, hne.2.2.symm, ↓reduceIte, h13, h5, hdR, out, k1]
  · intro reg hd h14 hr5
    simp only [r, redAddDstOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ hd,
      hget _ _ _ _ h14, hget _ _ _ _ hr5]

/-! ## 5. Remaining Unique Micro-Block Steps (`Chunk0`, `Col3`, `Col4A/B`, `Col14A`, `Col15`) -/

theorem redChunk0_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (sp l0 l1 l2 l3 h0 : W32)
    (hpc : c0.pc = w32 (masterRedBase isC0)) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (hsp : getSReg c0 .x2 = sp) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hl0 : im0.readWord ((sp + 0#32).extractLsb' 2 10) = l0)
    (hl1 : im0.readWord ((sp + 4#32).extractLsb' 2 10) = l1)
    (hl2 : im0.readWord ((sp + 8#32).extractLsb' 2 10) = l2)
    (hl3 : im0.readWord ((sp + 12#32).extractLsb' 2 10) = l3) :
    ∃ tr c1, ∃ p3 : W32, ∃ cP3 q3 c3,
      commProj tr = [.fifoPop (masterFid isC0) h0] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x18) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = sp ∧ getSReg c1 .x8 = l0 ∧ getSReg c1 .x9 = l1 ∧ getSReg c1 .x3 = l2 ∧
      getSReg c1 .x4 = q3 ∧ getSReg c1 .x6 = cP3 ∧ getSReg c1 .x5 = c3 ∧
      cP3.toNat ≤ 1 ∧ p3.toNat + cP3.toNat * 2 ^ 32 = l3.toNat + h0.toNat ∧
      c3.toNat ≤ 1 ∧ q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + l0.toNat := by
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hpre : MegaBlockPre (masterCid isC0) (redChunk0Ops (masterRedBase isC0) (masterFid isC0))
      c0 im0 [h0] := by
    simp only [redChunk0Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      reduceCtorEq, ↓reduceIte, hsp,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32,
      ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨addr_off_local sp 0 (by omega) hsp4 (by decide),
      addr_off_local sp 4 (by omega) hsp4 (by decide),
      addr_off_local sp 8 (by omega) hsp4 (by decide),
      addr_off_local sp 12 (by omega) hsp4 (by decide),
      trivial, trivial, trivial, trivial, trivial⟩
  let r := evalMegaBlock (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) c0 im0 [h0]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 8 (masterRedBase isC0)
    (redChunk0Ops (masterRedBase isC0) (masterFid isC0)) (cert_red0 isC0) c0 im0 [h0]
    hpc hnt hnp hld hpre
  dsimp only at hblk
  let p3 := l3 + h0; let cP3 : W32 := if p3.ult l3 then 1#32 else 0#32
  let q3 := p3 + l0; let c3 : W32 := if q3.ult l0 then 1#32 else 0#32
  have he1 : p3.toNat + cP3.toNat * 2 ^ 32 = h0.toNat + l3.toNat := by
    have h := add_carry_nat h0 l3; rwa [BitVec.add_comm h0 l3] at h
  have he2 : q3.toNat + c3.toNat * 2 ^ 32 = p3.toNat + l0.toNat := add_carry_nat p3 l0
  have hcP3 : cP3.toNat ≤ 1 := by dsimp only [cP3]; by_cases h : p3.ult l3 = true <;> simp [h]
  have hc3 : c3.toNat ≤ 1 := by dsimp only [c3]; by_cases h : q3.ult l0 = true <;> simp [h]
  refine ⟨r.2.2.2, r.1, p3, cP3, q3, c3,
    by simp [r, redChunk0Ops, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm], hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redChunk0Ops (masterRedBase isC0) (masterFid
      isC0)) = 24 from rfl, w32_add_w32],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hcP3, by omega, hc3, he2⟩
  all_goals
    simp only [r, redChunk0Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      List.headD, hsp, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
      i64w (12 : Int64) 12#32, hl0, hl1, hl2, hl3, p3, cP3, q3, c3]

theorem redCol3_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (p6 q3 q0 c5 : W32)
    (hc5 : c5.toNat ≤ 3)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0x7c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = p6) (h4 : getSReg c0 .x4 = q3) (h8 : getSReg c0 .x8 = q0)
    (h5 : getSReg c0 .x5 = c5) :
    ∃ tr c1 q6 c6,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x98) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x11 = q6 ∧ getSReg c1 .x5 = c6 ∧
      c6.toNat ≤ 3 ∧ q6.toNat + c6.toNat * 2 ^ 32 = p6.toNat + q3.toNat + q0.toNat + c5.toNat ∧
      ∀ reg, reg ≠ .x11 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg :=
        by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  have hpre : MegaBlockPre (masterCid isC0) (redCol3Ops (masterRedBase isC0 + 0x7c)) c0 im0 [] := by
    simp [redCol3Ops, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redCol3Ops (masterRedBase isC0 + 0x7c)) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 8 (masterRedBase isC0 + 0x7c)
    (redCol3Ops (masterRedBase isC0 + 0x7c)) (cert_redCol3 isC0) c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let s1 := p6 + q3; let k1 : W32 := if s1.ult q3 then 1#32 else 0#32
  let s2 := s1 + q0; let k2 : W32 := if s2.ult q0 then 1#32 else 0#32
  let q6 := s2 + c5; let k3 : W32 := if q6.ult c5 then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = p6.toNat + q3.toNat := add_carry_nat p6 q3
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + q0.toNat := add_carry_nat s1 q0
  have he3 : q6.toNat + k3.toNat * 2 ^ 32 = s2.toNat + c5.toNat := add_carry_nat s2 c5
  have hk1 : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult q3 = true <;> simp [h]
  have hk2 : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : s2.ult q0 = true <;> simp [h]
  have hk3 : k3.toNat ≤ 1 := by dsimp only [k3]; by_cases h : q6.ult c5 = true <;> simp [h]
  have hcEq : (k3 + (k1 + k2)).toNat = k3.toNat + k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k3.toNat + (k1.toNat + k2.toNat) < 2 ^ 32)]; omega
  have hsum : q6.toNat + (k3 + (k1 + k2)).toNat * 2 ^ 32 =
    p6.toNat + q3.toNat + q0.toNat + c5.toNat := by
    rw [hcEq]; grind
  have hcle : (k3 + (k1 + k2)).toNat ≤ 3 := by omega
  refine ⟨r.2.2.2, r.1, q6, k3 + (k1 + k2), rfl, hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redCol3Ops (masterRedBase isC0 + 0x7c)) =
      28 from rfl, w32_add_w32, Nat.add_assoc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcle, hsum, ?_⟩
  · simp only [r, redCol3Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h13, h4, h8, h5, s1, s2, q6]
  · simp only [r, redCol3Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h13, h4, h8, h5, s1, s2, q6, k1, k2, k3]
  · intro reg h11 h14 h15 hr5
    simp only [r, redCol3Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h11,
      hget _ _ _ _ h14, hget _ _ _ _ h15, hget _ _ _ _ hr5]

theorem redCol4_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (p7 q0 q4 q1 c6 : W32)
    (hc6 : c6.toNat ≤ 4)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0xac))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = p7) (h8 : getSReg c0 .x8 = q0) (h26 : getSReg c0 .x26 = q4)
    (h9 : getSReg c0 .x9 = q1) (h5 : getSReg c0 .x5 = c6) :
    ∃ tr c1 q7 c7,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0xd8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x12 = q7 ∧ getSReg c1 .x5 = c7 ∧
      c7.toNat ≤ 4 ∧
      q7.toNat + c7.toNat * 2 ^ 32 =
        p7.toNat + (2 ^ 32 - q0.toNat) + q4.toNat + q1.toNat + c6.toNat ∧
      ∀ reg, reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 → getSReg c1 reg = getSReg c0 reg :=
        by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  -- Part A (7 ops)
  have hpA : MegaBlockPre (masterCid isC0) (redCol4OpsA (masterRedBase isC0 + 0xac)) c0 im0 [] := by
    simp [redCol4OpsA, MegaBlockPre, MegaMiniPre]
  let rA := evalMegaBlock (redCol4OpsA (masterRedBase isC0 + 0xac)) c0 im0 []
  have hblkA := coreIoExec_of_megaBlock (masterCid isC0) 7 (masterRedBase isC0 + 0xac)
    (redCol4OpsA (masterRedBase isC0 + 0xac)) (cert_redCol4A isC0) c0 im0 [] hpc hnt hnp hld hpA
  dsimp only at hblkA
  have hpcA : rA.1.pc = w32 (masterRedBase isC0 + 0xc6) := by
    rw [evalMegaBlock_pc, hpc, show blockBytes (redCol4OpsA (masterRedBase isC0 + 0xac)) =
      26 from rfl,
      w32_add_w32, Nat.add_assoc]
  have htrA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  obtain ⟨s1, hs1⟩ : ∃ v : W32, p7 - q0 = v := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v : W32, (1#32 - if p7.ult q0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ v : W32, s1 + q4 = v := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ v : W32, (if s2.ult q4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  have hregA : getSReg rA.1 .x12 = s2 ∧ getSReg rA.1 .x15 = k1 + k2 ∧
      ∀ reg, reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → getSReg rA.1 reg = getSReg c0 reg := by
    refine ⟨?_, ?_, fun reg h12 h14 h15 => by
      simp only [rA, redCol4OpsA, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h12,
        hget _ _ _ _ h14, hget _ _ _ _ h15]⟩
    · simp only [rA, redCol4OpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h13, h8, h26, hs1, hs2]
    · simp only [rA, redCol4OpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h13, h8, h26,
        show getSReg c0 .x0 = 0#32 from rfl, i64w (1 : Int64) 1#32, BitVec.zero_add,
        hs1, hk1, hs2, hk2]
  -- Abstract rA as opaque FVar
  obtain ⟨cA, trA, hblkA', hpcA', htrA', hnpA', hcmA', h12A, h15A, hfrA⟩ :
      ∃ cA trA,
        CoreIoExec (masterCid isC0) trA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cA ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (masterCid isC0) im) ∧
        cA.pc = w32 (masterRedBase isC0 + 0xc6) ∧ cA.trapped = false ∧ cA.pendingWb = none ∧
        commProj trA = [] ∧ getSReg cA .x12 = s2 ∧ getSReg cA .x15 = k1 + k2 ∧
        ∀ reg, reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → getSReg cA reg = getSReg c0 reg :=
    ⟨rA.1, rA.2.2.2, hblkA, hpcA, htrA, hnpA, rfl, hregA.1, hregA.2.1, hregA.2.2⟩
  -- Part B (6 ops)
  have hpB : MegaBlockPre (masterCid isC0) (redCol4OpsB (masterRedBase isC0 + 0xc6)) cA im0 [] := by
    simp [redCol4OpsB, MegaBlockPre, MegaMiniPre]
  let rB := evalMegaBlock (redCol4OpsB (masterRedBase isC0 + 0xc6)) cA im0 []
  have hblkB := coreIoExec_of_megaBlock (masterCid isC0) 6 (masterRedBase isC0 + 0xc6)
    (redCol4OpsB (masterRedBase isC0 + 0xc6)) (cert_redCol4B isC0) cA im0 [] hpcA' htrA' hnpA' hld
      hpB
  dsimp only at hblkB
  let s3 := s2 + q1; let k3 : W32 := if s3.ult q1 then 1#32 else 0#32
  let q7 := s3 + c6; let k4 : W32 := if q7.ult c6 then 1#32 else 0#32
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = p7.toNat + (2 ^ 32 - q0.toNat) := by
    have h := sub_add_one_nat p7 q0; rwa [hs1, hk1] at h
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + q4.toNat := by
    have h := add_carry_nat s1 q4; rwa [hs2, hk2] at h
  have he3 : s3.toNat + k3.toNat * 2 ^ 32 = s2.toNat + q1.toNat := add_carry_nat s2 q1
  have he4 : q7.toNat + k4.toNat * 2 ^ 32 = s3.toNat + c6.toNat := add_carry_nat s3 c6
  have hk1le : k1.toNat ≤ 1 := by rw [← hk1]; by_cases h : p7.ult q0 = true <;> simp [h]
  have hk2le : k2.toNat ≤ 1 := by rw [← hk2]; by_cases h : s2.ult q4 = true <;> simp [h]
  have hk3le : k3.toNat ≤ 1 := by dsimp only [k3]; by_cases h : s3.ult q1 = true <;> simp [h]
  have hk4le : k4.toNat ≤ 1 := by dsimp only [k4]; by_cases h : q7.ult c6 = true <;> simp [h]
  have hcEq : (k4 + (k1 + k2 + k3)).toNat = k4.toNat + k1.toNat + k2.toNat + k3.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat + k3.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k4.toNat + (k1.toNat + k2.toNat + k3.toNat) < 2 ^ 32)]; omega
  have h9A := (hfrA .x9 (by decide) (by decide) (by decide)).trans h9
  have h5A := (hfrA .x5 (by decide) (by decide) (by decide)).trans h5
  have hsum : q7.toNat + (k4 + (k1 + k2 + k3)).toNat * 2 ^ 32 =
      p7.toNat + (2 ^ 32 - q0.toNat) + q4.toNat + q1.toNat + c6.toNat := by
    rw [hcEq]; grind
  have hcle : (k4 + (k1 + k2 + k3)).toNat ≤ 4 := by omega
  refine ⟨trA ++ rB.2.2.2, rB.1, q7, k4 + (k1 + k2 + k3), by rw [commProj_append, hcmA']; rfl,
    hblkA'.trans (hblkB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    by rw [evalMegaBlock_pc, hpcA',
      show blockBytes (redCol4OpsB (masterRedBase isC0 + 0xc6)) = 18 from rfl,
      w32_add_w32, Nat.add_assoc],
    (evalMegaBlock_trapped ..).trans htrA', (evalMegaBlock_pendingWb ..).trans hnpA', ?_, ?_,
    hcle, hsum, ?_⟩
  · simp only [rB, redCol4OpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h12A, h15A, h9A, h5A, s3, q7]
  · simp only [rB, redCol4OpsB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h12A, h15A, h9A, h5A, s3, q7, k3, k4]
  · intro reg h12 h14 h15 hr5
    refine Eq.trans ?_ (hfrA reg h12 h14 h15)
    simp only [rB, redCol4OpsB, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h12,
      hget _ _ _ _ h14, hget _ _ _ _ h15, hget _ _ _ _ hr5]

theorem redCol14A_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (p14 c13 q7 : W32)
    (hc13 : c13.toNat ≤ 6)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0x23c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h13 : getSReg c0 .x13 = p14) (h5 : getSReg c0 .x5 = c13) (h12 : getSReg c0 .x12 = q7) :
    ∃ tr c1 acc cout,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x252) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = acc ∧ getSReg c1 .x5 = cout ∧
      cout.toNat ≤ 2 ∧
      acc.toNat + cout.toNat * 2 ^ 32 = p14.toNat + c13.toNat + (2 ^ 32 - 1 - q7.toNat) ∧
      ∀ reg, reg ≠ .x15 → reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x14 → getSReg c1 reg = getSReg c0 reg :=
        by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  have hpre : MegaBlockPre (masterCid isC0) (redCol14OpsA (masterRedBase isC0 + 0x23c)) c0 im0 [] :=
    by
    simp [redCol14OpsA, MegaBlockPre, MegaMiniPre]
  let r := evalMegaBlock (redCol14OpsA (masterRedBase isC0 + 0x23c)) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 6 (masterRedBase isC0 + 0x23c)
    (redCol14OpsA (masterRedBase isC0 + 0x23c)) (cert_redCol14A isC0) c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let nv := q7 ^^^ (-1 : Int64).toBitVec.setWidth 32
  let s1 := p14 + c13; let k1 : W32 := if s1.ult c13 then 1#32 else 0#32
  let s2 := s1 + nv; let k2 : W32 := if s2.ult nv then 1#32 else 0#32
  have hnv : nv.toNat + q7.toNat = 2 ^ 32 - 1 := bv32_xori_neg1_toNat q7
  have he1 : s1.toNat + k1.toNat * 2 ^ 32 = p14.toNat + c13.toNat := add_carry_nat p14 c13
  have he2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + nv.toNat := add_carry_nat s1 nv
  have hk1 : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult c13 = true <;> simp [h]
  have hk2 : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : s2.ult nv = true <;> simp [h]
  have hcEq : (k1 + k2).toNat = k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat < 2 ^ 32)]
  have hsum : s2.toNat + (k1 + k2).toNat * 2 ^ 32 =
      p14.toNat + c13.toNat + (2 ^ 32 - 1 - q7.toNat) := by
    have hq7 := q7.isLt; rw [hcEq]; grind
  have hcle : (k1 + k2).toNat ≤ 2 := by omega
  refine ⟨r.2.2.2, r.1, s2, k1 + k2, rfl, hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redCol14OpsA (masterRedBase isC0 + 0x23c)) =
      22 from rfl,
      w32_add_w32, Nat.add_assoc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_,
    hcle, hsum, ?_⟩
  · simp only [r, redCol14OpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      h13, h5, h12, nv, s1, s2]
  · simp only [r, redCol14OpsA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      h13, h5, h12, nv, s1, s2, k1, k2]
  · intro reg h15 h13' hr5 h14
    simp only [r, redCol14OpsA, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h15,
      hget _ _ _ _ h13', hget _ _ _ _ hr5, hget _ _ _ _ h14]

theorem redCol15_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem) (sp ra dstPtr h12 cP14 c14 q7 : W32)
    (_hcP14 : cP14.toNat ≤ 1) (_hc14 : c14.toNat ≤ 6)
    (hNoOv : h12.toNat + cP14.toNat < 2 ^ 32)
    (hGe1 : 1 ≤ h12.toNat + cP14.toNat + c14.toNat + q7.toNat)
    (hpc : c0.pc = w32 (masterRedBase isC0 + 0x25c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h2 : getSReg c0 .x2 = sp) (h6 : getSReg c0 .x6 = cP14)
    (h5 : getSReg c0 .x5 = c14) (h12r : getSReg c0 .x12 = q7)
    (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hraVal : im0.readWord ((sp + 44#32).extractLsb' 2 10) = ra)
    (hdstVal : im0.readWord ((sp + 48#32).extractLsb' 2 10) = dstPtr) :
    ∃ tr c1 u7 a4,
      commProj tr = [.fifoPop (masterFid isC0) h12] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterRedBase isC0 + 0x280) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x10 = dstPtr ∧ getSReg c1 .x12 = u7 ∧ getSReg c1 .x14 = a4 ∧
      u7.toNat + a4.toNat * 2 ^ 32 + 1 = (h12.toNat + cP14.toNat) + c14.toNat + q7.toNat ∧
      ∀ reg, reg ≠ .x13 → reg ≠ .x5 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x1 →
        reg ≠ .x10 → getSReg c1 reg = getSReg c0 reg := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  have hpre : MegaBlockPre (masterCid isC0) (redCol15Ops (masterRedBase isC0 +
    0x25c) (masterFid isC0))
      c0 im0 [h12] := by
    simp only [redCol15Ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, h2, i64w (44 : Int64) 44#32, i64w (48 : Int64) 48#32,
      ne_eq, List.cons_ne_nil, not_false_eq_true]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      addr_off_local sp 44 (by omega) hsp4 (by decide),
      addr_off_local sp 48 (by omega) hsp4 (by decide), trivial⟩
  let r := evalMegaBlock (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) c0 im0 [h12]
  have hblk := coreIoExec_of_megaBlock (masterCid isC0) 11 (masterRedBase isC0 + 0x25c)
    (redCol15Ops (masterRedBase isC0 + 0x25c) (masterFid isC0)) (cert_redCol15 isC0) c0 im0 [h12]
    hpc hnt hnp hld hpre
  dsimp only at hblk
  let p15 := cP14 + h12
  have hp15Nat : p15.toNat = h12.toNat + cP14.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  let s1 := p15 + c14; let k1 : W32 := if s1.ult c14 then 1#32 else 0#32
  let s2 := q7 + s1; let k2 : W32 := if s2.ult s1 then 1#32 else 0#32
  let b0 : W32 := if s2.ult 1#32 then 1#32 else 0#32
  let u7 := s2 + (-1 : Int64).toBitVec.setWidth 32
  let a4 := (k1 + k2) - b0
  have he1 := add_carry_nat p15 c14; have he2 := add_carry_nat q7 s1
  have hk1 : k1.toNat ≤ 1 := by dsimp only [k1]; by_cases h : s1.ult c14 = true <;> simp [h]
  have hk2 : k2.toNat ≤ 1 := by dsimp only [k2]; by_cases h : s2.ult s1 = true <;> simp [h]
  have hsub1 : u7.toNat + 1 = s2.toNat + b0.toNat * 2 ^ 32 := by
    have hm1 : (-1 : Int64).toBitVec.setWidth 32 = w32 (2 ^ 32 - 1) := by decide
    have hs2lt := s2.isLt
    dsimp only [u7, b0]
    rw [hm1, BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases hz : s2.toNat = 0
    · have hu : s2.ult 1#32 = true := by unfold BitVec.ult; rw [hz]; decide
      rw [hz, hu]; decide
    · have hu : s2.ult 1#32 = false := by
        unfold BitVec.ult; simp [BitVec.toNat_ofNat]; omega
      rw [hu]; simp [BitVec.toNat_ofNat]; omega
  have ha4Nat : a4.toNat + b0.toNat = k1.toNat + k2.toNat := by
    have hk12 : (k1 + k2).toNat = k1.toNat + k2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : k1.toNat + k2.toNat < 2 ^ 32)]
    have hb0le : b0.toNat ≤ k1.toNat + k2.toNat := by
      by_cases hz : s2.toNat = 0
      · have : k1.toNat + k2.toNat ≥ 1 := by
          dsimp only [s1, s2, k1, k2] at he1 he2 hz ⊢; rw [hp15Nat] at he1; omega
        have hb0 : b0.toNat ≤ 1 := by dsimp only [b0]; by_cases h : s2.ult 1#32 = true <;> simp [h]
        omega
      · have hu : s2.ult 1#32 = false := by unfold BitVec.ult; simp [BitVec.toNat_ofNat]; omega
        simp [b0, hu]
    dsimp only [a4]
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hk12]; exact hb0le), hk12]
    omega
  have hsum : u7.toNat + a4.toNat * 2 ^ 32 + 1 = (h12.toNat + cP14.toNat) + c14.toNat + q7.toNat :=
    by
    clear r hblk hpre; dsimp only [s1, s2, k1,
      k2] at he1 he2 hsub1 ha4Nat ⊢; rw [hp15Nat] at he1; omega
  refine ⟨r.2.2.2, r.1, u7, a4,
    by simp [r, redCol15Ops, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm], hblk,
    by rw [evalMegaBlock_pc, hpc, show blockBytes (redCol15Ops (masterRedBase isC0 +
      0x25c) (masterFid isC0)) = 36 from rfl,
      w32_add_w32, Nat.add_assoc],
    (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, ?_, ?_, ?_, ?_,
    hsum, ?_⟩
  · simp only [r, redCol15Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      h2, i64w (44 : Int64) 44#32, hraVal]
  · simp only [r, redCol15Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      h2, i64w (48 : Int64) 48#32, hdstVal]
  · simp only [r, redCol15Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      List.headD, h6, h5, h12r, p15, s1, s2, u7]
  · simp only [r, redCol15Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      List.headD, h6, h5, h12r, i64w (1 : Int64) 1#32, p15, s1, s2, k1, k2, b0, a4]
  · intro reg h13 hr5 hr12 h14 h15 h1 h10
    simp only [r, redCol15Ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ hr5, hget _ _ _ _ hr12, hget _ _ _ _ h14, hget _ _ _ _ h15,
      hget _ _ _ _ h1, hget _ _ _ _ h10]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
