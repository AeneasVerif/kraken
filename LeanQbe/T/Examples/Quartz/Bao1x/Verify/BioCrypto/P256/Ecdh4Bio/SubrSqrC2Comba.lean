/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSafeGcdMath

/-!
# Certified Core 2 Inline Comba Squaring (`Ecdh4Bio.SubrSqrC2Comba`)

Reflective macro engine verifying Stage 1 (`0x038c .. 0x07ac`, 321 straight-line RV32IMC
instructions) of Core 2's inline `fe_sqr`:
- Loads 8 input limbs `x : Fe8` from `a1`, allocates a 48-byte stack frame (`sp1 = sp0 - 48`),
  saves `ra` at `32(sp1)` and `outPtr` (`a0`) at `36(sp1)`.
- Runs the 15-column unrolled Comba squaring via 42 reflective `C2Step` macros, storing
  `T.lo` (`w0..w7`) at `0..28(sp1)` and placing `T.hi` (`w8..w15`) in
  `(a1, a2, s0, s1, gp, tp, x26, x27)` where `T = combaSqr16 x` and `T.val = x.val * x.val`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Prologue & Reflective `C2Step` Macro Definitions (`c2@0x038c .. 0x07ac`) -/

def c2SqrProBlock2 : List (Nat × MiniOp4 × Nat) :=
  [(0x03a4, .imm .addi .sp .sp (-48), 2),
   (0x03a6, .sw .ra .sp 32, 2),
   (0x03a8, .sw .a0 .sp 36, 2),
   (0x03aa, .imm .addi .t2 .x0 0, 2),
   (0x03ac, .bin .mul .a3 .a1 .a1, 4),
   (0x03b0, .bin .mulhu .ra .a1 .a1, 4),
   (0x03b4, .sw .a3 .sp 0, 4),
   (0x03b8, .bin .mul .t0 .a1 .a2, 4),
   (0x03bc, .bin .mulhu .t1 .a1 .a2, 4)]

/-- Cyclic rotation of the 3 accumulator temporaries `(t0, t1, t2)`. -/
inductive AccRot where
  | r012 | r120 | r201
  deriving DecidableEq, Repr

def AccRot.lo : AccRot → Reg
  | .r012 => .t0 | .r120 => .t1 | .r201 => .t2

def AccRot.mid : AccRot → Reg
  | .r012 => .t1 | .r120 => .t2 | .r201 => .t0

def AccRot.hi : AccRot → Reg
  | .r012 => .t2 | .r120 => .t0 | .r201 => .t1

/-- The 8 operand/output limb registers (disjoint from `.t0/.t1/.t2/.a0/.a3/.a4/.a5/.ra/.sp`). -/
inductive LimbReg where
  | a1 | a2 | s0 | s1 | gp | tp | x26 | x27
  deriving DecidableEq, Repr

def LimbReg.toReg : LimbReg → Reg
  | .a1 => .a1 | .a2 => .a2 | .s0 => .s0 | .s1 => .s1
  | .gp => .gp | .tp => .tp | .x26 => .x26 | .x27 => .x27

/-- Reflective macro steps covering Core 2 `fe_sqr` Comba body (`0x03c0 .. 0x07ac`). -/
inductive C2Step where
  | emit1
  | macNoC     (rx ry : LimbReg) (rot : AccRot)
  | macZHi     (rx ry : LimbReg) (rot : AccRot)
  | macSetC    (rx ry : LimbReg) (rot : AccRot)
  | macKeepC   (rx ry : LimbReg) (rot : AccRot)
  | macAddC    (rx ry : LimbReg) (rot : AccRot)
  | macInKeepC (rx ry : LimbReg) (rot : AccRot)
  | macInAddC  (rx ry : LimbReg) (rot : AccRot)
  | emitEvMem  (rd : LimbReg) (rot : AccRot) (k : Nat)
  | emitOdMem  (rot : AccRot) (k : Nat)
  | emitEvReg  (rd : LimbReg) (rot : AccRot) (dst : LimbReg)
  | emitOdReg  (rot : AccRot) (dst : LimbReg)
  | emitTop
  deriving DecidableEq, Repr

def c2StepSize : C2Step → Nat
  | .emit1            => 20
  | .macNoC _ _ _     => 20
  | .macZHi _ _ _     => 20
  | .macSetC _ _ _    => 24
  | .macKeepC _ _ _   => 24
  | .macAddC _ _ _    => 28
  | .macInKeepC _ _ _ => 24
  | .macInAddC _ _ _  => 28
  | .emitEvMem _ _ _  => 28
  | .emitOdMem _ _    => 20
  | .emitEvReg _ _ _  => 28
  | .emitOdReg _ _    => 20
  | .emitTop          => 4

def c2StepBlock (pc : Nat) : C2Step → List (Nat × MiniOp4 × Nat)
  | .emit1 =>
    [(pc,      .imm .srli .a3 .t0 31, 4),
     (pc + 4,  .imm .slli .t0 .t0 1, 2),
     (pc + 6,  .bin .add .t0 .t0 .ra, 2),
     (pc + 8,  .sw .t0 .sp 4, 2),
     (pc + 10, .nop, 2),
     (pc + 12, .bin .sltu .ra .t0 .ra, 4),
     (pc + 16, .bin .add .ra .ra .a3, 4)]
  | .macNoC rx ry rot =>
    let rL := rot.lo; let rM := rot.mid
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu .a4 rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rL rL .a3, 4),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add .a4 .a4 .a5, 2),
     (pc + 18, .bin .add rM rM .a4, 2)]
  | .macZHi rx ry rot =>
    let rL := rot.lo; let rM := rot.mid
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu rM rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rL rL .a3, 4),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add rM rM .a5, 4)]
  | .macSetC rx ry rot =>
    let rL := rot.lo; let rM := rot.mid; let rH := rot.hi
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu .a4 rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rL rL .a3, 4),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add .a4 .a4 .a5, 2),
     (pc + 18, .bin .add rM rM .a4, 2),
     (pc + 20, .bin .sltu rH rM .a4, 4)]
  | .macKeepC rx ry rot =>
    let rL := rot.lo; let rM := rot.mid
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu .a4 rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rL rL .a3, 4),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add .a4 .a4 .a5, 2),
     (pc + 18, .bin .add rM rM .a4, 2),
     (pc + 20, .bin .sltu .a5 rM .a4, 4)]
  | .macAddC rx ry rot =>
    let rL := rot.lo; let rM := rot.mid; let rH := rot.hi
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu .a4 rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rL rL .a3, 4),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add .a4 .a4 .a5, 2),
     (pc + 18, .bin .add rM rM .a4, 2),
     (pc + 20, .bin .sltu .a3 rM .a4, 4),
     (pc + 24, .bin .add rH rH .a3, 4)]
  | .macInKeepC rx ry rot =>
    let rL := rot.lo; let rM := rot.mid; let rH := rot.hi
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu .a4 rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rH rH .a5, 2),
     (pc + 10, .bin .add rL rL .a3, 2),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add .a4 .a4 .a5, 2),
     (pc + 18, .bin .add rM rM .a4, 2),
     (pc + 20, .bin .sltu .a5 rM .a4, 4)]
  | .macInAddC rx ry rot =>
    let rL := rot.lo; let rM := rot.mid; let rH := rot.hi
    [(pc,      .bin .mul .a3 rx.toReg ry.toReg, 4),
     (pc + 4,  .bin .mulhu .a4 rx.toReg ry.toReg, 4),
     (pc + 8,  .bin .add rH rH .a5, 2),
     (pc + 10, .bin .add rL rL .a3, 2),
     (pc + 12, .bin .sltu .a5 rL .a3, 4),
     (pc + 16, .bin .add .a4 .a4 .a5, 2),
     (pc + 18, .bin .add rM rM .a4, 2),
     (pc + 20, .bin .sltu .a3 rM .a4, 4),
     (pc + 24, .bin .add rH rH .a3, 4)]
  | .emitEvMem rd rot k =>
    let rL := rot.lo; let ofs : Int64 := Int64.ofInt (4 * k)
    [(pc,      .bin .mul .a4 rd.toReg rd.toReg, 4),
     (pc + 4,  .bin .mulhu .a5 rd.toReg rd.toReg, 4),
     (pc + 8,  .imm .srli .a0 rL 31, 4),
     (pc + 12, .imm .slli rL rL 1, 2),
     (pc + 14, .bin .add .a4 .a4 .ra, 2),
     (pc + 16, .bin .add .a4 .a4 rL, 2),
     (pc + 18, .sw .a4 .sp ofs, 2),
     (pc + 20, .bin .sltu rL .a4 rL, 4),
     (pc + 24, .bin .add .ra .a5 rL, 4)]
  | .emitOdMem rot k =>
    let rL := rot.lo; let ofs : Int64 := Int64.ofInt (4 * k)
    [(pc,      .imm .srli .a3 rL 31, 4),
     (pc + 4,  .imm .slli rL rL 1, 2),
     (pc + 6,  .bin .add rL rL .a0, 2),
     (pc + 8,  .bin .add rL rL .ra, 2),
     (pc + 10, .sw rL .sp ofs, 2),
     (pc + 12, .bin .sltu .ra rL .ra, 4),
     (pc + 16, .bin .add .ra .ra .a3, 4)]
  | .emitEvReg rd rot dst =>
    let rL := rot.lo
    [(pc,      .bin .mul .a4 rd.toReg rd.toReg, 4),
     (pc + 4,  .bin .mulhu .a5 rd.toReg rd.toReg, 4),
     (pc + 8,  .imm .srli .a0 rL 31, 4),
     (pc + 12, .imm .slli rL rL 1, 2),
     (pc + 14, .bin .add .a4 .a4 .ra, 2),
     (pc + 16, .bin .add dst.toReg .a4 rL, 4),
     (pc + 20, .bin .sltu rL dst.toReg rL, 4),
     (pc + 24, .bin .add .ra .a5 rL, 4)]
  | .emitOdReg rot dst =>
    let rL := rot.lo
    [(pc,      .imm .srli .a3 rL 31, 4),
     (pc + 4,  .imm .slli rL rL 1, 2),
     (pc + 6,  .bin .add rL rL .a0, 2),
     (pc + 8,  .bin .add dst.toReg rL .ra, 4),
     (pc + 12, .bin .sltu .ra dst.toReg .ra, 4),
     (pc + 16, .bin .add .ra .ra .a3, 4)]
  | .emitTop =>
    [(pc, .bin .add .x27 .ra .a0, 4)]

/-- Full 42-step reflective program for Core 2 `fe_sqr` Comba body (`0x03c0 .. 0x07ac`). -/
def c2CombaProg1 : List C2Step :=
  [.emit1,
   .macNoC .a1 .s0 .r120, .emitEvMem .a2 .r120 2,
   .macZHi .a1 .s1 .r201, .macSetC .a2 .s0 .r201, .emitOdMem .r201 3,
   .macSetC .a1 .gp .r012, .macAddC .a2 .s1 .r012, .emitEvMem .s0 .r012 4,
   .macSetC .a1 .tp .r120, .macKeepC .a2 .gp .r120, .macInAddC .s0 .s1 .r120, .emitOdMem .r120 5]

def c2CombaProg2 : List C2Step :=
  [.macSetC .a1 .x26 .r201, .macKeepC .a2 .tp .r201, .macInAddC .s0 .gp .r201,
    .emitEvMem .s1 .r201 6,
   .macSetC .a1 .x27 .r012, .macKeepC .a2 .x26 .r012, .macInKeepC .s0 .tp .r012,
   .macInAddC .s1 .gp .r012, .emitOdMem .r012 7,
   .macSetC .a2 .x27 .r120, .macKeepC .s0 .x26 .r120, .macInAddC .s1 .tp .r120,
   .emitEvReg .gp .r120 .a1]

def c2CombaProg3 : List C2Step :=
  [.macSetC .s0 .x27 .r201, .macKeepC .s1 .x26 .r201, .macInAddC .gp .tp .r201,
   .emitOdReg .r201 .a2,
   .macSetC .s1 .x27 .r012, .macAddC .gp .x26 .r012, .emitEvReg .tp .r012 .s0,
   .macSetC .gp .x27 .r120, .macAddC .tp .x26 .r120, .emitOdReg .r120 .s1,
   .macNoC .tp .x27 .r201, .emitEvReg .x26 .r201 .gp,
   .macZHi .x26 .x27 .r012, .emitOdReg .r012 .tp,
   .emitEvReg .x27 .r120 .x26, .emitTop]

noncomputable def checkC2Steps (pc : Nat) : List C2Step → Bool
  | [] => true
  | s :: rest =>
    let blk := c2StepBlock pc s
    (decodeSLBlock4 2 pc blk.length == some blk) && checkC2Steps (pc + c2StepSize s) rest

noncomputable def checkC2SqrPro : Bool :=
  (decodeSLBlock4 2 0x038c 9 == some (sqcProBlock1 0x038c)) &&
  (decodeSLBlock4 2 0x03a4 9 == some c2SqrProBlock2)

theorem c2_sqrPro_cert : checkC2SqrPro = true := by decide +kernel
theorem c2_comba1_cert : checkC2Steps 0x03c0 c2CombaProg1 = true := by decide +kernel
theorem c2_comba2_cert : checkC2Steps 0x04f4 c2CombaProg2 = true := by decide +kernel
theorem c2_comba3_cert : checkC2Steps 0x063c c2CombaProg3 = true := by decide +kernel

/-! ## 2. Trace & Functional Semantics of `C2Step` -/

def c2StepTrace (pc : Nat) (s : C2Step) (sp1 : BitVec 32) : List CoreStepSpec :=
  match s with
  | .emit1 =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 6), none, .pure),
     (BitVec.ofNat 32 (pc + 8), some (true, sp1 + 4#32, 4), .pure),
     (BitVec.ofNat 32 (pc + 10), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure)]
  | .macNoC _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure), (BitVec.ofNat 32 (pc + 18), none, .pure)]
  | .macZHi _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure)]
  | .macSetC _ _ _ | .macKeepC _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure), (BitVec.ofNat 32 (pc + 18), none, .pure),
     (BitVec.ofNat 32 (pc + 20), none, .pure)]
  | .macAddC _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure), (BitVec.ofNat 32 (pc + 18), none, .pure),
     (BitVec.ofNat 32 (pc + 20), none, .pure), (BitVec.ofNat 32 (pc + 24), none, .pure)]
  | .macInKeepC _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 10), none, .pure),
     (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure),
     (BitVec.ofNat 32 (pc + 18), none, .pure), (BitVec.ofNat 32 (pc + 20), none, .pure)]
  | .macInAddC _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 10), none, .pure),
     (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure),
     (BitVec.ofNat 32 (pc + 18), none, .pure), (BitVec.ofNat 32 (pc + 20), none, .pure),
     (BitVec.ofNat 32 (pc + 24), none, .pure)]
  | .emitEvMem _ _ k =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 14), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure),
     (BitVec.ofNat 32 (pc + 18), some (true, sp1 + BitVec.ofNat 32 (4 * k), 4), .pure),
     (BitVec.ofNat 32 (pc + 20), none, .pure), (BitVec.ofNat 32 (pc + 24), none, .pure)]
  | .emitOdMem _ k =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 6), none, .pure), (BitVec.ofNat 32 (pc + 8), none, .pure),
     (BitVec.ofNat 32 (pc + 10), some (true, sp1 + BitVec.ofNat 32 (4 * k), 4), .pure),
     (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure)]
  | .emitEvReg _ _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 14), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure),
     (BitVec.ofNat 32 (pc + 20), none, .pure), (BitVec.ofNat 32 (pc + 24), none, .pure)]
  | .emitOdReg _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 6), none, .pure), (BitVec.ofNat 32 (pc + 8), none, .pure),
     (BitVec.ofNat 32 (pc + 12), none, .pure), (BitVec.ofNat 32 (pc + 16), none, .pure)]
  | .emitTop =>
    [(BitVec.ofNat 32 pc, none, .pure)]

def c2StepsTrace (pc : Nat) (sp1 : BitVec 32) : List C2Step → List CoreStepSpec
  | [] => []
  | s :: rest => c2StepTrace pc s sp1 ++ c2StepsTrace (pc + c2StepSize s) sp1 rest

def c2StepsEndPc (pc : Nat) : List C2Step → Nat
  | [] => pc
  | s :: rest => c2StepsEndPc (pc + c2StepSize s) rest

/-- Pure functional semantics of a single `C2Step` (expressed directly via `sqcAcc`/`sqcFinOdd`/
`sqcFinEven`!). -/
noncomputable def c2StepEval (s : C2Step) (st : SRegs × Imem) : SRegs × Imem :=
  let (r, im) := st
  match s with
  | .emit1 =>
    let (w1, ra') := sqcFinOdd r.t0 r.ra 0#32
    let im' := im.writeWord ((r.sp + 4#32).extractLsb' 2 10) w1
    ({ r with a3 := r.t0.ushiftRight 31, t0 := w1, ra := ra' }, im')
  | .macNoC rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let (lo', mid', _) := sqcAcc (r.get rot.lo) (r.get rot.mid) 0#32 (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let r1 := (r.set rot.lo lo').set rot.mid mid'
    ({ r1 with a3 := loP, a4 := rvMulhu a b + c0, a5 := c0 }, im)
  | .macZHi rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let (lo', mid', _) := sqcAcc (r.get rot.lo) 0#32 0#32 (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let r1 := (r.set rot.lo lo').set rot.mid mid'
    ({ r1 with a3 := loP, a5 := c0 }, im)
  | .macSetC rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let (lo', mid', hi') := sqcAcc (r.get rot.lo) (r.get rot.mid) 0#32 (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let r1 := ((r.set rot.lo lo').set rot.mid mid').set rot.hi hi'
    ({ r1 with a3 := loP, a4 := rvMulhu a b + c0, a5 := c0 }, im)
  | .macKeepC rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let (lo', mid', cHi) := sqcAcc (r.get rot.lo) (r.get rot.mid) 0#32 (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let r1 := (r.set rot.lo lo').set rot.mid mid'
    ({ r1 with a3 := loP, a4 := rvMulhu a b + c0, a5 := cHi }, im)
  | .macAddC rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let (lo', mid', hi') :=
      sqcAcc (r.get rot.lo) (r.get rot.mid) (r.get rot.hi) (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let hiP := rvMulhu a b + c0
    let c1 := if mid'.ult hiP then 1#32 else 0#32
    let r1 := ((r.set rot.lo lo').set rot.mid mid').set rot.hi hi'
    ({ r1 with a3 := c1, a4 := hiP, a5 := c0 }, im)
  | .macInKeepC rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let rHi1 := r.get rot.hi + r.a5
    let (lo', mid', cHi) := sqcAcc (r.get rot.lo) (r.get rot.mid) 0#32 (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let r1 := ((r.set rot.lo lo').set rot.mid mid').set rot.hi rHi1
    ({ r1 with a3 := loP, a4 := rvMulhu a b + c0, a5 := cHi }, im)
  | .macInAddC rx ry rot =>
    let a := r.get rx.toReg; let b := r.get ry.toReg
    let rHi1 := r.get rot.hi + r.a5
    let (lo', mid', hi') := sqcAcc (r.get rot.lo) (r.get rot.mid) rHi1 (a * b) (rvMulhu a b)
    let loP := a * b
    let c0 := if lo'.ult loP then 1#32 else 0#32
    let hiP := rvMulhu a b + c0
    let c1 := if mid'.ult hiP then 1#32 else 0#32
    let r1 := ((r.set rot.lo lo').set rot.mid mid').set rot.hi hi'
    ({ r1 with a3 := c1, a4 := hiP, a5 := c0 }, im)
  | .emitEvMem rd rot k =>
    let d := r.get rd.toReg
    let (w, ra', a0') := sqcFinEven (r.get rot.lo) r.ra (d * d) (rvMulhu d d)
    let c := if w.ult (r.get rot.lo <<< 1) then 1#32 else 0#32
    let im' := im.writeWord ((r.sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) w
    let r1 := r.set rot.lo c
    ({ r1 with a4 := w, a5 := rvMulhu d d, a0 := a0', ra := ra' }, im')
  | .emitOdMem rot k =>
    let vL := r.get rot.lo
    let (w, ra') := sqcFinOdd vL r.ra r.a0
    let im' := im.writeWord ((r.sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) w
    let r1 := r.set rot.lo w
    ({ r1 with a3 := vL.ushiftRight 31, ra := ra' }, im')
  | .emitEvReg rd rot dst =>
    let d := r.get rd.toReg
    let (w, ra', a0') := sqcFinEven (r.get rot.lo) r.ra (d * d) (rvMulhu d d)
    let c := if w.ult (r.get rot.lo <<< 1) then 1#32 else 0#32
    let r1 := (r.set rot.lo c).set dst.toReg w
    ({ r1 with a4 := d * d + r.ra, a5 := rvMulhu d d, a0 := a0', ra := ra' }, im)
  | .emitOdReg rot dst =>
    let vL := r.get rot.lo
    let (w, ra') := sqcFinOdd vL r.ra r.a0
    let r1 := (r.set rot.lo ((vL <<< 1) + r.a0)).set dst.toReg w
    ({ r1 with a3 := vL.ushiftRight 31, ra := ra' }, im)
  | .emitTop =>
    ({ r with x27 := r.ra + r.a0 }, im)

noncomputable def c2StepsEval : List C2Step → SRegs × Imem → SRegs × Imem
  | [], st => st
  | s :: rest, st => c2StepsEval rest (c2StepEval s st)

def c2StepMemOk : C2Step → Prop
  | .emitEvMem _ _ k => k < 8
  | .emitOdMem _ k   => k < 8
  | _                => True

def c2StepsMemOk : List C2Step → Prop
  | [] => True
  | s :: rest => c2StepMemOk s ∧ c2StepsMemOk rest

/-! ## 3. Generic Soundness of `C2Step` & `c2Steps_exec` -/

private theorem slBlockEndPc_c2Step (pc : Nat) (s : C2Step) :
    slBlockEndPc pc (c2StepBlock pc s) = pc + c2StepSize s := by
  cases s <;> simp only [c2StepBlock, c2StepSize, slBlockEndPc] <;> omega

private theorem i64_ofInt_4k (k : Nat) (hk : k < 8) :
    (Int64.ofInt (4 * k)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem c2Step_sp_pres (s : C2Step) (r : SRegs) (im : Imem) :
    (c2StepEval s (r, im)).1.sp = r.sp := by
  cases s with
  | emitEvReg rd rot dst => cases rot <;> cases dst <;> rfl
  | emitOdReg rot dst => cases rot <;> cases dst <;> rfl
  | macNoC _ _ rot | macZHi _ _ rot | macSetC _ _ rot | macKeepC _ _ rot
  | macAddC _ _ rot | macInKeepC _ _ rot | macInAddC _ _ rot
  | emitEvMem _ rot _ | emitOdMem rot _ => cases rot <;> rfl
  | emit1 | emitTop => rfl

private theorem c2Step_imem_agr (s : C2Step) (r : SRegs) (im : Imem) {sp1 : BitVec 32}
    (hsp : r.sp = sp1) (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (hmok : c2StepMemOk s) :
    imemAgreeOutside im (c2StepEval s (r, im)).2 (sp1.toNat / 4) (sp1.toNat / 4 + 8) := by
  have hWr : ∀ k : Nat, k < 8 → ∀ v : BitVec 32,
      imemAgreeOutside im (im.writeWord ((sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v)
        (sp1.toNat / 4) (sp1.toNat / 4 + 8) := fun k hk v => by
    have hidx : (sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 (sp1.toNat / 4 + k) := by
      have hfit := hspOk.2
      have hal := hspOk.1.2.2
      have h1 : (sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
          BitVec.ofNat 10 ((sp1 + BitVec.ofNat 32 (4 * k)).toNat / 4) :=
        sgFg_idx_eq hal (by omega)
      rw [h1, bv32_add_const_toNat (by omega)]
      congr 1; omega
    rw [hidx]
    exact imemAgreeOutside_writeWord im v (by omega) (by omega) (by have := hspOk.2; omega)
  cases s with
  | emit1 =>
    dsimp only [c2StepEval]
    rw [hsp]
    exact hWr 1 (by decide) _
  | emitEvMem _ _ k =>
    dsimp only [c2StepEval]
    rw [hsp]
    exact hWr k hmok _
  | emitOdMem _ k =>
    dsimp only [c2StepEval]
    rw [hsp]
    exact hWr k hmok _
  | macNoC _ _ _ | macZHi _ _ _ | macSetC _ _ _ | macKeepC _ _ _
  | macAddC _ _ _ | macInKeepC _ _ _ | macInAddC _ _ _
  | emitEvReg _ _ _ | emitOdReg _ _ | emitTop =>
    exact imemAgreeOutside_refl _ _ _

private theorem limbReg_get_set_a3 (lr : LimbReg) (r : SRegs) (v : BitVec 32) :
    (r.set .a3 v).get lr.toReg = r.get lr.toReg := by cases lr <;> rfl

private theorem limbReg_get_set_a4 (lr : LimbReg) (r : SRegs) (v : BitVec 32) :
    (r.set .a4 v).get lr.toReg = r.get lr.toReg := by cases lr <;> rfl

private theorem c2Step_mac2_step {pc : Nat} {s : C2Step} {sp1 : BitVec 32} (r : SRegs) (im : Imem)
    (hmac : match s with
      | .macAddC _ _ _ | .macInKeepC _ _ _ | .macInAddC _ _ _ => True
      | _ => False) :
    SLBlock4PreS 2 (c2StepBlock pc s) r im [] ∧
    evalSLBlock4S (c2StepBlock pc s) r im [] =
      ((c2StepEval s (r, im)).1, (c2StepEval s (r, im)).2, [], c2StepTrace pc s sp1) := by
  cases s with
  | macAddC rx ry rot =>
    obtain ⟨vx, hvx⟩ : ∃ v, r.get rx.toReg = v := ⟨_, rfl⟩
    obtain ⟨vy, hvy⟩ : ∃ v, r.get ry.toReg = v := ⟨_, rfl⟩
    refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
    have hsplit : c2StepBlock pc (.macAddC rx ry rot) =
        [(pc, .bin .mul .a3 rx.toReg ry.toReg, 4),
         (pc + 4, .bin .mulhu .a4 rx.toReg ry.toReg, 4)] ++
        [(pc + 8, .bin .add rot.lo rot.lo .a3, 4),
         (pc + 12, .bin .sltu .a5 rot.lo .a3, 4),
         (pc + 16, .bin .add .a4 .a4 .a5, 2),
         (pc + 18, .bin .add rot.mid rot.mid .a4, 2),
         (pc + 20, .bin .sltu .a3 rot.mid .a4, 4),
         (pc + 24, .bin .add rot.hi rot.hi .a3, 4)] := rfl
    rw [hsplit, evalSLBlock4S_append]
    have h1 : evalSLBlock4S
        [(pc, .bin .mul .a3 rx.toReg ry.toReg, 4),
         (pc + 4, .bin .mulhu .a4 rx.toReg ry.toReg, 4)] r im [] =
        ({ r with a3 := vx * vy, a4 := rvMulhu vx vy }, im, [],
         [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) := by
      dsimp only [evalSLBlock4S, execMini4S, evalBinOp4]
      simp only [limbReg_get_set_a3, hvx, hvy]
      dsimp only [SRegs.set]
    rw [h1]
    cases rot <;>
    · dsimp only [AccRot.lo, AccRot.mid, AccRot.hi, evalSLBlock4S, execMini4S, evalBinOp4,
        c2StepEval, c2StepTrace, sqcAcc]
      rw [hvx, hvy]
      dsimp only [SRegs.get, SRegs.set]; rfl
  | macInKeepC rx ry rot =>
    obtain ⟨vx, hvx⟩ : ∃ v, r.get rx.toReg = v := ⟨_, rfl⟩
    obtain ⟨vy, hvy⟩ : ∃ v, r.get ry.toReg = v := ⟨_, rfl⟩
    refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
    have hsplit : c2StepBlock pc (.macInKeepC rx ry rot) =
        [(pc, .bin .mul .a3 rx.toReg ry.toReg, 4),
         (pc + 4, .bin .mulhu .a4 rx.toReg ry.toReg, 4)] ++
        [(pc + 8, .bin .add rot.hi rot.hi .a5, 2),
         (pc + 10, .bin .add rot.lo rot.lo .a3, 2),
         (pc + 12, .bin .sltu .a5 rot.lo .a3, 4),
         (pc + 16, .bin .add .a4 .a4 .a5, 2),
         (pc + 18, .bin .add rot.mid rot.mid .a4, 2),
         (pc + 20, .bin .sltu .a5 rot.mid .a4, 4)] := rfl
    rw [hsplit, evalSLBlock4S_append]
    have h1 : evalSLBlock4S
        [(pc, .bin .mul .a3 rx.toReg ry.toReg, 4),
         (pc + 4, .bin .mulhu .a4 rx.toReg ry.toReg, 4)] r im [] =
        ({ r with a3 := vx * vy, a4 := rvMulhu vx vy }, im, [],
         [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) := by
      dsimp only [evalSLBlock4S, execMini4S, evalBinOp4]
      simp only [limbReg_get_set_a3, hvx, hvy]
      dsimp only [SRegs.set]
    rw [h1]
    cases rot <;>
    · dsimp only [AccRot.lo, AccRot.mid, AccRot.hi, evalSLBlock4S, execMini4S, evalBinOp4,
        c2StepEval, c2StepTrace, sqcAcc]
      rw [hvx, hvy]
      dsimp only [SRegs.get, SRegs.set]
      simp only [BitVec.zero_add]; rfl
  | macInAddC rx ry rot =>
    obtain ⟨vx, hvx⟩ : ∃ v, r.get rx.toReg = v := ⟨_, rfl⟩
    obtain ⟨vy, hvy⟩ : ∃ v, r.get ry.toReg = v := ⟨_, rfl⟩
    refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
    have hsplit : c2StepBlock pc (.macInAddC rx ry rot) =
        [(pc, .bin .mul .a3 rx.toReg ry.toReg, 4),
         (pc + 4, .bin .mulhu .a4 rx.toReg ry.toReg, 4)] ++
        [(pc + 8, .bin .add rot.hi rot.hi .a5, 2),
         (pc + 10, .bin .add rot.lo rot.lo .a3, 2),
         (pc + 12, .bin .sltu .a5 rot.lo .a3, 4),
         (pc + 16, .bin .add .a4 .a4 .a5, 2),
         (pc + 18, .bin .add rot.mid rot.mid .a4, 2),
         (pc + 20, .bin .sltu .a3 rot.mid .a4, 4),
         (pc + 24, .bin .add rot.hi rot.hi .a3, 4)] := rfl
    rw [hsplit, evalSLBlock4S_append]
    have h1 : evalSLBlock4S
        [(pc, .bin .mul .a3 rx.toReg ry.toReg, 4),
         (pc + 4, .bin .mulhu .a4 rx.toReg ry.toReg, 4)] r im [] =
        ({ r with a3 := vx * vy, a4 := rvMulhu vx vy }, im, [],
         [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) := by
      dsimp only [evalSLBlock4S, execMini4S, evalBinOp4]
      simp only [limbReg_get_set_a3, hvx, hvy]
      dsimp only [SRegs.set]
    rw [h1]
    cases rot <;>
    · dsimp only [AccRot.lo, AccRot.mid, AccRot.hi, evalSLBlock4S, execMini4S, evalBinOp4,
        c2StepEval, c2StepTrace, sqcAcc]
      rw [hvx, hvy]
      dsimp only [SRegs.get, SRegs.set]; rfl
  | emit1 | macNoC _ _ _ | macZHi _ _ _ | macSetC _ _ _ | macKeepC _ _ _
  | emitEvMem _ _ _ | emitOdMem _ _ | emitEvReg _ _ _ | emitOdReg _ _ | emitTop =>
    exact False.elim hmac

private theorem c2Step_mac_step {pc : Nat} {s : C2Step} {sp1 : BitVec 32} (r : SRegs) (im : Imem)
    (hmac : match s with
      | .macNoC _ _ _ | .macZHi _ _ _ | .macSetC _ _ _ | .macKeepC _ _ _ => True
      | _ => False) :
    SLBlock4PreS 2 (c2StepBlock pc s) r im [] ∧
    evalSLBlock4S (c2StepBlock pc s) r im [] =
      ((c2StepEval s (r, im)).1, (c2StepEval s (r, im)).2, [], c2StepTrace pc s sp1) := by
  cases s with
  | macNoC rx ry rot =>
    cases rot <;>
    · refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
      dsimp only [c2StepBlock, AccRot.lo, AccRot.mid, evalSLBlock4S, execMini4S, evalBinOp4,
        c2StepEval, c2StepTrace, sqcAcc]
      simp only [limbReg_get_set_a3]
      generalize r.get rx.toReg = vx; generalize r.get ry.toReg = vy
      dsimp only [SRegs.get, SRegs.set]; rfl
  | macZHi rx ry rot =>
    cases rot <;>
    · refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
      dsimp only [c2StepBlock, AccRot.lo, AccRot.mid, evalSLBlock4S, execMini4S, evalBinOp4,
        c2StepEval, c2StepTrace, sqcAcc]
      simp only [limbReg_get_set_a3]
      generalize r.get rx.toReg = vx; generalize r.get ry.toReg = vy
      dsimp only [SRegs.get, SRegs.set]
      simp only [BitVec.zero_add]; rfl
  | macSetC rx ry rot =>
    cases rot <;>
    · refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
      dsimp only [c2StepBlock, AccRot.lo, AccRot.mid, AccRot.hi, evalSLBlock4S, execMini4S,
        evalBinOp4, c2StepEval, c2StepTrace, sqcAcc]
      simp only [limbReg_get_set_a3]
      generalize r.get rx.toReg = vx; generalize r.get ry.toReg = vy
      dsimp only [SRegs.get, SRegs.set]
      simp only [BitVec.zero_add]; rfl
  | macKeepC rx ry rot =>
    cases rot <;>
    · refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
      dsimp only [c2StepBlock, AccRot.lo, AccRot.mid, evalSLBlock4S, execMini4S, evalBinOp4,
        c2StepEval, c2StepTrace, sqcAcc]
      simp only [limbReg_get_set_a3]
      generalize r.get rx.toReg = vx; generalize r.get ry.toReg = vy
      dsimp only [SRegs.get, SRegs.set]
      simp only [BitVec.zero_add]; rfl
  | emit1 | macAddC _ _ _ | macInKeepC _ _ _ | macInAddC _ _ _
  | emitEvMem _ _ _ | emitOdMem _ _ | emitEvReg _ _ _ | emitOdReg _ _ | emitTop =>
    exact False.elim hmac

private theorem c2Step_exec {pc : Nat} {s : C2Step} {sp1 : BitVec 32}
    (hchk : decodeSLBlock4 2 pc (c2StepBlock pc s).length = some (c2StepBlock pc s))
    (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (hmok : c2StepMemOk s)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded 2 im) (hsp : r.sp = sp1) :
    let (r', im') := c2StepEval s (r, im)
    CoreObsIoExec 2 (c2StepTrace pc s sp1)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = r'.toCore (BitVec.ofNat 32 (pc + c2StepSize s)) ∧ im0 = im' ∧
        coreImemLoaded 2 im') := by
  dsimp only
  have h31 : (31 : Int64).toBitVec.toNat = 31 := rfl
  have h1s : (1 : Int64).toBitVec.toNat = 1 := rfl
  have h4  : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hStep : SLBlock4PreS 2 (c2StepBlock pc s) r im [] ∧
      evalSLBlock4S (c2StepBlock pc s) r im [] =
        ((c2StepEval s (r, im)).1, (c2StepEval s (r, im)).2, [], c2StepTrace pc s sp1) := by
    cases s with
    | emit1 =>
      have hfit1 : sp1.toNat + 4 * (1 + 1) ≤ 0x1000 := by have := hspOk.2; omega
      have hpre : SLBlock4PreS 2 (c2StepBlock pc .emit1) r im [] := by
        dsimp only [c2StepBlock, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4, evalImmOp4,
          SRegs.get, SRegs.set]
        rw [hsp, h4]
        exact ⟨trivial, trivial, trivial, isCoreStackAddr_off hspOk.1 (k := 1) hfit1,
          trivial, trivial, trivial, trivial⟩
      refine ⟨hpre, ?_⟩
      dsimp only [c2StepBlock, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, c2StepEval, c2StepTrace, sqcFinOdd]
      simp only [h31, h1s, h4, hsp, BitVec.add_zero]
    | macNoC _ _ _ | macZHi _ _ _ | macSetC _ _ _ | macKeepC _ _ _ =>
      exact c2Step_mac_step r im trivial
    | macAddC _ _ _ | macInKeepC _ _ _ | macInAddC _ _ _ =>
      exact c2Step_mac2_step r im trivial
    | emitEvMem rd rot k =>
      have hk8 : k < 8 := hmok
      have hfitK : sp1.toNat + 4 * (k + 1) ≤ 0x1000 := by have := hspOk.2; omega
      have hofs := i64_ofInt_4k k hk8
      cases rot <;>
      · refine ⟨?_, ?_⟩
        · dsimp only [c2StepBlock, AccRot.lo, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
            evalImmOp4, SRegs.get, SRegs.set]
          rw [hsp, hofs]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
            isCoreStackAddr_off hspOk.1 (k := k) hfitK, trivial, trivial, trivial⟩
        · dsimp only [c2StepBlock, AccRot.lo, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
            c2StepEval, c2StepTrace, sqcFinEven]
          simp only [limbReg_get_set_a4]
          generalize r.get rd.toReg = vd
          dsimp only [SRegs.get, SRegs.set]
          simp only [h31, h1s, hsp, hofs]; rfl
    | emitOdMem rot k =>
      have hk8 : k < 8 := hmok
      have hfitK : sp1.toNat + 4 * (k + 1) ≤ 0x1000 := by have := hspOk.2; omega
      have hofs := i64_ofInt_4k k hk8
      cases rot <;>
      · refine ⟨?_, ?_⟩
        · dsimp only [c2StepBlock, AccRot.lo, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
            evalImmOp4, SRegs.get, SRegs.set]
          rw [hsp, hofs]
          exact ⟨trivial, trivial, trivial, trivial,
            isCoreStackAddr_off hspOk.1 (k := k) hfitK, trivial, trivial, trivial⟩
        · dsimp only [c2StepBlock, AccRot.lo, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
            SRegs.get, SRegs.set, c2StepEval, c2StepTrace, sqcFinOdd]
          simp only [h31, h1s, hsp, hofs]
    | emitEvReg rd rot dst =>
      cases rot <;> cases dst <;>
      · refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
        dsimp only [c2StepBlock, AccRot.lo, evalSLBlock4S, execMini4S, evalBinOp4,
          evalImmOp4, c2StepEval, c2StepTrace, sqcFinEven]
        simp only [limbReg_get_set_a4]
        generalize r.get rd.toReg = vd
        dsimp only [LimbReg.toReg, SRegs.get, SRegs.set]
        simp only [h31, h1s]; rfl
    | emitOdReg rot dst =>
      cases rot <;> cases dst <;>
      · refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
        dsimp only [c2StepBlock, AccRot.lo, LimbReg.toReg, evalSLBlock4S, execMini4S, evalBinOp4,
          evalImmOp4, SRegs.get, SRegs.set, c2StepEval, c2StepTrace, sqcFinOdd]
        simp only [h31, h1s]
    | emitTop =>
      refine ⟨by simp only [c2StepBlock, SLBlock4PreS, Mini4PreS, and_self], ?_⟩
      dsimp only [c2StepBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set,
        c2StepEval, c2StepTrace]
  have hb := slBlock4S_exec hchk hload hStep.1 hStep.2
  rw [slBlockEndPc_c2Step] at hb
  exact hb.1.conseq (fun _ _ h => h) fun c0 im0 ⟨hc0, him0⟩ => ⟨hc0, him0, hb.2⟩

theorem c2Steps_exec {sp1 : BitVec 32} (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000) :
    ∀ (steps : List C2Step) (pc : Nat) (r : SRegs) (im : Imem),
      checkC2Steps pc steps = true → c2StepsMemOk steps →
      coreImemLoaded 2 im → r.sp = sp1 →
      let (r', im') := c2StepsEval steps (r, im)
      CoreObsIoExec 2 (c2StepsTrace pc sp1 steps)
        (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
        (fun c0 im0 =>
          c0 = r'.toCore (BitVec.ofNat 32 (c2StepsEndPc pc steps)) ∧ im0 = im' ∧
          coreImemLoaded 2 im' ∧ r'.sp = sp1 ∧
          imemAgreeOutside im im' (sp1.toNat / 4) (sp1.toNat / 4 + 8)) := by
  intro steps
  induction steps with
  | nil =>
    intro pc r im _ _ hload hsp
    exact .nil fun _ _ ⟨hc0, him0⟩ => ⟨hc0, him0, hload, hsp, imemAgreeOutside_refl _ _ _⟩
  | cons s rest ih =>
    intro pc r im hchk hmok hload hsp
    dsimp only [checkC2Steps] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨r1, im1, hst1⟩ : ∃ r1 im1, c2StepEval s (r, im) = (r1, im1) :=
      ⟨(c2StepEval s (r, im)).1, (c2StepEval s (r, im)).2, rfl⟩
    have hsp1 : r1.sp = sp1 := by
      rw [show r1 = (c2StepEval s (r, im)).1 from congrArg Prod.fst hst1.symm]
      exact (c2Step_sp_pres s r im).trans hsp
    have hagr1 : imemAgreeOutside im im1 (sp1.toNat / 4) (sp1.toNat / 4 + 8) := by
      rw [show im1 = (c2StepEval s (r, im)).2 from congrArg Prod.snd hst1.symm]
      exact c2Step_imem_agr s r im hsp hspOk hmok.1
    have h1 := c2Step_exec hchk.1 hspOk hmok.1 r im hload hsp
    dsimp only at h1
    rw [hst1] at h1
    have h2 : CoreObsIoExec 2 (c2StepsTrace (pc + c2StepSize s) sp1 rest)
        (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 (pc + c2StepSize s)) ∧ im0 = im1 ∧
          coreImemLoaded 2 im1)
        (fun c0 im0 =>
          let (r', im') := c2StepsEval rest (r1, im1)
          c0 = r'.toCore (BitVec.ofNat 32 (c2StepsEndPc (pc + c2StepSize s) rest)) ∧ im0 = im' ∧
          coreImemLoaded 2 im' ∧ r'.sp = sp1 ∧
          imemAgreeOutside im im' (sp1.toNat / 4) (sp1.toNat / 4 + 8)) :=
      coreObsIoExec_pointwise fun _ _ ⟨hc1, him1, hL1⟩ => by
        rw [hc1, him1]
        exact (ih (pc + c2StepSize s) r1 im1 hchk.2 hmok.2 hL1 hsp1).conseq
          (fun _ _ h => h) fun c0 im0 ⟨hc', him', hL', hsp', hagr2⟩ =>
            ⟨hc', him', hL', hsp', imemAgreeOutside_trans hagr1 hagr2⟩
    have hall := h1.trans h2
    dsimp only [c2StepsEval, c2StepsTrace, c2StepsEndPc]
    rw [hst1]
    exact hall

/-! ## 4. CPS Evaluation Matching `combaSqr16` & Stage 1 Execution Theorem -/

private theorem c2StepEval_cps {s : C2Step} {r : SRegs} {im : Imem} {P : SRegs → Imem → Prop}
    (h : P (c2StepEval s (r, im)).1 (c2StepEval s (r, im)).2) :
    let (r', im') := c2StepEval s (r, im); P r' im' := h

private theorem c2StepsEval_cons_cps {s : C2Step} {rest : List C2Step} {r : SRegs} {im : Imem}
    {P : SRegs → Imem → Prop}
    (h : let (r1, im1) := c2StepEval s (r, im); let (r2, im2) := c2StepsEval rest (r1,
      im1); P r2 im2) :
    let (r', im') := c2StepsEval (s :: rest) (r, im); P r' im' := h

/-- CPS evaluation of the 42-step Core 2 Comba program equals `combaSqr16 x`! -/
private theorem c2CombaProgs_eval_eq (x : Fe8) (rI : SRegs) (im0 : Imem)
    {r1 r2 r3 : SRegs} {im1 im2 im3 : Imem}
    (hE1 : c2StepsEval c2CombaProg1 (rI, im0) = (r1, im1))
    (hE2 : c2StepsEval c2CombaProg2 (r1, im1) = (r2, im2))
    (hE3 : c2StepsEval c2CombaProg3 (r2, im2) = (r3, im3))
    (sp1 : BitVec 32) (ra0 outPtr : BitVec 32)
    (hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000)
    (hsp : rI.sp = sp1)
    (ha1 : rI.a1 = x.l0) (ha2 : rI.a2 = x.l1) (hs0 : rI.s0 = x.l2) (hs1 : rI.s1 = x.l3)
    (hgp : rI.gp = x.l4) (htp : rI.tp = x.l5) (hx26 : rI.x26 = x.l6) (hx27 : rI.x27 = x.l7)
    (ht0 : rI.t0 = x.l0 * x.l1) (ht1 : rI.t1 = rvMulhu x.l0 x.l1) (ht2 : rI.t2 = 0#32)
    (hra : rI.ra = rvMulhu x.l0 x.l0)
    (hw0 : im0.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) = x.l0 * x.l0)
    (hRaS : im0.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra0)
    (hA0S : im0.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr) :
    let T := combaSqr16 x
    r3.sp = sp1 ∧
    r3.a1 = T.hi.l0 ∧ r3.a2 = T.hi.l1 ∧ r3.s0 = T.hi.l2 ∧ r3.s1 = T.hi.l3 ∧
    r3.gp = T.hi.l4 ∧ r3.tp = T.hi.l5 ∧ r3.x26 = T.hi.l6 ∧ r3.x27 = T.hi.l7 ∧
    imemReadFe8 im3 sp1 = T.lo ∧
    im3.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra0 ∧
    im3.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr := by
  have hspAl := hspOk.1.2.2
  have hspFit := hspOk.2
  have hIdx : ∀ k : Nat, k < 12 →
      (sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + k) := by
    intro k hk
    rw [sgFg_idx_eq hspAl (by omega), bv32_add_const_toNat (by omega)]
    congr 1; omega
  have hDiv : ∀ k : Nat,
    k < 12 → (sp1 + BitVec.ofNat 32 (4 * k)).toNat / 4 = sp1.toNat / 4 + k := by
    intro k hk; rw [bv32_add_const_toNat (by omega)]; omega
  have hRw : ∀ (im : Imem) (k j : Nat) (v : BitVec 32), k < 12 → j < 12 →
      (im.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + k)) v).readWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + j)) =
      if k = j then v else im.readWord (BitVec.ofNat 10 (sp1.toNat / 4 + j)) := by
    intro im k j v hk hj
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]; exact WordMem.readWord_writeWord_same _ _ _
    · simp only [hkj, ↓reduceIte]
      have hne : BitVec.ofNat 10 (sp1.toNat / 4 + k) ≠ BitVec.ofNat 10 (sp1.toNat / 4 + j) := by
        intro heq; have h1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + k < 2 ^ 10),
          Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + j < 2 ^ 10)] at h1
        omega
      exact imemReadWord_writeWord_ne _ hne _
  -- Step through combaSqr16 using opaque bindings for every sqcAcc / sqcFinOdd / sqcFinEven!
  obtain ⟨w1, a0_1, h1⟩ : ∃ w a,
    sqcFinOdd (x.l0 * x.l1) (rvMulhu x.l0 x.l0) 0#32 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_2, t1_2, t2_2, h2a⟩ : ∃ a b c,
    sqcAcc (rvMulhu x.l0 x.l1) 0#32 0#32 (x.l0 * x.l2) (rvMulhu x.l0 x.l2) = (a, b, c) := ⟨_, _, _,
      rfl⟩
  obtain ⟨w2, a0_2, a5_2, h2⟩ : ∃ w a b,
    sqcFinEven t0_2 a0_1 (x.l1 * x.l1) (rvMulhu x.l1 x.l1) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_3a, t1_3a, t2_3a, h3a⟩ : ∃ a b c,
    sqcAcc t1_2 0#32 0#32 (x.l0 * x.l3) (rvMulhu x.l0 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_3, t1_3, t2_3, h3b⟩ : ∃ a b c,
    sqcAcc t0_3a t1_3a 0#32 (x.l1 * x.l2) (rvMulhu x.l1 x.l2) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w3, a0_3, h3⟩ : ∃ w a, sqcFinOdd t0_3 a0_2 a5_2 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_4a, t1_4a, t2_4a, h4a⟩ : ∃ a b c,
    sqcAcc t1_3 t2_3 0#32 (x.l0 * x.l4) (rvMulhu x.l0 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_4, t1_4, t2_4, h4b⟩ : ∃ a b c,
    sqcAcc t0_4a t1_4a t2_4a (x.l1 * x.l3) (rvMulhu x.l1 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w4, a0_4, a5_4, h4⟩ : ∃ w a b,
    sqcFinEven t0_4 a0_3 (x.l2 * x.l2) (rvMulhu x.l2 x.l2) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5a, t1_5a, t2_5a, h5a⟩ : ∃ a b c,
    sqcAcc t1_4 t2_4 0#32 (x.l0 * x.l5) (rvMulhu x.l0 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5b, t1_5b, c5b, h5b⟩ : ∃ a b c,
    sqcAcc t0_5a t1_5a 0#32 (x.l1 * x.l4) (rvMulhu x.l1 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  have h5b' : sqcAcc t0_5a t1_5a t2_5a (x.l1 * x.l4) (rvMulhu x.l1 x.l4) = (t0_5b, t1_5b,
    t2_5a + c5b) := by
    unfold sqcAcc at h5b ⊢; simp only [Prod.mk.injEq, BitVec.zero_add] at h5b ⊢
    exact ⟨h5b.1, h5b.2.1, by rw [h5b.2.2]⟩
  obtain ⟨t0_5, t1_5, t2_5, h5c⟩ : ∃ a b c,
    sqcAcc t0_5b t1_5b (t2_5a + c5b) (x.l2 * x.l3) (rvMulhu x.l2 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w5, a0_5, h5⟩ : ∃ w a, sqcFinOdd t0_5 a0_4 a5_4 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_6a, t1_6a, t2_6a, h6a⟩ : ∃ a b c,
    sqcAcc t1_5 t2_5 0#32 (x.l0 * x.l6) (rvMulhu x.l0 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_6b, t1_6b, c6b, h6b⟩ : ∃ a b c,
    sqcAcc t0_6a t1_6a 0#32 (x.l1 * x.l5) (rvMulhu x.l1 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  have h6b' : sqcAcc t0_6a t1_6a t2_6a (x.l1 * x.l5) (rvMulhu x.l1 x.l5) = (t0_6b, t1_6b,
    t2_6a + c6b) := by
    unfold sqcAcc at h6b ⊢; simp only [Prod.mk.injEq, BitVec.zero_add] at h6b ⊢
    exact ⟨h6b.1, h6b.2.1, by rw [h6b.2.2]⟩
  obtain ⟨t0_6, t1_6, t2_6, h6c⟩ : ∃ a b c,
    sqcAcc t0_6b t1_6b (t2_6a + c6b) (x.l2 * x.l4) (rvMulhu x.l2 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w6, a0_6, a5_6, h6⟩ : ∃ w a b,
    sqcFinEven t0_6 a0_5 (x.l3 * x.l3) (rvMulhu x.l3 x.l3) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7a, t1_7a, t2_7a, h7a⟩ : ∃ a b c,
    sqcAcc t1_6 t2_6 0#32 (x.l0 * x.l7) (rvMulhu x.l0 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7b, t1_7b, c7b, h7b⟩ : ∃ a b c,
    sqcAcc t0_7a t1_7a 0#32 (x.l1 * x.l6) (rvMulhu x.l1 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  have h7b' : sqcAcc t0_7a t1_7a t2_7a (x.l1 * x.l6) (rvMulhu x.l1 x.l6) = (t0_7b, t1_7b,
    t2_7a + c7b) := by
    unfold sqcAcc at h7b ⊢; simp only [Prod.mk.injEq, BitVec.zero_add] at h7b ⊢
    exact ⟨h7b.1, h7b.2.1, by rw [h7b.2.2]⟩
  obtain ⟨t0_7c, t1_7c, c7c, h7c⟩ : ∃ a b c,
    sqcAcc t0_7b t1_7b 0#32 (x.l2 * x.l5) (rvMulhu x.l2 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  have h7c' : sqcAcc t0_7b t1_7b (t2_7a + c7b) (x.l2 * x.l5) (rvMulhu x.l2 x.l5) = (t0_7c, t1_7c,
    (t2_7a + c7b) + c7c) := by
    unfold sqcAcc at h7c ⊢; simp only [Prod.mk.injEq, BitVec.zero_add] at h7c ⊢
    exact ⟨h7c.1, h7c.2.1, by rw [h7c.2.2]⟩
  obtain ⟨t0_7, t1_7, t2_7, h7d⟩ : ∃ a b c,
    sqcAcc t0_7c t1_7c ((t2_7a + c7b) + c7c) (x.l3 * x.l4) (rvMulhu x.l3 x.l4) = (a, b, c) := ⟨_, _,
      _, rfl⟩
  obtain ⟨w7, a0_7, h7⟩ : ∃ w a, sqcFinOdd t0_7 a0_6 a5_6 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_8a, t1_8a, t2_8a, h8a⟩ : ∃ a b c,
    sqcAcc t1_7 t2_7 0#32 (x.l1 * x.l7) (rvMulhu x.l1 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_8b, t1_8b, c8b, h8b⟩ : ∃ a b c,
    sqcAcc t0_8a t1_8a 0#32 (x.l2 * x.l6) (rvMulhu x.l2 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  have h8b' : sqcAcc t0_8a t1_8a t2_8a (x.l2 * x.l6) (rvMulhu x.l2 x.l6) = (t0_8b, t1_8b,
    t2_8a + c8b) := by
    unfold sqcAcc at h8b ⊢; simp only [Prod.mk.injEq, BitVec.zero_add] at h8b ⊢
    exact ⟨h8b.1, h8b.2.1, by rw [h8b.2.2]⟩
  obtain ⟨t0_8, t1_8, t2_8, h8c⟩ : ∃ a b c,
    sqcAcc t0_8b t1_8b (t2_8a + c8b) (x.l3 * x.l5) (rvMulhu x.l3 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w8, a0_8, a5_8, h8⟩ : ∃ w a b,
    sqcFinEven t0_8 a0_7 (x.l4 * x.l4) (rvMulhu x.l4 x.l4) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9a, t1_9a, t2_9a, h9a⟩ : ∃ a b c,
    sqcAcc t1_8 t2_8 0#32 (x.l2 * x.l7) (rvMulhu x.l2 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9b, t1_9b, c9b, h9b⟩ : ∃ a b c,
    sqcAcc t0_9a t1_9a 0#32 (x.l3 * x.l6) (rvMulhu x.l3 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  have h9b' : sqcAcc t0_9a t1_9a t2_9a (x.l3 * x.l6) (rvMulhu x.l3 x.l6) = (t0_9b, t1_9b,
    t2_9a + c9b) := by
    unfold sqcAcc at h9b ⊢; simp only [Prod.mk.injEq, BitVec.zero_add] at h9b ⊢
    exact ⟨h9b.1, h9b.2.1, by rw [h9b.2.2]⟩
  obtain ⟨t0_9, t1_9, t2_9, h9c⟩ : ∃ a b c,
    sqcAcc t0_9b t1_9b (t2_9a + c9b) (x.l4 * x.l5) (rvMulhu x.l4 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w9, a0_9, h9⟩ : ∃ w a, sqcFinOdd t0_9 a0_8 a5_8 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_10a, t1_10a, t2_10a, h10a⟩ : ∃ a b c,
    sqcAcc t1_9 t2_9 0#32 (x.l3 * x.l7) (rvMulhu x.l3 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_10, t1_10, t2_10, h10b⟩ : ∃ a b c,
    sqcAcc t0_10a t1_10a t2_10a (x.l4 * x.l6) (rvMulhu x.l4 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w10, a0_10, a5_10, h10⟩ : ∃ w a b,
    sqcFinEven t0_10 a0_9 (x.l5 * x.l5) (rvMulhu x.l5 x.l5) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_11a, t1_11a, t2_11a, h11a⟩ : ∃ a b c,
    sqcAcc t1_10 t2_10 0#32 (x.l4 * x.l7) (rvMulhu x.l4 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_11, t1_11, t2_11, h11b⟩ : ∃ a b c,
    sqcAcc t0_11a t1_11a t2_11a (x.l5 * x.l6) (rvMulhu x.l5 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w11, a0_11, h11⟩ : ∃ w a, sqcFinOdd t0_11 a0_10 a5_10 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_12, t1_12, t2_12, h12a⟩ : ∃ a b c,
    sqcAcc t1_11 t2_11 0#32 (x.l5 * x.l7) (rvMulhu x.l5 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w12, a0_12, a5_12, h12⟩ : ∃ w a b,
    sqcFinEven t0_12 a0_11 (x.l6 * x.l6) (rvMulhu x.l6 x.l6) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_13, t1_13, t2_13, h13a⟩ : ∃ a b c,
    sqcAcc t1_12 0#32 0#32 (x.l6 * x.l7) (rvMulhu x.l6 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w13, a0_13, h13⟩ : ∃ w a, sqcFinOdd t0_13 a0_12 a5_12 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨w14, a0_14, a5_14, h14⟩ : ∃ w a b,
    sqcFinEven t1_13 a0_13 (x.l7 * x.l7) (rvMulhu x.l7 x.l7) = (w, a, b) := ⟨_, _, _, rfl⟩
  have hT : combaSqr16 x =
      { lo := { l0 := x.l0 * x.l0, l1 := w1, l2 := w2, l3 := w3, l4 := w4, l5 := w5, l6 := w6,
                l7 := w7 },
        hi := { l0 := w8, l1 := w9, l2 := w10, l3 := w11, l4 := w12, l5 := w13, l6 := w14,
                l7 := a0_14 + a5_14 } } := by
    unfold combaSqr16
    rw [h1, sqcB2_mk, h2a, sqcB3_mk, h2, sqcB3_mk, h3a, sqcB3_mk, h3b, sqcB3_mk, h3, sqcB2_mk,
      h4a, sqcB3_mk, h4b, sqcB3_mk, h4, sqcB3_mk, h5a, sqcB3_mk, h5b', sqcB3_mk, h5c, sqcB3_mk,
      h5, sqcB2_mk, h6a, sqcB3_mk, h6b', sqcB3_mk, h6c, sqcB3_mk, h6, sqcB3_mk,
      h7a, sqcB3_mk, h7b', sqcB3_mk, h7c', sqcB3_mk, h7d, sqcB3_mk, h7, sqcB2_mk,
      h8a, sqcB3_mk, h8b', sqcB3_mk, h8c, sqcB3_mk, h8, sqcB3_mk,
      h9a, sqcB3_mk, h9b', sqcB3_mk, h9c, sqcB3_mk, h9, sqcB2_mk,
      h10a, sqcB3_mk, h10b, sqcB3_mk, h10, sqcB3_mk,
      h11a, sqcB3_mk, h11b, sqcB3_mk, h11, sqcB2_mk,
      h12a, sqcB3_mk, h12, sqcB3_mk, h13a, sqcB3_mk, h13, sqcB2_mk, h14, sqcB3_mk]
  dsimp only
  rw [hT]
  -- Evaluate c2CombaProg1, c2CombaProg2, c2CombaProg3 symbolically step-by-step!
  have hP1 : ∀ (r : SRegs) (im : Imem),
      r.sp = sp1 → r.a1 = x.l0 → r.a2 = x.l1 → r.s0 = x.l2 → r.s1 = x.l3 →
      r.gp = x.l4 → r.tp = x.l5 → r.x26 = x.l6 → r.x27 = x.l7 →
      r.t0 = x.l0 * x.l1 → r.t1 = rvMulhu x.l0 x.l1 → r.t2 = 0#32 → r.ra = rvMulhu x.l0 x.l0 →
      let (r', im') := c2StepsEval c2CombaProg1 (r, im)
      r'.sp = sp1 ∧ r'.a1 = x.l0 ∧ r'.a2 = x.l1 ∧ r'.s0 = x.l2 ∧ r'.s1 = x.l3 ∧
      r'.gp = x.l4 ∧ r'.tp = x.l5 ∧ r'.x26 = x.l6 ∧ r'.x27 = x.l7 ∧
      r'.t2 = t1_5 ∧ r'.t0 = t2_5 ∧ r'.ra = a0_5 ∧
      im' = ((((im.writeWord ((sp1 + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10) w1).writeWord
        ((sp1 + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10) w2).writeWord
        ((sp1 + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10) w3).writeWord
        ((sp1 + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10) w4).writeWord
        ((sp1 + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10) w5 := by
    intro r im hspR ha1R ha2R hs0R hs1R hgpR htpR hx26R hx27R ht0R ht1R ht2R hraR
    unfold c2CombaProg1
    dsimp only [c2StepsEval, c2StepEval, AccRot.lo, AccRot.mid, AccRot.hi, LimbReg.toReg,
      SRegs.get, SRegs.set]
    simp only [hspR, ha1R, ha2R, hs0R, hs1R, hgpR, htpR, hx26R, hx27R, ht0R, ht1R, ht2R, hraR,
      h1, h2a, h2, h3a, h3b, h3, h4a, h4b, h4, h5a, h5b, h5c, h5, and_self]
  have hP2 : ∀ (r : SRegs) (im : Imem),
      r.sp = sp1 → r.a1 = x.l0 → r.a2 = x.l1 → r.s0 = x.l2 → r.s1 = x.l3 →
      r.gp = x.l4 → r.tp = x.l5 → r.x26 = x.l6 → r.x27 = x.l7 →
      r.t2 = t1_5 → r.t0 = t2_5 → r.ra = a0_5 →
      let (r', im') := c2StepsEval c2CombaProg2 (r, im)
      r'.sp = sp1 ∧ r'.a1 = w8 ∧ r'.a2 = x.l1 ∧ r'.s0 = x.l2 ∧ r'.s1 = x.l3 ∧
      r'.gp = x.l4 ∧ r'.tp = x.l5 ∧ r'.x26 = x.l6 ∧ r'.x27 = x.l7 ∧
      r'.t2 = t1_8 ∧ r'.t0 = t2_8 ∧ r'.ra = a0_8 ∧ r'.a0 = a5_8 ∧
      im' = (im.writeWord ((sp1 + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10) w6).writeWord
        ((sp1 + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10) w7 := by
    intro r im hspR ha1R ha2R hs0R hs1R hgpR htpR hx26R hx27R ht2R ht0R hraR
    unfold c2CombaProg2
    dsimp only [c2StepsEval, c2StepEval, AccRot.lo, AccRot.mid, AccRot.hi, LimbReg.toReg,
      SRegs.get, SRegs.set]
    simp only [hspR, ha1R, ha2R, hs0R, hs1R, hgpR, htpR, hx26R, hx27R, ht2R, ht0R, hraR,
      h6a, h6b, h6c, h6, h7a, h7b, h7c, h7d, h7, h8a, h8b, h8c, h8, and_self]
  have hP3 : ∀ (r : SRegs) (im : Imem),
      r.sp = sp1 → r.a1 = w8 → r.a2 = x.l1 → r.s0 = x.l2 → r.s1 = x.l3 →
      r.gp = x.l4 → r.tp = x.l5 → r.x26 = x.l6 → r.x27 = x.l7 →
      r.t2 = t1_8 → r.t0 = t2_8 → r.ra = a0_8 → r.a0 = a5_8 →
      let (r', im') := c2StepsEval c2CombaProg3 (r, im)
      r'.sp = sp1 ∧
      r'.a1 = w8 ∧ r'.a2 = w9 ∧ r'.s0 = w10 ∧ r'.s1 = w11 ∧
      r'.gp = w12 ∧ r'.tp = w13 ∧ r'.x26 = w14 ∧ r'.x27 = a0_14 + a5_14 ∧
      im' = im := by
    intro r im hspR ha1R ha2R hs0R hs1R hgpR htpR hx26R hx27R ht2R ht0R hraR ha0R
    unfold c2CombaProg3
    dsimp only [c2StepsEval, c2StepEval, AccRot.lo, AccRot.mid, AccRot.hi, LimbReg.toReg,
      SRegs.get, SRegs.set]
    simp only [hspR, ha1R, hs0R, hs1R, hgpR, htpR, hx26R, hx27R, ht2R, ht0R, hraR, ha0R,
      h9a, h9b, h9c, h9, h10a, h10b, h10, h11a, h11b, h11, h12a, h12, h13a, h13, h14, and_self]
  have e1 := hP1 rI im0 hsp ha1 ha2 hs0 hs1 hgp htp hx26 hx27 ht0 ht1 ht2 hra
  rw [hE1] at e1; dsimp only at e1
  rcases e1 with ⟨e1sp, e1a1, e1a2, e1s0, e1s1, e1gp, e1tp, e1x26, e1x27, e1t2, e1t0, e1ra, e1im⟩
  have e2 := hP2 r1 im1 e1sp e1a1 e1a2 e1s0 e1s1 e1gp e1tp e1x26 e1x27 e1t2 e1t0 e1ra
  rw [hE2] at e2; dsimp only at e2
  rcases e2 with ⟨e2sp, e2a1, e2a2, e2s0, e2s1, e2gp, e2tp, e2x26, e2x27, e2t2, e2t0, e2ra, e2a0,
    e2im⟩
  have e3 := hP3 r2 im2 e2sp e2a1 e2a2 e2s0 e2s1 e2gp e2tp e2x26 e2x27 e2t2 e2t0 e2ra e2a0
  rw [hE3] at e3; dsimp only at e3
  rcases e3 with ⟨e3sp, e3a1, e3a2, e3s0, e3s1, e3gp, e3tp, e3x26, e3x27, e3im⟩
  have hImEq : im3 =
      ((((((im0.writeWord (BitVec.ofNat 10 (sp1.toNat / 4 + 1)) w1).writeWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + 2)) w2).writeWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + 3)) w3).writeWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + 4)) w4).writeWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + 5)) w5).writeWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + 6)) w6).writeWord
        (BitVec.ofNat 10 (sp1.toNat / 4 + 7)) w7 := by
    rw [e3im, e2im, e1im, hIdx 1 (by decide), hIdx 2 (by decide), hIdx 3 (by decide),
      hIdx 4 (by decide), hIdx 5 (by decide), hIdx 6 (by decide), hIdx 7 (by decide)]
  refine ⟨e3sp, e3a1, e3a2, e3s0, e3s1, e3gp, e3tp, e3x26, e3x27, ?_, ?_, ?_⟩
  · unfold imemReadFe8
    rw [hImEq, hDiv 1 (by decide), hDiv 2 (by decide), hDiv 3 (by decide), hDiv 4 (by decide),
      hDiv 5 (by decide), hDiv 6 (by decide), hDiv 7 (by decide)]
    have h0' : sp1.toNat / 4 = sp1.toNat / 4 + 0 := (Nat.add_zero _).symm
    rw [h0', hRw _ 7 0 _ (by decide) (by decide), hRw _ 6 0 _ (by decide) (by decide),
      hRw _ 5 0 _ (by decide) (by decide), hRw _ 4 0 _ (by decide) (by decide),
      hRw _ 3 0 _ (by decide) (by decide), hRw _ 2 0 _ (by decide) (by decide),
      hRw _ 1 0 _ (by decide) (by decide), ← h0', hw0,
      hRw _ 7 1 _ (by decide) (by decide), hRw _ 6 1 _ (by decide) (by decide),
      hRw _ 5 1 _ (by decide) (by decide), hRw _ 4 1 _ (by decide) (by decide),
      hRw _ 3 1 _ (by decide) (by decide), hRw _ 2 1 _ (by decide) (by decide),
      hRw _ 1 1 _ (by decide) (by decide),
      hRw _ 7 2 _ (by decide) (by decide), hRw _ 6 2 _ (by decide) (by decide),
      hRw _ 5 2 _ (by decide) (by decide), hRw _ 4 2 _ (by decide) (by decide),
      hRw _ 3 2 _ (by decide) (by decide), hRw _ 2 2 _ (by decide) (by decide),
      hRw _ 7 3 _ (by decide) (by decide), hRw _ 6 3 _ (by decide) (by decide),
      hRw _ 5 3 _ (by decide) (by decide), hRw _ 4 3 _ (by decide) (by decide),
      hRw _ 3 3 _ (by decide) (by decide),
      hRw _ 7 4 _ (by decide) (by decide), hRw _ 6 4 _ (by decide) (by decide),
      hRw _ 5 4 _ (by decide) (by decide), hRw _ 4 4 _ (by decide) (by decide),
      hRw _ 7 5 _ (by decide) (by decide), hRw _ 6 5 _ (by decide) (by decide),
      hRw _ 5 5 _ (by decide) (by decide),
      hRw _ 7 6 _ (by decide) (by decide), hRw _ 6 6 _ (by decide) (by decide),
      hRw _ 7 7 _ (by decide) (by decide)]
    simp only [↓reduceIte, show ¬(7 = 0) by decide, show ¬(6 = 0) by decide,
      show ¬(5 = 0) by decide, show ¬(4 = 0) by decide, show ¬(3 = 0) by decide,
      show ¬(2 = 0) by decide, show ¬(1 = 0) by decide, show ¬(7 = 1) by decide,
      show ¬(6 = 1) by decide, show ¬(5 = 1) by decide, show ¬(4 = 1) by decide,
      show ¬(3 = 1) by decide, show ¬(2 = 1) by decide, show ¬(7 = 2) by decide,
      show ¬(6 = 2) by decide, show ¬(5 = 2) by decide, show ¬(4 = 2) by decide,
      show ¬(3 = 2) by decide, show ¬(7 = 3) by decide, show ¬(6 = 3) by decide,
      show ¬(5 = 3) by decide, show ¬(4 = 3) by decide, show ¬(7 = 4) by decide,
      show ¬(6 = 4) by decide, show ¬(5 = 4) by decide, show ¬(7 = 5) by decide,
      show ¬(6 = 5) by decide, show ¬(7 = 6) by decide]
  · rw [hImEq, hDiv 8 (by decide),
      hRw _ 7 8 _ (by decide) (by decide), hRw _ 6 8 _ (by decide) (by decide),
      hRw _ 5 8 _ (by decide) (by decide), hRw _ 4 8 _ (by decide) (by decide),
      hRw _ 3 8 _ (by decide) (by decide), hRw _ 2 8 _ (by decide) (by decide),
      hRw _ 1 8 _ (by decide) (by decide), ← hDiv 8 (by decide)]
    simp only [show ¬(7 = 8) by decide, show ¬(6 = 8) by decide, show ¬(5 = 8) by decide,
      show ¬(4 = 8) by decide, show ¬(3 = 8) by decide, show ¬(2 = 8) by decide,
      show ¬(1 = 8) by decide, ↓reduceIte, hRaS]
  · rw [hImEq, hDiv 9 (by decide),
      hRw _ 7 9 _ (by decide) (by decide), hRw _ 6 9 _ (by decide) (by decide),
      hRw _ 5 9 _ (by decide) (by decide), hRw _ 4 9 _ (by decide) (by decide),
      hRw _ 3 9 _ (by decide) (by decide), hRw _ 2 9 _ (by decide) (by decide),
      hRw _ 1 9 _ (by decide) (by decide), ← hDiv 9 (by decide)]
    simp only [show ¬(7 = 9) by decide, show ¬(6 = 9) by decide, show ¬(5 = 9) by decide,
      show ¬(4 = 9) by decide, show ¬(3 = 9) by decide, show ¬(2 = 9) by decide,
      show ¬(1 = 9) by decide, ↓reduceIte, hA0S]

/-- Trace of Stage 1 (`0x038c .. 0x07ac`) of Core 2 `fe_sqr`. -/
def c2SqrCombaTrace (sp0 inPtr : BitVec 32) : List CoreStepSpec :=
  let sp1 := sp0 - 48#32
  [(0x038c#32, some (false, inPtr + 4#32, 4), .pure),
   (0x038e#32, some (false, inPtr + 8#32, 4), .pure),
   (0x0390#32, some (false, inPtr + 12#32, 4), .pure),
   (0x0392#32, some (false, inPtr + 20#32, 4), .pure),
   (0x0394#32, some (false, inPtr + 16#32, 4), .pure),
   (0x0398#32, some (false, inPtr + 24#32, 4), .pure),
   (0x039c#32, some (false, inPtr + 28#32, 4), .pure),
   (0x03a0#32, none, .pure),
   (0x03a2#32, some (false, inPtr, 4), .pure),
   (0x03a4#32, none, .pure),
   (0x03a6#32, some (true, sp1 + 32#32, 4), .pure),
   (0x03a8#32, some (true, sp1 + 36#32, 4), .pure),
   (0x03aa#32, none, .pure), (0x03ac#32, none, .pure), (0x03b0#32, none, .pure),
   (0x03b4#32, some (true, sp1, 4), .pure),
   (0x03b8#32, none, .pure), (0x03bc#32, none, .pure)] ++
  c2StepsTrace 0x03c0 sp1 c2CombaProg1 ++
  c2StepsTrace 0x04f4 sp1 c2CombaProg2 ++
  c2StepsTrace 0x063c sp1 c2CombaProg3

private theorem c2_comba1_end : c2StepsEndPc 0x03c0 c2CombaProg1 = 0x04f4 := rfl
private theorem c2_comba2_end : c2StepsEndPc 0x04f4 c2CombaProg2 = 0x063c := rfl
private theorem c2_comba3_end : c2StepsEndPc 0x063c c2CombaProg3 = 0x07ac := rfl
private theorem c2_comba1_mok : c2StepsMemOk c2CombaProg1 := by
  simp only [c2CombaProg1, c2StepsMemOk, c2StepMemOk]; decide
private theorem c2_comba2_mok : c2StepsMemOk c2CombaProg2 := by
  simp only [c2CombaProg2, c2StepsMemOk, c2StepMemOk]; decide
private theorem c2_comba3_mok : c2StepsMemOk c2CombaProg3 := by
  simp only [c2CombaProg3, c2StepsMemOk, c2StepMemOk, and_self]

/-- Certified prologue (`0x038c -> 0x03c0`) of Core 2 `fe_sqr`. -/
private theorem feSqrC2_pro_exec {c₀ : BioCoreState} {im₀ : Imem}
    {sp0 sp1 outPtr inPtr ra : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x038c#32) (hsp1Eq : sp1 = sp0 - 48#32)
    (hspReg : c₀.regs.get .sp = sp0) (ha0 : c₀.regs.get .a0 = outPtr)
    (ha1 : c₀.regs.get .a1 = inPtr) (hra : c₀.regs.get .ra = ra)
    (hspGe : 48 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 2 sp1)
    (hinLoc : isLocalWordAddr inPtr ∧ inPtr.toNat + 32 ≤ 0x1000) :
    let x := imemReadFe8 im₀ inPtr
    CoreObsIoExec 2
      ([(0x038c#32, some (false, inPtr + 4#32, 4), .pure),
        (0x038e#32, some (false, inPtr + 8#32, 4), .pure),
        (0x0390#32, some (false, inPtr + 12#32, 4), .pure),
        (0x0392#32, some (false, inPtr + 20#32, 4), .pure),
        (0x0394#32, some (false, inPtr + 16#32, 4), .pure),
        (0x0398#32, some (false, inPtr + 24#32, 4), .pure),
        (0x039c#32, some (false, inPtr + 28#32, 4), .pure),
        (0x03a0#32, none, .pure),
        (0x03a2#32, some (false, inPtr, 4), .pure)] ++
       [(0x03a4#32, none, .pure),
        (0x03a6#32, some (true, sp1 + 32#32, 4), .pure),
        (0x03a8#32, some (true, sp1 + 36#32, 4), .pure),
        (0x03aa#32, none, .pure), (0x03ac#32, none, .pure), (0x03b0#32, none, .pure),
        (0x03b4#32, some (true, sp1, 4), .pure),
        (0x03b8#32, none, .pure), (0x03bc#32, none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ∃ rP : SRegs, c' = rP.toCore (BitVec.ofNat 32 0x03c0) ∧ coreImemLoaded 2 im' ∧
          rP.sp = sp1 ∧
          rP.a1 = x.l0 ∧ rP.a2 = x.l1 ∧ rP.s0 = x.l2 ∧ rP.s1 = x.l3 ∧
          rP.gp = x.l4 ∧ rP.tp = x.l5 ∧ rP.x26 = x.l6 ∧ rP.x27 = x.l7 ∧
          rP.t0 = x.l0 * x.l1 ∧ rP.t1 = rvMulhu x.l0 x.l1 ∧ rP.t2 = 0#32 ∧
          rP.ra = rvMulhu x.l0 x.l0 ∧
          im'.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) = x.l0 * x.l0 ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr ∧
          imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 12)) := by
  dsimp only
  have hcPro := c2_sqrPro_cert
  unfold checkC2SqrPro at hcPro
  simp only [Bool.and_eq_true, beq_iff_eq] at hcPro
  have hsp1ToNat : sp1.toNat = sp0.toNat - 48 := by
    rw [hsp1Eq, BitVec.toNat_sub]
    have : (48#32 : BitVec 32).toNat = 48 := rfl
    omega
  have hsp1Fit : sp1.toNat + 48 ≤ 0x1000 := by omega
  have hspSub : sp0 + (-48 : Int64).toBitVec.setWidth 32 = sp1 := by
    rw [hsp1Eq, show (-48 : Int64).toBitVec.setWidth 32 = -48#32 from rfl, ← BitVec.sub_eq_add_neg]
  let x := imemReadFe8 im₀ inPtr
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 0x038c) = c₀ := by
    rw [← hpc]; exact SRegs.toCore_ofCore hnt hnp
  have hinAl := hinLoc.1.2
  have hinFit := hinLoc.2
  have hInIdx : ∀ k : Nat, k < 8 →
      (inPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 ((inPtr + BitVec.ofNat 32 (4 * k)).toNat / 4) := fun k hk =>
    sgFg_idx_eq hinAl (by omega)
  have hInIdx0 : inPtr.extractLsb' 2 10 = BitVec.ofNat 10 (inPtr.toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using hInIdx 0 (by decide)
  let rP1 := { r₀ with
    a1 := x.l0, a2 := x.l1, s0 := x.l2, s1 := x.l3,
    gp := x.l4, tp := x.l5, x26 := x.l6, x27 := x.l7, a3 := x.l5 }
  have hp1 : SLBlock4PreS 2 (sqcProBlock1 0x038c) r₀ im₀ [] ∧
      evalSLBlock4S (sqcProBlock1 0x038c) r₀ im₀ [] = (rP1, im₀, [],
        [(0x038c#32, some (false, inPtr + 4#32, 4), .pure),
         (0x038e#32, some (false, inPtr + 8#32, 4), .pure),
         (0x0390#32, some (false, inPtr + 12#32, 4), .pure),
         (0x0392#32, some (false, inPtr + 20#32, 4), .pure),
         (0x0394#32, some (false, inPtr + 16#32, 4), .pure),
         (0x0398#32, some (false, inPtr + 24#32, 4), .pure),
         (0x039c#32, some (false, inPtr + 28#32, 4), .pure),
         (0x03a0#32, none, .pure),
         (0x03a2#32, some (false, inPtr, 4), .pure)]) := by
    have ha1' : r₀.a1 = inPtr := ha1
    refine ⟨?_, ?_⟩
    · dsimp only [sqcProBlock1, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4, SRegs.get,
        SRegs.set]
      simp only [ha1', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl, BitVec.add_zero]
      exact ⟨isLocalWordAddr_off hinLoc.1 (k := 1) (by omega),
        isLocalWordAddr_off hinLoc.1 (k := 2) (by omega),
        isLocalWordAddr_off hinLoc.1 (k := 3) (by omega),
        isLocalWordAddr_off hinLoc.1 (k := 5) (by omega),
        isLocalWordAddr_off hinLoc.1 (k := 4) (by omega),
        isLocalWordAddr_off hinLoc.1 (k := 6) (by omega),
        isLocalWordAddr_off hinLoc.1 (k := 7) (by omega), trivial, hinLoc.1, trivial⟩
    · dsimp only [sqcProBlock1, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, rP1]
      simp only [ha1', show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
        show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
        show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
        show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl, BitVec.add_zero, BitVec.zero_add,
        hInIdx0, hInIdx 1 (by decide), hInIdx 2 (by decide), hInIdx 3 (by decide),
        hInIdx 4 (by decide), hInIdx 5 (by decide), hInIdx 6 (by decide), hInIdx 7 (by decide)]
      rfl
  have hbPro1 := slBlock4S_exec hcPro.1 hload hp1.1 hp1.2
  have hePro1 : slBlockEndPc 0x038c (sqcProBlock1 0x038c) = 0x03a4 := rfl
  rw [hePro1] at hbPro1
  let imP := ((im₀.writeWord ((sp1 + 32#32).extractLsb' 2 10) ra).writeWord
    ((sp1 + 36#32).extractLsb' 2 10) outPtr).writeWord (sp1.extractLsb' 2 10) (x.l0 * x.l0)
  let rP2 := { rP1 with
    sp := sp1, t2 := 0#32, a3 := x.l0 * x.l0, ra := rvMulhu x.l0 x.l0,
    t0 := x.l0 * x.l1, t1 := rvMulhu x.l0 x.l1 }
  have hp2 : SLBlock4PreS 2 c2SqrProBlock2 rP1 im₀ [] ∧
      evalSLBlock4S c2SqrProBlock2 rP1 im₀ [] = (rP2, imP, [],
        [(0x03a4#32, none, .pure),
         (0x03a6#32, some (true, sp1 + 32#32, 4), .pure),
         (0x03a8#32, some (true, sp1 + 36#32, 4), .pure),
         (0x03aa#32, none, .pure), (0x03ac#32, none, .pure), (0x03b0#32, none, .pure),
         (0x03b4#32, some (true, sp1, 4), .pure),
         (0x03b8#32, none, .pure), (0x03bc#32, none, .pure)]) := by
    have hsp0' : rP1.sp = sp0 := hspReg
    have hra0' : rP1.ra = ra := hra
    have ha0' : rP1.a0 = outPtr := ha0
    refine ⟨?_, ?_⟩
    · dsimp only [c2SqrProBlock2, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set]
      simp only [hsp0', hspSub, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl, BitVec.add_zero]
      exact ⟨trivial, isCoreStackAddr_off hsp1 (k := 8) (by omega),
        isCoreStackAddr_off hsp1 (k := 9) (by omega), trivial, trivial, trivial, hsp1,
        trivial, trivial, trivial⟩
    · dsimp only [c2SqrProBlock2, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, rP2, imP]
      simp only [hsp0', hra0', ha0', hspSub, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
        show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl, BitVec.add_zero]
      rfl
  have hbPro2 := slBlock4S_exec hcPro.2 hload hp2.1 hp2.2
  have hePro2 : slBlockEndPc 0x03a4 c2SqrProBlock2 = 0x03c0 := rfl
  rw [hePro2] at hbPro2
  have hSpIdx : ∀ k : Nat, k < 12 →
      (sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4 + k) := by
    intro k hk; rw [sgFg_idx_eq hsp1.2.2 (by omega), bv32_add_const_toNat (by omega)]
    congr 1; have := hsp1.2.2; omega
  have hSpIdx0 : sp1.extractLsb' 2 10 = BitVec.ofNat 10 (sp1.toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] using hSpIdx 0 (by decide)
  have hSpDiv : ∀ k : Nat,
    k < 12 → (sp1 + BitVec.ofNat 32 (4 * k)).toNat / 4 = sp1.toNat / 4 + k := by
    intro k hk; rw [bv32_add_const_toNat (by omega)]; have := hsp1.2.2; omega
  have hAgrP : imemAgreeOutside im₀ imP (sp1.toNat / 4) (sp1.toNat / 4 + 12) := by
    dsimp only [imP]
    rw [hSpIdx0, hSpIdx 8 (by decide), hSpIdx 9 (by decide)]
    exact imemAgreeOutside_trans
      (imemAgreeOutside_trans
        (imemAgreeOutside_writeWord _ _ (by omega) (by omega) (by omega))
        (imemAgreeOutside_writeWord _ _ (by omega) (by omega) (by omega)))
      (imemAgreeOutside_writeWord _ _ (by omega) (by omega) (by omega))
  have hw0P : imP.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) = x.l0 * x.l0 := by
    dsimp only [imP]; rw [hSpIdx0]; exact WordMem.readWord_writeWord_same _ _ _
  have hNeIdx : ∀ a b : Nat, a < 12 → b < 12 → a ≠ b →
      BitVec.ofNat 10 (sp1.toNat / 4 + a) ≠ BitVec.ofNat 10 (sp1.toNat / 4 + b) := by
    intro a b ha hb hne heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + a < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : sp1.toNat / 4 + b < 2 ^ 10)] at h1
    omega
  have hRaP : imP.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra := by
    dsimp only [imP]
    rw [hSpDiv 8 (by decide), hSpIdx0, hSpIdx 8 (by decide), hSpIdx 9 (by decide)]
    rw [imemReadWord_writeWord_ne _
      (by simpa [Nat.add_zero] using hNeIdx 0 8 (by decide) (by decide) (by decide)),
      imemReadWord_writeWord_ne _ (hNeIdx 9 8 (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have hA0P : imP.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr := by
    dsimp only [imP]
    rw [hSpDiv 9 (by decide), hSpIdx0, hSpIdx 9 (by decide),
      imemReadWord_writeWord_ne _
        (by simpa [Nat.add_zero] using hNeIdx 0 9 (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  exact (hbPro1.1.trans hbPro2.1).conseq
    (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc0Eq.symm, him'⟩)
    fun c' im' ⟨hc', him'⟩ => by
      rw [him']
      exact ⟨rP2, hc', hbPro2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, hw0P, hRaP, hA0P, hAgrP⟩

/-- Certified execution of Stage 1 (`0x038c -> 0x07ac`) of Core 2 `fe_sqr`. -/
theorem feSqrC2_comba_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 outPtr inPtr ra : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x038c#32)
    (hspReg : c₀.regs.get .sp = sp0) (ha0 : c₀.regs.get .a0 = outPtr)
    (ha1 : c₀.regs.get .a1 = inPtr) (hra : c₀.regs.get .ra = ra)
    (hspGe : 48 ≤ sp0.toNat) (hspLe : sp0.toNat ≤ 0x1000)
    (hsp1 : isCoreStackAddr 2 (sp0 - 48#32))
    (hinLoc : isLocalWordAddr inPtr ∧ inPtr.toNat + 32 ≤ 0x1000) :
    let sp1 := sp0 - 48#32
    let T := combaSqr16 (imemReadFe8 im₀ inPtr)
    CoreObsIoExec 2 (c2SqrCombaTrace sp0 inPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        ∃ r' : SRegs, c' = r'.toCore (BitVec.ofNat 32 0x07ac) ∧ coreImemLoaded 2 im' ∧
          r'.sp = sp1 ∧
          r'.a1 = T.hi.l0 ∧ r'.a2 = T.hi.l1 ∧ r'.s0 = T.hi.l2 ∧ r'.s1 = T.hi.l3 ∧
          r'.gp = T.hi.l4 ∧ r'.tp = T.hi.l5 ∧ r'.x26 = T.hi.l6 ∧ r'.x27 = T.hi.l7 ∧
          imemReadFe8 im' sp1 = T.lo ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr ∧
          imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 12)) := by
  dsimp only
  obtain ⟨sp1, hsp1Eq⟩ : ∃ v, v = sp0 - 48#32 := ⟨_, rfl⟩
  rw [← hsp1Eq] at hsp1 ⊢
  have hsp1ToNat : sp1.toNat = sp0.toNat - 48 := by
    rw [hsp1Eq, BitVec.toNat_sub]
    have : (48#32 : BitVec 32).toNat = 48 := rfl
    omega
  have hspOk : isCoreStackAddr 2 sp1 ∧ sp1.toNat + 48 ≤ 0x1000 := ⟨hsp1, by omega⟩
  have hPro := feSqrC2_pro_exec hload hnt hnp hpc hsp1Eq hspReg ha0 ha1 hra hspGe hspLe hsp1 hinLoc
  dsimp only at hPro
  have hBody : CoreObsIoExec 2
      ((c2StepsTrace 0x03c0 sp1 c2CombaProg1 ++ c2StepsTrace 0x04f4 sp1 c2CombaProg2) ++
        c2StepsTrace 0x063c sp1 c2CombaProg3)
      (fun c' im' =>
        ∃ rP : SRegs, c' = rP.toCore (BitVec.ofNat 32 0x03c0) ∧ coreImemLoaded 2 im' ∧
          rP.sp = sp1 ∧
          rP.a1 = (imemReadFe8 im₀ inPtr).l0 ∧ rP.a2 = (imemReadFe8 im₀ inPtr).l1 ∧
          rP.s0 = (imemReadFe8 im₀ inPtr).l2 ∧ rP.s1 = (imemReadFe8 im₀ inPtr).l3 ∧
          rP.gp = (imemReadFe8 im₀ inPtr).l4 ∧ rP.tp = (imemReadFe8 im₀ inPtr).l5 ∧
          rP.x26 = (imemReadFe8 im₀ inPtr).l6 ∧ rP.x27 = (imemReadFe8 im₀ inPtr).l7 ∧
          rP.t0 = (imemReadFe8 im₀ inPtr).l0 * (imemReadFe8 im₀ inPtr).l1 ∧
          rP.t1 = rvMulhu (imemReadFe8 im₀ inPtr).l0 (imemReadFe8 im₀ inPtr).l1 ∧
          rP.t2 = 0#32 ∧ rP.ra = rvMulhu (imemReadFe8 im₀ inPtr).l0 (imemReadFe8 im₀ inPtr).l0 ∧
          im'.readWord (BitVec.ofNat 10 (sp1.toNat / 4)) =
            (imemReadFe8 im₀ inPtr).l0 * (imemReadFe8 im₀ inPtr).l0 ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr ∧
          imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 12))
      (fun c' im' =>
        let T := combaSqr16 (imemReadFe8 im₀ inPtr)
        ∃ r' : SRegs, c' = r'.toCore (BitVec.ofNat 32 0x07ac) ∧ coreImemLoaded 2 im' ∧
          r'.sp = sp1 ∧
          r'.a1 = T.hi.l0 ∧ r'.a2 = T.hi.l1 ∧ r'.s0 = T.hi.l2 ∧ r'.s1 = T.hi.l3 ∧
          r'.gp = T.hi.l4 ∧ r'.tp = T.hi.l5 ∧ r'.x26 = T.hi.l6 ∧ r'.x27 = T.hi.l7 ∧
          imemReadFe8 im' sp1 = T.lo ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 32#32).toNat / 4)) = ra ∧
          im'.readWord (BitVec.ofNat 10 ((sp1 + 36#32).toNat / 4)) = outPtr ∧
          imemAgreeOutside im₀ im' (sp1.toNat / 4) (sp1.toNat / 4 + 12)) :=
    coreObsIoExec_pointwise fun _ imP ⟨rP, hcP, hLP, hspP, ha1P, ha2P, hs0P, hs1P, hgpP, htpP,
        hx26P, hx27P, ht0P, ht1P, ht2P, hraP, hw0P, hRaP, hA0P, hAgrP⟩ => by
      obtain ⟨r1, im1, hE1⟩ : ∃ r1 im1,
        c2StepsEval c2CombaProg1 (rP, imP) = (r1, im1) := ⟨_, _, rfl⟩
      obtain ⟨r2, im2, hE2⟩ : ∃ r2 im2,
        c2StepsEval c2CombaProg2 (r1, im1) = (r2, im2) := ⟨_, _, rfl⟩
      obtain ⟨r3, im3, hE3⟩ : ∃ r3 im3,
        c2StepsEval c2CombaProg3 (r2, im2) = (r3, im3) := ⟨_, _, rfl⟩
      have hS1 :=
        c2Steps_exec hspOk c2CombaProg1 0x03c0 rP imP c2_comba1_cert c2_comba1_mok hLP hspP
      dsimp only at hS1; rw [hE1, c2_comba1_end] at hS1
      have hS2 : CoreObsIoExec 2 (c2StepsTrace 0x04f4 sp1 c2CombaProg2)
          (fun c0 im0 => c0 = r1.toCore (BitVec.ofNat 32 0x04f4) ∧ im0 = im1 ∧
            coreImemLoaded 2 im1 ∧ r1.sp = sp1 ∧
            imemAgreeOutside imP im1 (sp1.toNat / 4) (sp1.toNat / 4 + 8))
          (fun c0 im0 => c0 = r2.toCore (BitVec.ofNat 32 0x063c) ∧ im0 = im2 ∧
            coreImemLoaded 2 im2 ∧ r2.sp = sp1 ∧
            imemAgreeOutside imP im2 (sp1.toNat / 4) (sp1.toNat / 4 + 8)) :=
        coreObsIoExec_pointwise fun _ _ ⟨hc1, him1, hL1, hsp1', hagr1⟩ => by
          rw [hc1, him1]
          have h := c2Steps_exec hspOk c2CombaProg2 0x04f4 r1 im1 c2_comba2_cert c2_comba2_mok hL1
            hsp1'
          dsimp only at h; rw [hE2, c2_comba2_end] at h
          exact h.conseq (fun _ _ h => h) fun _ _ ⟨hc', him', hL', hsp', hagr2⟩ =>
            ⟨hc', him', hL', hsp', imemAgreeOutside_trans hagr1 hagr2⟩
      have hS3 : CoreObsIoExec 2 (c2StepsTrace 0x063c sp1 c2CombaProg3)
          (fun c0 im0 => c0 = r2.toCore (BitVec.ofNat 32 0x063c) ∧ im0 = im2 ∧
            coreImemLoaded 2 im2 ∧ r2.sp = sp1 ∧
            imemAgreeOutside imP im2 (sp1.toNat / 4) (sp1.toNat / 4 + 8))
          (fun c0 im0 => c0 = r3.toCore (BitVec.ofNat 32 0x07ac) ∧ im0 = im3 ∧
            coreImemLoaded 2 im3 ∧ r3.sp = sp1 ∧
            imemAgreeOutside imP im3 (sp1.toNat / 4) (sp1.toNat / 4 + 8)) :=
        coreObsIoExec_pointwise fun _ _ ⟨hc2, him2, hL2, hsp2', hagr2⟩ => by
          rw [hc2, him2]
          have h := c2Steps_exec hspOk c2CombaProg3 0x063c r2 im2 c2_comba3_cert c2_comba3_mok hL2
            hsp2'
          dsimp only at h; rw [hE3, c2_comba3_end] at h
          exact h.conseq (fun _ _ h => h) fun _ _ ⟨hc', him', hL', hsp', hagr3⟩ =>
            ⟨hc', him', hL', hsp', imemAgreeOutside_trans hagr2 hagr3⟩
      have hEval := c2CombaProgs_eval_eq (imemReadFe8 im₀ inPtr) rP imP hE1 hE2 hE3 sp1 ra outPtr
        hspOk hspP ha1P ha2P hs0P hs1P hgpP htpP hx26P hx27P ht0P ht1P ht2P hraP hw0P hRaP hA0P
      dsimp only at hEval
      exact ((hS1.trans hS2).trans hS3).conseq
        (fun _ _ ⟨hc', him'⟩ => ⟨hc'.trans hcP, him'⟩)
        fun c' im' ⟨hc', him', hL', hsp3', hagr3⟩ => by
          rw [him']
          exact ⟨r3, hc', hL', hsp3', hEval.2.1, hEval.2.2.1, hEval.2.2.2.1, hEval.2.2.2.2.1,
            hEval.2.2.2.2.2.1, hEval.2.2.2.2.2.2.1, hEval.2.2.2.2.2.2.2.1, hEval.2.2.2.2.2.2.2.2.1,
            hEval.2.2.2.2.2.2.2.2.2.1, hEval.2.2.2.2.2.2.2.2.2.2.1, hEval.2.2.2.2.2.2.2.2.2.2.2,
            imemAgreeOutside_trans hAgrP (imemAgreeOutside_mono hagr3 (Nat.le_refl _) (by omega))⟩
  have hall := hPro.trans hBody
  have htr : (([(0x038c#32, some (false, inPtr + 4#32, 4), .pure),
      (0x038e#32, some (false, inPtr + 8#32, 4), .pure),
      (0x0390#32, some (false, inPtr + 12#32, 4), .pure),
      (0x0392#32, some (false, inPtr + 20#32, 4), .pure),
      (0x0394#32, some (false, inPtr + 16#32, 4), .pure),
      (0x0398#32, some (false, inPtr + 24#32, 4), .pure),
      (0x039c#32, some (false, inPtr + 28#32, 4), .pure),
      (0x03a0#32, none, .pure),
      (0x03a2#32, some (false, inPtr, 4), .pure)] ++
      [(0x03a4#32, none, .pure),
       (0x03a6#32, some (true, sp1 + 32#32, 4), .pure),
       (0x03a8#32, some (true, sp1 + 36#32, 4), .pure),
       (0x03aa#32, none, .pure), (0x03ac#32, none, .pure), (0x03b0#32, none, .pure),
       (0x03b4#32, some (true, sp1, 4), .pure),
       (0x03b8#32, none, .pure), (0x03bc#32, none, .pure)]) ++
      ((c2StepsTrace 0x03c0 sp1 c2CombaProg1 ++ c2StepsTrace 0x04f4 sp1 c2CombaProg2) ++
        c2StepsTrace 0x063c sp1 c2CombaProg3)) = c2SqrCombaTrace sp0 inPtr := by
    rw [c2SqrCombaTrace, ← hsp1Eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [htr] at hall
  exact hall

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
