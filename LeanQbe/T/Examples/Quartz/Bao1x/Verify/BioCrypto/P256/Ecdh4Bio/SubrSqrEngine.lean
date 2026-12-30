/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrMath

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section

/-! ## 2. Reflective `FE_SQR_COMPACT` Macro Engine (`c0@0x08e8`, `c1@0x092c`, `c3@0x0910`) -/

/-- Helper routines at fixed negative offsets from `fe_sqr` (`basePc`). -/
def sqcAccBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc - 88, .bin .add .t0 .t0 .a3, 4),
   (basePc - 84, .bin .sltu .a3 .t0 .a3, 4),
   (basePc - 80, .bin .add .a4 .a4 .a3, 2),
   (basePc - 78, .bin .add .t1 .t1 .a4, 2),
   (basePc - 76, .bin .sltu .a4 .t1 .a4, 4),
   (basePc - 72, .bin .add .t2 .t2 .a4, 2)]

def sqcAccOddHeadBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc - 68, .bin .add .t0 .t0 .a3, 4),
   (basePc - 64, .bin .sltu .a3 .t0 .a3, 4),
   (basePc - 60, .bin .add .a4 .a4 .a3, 2),
   (basePc - 58, .bin .add .t1 .t1 .a4, 2),
   (basePc - 56, .bin .sltu .a4 .t1 .a4, 4),
   (basePc - 52, .bin .add .t2 .t2 .a4, 4)]

def sqcFinOddBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc - 48, .imm .srli .a4 .t0 31, 4),
   (basePc - 44, .imm .slli .t0 .t0 1, 2),
   (basePc - 42, .bin .add .t0 .t0 .a5, 2),
   (basePc - 40, .bin .add .t0 .t0 .a0, 2),
   (basePc - 38, .bin .add .a3 .x0 .t0, 2),
   (basePc - 36, .bin .sltu .a0 .a3 .a0, 4),
   (basePc - 32, .bin .add .a0 .a0 .a4, 2),
   (basePc - 30, .bin .add .t0 .x0 .t1, 2),
   (basePc - 28, .bin .add .t1 .x0 .t2, 2)]

noncomputable def sqcFinEvenBlock (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc - 24, .imm .srli .a5 .t0 31, 4),
   (basePc - 20, .imm .slli .t0 .t0 1, 2),
   (basePc - 18, .bin .add .a3 .a3 .a0, 2),
   (basePc - 16, .bin .add .a3 .a3 .t0, 2),
   (basePc - 14, .bin .add .a0 .x0 .a4, 2),
   (basePc - 12, .bin .sltu .t0 .a3 .t0, 4),
   (basePc - 8,  .bin .add .a0 .a0 .t0, 2),
   (basePc - 6,  .bin .add .t0 .x0 .t1, 2),
   (basePc - 4,  .bin .add .t1 .x0 .t2, 2)]

def sqcProBlock1 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,      .lw .a2 .a1 4, 2),
   (basePc + 2,  .lw .s0 .a1 8, 2),
   (basePc + 4,  .lw .s1 .a1 12, 2),
   (basePc + 6,  .lw .a3 .a1 20, 2),
   (basePc + 8,  .lw .gp .a1 16, 4),
   (basePc + 12, .lw .x26 .a1 24, 4),
   (basePc + 16, .lw .x27 .a1 28, 4),
   (basePc + 20, .bin .add .tp .x0 .a3, 2),
   (basePc + 22, .lw .a1 .a1 0, 2)]

noncomputable def sqcProBlock2 (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 24, .imm .addi .sp .sp (-80), 2),
   (basePc + 26, .sw .ra .sp 64, 2),
   (basePc + 28, .sw .a0 .sp 68, 2),
   (basePc + 30, .imm .addi .t2 .x0 0, 2),
   (basePc + 32, .imm .addi .a5 .x0 0, 2),
   (basePc + 34, .imm .addi .t0 .x0 0, 2),
   (basePc + 36, .bin .mul .a3 .a1 .a1, 4),
   (basePc + 40, .bin .mulhu .a0 .a1 .a1, 4),
   (basePc + 44, .sw .a3 .sp 0, 4),
   (basePc + 48, .bin .mul .t0 .a1 .a2, 4),
   (basePc + 52, .bin .mulhu .t1 .a1 .a2, 4)]

/-- Macro steps of `FE_SQR_COMPACT` body (`basePc + 56 .. basePc + 616`). -/
inductive SqcStep where
  | cm1   (rx ry : Reg)
  | noc2  (rx ry : Reg)
  | c1z   (rx ry : Reg)
  | oc    (rx ry : Reg)
  | ocOdd (k : Nat) (rx ry : Reg)
  | ofe   (k : Nat) (ai : Reg)
  | ofo   (k : Nat)
  deriving DecidableEq, Repr

def sqcStepSize : SqcStep → Nat
  | .cm1 _ _ => 24
  | .noc2 _ _ => 20
  | .c1z _ _ => 20
  | .oc _ _ => 12
  | .ocOdd _ _ _ => 12
  | .ofe _ _ => 12
  | .ofo _ => 4

def sqcCm1Block (pc : Nat) (rx ry : Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .bin .mul .a3 rx ry, 4),
   (pc + 4,  .bin .mulhu .a4 rx ry, 4),
   (pc + 8,  .bin .add .t0 .t0 .a3, 4),
   (pc + 12, .bin .sltu .a3 .t0 .a3, 4),
   (pc + 16, .bin .add .a4 .a4 .a3, 2),
   (pc + 18, .bin .add .t1 .t1 .a4, 2),
   (pc + 20, .bin .sltu .t2 .t1 .a4, 4)]

def sqcNoc2Block (pc : Nat) (rx ry : Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .bin .mul .a3 rx ry, 4),
   (pc + 4,  .bin .mulhu .a4 rx ry, 4),
   (pc + 8,  .bin .add .t0 .t0 .a3, 4),
   (pc + 12, .bin .sltu .a3 .t0 .a3, 4),
   (pc + 16, .bin .add .a4 .a4 .a3, 2),
   (pc + 18, .bin .add .t1 .t1 .a4, 2)]

def sqcC1zBlock (pc : Nat) (rx ry : Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc,      .bin .mul .a3 rx ry, 4),
   (pc + 4,  .bin .mulhu .t1 rx ry, 4),
   (pc + 8,  .bin .add .t0 .t0 .a3, 4),
   (pc + 12, .bin .sltu .a3 .t0 .a3, 4),
   (pc + 16, .bin .add .t1 .t1 .a3, 4)]

def sqcMulPairBlock (pc : Nat) (rx ry : Reg) : List (Nat × MiniOp4 × Nat) :=
  [(pc,     .bin .mul .a3 rx ry, 4),
   (pc + 4, .bin .mulhu .a4 rx ry, 4)]

/-- Exact 38-macro `FE_SQR_COMPACT` body (`basePc + 56 .. basePc + 616`). -/
def sqcProgram : List SqcStep :=
  [.ofo 1,
   .noc2 .a1 .s0, .ofe 2 .a2,
   .c1z .a1 .s1, .cm1 .a2 .s0, .ofo 3,
   .cm1 .a1 .gp, .oc .a2 .s1, .ofe 4 .s0,
   .cm1 .a1 .tp, .oc .a2 .gp, .ocOdd 5 .s0 .s1,
   .cm1 .a1 .x26, .oc .a2 .tp, .oc .s0 .gp, .ofe 6 .s1,
   .cm1 .a1 .x27, .oc .a2 .x26, .oc .s0 .tp, .ocOdd 7 .s1 .gp,
   .cm1 .a2 .x27, .oc .s0 .x26, .oc .s1 .tp, .ofe 8 .gp,
   .cm1 .s0 .x27, .oc .s1 .x26, .ocOdd 9 .gp .tp,
   .cm1 .s1 .x27, .oc .gp .x26, .ofe 10 .tp,
   .cm1 .gp .x27, .ocOdd 11 .tp .x26,
   .noc2 .tp .x27, .ofe 12 .x26,
   .c1z .x26 .x27, .ofo 13,
   .ofe 14 .x27]

/-- Check one `SqcStep` at byte offset `pc` against the binary image of core `cid`. -/
noncomputable def checkSqcStep (cid : CoreId) (basePc pc : Nat) : SqcStep → Bool
  | .cm1 rx ry => decodeSLBlock4 cid pc 7 == some (sqcCm1Block pc rx ry)
  | .noc2 rx ry => decodeSLBlock4 cid pc 6 == some (sqcNoc2Block pc rx ry)
  | .c1z rx ry => decodeSLBlock4 cid pc 5 == some (sqcC1zBlock pc rx ry)
  | .oc rx ry =>
    (decodeSLBlock4 cid pc 2 == some (sqcMulPairBlock pc rx ry)) &&
    checkJalAt cid (pc +
      8) .ra (Int64.ofInt ((((basePc - 88 : Nat) : Int) - ((pc + 8 : Nat) : Int)))) 4
  | .ocOdd k rx ry =>
    (decodeSLBlock4 cid pc 2 == some (sqcMulPairBlock pc rx ry)) &&
    checkJalAt cid (pc +
      8) .ra (Int64.ofInt ((((basePc - 68 : Nat) : Int) - ((pc + 8 : Nat) : Int)))) 2 &&
    (decodeSLBlock4 cid (pc + 10) 1 == some [(pc + 10, .sw .a3 .sp (Int64.ofInt (4 * k)), 2)])
  | .ofe k ai =>
    (decodeSLBlock4 cid pc 2 == some (sqcMulPairBlock pc ai ai)) &&
    checkJalAt cid (pc +
      8) .ra (Int64.ofInt ((((basePc - 24 : Nat) : Int) - ((pc + 8 : Nat) : Int)))) 2 &&
    (decodeSLBlock4 cid (pc + 10) 1 == some [(pc + 10, .sw .a3 .sp (Int64.ofInt (4 * k)), 2)])
  | .ofo k =>
    checkJalAt cid pc .ra (Int64.ofInt ((((basePc - 48 : Nat) : Int) - (pc : Int)))) 2 &&
    (decodeSLBlock4 cid (pc + 2) 1 == some [(pc + 2, .sw .a3 .sp (Int64.ofInt (4 * k)), 2)])

noncomputable def checkSqcSteps (cid : CoreId) (basePc : Nat) : Nat → List SqcStep → Bool
  | _, [] => true
  | pc, s :: rest =>
      checkSqcStep cid basePc pc s && checkSqcSteps cid basePc (pc + sqcStepSize s) rest

noncomputable def checkSqcHelpers (cid : CoreId) (basePc : Nat) : Bool :=
  (decodeSLBlock4 cid (basePc - 88) 6 == some (sqcAccBlock basePc)) &&
  checkRetAt cid (basePc - 70) 2 &&
  (decodeSLBlock4 cid (basePc - 68) 6 == some (sqcAccOddHeadBlock basePc)) &&
  (decodeSLBlock4 cid (basePc - 48) 9 == some (sqcFinOddBlock basePc)) &&
  checkRetAt cid (basePc - 26) 2 &&
  (decodeSLBlock4 cid (basePc - 24) 9 == some (sqcFinEvenBlock basePc)) &&
  checkRetAt cid (basePc - 2) 2

noncomputable def checkFeSqrCompact (cid : CoreId) (basePc : Nat) : Bool :=
  checkSqcHelpers cid basePc &&
  (decodeSLBlock4 cid basePc 9 == some (sqcProBlock1 basePc)) &&
  (decodeSLBlock4 cid (basePc + 24) 11 == some (sqcProBlock2 basePc)) &&
  checkSqcSteps cid basePc (basePc + 56) sqcProgram &&
  (decodeSLBlock4 cid (basePc + 616) 1 == some [(basePc + 616, .bin .add .t2 .a0 .a5, 4)]) &&
  checkJalAt cid (basePc + 620) .x0 (-1180) 4

theorem c0_feSqr_cert : checkFeSqrCompact 0 0x08e8 = true := by decide +kernel
theorem c1_feSqr_cert : checkFeSqrCompact 1 0x092c = true := by decide +kernel
theorem c3_feSqr_cert : checkFeSqrCompact 3 0x0910 = true := by decide +kernel

/-! ## 3. Helper Subroutines, Reflective Macro Execution & `fe_sqr` Theorems -/

def sqcAccTrace (basePc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc - 88), none, .pure), (BitVec.ofNat 32 (basePc - 84), none, .pure),
   (BitVec.ofNat 32 (basePc - 80), none, .pure), (BitVec.ofNat 32 (basePc - 78), none, .pure),
   (BitVec.ofNat 32 (basePc - 76), none, .pure), (BitVec.ofNat 32 (basePc - 72), none, .pure),
   (BitVec.ofNat 32 (basePc - 70), none, .pure)]

def sqcFinOddTrace (basePc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc - 48), none, .pure), (BitVec.ofNat 32 (basePc - 44), none, .pure),
   (BitVec.ofNat 32 (basePc - 42), none, .pure), (BitVec.ofNat 32 (basePc - 40), none, .pure),
   (BitVec.ofNat 32 (basePc - 38), none, .pure), (BitVec.ofNat 32 (basePc - 36), none, .pure),
   (BitVec.ofNat 32 (basePc - 32), none, .pure), (BitVec.ofNat 32 (basePc - 30), none, .pure),
   (BitVec.ofNat 32 (basePc - 28), none, .pure), (BitVec.ofNat 32 (basePc - 26), none, .pure)]

def sqcAccOddTrace (basePc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc - 68), none, .pure), (BitVec.ofNat 32 (basePc - 64), none, .pure),
   (BitVec.ofNat 32 (basePc - 60), none, .pure), (BitVec.ofNat 32 (basePc - 58), none, .pure),
   (BitVec.ofNat 32 (basePc - 56), none, .pure), (BitVec.ofNat 32 (basePc - 52), none, .pure)] ++
  sqcFinOddTrace basePc

def sqcFinEvenTrace (basePc : Nat) : List CoreStepSpec :=
  [(BitVec.ofNat 32 (basePc - 24), none, .pure), (BitVec.ofNat 32 (basePc - 20), none, .pure),
   (BitVec.ofNat 32 (basePc - 18), none, .pure), (BitVec.ofNat 32 (basePc - 16), none, .pure),
   (BitVec.ofNat 32 (basePc - 14), none, .pure), (BitVec.ofNat 32 (basePc - 12), none, .pure),
   (BitVec.ofNat 32 (basePc - 8), none, .pure), (BitVec.ofNat 32 (basePc - 6), none, .pure),
   (BitVec.ofNat 32 (basePc - 4), none, .pure), (BitVec.ofNat 32 (basePc - 2), none, .pure)]

def sqcStepTrace (basePc pc : Nat) (sp1 : BitVec 32) : SqcStep → List CoreStepSpec
  | .cm1 _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure), (BitVec.ofNat 32 (pc + 18), none, .pure),
     (BitVec.ofNat 32 (pc + 20), none, .pure)]
  | .noc2 _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure), (BitVec.ofNat 32 (pc + 18), none, .pure)]
  | .c1z _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure), (BitVec.ofNat 32 (pc + 12), none, .pure),
     (BitVec.ofNat 32 (pc + 16), none, .pure)]
  | .oc _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure)] ++ sqcAccTrace basePc
  | .ocOdd k _ _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure)] ++ sqcAccOddTrace basePc ++
    [(BitVec.ofNat 32 (pc + 10), some (true, sp1 + BitVec.ofNat 32 (4 * k), 4), .pure)]
  | .ofe k _ =>
    [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
     (BitVec.ofNat 32 (pc + 8), none, .pure)] ++ sqcFinEvenTrace basePc ++
    [(BitVec.ofNat 32 (pc + 10), some (true, sp1 + BitVec.ofNat 32 (4 * k), 4), .pure)]
  | .ofo k =>
    [(BitVec.ofNat 32 pc, none, .pure)] ++ sqcFinOddTrace basePc ++
    [(BitVec.ofNat 32 (pc + 2), some (true, sp1 + BitVec.ofNat 32 (4 * k), 4), .pure)]

def sqcStepsTrace (basePc : Nat) (sp1 : BitVec 32) : Nat → List SqcStep → List CoreStepSpec
  | _, [] => []
  | pc, s :: rest =>
      sqcStepTrace basePc pc sp1 s ++ sqcStepsTrace basePc sp1 (pc + sqcStepSize s) rest

def feSqrCompactPreRedTrace (basePc : Nat) (sp0 xPtr : BitVec 32) : List CoreStepSpec :=
  let sp1 := sp0 - 80#32
  [(BitVec.ofNat 32 basePc, some (false, xPtr + 4#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 2), some (false, xPtr + 8#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 4), some (false, xPtr + 12#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 6), some (false, xPtr + 20#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 8), some (false, xPtr + 16#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 12), some (false, xPtr + 24#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 16), some (false, xPtr + 28#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 20), none, .pure),
   (BitVec.ofNat 32 (basePc + 22), some (false, xPtr, 4), .pure)] ++
  [(BitVec.ofNat 32 (basePc + 24), none, .pure),
   (BitVec.ofNat 32 (basePc + 26), some (true, sp1 + 64#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 28), some (true, sp1 + 68#32, 4), .pure),
   (BitVec.ofNat 32 (basePc + 30), none, .pure),
   (BitVec.ofNat 32 (basePc + 32), none, .pure),
   (BitVec.ofNat 32 (basePc + 34), none, .pure),
   (BitVec.ofNat 32 (basePc + 36), none, .pure),
   (BitVec.ofNat 32 (basePc + 40), none, .pure),
   (BitVec.ofNat 32 (basePc + 44), some (true, sp1, 4), .pure),
   (BitVec.ofNat 32 (basePc + 48), none, .pure),
   (BitVec.ofNat 32 (basePc + 52), none, .pure)] ++
  sqcStepsTrace basePc sp1 (basePc + 56) sqcProgram ++
  [(BitVec.ofNat 32 (basePc + 616), none, .pure),
   (BitVec.ofNat 32 (basePc + 620), none, .pure)]

noncomputable def feSqrCompactTrace (basePc : Nat) (redBase foldBase : BitVec 32)
    (sp0 outPtr xPtr savedRa : BitVec 32) : List CoreStepSpec :=
  feSqrCompactPreRedTrace basePc sp0 xPtr ++
  montRed8LazyTrace redBase foldBase (sp0 - 80#32) outPtr savedRa

/-- Helper: symbolic state update for one `SqcStep` (exact register + stack-slot effect). -/
noncomputable def sqcStepEval (pc : Nat) (s : SqcStep) (r : SRegs) (im : Imem) : SRegs × Imem :=
  match s with
  | .cm1 rx ry =>
    let lo := r.get rx * r.get ry; let hi := rvMulhu (r.get rx) (r.get ry)
    let t0' := r.t0 + lo; let c0 := if t0'.ult lo then 1#32 else 0#32
    let hi' := hi + c0; let t1' := r.t1 + hi'
    let c1 := if t1'.ult hi' then 1#32 else 0#32
    ({ r with t0 := t0', t1 := t1', t2 := c1, a3 := c0, a4 := hi' }, im)
  | .noc2 rx ry =>
    let lo := r.get rx * r.get ry; let hi := rvMulhu (r.get rx) (r.get ry)
    let t0' := r.t0 + lo; let c0 := if t0'.ult lo then 1#32 else 0#32
    let hi' := hi + c0; let t1' := r.t1 + hi'
    ({ r with t0 := t0', t1 := t1', a3 := c0, a4 := hi' }, im)
  | .c1z rx ry =>
    let lo := r.get rx * r.get ry; let hi := rvMulhu (r.get rx) (r.get ry)
    let t0' := r.t0 + lo; let c0 := if t0'.ult lo then 1#32 else 0#32
    ({ r with t0 := t0', t1 := hi + c0, a3 := c0 }, im)
  | .oc rx ry =>
    let lo := r.get rx * r.get ry; let hi := rvMulhu (r.get rx) (r.get ry)
    let t0' := r.t0 + lo; let c0 := if t0'.ult lo then 1#32 else 0#32
    let hi' := hi + c0; let t1' := r.t1 + hi'
    let c1 := if t1'.ult hi' then 1#32 else 0#32
    ({ r with ra := BitVec.ofNat 32 (pc + 12), t0 := t0', t1 := t1', t2 := r.t2 + c1,
              a3 := c0, a4 := c1 }, im)
  | .ocOdd k rx ry =>
    let lo := r.get rx * r.get ry; let hi := rvMulhu (r.get rx) (r.get ry)
    let (ta, tb, tc) := sqcAcc r.t0 r.t1 r.t2 lo hi
    let (out, a0') := sqcFinOdd ta r.a0 r.a5
    ({ r with ra := BitVec.ofNat 32 (pc + 10), t0 := tb, t1 := tc, t2 := tc,
              a0 := a0', a3 := out, a4 := ta.ushiftRight 31 },
     im.writeWord ((r.sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) out)
  | .ofe k ai =>
    let lo := r.get ai * r.get ai; let hi := rvMulhu (r.get ai) (r.get ai)
    let (out, a0', a5') := sqcFinEven r.t0 r.a0 lo hi
    ({ r with ra := BitVec.ofNat 32 (pc + 10), t0 := r.t1, t1 := r.t2,
              a0 := a0', a3 := out, a4 := hi, a5 := a5' },
     im.writeWord ((r.sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) out)
  | .ofo k =>
    let (out, a0') := sqcFinOdd r.t0 r.a0 r.a5
    ({ r with ra := BitVec.ofNat 32 (pc + 2), t0 := r.t1, t1 := r.t2,
              a0 := a0', a3 := out, a4 := r.t0.ushiftRight 31 },
     im.writeWord ((r.sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) out)

/-- Helper: `Int64.ofInt (tgt - src)` jumps cleanly from `src` to `tgt` (when both `< 2^31`, even).
-/
private theorem bv32_jal_rel_even {src tgt : Nat}
    (hsrc : src < 0x10000) (htgt : tgt < 0x10000) (hev : tgt % 2 = 0) :
    (BitVec.ofNat 32 src +
      (Int64.ofInt ((tgt : Int) - (src : Int))).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 tgt := by
  have h1 : BitVec.ofNat 32 src + (Int64.ofInt ((tgt : Int) - (src : Int))).toBitVec.setWidth 32 =
      BitVec.ofNat 32 tgt := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Int64.toBitVec_ofInt,
        BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := rfl
    rw [h64]
    have : ((tgt : Int) - (src : Int)) % (2 ^ 64 : Int) =
        if src ≤ tgt then (tgt - src : Int) else ((2 ^ 64 : Nat) - (src - tgt) : Int) := by
      split <;> omega
    have h2 : (((tgt : Int) - (src : Int)) % (2 ^ 64 : Int)).toNat % 2 ^ 32 =
        if src ≤ tgt then tgt - src else 2 ^ 32 - (src - tgt) := by
      rw [this]; split <;> omega
    rw [h2]; split <;> omega
  rw [h1]; exact bv32_even_and_not1 hev (by omega)

theorem bv32_int64_4k {k : Nat} :
    (Int64.ofInt (4 * k)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Int64.toBitVec_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-- Execute `.Lsqc_acc` (`basePc - 88 .. ret`). -/
private theorem sqcAcc_subr_exec {cid : CoreId} {basePc : Nat}
    (hH : checkSqcHelpers cid basePc = true) (hge : 88 ≤ basePc)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im) :
    let t0' := r.t0 + r.a3
    let c0 := if t0'.ult r.a3 then 1#32 else 0#32
    let hi' := r.a4 + c0
    let t1' := r.t1 + hi'
    let c1 := if t1'.ult hi' then 1#32 else 0#32
    CoreObsIoExec cid (sqcAccTrace basePc)
      (fun c im0 => c = r.toCore (BitVec.ofNat 32 (basePc - 88)) ∧ im0 = im)
      (fun c im0 =>
        c = { r with t0 := t0', t1 := t1', t2 := r.t2 + c1, a3 := c0, a4 := c1 }.toCore
          (r.ra &&& ~~~1#32) ∧ im0 = im) := by
  unfold checkSqcHelpers at hH; simp only [Bool.and_eq_true, beq_iff_eq] at hH
  dsimp only
  let t0' := r.t0 + r.a3; let c0 := if t0'.ult r.a3 then 1#32 else 0#32
  let hi' := r.a4 + c0; let t1' := r.t1 + hi'; let c1 := if t1'.ult hi' then 1#32 else 0#32
  let r1 := { r with t0 := t0', t1 := t1', t2 := r.t2 + c1, a3 := c0, a4 := c1 }
  have hb := slBlock4S_exec hH.1.1.1.1.1.1 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc - 88), none, .pure),
      (BitVec.ofNat 32 (basePc - 84), none, .pure),
            (BitVec.ofNat 32 (basePc - 80), none, .pure),
              (BitVec.ofNat 32 (basePc - 78), none, .pure),
            (BitVec.ofNat 32 (basePc - 76), none, .pure),
              (BitVec.ofNat 32 (basePc - 72), none, .pure)]) hload
    (by simp only [sqcAccBlock, SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [sqcAccBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, r1,
        t0', c0, hi', t1', c1])
  have he : slBlockEndPc (basePc - 88) (sqcAccBlock basePc) = basePc - 70 := by
    simp only [sqcAccBlock, slBlockEndPc]; omega
  rw [he] at hb
  exact hb.1.trans (retS_exec hH.1.1.1.1.1.2 r1 im hload)

/-- Execute `.Lsqc_fin_odd` (`basePc - 48 .. ret`). -/
private theorem sqcFinOdd_subr_exec {cid : CoreId} {basePc : Nat}
    (hH : checkSqcHelpers cid basePc = true) (hge : 88 ≤ basePc)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im) :
    let (out, a0') := sqcFinOdd r.t0 r.a0 r.a5
    CoreObsIoExec cid (sqcFinOddTrace basePc)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 (basePc - 48)) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = { r with t0 := r.t1, t1 := r.t2, a0 := a0', a3 := out,
                      a4 := r.t0.ushiftRight 31 }.toCore
          (r.ra &&& ~~~1#32) ∧ im0 = im) := by
  unfold checkSqcHelpers at hH; simp only [Bool.and_eq_true, beq_iff_eq] at hH
  dsimp only [sqcFinOdd]
  let a4' := r.t0.ushiftRight 31; let out := ((r.t0 <<< 1) + r.a5) + r.a0
  let c := if out.ult r.a0 then 1#32 else 0#32
  let r1 := { r with t0 := r.t1, t1 := r.t2, a0 := c + a4', a3 := out, a4 := a4' }
  have hb := slBlock4S_exec hH.1.1.1.2 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc - 48), none, .pure),
      (BitVec.ofNat 32 (basePc - 44), none, .pure),
            (BitVec.ofNat 32 (basePc - 42), none, .pure),
              (BitVec.ofNat 32 (basePc - 40), none, .pure),
            (BitVec.ofNat 32 (basePc - 38), none, .pure),
              (BitVec.ofNat 32 (basePc - 36), none, .pure),
            (BitVec.ofNat 32 (basePc - 32), none, .pure),
              (BitVec.ofNat 32 (basePc - 30), none, .pure),
            (BitVec.ofNat 32 (basePc - 28), none, .pure)]) hload
    (by simp only [sqcFinOddBlock, SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [sqcFinOddBlock, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4, SRegs.get,
        SRegs.set, r1, a4', out, c]
      simp only [show (31 : Int64).toBitVec.toNat = 31 from rfl,
        show (1 : Int64).toBitVec.toNat = 1 from rfl, BitVec.zero_add])
  have he : slBlockEndPc (basePc - 48) (sqcFinOddBlock basePc) = basePc - 26 := by
    simp only [sqcFinOddBlock, slBlockEndPc]; omega
  rw [he] at hb
  exact hb.1.trans (retS_exec hH.1.1.2 r1 im hload)

/-- Execute `.Lsqc_acc_odd` (`basePc - 68 .. ret`). -/
private theorem sqcAccOdd_subr_exec {cid : CoreId} {basePc : Nat}
    (hH : checkSqcHelpers cid basePc = true) (hge : 88 ≤ basePc)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im) :
    let (ta, tb, tc) := sqcAcc r.t0 r.t1 r.t2 r.a3 r.a4
    let (out, a0') := sqcFinOdd ta r.a0 r.a5
    CoreObsIoExec cid (sqcAccOddTrace basePc)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 (basePc - 68)) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = { r with t0 := tb, t1 := tc, t2 := tc, a0 := a0', a3 := out,
                      a4 := ta.ushiftRight 31 }.toCore
          (r.ra &&& ~~~1#32) ∧ im0 = im) := by
  have hH' := hH
  unfold checkSqcHelpers at hH; simp only [Bool.and_eq_true, beq_iff_eq] at hH
  dsimp only [sqcAcc]
  let t0' := r.t0 + r.a3; let c0 := if t0'.ult r.a3 then 1#32 else 0#32
  let hi' := r.a4 + c0; let t1' := r.t1 + hi'; let c1 := if t1'.ult hi' then 1#32 else 0#32
  let r1 := { r with t0 := t0', t1 := t1', t2 := r.t2 + c1, a3 := c0, a4 := c1 }
  have hb := slBlock4S_exec hH.1.1.1.1.2 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc - 68), none, .pure),
      (BitVec.ofNat 32 (basePc - 64), none, .pure),
            (BitVec.ofNat 32 (basePc - 60), none, .pure),
              (BitVec.ofNat 32 (basePc - 58), none, .pure),
            (BitVec.ofNat 32 (basePc - 56), none, .pure),
              (BitVec.ofNat 32 (basePc - 52), none, .pure)]) hload
    (by simp only [sqcAccOddHeadBlock, SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [sqcAccOddHeadBlock, evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set,
        r1, t0', c0, hi', t1', c1])
  have he : slBlockEndPc (basePc - 68) (sqcAccOddHeadBlock basePc) = basePc - 48 := by
    simp only [sqcAccOddHeadBlock, slBlockEndPc]; omega
  rw [he] at hb
  exact hb.1.trans (sqcFinOdd_subr_exec hH' hge r1 im hload)

/-- Execute `.Lsqc_fin_even` (`basePc - 24 .. ret`). -/
private theorem sqcFinEven_subr_exec {cid : CoreId} {basePc : Nat}
    (hH : checkSqcHelpers cid basePc = true) (hge : 88 ≤ basePc)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im) :
    let (out, a0', a5') := sqcFinEven r.t0 r.a0 r.a3 r.a4
    CoreObsIoExec cid (sqcFinEvenTrace basePc)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 (basePc - 24)) ∧ im0 = im)
      (fun c0 im0 =>
        c0 = { r with t0 := r.t1, t1 := r.t2, a0 := a0', a3 := out, a5 := a5' }.toCore
          (r.ra &&& ~~~1#32) ∧ im0 = im) := by
  unfold checkSqcHelpers at hH; simp only [Bool.and_eq_true, beq_iff_eq] at hH
  dsimp only [sqcFinEven]
  let a5' := r.t0.ushiftRight 31; let s := r.t0 <<< 1; let out := (r.a3 + r.a0) + s
  let c := if out.ult s then 1#32 else 0#32
  let r1 := { r with t0 := r.t1, t1 := r.t2, a0 := r.a4 + c, a3 := out, a5 := a5' }
  have hb := slBlock4S_exec hH.1.2 (r := r) (r' := r1) (im := im) (im' := im)
    (pops := []) (pops' := [])
    (tr := [(BitVec.ofNat 32 (basePc - 24), none, .pure),
      (BitVec.ofNat 32 (basePc - 20), none, .pure),
            (BitVec.ofNat 32 (basePc - 18), none, .pure),
              (BitVec.ofNat 32 (basePc - 16), none, .pure),
            (BitVec.ofNat 32 (basePc - 14), none, .pure),
              (BitVec.ofNat 32 (basePc - 12), none, .pure),
            (BitVec.ofNat 32 (basePc - 8), none, .pure),
              (BitVec.ofNat 32 (basePc - 6), none, .pure),
            (BitVec.ofNat 32 (basePc - 4), none, .pure)]) hload
    (by simp only [sqcFinEvenBlock, SLBlock4PreS, Mini4PreS, and_self])
    (by
      dsimp only [sqcFinEvenBlock, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4, SRegs.get,
        SRegs.set, r1, a5', s, out, c]
      simp only [show (31 : Int64).toBitVec.toNat = 31 from rfl,
        show (1 : Int64).toBitVec.toNat = 1 from rfl, BitVec.zero_add])
  have he : slBlockEndPc (basePc - 24) (sqcFinEvenBlock basePc) = basePc - 2 := by
    simp only [sqcFinEvenBlock, slBlockEndPc]; omega
  rw [he] at hb
  exact hb.1.trans (retS_exec hH.2 r1 im hload)

private theorem reg_bne_true {a b : Reg} (h : (a != b) = true) : a ≠ b := by
  intro heq; subst heq; cases a <;> cases h

def sqcStepRegsOk : SqcStep → Bool
  | .cm1 rx ry | .noc2 rx ry | .c1z rx ry | .oc rx ry =>
    rx != .a3 && rx != .a4 && rx != .t0 && rx != .t1 && rx != .t2 &&
    ry != .a3 && ry != .a4 && ry != .t0 && ry != .t1 && ry != .t2
  | .ocOdd k rx ry => decide (k < 16) && rx != .a3 && rx != .a4 && ry != .a3 && ry != .a4
  | .ofe k ai => decide (k < 16) && ai != .a3 && ai != .a4
  | .ofo k => decide (k < 16)

/-- Execution theorem for a single `SqcStep` (handles all 7 macro constructors uniformly!). -/
private theorem sqcStep_exec {cid : CoreId} {basePc pc : Nat} {s : SqcStep}
    (hH : checkSqcHelpers cid basePc = true) (hS : checkSqcStep cid basePc pc s = true)
    (hge : 88 ≤ basePc) (hfitB : basePc < 0x10000) (hevB : basePc % 2 = 0)
    (hfitP : pc + 24 < 0x10000) (hevP : pc % 2 = 0)
    (r : SRegs) (im : Imem) (hload : coreImemLoaded cid im)
    (hsp : isCoreStackAddr cid r.sp ∧ r.sp.toNat + 80 ≤ 0x1000)
    (hok : sqcStepRegsOk s = true) :
    let (r', im') := sqcStepEval pc s r im
    CoreObsIoExec cid (sqcStepTrace basePc pc r.sp s)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r'.toCore (BitVec.ofNat 32 (pc + sqcStepSize s)) ∧ im0 = im') ∧
    coreImemLoaded cid im' := by
  cases s with
  | cm1 rx ry =>
    unfold checkSqcStep at hS; simp only [beq_iff_eq] at hS
    simp only [sqcStepRegsOk, Bool.and_eq_true] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hrx : ∀ v, (SRegs.set r .a3 v).get rx = r.get rx := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.1.1.1.1.1
      cases rx <;> first | rfl | exact absurd rfl hne
    have hry : ∀ v, (SRegs.set r .a3 v).get ry = r.get ry := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.2
      cases ry <;> first | rfl | exact absurd rfl hne
    have hb := slBlock4S_exec hS (r := r) (r' := (sqcStepEval pc (.cm1 rx ry) r im).1)
      (im := im) (im' := im) (pops := []) (pops' := []) (tr :=
        sqcStepTrace basePc pc r.sp (.cm1 rx ry)) hload
      (by simp only [sqcCm1Block, SLBlock4PreS, Mini4PreS, and_self])
      (by
        have hsp : sqcCm1Block pc rx ry = sqcMulPairBlock pc rx ry ++
            [(pc + 8, .bin .add .t0 .t0 .a3, 4), (pc + 12, .bin .sltu .a3 .t0 .a3, 4),
             (pc + 16, .bin .add .a4 .a4 .a3, 2), (pc + 18, .bin .add .t1 .t1 .a4, 2),
             (pc + 20, .bin .sltu .t2 .t1 .a4, 4)] := rfl
        rw [hsp, evalSLBlock4S_append]
        have h1 : evalSLBlock4S (sqcMulPairBlock pc rx ry) r im [] =
            ({ r with a3 := r.get rx * r.get ry, a4 := rvMulhu (r.get rx) (r.get ry) }, im, [],
             [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) := by
          dsimp only [sqcMulPairBlock, evalSLBlock4S, execMini4S, evalBinOp4]
          rw [hrx, hry]; rfl
        rw [h1]
        dsimp only [evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, sqcStepTrace,
          sqcStepEval]; rfl)
    have he : slBlockEndPc pc (sqcCm1Block pc rx ry) = pc + 24 := by
      simp only [sqcCm1Block, slBlockEndPc]
    rw [he] at hb; exact hb
  | noc2 rx ry =>
    unfold checkSqcStep at hS; simp only [beq_iff_eq] at hS
    simp only [sqcStepRegsOk, Bool.and_eq_true] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hrx : ∀ v, (SRegs.set r .a3 v).get rx = r.get rx := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.1.1.1.1.1
      cases rx <;> first | rfl | exact absurd rfl hne
    have hry : ∀ v, (SRegs.set r .a3 v).get ry = r.get ry := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.2
      cases ry <;> first | rfl | exact absurd rfl hne
    have hb := slBlock4S_exec hS (r := r) (r' := (sqcStepEval pc (.noc2 rx ry) r im).1)
      (im := im) (im' := im) (pops := []) (pops' := []) (tr :=
        sqcStepTrace basePc pc r.sp (.noc2 rx ry)) hload
      (by simp only [sqcNoc2Block, SLBlock4PreS, Mini4PreS, and_self])
      (by
        have hsp : sqcNoc2Block pc rx ry = sqcMulPairBlock pc rx ry ++
            [(pc + 8, .bin .add .t0 .t0 .a3, 4), (pc + 12, .bin .sltu .a3 .t0 .a3, 4),
             (pc + 16, .bin .add .a4 .a4 .a3, 2), (pc + 18, .bin .add .t1 .t1 .a4, 2)] := rfl
        rw [hsp, evalSLBlock4S_append]
        have h1 : evalSLBlock4S (sqcMulPairBlock pc rx ry) r im [] =
            ({ r with a3 := r.get rx * r.get ry, a4 := rvMulhu (r.get rx) (r.get ry) }, im, [],
             [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) := by
          dsimp only [sqcMulPairBlock, evalSLBlock4S, execMini4S, evalBinOp4]
          rw [hrx, hry]; rfl
        rw [h1]
        dsimp only [evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, sqcStepTrace,
          sqcStepEval]; rfl)
    have he : slBlockEndPc pc (sqcNoc2Block pc rx ry) = pc + 20 := by
      simp only [sqcNoc2Block, slBlockEndPc]
    rw [he] at hb; exact hb
  | c1z rx ry =>
    unfold checkSqcStep at hS; simp only [beq_iff_eq] at hS
    simp only [sqcStepRegsOk, Bool.and_eq_true] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hrx : ∀ v, (SRegs.set r .a3 v).get rx = r.get rx := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.1.1.1.1.1
      cases rx <;> first | rfl | exact absurd rfl hne
    have hry : ∀ v, (SRegs.set r .a3 v).get ry = r.get ry := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.2
      cases ry <;> first | rfl | exact absurd rfl hne
    have hb := slBlock4S_exec hS (r := r) (r' := (sqcStepEval pc (.c1z rx ry) r im).1)
      (im := im) (im' := im) (pops := []) (pops' := []) (tr :=
        sqcStepTrace basePc pc r.sp (.c1z rx ry)) hload
      (by simp only [sqcC1zBlock, SLBlock4PreS, Mini4PreS, and_self])
      (by
        have hsp : sqcC1zBlock pc rx ry = [(pc, .bin .mul .a3 rx ry, 4),
          (pc + 4, .bin .mulhu .t1 rx ry, 4)] ++
            [(pc + 8, .bin .add .t0 .t0 .a3, 4), (pc + 12, .bin .sltu .a3 .t0 .a3, 4),
             (pc + 16, .bin .add .t1 .t1 .a3, 4)] := rfl
        rw [hsp, evalSLBlock4S_append]
        have h1 : evalSLBlock4S [(pc, .bin .mul .a3 rx ry, 4),
          (pc + 4, .bin .mulhu .t1 rx ry, 4)] r im [] =
            ({ r with a3 := r.get rx * r.get ry, t1 := rvMulhu (r.get rx) (r.get ry) }, im, [],
             [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) := by
          dsimp only [evalSLBlock4S, execMini4S, evalBinOp4]
          rw [hrx, hry]; rfl
        rw [h1]
        dsimp only [evalSLBlock4S, execMini4S, evalBinOp4, SRegs.get, SRegs.set, sqcStepTrace,
          sqcStepEval]; rfl)
    have he : slBlockEndPc pc (sqcC1zBlock pc rx ry) = pc + 20 := by
      simp only [sqcC1zBlock, slBlockEndPc]
    rw [he] at hb; exact hb
  | oc rx ry =>
    unfold checkSqcStep at hS; simp only [Bool.and_eq_true, beq_iff_eq] at hS
    simp only [sqcStepRegsOk, Bool.and_eq_true] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hrx : ∀ v, (SRegs.set r .a3 v).get rx = r.get rx := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.1.1.1.1.1
      cases rx <;> first | rfl | exact absurd rfl hne
    have hry : ∀ v, (SRegs.set r .a3 v).get ry = r.get ry := fun v => by
      have hne := reg_bne_true hok.1.1.1.1.2
      cases ry <;> first | rfl | exact absurd rfl hne
    let r1 := { r with a3 := r.get rx * r.get ry, a4 := rvMulhu (r.get rx) (r.get ry) }
    have hb := slBlock4S_exec hS.1 (r := r) (r' := r1) (im := im) (im' := im)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) hload
      (by simp only [sqcMulPairBlock, SLBlock4PreS, Mini4PreS, and_self])
      (by
        dsimp only [sqcMulPairBlock, evalSLBlock4S, execMini4S, evalBinOp4, r1]; rw [hrx,
          hry]; rfl)
    have he : slBlockEndPc pc (sqcMulPairBlock pc rx ry) = pc + 8 := by
      simp only [sqcMulPairBlock, slBlockEndPc]
    rw [he] at hb
    have hjal := jalRaS_exec hS.2 r1 im hload (tgtPc := basePc - 88)
      (bv32_jal_rel_even (by omega) (by omega) (by omega))
      (by
        rw [bv32_ofNat_add (by omega : pc + 8 +
          4 < 2 ^ 32)]; exact bv32_even_and_not1 (by omega) (by omega))
    have hsub := sqcAcc_subr_exec hH hge { r1 with ra := BitVec.ofNat 32 (pc + 8 + 4) } im hload
    rw [show pc + 8 + 4 = pc + 12 by omega] at hjal hsub
    dsimp only at hsub
    rw [bv32_even_and_not1 (by omega) (by omega)] at hsub
    refine ⟨?_, hload⟩
    have hcomb := (hb.1.trans hjal).trans hsub
    have htr : ([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)] ++
        [(BitVec.ofNat 32 (pc + 8), none, .pure)]) ++ sqcAccTrace basePc =
        [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
         (BitVec.ofNat 32 (pc + 8), none, .pure)] ++ sqcAccTrace basePc := rfl
    rw [htr] at hcomb
    exact hcomb.conseq (fun _ _ h => h) (fun _ _ ⟨hc0, him0⟩ => ⟨hc0, him0⟩)
  | ocOdd k rx ry =>
    unfold checkSqcStep at hS; simp only [Bool.and_eq_true, beq_iff_eq] at hS
    simp only [sqcStepRegsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hrx : ∀ v, (SRegs.set r .a3 v).get rx = r.get rx := fun v => by
      have hne := reg_bne_true hok.1.1.1.2
      cases rx <;> first | rfl | exact absurd rfl hne
    have hry : ∀ v, (SRegs.set r .a3 v).get ry = r.get ry := fun v => by
      have hne := reg_bne_true hok.1.2
      cases ry <;> first | rfl | exact absurd rfl hne
    let r1 := { r with a3 := r.get rx * r.get ry, a4 := rvMulhu (r.get rx) (r.get ry) }
    have hb := slBlock4S_exec hS.1.1 (r := r) (r' := r1) (im := im) (im' := im)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) hload
      (by simp only [sqcMulPairBlock, SLBlock4PreS, Mini4PreS, and_self])
      (by
        dsimp only [sqcMulPairBlock, evalSLBlock4S, execMini4S, evalBinOp4, r1]; rw [hrx,
          hry]; rfl)
    have he : slBlockEndPc pc (sqcMulPairBlock pc rx ry) = pc + 8 := by
      simp only [sqcMulPairBlock, slBlockEndPc]
    rw [he] at hb
    have hjal := jalRaS_exec hS.1.2 r1 im hload (tgtPc := basePc - 68)
      (bv32_jal_rel_even (by omega) (by omega) (by omega))
      (by
        rw [bv32_ofNat_add (by omega : pc + 8 +
          2 < 2 ^ 32)]; exact bv32_even_and_not1 (by omega) (by omega))
    have hsub := sqcAccOdd_subr_exec hH hge { r1 with ra := BitVec.ofNat 32 (pc + 8 + 2) } im hload
    rw [show pc + 8 + 2 = pc + 10 by omega] at hjal hsub
    dsimp only at hsub
    rw [bv32_even_and_not1 (by omega) (by omega)] at hsub
    let r2 := (sqcStepEval pc (.ocOdd k rx ry) r im).1
    let im2 := (sqcStepEval pc (.ocOdd k rx ry) r im).2
    have hsub' : CoreObsIoExec cid (sqcAccOddTrace basePc)
        (fun c0 im0 => c0 =
          { r1 with ra := BitVec.ofNat 32 (pc + 10) }.toCore (BitVec.ofNat 32 (basePc - 68)) ∧ im0 =
            im)
        (fun c0 im0 => c0 = r2.toCore (BitVec.ofNat 32 (pc + 10)) ∧ im0 = im) :=
      hsub.conseq (fun _ _ h => h) (fun _ _ ⟨hc0, him0⟩ => ⟨hc0, him0⟩)
    have hsw := slBlock4S_exec hS.2 (r := r2) (r' := r2) (im := im) (im' := im2)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 (pc + 10), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4),
        .pure)]) hload
      (by
        simp only [SLBlock4PreS, Mini4PreS, r2, sqcStepEval, SRegs.get, bv32_int64_4k]
        exact ⟨isCoreStackAddr_off hsp.1 (k := k) (by omega), trivial⟩)
      (by
        dsimp only [evalSLBlock4S, execMini4S, r2, im2, sqcStepEval, SRegs.get, SRegs.set]
        simp only [bv32_int64_4k])
    have hesw : slBlockEndPc (pc + 10) [(pc + 10, .sw .a3 .sp (Int64.ofInt (4 * k)),
      2)] = pc + 12 := by
      simp only [slBlockEndPc]
    rw [hesw] at hsw
    refine ⟨?_, hsw.2⟩
    have hcomb := ((hb.1.trans hjal).trans hsub').trans hsw.1
    have htr : (([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)] ++
        [(BitVec.ofNat 32 (pc + 8), none, .pure)]) ++ sqcAccOddTrace basePc) ++
        [(BitVec.ofNat 32 (pc + 10), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4), .pure)] =
        [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
         (BitVec.ofNat 32 (pc + 8), none, .pure)] ++ sqcAccOddTrace basePc ++
        [(BitVec.ofNat 32 (pc + 10), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4), .pure)] := rfl
    rw [htr] at hcomb; exact hcomb
  | ofe k ai =>
    unfold checkSqcStep at hS; simp only [Bool.and_eq_true, beq_iff_eq] at hS
    simp only [sqcStepRegsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hai : ∀ v, (SRegs.set r .a3 v).get ai = r.get ai := fun v => by
      have hne := reg_bne_true hok.1.2
      cases ai <;> first | rfl | exact absurd rfl hne
    let r1 := { r with a3 := r.get ai * r.get ai, a4 := rvMulhu (r.get ai) (r.get ai) }
    have hb := slBlock4S_exec hS.1.1 (r := r) (r' := r1) (im := im) (im' := im)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)]) hload
      (by simp only [sqcMulPairBlock, SLBlock4PreS, Mini4PreS, and_self])
      (by dsimp only [sqcMulPairBlock, evalSLBlock4S, execMini4S, evalBinOp4, r1]; rw [hai]; rfl)
    have he : slBlockEndPc pc (sqcMulPairBlock pc ai ai) = pc + 8 := by
      simp only [sqcMulPairBlock, slBlockEndPc]
    rw [he] at hb
    have hjal := jalRaS_exec hS.1.2 r1 im hload (tgtPc := basePc - 24)
      (bv32_jal_rel_even (by omega) (by omega) (by omega))
      (by
        rw [bv32_ofNat_add (by omega : pc + 8 +
          2 < 2 ^ 32)]; exact bv32_even_and_not1 (by omega) (by omega))
    have hsub := sqcFinEven_subr_exec hH hge { r1 with ra := BitVec.ofNat 32 (pc + 8 + 2) } im hload
    rw [show pc + 8 + 2 = pc + 10 by omega] at hjal hsub
    dsimp only at hsub
    rw [bv32_even_and_not1 (by omega) (by omega)] at hsub
    let r2 := (sqcStepEval pc (.ofe k ai) r im).1
    let im2 := (sqcStepEval pc (.ofe k ai) r im).2
    have hsub' : CoreObsIoExec cid (sqcFinEvenTrace basePc)
        (fun c0 im0 => c0 =
          { r1 with ra := BitVec.ofNat 32 (pc + 10) }.toCore (BitVec.ofNat 32 (basePc - 24)) ∧ im0 =
            im)
        (fun c0 im0 => c0 = r2.toCore (BitVec.ofNat 32 (pc + 10)) ∧ im0 = im) :=
      hsub.conseq (fun _ _ h => h) (fun _ _ ⟨hc0, him0⟩ => ⟨hc0, him0⟩)
    have hsw := slBlock4S_exec hS.2 (r := r2) (r' := r2) (im := im) (im' := im2)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 (pc + 10), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4),
        .pure)]) hload
      (by
        simp only [SLBlock4PreS, Mini4PreS, r2, sqcStepEval, SRegs.get, bv32_int64_4k]
        exact ⟨isCoreStackAddr_off hsp.1 (k := k) (by omega), trivial⟩)
      (by
        dsimp only [evalSLBlock4S, execMini4S, r2, im2, sqcStepEval, SRegs.get, SRegs.set]
        simp only [bv32_int64_4k])
    have hesw : slBlockEndPc (pc + 10) [(pc + 10, .sw .a3 .sp (Int64.ofInt (4 * k)),
      2)] = pc + 12 := by
      simp only [slBlockEndPc]
    rw [hesw] at hsw
    refine ⟨?_, hsw.2⟩
    have hcomb := ((hb.1.trans hjal).trans hsub').trans hsw.1
    have htr : (([(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure)] ++
        [(BitVec.ofNat 32 (pc + 8), none, .pure)]) ++ sqcFinEvenTrace basePc) ++
        [(BitVec.ofNat 32 (pc + 10), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4), .pure)] =
        [(BitVec.ofNat 32 pc, none, .pure), (BitVec.ofNat 32 (pc + 4), none, .pure),
         (BitVec.ofNat 32 (pc + 8), none, .pure)] ++ sqcFinEvenTrace basePc ++
        [(BitVec.ofNat 32 (pc + 10), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4), .pure)] := rfl
    rw [htr] at hcomb; exact hcomb
  | ofo k =>
    unfold checkSqcStep at hS; simp only [Bool.and_eq_true, beq_iff_eq] at hS
    simp only [sqcStepRegsOk, decide_eq_true_eq] at hok
    dsimp only [sqcStepEval, sqcStepTrace, sqcStepSize]
    have hjal := jalRaS_exec hS.1 r im hload (tgtPc := basePc - 48)
      (bv32_jal_rel_even (by omega) (by omega) (by omega))
      (by
        rw [bv32_ofNat_add (by omega : pc +
          2 < 2 ^ 32)]; exact bv32_even_and_not1 (by omega) (by omega))
    have hsub := sqcFinOdd_subr_exec hH hge { r with ra := BitVec.ofNat 32 (pc + 2) } im hload
    dsimp only at hsub
    rw [bv32_even_and_not1 (by omega) (by omega)] at hsub
    let r2 := (sqcStepEval pc (.ofo k) r im).1
    let im2 := (sqcStepEval pc (.ofo k) r im).2
    have hsub' : CoreObsIoExec cid (sqcFinOddTrace basePc)
        (fun c0 im0 => c0 =
          { r with ra := BitVec.ofNat 32 (pc + 2) }.toCore (BitVec.ofNat 32 (basePc - 48)) ∧ im0 =
            im)
        (fun c0 im0 => c0 = r2.toCore (BitVec.ofNat 32 (pc + 2)) ∧ im0 = im) :=
      hsub.conseq (fun _ _ h => h) (fun _ _ ⟨hc0, him0⟩ => ⟨hc0, him0⟩)
    have hsw := slBlock4S_exec hS.2 (r := r2) (r' := r2) (im := im) (im' := im2)
      (pops := []) (pops' := [])
      (tr := [(BitVec.ofNat 32 (pc + 2), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4),
        .pure)]) hload
      (by
        simp only [SLBlock4PreS, Mini4PreS, r2, sqcStepEval, SRegs.get, bv32_int64_4k]
        exact ⟨isCoreStackAddr_off hsp.1 (k := k) (by omega), trivial⟩)
      (by
        dsimp only [evalSLBlock4S, execMini4S, r2, im2, sqcStepEval, SRegs.get, SRegs.set]
        simp only [bv32_int64_4k])
    have hesw : slBlockEndPc (pc + 2) [(pc + 2, .sw .a3 .sp (Int64.ofInt (4 * k)),
      2)] = pc + 4 := by
      simp only [slBlockEndPc]
    rw [hesw] at hsw
    refine ⟨?_, hsw.2⟩
    have hcomb := (hjal.trans hsub').trans hsw.1
    have htr : ([(BitVec.ofNat 32 pc, none, .pure)] ++ sqcFinOddTrace basePc) ++
        [(BitVec.ofNat 32 (pc + 2), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4), .pure)] =
        [(BitVec.ofNat 32 pc, none, .pure)] ++ sqcFinOddTrace basePc ++
        [(BitVec.ofNat 32 (pc + 2), some (true, r.sp + BitVec.ofNat 32 (4 * k), 4), .pure)] := rfl
    rw [htr] at hcomb; exact hcomb

/-- Fold `sqcStepEval` over a list of `SqcStep`s. -/
noncomputable def sqcStepsEval : Nat → List SqcStep → SRegs → Imem → SRegs × Imem
  | _, [], r, im => (r, im)
  | pc, s :: rest, r, im =>
    let (r1, im1) := sqcStepEval pc s r im
    sqcStepsEval (pc + sqcStepSize s) rest r1 im1

def sqcStepsEndPc : Nat → List SqcStep → Nat
  | pc, [] => pc
  | pc, s :: rest => sqcStepsEndPc (pc + sqcStepSize s) rest

private theorem sqcStep_sp_eq (pc : Nat) (s : SqcStep) (r : SRegs) (im : Imem) :
    (sqcStepEval pc s r im).1.sp = r.sp := by
  cases s <;> dsimp only [sqcStepEval, sqcAcc, sqcFinOdd, sqcFinEven] <;> rfl

private theorem sqcStep_size_even (s : SqcStep) : sqcStepSize s % 2 = 0 := by
  cases s <;> simp only [sqcStepSize] <;> decide

private theorem sqcStep_agreeOutside (pc : Nat) (s : SqcStep) (r : SRegs) (im₀ im : Imem)
    (hspAl : r.sp.toNat % 4 = 0) (hspFit : r.sp.toNat + 80 ≤ 0x1000)
    (hok : sqcStepRegsOk s = true)
    (hagr : imemAgreeOutside im₀ im (r.sp.toNat / 4) (r.sp.toNat / 4 + 20)) :
    imemAgreeOutside im₀ (sqcStepEval pc s r im).2 (r.sp.toNat / 4) (r.sp.toNat / 4 + 20) := by
  cases s with
  | cm1 _ _ | noc2 _ _ | c1z _ _ | oc _ _ => exact hagr
  | ocOdd k _ _ | ofe k _ | ofo k =>
    have hk : k < 16 := by
      simp only [sqcStepRegsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      first | exact hok | exact hok.1.1 | exact hok.1.1.1.1
    intro w hw1024 hw
    dsimp only [sqcStepEval]
    have hidx : (r.sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 (r.sp.toNat / 4 + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
      simp only [Nat.shiftRight_eq_div_pow]; omega
    rw [hidx]
    have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (r.sp.toNat / 4 + k) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
          Nat.mod_eq_of_lt (by omega : r.sp.toNat / 4 + k < 2 ^ 10)] at h1
      omega
    have hwr : ∀ v : BitVec 32, (im.writeWord (BitVec.ofNat 10 (r.sp.toNat / 4 + k)) v).readWord
        (BitVec.ofNat 10 w) = im.readWord (BitVec.ofNat 10 w) := fun v => by
      apply WordMem.readWord_writeWord_ne; exact hne.symm
    rw [hwr]
    exact hagr w hw1024 hw

/-- Execute any verified `List SqcStep` from `pc` to `sqcStepsEndPc pc ss`. -/
theorem sqcSteps_exec {cid : CoreId} {basePc : Nat}
    (hH : checkSqcHelpers cid basePc = true)
    (hge : 88 ≤ basePc) (hfitB : basePc < 0x10000) (hevB : basePc % 2 = 0)
    (pc : Nat) (ss : List SqcStep) (r : SRegs) (im₀ im : Imem)
    (hS : checkSqcSteps cid basePc pc ss = true)
    (hok : ss.all sqcStepRegsOk = true)
    (hfitP : sqcStepsEndPc pc ss + 24 < 0x10000) (hevP : pc % 2 = 0)
    (hload : coreImemLoaded cid im)
    (hsp : isCoreStackAddr cid r.sp ∧ r.sp.toNat + 80 ≤ 0x1000)
    (hagr : imemAgreeOutside im₀ im (r.sp.toNat / 4) (r.sp.toNat / 4 + 20)) :
    let (r', im') := sqcStepsEval pc ss r im
    CoreObsIoExec cid (sqcStepsTrace basePc r.sp pc ss)
      (fun c0 im0 => c0 = r.toCore (BitVec.ofNat 32 pc) ∧ im0 = im)
      (fun c0 im0 => c0 = r'.toCore (BitVec.ofNat 32 (sqcStepsEndPc pc ss)) ∧ im0 = im') ∧
    coreImemLoaded cid im' ∧
    imemAgreeOutside im₀ im' (r.sp.toNat / 4) (r.sp.toNat / 4 + 20) := by
  induction ss generalizing pc r im with
  | nil =>
    exact ⟨.nil fun _ _ h => h, hload, hagr⟩
  | cons s rest ih =>
    simp only [checkSqcSteps, Bool.and_eq_true, List.all_cons] at hS hok
    simp only [sqcStepsEndPc] at hfitP
    have hstepLe : pc + 24 ≤ sqcStepsEndPc (pc + sqcStepSize s) rest + 24 := by
      have hmono : ∀ (p : Nat) (l : List SqcStep), p ≤ sqcStepsEndPc p l := by
        intro p l; induction l generalizing p with
        | nil => exact Nat.le_refl _
        | cons x xs ihx => exact Nat.le_trans (Nat.le_add_right _ _) (ihx _)
      have := hmono (pc + sqcStepSize s) rest
      omega
    have h1 := sqcStep_exec hH hS.1 hge hfitB hevB (by omega) hevP r im hload hsp hok.1
    let r1 := (sqcStepEval pc s r im).1
    let im1 := (sqcStepEval pc s r im).2
    have hsp1 : r1.sp = r.sp := sqcStep_sp_eq pc s r im
    have hagr1 : imemAgreeOutside im₀ im1 (r1.sp.toNat / 4) (r1.sp.toNat / 4 + 20) := by
      rw [hsp1]; exact sqcStep_agreeOutside pc s r im₀ im hsp.1.2.2 hsp.2 hok.1 hagr
    have hszEv := sqcStep_size_even s
    have hrest := ih (pc + sqcStepSize s) r1 im1 hS.2 hok.2 hfitP (by omega) h1.2 (hsp1 ▸ hsp) hagr1
    rw [hsp1] at hrest
    exact ⟨h1.1.trans hrest.1, hrest.2.1, hrest.2.2⟩

/-- Helper: step-by-step evaluation of `sqcProgram` matches `combaSqr16 x`! -/
theorem sqcProgram_eval_eq (basePc : Nat) (x : Fe8) (sp1 : BitVec 32)
    (r : SRegs) (im : Imem)
    (hsp : r.sp = sp1) (ha1 : r.a1 = x.l0) (ha2 : r.a2 = x.l1)
    (hs0 : r.s0 = x.l2) (hs1 : r.s1 = x.l3) (hgp : r.gp = x.l4)
    (htp : r.tp = x.l5) (hx26 : r.x26 = x.l6) (hx27 : r.x27 = x.l7)
    (ha0 : r.a0 = rvMulhu x.l0 x.l0) (ha5 : r.a5 = 0#32)
    (ht0 : r.t0 = x.l0 * x.l1) (ht1 : r.t1 = rvMulhu x.l0 x.l1) (ht2 : r.t2 = 0#32) :
    let T := combaSqr16 x
    let (rF, imF) := sqcStepsEval (basePc + 56) sqcProgram r im
    rF.sp = sp1 ∧ rF.a0 + rF.a5 = T.hi.l7 ∧
    imF = ((((((((((((((im.writeWord ((sp1 + 4#32).extractLsb' 2 10) T.lo.l1)
      |>.writeWord ((sp1 + 8#32).extractLsb' 2 10) T.lo.l2)
      |>.writeWord ((sp1 + 12#32).extractLsb' 2 10) T.lo.l3)
      |>.writeWord ((sp1 + 16#32).extractLsb' 2 10) T.lo.l4)
      |>.writeWord ((sp1 + 20#32).extractLsb' 2 10) T.lo.l5)
      |>.writeWord ((sp1 + 24#32).extractLsb' 2 10) T.lo.l6)
      |>.writeWord ((sp1 + 28#32).extractLsb' 2 10) T.lo.l7)
      |>.writeWord ((sp1 + 32#32).extractLsb' 2 10) T.hi.l0)
      |>.writeWord ((sp1 + 36#32).extractLsb' 2 10) T.hi.l1)
      |>.writeWord ((sp1 + 40#32).extractLsb' 2 10) T.hi.l2)
      |>.writeWord ((sp1 + 44#32).extractLsb' 2 10) T.hi.l3)
      |>.writeWord ((sp1 + 48#32).extractLsb' 2 10) T.hi.l4)
      |>.writeWord ((sp1 + 52#32).extractLsb' 2 10) T.hi.l5)
      |>.writeWord ((sp1 + 56#32).extractLsb' 2 10) T.hi.l6) := by
  let w0 := x.l0 * x.l0; let a0_0 := rvMulhu x.l0 x.l0
  let t0_1 := x.l0 * x.l1; let t1_1 := rvMulhu x.l0 x.l1
  obtain ⟨w1, a0_1, hf1⟩ : ∃ w a, sqcFinOdd t0_1 a0_0 0#32 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_2, t1_2, t2_2, ha2e⟩ : ∃ a b c,
    sqcAcc t1_1 0#32 0#32 (x.l0 * x.l2) (rvMulhu x.l0 x.l2) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w2, a0_2, a5_2, hf2⟩ : ∃ w a b,
    sqcFinEven t0_2 a0_1 (x.l1 * x.l1) (rvMulhu x.l1 x.l1) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_3a, t1_3a, t2_3a, ha3a⟩ : ∃ a b c,
    sqcAcc t1_2 0#32 0#32 (x.l0 * x.l3) (rvMulhu x.l0 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_3, t1_3, t2_3, ha3⟩ : ∃ a b c,
    sqcAcc t0_3a t1_3a 0#32 (x.l1 * x.l2) (rvMulhu x.l1 x.l2) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w3, a0_3, hf3⟩ : ∃ w a, sqcFinOdd t0_3 a0_2 a5_2 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_4a, t1_4a, t2_4a, ha4a⟩ : ∃ a b c,
    sqcAcc t1_3 t2_3 0#32 (x.l0 * x.l4) (rvMulhu x.l0 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_4, t1_4, t2_4, ha4⟩ : ∃ a b c,
    sqcAcc t0_4a t1_4a t2_4a (x.l1 * x.l3) (rvMulhu x.l1 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w4, a0_4, a5_4, hf4⟩ : ∃ w a b,
    sqcFinEven t0_4 a0_3 (x.l2 * x.l2) (rvMulhu x.l2 x.l2) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5a, t1_5a, t2_5a, ha5a⟩ : ∃ a b c,
    sqcAcc t1_4 t2_4 0#32 (x.l0 * x.l5) (rvMulhu x.l0 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5b, t1_5b, t2_5b, ha5b⟩ : ∃ a b c,
    sqcAcc t0_5a t1_5a t2_5a (x.l1 * x.l4) (rvMulhu x.l1 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_5, t1_5, t2_5, ha5e⟩ : ∃ a b c,
    sqcAcc t0_5b t1_5b t2_5b (x.l2 * x.l3) (rvMulhu x.l2 x.l3) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w5, a0_5, hf5⟩ : ∃ w a, sqcFinOdd t0_5 a0_4 a5_4 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_6a, t1_6a, t2_6a, ha6a⟩ : ∃ a b c,
    sqcAcc t1_5 t2_5 0#32 (x.l0 * x.l6) (rvMulhu x.l0 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_6b, t1_6b, t2_6b, ha6b⟩ : ∃ a b c,
    sqcAcc t0_6a t1_6a t2_6a (x.l1 * x.l5) (rvMulhu x.l1 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_6, t1_6, t2_6, ha6⟩ : ∃ a b c,
    sqcAcc t0_6b t1_6b t2_6b (x.l2 * x.l4) (rvMulhu x.l2 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w6, a0_6, a5_6, hf6⟩ : ∃ w a b,
    sqcFinEven t0_6 a0_5 (x.l3 * x.l3) (rvMulhu x.l3 x.l3) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7a, t1_7a, t2_7a, ha7a⟩ : ∃ a b c,
    sqcAcc t1_6 t2_6 0#32 (x.l0 * x.l7) (rvMulhu x.l0 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7b, t1_7b, t2_7b, ha7b⟩ : ∃ a b c,
    sqcAcc t0_7a t1_7a t2_7a (x.l1 * x.l6) (rvMulhu x.l1 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7c, t1_7c, t2_7c, ha7c⟩ : ∃ a b c,
    sqcAcc t0_7b t1_7b t2_7b (x.l2 * x.l5) (rvMulhu x.l2 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_7, t1_7, t2_7, ha7⟩ : ∃ a b c,
    sqcAcc t0_7c t1_7c t2_7c (x.l3 * x.l4) (rvMulhu x.l3 x.l4) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w7, a0_7, hf7⟩ : ∃ w a, sqcFinOdd t0_7 a0_6 a5_6 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_8a, t1_8a, t2_8a, ha8a⟩ : ∃ a b c,
    sqcAcc t1_7 t2_7 0#32 (x.l1 * x.l7) (rvMulhu x.l1 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_8b, t1_8b, t2_8b, ha8b⟩ : ∃ a b c,
    sqcAcc t0_8a t1_8a t2_8a (x.l2 * x.l6) (rvMulhu x.l2 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_8, t1_8, t2_8, ha8⟩ : ∃ a b c,
    sqcAcc t0_8b t1_8b t2_8b (x.l3 * x.l5) (rvMulhu x.l3 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w8, a0_8, a5_8, hf8⟩ : ∃ w a b,
    sqcFinEven t0_8 a0_7 (x.l4 * x.l4) (rvMulhu x.l4 x.l4) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9a, t1_9a, t2_9a, ha9a⟩ : ∃ a b c,
    sqcAcc t1_8 t2_8 0#32 (x.l2 * x.l7) (rvMulhu x.l2 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9b, t1_9b, t2_9b, ha9b⟩ : ∃ a b c,
    sqcAcc t0_9a t1_9a t2_9a (x.l3 * x.l6) (rvMulhu x.l3 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_9, t1_9, t2_9, ha9⟩ : ∃ a b c,
    sqcAcc t0_9b t1_9b t2_9b (x.l4 * x.l5) (rvMulhu x.l4 x.l5) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w9, a0_9, hf9⟩ : ∃ w a, sqcFinOdd t0_9 a0_8 a5_8 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_10a, t1_10a, t2_10a, ha10a⟩ : ∃ a b c,
    sqcAcc t1_9 t2_9 0#32 (x.l3 * x.l7) (rvMulhu x.l3 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_10, t1_10, t2_10, ha10⟩ : ∃ a b c,
    sqcAcc t0_10a t1_10a t2_10a (x.l4 * x.l6) (rvMulhu x.l4 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w10, a0_10, a5_10, hf10⟩ : ∃ w a b,
    sqcFinEven t0_10 a0_9 (x.l5 * x.l5) (rvMulhu x.l5 x.l5) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_11a, t1_11a, t2_11a, ha11a⟩ : ∃ a b c,
    sqcAcc t1_10 t2_10 0#32 (x.l4 * x.l7) (rvMulhu x.l4 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_11, t1_11, t2_11, ha11⟩ : ∃ a b c,
    sqcAcc t0_11a t1_11a t2_11a (x.l5 * x.l6) (rvMulhu x.l5 x.l6) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w11, a0_11, hf11⟩ : ∃ w a, sqcFinOdd t0_11 a0_10 a5_10 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨t0_12, t1_12, t2_12, ha12⟩ : ∃ a b c,
    sqcAcc t1_11 t2_11 0#32 (x.l5 * x.l7) (rvMulhu x.l5 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w12, a0_12, a5_12, hf12⟩ : ∃ w a b,
    sqcFinEven t0_12 a0_11 (x.l6 * x.l6) (rvMulhu x.l6 x.l6) = (w, a, b) := ⟨_, _, _, rfl⟩
  obtain ⟨t0_13, t1_13, t2_13, ha13⟩ : ∃ a b c,
    sqcAcc t1_12 0#32 0#32 (x.l6 * x.l7) (rvMulhu x.l6 x.l7) = (a, b, c) := ⟨_, _, _, rfl⟩
  obtain ⟨w13, a0_13, hf13⟩ : ∃ w a, sqcFinOdd t0_13 a0_12 a5_12 = (w, a) := ⟨_, _, rfl⟩
  obtain ⟨w14, a0_14, a5_14, hf14⟩ : ∃ w a b,
    sqcFinEven t1_13 a0_13 (x.l7 * x.l7) (rvMulhu x.l7 x.l7) = (w, a, b) := ⟨_, _, _, rfl⟩
  have hcm1 : ∀ {t0 t1 lo hi a b c : BitVec 32}, sqcAcc t0 t1 0#32 lo hi = (a, b, c) →
      t0 + lo = a ∧ t1 + (hi + if (t0 + lo).ult lo then 1#32 else 0#32) = b ∧
      (if (t1 + (hi + if (t0 + lo).ult lo then 1#32 else 0#32)).ult
        (hi + if (t0 + lo).ult lo then 1#32 else 0#32) then 1#32 else 0#32) = c := by
    intro t0 t1 lo hi a b c h
    unfold sqcAcc at h; simp only [BitVec.zero_add, Prod.mk.injEq] at h; exact h
  have hc1z : ∀ {t0 lo hi a b c : BitVec 32}, sqcAcc t0 0#32 0#32 lo hi = (a, b, c) →
      t0 + lo = a ∧ hi + (if (t0 + lo).ult lo then 1#32 else 0#32) = b := by
    intro t0 lo hi a b c h
    unfold sqcAcc at h; simp only [BitVec.zero_add, Prod.mk.injEq] at h; exact ⟨h.1, h.2.1⟩
  have hoc : ∀ {t0 t1 t2 lo hi a b c : BitVec 32}, sqcAcc t0 t1 t2 lo hi = (a, b, c) →
      t0 + lo = a ∧ t1 + (hi + if (t0 + lo).ult lo then 1#32 else 0#32) = b ∧
      t2 + (if (t1 + (hi + if (t0 + lo).ult lo then 1#32 else 0#32)).ult
        (hi + if (t0 + lo).ult lo then 1#32 else 0#32) then 1#32 else 0#32) = c := by
    intro t0 t1 t2 lo hi a b c h
    unfold sqcAcc at h; simp only [Prod.mk.injEq] at h; exact h
  have hSqrEq : combaSqr16 x =
      Fe16.mk (Fe8.mk w0 w1 w2 w3 w4 w5 w6 w7) (Fe8.mk w8 w9 w10 w11 w12 w13 w14 (a0_14 +
        a5_14)) := by
    unfold combaSqr16
    rw [hf1, sqcB2_mk, ha2e, sqcB3_mk, hf2, sqcB3_mk,
        ha3a, sqcB3_mk, ha3, sqcB3_mk, hf3, sqcB2_mk,
        ha4a, sqcB3_mk, ha4, sqcB3_mk, hf4, sqcB3_mk,
        ha5a, sqcB3_mk, ha5b, sqcB3_mk, ha5e, sqcB3_mk, hf5, sqcB2_mk,
        ha6a, sqcB3_mk, ha6b, sqcB3_mk, ha6, sqcB3_mk, hf6, sqcB3_mk,
        ha7a, sqcB3_mk, ha7b, sqcB3_mk, ha7c, sqcB3_mk, ha7, sqcB3_mk, hf7, sqcB2_mk,
        ha8a, sqcB3_mk, ha8b, sqcB3_mk, ha8, sqcB3_mk, hf8, sqcB3_mk,
        ha9a, sqcB3_mk, ha9b, sqcB3_mk, ha9, sqcB3_mk, hf9, sqcB2_mk,
        ha10a, sqcB3_mk, ha10, sqcB3_mk, hf10, sqcB3_mk,
        ha11a, sqcB3_mk, ha11, sqcB3_mk, hf11, sqcB2_mk,
        ha12, sqcB3_mk, hf12, sqcB3_mk, ha13, sqcB3_mk, hf13, sqcB2_mk,
        hf14, sqcB3_mk]
  let mkR (ra' t0' t1' t2' a0' a3' a4' a5' : BitVec 32) : SRegs :=
    ⟨ra', sp1, x.l4, x.l5, t0', t1', t2', x.l2, x.l3, a0', x.l0, x.l1, a3', a4', a5', x.l6, x.l7⟩
  let P (res : SRegs × Imem) : Prop :=
    res.1.sp = sp1 ∧ res.1.a0 + res.1.a5 = a0_14 + a5_14 ∧
    res.2 = ((((((((((((((im.writeWord ((sp1 + 4#32).extractLsb' 2 10) w1)
      |>.writeWord ((sp1 + 8#32).extractLsb' 2 10) w2)
      |>.writeWord ((sp1 + 12#32).extractLsb' 2 10) w3)
      |>.writeWord ((sp1 + 16#32).extractLsb' 2 10) w4)
      |>.writeWord ((sp1 + 20#32).extractLsb' 2 10) w5)
      |>.writeWord ((sp1 + 24#32).extractLsb' 2 10) w6)
      |>.writeWord ((sp1 + 28#32).extractLsb' 2 10) w7)
      |>.writeWord ((sp1 + 32#32).extractLsb' 2 10) w8)
      |>.writeWord ((sp1 + 36#32).extractLsb' 2 10) w9)
      |>.writeWord ((sp1 + 40#32).extractLsb' 2 10) w10)
      |>.writeWord ((sp1 + 44#32).extractLsb' 2 10) w11)
      |>.writeWord ((sp1 + 48#32).extractLsb' 2 10) w12)
      |>.writeWord ((sp1 + 52#32).extractLsb' 2 10) w13)
      |>.writeWord ((sp1 + 56#32).extractLsb' 2 10) w14)
  have step_ofo : ∀ {pc k : Nat} {rest : List SqcStep}
    {ra' t0' t1' t2' a0' a3' a4' a5' w a0'' : BitVec 32} {im' : Imem},
      sqcFinOdd t0' a0' a5' = (w, a0'') →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' t1' t2' t2' a0'' a3'' a4'' a5')
        (im'.writeWord ((sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) w))) →
      P (sqcStepsEval pc (.ofo k :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro pc k rest ra' t0' t1' t2' a0' a3' a4' a5' w a0'' im' h hk
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize, mkR]; rw [h]; exact hk _ _ _ _
  have step_ofe : ∀ (ai : Reg) (va : BitVec 32) {pc k : Nat} {rest : List SqcStep}
      {ra' t0' t1' t2' a0' a3' a4' a5' w a0'' a5'' : BitVec 32} {im' : Imem},
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get ai = va →
      sqcFinEven t0' a0' (va * va) (rvMulhu va va) = (w, a0'', a5'') →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' t1' t2' t2' a0'' a3'' a4'' a5'')
        (im'.writeWord ((sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) w))) →
      P (sqcStepsEval pc (.ofe k ai :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro ai va pc k rest ra' t0' t1' t2' a0' a3' a4' a5' w a0'' a5'' im' hai h hk
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize]; rw [hai, h]; exact hk _ _ _ _
  have step_ocOdd : ∀ (rx ry : Reg) (vx vy : BitVec 32) {pc k : Nat} {rest : List SqcStep}
      {ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc w a0'' : BitVec 32} {im' : Imem},
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get rx = vx →
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get ry = vy →
      sqcAcc t0' t1' t2' (vx * vy) (rvMulhu vx vy) = (ta, tb, tc) →
      sqcFinOdd ta a0' a5' = (w, a0'') →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' tb tc tc a0'' a3'' a4'' a5')
        (im'.writeWord ((sp1 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) w))) →
      P (sqcStepsEval pc (.ocOdd k rx ry :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro rx ry vx vy pc k rest ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc w a0'' im' hrx hry h1 h2 hk
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize]; rw [hrx, hry, h1]; dsimp only; rw [h2]
    exact hk _ _ _ _
  have step_cm1 : ∀ (rx ry : Reg) (vx vy : BitVec 32) {pc : Nat} {rest : List SqcStep}
      {ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc : BitVec 32} {im' : Imem},
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get rx = vx →
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get ry = vy →
      sqcAcc t0' t1' 0#32 (vx * vy) (rvMulhu vx vy) = (ta, tb, tc) →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' ta tb tc a0' a3'' a4'' a5') im')) →
      P (sqcStepsEval pc (.cm1 rx ry :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro rx ry vx vy pc rest ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc im' hrx hry h hk
    have ⟨h1, h2, h3⟩ := hcm1 h
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize]; rw [hrx, hry, h3, h2, h1]; exact hk _ _ _ _
  have step_noc2 : ∀ (rx ry : Reg) (vx vy : BitVec 32) {pc : Nat} {rest : List SqcStep}
      {ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc : BitVec 32} {im' : Imem},
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get rx = vx →
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get ry = vy →
      sqcAcc t0' t1' 0#32 (vx * vy) (rvMulhu vx vy) = (ta, tb, tc) →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' ta tb t2' a0' a3'' a4'' a5') im')) →
      P (sqcStepsEval pc (.noc2 rx ry :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro rx ry vx vy pc rest ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc im' hrx hry h hk
    have ⟨h1, h2, _⟩ := hcm1 h
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize]; rw [hrx, hry, h2, h1]; exact hk _ _ _ _
  have step_c1z : ∀ (rx ry : Reg) (vx vy : BitVec 32) {pc : Nat} {rest : List SqcStep}
      {ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc : BitVec 32} {im' : Imem},
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get rx = vx →
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get ry = vy →
      sqcAcc t0' 0#32 0#32 (vx * vy) (rvMulhu vx vy) = (ta, tb, tc) →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' ta tb t2' a0' a3'' a4'' a5') im')) →
      P (sqcStepsEval pc (.c1z rx ry :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro rx ry vx vy pc rest ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc im' hrx hry h hk
    have ⟨h1, h2⟩ := hc1z h
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize]; rw [hrx, hry, h2, h1]; exact hk _ _ _ _
  have step_oc : ∀ (rx ry : Reg) (vx vy : BitVec 32) {pc : Nat} {rest : List SqcStep}
      {ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc : BitVec 32} {im' : Imem},
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get rx = vx →
      (mkR ra' t0' t1' t2' a0' a3' a4' a5').get ry = vy →
      sqcAcc t0' t1' t2' (vx * vy) (rvMulhu vx vy) = (ta, tb, tc) →
      (∀ pc' ra'' a3'' a4'', P (sqcStepsEval pc' rest (mkR ra'' ta tb tc a0' a3'' a4'' a5') im')) →
      P (sqcStepsEval pc (.oc rx ry :: rest) (mkR ra' t0' t1' t2' a0' a3' a4' a5') im') := by
    intro rx ry vx vy pc rest ra' t0' t1' t2' a0' a3' a4' a5' ta tb tc im' hrx hry h hk
    have ⟨h1, h2, h3⟩ := hoc h
    dsimp only [sqcStepsEval, sqcStepEval, sqcStepSize]; rw [hrx, hry, h3, h2, h1]; exact hk _ _ _ _
  have hrEq : r = mkR r.ra t0_1 t1_1 0#32 a0_0 r.a3 r.a4 0#32 := by
    cases r; dsimp only at hsp ha1 ha2 hs0 hs1 hgp htp hx26 hx27 ha0 ha5 ht0 ht1 ht2
    subst hsp ha1 ha2 hs0 hs1 hgp htp hx26 hx27 ha0 ha5 ht0 ht1 ht2; rfl
  have hMain : P (sqcStepsEval (basePc +
    56) sqcProgram (mkR r.ra t0_1 t1_1 0#32 a0_0 r.a3 r.a4 0#32) im) := by
    refine step_ofo hf1 fun _ _ _ _ => ?_
    refine step_noc2 .a1 .s0 x.l0 x.l2 rfl rfl ha2e fun _ _ _ _ => ?_
    refine step_ofe .a2 x.l1 rfl hf2 fun _ _ _ _ => ?_
    refine step_c1z .a1 .s1 x.l0 x.l3 rfl rfl ha3a fun _ _ _ _ => ?_
    refine step_cm1 .a2 .s0 x.l1 x.l2 rfl rfl ha3 fun _ _ _ _ => ?_
    refine step_ofo hf3 fun _ _ _ _ => ?_
    refine step_cm1 .a1 .gp x.l0 x.l4 rfl rfl ha4a fun _ _ _ _ => ?_
    refine step_oc .a2 .s1 x.l1 x.l3 rfl rfl ha4 fun _ _ _ _ => ?_
    refine step_ofe .s0 x.l2 rfl hf4 fun _ _ _ _ => ?_
    refine step_cm1 .a1 .tp x.l0 x.l5 rfl rfl ha5a fun _ _ _ _ => ?_
    refine step_oc .a2 .gp x.l1 x.l4 rfl rfl ha5b fun _ _ _ _ => ?_
    refine step_ocOdd .s0 .s1 x.l2 x.l3 rfl rfl ha5e hf5 fun _ _ _ _ => ?_
    refine step_cm1 .a1 .x26 x.l0 x.l6 rfl rfl ha6a fun _ _ _ _ => ?_
    refine step_oc .a2 .tp x.l1 x.l5 rfl rfl ha6b fun _ _ _ _ => ?_
    refine step_oc .s0 .gp x.l2 x.l4 rfl rfl ha6 fun _ _ _ _ => ?_
    refine step_ofe .s1 x.l3 rfl hf6 fun _ _ _ _ => ?_
    refine step_cm1 .a1 .x27 x.l0 x.l7 rfl rfl ha7a fun _ _ _ _ => ?_
    refine step_oc .a2 .x26 x.l1 x.l6 rfl rfl ha7b fun _ _ _ _ => ?_
    refine step_oc .s0 .tp x.l2 x.l5 rfl rfl ha7c fun _ _ _ _ => ?_
    refine step_ocOdd .s1 .gp x.l3 x.l4 rfl rfl ha7 hf7 fun _ _ _ _ => ?_
    refine step_cm1 .a2 .x27 x.l1 x.l7 rfl rfl ha8a fun _ _ _ _ => ?_
    refine step_oc .s0 .x26 x.l2 x.l6 rfl rfl ha8b fun _ _ _ _ => ?_
    refine step_oc .s1 .tp x.l3 x.l5 rfl rfl ha8 fun _ _ _ _ => ?_
    refine step_ofe .gp x.l4 rfl hf8 fun _ _ _ _ => ?_
    refine step_cm1 .s0 .x27 x.l2 x.l7 rfl rfl ha9a fun _ _ _ _ => ?_
    refine step_oc .s1 .x26 x.l3 x.l6 rfl rfl ha9b fun _ _ _ _ => ?_
    refine step_ocOdd .gp .tp x.l4 x.l5 rfl rfl ha9 hf9 fun _ _ _ _ => ?_
    refine step_cm1 .s1 .x27 x.l3 x.l7 rfl rfl ha10a fun _ _ _ _ => ?_
    refine step_oc .gp .x26 x.l4 x.l6 rfl rfl ha10 fun _ _ _ _ => ?_
    refine step_ofe .tp x.l5 rfl hf10 fun _ _ _ _ => ?_
    refine step_cm1 .gp .x27 x.l4 x.l7 rfl rfl ha11a fun _ _ _ _ => ?_
    refine step_ocOdd .tp .x26 x.l5 x.l6 rfl rfl ha11 hf11 fun _ _ _ _ => ?_
    refine step_noc2 .tp .x27 x.l5 x.l7 rfl rfl ha12 fun _ _ _ _ => ?_
    refine step_ofe .x26 x.l6 rfl hf12 fun _ _ _ _ => ?_
    refine step_c1z .x26 .x27 x.l6 x.l7 rfl rfl ha13 fun _ _ _ _ => ?_
    refine step_ofo hf13 fun _ _ _ _ => ?_
    refine step_ofe .x27 x.l7 rfl hf14 fun _ _ _ _ => ?_
    exact ⟨rfl, rfl, rfl⟩
  dsimp only; rw [hSqrEq, hrEq]; exact hMain


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
