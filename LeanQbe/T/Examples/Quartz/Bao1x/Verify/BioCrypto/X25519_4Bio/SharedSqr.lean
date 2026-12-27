/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath2
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Shared 4-Core `fe_sqr` Comba Body Kernel (`X25519_4Bio.SharedSqr`)

Zero-Kraken-TCB verified `CoreIoExec` specification for the 393-instruction (1,264-byte) rotating
Comba squaring body shared byte-for-byte across **all 4 cores**:
- Core 0: `0x0558 .. 0x0a48`
- Core 1: `0x06b4 .. 0x0ba4`
- Core 2: `0x07a4 .. 0x0c94`
- Core 3: `0x098c .. 0x0e7c`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord getSReg setSReg)

/-! ## 1. Public Trace & Configuration (All 4 Cores) -/

@[expose] public section

/-- Entry PC of the shared 393-instruction `fe_sqr` Comba body on core `cid`. -/
def feSqrBodyBase (cid : CoreId) : Nat :=
  match cid.val with
  | 0 => 0x0558
  | 1 => 0x06b4
  | 2 => 0x07a4
  | _ => 0x098c

/-- Instruction byte-size list of one `SqrStep` template kind. -/
def sqrStepSizes : Nat → List Nat
  | 0 => [4, 4, 2, 2, 4, 4, 2, 2]                     -- init (8, 24B)
  | 1 => [4, 2, 2, 2, 2, 4, 4]                        -- finOdd (7, 20B)
  | 2 => [4, 4, 4, 2, 2, 2, 2, 4, 2, 2, 4, 4, 4]      -- finEven (13, 40B)
  | 3 => [4, 4, 2, 2, 4, 4]                           -- cmacNoC2 (6, 20B)
  | 4 => [4, 4, 4, 4, 4]                              -- cmacC1z (5, 20B)
  | 5 => [4, 4, 2, 2, 4, 4, 4, 4, 4]                  -- cmacFirst (9, 32B)
  | 6 => [4, 4, 2, 2, 4, 4, 2, 2, 4, 4]               -- cmac (10, 32B)
  | _ => [4, 4, 4, 2, 2, 2, 2, 4, 2, 2, 4, 4, 2, 2, 4]-- tail1415 (15, 44B)

/-- Running offsets from a size list starting at `pc`. -/
def sizesToPcs (pc : Nat) : List Nat → List Nat
  | [] => []
  | sz :: rest => pc :: sizesToPcs (pc + sz) rest

/-- Template kind sequence for the 42 micro-blocks (393 insns total) of `fe_sqr` body. -/
def feSqrBodyKinds : List Nat :=
  [0, 1, 3, 2, 4, 5, 1, 5, 6, 2, 5, 6, 6, 1, 5, 6, 6, 2, 5, 6, 6, 6, 1,
   5, 6, 6, 2, 5, 6, 6, 1, 5, 6, 2, 5, 6, 1, 3, 2, 4, 1, 7]

/-- Exact 393-instruction pure IO trace of the shared `fe_sqr` Comba body at `base`. -/
def feSqrBodyTr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  (sizesToPcs base (feSqrBodyKinds.flatMap sqrStepSizes)).map (fun p => (BitVec.ofNat 32 p, .pure))

end

/-! ## 2. Parametric Micro-Template AST & Pure Evaluator -/

private def rotRegs : Fin 3 → Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | 0 => (.x5, .x6, .x7)
  | 1 => (.x6, .x7, .x5)
  | 2 => (.x7, .x5, .x6)

private def limbReg : Fin 8 → Kraken.RISCV.Reg
  | 0 => .x11
  | 1 => .x12
  | 2 => .x8
  | 3 => .x9
  | 4 => .x3
  | 5 => .x4
  | 6 => .x26
  | 7 => .x27

private inductive SqrStep where
  | init
  | finOddMem (rot : Fin 3) (slot : Nat)
  | finOddX9 (rot : Fin 3)
  | finEvenMem (rot : Fin 3) (diag : Fin 8) (slot : Nat)
  | finEvenX3 (rot : Fin 3) (diag : Fin 8)
  | cmacNoC2 (rot : Fin 3) (ra rb : Fin 8)
  | cmacC1z (rot : Fin 3) (ra rb : Fin 8)
  | cmacFirst (rot : Fin 3) (ra rb : Fin 8)
  | cmac (rot : Fin 3) (ra rb : Fin 8)
  | tail1415
  deriving DecidableEq, Repr

private def SqrStep.kind : SqrStep → Nat
  | .init => 0
  | .finOddMem _ _ | .finOddX9 _ => 1
  | .finEvenMem _ _ _ | .finEvenX3 _ _ => 2
  | .cmacNoC2 _ _ _ => 3
  | .cmacC1z _ _ _ => 4
  | .cmacFirst _ _ _ => 5
  | .cmac _ _ _ => 6
  | .tail1415 => 7

private def SqrStep.bytes (s : SqrStep) : Nat :=
  (sqrStepSizes s.kind).foldl (· + ·) 0

private def SqrStep.ops (pc : Nat) : SqrStep → List (Nat × MiniOp4 × Nat)
  | .init =>
    [(pc, .bin .mul .x13 .x11 .x11, 4), (pc + 4, .bin .mulhu .x1 .x11 .x11, 4),
     (pc + 8, .sw .x13 .x2 0, 2), (pc + 10, .imm .addi .x10 .x0 0, 2),
     (pc + 12, .bin .mul .x5 .x11 .x12, 4), (pc + 16, .bin .mulhu .x6 .x11 .x12, 4),
     (pc + 20, .imm .addi .x7 .x0 0, 2), (pc + 22, .nop, 2)]
  | .finOddMem rot slot =>
    let (c0, _, _) := rotRegs rot
    [(pc, .imm .srli .x13 c0 31, 4), (pc + 4, .imm .slli c0 c0 1, 2),
     (pc + 6, .bin .add c0 c0 .x10, 2), (pc + 8, .bin .add .x10 .x0 .x13, 2),
     (pc + 10, .bin .add c0 c0 .x1, 2), (pc + 12, .bin .sltu .x1 c0 .x1, 4),
     (pc + 16, .sw c0 .x2 (Int64.ofNat (4 * slot)), 4)]
  | .finOddX9 rot =>
    let (c0, _, _) := rotRegs rot
    [(pc, .imm .srli .x13 c0 31, 4), (pc + 4, .imm .slli c0 c0 1, 2),
     (pc + 6, .bin .add c0 c0 .x10, 2), (pc + 8, .bin .add .x10 .x0 .x13, 2),
     (pc + 10, .bin .add c0 c0 .x1, 2), (pc + 12, .bin .sltu .x1 c0 .x1, 4),
     (pc + 16, .imm .addi .x9 c0 0, 4)]
  | .finEvenMem rot diag slot =>
    let (c0, _, _) := rotRegs rot
    let d := limbReg diag
    [(pc, .bin .mul .x14 d d, 4), (pc + 4, .bin .mulhu .x15 d d, 4),
     (pc + 8, .imm .srli .x13 c0 31, 4), (pc + 12, .imm .slli c0 c0 1, 2),
     (pc + 14, .bin .add c0 c0 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
     (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
     (pc + 24, .bin .add .x14 .x14 c0, 2), (pc + 26, .sw .x14 .x2 (Int64.ofNat (4 * slot)), 2),
     (pc + 28, .bin .sltu c0 .x14 c0, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
     (pc + 36, .bin .add .x1 .x1 c0, 4)]
  | .finEvenX3 rot diag =>
    let (c0, _, _) := rotRegs rot
    let d := limbReg diag
    [(pc, .bin .mul .x14 d d, 4), (pc + 4, .bin .mulhu .x15 d d, 4),
     (pc + 8, .imm .srli .x13 c0 31, 4), (pc + 12, .imm .slli c0 c0 1, 2),
     (pc + 14, .bin .add c0 c0 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
     (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
     (pc + 24, .bin .add .x14 .x14 c0, 2), (pc + 26, .bin .add .x3 .x0 .x14, 2),
     (pc + 28, .bin .sltu c0 .x14 c0, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
     (pc + 36, .bin .add .x1 .x1 c0, 4)]
  | .cmacNoC2 rot ra rb =>
    let (c0, c1, _) := rotRegs rot
    let a := limbReg ra; let b := limbReg rb
    [(pc, .bin .mul .x13 a b, 4), (pc + 4, .bin .mulhu .x14 a b, 4),
     (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
     (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .add c1 c1 .x15, 4)]
  | .cmacC1z rot ra rb =>
    let (c0, c1, _) := rotRegs rot
    let a := limbReg ra; let b := limbReg rb
    [(pc, .bin .mul .x13 a b, 4), (pc + 4, .bin .mulhu c1 a b, 4),
     (pc + 8, .bin .add c0 c0 .x13, 4), (pc + 12, .bin .sltu .x15 c0 .x13, 4),
     (pc + 16, .bin .add c1 c1 .x15, 4)]
  | .cmacFirst rot ra rb =>
    let (c0, c1, c2) := rotRegs rot
    let a := limbReg ra; let b := limbReg rb
    [(pc, .bin .mul .x13 a b, 4), (pc + 4, .bin .mulhu .x14 a b, 4),
     (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
     (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
     (pc + 20, .bin .add c1 c1 .x15, 4), (pc + 24, .bin .sltu .x14 c1 .x15, 4),
     (pc + 28, .bin .add c2 .x13 .x14, 4)]
  | .cmac rot ra rb =>
    let (c0, c1, c2) := rotRegs rot
    let a := limbReg ra; let b := limbReg rb
    [(pc, .bin .mul .x13 a b, 4), (pc + 4, .bin .mulhu .x14 a b, 4),
     (pc + 8, .bin .add c0 c0 .x13, 2), (pc + 10, .bin .add c1 c1 .x14, 2),
     (pc + 12, .bin .sltu .x15 c0 .x13, 4), (pc + 16, .bin .sltu .x13 c1 .x14, 4),
     (pc + 20, .bin .add c1 c1 .x15, 2), (pc + 22, .bin .add c2 c2 .x13, 2),
     (pc + 24, .bin .sltu .x14 c1 .x15, 4), (pc + 28, .bin .add c2 c2 .x14, 4)]
  | .tail1415 =>
    [(pc, .bin .mul .x14 .x27 .x27, 4), (pc + 4, .bin .mulhu .x15 .x27 .x27, 4),
     (pc + 8, .imm .srli .x13 .x6 31, 4), (pc + 12, .imm .slli .x6 .x6 1, 2),
     (pc + 14, .bin .add .x6 .x6 .x10, 2), (pc + 16, .bin .add .x10 .x0 .x13, 2),
     (pc + 18, .bin .add .x14 .x14 .x1, 2), (pc + 20, .bin .sltu .x13 .x14 .x1, 4),
     (pc + 24, .bin .add .x14 .x14 .x6, 2), (pc + 26, .bin .add .x27 .x0 .x9, 2),
     (pc + 28, .bin .sltu .x6 .x14 .x6, 4), (pc + 32, .bin .add .x1 .x15 .x13, 4),
     (pc + 36, .bin .add .x1 .x1 .x6, 2), (pc + 38, .bin .add .x6 .x0 .x14, 2),
     (pc + 40, .bin .add .x13 .x1 .x10, 4)]

/-- Exact 42-step program of the shared 393-instruction `fe_sqr` Comba body. -/
private def sqrBodyProg : List SqrStep :=
  [.init,
   .finOddMem 0 1,
   .cmacNoC2 1 0 2, .finEvenMem 1 1 2,
   .cmacC1z 2 0 3, .cmacFirst 2 1 2, .finOddMem 2 3,
   .cmacFirst 0 0 4, .cmac 0 1 3, .finEvenMem 0 2 4,
   .cmacFirst 1 0 5, .cmac 1 1 4, .cmac 1 2 3, .finOddMem 1 5,
   .cmacFirst 2 0 6, .cmac 2 1 5, .cmac 2 2 4, .finEvenMem 2 3 6,
   .cmacFirst 0 0 7, .cmac 0 1 6, .cmac 0 2 5, .cmac 0 3 4, .finOddMem 0 7,
   .cmacFirst 1 1 7, .cmac 1 2 6, .cmac 1 3 5, .finEvenMem 1 4 8,
   .cmacFirst 2 2 7, .cmac 2 3 6, .cmac 2 4 5, .finOddMem 2 9,
   .cmacFirst 0 3 7, .cmac 0 4 6, .finEvenMem 0 5 10,
   .cmacFirst 1 4 7, .cmac 1 5 6, .finOddMem 1 11,
   .cmacNoC2 2 5 7, .finEvenX3 2 6,
   .cmacC1z 0 6 7, .finOddX9 0,
   .tail1415]

/-- Abstract register + 12-slot stack state tracked across `sqrBodyProg`. -/
private structure SqrAbs where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  x5 : BitVec 32
  x6 : BitVec 32
  x7 : BitVec 32
  x10 : BitVec 32
  x1 : BitVec 32
  x13 : BitVec 32
  mem : Nat → BitVec 32

private def SqrAbs.getLimb (s : SqrAbs) : Fin 8 → BitVec 32
  | 0 => s.a0 | 1 => s.a1 | 2 => s.a2 | 3 => s.a3
  | 4 => s.a4 | 5 => s.a5 | 6 => s.a6 | 7 => s.a7

private def SqrAbs.getRot (s : SqrAbs) : Fin 3 → BitVec 32 × BitVec 32 × BitVec 32
  | 0 => (s.x5, s.x6, s.x7)
  | 1 => (s.x6, s.x7, s.x5)
  | 2 => (s.x7, s.x5, s.x6)

private def SqrAbs.setRot (s : SqrAbs) (rot : Fin 3) (v0 v1 v2 : BitVec 32) : SqrAbs :=
  match rot with
  | 0 => { s with x5 := v0, x6 := v1, x7 := v2 }
  | 1 => { s with x6 := v0, x7 := v1, x5 := v2 }
  | 2 => { s with x7 := v0, x5 := v1, x6 := v2 }

private def SqrAbs.setC0 (s : SqrAbs) (rot : Fin 3) (v0 : BitVec 32) : SqrAbs :=
  match rot with
  | 0 => { s with x5 := v0 }
  | 1 => { s with x6 := v0 }
  | 2 => { s with x7 := v0 }

private def SqrAbs.setC01 (s : SqrAbs) (rot : Fin 3) (v0 v1 : BitVec 32) : SqrAbs :=
  match rot with
  | 0 => { s with x5 := v0, x6 := v1 }
  | 1 => { s with x6 := v0, x7 := v1 }
  | 2 => { s with x7 := v0, x5 := v1 }

private def SqrAbs.writeSlot (s : SqrAbs) (slot : Nat) (v : BitVec 32) : SqrAbs :=
  { s with mem := fun k => if k == slot then v else s.mem k }

private def execSqrAbs (s : SqrAbs) : SqrStep → SqrAbs
  | .init =>
    let s1 := s.writeSlot 0 (s.a0 * s.a0)
    { s1 with x1 := bv32Mulhu s.a0 s.a0, x10 := 0#32, x5 := s.a0 * s.a1,
              x6 := bv32Mulhu s.a0 s.a1, x7 := 0#32, x13 := s.a0 * s.a0 }
  | .finOddMem rot slot =>
    let (c0, _, _) := s.getRot rot
    let (out, d', sq') := sqrFinOdd c0 s.x10 s.x1
    let s1 := (s.setC0 rot out).writeSlot slot out
    { s1 with x10 := d', x1 := sq', x13 := d' }
  | .finOddX9 rot =>
    let (c0, _, _) := s.getRot rot
    let (out, d', sq') := sqrFinOdd c0 s.x10 s.x1
    let s1 := s.setC0 rot out
    { s1 with a3 := out, x10 := d', x1 := sq', x13 := d' }
  | .finEvenMem rot diag slot =>
    let (c0, _, _) := s.getRot rot
    let ai := s.getLimb diag
    let (out, d', sq') := sqrFinEven ai c0 s.x10 s.x1
    let c0d := (c0 <<< 1) + s.x10
    let cb : BitVec 32 := if out.ult c0d then 1#32 else 0#32
    let s1 := (s.setC0 rot cb).writeSlot slot out
    { s1 with x10 := d', x1 := sq', x13 := if (ai * ai + s.x1).ult s.x1 then 1#32 else 0#32 }
  | .finEvenX3 rot diag =>
    let (c0, _, _) := s.getRot rot
    let ai := s.getLimb diag
    let (out, d', sq') := sqrFinEven ai c0 s.x10 s.x1
    let c0d := (c0 <<< 1) + s.x10
    let cb : BitVec 32 := if out.ult c0d then 1#32 else 0#32
    let s1 := s.setC0 rot cb
    { s1 with a4 := out, x10 := d', x1 := sq',
              x13 := if (ai * ai + s.x1).ult s.x1 then 1#32 else 0#32 }
  | .cmacNoC2 rot ra rb =>
    let (c0, c1, _) := s.getRot rot
    let (c0', c1') := sqrCmacNoC2 (s.getLimb ra) (s.getLimb rb) c0 c1
    { s.setC01 rot c0' c1' with x13 := s.getLimb ra * s.getLimb rb }
  | .cmacC1z rot ra rb =>
    let (c0, _, _) := s.getRot rot
    let (c0', c1') := sqrCmacC1z (s.getLimb ra) (s.getLimb rb) c0
    { s.setC01 rot c0' c1' with x13 := s.getLimb ra * s.getLimb rb }
  | .cmacFirst rot ra rb =>
    let (c0, c1, _) := s.getRot rot
    let (c0', c1', c2') := sqrCmacFirst (s.getLimb ra) (s.getLimb rb) c0 c1
    { s.setRot rot c0' c1' c2' with x13 :=
      if (c1 + bv32Mulhu (s.getLimb ra) (s.getLimb rb)).ult (bv32Mulhu (s.getLimb ra) (s.getLimb
        rb)) then 1#32 else 0#32 }
  | .cmac rot ra rb =>
    let (c0, c1, c2) := s.getRot rot
    let (c0', c1', c2') := sqrCmac (s.getLimb ra) (s.getLimb rb) c0 c1 c2
    { s.setRot rot c0' c1' c2' with x13 :=
      if (c1 + bv32Mulhu (s.getLimb ra) (s.getLimb rb)).ult (bv32Mulhu (s.getLimb ra) (s.getLimb
        rb)) then 1#32 else 0#32 }
  | .tail1415 =>
    let (r14, d14, sq14) := sqrFinEven s.a7 s.x6 s.x10 s.x1
    { s with a7 := s.a3, x6 := r14, x13 := sq14 + d14, x10 := d14, x1 := sq14 }

private def evalSqrProg (s : SqrAbs) : List SqrStep → SqrAbs
  | [] => s
  | st :: rest => evalSqrProg (execSqrAbs s st) rest

/-- Pure functional check: `evalSqrProg` over `sqrBodyProg` computes `combaSqr16`! -/
private theorem evalSqrProg_eq_combaSqr16 (a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x10 x1 x13 : BitVec 32)
    (m0 : Nat → BitVec 32) :
    let sf := evalSqrProg ⟨a0, a1, a2, a3, a4, a5, a6, a7, x5, x6, x7, x10, x1, x13, m0⟩ sqrBodyProg
    [sf.mem 0, sf.mem 1, sf.mem 2, sf.mem 3, sf.mem 4, sf.mem 5,
     sf.mem 6, sf.mem 7, sf.mem 8, sf.mem 9, sf.mem 10, sf.mem 11,
     sf.a4, sf.a7, sf.x6, sf.x13] =
    combaSqr16 [a0, a1, a2, a3, a4, a5, a6, a7] := by
  intro sf
  rcases h1 : sqrFinOdd (a0 * a1) 0#32 (bv32Mulhu a0 a0) with ⟨r1, d1, sq1⟩
  rcases h2 : sqrCmacNoC2 a0 a2 (bv32Mulhu a0 a1) 0#32 with ⟨c2_0, c2_1⟩
  rcases h2f : sqrFinEven a1 c2_0 d1 sq1 with ⟨r2, d2, sq2⟩
  rcases h3a : sqrCmacC1z a0 a3 c2_1 with ⟨c3a_0, c3a_1⟩
  rcases h3b : sqrCmacFirst a1 a2 c3a_0 c3a_1 with ⟨c3_0, c3_1, c3_2⟩
  rcases h3f : sqrFinOdd c3_0 d2 sq2 with ⟨r3, d3, sq3⟩
  rcases h4a : sqrCmacFirst a0 a4 c3_1 c3_2 with ⟨c4a_0, c4a_1, c4a_2⟩
  rcases h4b : sqrCmac a1 a3 c4a_0 c4a_1 c4a_2 with ⟨c4_0, c4_1, c4_2⟩
  rcases h4f : sqrFinEven a2 c4_0 d3 sq3 with ⟨r4, d4, sq4⟩
  rcases h5a : sqrCmacFirst a0 a5 c4_1 c4_2 with ⟨c5a_0, c5a_1, c5a_2⟩
  rcases h5b : sqrCmac a1 a4 c5a_0 c5a_1 c5a_2 with ⟨c5b_0, c5b_1, c5b_2⟩
  rcases h5c : sqrCmac a2 a3 c5b_0 c5b_1 c5b_2 with ⟨c5_0, c5_1, c5_2⟩
  rcases h5f : sqrFinOdd c5_0 d4 sq4 with ⟨r5, d5, sq5⟩
  rcases h6a : sqrCmacFirst a0 a6 c5_1 c5_2 with ⟨c6a_0, c6a_1, c6a_2⟩
  rcases h6b : sqrCmac a1 a5 c6a_0 c6a_1 c6a_2 with ⟨c6b_0, c6b_1, c6b_2⟩
  rcases h6c : sqrCmac a2 a4 c6b_0 c6b_1 c6b_2 with ⟨c6_0, c6_1, c6_2⟩
  rcases h6f : sqrFinEven a3 c6_0 d5 sq5 with ⟨r6, d6, sq6⟩
  rcases h7a : sqrCmacFirst a0 a7 c6_1 c6_2 with ⟨c7a_0, c7a_1, c7a_2⟩
  rcases h7b : sqrCmac a1 a6 c7a_0 c7a_1 c7a_2 with ⟨c7b_0, c7b_1, c7b_2⟩
  rcases h7c : sqrCmac a2 a5 c7b_0 c7b_1 c7b_2 with ⟨c7c_0, c7c_1, c7c_2⟩
  rcases h7d : sqrCmac a3 a4 c7c_0 c7c_1 c7c_2 with ⟨c7_0, c7_1, c7_2⟩
  rcases h7f : sqrFinOdd c7_0 d6 sq6 with ⟨r7, d7, sq7⟩
  rcases h8a : sqrCmacFirst a1 a7 c7_1 c7_2 with ⟨c8a_0, c8a_1, c8a_2⟩
  rcases h8b : sqrCmac a2 a6 c8a_0 c8a_1 c8a_2 with ⟨c8b_0, c8b_1, c8b_2⟩
  rcases h8c : sqrCmac a3 a5 c8b_0 c8b_1 c8b_2 with ⟨c8_0, c8_1, c8_2⟩
  rcases h8f : sqrFinEven a4 c8_0 d7 sq7 with ⟨r8, d8, sq8⟩
  rcases h9a : sqrCmacFirst a2 a7 c8_1 c8_2 with ⟨c9a_0, c9a_1, c9a_2⟩
  rcases h9b : sqrCmac a3 a6 c9a_0 c9a_1 c9a_2 with ⟨c9b_0, c9b_1, c9b_2⟩
  rcases h9c : sqrCmac a4 a5 c9b_0 c9b_1 c9b_2 with ⟨c9_0, c9_1, c9_2⟩
  rcases h9f : sqrFinOdd c9_0 d8 sq8 with ⟨r9, d9, sq9⟩
  rcases h10a : sqrCmacFirst a3 a7 c9_1 c9_2 with ⟨c10a_0, c10a_1, c10a_2⟩
  rcases h10b : sqrCmac a4 a6 c10a_0 c10a_1 c10a_2 with ⟨c10_0, c10_1, c10_2⟩
  rcases h10f : sqrFinEven a5 c10_0 d9 sq9 with ⟨r10, d10, sq10⟩
  rcases h11a : sqrCmacFirst a4 a7 c10_1 c10_2 with ⟨c11a_0, c11a_1, c11a_2⟩
  rcases h11b : sqrCmac a5 a6 c11a_0 c11a_1 c11a_2 with ⟨c11_0, c11_1, c11_2⟩
  rcases h11f : sqrFinOdd c11_0 d10 sq10 with ⟨r11, d11, sq11⟩
  rcases h12a : sqrCmacNoC2 a5 a7 c11_1 c11_2 with ⟨c12_0, c12_1⟩
  rcases h12f : sqrFinEven a6 c12_0 d11 sq11 with ⟨r12, d12, sq12⟩
  rcases h13a : sqrCmacC1z a6 a7 c12_1 with ⟨c13_0, c13_1⟩
  rcases h13f : sqrFinOdd c13_0 d12 sq12 with ⟨r13, d13, sq13⟩
  rcases h14f : sqrFinEven a7 c13_1 d13 sq13 with ⟨r14, d14, sq14⟩
  have hsf : sf =
      { a0 := a0, a1 := a1, a2 := a2, a3 := r13, a4 := r12, a5 := a5, a6 := a6, a7 := r13,
        x5 := r13, x6 := r14, x7 := if r12.ult ((c12_0 <<< 1) + d11) then 1#32 else 0#32,
        x10 := d14, x1 := sq14, x13 := sq14 + d14,
        mem := fun k =>
          if k == 11 then r11 else if k == 10 then r10 else if k == 9 then r9 else
          if k == 8 then r8 else if k == 7 then r7 else if k == 6 then r6 else
          if k == 5 then r5 else if k == 4 then r4 else if k == 3 then r3 else
          if k == 2 then r2 else if k == 1 then r1 else if k == 0 then a0 * a0 else m0 k } := by
    dsimp only [sf, sqrBodyProg]
    repeat (
      rw [evalSqrProg]
      simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.getLimb, SqrAbs.setRot, SqrAbs.setC0,
        SqrAbs.setC01, SqrAbs.writeSlot,
        h1, h2, h2f, h3a, h3b, h3f, h4a, h4b, h4f, h5a, h5b, h5c, h5f, h6a, h6b, h6c, h6f,
        h7a, h7b, h7c, h7d, h7f, h8a, h8b, h8c, h8f, h9a, h9b, h9c, h9f, h10a, h10b, h10f,
        h11a, h11b, h11f, h12a, h12f, h13a, h13f, h14f])
    rfl
  rw [hsf]
  simp only [combaSqr16, h1, h2, h2f, h3a, h3b, h3f, h4a, h4b, h4f, h5a, h5b, h5c, h5f,
    h6a, h6b, h6c, h6f, h7a, h7b, h7c, h7d, h7f, h8a, h8b, h8c, h8f, h9a, h9b, h9c, h9f,
    h10a, h10b, h10f, h11a, h11b, h11f, h12a, h12f, h13a, h13f, h14f]
  rfl

/-- Concrete-state predicate matching `BioCoreState` + `Imem` to `SqrAbs`. -/
private def SqrRel (sp : BitVec 32) (im0 : Imem) (s : SqrAbs) (c : BioCoreState) (im : Imem)
    : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧ c.regs.X2 = sp ∧
  c.regs.X11 = s.a0 ∧ c.regs.X12 = s.a1 ∧ c.regs.X8 = s.a2 ∧ c.regs.X9 = s.a3 ∧
  c.regs.X3 = s.a4 ∧ c.regs.X4 = s.a5 ∧ c.gpioMask = s.a6 ∧ c.eventMask = s.a7 ∧
  c.regs.X5 = s.x5 ∧ c.regs.X6 = s.x6 ∧ c.regs.X7 = s.x7 ∧
  c.regs.X10 = s.x10 ∧ c.regs.X1 = s.x1 ∧ c.regs.X13 = s.x13 ∧
  imemAgreeOutside im0 im (sp.toNat / 4) (sp.toNat / 4 + 12) ∧
  ∀ k : Nat, k < 12 → im.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = s.mem k

/-! ## 3. Per-Template `CoreIoExec` Soundness & Inductive Composition (`sqrProg_exec`) -/

private theorem bv32_add_ofNat_step' (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem int64_slot_bv32 (slot : Nat) (hsl : slot < 12) :
    (Int64.ofNat (4 * slot)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * slot) := by
  match slot with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | _ + 12 => omega

private theorem fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  rcases r with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => omega

private theorem isCoreStackAddr_slot (cid : CoreId) (sp : BitVec 32) (slot : Nat)
    (hlo : coreStackBase cid ≤ sp.toNat) (hhi : sp.toNat + 48 ≤ 0x1000) (hal : sp.toNat % 4 = 0)
    (hsl : slot < 12) :
    isCoreStackAddr cid (sp + (Int64.ofNat (4 * slot)).toBitVec.setWidth 32) := by
  rw [int64_slot_bv32 slot hsl]
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem writeSlot_rel {sp : BitVec 32} {im0 im : Imem} {s : SqrAbs} {slot : Nat} {v : BitVec
    32}
    (hhi : sp.toNat + 48 ≤ 0x1000) (hal : sp.toNat % 4 = 0) (hsl : slot < 12)
    (hag : imemAgreeOutside im0 im (sp.toNat / 4) (sp.toNat / 4 + 12))
    (hm : ∀ k : Nat, k < 12 → im.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      s.mem k) :
    let idx := (sp + (Int64.ofNat (4 * slot)).toBitVec.setWidth 32).extractLsb' 2 10
    imemAgreeOutside im0 (im.writeWord idx v) (sp.toNat / 4) (sp.toNat / 4 + 12) ∧
    ∀ k : Nat, k < 12 →
      (im.writeWord idx v).readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        (s.writeSlot slot v).mem k := by
  have hof := int64_slot_bv32 slot hsl
  have hidx : ∀ k : Nat, k < 12 →
      ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp.toNat / 4 + k := by
    intro k hk
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  dsimp only
  rw [hof]
  refine ⟨hag.trans (imemAgreeOutside_writeWord (by rw [hidx slot hsl]; omega)
    (by rw [hidx slot hsl]; omega) _), ?_⟩
  intro k hk
  rw [readWord_writeWord_ite]
  dsimp only [SqrAbs.writeSlot]
  by_cases heq : k = slot
  · subst heq; simp
  · have hne : (sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 ≠
        (sp + BitVec.ofNat 32 (4 * slot)).extractLsb' 2 10 := by
      intro h; have := congrArg BitVec.toNat h; rw [hidx k hk, hidx slot hsl] at this; omega
    rw [beq_false_of_ne hne, beq_false_of_ne heq]; exact hm k hk

private theorem getSReg_limbReg_eq {sp : BitVec 32} {im0 im : Imem} {s : SqrAbs} {c : BioCoreState}
    (hrel : SqrRel sp im0 s c im) (r : Fin 8) :
    getSReg c (limbReg r) = s.getLimb r := by
  rcases hrel with ⟨_, _, _, h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  rcases r with ⟨v, hv⟩
  match v with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | _ + 8 => omega

private theorem getSReg_setSReg_limb_preserved (c : BioCoreState) (rd : Kraken.RISCV.Reg)
    (v : BitVec 32) (r : Fin 8)
    (hrd : rd = .x1 ∨ rd = .x5 ∨ rd = .x6 ∨ rd = .x7 ∨ rd = .x10 ∨ rd = .x13 ∨ rd = .x14 ∨ rd =
      .x15) :
    getSReg (setSReg c rd v) (limbReg r) = getSReg c (limbReg r) := by
  rcases r with ⟨rv, hrv⟩
  rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega)

private def stepValid : SqrStep → Prop
  | .finOddMem _ slot | .finEvenMem _ _ slot => slot < 12
  | _ => True

private theorem sizesToPcs_step (pc : Nat) (st : SqrStep) :
    (st.ops pc).map (fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) =
    (sizesToPcs pc (sqrStepSizes st.kind)).map (fun p => (BitVec.ofNat 32 p, BioIoOp.pure)) := by
  cases st <;> simp [SqrStep.ops, SqrStep.kind, sqrStepSizes, sizesToPcs, Nat.add_assoc]

private theorem sqrStep_init_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState)
    (hdec : decodeSLBlock4 cid pc 8 = some (SqrStep.init.ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im)
    (hspLo : coreStackBase cid ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 =
      0) :
    ∃ (c' : BioCoreState) (im' : Imem),
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 0)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im') ∧
      coreImemLoaded cid im' ∧ c'.pc = BitVec.ofNat 32 (pc + 24) ∧
      SqrRel sp im0 (execSqrAbs s .init) c' im' := by
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13
  subst tr; subst pw; subst pc'; subst x2
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have h0s := isCoreStackAddr_slot cid sp 0 hspLo hspHi hspAl (by decide)
  have hpre : SLBlock4Pre cid (SqrStep.init.ops pc) c0' im [] := by
    dsimp only [SLBlock4Pre, SqrStep.ops, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    exact ⟨trivial, trivial, h0s, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 8 pc (SqrStep.init.ops pc) c0' im []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, SqrStep.ops, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hexec, hld', _, hnt', hnp'⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure)] =
      (sizesToPcs pc (sqrStepSizes 0)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  rw [hteq] at hexec
  have hw := writeSlot_rel hspHi hspAl (by decide : 0 < 12) hag hm (v := x11 * x11)
  have h0eq : (Int64.ofNat (4 * 0)).toBitVec.setWidth 32 = (0 : Int64).toBitVec.setWidth 32 := rfl
  rw [h0eq] at hw
  have hz0 : (0#32 : BitVec 32) + (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  refine ⟨_, _, hexec, hld', by simp only [bv32_add_ofNat_step'],
    rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
    by simp only [execSqrAbs, ha0, ha1], by simp only [execSqrAbs, ha0, ha1]; rfl,
    by simp only [execSqrAbs, hz0], by simp only [execSqrAbs, hz0],
    by simp only [execSqrAbs, ha0]; rfl, by simp only [execSqrAbs, ha0],
    by simpa only [execSqrAbs, ha0] using hw.1, by simpa only [execSqrAbs, ha0] using hw.2⟩

private theorem sqrStep_finOdd_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState) (rot : Fin 3) (slot : Option Nat)
    (hval : match slot with | some sl => sl < 12 | none => True)
    (hdec : decodeSLBlock4 cid pc 7 =
      some ((match slot with
        | some sl => SqrStep.finOddMem rot sl
        | none => SqrStep.finOddX9 rot).ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im)
    (hspLo : coreStackBase cid ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 =
      0) :
    let st := match slot with | some sl => SqrStep.finOddMem rot sl | none => SqrStep.finOddX9 rot
    ∃ (c' : BioCoreState) (im' : Imem),
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 1)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im') ∧
      coreImemLoaded cid im' ∧ c'.pc = BitVec.ofNat 32 (pc + 20) ∧
      SqrRel sp im0 (execSqrAbs s st) c' im' := by
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13 ⊢
  subst tr; subst pw; subst pc'; subst x2
  have h31 : (31 : Int64).toBitVec.toNat = 31 := by decide
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 6), .pure), (BitVec.ofNat 32 (pc + 8), .pure),
       (BitVec.ofNat 32 (pc + 10), .pure), (BitVec.ofNat 32 (pc + 12), .pure),
       (BitVec.ofNat 32 (pc + 16), .pure)] =
      (sizesToPcs pc (sqrStepSizes 1)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  cases slot with
  | some sl =>
    have haddr := isCoreStackAddr_slot cid sp sl hspLo hspHi hspAl hval
    rcases fin3_cases rot with rfl | rfl | rfl <;> (
      have h := coreIoExec_of_slBlock4 cid 7 pc _ c0' im []
        hdec hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4,
            evalImmOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, haddr, trivial⟩)
      dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
      rcases h with ⟨hexec, hld', _, _, _⟩
      rw [hteq] at hexec
      refine ⟨_, _, hexec, hld', by simp only [bv32_add_ofNat_step'],
        rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setC0, SqrAbs.writeSlot, sqrFinOdd,
          h31, h1n, BitVec.zero_add, hx5, hx6, hx7, hx10, hx1];
         try rfl;
         try exact (writeSlot_rel hspHi hspAl hval hag hm).1;
         try exact (writeSlot_rel hspHi hspAl hval hag hm).2))
  | none =>
    rcases fin3_cases rot with rfl | rfl | rfl <;> (
      have h := coreIoExec_of_slBlock4 cid 7 pc _ c0' im []
        hdec hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4,
            evalImmOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
      rcases h with ⟨hexec, hld', _, _, _⟩
      rw [hteq] at hexec
      refine ⟨_, _, hexec, hld', by simp only [bv32_add_ofNat_step'],
        rfl, rfl, rfl, ha0, ha1, ha2, ?_, ha4, ha5, ha6, ha7,
        ?_, ?_, ?_, ?_, ?_, ?_, hag, hm⟩ <;>
        (simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setC0, sqrFinOdd,
          h31, h1n, h0i, BitVec.zero_add, BitVec.add_zero, hx5, hx6, hx7, hx10, hx1]; try rfl))

private theorem sqrStep_finEven_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState) (rot : Fin 3) (diag : Fin 8) (slot : Option Nat)
    (hval : match slot with | some sl => sl < 12 | none => True)
    (hdec : decodeSLBlock4 cid pc 13 =
      some ((match slot with
        | some sl => SqrStep.finEvenMem rot diag sl
        | none => SqrStep.finEvenX3 rot diag).ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im)
    (hspLo : coreStackBase cid ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0) :
    let st := match slot with
      | some sl => SqrStep.finEvenMem rot diag sl
      | none => SqrStep.finEvenX3 rot diag
    ∃ (c' : BioCoreState) (im' : Imem),
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 2)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im') ∧
      coreImemLoaded cid im' ∧ c'.pc = BitVec.ofNat 32 (pc + 40) ∧
      SqrRel sp im0 (execSqrAbs s st) c' im' := by
  have hdEq : getSReg c (limbReg diag) = s.getLimb diag := getSReg_limbReg_eq hrel diag
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13 hdEq ⊢
  subst tr; subst pw; subst pc'; subst x2
  have h31 : (31 : Int64).toBitVec.toNat = 31 := by decide
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hdEq' : getSReg c0' (limbReg diag) = s.getLimb diag := hdEq
  have hdPres : ∀ pc1 v, getSReg { setSReg c0' .x14 v with pc :=
    pc1 } (limbReg diag) = s.getLimb diag := by
    intro pc1 v
    have h1 : getSReg { setSReg c0' .x14 v with pc :=
      pc1 } (limbReg diag) = getSReg (setSReg c0' .x14 v) (limbReg diag) := by
      rcases diag with ⟨dv, hdv⟩
      match dv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))]; exact hdEq'
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 12), .pure),
       (BitVec.ofNat 32 (pc + 14), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 18), .pure), (BitVec.ofNat 32 (pc + 20), .pure),
       (BitVec.ofNat 32 (pc + 24), .pure), (BitVec.ofNat 32 (pc + 26), .pure),
       (BitVec.ofNat 32 (pc + 28), .pure), (BitVec.ofNat 32 (pc + 32), .pure),
       (BitVec.ofNat 32 (pc + 36), .pure)] =
      (sizesToPcs pc (sqrStepSizes 2)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  cases slot with
  | some sl =>
    have haddr := isCoreStackAddr_slot cid sp sl hspLo hspHi hspAl hval
    rcases fin3_cases rot with rfl | rfl | rfl <;> (
      have h := coreIoExec_of_slBlock4 cid 13 pc _ c0' im []
        hdec hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4,
            evalImmOp4]
          simp only [hdEq', hdPres]
          dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            haddr, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4, evalImmOp4] at h
      simp only [hdEq', hdPres] at h
      dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
      rcases h with ⟨hexec, hld', _, _, _⟩
      rw [hteq] at hexec
      refine ⟨_, _, hexec, hld', by simp only [bv32_add_ofNat_step'],
        rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setC0, SqrAbs.writeSlot, sqrFinEven,
          h31, h1n, BitVec.zero_add, hx5, hx6, hx7, hx10, hx1];
         try rfl;
         try exact (writeSlot_rel hspHi hspAl hval hag hm).1;
         try exact (writeSlot_rel hspHi hspAl hval hag hm).2))
  | none =>
    rcases fin3_cases rot with rfl | rfl | rfl <;> (
      have h := coreIoExec_of_slBlock4 cid 13 pc _ c0' im []
        hdec hload rfl rfl rfl (by
          dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4,
            evalImmOp4]
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4, evalImmOp4] at h
      simp only [hdEq', hdPres] at h
      dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
      rcases h with ⟨hexec, hld', _, _, _⟩
      rw [hteq] at hexec
      refine ⟨_, _, hexec, hld', by simp only [bv32_add_ofNat_step'],
        rfl, rfl, rfl, ha0, ha1, ha2, ha3, ?_, ha5, ha6, ha7,
        ?_, ?_, ?_, ?_, ?_, ?_, hag, hm⟩ <;>
        (simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setC0, sqrFinEven,
          h31, h1n, BitVec.zero_add, hx5, hx6, hx7, hx10, hx1]; try rfl))

private theorem sqrStep_cmacNoC2_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState) (rot : Fin 3) (ra rb : Fin 8)
    (hdec : decodeSLBlock4 cid pc 6 = some ((SqrStep.cmacNoC2 rot ra rb).ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im) :
    ∃ c' : BioCoreState,
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 3)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im) ∧
      c'.pc = BitVec.ofNat 32 (pc + 20) ∧
      SqrRel sp im0 (execSqrAbs s (.cmacNoC2 rot ra rb)) c' im := by
  have haEq : getSReg c (limbReg ra) = s.getLimb ra := getSReg_limbReg_eq hrel ra
  have hbEq : getSReg c (limbReg rb) = s.getLimb rb := getSReg_limbReg_eq hrel rb
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13 haEq
  try dsimp only at hbEq ⊢
  subst tr; subst pw; subst pc'; subst x2
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have haEq' : getSReg c0' (limbReg ra) = s.getLimb ra := haEq
  have hbEq' : getSReg c0' (limbReg rb) = s.getLimb rb := hbEq
  have ha13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg ra) = s.getLimb ra :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg ra) = getSReg (setSReg c0' .x13 v) (limbReg ra) := by
      rcases ra with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact haEq'
  have hb13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg rb) = s.getLimb rb :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg rb) = getSReg (setSReg c0' .x13 v) (limbReg rb) := by
      rcases rb with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact hbEq'
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure)] =
      (sizesToPcs pc (sqrStepSizes 3)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  rcases fin3_cases rot with rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 6 pc _ c0' im []
      hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4] at h
    simp only [haEq', hbEq', ha13, hb13] at h
    dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, by simp only [bv32_add_ofNat_step'],
      rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      ?_, ?_, ?_, hx10, hx1, rfl, hag, hm⟩ <;>
      (simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setC01, sqrCmacNoC2, hx5, hx6, hx7]; try rfl))

private theorem sqrStep_cmacC1z_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState) (rot : Fin 3) (ra rb : Fin 8)
    (hdec : decodeSLBlock4 cid pc 5 = some ((SqrStep.cmacC1z rot ra rb).ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im) :
    ∃ c' : BioCoreState,
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 4)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im) ∧
      c'.pc = BitVec.ofNat 32 (pc + 20) ∧
      SqrRel sp im0 (execSqrAbs s (.cmacC1z rot ra rb)) c' im := by
  have haEq : getSReg c (limbReg ra) = s.getLimb ra := getSReg_limbReg_eq hrel ra
  have hbEq : getSReg c (limbReg rb) = s.getLimb rb := getSReg_limbReg_eq hrel rb
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13 haEq
  try dsimp only at hbEq ⊢
  subst tr; subst pw; subst pc'; subst x2
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have haEq' : getSReg c0' (limbReg ra) = s.getLimb ra := haEq
  have hbEq' : getSReg c0' (limbReg rb) = s.getLimb rb := hbEq
  have ha13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg ra) = s.getLimb ra :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg ra) = getSReg (setSReg c0' .x13 v) (limbReg ra) := by
      rcases ra with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact haEq'
  have hb13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg rb) = s.getLimb rb :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg rb) = getSReg (setSReg c0' .x13 v) (limbReg rb) := by
      rcases rb with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact hbEq'
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 12), .pure),
       (BitVec.ofNat 32 (pc + 16), .pure)] =
      (sizesToPcs pc (sqrStepSizes 4)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  rcases fin3_cases rot with rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 5 pc _ c0' im []
      hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4] at h
    simp only [haEq', hbEq', ha13, hb13] at h
    dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, by simp only [bv32_add_ofNat_step'],
      rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      ?_, ?_, ?_, hx10, hx1, rfl, hag, hm⟩ <;>
      (simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setC01, sqrCmacC1z, hx5, hx6, hx7]; try rfl))

private theorem sqrStep_cmacFirst_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState) (rot : Fin 3) (ra rb : Fin 8)
    (hdec : decodeSLBlock4 cid pc 9 = some ((SqrStep.cmacFirst rot ra rb).ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im) :
    ∃ c' : BioCoreState,
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 5)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im) ∧
      c'.pc = BitVec.ofNat 32 (pc + 32) ∧
      SqrRel sp im0 (execSqrAbs s (.cmacFirst rot ra rb)) c' im := by
  have haEq : getSReg c (limbReg ra) = s.getLimb ra := getSReg_limbReg_eq hrel ra
  have hbEq : getSReg c (limbReg rb) = s.getLimb rb := getSReg_limbReg_eq hrel rb
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13 haEq
  try dsimp only at hbEq ⊢
  subst tr; subst pw; subst pc'; subst x2
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have haEq' : getSReg c0' (limbReg ra) = s.getLimb ra := haEq
  have hbEq' : getSReg c0' (limbReg rb) = s.getLimb rb := hbEq
  have ha13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg ra) = s.getLimb ra :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg ra) = getSReg (setSReg c0' .x13 v) (limbReg ra) := by
      rcases ra with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact haEq'
  have hb13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg rb) = s.getLimb rb :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg rb) = getSReg (setSReg c0' .x13 v) (limbReg rb) := by
      rcases rb with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact hbEq'
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 24), .pure),
       (BitVec.ofNat 32 (pc + 28), .pure)] =
      (sizesToPcs pc (sqrStepSizes 5)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  rcases fin3_cases rot with rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 9 pc _ c0' im []
      hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial⟩)
    dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4] at h
    simp only [haEq', hbEq', ha13, hb13] at h
    dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, by simp only [bv32_add_ofNat_step'],
      rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      ?_, ?_, ?_, hx10, hx1, ?_, hag, hm⟩ <;>
      (simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setRot, sqrCmacFirst, hx5, hx6, hx7]; try rfl))

private theorem sqrStep_cmac_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState) (rot : Fin 3) (ra rb : Fin 8)
    (hdec : decodeSLBlock4 cid pc 10 = some ((SqrStep.cmac rot ra rb).ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im) :
    ∃ c' : BioCoreState,
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 6)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im) ∧
      c'.pc = BitVec.ofNat 32 (pc + 32) ∧
      SqrRel sp im0 (execSqrAbs s (.cmac rot ra rb)) c' im := by
  have haEq : getSReg c (limbReg ra) = s.getLimb ra := getSReg_limbReg_eq hrel ra
  have hbEq : getSReg c (limbReg rb) = s.getLimb rb := getSReg_limbReg_eq hrel rb
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13 haEq
  try dsimp only at hbEq ⊢
  subst tr; subst pw; subst pc'; subst x2
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have haEq' : getSReg c0' (limbReg ra) = s.getLimb ra := haEq
  have hbEq' : getSReg c0' (limbReg rb) = s.getLimb rb := hbEq
  have ha13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg ra) = s.getLimb ra :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg ra) = getSReg (setSReg c0' .x13 v) (limbReg ra) := by
      rcases ra with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact haEq'
  have hb13 : ∀ pc1 v, getSReg { setSReg c0' .x13 v with pc := pc1 } (limbReg rb) = s.getLimb rb :=
    fun pc1 v => by
    have h1 : getSReg { setSReg c0' .x13 v with pc :=
      pc1 } (limbReg rb) = getSReg (setSReg c0' .x13 v) (limbReg rb) := by
      rcases rb with ⟨rv, hrv⟩
      match rv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [h1, getSReg_setSReg_limb_preserved _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      rfl))))))]; exact hbEq'
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
       (BitVec.ofNat 32 (pc + 12), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 20), .pure), (BitVec.ofNat 32 (pc + 22), .pure),
       (BitVec.ofNat 32 (pc + 24), .pure), (BitVec.ofNat 32 (pc + 28), .pure)] =
      (sizesToPcs pc (sqrStepSizes 6)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  rcases fin3_cases rot with rfl | rfl | rfl <;> (
    have h := coreIoExec_of_slBlock4 cid 10 pc _ c0' im []
      hdec hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, SqrStep.ops, rotRegs, Mini4Pre, execMini4, evalBinOp4]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, SqrStep.ops, rotRegs, execMini4, evalBinOp4] at h
    simp only [haEq', hbEq', ha13, hb13] at h
    dsimp only [getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hexec, _, _, _, _⟩
    rw [hteq] at hexec
    refine ⟨_, hexec, by simp only [bv32_add_ofNat_step'],
      rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      ?_, ?_, ?_, hx10, hx1, ?_, hag, hm⟩ <;>
      (simp only [execSqrAbs, SqrAbs.getRot, SqrAbs.setRot, sqrCmac, hx5, hx6, hx7]; try rfl))

private theorem sqrStep_tail1415_exec (cid : CoreId) (pc : Nat) (sp : BitVec 32) (im0 im : Imem)
    (s : SqrAbs) (c : BioCoreState)
    (hdec : decodeSLBlock4 cid pc 15 = some (SqrStep.tail1415.ops pc))
    (hload : coreImemLoaded cid im) (hpc : c.pc = BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im) :
    ∃ c' : BioCoreState,
      CoreIoExec cid ((sizesToPcs pc (sqrStepSizes 7)).map (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im) ∧
      c'.pc = BitVec.ofNat 32 (pc + 44) ∧
      SqrRel sp im0 (execSqrAbs s .tail1415) c' im := by
  rcases c with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  rcases hrel with ⟨hnt, hnp, hx2, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hx5, hx6, hx7,
    hx10, hx1, hx13, hag, hm⟩
  dsimp only at hpc hnt hnp hx2 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hx5 hx6 hx7 hx10 hx1 hx13
  subst tr; subst pw; subst pc'; subst x2
  have h31 : (31 : Int64).toBitVec.toNat = 31 := by decide
  have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (SqrStep.tail1415.ops pc) c0' im [] := by
    dsimp only [SLBlock4Pre, SqrStep.ops, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 15 pc (SqrStep.tail1415.ops pc) c0' im []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, SqrStep.ops, execMini4, evalBinOp4, evalImmOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hexec, _, _, _, _⟩
  have hteq :
      [(BitVec.ofNat 32 pc, BioIoOp.pure), (BitVec.ofNat 32 (pc + 4), .pure),
       (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 12), .pure),
       (BitVec.ofNat 32 (pc + 14), .pure), (BitVec.ofNat 32 (pc + 16), .pure),
       (BitVec.ofNat 32 (pc + 18), .pure), (BitVec.ofNat 32 (pc + 20), .pure),
       (BitVec.ofNat 32 (pc + 24), .pure), (BitVec.ofNat 32 (pc + 26), .pure),
       (BitVec.ofNat 32 (pc + 28), .pure), (BitVec.ofNat 32 (pc + 32), .pure),
       (BitVec.ofNat 32 (pc + 36), .pure), (BitVec.ofNat 32 (pc + 38), .pure),
       (BitVec.ofNat 32 (pc + 40), .pure)] =
      (sizesToPcs pc (sqrStepSizes 7)).map (fun p => (BitVec.ofNat 32 p, .pure)) := by
    simp [sizesToPcs, sqrStepSizes, Nat.add_assoc]
  rw [hteq] at hexec
  refine ⟨_, hexec, by simp only [bv32_add_ofNat_step'],
    rfl, rfl, rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6,
    by dsimp only [execSqrAbs]; rw [BitVec.zero_add]; exact ha3,
    hx5, ?_, hx7, ?_, ?_, ?_, hag, hm⟩ <;>
    (simp only [execSqrAbs, sqrFinEven, h31, h1n, BitVec.zero_add, ha7, hx6, hx10, hx1]; try rfl)

/-- Decode predicate for a list of `SqrStep`s starting at `pc`. -/
private def sqrProgDec (cid : CoreId) : Nat → List SqrStep → Prop
  | _, [] => True
  | pc, st :: rest =>
    decodeSLBlock4 cid pc (sqrStepSizes st.kind).length = some (st.ops pc) ∧
    stepValid st ∧ sqrProgDec cid (pc + st.bytes) rest

private theorem sizesToPcs_append (pc : Nat) (l1 l2 : List Nat) :
    sizesToPcs pc (l1 ++ l2) = sizesToPcs pc l1 ++ sizesToPcs (pc + l1.foldl (· + ·) 0) l2 := by
  induction l1 generalizing pc with
  | nil => simp [sizesToPcs]
  | cons sz rest ih =>
    simp only [List.cons_append, sizesToPcs, List.foldl_cons, Nat.zero_add]
    have hfold : ∀ a (xs : List Nat), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
      intro a xs; induction xs generalizing a with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.foldl_cons, Nat.zero_add]; rw [ihy (a + y), ihy y, Nat.add_assoc]
    rw [ih (pc + sz), hfold sz rest, Nat.add_assoc]

private theorem sqrProg_exec (cid : CoreId) (pc : Nat) (prog : List SqrStep)
    (sp : BitVec 32) (im0 im : Imem) (s : SqrAbs) (c : BioCoreState)
    (hdec : sqrProgDec cid pc prog) (hload : coreImemLoaded cid im) (hpc : c.pc =
      BitVec.ofNat 32 pc)
    (hrel : SqrRel sp im0 s c im)
    (hspLo : coreStackBase cid ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 =
      0) :
    ∃ (c' : BioCoreState) (im' : Imem),
      CoreIoExec cid
        ((sizesToPcs pc ((prog.map SqrStep.kind).flatMap sqrStepSizes)).map
          (fun p => (BitVec.ofNat 32 p, .pure)))
        (fun x m => x = c ∧ m = im) (fun x m => x = c' ∧ m = im') ∧
      coreImemLoaded cid im' ∧
      c'.pc = BitVec.ofNat 32 (pc + (prog.map SqrStep.bytes).foldl (· + ·) 0) ∧
      SqrRel sp im0 (evalSqrProg s prog) c' im' := by
  induction prog generalizing pc im s c with
  | nil =>
    exact ⟨c, im, CoreIoExec.nil (fun _ _ h => h), hload, by simpa using hpc, hrel⟩
  | cons st rest ih =>
    rcases hdec with ⟨hds, hval, hrest⟩
    have hstep : ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec cid ((sizesToPcs pc (sqrStepSizes st.kind)).map (fun p =>
          (BitVec.ofNat 32 p, .pure)))
          (fun x m => x = c ∧ m = im) (fun x m => x = c1 ∧ m = im1) ∧
        coreImemLoaded cid im1 ∧ c1.pc = BitVec.ofNat 32 (pc + st.bytes) ∧
        SqrRel sp im0 (execSqrAbs s st) c1 im1 := by
      cases st with
      | init => exact sqrStep_init_exec cid pc sp im0 im s c hds hload hpc hrel hspLo hspHi hspAl
      | finOddMem rot sl =>
          exact sqrStep_finOdd_exec cid pc sp im0 im s c rot (some sl) hval hds hload hpc hrel hspLo
            hspHi hspAl
      | finOddX9 rot =>
          exact sqrStep_finOdd_exec cid pc sp im0 im s c rot none trivial hds hload hpc hrel hspLo
            hspHi hspAl
      | finEvenMem rot dg sl =>
          exact sqrStep_finEven_exec cid pc sp im0 im s c rot dg (some sl) hval hds hload hpc hrel
            hspLo hspHi hspAl
      | finEvenX3 rot dg =>
          exact sqrStep_finEven_exec cid pc sp im0 im s c rot dg none trivial hds hload hpc hrel
            hspLo hspHi hspAl
      | cmacNoC2 rot ra rb =>
        rcases sqrStep_cmacNoC2_exec cid pc sp im0 im s c rot ra rb hds hload hpc hrel with ⟨c1, he,
          hp, hr⟩
        exact ⟨c1, im, he, hload, hp, hr⟩
      | cmacC1z rot ra rb =>
        rcases sqrStep_cmacC1z_exec cid pc sp im0 im s c rot ra rb hds hload hpc hrel with ⟨c1, he,
          hp, hr⟩
        exact ⟨c1, im, he, hload, hp, hr⟩
      | cmacFirst rot ra rb =>
        rcases sqrStep_cmacFirst_exec cid pc sp im0 im s c rot ra rb hds hload hpc hrel with ⟨c1,
          he, hp, hr⟩
        exact ⟨c1, im, he, hload, hp, hr⟩
      | cmac rot ra rb =>
        rcases sqrStep_cmac_exec cid pc sp im0 im s c rot ra rb hds hload hpc hrel with ⟨c1, he, hp,
          hr⟩
        exact ⟨c1, im, he, hload, hp, hr⟩
      | tail1415 =>
        rcases sqrStep_tail1415_exec cid pc sp im0 im s c hds hload hpc hrel with ⟨c1, he, hp, hr⟩
        exact ⟨c1, im, he, hload, hp, hr⟩
    rcases hstep with ⟨c1, im1, he1, hld1, hpc1, hrel1⟩
    rcases ih (pc + st.bytes) im1 (execSqrAbs s st) c1 hrest hld1 hpc1 hrel1 with ⟨c2, im2, he2,
      hld2, hpc2, hrel2⟩
    have hfold : ∀ a (xs : List Nat), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
      intro a xs; induction xs generalizing a with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.foldl_cons, Nat.zero_add]; rw [ihy (a + y), ihy y, Nat.add_assoc]
    refine ⟨c2, im2, ?_, hld2, ?_, hrel2⟩
    · have htr := he1.trans he2
      simpa only [List.map_cons, List.flatMap_cons, sizesToPcs_append, List.map_append,
        SqrStep.bytes] using htr
    · simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [hfold, ← Nat.add_assoc]; exact hpc2

/-! ## 4. Cross-Core Halfword-Slice Transfer & Decode Verification (All 4 Cores) -/

private def sliceHwEq16 (c1 c2 : CoreId) (h1 h2 : Nat) : Bool :=
  (coreHwAt c1 h1 == coreHwAt c2 h2) &&
  (coreHwAt c1 (h1 + 1) == coreHwAt c2 (h2 + 1)) &&
  (coreHwAt c1 (h1 + 2) == coreHwAt c2 (h2 + 2)) &&
  (coreHwAt c1 (h1 + 3) == coreHwAt c2 (h2 + 3)) &&
  (coreHwAt c1 (h1 + 4) == coreHwAt c2 (h2 + 4)) &&
  (coreHwAt c1 (h1 + 5) == coreHwAt c2 (h2 + 5)) &&
  (coreHwAt c1 (h1 + 6) == coreHwAt c2 (h2 + 6)) &&
  (coreHwAt c1 (h1 + 7) == coreHwAt c2 (h2 + 7)) &&
  (coreHwAt c1 (h1 + 8) == coreHwAt c2 (h2 + 8)) &&
  (coreHwAt c1 (h1 + 9) == coreHwAt c2 (h2 + 9)) &&
  (coreHwAt c1 (h1 + 10) == coreHwAt c2 (h2 + 10)) &&
  (coreHwAt c1 (h1 + 11) == coreHwAt c2 (h2 + 11)) &&
  (coreHwAt c1 (h1 + 12) == coreHwAt c2 (h2 + 12)) &&
  (coreHwAt c1 (h1 + 13) == coreHwAt c2 (h2 + 13)) &&
  (coreHwAt c1 (h1 + 14) == coreHwAt c2 (h2 + 14)) &&
  (coreHwAt c1 (h1 + 15) == coreHwAt c2 (h2 + 15))

private theorem sliceHwEq16_sound {c1 c2 : CoreId} {h1 h2 : Nat}
    (h : sliceHwEq16 c1 c2 h1 h2 = true) (k : Nat) (hk : k < 16) :
    coreHwAt c1 (h1 + k) = coreHwAt c2 (h2 + k) := by
  unfold sliceHwEq16 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, e11⟩, e12⟩,
    e13⟩, e14⟩, e15⟩
  match k with
  | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3
  | 4 => exact e4 | 5 => exact e5 | 6 => exact e6 | 7 => exact e7
  | 8 => exact e8 | 9 => exact e9 | 10 => exact e10 | 11 => exact e11
  | 12 => exact e12 | 13 => exact e13 | 14 => exact e14 | 15 => exact e15
  | k + 16 => omega

private def sliceHwEqN (c1 c2 : CoreId) (h1 h2 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => sliceHwEq16 c1 c2 h1 h2 && sliceHwEqN c1 c2 (h1 + 16) (h2 + 16) k

private theorem sliceHwEqN_sound {c1 c2 : CoreId} {h1 h2 n : Nat}
    (h : sliceHwEqN c1 c2 h1 h2 n = true) (k : Nat) (hk : k < 16 * n) :
    coreHwAt c1 (h1 + k) = coreHwAt c2 (h2 + k) := by
  induction n generalizing h1 h2 k with
  | zero => omega
  | succ m ih =>
    unfold sliceHwEqN at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : k < 16
    · exact sliceHwEq16_sound h.1 k hlt
    · have := ih h.2 (k - 16) (by omega)
      simpa only [Nat.add_assoc, show 16 + (k - 16) = k by omega] using this

private theorem decodeMini4At_of_hwEq {c1 c2 : CoreId} {pc1 pc2 : Nat} {op : MiniOp4} {sz : Nat}
    (h1 : decodeMini4At c1 pc1 = some (op, sz))
    (_heven1 : pc1 % 2 = 0) (heven2 : pc2 % 2 = 0) (hlt2 : pc2 + 2 < coreTextBytes c2)
    (hlo : coreHwAt c1 (pc1 / 2) = coreHwAt c2 (pc2 / 2))
    (hhi : sz = 4 → coreHwAt c1 (pc1 / 2 + 1) = coreHwAt c2 (pc2 / 2 + 1)) :
    decodeMini4At c2 pc2 = some (op, sz) := by
  unfold decodeMini4At at h1 ⊢
  have hcond2 : (pc2 % 2 == 0 && pc2 < coreTextBytes c2 &&
      (pc2 + 2 < coreTextBytes c2 || (coreHwAt c2 (pc2 / 2)).extractLsb' 0 2 != 3#2)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨heven2, by omega⟩, Or.inl hlt2⟩
  rw [hcond2]; simp only [↓reduceIte]
  split at h1
  · have hdecEq : coreDecodeAt c1 pc1 = coreDecodeAt c2 pc2 := by
      dsimp only [coreDecodeAt]; rw [hlo]; unfold bioDecode
      by_cases h3 : ((coreHwAt c2 (pc2 / 2)).extractLsb' 0 2 == 3#2) = true
      · simp only [h3, ↓reduceIte]
        have hsz4 : sz = 4 := by
          cases hd : coreDecodeAt c1 pc1 with
          | none => rw [hd] at h1; cases h1
          | some d =>
            rw [hd] at h1; dsimp only at h1
            split at h1
            · cases ho : opToMini4? d.instr.op with
              | none => rw [ho] at h1; cases h1
              | some _ =>
                rw [ho] at h1; injection h1 with hp; cases hp
                dsimp only [coreDecodeAt] at hd
                rw [hlo] at hd; unfold bioDecode at hd
                simp only [h3, ↓reduceIte] at hd
                split at hd
                · cases hd
                · split at hd
                  · cases hd
                  · injection hd with hd'; rw [← hd']
            · cases h1
        rw [hhi hsz4]
      · simp [h3]
    rw [← hdecEq]; exact h1
  · cases h1

private theorem sqrStep_ops_shift (st : SqrStep) (pc1 pc2 : Nat) :
    (st.ops pc1).map (fun x => (pc2 + (x.1 - pc1), x.2.1, x.2.2)) = st.ops pc2 := by
  cases st <;> simp [SqrStep.ops]

private theorem sqrStep_ops_bound (st : SqrStep) (pc : Nat) :
    ∀ x ∈ st.ops pc, pc ≤ x.1 ∧ x.1 + x.2.2 ≤ pc + st.bytes ∧ x.1 % 2 = pc % 2 ∧
      (x.2.2 = 2 ∨ x.2.2 = 4) := by
  intro x h
  cases st <;> (
    simp only [SqrStep.ops, SqrStep.bytes, SqrStep.kind, sqrStepSizes, List.foldl_cons,
      List.foldl_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl <;>
      (dsimp only; refine ⟨by omega, by omega, by omega, by omega⟩))

private theorem decodeSLBlock4_ge (c : CoreId) (pc n : Nat) (ops : List (Nat × MiniOp4 × Nat))
    (h : decodeSLBlock4 c pc n = some ops) : ∀ x ∈ ops, pc ≤ x.1 := by
  induction n generalizing pc ops with
  | zero => simp [decodeSLBlock4] at h; subst h; intro _ hx; cases hx
  | succ k ih =>
    unfold decodeSLBlock4 at h
    cases hm : decodeMini4At c pc with
    | none => rw [hm] at h; cases h
    | some p =>
      rcases p with ⟨op, sz⟩; rw [hm] at h; dsimp only at h
      cases hr : decodeSLBlock4 c (pc + sz) k with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; dsimp only at h; injection h with heq; subst heq
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := ih (pc + sz) rest hr x hx'; omega

private theorem decodeSLBlock4_shift {c1 c2 : CoreId} {pc1 pc2 n : Nat}
    {ops : List (Nat × MiniOp4 × Nat)} {bytes : Nat}
    (h1 : decodeSLBlock4 c1 pc1 n = some ops)
    (heven1 : pc1 % 2 = 0) (heven2 : pc2 % 2 = 0)
    (hlt2 : pc2 + bytes + 2 ≤ coreTextBytes c2)
    (hbound : ∀ x ∈ ops, pc1 ≤ x.1 ∧ x.1 + x.2.2 ≤ pc1 + bytes)
    (hhw : ∀ k : Nat, k < bytes / 2 →
      coreHwAt c1 (pc1 / 2 + k) = coreHwAt c2 (pc2 / 2 + k)) :
    decodeSLBlock4 c2 pc2 n = some (ops.map (fun x => (pc2 + (x.1 - pc1), x.2.1, x.2.2))) := by
  induction n generalizing pc1 pc2 ops bytes with
  | zero =>
    simp only [decodeSLBlock4, Option.some.injEq] at h1
    subst h1; rfl
  | succ m ih =>
    unfold decodeSLBlock4 at h1 ⊢
    cases hm : decodeMini4At c1 pc1 with
    | none => rw [hm] at h1; cases h1
    | some p =>
      rcases p with ⟨op, sz⟩
      rw [hm] at h1; dsimp only at h1
      cases hr : decodeSLBlock4 c1 (pc1 + sz) m with
      | none => rw [hr] at h1; cases h1
      | some rest =>
        rw [hr] at h1; dsimp only at h1
        injection h1 with hops
        subst hops
        have hb0 := hbound (pc1, op, sz) (List.mem_cons_self ..)
        dsimp only at hb0
        have hsz : sz = 2 ∨ sz = 4 := by
          unfold decodeMini4At at hm
          split at hm
          · cases hd : coreDecodeAt c1 pc1 with
            | none => rw [hd] at hm; cases hm
            | some d =>
              rw [hd] at hm; dsimp only at hm
              split at hm
              · cases ho : opToMini4? d.instr.op with
                | none => rw [ho] at hm; cases hm
                | some _ =>
                  rw [ho] at hm; injection hm with hp; cases hp
                  dsimp only [coreDecodeAt, bioDecode] at hd
                  split at hd
                  · split at hd
                    · cases hd
                    · split at hd
                      · cases hd
                      · injection hd with hd'; rw [← hd']; exact Or.inr rfl
                  · split at hd
                    · cases hd
                    · split at hd
                      · cases hd
                      · injection hd with hd'; rw [← hd']; exact Or.inl rfl
              · cases hm
          · cases hm
        have hm2 := decodeMini4At_of_hwEq (c2 := c2) hm heven1 heven2 (by omega)
          (by simpa using hhw 0 (by omega))
          (fun hsz4 => by
            have h1' : 1 < bytes / 2 := by omega
            simpa using hhw 1 h1')
        rw [hm2]; dsimp only
        have hr2 := ih (pc2 := pc2 + sz) hr (by omega) (by omega) (bytes := bytes - sz) (by omega)
          (fun x hx => ⟨decodeSLBlock4_ge c1 (pc1 + sz) m rest hr x hx,
            by have := hbound x (List.mem_cons_of_mem _ hx); omega⟩)
          (fun k hk => by
            have := hhw (sz / 2 + k) (by omega)
            have he1 : (pc1 + sz) / 2 + k = pc1 / 2 + (sz / 2 + k) := by omega
            have he2 : (pc2 + sz) / 2 + k = pc2 / 2 + (sz / 2 + k) := by omega
            rwa [he1, he2])
        rw [hr2]; dsimp only
        simp only [List.map_cons, Nat.sub_self, Nat.add_zero, Option.some.injEq, List.cons.injEq,
          true_and]
        apply List.map_congr_left
        intro x hx
        have hge := decodeSLBlock4_ge c1 (pc1 + sz) m rest hr x hx
        have : pc2 + sz + (x.1 - (pc1 + sz)) = pc2 + (x.1 - pc1) := by omega
        simp [this]

private theorem sqrProgDec_shift {c1 c2 : CoreId} {pc1 pc2 : Nat} {prog : List SqrStep}
    (h1 : sqrProgDec c1 pc1 prog) (heven1 : pc1 % 2 = 0) (heven2 : pc2 % 2 = 0)
    (hlt2 : pc2 + (prog.map SqrStep.bytes).foldl (· + ·) 0 + 2 ≤ coreTextBytes c2)
    (hhw : ∀ k : Nat, k < (prog.map SqrStep.bytes).foldl (· + ·) 0 / 2 →
      coreHwAt c1 (pc1 / 2 + k) = coreHwAt c2 (pc2 / 2 + k)) :
    sqrProgDec c2 pc2 prog := by
  induction prog generalizing pc1 pc2 with
  | nil => trivial
  | cons st rest ih =>
    rcases h1 with ⟨hd, hv, hrest⟩
    have hfold : ∀ a (xs : List Nat), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
      intro a xs; induction xs generalizing a with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.foldl_cons, Nat.zero_add]; rw [ihy (a + y), ihy y, Nat.add_assoc]
    have htot : ((st :: rest).map SqrStep.bytes).foldl (· + ·) 0 =
        st.bytes + (rest.map SqrStep.bytes).foldl (· + ·) 0 := by
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]; rw [hfold]
    rw [htot] at hlt2 hhw
    have hstev : st.bytes % 2 = 0 := by
      cases st <;> (dsimp only [SqrStep.bytes, SqrStep.kind, sqrStepSizes, List.foldl_cons,
        List.foldl_nil]; decide)
    have hd2 := decodeSLBlock4_shift hd heven1 heven2 (bytes := st.bytes) (by omega)
      (fun x hx => ⟨(sqrStep_ops_bound st pc1 x hx).1, (sqrStep_ops_bound st pc1 x hx).2.1⟩)
      (fun k hk => hhw k (by omega))
    rw [sqrStep_ops_shift] at hd2
    refine ⟨hd2, hv, ih hrest (by omega) (by omega) (by omega) (fun k hk => ?_)⟩
    have := hhw (st.bytes / 2 + k) (by omega)
    have he1 : (pc1 + st.bytes) / 2 + k = pc1 / 2 + (st.bytes / 2 + k) := by omega
    have he2 : (pc2 + st.bytes) / 2 + k = pc2 / 2 + (st.bytes / 2 + k) := by omega
    rwa [he1, he2]

/-- Boolean checker for `sqrProgDec` on a small sub-list of `SqrStep`s. -/
private def checkSqrProg (cid : CoreId) : Nat → List SqrStep → Bool
  | _, [] => true
  | pc, st :: rest =>
    (decodeSLBlock4 cid pc (sqrStepSizes st.kind).length == some (st.ops pc)) &&
    (match st with | .finOddMem _ sl | .finEvenMem _ _ sl => sl < 12 | _ => true) &&
    checkSqrProg cid (pc + st.bytes) rest

private theorem checkSqrProg_sound {cid : CoreId} {pc : Nat} {prog : List SqrStep}
    (h : checkSqrProg cid pc prog = true) : sqrProgDec cid pc prog := by
  induction prog generalizing pc with
  | nil => trivial
  | cons st rest ih =>
    unfold checkSqrProg at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨h.1.1, ?_, ih h.2⟩
    have hv := h.1.2
    cases st with
    | finOddMem _ sl | finEvenMem _ _ sl => dsimp only [stepValid]; exact of_decide_eq_true hv
    | _ => trivial

private theorem sqrProgDec_append {cid : CoreId} {pc : Nat} {p1 p2 : List SqrStep}
    (h1 : sqrProgDec cid pc p1)
    (h2 : sqrProgDec cid (pc + (p1.map SqrStep.bytes).foldl (· + ·) 0) p2) :
    sqrProgDec cid pc (p1 ++ p2) := by
  induction p1 generalizing pc with
  | nil => simpa using h2
  | cons st rest ih =>
    rcases h1 with ⟨hd, hv, hr⟩
    have hfold : ∀ a (xs : List Nat), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
      intro a xs; induction xs generalizing a with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.foldl_cons, Nat.zero_add]; rw [ihy (a + y), ihy y, Nat.add_assoc]
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add] at h2
    rw [hfold, ← Nat.add_assoc] at h2
    exact ⟨hd, hv, ih hr h2⟩

-- Decode Core 0's 42-step `fe_sqr` body in 6 small fast `by decide` chunks!
private theorem sqrDec_c0_0 : checkSqrProg 0 0x0558 (sqrBodyProg.take 7) = true := by decide
private theorem sqrDec_c0_1 : checkSqrProg 0 0x0608 ((sqrBodyProg.drop 7).take 7) = true := by
  decide
private theorem sqrDec_c0_2 : checkSqrProg 0 0x06e4 ((sqrBodyProg.drop 14).take 7) = true := by
  decide
private theorem sqrDec_c0_3 : checkSqrProg 0 0x07cc ((sqrBodyProg.drop 21).take 7) = true := by
  decide
private theorem sqrDec_c0_4 : checkSqrProg 0 0x08a8 ((sqrBodyProg.drop 28).take 7) = true := by
  decide
private theorem sqrDec_c0_5 : checkSqrProg 0 0x0984 (sqrBodyProg.drop 35) = true := by decide

private theorem sqrProgDec_c0 : sqrProgDec 0 0x0558 sqrBodyProg := by
  have hsplit : sqrBodyProg =
      sqrBodyProg.take 7 ++ (sqrBodyProg.drop 7).take 7 ++ (sqrBodyProg.drop 14).take 7 ++
      (sqrBodyProg.drop 21).take 7 ++ (sqrBodyProg.drop 28).take 7 ++ sqrBodyProg.drop 35 := rfl
  rw [hsplit]
  refine sqrProgDec_append (sqrProgDec_append (sqrProgDec_append (sqrProgDec_append
    (sqrProgDec_append (checkSqrProg_sound sqrDec_c0_0) (checkSqrProg_sound sqrDec_c0_1))
    (checkSqrProg_sound sqrDec_c0_2)) (checkSqrProg_sound sqrDec_c0_3))
    (checkSqrProg_sound sqrDec_c0_4)) (checkSqrProg_sound sqrDec_c0_5)

private def sliceHwEq8' (c1 c2 : CoreId) (h1 h2 : Nat) : Bool :=
  (coreHwAt c1 h1 == coreHwAt c2 h2) &&
  (coreHwAt c1 (h1 + 1) == coreHwAt c2 (h2 + 1)) &&
  (coreHwAt c1 (h1 + 2) == coreHwAt c2 (h2 + 2)) &&
  (coreHwAt c1 (h1 + 3) == coreHwAt c2 (h2 + 3)) &&
  (coreHwAt c1 (h1 + 4) == coreHwAt c2 (h2 + 4)) &&
  (coreHwAt c1 (h1 + 5) == coreHwAt c2 (h2 + 5)) &&
  (coreHwAt c1 (h1 + 6) == coreHwAt c2 (h2 + 6)) &&
  (coreHwAt c1 (h1 + 7) == coreHwAt c2 (h2 + 7))

private theorem sliceHwEq8'_sound {c1 c2 : CoreId} {h1 h2 : Nat}
    (h : sliceHwEq8' c1 c2 h1 h2 = true) (k : Nat) (hk : k < 8) :
    coreHwAt c1 (h1 + k) = coreHwAt c2 (h2 + k) := by
  unfold sliceHwEq8' at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩
  match k with
  | 0 => exact e0 | 1 => exact e1 | 2 => exact e2 | 3 => exact e3
  | 4 => exact e4 | 5 => exact e5 | 6 => exact e6 | 7 => exact e7
  | _ + 8 => omega

-- Cross-core halfword equality for C1, C2, C3 (exact 632 halfwords = 256 + 256 + 112 + 8!)
private theorem sqrHwEq_c1_a : sliceHwEqN 0 1 (0x0558 / 2) (0x06b4 / 2) 16 = true := by decide
private theorem sqrHwEq_c1_b : sliceHwEqN 0 1 (0x0558 / 2 + 256) (0x06b4 / 2 + 256) 16 = true := by
  decide
private theorem sqrHwEq_c1_c : sliceHwEqN 0 1 (0x0558 / 2 + 512) (0x06b4 / 2 + 512) 7 = true := by
  decide
private theorem sqrHwEq_c1_d : sliceHwEq8' 0 1 (0x0558 / 2 + 624) (0x06b4 / 2 + 624) = true := by
  decide

private theorem sqrHwEq_c2_a : sliceHwEqN 0 2 (0x0558 / 2) (0x07a4 / 2) 16 = true := by decide
private theorem sqrHwEq_c2_b : sliceHwEqN 0 2 (0x0558 / 2 + 256) (0x07a4 / 2 + 256) 16 = true := by
  decide
private theorem sqrHwEq_c2_c : sliceHwEqN 0 2 (0x0558 / 2 + 512) (0x07a4 / 2 + 512) 7 = true := by
  decide
private theorem sqrHwEq_c2_d : sliceHwEq8' 0 2 (0x0558 / 2 + 624) (0x07a4 / 2 + 624) = true := by
  decide

private theorem sqrHwEq_c3_a : sliceHwEqN 0 3 (0x0558 / 2) (0x098c / 2) 16 = true := by decide
private theorem sqrHwEq_c3_b : sliceHwEqN 0 3 (0x0558 / 2 + 256) (0x098c / 2 + 256) 16 = true := by
  decide
private theorem sqrHwEq_c3_c : sliceHwEqN 0 3 (0x0558 / 2 + 512) (0x098c / 2 + 512) 7 = true := by
  decide
private theorem sqrHwEq_c3_d : sliceHwEq8' 0 3 (0x0558 / 2 + 624) (0x098c / 2 + 624) = true := by
  decide

private theorem sqrHwEq_combine {c2 : CoreId} {b2 : Nat}
    (ha : sliceHwEqN 0 c2 (0x0558 / 2) (b2 / 2) 16 = true)
    (hb : sliceHwEqN 0 c2 (0x0558 / 2 + 256) (b2 / 2 + 256) 16 = true)
    (hc : sliceHwEqN 0 c2 (0x0558 / 2 + 512) (b2 / 2 + 512) 7 = true)
    (hd : sliceHwEq8' 0 c2 (0x0558 / 2 + 624) (b2 / 2 + 624) = true)
    (k : Nat) (hk : k < 632) :
    coreHwAt 0 (0x0558 / 2 + k) = coreHwAt c2 (b2 / 2 + k) := by
  by_cases h1 : k < 256
  · exact sliceHwEqN_sound ha k (by omega)
  · by_cases h2 : k < 512
    · have := sliceHwEqN_sound hb (k - 256) (by omega)
      simpa only [Nat.add_assoc, show 256 + (k - 256) = k by omega] using this
    · by_cases h3 : k < 624
      · have := sliceHwEqN_sound hc (k - 512) (by omega)
        simpa only [Nat.add_assoc, show 512 + (k - 512) = k by omega] using this
      · have := sliceHwEq8'_sound hd (k - 624) (by omega)
        simpa only [Nat.add_assoc, show 624 + (k - 624) = k by omega] using this

private theorem sqrProgDec_c1 : sqrProgDec 1 0x06b4 sqrBodyProg := by
  have htot : (sqrBodyProg.map SqrStep.bytes).foldl (· + ·) 0 = 1264 := rfl
  exact sqrProgDec_shift sqrProgDec_c0 (by decide) (by decide) (by rw [htot]; decide)
    (fun k hk => sqrHwEq_combine sqrHwEq_c1_a sqrHwEq_c1_b sqrHwEq_c1_c sqrHwEq_c1_d k
      (by rw [htot] at hk; omega))

private theorem sqrProgDec_c2 : sqrProgDec 2 0x07a4 sqrBodyProg := by
  have htot : (sqrBodyProg.map SqrStep.bytes).foldl (· + ·) 0 = 1264 := rfl
  exact sqrProgDec_shift sqrProgDec_c0 (by decide) (by decide) (by rw [htot]; decide)
    (fun k hk => sqrHwEq_combine sqrHwEq_c2_a sqrHwEq_c2_b sqrHwEq_c2_c sqrHwEq_c2_d k
      (by rw [htot] at hk; omega))

private theorem sqrProgDec_c3 : sqrProgDec 3 0x098c sqrBodyProg := by
  have htot : (sqrBodyProg.map SqrStep.bytes).foldl (· + ·) 0 = 1264 := rfl
  exact sqrProgDec_shift sqrProgDec_c0 (by decide) (by decide) (by rw [htot]; decide)
    (fun k hk => sqrHwEq_combine sqrHwEq_c3_a sqrHwEq_c3_b sqrHwEq_c3_c sqrHwEq_c3_d k
      (by rw [htot] at hk; omega))

private theorem sqrProgDec_all (cid : CoreId) :
    sqrProgDec cid (feSqrBodyBase cid) sqrBodyProg := by
  rcases cid with ⟨v, hv⟩
  match v with
  | 0 => exact sqrProgDec_c0
  | 1 => exact sqrProgDec_c1
  | 2 => exact sqrProgDec_c2
  | 3 => exact sqrProgDec_c3
  | _ + 4 => omega

/-! ## 5. Public Zero-Kraken-TCB 4-Core `fe_sqr` Body Theorem -/

public section

/-- **Shared 4-Core `fe_sqr` Comba Body Specification (Zero-Kraken-TCB, ALL 4 CORES C0..C3):**
Starting from `feSqrBodyBase cid` with input limbs `a = [X11, X12, X8, X9, X3, X4, gpioMask,
eventMask]`,
executes all 393 instructions and leaves `combaSqr16 a` in:
- `0..44(sp)` (`readWords im1 sp 12`, limbs `0..11`), and
- `[c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13]` (limbs `12..15`),
reaching `pc = feSqrBodyBase cid + 1264` while preserving `sp` and all memory outside `0..44(sp)`!
-/
theorem fe_sqr_body_exec (cid : CoreId) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (feSqrBodyBase cid))
    (hspLo : coreStackBase cid ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 48 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let a := [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
              c0.regs.X3, c0.regs.X4, c0.gpioMask, c0.eventMask]
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (feSqrBodyTr (feSqrBodyBase cid))
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X2.toNat / 4) (c0.regs.X2.toNat / 4 + 12) ∧
      readWords im1 c0.regs.X2 12 ++ [c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13] =
        combaSqr16 a ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (feSqrBodyBase cid + 1264) ∧
      c1.regs.X2 = c0.regs.X2 := by
  dsimp only
  let s0 : SqrAbs :=
    ⟨c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9, c0.regs.X3, c0.regs.X4,
     c0.gpioMask, c0.eventMask, c0.regs.X5, c0.regs.X6, c0.regs.X7, c0.regs.X10,
     c0.regs.X1, c0.regs.X13,
     fun k => im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)⟩
  have hrel0 : SqrRel c0.regs.X2 im0 s0 c0 im0 :=
    ⟨hnt, hnp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun _ _ => rfl, fun _ _ => rfl⟩
  have hrun := sqrProg_exec cid (feSqrBodyBase cid) sqrBodyProg c0.regs.X2 im0 im0 s0 c0
    (sqrProgDec_all cid) hload hpc hrel0 hspLo hspHi hspAl
  rcases hrun with ⟨c1, im1, hexec, hld1, hpc1, hrel1⟩
  have hkinds : sqrBodyProg.map SqrStep.kind = feSqrBodyKinds := rfl
  have hbytes : (sqrBodyProg.map SqrStep.bytes).foldl (· + ·) 0 = 1264 := rfl
  rw [hkinds] at hexec
  rw [hbytes] at hpc1
  rcases hrel1 with ⟨hnt1, hnp1, hx2_1, _, _, _, _, ha4_1, _, _, ha7_1, _, hx6_1, _, _, _, hx13_1,
    hag1, hm1⟩
  have haddK : ∀ a b : Nat, c0.regs.X2 + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
      c0.regs.X2 + BitVec.ofNat 32 (a + b) := fun a b =>
        by rw [BitVec.add_assoc, bv32_add_ofNat_step']
  have hr12 : readWords im1 c0.regs.X2 12 =
      [(evalSqrProg s0 sqrBodyProg).mem 0, (evalSqrProg s0 sqrBodyProg).mem 1,
       (evalSqrProg s0 sqrBodyProg).mem 2, (evalSqrProg s0 sqrBodyProg).mem 3,
       (evalSqrProg s0 sqrBodyProg).mem 4, (evalSqrProg s0 sqrBodyProg).mem 5,
       (evalSqrProg s0 sqrBodyProg).mem 6, (evalSqrProg s0 sqrBodyProg).mem 7,
       (evalSqrProg s0 sqrBodyProg).mem 8, (evalSqrProg s0 sqrBodyProg).mem 9,
       (evalSqrProg s0 sqrBodyProg).mem 10, (evalSqrProg s0 sqrBodyProg).mem 11] := by
    have h0 := hm1 0 (by decide); have h1 := hm1 1 (by decide); have h2 := hm1 2 (by decide)
    have h3 := hm1 3 (by decide); have h4 := hm1 4 (by decide); have h5 := hm1 5 (by decide)
    have h6 := hm1 6 (by decide); have h7 := hm1 7 (by decide); have h8 := hm1 8 (by decide)
    have h9 := hm1 9 (by decide); have h10 := hm1 10 (by decide); have h11 := hm1 11 (by decide)
    simp only [readWords, haddK, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl,
      BitVec.add_zero] at h0 ⊢
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  refine ⟨c1, im1, hexec, hld1, hag1, ?_, hnt1, hnp1, hpc1, hx2_1⟩
  rw [hr12, ha4_1, ha7_1, hx6_1, hx13_1]
  exact evalSqrProg_eq_combaSqr16 c0.regs.X11 c0.regs.X12 c0.regs.X8 c0.regs.X9
    c0.regs.X3 c0.regs.X4 c0.gpioMask c0.eventMask c0.regs.X5 c0.regs.X6 c0.regs.X7
    c0.regs.X10 c0.regs.X1 c0.regs.X13 _

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
