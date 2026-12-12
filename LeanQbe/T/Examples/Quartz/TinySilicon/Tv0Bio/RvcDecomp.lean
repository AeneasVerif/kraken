/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio` Synthesizable Quartz RV32EC Compressed (`16 → 32`) Decompressor
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) combinational Quartz `QFns` circuit
implementing `Spec.rvcExpand` bit-for-bit across all RV32EC Quadrants `00`, `01`, and `10`, and
returning `{ valid := 0#1, instr32 := 0#32 }` on Quadrant `11` and all illegal/reserved encodings.

Machine-checked guarantees (`<= std3`, `#assert_std3`):
- `qRvcDecomp_wf`: PHOAS parametric well-formedness via `QFns.wf_of_roundtrip`.
- `qRvcDecomp_eq_spec`: bit-exact denotational equivalence against `Spec.rvcExpand` for every
  `h : BitVec 16`.
- `qRvcDecomp_none_zero`: every invalid/Quadrant-11 halfword produces
  `{ valid := 0#1, instr32 := 0#32 }`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio

public section

-- Output bundle of the combinational RV32EC decompressor (`33` bits, zero padding).
quartz_struct! RvcOut where
  valid   : BitVec 1
  instr32 : BitVec 32

end

@[expose] public section

/-! ## 1. Pure Quartz RISC-V Instruction Encoder Combinators -/

/-- Pure Quartz R-type instruction encoder (left-associated to match `Spec.encR`). -/
@[reducible] def qEncR {var fn}
    (f7 : QExpr var fn (.bits 7)) (rs2 rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) (rd : QExpr var fn (.bits 5))
    (opc : QExpr var fn (.bits 7)) : QExpr var fn (.bits 32) :=
  (quartz| ((((($f7 ++ $rs2) ++ $rs1) ++ $f3) ++ $rd) ++ $opc))

/-- Pure Quartz I-type instruction encoder (left-associated to match `Spec.encI`). -/
@[reducible] def qEncI {var fn}
    (imm12 : QExpr var fn (.bits 12)) (rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) (rd : QExpr var fn (.bits 5))
    (opc : QExpr var fn (.bits 7)) : QExpr var fn (.bits 32) :=
  (quartz| (((($imm12 ++ $rs1) ++ $f3) ++ $rd) ++ $opc))

/-- Pure Quartz S-type instruction encoder (left-associated to match `Spec.encS`). -/
@[reducible] def qEncS {var fn}
    (imm12 : QExpr var fn (.bits 12)) (rs2 rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) (opc : QExpr var fn (.bits 7)) :
    QExpr var fn (.bits 32) :=
  (quartz| (((((slice($imm12, 5, 7) ++ $rs2) ++ $rs1) ++ $f3) ++ slice($imm12, 0, 5)) ++ $opc))

/-- Pure Quartz B-type instruction encoder (left-associated to match `Spec.encB`). -/
@[reducible] def qEncB {var fn}
    (imm13 : QExpr var fn (.bits 13)) (rs2 rs1 : QExpr var fn (.bits 5))
    (f3 : QExpr var fn (.bits 3)) : QExpr var fn (.bits 32) :=
  (quartz|
    ((((((slice($imm13, 12, 1) ++ slice($imm13, 5, 6)) ++ $rs2) ++ $rs1) ++ $f3) ++
      slice($imm13, 1, 4)) ++ slice($imm13, 11, 1)) ++ 0x63#7)

/-- Pure Quartz U-type instruction encoder (left-associated to match `Spec.encU`). -/
@[reducible] def qEncU {var fn}
    (imm20 : QExpr var fn (.bits 20)) (rd : QExpr var fn (.bits 5))
    (opc : QExpr var fn (.bits 7)) : QExpr var fn (.bits 32) :=
  (quartz| (($imm20 ++ $rd) ++ $opc))

/-- Pure Quartz J-type instruction encoder (left-associated to match `Spec.encJ`). -/
@[reducible] def qEncJ {var fn}
    (imm21 : QExpr var fn (.bits 21)) (rd : QExpr var fn (.bits 5)) :
    QExpr var fn (.bits 32) :=
  (quartz|
    ((((slice($imm21, 20, 1) ++ slice($imm21, 1, 10)) ++ slice($imm21, 11, 1)) ++
      slice($imm21, 12, 8)) ++ $rd) ++ 0x6F#7)

/-! ## 2. Per-Quadrant Combinational Decoders & Top-Level `qRvcDecomp` -/

/-- Quadrant `00` decoder (`C.ADDI4SPN`, `C.LW`, `C.SW`). -/
def qRvcQ0 {var fn}
    (f3 : QExpr var fn (.bits 3))
    (rs1p rdp : QExpr var fn (.bits 5))
    (immAddi4spn immLwSw : QExpr var fn (.bits 12)) :
    QExpr var fn (.pair .bool (.bits 32)) :=
  (quartz|
    if $f3 == 0#3 then
      if $immAddi4spn == 0#12 then (0#1, 0#32)
      else (1#1, $(qEncI immAddi4spn (quartz| 2#5) (quartz| 0#3) rdp (quartz| 0x13#7)))
    else if $f3 == 2#3 then
      (1#1, $(qEncI immLwSw rs1p (quartz| 2#3) rdp (quartz| 0x03#7)))
    else if $f3 == 6#3 then
      (1#1, $(qEncS immLwSw rdp rs1p (quartz| 2#3) (quartz| 0x23#7)))
    else (0#1, 0#32))

/-- Quadrant `01` decoder (`C.ADDI`/`C.NOP`, `C.JAL`, `C.LI`, `C.ADDI16SP`/`C.LUI`,
`C.SRLI`/`C.SRAI`/`C.ANDI`/`C.SUB`/`C.XOR`/`C.OR`/`C.AND`, `C.J`, `C.BEQZ`, `C.BNEZ`). -/
def qRvcQ1 {var fn}
    (f3 : QExpr var fn (.bits 3))
    (rd5 rs2_5 rs1p rdp : QExpr var fn (.bits 5))
    (bit12 : QExpr var fn .bool)
    (subOp op2 : QExpr var fn (.bits 2))
    (imm6 : QExpr var fn (.bits 6))
    (imm12S : QExpr var fn (.bits 12))
    (jOff21 : QExpr var fn (.bits 21))
    (bOff13 : QExpr var fn (.bits 13))
    (nz10 : QExpr var fn (.bits 10)) :
    QExpr var fn (.pair .bool (.bits 32)) :=
  (quartz|
    if $f3 == 0#3 then
      (1#1, $(qEncI imm12S rd5 (quartz| 0#3) rd5 (quartz| 0x13#7)))
    else if $f3 == 1#3 then
      (1#1, $(qEncJ jOff21 (quartz| 1#5)))
    else if $f3 == 2#3 then
      (1#1, $(qEncI imm12S (quartz| 0#5) (quartz| 0#3) rd5 (quartz| 0x13#7)))
    else if $f3 == 3#3 then
      if $rd5 == 2#5 then
        if $nz10 == 0#10 then (0#1, 0#32)
        else (1#1, $(qEncI (quartz| sext(12, $nz10)) (quartz| 2#5) (quartz| 0#3)
          (quartz| 2#5) (quartz| 0x13#7)))
      else
        if $imm6 == 0#6 then (0#1, 0#32)
        else (1#1, $(qEncU (quartz| sext(20, $imm6)) rd5 (quartz| 0x37#7)))
    else if $f3 == 4#3 then
      if $subOp == 0#2 then
        if $bit12 != 0#1 then (0#1, 0#32)
        else (1#1, $(qEncI (quartz| 0#7 ++ $rs2_5) rs1p (quartz| 5#3) rs1p (quartz| 0x13#7)))
      else if $subOp == 1#2 then
        if $bit12 != 0#1 then (0#1, 0#32)
        else (1#1, $(qEncI (quartz| 0x20#7 ++ $rs2_5) rs1p (quartz| 5#3) rs1p (quartz| 0x13#7)))
      else if $subOp == 2#2 then
        (1#1, $(qEncI imm12S rs1p (quartz| 7#3) rs1p (quartz| 0x13#7)))
      else
        if $bit12 != 0#1 then (0#1, 0#32)
        else if $op2 == 0#2 then
          (1#1, $(qEncR (quartz| 0x20#7) rdp rs1p (quartz| 0#3) rs1p (quartz| 0x33#7)))
        else if $op2 == 1#2 then
          (1#1, $(qEncR (quartz| 0x00#7) rdp rs1p (quartz| 4#3) rs1p (quartz| 0x33#7)))
        else if $op2 == 2#2 then
          (1#1, $(qEncR (quartz| 0x00#7) rdp rs1p (quartz| 6#3) rs1p (quartz| 0x33#7)))
        else
          (1#1, $(qEncR (quartz| 0x00#7) rdp rs1p (quartz| 7#3) rs1p (quartz| 0x33#7)))
    else if $f3 == 5#3 then
      (1#1, $(qEncJ jOff21 (quartz| 0#5)))
    else if $f3 == 6#3 then
      (1#1, $(qEncB bOff13 (quartz| 0#5) rs1p (quartz| 0#3)))
    else
      (1#1, $(qEncB bOff13 (quartz| 0#5) rs1p (quartz| 1#3))))

/-- Quadrant `10` decoder (`C.SLLI`, `C.LWSP`, `C.JR`, `C.MV`, `C.EBREAK`, `C.JALR`, `C.ADD`,
`C.SWSP`). -/
def qRvcQ2 {var fn}
    (f3 : QExpr var fn (.bits 3))
    (rd5 rs2_5 : QExpr var fn (.bits 5))
    (bit12 : QExpr var fn .bool)
    (immLwsp immSwsp : QExpr var fn (.bits 12)) :
    QExpr var fn (.pair .bool (.bits 32)) :=
  (quartz|
    if $f3 == 0#3 then
      if $bit12 != 0#1 then (0#1, 0#32)
      else (1#1, $(qEncI (quartz| 0#7 ++ $rs2_5) rd5 (quartz| 1#3) rd5 (quartz| 0x13#7)))
    else if $f3 == 2#3 then
      if $rd5 == 0#5 then (0#1, 0#32)
      else (1#1, $(qEncI immLwsp (quartz| 2#5) (quartz| 2#3) rd5 (quartz| 0x03#7)))
    else if $f3 == 4#3 then
      if $bit12 == 0#1 then
        if $rs2_5 == 0#5 then
          if $rd5 == 0#5 then (0#1, 0#32)
          else (1#1, $(qEncI (quartz| 0#12) rd5 (quartz| 0#3) (quartz| 0#5) (quartz| 0x67#7)))
        else
          (1#1, $(qEncR (quartz| 0#7) rs2_5 (quartz| 0#5) (quartz| 0#3) rd5 (quartz| 0x33#7)))
      else
        if $rs2_5 == 0#5 then
          if $rd5 == 0#5 then (1#1, 0x00100073#32)
          else (1#1, $(qEncI (quartz| 0#12) rd5 (quartz| 0#3) (quartz| 1#5) (quartz| 0x67#7)))
        else
          (1#1, $(qEncR (quartz| 0#7) rs2_5 rd5 (quartz| 0#3) rd5 (quartz| 0x33#7)))
    else if $f3 == 6#3 then
      (1#1, $(qEncS immSwsp rs2_5 (quartz| 2#5) (quartz| 2#3) (quartz| 0x23#7)))
    else (0#1, 0#32))

/-- Synthesizable combinational Quartz RV32EC `16 → 32` decompressor (`QFns`).
Expands all legal compressed instructions in Quadrants `00`/`01`/`10` and outputs
`{ valid := 0#1, instr32 := 0#32 }` for Quadrant `11` and illegal/reserved encodings. -/
def qRvcDecomp {var fn} : QFns var fn (.bits 16) RvcOut.qtype :=
  (quartz|
    fn rvc_decomp (h) :=
      let q := slice(h, 0, 2)
      let f3 := slice(h, 13, 3)
      let rd5 := slice(h, 7, 5)
      let rs2_5 := slice(h, 2, 5)
      let rs1p := 1#2 ++ slice(h, 7, 3)
      let rdp := 1#2 ++ slice(h, 2, 3)
      let bit12 := slice(h, 12, 1)
      let immAddi4spn :=
        ((((0#2 ++ slice(h, 7, 4)) ++ slice(h, 11, 2)) ++ slice(h, 5, 1)) ++
          slice(h, 6, 1)) ++ 0#2
      let immLwSw :=
        (((0#5 ++ slice(h, 5, 1)) ++ slice(h, 10, 3)) ++ slice(h, 6, 1)) ++ 0#2
      let imm6 := slice(h, 12, 1) ++ slice(h, 2, 5)
      let imm12S := sext(12, imm6)
      let jOff12 :=
        (((((((slice(h, 12, 1) ++ slice(h, 8, 1)) ++ slice(h, 9, 2)) ++ slice(h, 6, 1)) ++
          slice(h, 7, 1)) ++ slice(h, 2, 1)) ++ slice(h, 11, 1)) ++ slice(h, 3, 3)) ++ 0#1
      let jOff21 := sext(21, jOff12)
      let bOff9 :=
        ((((slice(h, 12, 1) ++ slice(h, 5, 2)) ++ slice(h, 2, 1)) ++
          slice(h, 10, 2)) ++ slice(h, 3, 2)) ++ 0#1
      let bOff13 := sext(13, bOff9)
      let nz10 :=
        ((((slice(h, 12, 1) ++ slice(h, 3, 2)) ++ slice(h, 5, 1)) ++
          slice(h, 2, 1)) ++ slice(h, 6, 1)) ++ 0#4
      let subOp := slice(h, 10, 2)
      let op2 := slice(h, 5, 2)
      let immLwsp :=
        (((0#4 ++ slice(h, 2, 2)) ++ slice(h, 12, 1)) ++ slice(h, 4, 3)) ++ 0#2
      let immSwsp := ((0#4 ++ slice(h, 7, 2)) ++ slice(h, 9, 4)) ++ 0#2
      let r0 := $(qRvcQ0 (quartz| f3) (quartz| rs1p) (quartz| rdp)
        (quartz| immAddi4spn) (quartz| immLwSw))
      let r1 := $(qRvcQ1 (quartz| f3) (quartz| rd5) (quartz| rs2_5) (quartz| rs1p)
        (quartz| rdp) (quartz| bit12) (quartz| subOp) (quartz| op2)
        (quartz| imm6) (quartz| imm12S) (quartz| jOff21) (quartz| bOff13) (quartz| nz10))
      let r2 := $(qRvcQ2 (quartz| f3) (quartz| rd5) (quartz| rs2_5) (quartz| bit12)
        (quartz| immLwsp) (quartz| immSwsp))
      let res :=
        if q == 0#2 then r0
        else if q == 1#2 then r1
        else if q == 2#2 then r2
        else (0#1, 0#32)
      { valid := res.1, instr32 := res.2 : RvcOut.qtype })

/-! ## 3. PHOAS Well-Formedness & Bit-Exact Equivalence Proofs (`<= std3`) -/

theorem rvcOut_sizes : RvcOut.qtype.size = 33 ∧ RvcOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl⟩

theorem qRvcDecomp_wf : QFns.Wf (fun var fn => qRvcDecomp (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

private theorem rvc_ite_none_some (c : Bool) (v : BitVec 32) :
    let r : BitVec 1 × BitVec 32 :=
      if (BitVec.ofBool c != 0#1) = true then (0#1, 0#32) else (1#1, v)
    match (if c then none else some v) with
    | some i32 => r.1 = 1#1 ∧ r.2 = i32
    | none => r.1 = 0#1 ∧ r.2 = 0#32 := by
  cases c <;> exact ⟨rfl, rfl⟩

private theorem rvc_ite_branch (c : Bool)
    (rT rF : BitVec 1 × BitVec 32) (sT sF : Option (BitVec 32))
    (hT : match sT with | some i => rT.1 = 1#1 ∧ rT.2 = i | none => rT.1 = 0#1 ∧ rT.2 = 0#32)
    (hF : match sF with | some i => rF.1 = 1#1 ∧ rF.2 = i | none => rF.1 = 0#1 ∧ rF.2 = 0#32) :
    let r := if (BitVec.ofBool c != 0#1) = true then rT else rF
    match (if c then sT else sF) with
    | some i => r.1 = 1#1 ∧ r.2 = i
    | none => r.1 = 0#1 ∧ r.2 = 0#32 := by
  cases c
  · exact hF
  · exact hT

private theorem bv1_eq_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have hx : x = BitVec.ofNat 1 x.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hx]
  match hm : x.toNat with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => have := x.isLt; omega

private theorem bv2_eq_cases (x : BitVec 2) :
    x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have hx : x = BitVec.ofNat 2 x.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hx]
  match hm : x.toNat with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => have := x.isLt; omega

private theorem bv3_eq_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
    x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  have hx : x = BitVec.ofNat 3 x.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hx]
  match hm : x.toNat with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  | _ + 8 => have := x.isLt; omega

private theorem qRvcQ0_interp (f3 : BitVec 3) (rs1p rdp : BitVec 5)
    (immA immL : BitVec 12) :
    let r := (qRvcQ0 (var := QType.interp) (fn := QType.interpFn)
      (.var f3) (.var rs1p) (.var rdp) (.var immA) (.var immL)).interp
    match
      (if f3 == 0#3 then
        if immA == 0#12 then none
        else some (Spec.encI immA 2#5 0#3 rdp Rv32iSpec.opcOpImm)
      else if f3 == 2#3 then some (Spec.encI immL rs1p 2#3 rdp Spec.opcLoad)
      else if f3 == 6#3 then some (Spec.encS immL rdp rs1p 2#3 Spec.opcStore)
      else none) with
    | some i32 => r.1 = 1#1 ∧ r.2 = i32
    | none => r.1 = 0#1 ∧ r.2 = 0#32 := by
  rcases bv3_eq_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rvc_ite_none_some (immA == 0#12)
      (Spec.encI immA 2#5 0#3 rdp Rv32iSpec.opcOpImm)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem qRvcQ1_interp (f3 : BitVec 3) (rd5 rs2_5 rs1p rdp : BitVec 5)
    (bit12 : BitVec 1) (subOp op2 : BitVec 2) (imm6 : BitVec 6)
    (imm12S : BitVec 12) (jOff21 : BitVec 21) (bOff13 : BitVec 13) (nz10 : BitVec 10) :
    let r := (qRvcQ1 (var := QType.interp) (fn := QType.interpFn)
      (.var f3) (.var rd5) (.var rs2_5) (.var rs1p) (.var rdp)
      (.var bit12) (.var subOp) (.var op2)
      (.var imm6) (.var imm12S) (.var jOff21) (.var bOff13) (.var nz10)).interp
    match
      (if f3 == 0#3 then some (Spec.encI imm12S rd5 0#3 rd5 Rv32iSpec.opcOpImm)
      else if f3 == 1#3 then some (Spec.encJ jOff21 1#5)
      else if f3 == 2#3 then some (Spec.encI imm12S 0#5 0#3 rd5 Rv32iSpec.opcOpImm)
      else if f3 == 3#3 then
        if rd5 == 2#5 then
          if nz10 == 0#10 then none
          else some (Spec.encI (nz10.signExtend 12) 2#5 0#3 2#5 Rv32iSpec.opcOpImm)
        else
          if imm6 == 0#6 then none
          else some (Spec.encU (imm6.signExtend 20) rd5 Rv32iSpec.opcLui)
      else if f3 == 4#3 then
        if subOp == 0#2 then
          if bit12 != 0#1 then none
          else some (Spec.encI (0#7 ++ rs2_5) rs1p 5#3 rs1p Rv32iSpec.opcOpImm)
        else if subOp == 1#2 then
          if bit12 != 0#1 then none
          else some (Spec.encI (0x20#7 ++ rs2_5) rs1p 5#3 rs1p Rv32iSpec.opcOpImm)
        else if subOp == 2#2 then some (Spec.encI imm12S rs1p 7#3 rs1p Rv32iSpec.opcOpImm)
        else
          if bit12 != 0#1 then none
          else
            if op2 == 0#2 then some (Spec.encR 0x20#7 rdp rs1p 0#3 rs1p Rv32iSpec.opcOp)
            else if op2 == 1#2 then some (Spec.encR 0x00#7 rdp rs1p 4#3 rs1p Rv32iSpec.opcOp)
            else if op2 == 2#2 then some (Spec.encR 0x00#7 rdp rs1p 6#3 rs1p Rv32iSpec.opcOp)
            else some (Spec.encR 0x00#7 rdp rs1p 7#3 rs1p Rv32iSpec.opcOp)
      else if f3 == 5#3 then some (Spec.encJ jOff21 0#5)
      else if f3 == 6#3 then some (Spec.encB bOff13 0#5 rs1p 0#3)
      else some (Spec.encB bOff13 0#5 rs1p 1#3)) with
    | some i32 => r.1 = 1#1 ∧ r.2 = i32
    | none => r.1 = 0#1 ∧ r.2 = 0#32 := by
  rcases bv3_eq_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact rvc_ite_branch (rd5 == 2#5)
      (if (BitVec.ofBool (nz10 == 0#10) != 0#1) = true then (0#1, 0#32)
       else (1#1, Spec.encI (nz10.signExtend 12) 2#5 0#3 2#5 Rv32iSpec.opcOpImm))
      (if (BitVec.ofBool (imm6 == 0#6) != 0#1) = true then (0#1, 0#32)
       else (1#1, Spec.encU (imm6.signExtend 20) rd5 Rv32iSpec.opcLui))
      (if nz10 == 0#10 then none
       else some (Spec.encI (nz10.signExtend 12) 2#5 0#3 2#5 Rv32iSpec.opcOpImm))
      (if imm6 == 0#6 then none
       else some (Spec.encU (imm6.signExtend 20) rd5 Rv32iSpec.opcLui))
      (rvc_ite_none_some (nz10 == 0#10)
        (Spec.encI (nz10.signExtend 12) 2#5 0#3 2#5 Rv32iSpec.opcOpImm))
      (rvc_ite_none_some (imm6 == 0#6)
        (Spec.encU (imm6.signExtend 20) rd5 Rv32iSpec.opcLui))
  · rcases bv2_eq_cases subOp with rfl | rfl | rfl | rfl
    · rcases bv1_eq_cases bit12 with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · rcases bv1_eq_cases bit12 with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rcases bv1_eq_cases bit12 with rfl | rfl
      · rcases bv2_eq_cases op2 with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem qRvcQ2_interp (f3 : BitVec 3) (rd5 rs2_5 : BitVec 5)
    (bit12 : BitVec 1) (immLw immSw : BitVec 12) :
    let r := (qRvcQ2 (var := QType.interp) (fn := QType.interpFn)
      (.var f3) (.var rd5) (.var rs2_5) (.var bit12) (.var immLw) (.var immSw)).interp
    match
      (if f3 == 0#3 then
        if bit12 != 0#1 then none
        else some (Spec.encI (0#7 ++ rs2_5) rd5 1#3 rd5 Rv32iSpec.opcOpImm)
      else if f3 == 2#3 then
        if rd5 == 0#5 then none
        else some (Spec.encI immLw 2#5 2#3 rd5 Spec.opcLoad)
      else if f3 == 4#3 then
        if bit12 == 0#1 then
          if rs2_5 == 0#5 then
            if rd5 == 0#5 then none
            else some (Spec.encI 0#12 rd5 0#3 0#5 Rv32iSpec.opcJalr)
          else some (Spec.encR 0#7 rs2_5 0#5 0#3 rd5 Rv32iSpec.opcOp)
        else
          if rs2_5 == 0#5 then
            if rd5 == 0#5 then some 0x00100073#32
            else some (Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr)
          else some (Spec.encR 0#7 rs2_5 rd5 0#3 rd5 Rv32iSpec.opcOp)
      else if f3 == 6#3 then some (Spec.encS immSw rs2_5 2#5 2#3 Spec.opcStore)
      else none) with
    | some i32 => r.1 = 1#1 ∧ r.2 = i32
    | none => r.1 = 0#1 ∧ r.2 = 0#32 := by
  rcases bv3_eq_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases bv1_eq_cases bit12 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact rvc_ite_none_some (rd5 == 0#5)
      (Spec.encI immLw 2#5 2#3 rd5 Spec.opcLoad)
  · exact ⟨rfl, rfl⟩
  · rcases bv1_eq_cases bit12 with rfl | rfl
    · exact rvc_ite_branch (rs2_5 == 0#5)
        (if (BitVec.ofBool (rd5 == 0#5) != 0#1) = true then (0#1, 0#32)
         else (1#1, Spec.encI 0#12 rd5 0#3 0#5 Rv32iSpec.opcJalr))
        (1#1, Spec.encR 0#7 rs2_5 0#5 0#3 rd5 Rv32iSpec.opcOp)
        (if rd5 == 0#5 then none else some (Spec.encI 0#12 rd5 0#3 0#5 Rv32iSpec.opcJalr))
        (some (Spec.encR 0#7 rs2_5 0#5 0#3 rd5 Rv32iSpec.opcOp))
        (rvc_ite_none_some (rd5 == 0#5) (Spec.encI 0#12 rd5 0#3 0#5 Rv32iSpec.opcJalr))
        ⟨rfl, rfl⟩
    · exact rvc_ite_branch (rs2_5 == 0#5)
        (if (BitVec.ofBool (rd5 == 0#5) != 0#1) = true then (1#1, 0x00100073#32)
         else (1#1, Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr))
        (1#1, Spec.encR 0#7 rs2_5 rd5 0#3 rd5 Rv32iSpec.opcOp)
        (if rd5 == 0#5 then some 0x00100073#32
         else some (Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr))
        (some (Spec.encR 0#7 rs2_5 rd5 0#3 rd5 Rv32iSpec.opcOp))
        (rvc_ite_branch (rd5 == 0#5)
          (1#1, 0x00100073#32)
          (1#1, Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr)
          (some 0x00100073#32)
          (some (Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr))
          ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
        ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem qRvcDecomp_eq_spec_strong (h : BitVec 16) :
    let o := RvcOut.ofQ ((qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp h)
    match Spec.rvcExpand h with
    | some i32 => o.valid = 1#1 ∧ o.instr32 = i32
    | none => o.valid = 0#1 ∧ o.instr32 = 0#32 := by
  dsimp only [qRvcDecomp, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QPath.upd, QType.structUpdAt, RvcOut.qtype, RvcOut.ofQ,
    QType.default, QType.defaultStruct, Spec.rvcExpand, Spec.rvcRegPrime]
  rcases bv2_eq_cases (h.extractLsb' 0 2) with hq | hq | hq | hq
  · simp only [hq]
    exact qRvcQ0_interp (h.extractLsb' 13 3) (1#2 ++ h.extractLsb' 7 3)
      (1#2 ++ h.extractLsb' 2 3)
      (0#2 ++ h.extractLsb' 7 4 ++ h.extractLsb' 11 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 6 1 ++ 0#2)
      (0#5 ++ h.extractLsb' 5 1 ++ h.extractLsb' 10 3 ++ h.extractLsb' 6 1 ++ 0#2)
  · simp only [hq]
    exact qRvcQ1_interp (h.extractLsb' 13 3) (h.extractLsb' 7 5) (h.extractLsb' 2 5)
      (1#2 ++ h.extractLsb' 7 3) (1#2 ++ h.extractLsb' 2 3) (h.extractLsb' 12 1)
      (h.extractLsb' 10 2) (h.extractLsb' 5 2)
      (h.extractLsb' 12 1 ++ h.extractLsb' 2 5)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 2 5).signExtend 12)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 8 1 ++ h.extractLsb' 9 2 ++
        h.extractLsb' 6 1 ++ h.extractLsb' 7 1 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 11 1 ++ h.extractLsb' 3 3 ++ 0#1).signExtend 21)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 5 2 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 10 2 ++ h.extractLsb' 3 2 ++ 0#1).signExtend 13)
      (h.extractLsb' 12 1 ++ h.extractLsb' 3 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 2 1 ++ h.extractLsb' 6 1 ++ 0#4)
  · simp only [hq]
    exact qRvcQ2_interp (h.extractLsb' 13 3) (h.extractLsb' 7 5) (h.extractLsb' 2 5)
      (h.extractLsb' 12 1)
      (0#4 ++ h.extractLsb' 2 2 ++ h.extractLsb' 12 1 ++ h.extractLsb' 4 3 ++ 0#2)
      (0#4 ++ h.extractLsb' 7 2 ++ h.extractLsb' 9 4 ++ 0#2)
  · simp only [hq]
    exact ⟨rfl, rfl⟩

/-- Bit-for-bit denotational equivalence between `qRvcDecomp` and `Spec.rvcExpand` (`<= std3`). -/
theorem qRvcDecomp_eq_spec (h : BitVec 16) :
    let o := RvcOut.ofQ ((qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp h)
    match Spec.rvcExpand h with
    | some i32 => o.valid = 1#1 ∧ o.instr32 = i32
    | none => o.valid = 0#1 := by
  have hs := qRvcDecomp_eq_spec_strong h
  dsimp only at hs ⊢
  cases hExp : Spec.rvcExpand h with
  | none =>
    rw [hExp] at hs
    exact hs.1
  | some i32 =>
    rw [hExp] at hs
    exact hs

/-- Invalid and Quadrant-`11` halfwords produce `{ valid := 0#1, instr32 := 0#32 }` (`<= std3`). -/
theorem qRvcDecomp_none_zero (h : BitVec 16) (hNone : Spec.rvcExpand h = none) :
    let o := RvcOut.ofQ ((qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp h)
    o.valid = 0#1 ∧ o.instr32 = 0#32 := by
  have hs := qRvcDecomp_eq_spec_strong h
  dsimp only at hs ⊢
  rw [hNone] at hs
  exact hs

#assert_std3 rvcOut_sizes
#assert_std3 qRvcDecomp_wf
#assert_std3 qRvcDecomp_eq_spec
#assert_std3 qRvcDecomp_none_zero

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
