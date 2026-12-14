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
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Synthesizable Quartz `RV32EC + Zcb` (`16 → 32`) Decompressor
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
combinational Quartz `QFns` circuit extending `Tv0Bio.RvcDecomp.qRvcDecomp` with all **11**
ratified RV32 `Zcb` (Extra Compressed Integer) instructions (`0` FFs, `~250 µm²` combinational):
- **Quadrant `00` (`f3 = 4`, `c[15:10] = 6'b1000xx`):**
  - `C.LBU rd', uimm(rs1')` (`0x8000/0xfc03`, `uimm = {c[5], c[6]}`) → `LBU rd', uimm(rs1')`
  - `C.LHU rd', uimm(rs1')` (`0x8400/0xfc43`, `uimm = {c[5], 0}`)    → `LHU rd', uimm(rs1')`
  - `C.LH  rd', uimm(rs1')` (`0x8440/0xfc43`, `uimm = {c[5], 0}`)    → `LH  rd', uimm(rs1')`
  - `C.SB rs2', uimm(rs1')` (`0x8800/0xfc03`, `uimm = {c[5], c[6]}`) → `SB rs2', uimm(rs1')`
  - `C.SH rs2', uimm(rs1')` (`0x8c00/0xfc43`, `uimm = {c[5], 0}`)    → `SH rs2', uimm(rs1')`
- **Quadrant `01` (`f3 = 4`, `c[15:10] = 6'b100111`):**
  - `C.MUL    rd', rs2'` (`0x9c41/0xfc63`, `c[6:5] = 2'b10`) → `MUL rd', rd', rs2'`
  - `C.ZEXT.B rd'`       (`0x9c61/0xfc7f`, `c[6:2] = 5'b11000`) → `ANDI rd', rd', 0xFF`
  - `C.SEXT.B rd'`       (`0x9c65/0xfc7f`, `c[6:2] = 5'b11001`) → `SEXT.B rd', rd'` (`0x604`)
  - `C.ZEXT.H rd'`       (`0x9c69/0xfc7f`, `c[6:2] = 5'b11010`) → `ZEXT.H rd', rd'` (`PACK x0`)
  - `C.SEXT.H rd'`       (`0x9c6d/0xfc7f`, `c[6:2] = 5'b11011`) → `SEXT.H rd', rd'` (`0x605`)
  - `C.NOT    rd'`       (`0x9c75/0xfc7f`, `c[6:2] = 5'b11101`) → `XORI rd', rd', -1`

All RV64-only `Zcb` encodings (`C.SUBW`, `C.ADDW`, `C.ZEXT.W`) and reserved slots return
`{ valid := 0#1, instr32 := 0#32 }`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Examples
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp

@[expose] public section

/-! ## 1. Pure Reference Specification (`zcbExpand`, `rvcZcbExpand`) -/

/-- Pure specification of the 11 ratified RV32 `Zcb` compressed encodings (`none` outside `Zcb`,
completely disjoint from standard RV32C `Spec.rvcExpand`). -/
def zcbExpand (h : BitVec 16) : Option (BitVec 32) :=
  let q     := h.extractLsb' 0 2
  let f3    := h.extractLsb' 13 3
  let b12   := h.extractLsb' 12 1
  let subOp := h.extractLsb' 10 2
  let rs1p  := 1#2 ++ h.extractLsb' 7 3
  let rdp   := 1#2 ++ h.extractLsb' 2 3
  let b6    := h.extractLsb' 6 1
  let b5    := h.extractLsb' 5 1
  let op2   := h.extractLsb' 5 2
  let rs2p3 := h.extractLsb' 2 3
  let uimmB : BitVec 12 := (0#10 ++ b5) ++ b6
  let uimmH : BitVec 12 := (0#10 ++ b5) ++ 0#1
  if q == 0#2 then
    if f3 == 4#3 then
      if b12 == 0#1 then
        if subOp == 0#2 then
          some (Spec.encI uimmB rs1p 4#3 rdp Spec.opcLoad)
        else if subOp == 1#2 then
          if b6 == 0#1 then some (Spec.encI uimmH rs1p 5#3 rdp Spec.opcLoad)
          else some (Spec.encI uimmH rs1p 1#3 rdp Spec.opcLoad)
        else if subOp == 2#2 then
          some (Spec.encS uimmB rdp rs1p 0#3 Spec.opcStore)
        else
          if b6 == 0#1 then some (Spec.encS uimmH rdp rs1p 1#3 Spec.opcStore)
          else none
      else none
    else none
  else if q == 1#2 then
    if f3 == 4#3 then
      if b12 == 1#1 then
        if subOp == 3#2 then
          if op2 == 2#2 then
            some (Spec.encR 0x01#7 rdp rs1p 0#3 rs1p Rv32iSpec.opcOp)
          else if op2 == 3#2 then
            if rs2p3 == 0#3 then some (Spec.encI 0x0FF#12 rs1p 7#3 rs1p Rv32iSpec.opcOpImm)
            else if rs2p3 == 1#3 then some (Spec.encI 0x604#12 rs1p 1#3 rs1p Rv32iSpec.opcOpImm)
            else if rs2p3 == 2#3 then some (Spec.encR 0x04#7 0#5 rs1p 4#3 rs1p Rv32iSpec.opcOp)
            else if rs2p3 == 3#3 then some (Spec.encI 0x605#12 rs1p 1#3 rs1p Rv32iSpec.opcOpImm)
            else if rs2p3 == 5#3 then some (Spec.encI 0xFFF#12 rs1p 4#3 rs1p Rv32iSpec.opcOpImm)
            else none
          else none
        else none
      else none
    else none
  else none

/-- Complete RV32EC + `Zcb` `16 → 32` expansion specification. -/
def rvcZcbExpand (h : BitVec 16) : Option (BitVec 32) :=
  match Spec.rvcExpand h with
  | some w => some w
  | none => zcbExpand h

/-! ## 2. Synthesizable Combinational Quartz `Zcb` Decoder (`qZcbSubFn`, `qRvcZcbDecomp`) -/

/-- Combinational Quartz `Zcb` decoder for Quadrant `00` (`C.LBU/LHU/LH/SB/SH`) and Quadrant `01`
(`C.MUL/ZEXT.B/SEXT.B/ZEXT.H/SEXT.H/NOT`). -/
def qZcbSub {var fn}
    (q : QExpr var fn (.bits 2)) (f3 : QExpr var fn (.bits 3))
    (b12 : QExpr var fn .bool) (subOp op2 : QExpr var fn (.bits 2))
    (rs1p rdp : QExpr var fn (.bits 5))
    (b6 : QExpr var fn .bool) (rs2p3 : QExpr var fn (.bits 3))
    (uimmB uimmH : QExpr var fn (.bits 12)) :
    QExpr var fn (.pair .bool (.bits 32)) :=
  (quartz|
    if $q == 0#2 then
      if $f3 == 4#3 then
        if $b12 == 0#1 then
          if $subOp == 0#2 then
            (1#1, $(qEncI uimmB rs1p (quartz| 4#3) rdp (quartz| 0x03#7)))
          else if $subOp == 1#2 then
            if $b6 == 0#1 then
              (1#1, $(qEncI uimmH rs1p (quartz| 5#3) rdp (quartz| 0x03#7)))
            else
              (1#1, $(qEncI uimmH rs1p (quartz| 1#3) rdp (quartz| 0x03#7)))
          else if $subOp == 2#2 then
            (1#1, $(qEncS uimmB rdp rs1p (quartz| 0#3) (quartz| 0x23#7)))
          else
            if $b6 == 0#1 then
              (1#1, $(qEncS uimmH rdp rs1p (quartz| 1#3) (quartz| 0x23#7)))
            else (0#1, 0#32)
        else (0#1, 0#32)
      else (0#1, 0#32)
    else if $q == 1#2 then
      if $f3 == 4#3 then
        if $b12 == 1#1 then
          if $subOp == 3#2 then
            if $op2 == 2#2 then
              (1#1, $(qEncR (quartz| 0x01#7) rdp rs1p (quartz| 0#3) rs1p (quartz| 0x33#7)))
            else if $op2 == 3#2 then
              if $rs2p3 == 0#3 then
                (1#1, $(qEncI (quartz| 0x0FF#12) rs1p (quartz| 7#3) rs1p (quartz| 0x13#7)))
              else if $rs2p3 == 1#3 then
                (1#1, $(qEncI (quartz| 0x604#12) rs1p (quartz| 1#3) rs1p (quartz| 0x13#7)))
              else if $rs2p3 == 2#3 then
                (1#1, $(qEncR (quartz| 0x04#7) (quartz| 0#5) rs1p
                  (quartz| 4#3) rs1p (quartz| 0x33#7)))
              else if $rs2p3 == 3#3 then
                (1#1, $(qEncI (quartz| 0x605#12) rs1p (quartz| 1#3) rs1p (quartz| 0x13#7)))
              else if $rs2p3 == 5#3 then
                (1#1, $(qEncI (quartz| 0xFFF#12) rs1p (quartz| 4#3) rs1p (quartz| 0x13#7)))
              else (0#1, 0#32)
            else (0#1, 0#32)
          else (0#1, 0#32)
        else (0#1, 0#32)
      else (0#1, 0#32)
    else (0#1, 0#32))

/-- Standalone `Zcb` sub-decoder `QFns`. -/
def qZcbSubFn {var fn} : QFns var fn (.bits 16) RvcOut.qtype :=
  (quartz|
    fn zcb_decomp (h) :=
      let q := slice(h, 0, 2)
      let f3 := slice(h, 13, 3)
      let b12 := slice(h, 12, 1)
      let subOp := slice(h, 10, 2)
      let rs1p := 1#2 ++ slice(h, 7, 3)
      let rdp := 1#2 ++ slice(h, 2, 3)
      let b6 := slice(h, 6, 1)
      let b5 := slice(h, 5, 1)
      let op2 := slice(h, 5, 2)
      let rs2p3 := slice(h, 2, 3)
      let uimmB := (0#10 ++ b5) ++ b6
      let uimmH := (0#10 ++ b5) ++ 0#1
      let zcb := $(qZcbSub (quartz| q) (quartz| f3) (quartz| b12) (quartz| subOp)
        (quartz| op2) (quartz| rs1p) (quartz| rdp) (quartz| b6) (quartz| rs2p3)
        (quartz| uimmB) (quartz| uimmH))
      { valid := zcb.1, instr32 := zcb.2 : RvcOut.qtype })

/-- Unified field-wise `RV32EC + Zcb` combinational decoder body: computes shared small control and
operand fields (`valid`, `fmt`, `opc`, `f7`, `rd`, `rs1`, `rs2`, `fn3`, `imm12`) once and assembles
the 32-bit instruction once (`0` FFs, `~-440 µm²` vs dual-decoder mux!). -/
def qRvcZcbBody {var fn}
    (q : QExpr var fn (.bits 2)) (f3 : QExpr var fn (.bits 3))
    (b12 : QExpr var fn .bool) (subOp op2 : QExpr var fn (.bits 2))
    (b6 : QExpr var fn .bool) (rs2p3 : QExpr var fn (.bits 3))
    (rd5 rs2_5 rs1p rdp : QExpr var fn (.bits 5))
    (immAddi4spn immLwSw : QExpr var fn (.bits 12))
    (imm6 : QExpr var fn (.bits 6)) (imm12S : QExpr var fn (.bits 12))
    (nz10 : QExpr var fn (.bits 10))
    (immLwsp immSwsp uimmB uimmH : QExpr var fn (.bits 12))
    (jOff21 : QExpr var fn (.bits 21)) (bOff13 : QExpr var fn (.bits 13)) :
    QEExpr var fn (.pair .bool (.bits 32)) :=
  (quartz|
    let valid :=
      if $q == 0#2 then
        if $f3 == 0#3 then $immAddi4spn != 0#12
        else if $f3 == 2#3 then 1#1
        else if $f3 == 4#3 then
          if $b12 == 0#1 then
            if $subOp == 3#2 then (if $b6 == 0#1 then 1#1 else 0#1) else 1#1
          else 0#1
        else if $f3 == 6#3 then 1#1
        else 0#1
      else if $q == 1#2 then
        if $f3 == 3#3 then (if $rd5 == 2#5 then $nz10 != 0#10 else $imm6 != 0#6)
        else if $f3 == 4#3 then
          if $subOp == 0#2 then (if $b12 == 0#1 then 1#1 else 0#1)
          else if $subOp == 1#2 then (if $b12 == 0#1 then 1#1 else 0#1)
          else if $subOp == 2#2 then 1#1
          else if $b12 == 0#1 then 1#1
          else if $op2 == 2#2 then 1#1
          else if $op2 == 3#2 then
            if $rs2p3 == 0#3 then 1#1
            else if $rs2p3 == 1#3 then 1#1
            else if $rs2p3 == 2#3 then 1#1
            else if $rs2p3 == 3#3 then 1#1
            else if $rs2p3 == 5#3 then 1#1
            else 0#1
          else 0#1
        else 1#1
      else if $q == 2#2 then
        if $f3 == 0#3 then (if $b12 == 0#1 then 1#1 else 0#1)
        else if $f3 == 2#3 then $rd5 != 0#5
        else if $f3 == 4#3 then
          if $b12 == 1#1 then 1#1
          else if $rs2_5 != 0#5 then 1#1
          else $rd5 != 0#5
        else if $f3 == 6#3 then 1#1
        else 0#1
      else 0#1
    let fmt :=
      if $q == 0#2 then
        if $f3 == 6#3 then 1#3
        else if $f3 == 4#3 then
          if $subOp == 2#2 then 1#3 else if $subOp == 3#2 then 1#3 else 0#3
        else 0#3
      else if $q == 1#2 then
        if $f3 == 1#3 then 4#3
        else if $f3 == 5#3 then 4#3
        else if $f3 == 3#3 then (if $rd5 == 2#5 then 0#3 else 5#3)
        else if $f3 == 6#3 then 3#3
        else if $f3 == 7#3 then 3#3
        else if $f3 == 4#3 then
          if $subOp == 3#2 then
            if $b12 == 0#1 then 2#3
            else if $op2 == 2#2 then 2#3
            else if $op2 == 3#2 then (if $rs2p3 == 2#3 then 2#3 else 0#3)
            else 0#3
          else 0#3
        else 0#3
      else
        if $f3 == 6#3 then 1#3
        else if $f3 == 4#3 then
          if $rs2_5 != 0#5 then 2#3
          else if $b12 == 1#1 then (if $rd5 == 0#5 then 6#3 else 0#3)
          else 0#3
        else 0#3
    let opc :=
      if fmt == 1#3 then 0x23#7
      else if fmt == 2#3 then 0x33#7
      else if $q == 0#2 then
        if $f3 == 2#3 then 0x03#7 else if $f3 == 4#3 then 0x03#7 else 0x13#7
      else if $q == 2#2 then
        if $f3 == 2#3 then 0x03#7 else if $f3 == 4#3 then 0x67#7 else 0x13#7
      else 0x13#7
    let f7 :=
      if $q == 1#2 then
        if $b12 == 0#1 then (if $op2 == 0#2 then 0x20#7 else 0x00#7)
        else if $op2 == 2#2 then 0x01#7
        else 0x04#7
      else 0x00#7
    let rd :=
      if $q == 0#2 then $rdp
      else if $q == 1#2 then
        if $f3 == 1#3 then 1#5
        else if $f3 == 5#3 then 0#5
        else if $f3 == 4#3 then $rs1p
        else $rd5
      else
        if $f3 == 4#3 then
          if $rs2_5 == 0#5 then (if $b12 == 1#1 then 1#5 else 0#5) else $rd5
        else $rd5
    let rs1 :=
      if $q == 0#2 then (if $f3 == 0#3 then 2#5 else $rs1p)
      else if $q == 1#2 then
        if $f3 == 0#3 then $rd5
        else if $f3 == 2#3 then 0#5
        else if $f3 == 3#3 then 2#5
        else $rs1p
      else
        if $f3 == 2#3 then 2#5
        else if $f3 == 6#3 then 2#5
        else if $f3 == 4#3 then
          if $b12 == 0#1 then (if $rs2_5 != 0#5 then 0#5 else $rd5) else $rd5
        else $rd5
    let rs2 :=
      if $q == 0#2 then $rdp
      else if $q == 1#2 then
        if $b12 == 1#1 then (if $op2 == 3#2 then 0#5 else $rdp) else $rdp
      else $rs2_5
    let fn3 :=
      if $q == 0#2 then
        if $f3 == 0#3 then 0#3
        else if $f3 == 4#3 then
          if $subOp == 0#2 then 4#3
          else if $subOp == 1#2 then (if $b6 == 0#1 then 5#3 else 1#3)
          else if $subOp == 2#2 then 0#3
          else 1#3
        else 2#3
      else if $q == 1#2 then
        if $f3 == 7#3 then 1#3
        else if $f3 == 4#3 then
          if $subOp == 0#2 then 5#3
          else if $subOp == 1#2 then 5#3
          else if $subOp == 2#2 then 7#3
          else if $b12 == 0#1 then
            if $op2 == 0#2 then 0#3
            else if $op2 == 1#2 then 4#3
            else if $op2 == 2#2 then 6#3
            else 7#3
          else if $op2 == 2#2 then 0#3
          else if $rs2p3 == 0#3 then 7#3
          else if $rs2p3 == 1#3 then 1#3
          else if $rs2p3 == 3#3 then 1#3
          else 4#3
        else 0#3
      else
        if $f3 == 0#3 then 1#3
        else if $f3 == 4#3 then 0#3
        else 2#3
    let imm12 :=
      if $q == 0#2 then
        if $f3 == 0#3 then $immAddi4spn
        else if $f3 == 4#3 then
          if $subOp == 0#2 then $uimmB
          else if $subOp == 2#2 then $uimmB
          else $uimmH
        else $immLwSw
      else if $q == 1#2 then
        if $f3 == 3#3 then sext(12, $nz10)
        else if $f3 == 4#3 then
          if $subOp == 0#2 then (0#7 ++ $rs2_5)
          else if $subOp == 1#2 then (0x20#7 ++ $rs2_5)
          else if $subOp == 2#2 then $imm12S
          else if $rs2p3 == 0#3 then 0x0FF#12
          else if $rs2p3 == 1#3 then 0x604#12
          else if $rs2p3 == 3#3 then 0x605#12
          else 0xFFF#12
        else $imm12S
      else
        if $f3 == 0#3 then (0#7 ++ $rs2_5)
        else if $f3 == 2#3 then $immLwsp
        else if $f3 == 6#3 then $immSwsp
        else 0#12
    let raw32 :=
      if fmt == 0#3 then
        $(qEncI (quartz| imm12) (quartz| rs1) (quartz| fn3) (quartz| rd) (quartz| opc))
      else if fmt == 1#3 then
        $(qEncS (quartz| imm12) (quartz| rs2) (quartz| rs1) (quartz| fn3) (quartz| opc))
      else if fmt == 2#3 then
        $(qEncR (quartz| f7) (quartz| rs2) (quartz| rs1) (quartz| fn3) (quartz| rd) (quartz| opc))
      else if fmt == 3#3 then
        $(qEncB bOff13 (quartz| 0#5) (quartz| rs1) (quartz| fn3))
      else if fmt == 4#3 then
        $(qEncJ jOff21 (quartz| rd))
      else if fmt == 5#3 then
        $(qEncU (quartz| sext(20, $imm6)) (quartz| rd) (quartz| 0x37#7))
      else 0x00100073#32
    if valid then (1#1, raw32) else (0#1, 0#32))

/-- Synthesizable combinational Quartz `RV32EC + Zcb` `16 → 32` decompressor (`QFns`).
Unified single-pass field-wise decoder sharing all operand/opcode/immediate wires (`0` FFs). -/
def qRvcZcbDecomp {var fn} : QFns var fn (.bits 16) RvcOut.qtype :=
  (quartz|
    fn rvc_zcb_decomp (h) :=
      let q := slice(h, 0, 2)
      let f3 := slice(h, 13, 3)
      let b12 := slice(h, 12, 1)
      let subOp := slice(h, 10, 2)
      let op2 := slice(h, 5, 2)
      let b6 := slice(h, 6, 1)
      let b5 := slice(h, 5, 1)
      let rs2p3 := slice(h, 2, 3)
      let rd5 := slice(h, 7, 5)
      let rs2_5 := slice(h, 2, 5)
      let rs1p := 1#2 ++ slice(h, 7, 3)
      let rdp := 1#2 ++ slice(h, 2, 3)
      let immAddi4spn :=
        ((((0#2 ++ slice(h, 7, 4)) ++ slice(h, 11, 2)) ++ b5) ++ b6) ++ 0#2
      let immLwSw := (((0#5 ++ b5) ++ slice(h, 10, 3)) ++ b6) ++ 0#2
      let imm6 := b12 ++ rs2_5
      let imm12S := sext(12, imm6)
      let nz10 := ((((b12 ++ slice(h, 3, 2)) ++ b5) ++ slice(h, 2, 1)) ++ b6) ++ 0#4
      let immLwsp := (((0#4 ++ slice(h, 2, 2)) ++ b12) ++ slice(h, 4, 3)) ++ 0#2
      let immSwsp := ((0#4 ++ slice(h, 7, 2)) ++ slice(h, 9, 4)) ++ 0#2
      let uimmB := (0#10 ++ b5) ++ b6
      let uimmH := (0#10 ++ b5) ++ 0#1
      let jOff12 :=
        (((((((b12 ++ slice(h, 8, 1)) ++ slice(h, 9, 2)) ++ b6) ++
          slice(h, 7, 1)) ++ slice(h, 2, 1)) ++ slice(h, 11, 1)) ++ slice(h, 3, 3)) ++ 0#1
      let jOff21 := sext(21, jOff12)
      let bOff9 := ((((b12 ++ op2) ++ slice(h, 2, 1)) ++ subOp) ++ slice(h, 3, 2)) ++ 0#1
      let bOff13 := sext(13, bOff9)
      let res := $(qRvcZcbBody (quartz| q) (quartz| f3) (quartz| b12) (quartz| subOp)
        (quartz| op2) (quartz| b6) (quartz| rs2p3) (quartz| rd5) (quartz| rs2_5)
        (quartz| rs1p) (quartz| rdp) (quartz| immAddi4spn) (quartz| immLwSw)
        (quartz| imm6) (quartz| imm12S) (quartz| nz10) (quartz| immLwsp) (quartz| immSwsp)
        (quartz| uimmB) (quartz| uimmH) (quartz| jOff21) (quartz| bOff13))
      { valid := res.1, instr32 := res.2 : RvcOut.qtype })

/-! ## 3. Machine-Checked Proofs & Exhaustive `Zcb` Vector Audits (`<= std3`) -/

theorem qZcbSubFn_wf :
    QFns.Wf (fun var fn => qZcbSubFn (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qRvcZcbDecomp_wf :
    QFns.Wf (fun var fn => qRvcZcbDecomp (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem rvcZcbExpand_extends_rvc (h : BitVec 16) (w : BitVec 32)
    (hBase : Spec.rvcExpand h = some w) :
    rvcZcbExpand h = some w := by
  unfold rvcZcbExpand; rw [hBase]

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x; decide
private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
    x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by revert x; decide

private theorem qZcbSubFn_eq_spec (h : BitVec 16) :
    let out := RvcOut.ofQ ((qZcbSubFn (var := QType.interp) (fn := QType.interpFn)).interp h)
    match zcbExpand h with
    | some w => out.valid = 1#1 ∧ out.instr32 = w
    | none => out.valid = 0#1 ∧ out.instr32 = 0#32 := by
  dsimp only [qZcbSubFn, qZcbSub, zcbExpand, QFns.interp, QEExpr.interp, QExpr.interp,
    QBinop.interp, QUnop.interp, RvcOut.ofQ, RvcOut.qtype, QType.default, QType.defaultStruct,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    qEncI, qEncS, qEncR, Spec.encI, Spec.encS, Spec.encR,
    Spec.opcLoad, Spec.opcStore, Rv32iSpec.opcOp, Rv32iSpec.opcOpImm]
  generalize h.extractLsb' 0 2 = q
  generalize h.extractLsb' 13 3 = f3
  generalize h.extractLsb' 12 1 = b12
  generalize h.extractLsb' 10 2 = subOp
  generalize h.extractLsb' 5 2 = op2
  generalize h.extractLsb' 6 1 = b6
  generalize h.extractLsb' 2 3 = rs2p3
  rcases bv2_cases q with rfl | rfl | rfl | rfl
  · rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ⟨rfl, rfl⟩
    rcases bv1_cases b12 with rfl | rfl
    · rcases bv2_cases subOp with rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · rcases bv1_cases b6 with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rcases bv1_cases b6 with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ⟨rfl, rfl⟩
    rcases bv1_cases b12 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · rcases bv2_cases subOp with rfl | rfl | rfl | rfl
      all_goals try exact ⟨rfl, rfl⟩
      rcases bv2_cases op2 with rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rcases bv3_cases rs2p3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem qRvcZcbBody_q0
    (f3 : BitVec 3) (b12 : BitVec 1) (subOp op2 : BitVec 2)
    (b6 : BitVec 1) (rs2p3 : BitVec 3) (rd5 rs2_5 rs1p rdp : BitVec 5)
    (immAddi4spn immLwSw : BitVec 12) (imm6 : BitVec 6) (imm12S : BitVec 12)
    (nz10 : BitVec 10) (immLwsp immSwsp uimmB uimmH : BitVec 12)
    (jOff21 : BitVec 21) (bOff13 : BitVec 13) :
    let out := (qRvcZcbBody (var := QType.interp) (fn := QType.interpFn)
      (.var 0#2) (.var f3) (.var b12) (.var subOp) (.var op2) (.var b6) (.var rs2p3)
      (.var rd5) (.var rs2_5) (.var rs1p) (.var rdp) (.var immAddi4spn) (.var immLwSw)
      (.var imm6) (.var imm12S) (.var nz10) (.var immLwsp) (.var immSwsp)
      (.var uimmB) (.var uimmH) (.var jOff21) (.var bOff13)).interp
    let rvcSpec : Option (BitVec 32) :=
      if f3 == 0#3 then
        if immAddi4spn == 0#12 then none
        else some (Spec.encI immAddi4spn 2#5 0#3 rdp Rv32iSpec.opcOpImm)
      else if f3 == 2#3 then some (Spec.encI immLwSw rs1p 2#3 rdp Spec.opcLoad)
      else if f3 == 6#3 then some (Spec.encS immLwSw rdp rs1p 2#3 Spec.opcStore)
      else none
    let zcbSpec : Option (BitVec 32) :=
      if f3 == 4#3 then
        if b12 == 0#1 then
          if subOp == 0#2 then some (Spec.encI uimmB rs1p 4#3 rdp Spec.opcLoad)
          else if subOp == 1#2 then
            if b6 == 0#1 then some (Spec.encI uimmH rs1p 5#3 rdp Spec.opcLoad)
            else some (Spec.encI uimmH rs1p 1#3 rdp Spec.opcLoad)
          else if subOp == 2#2 then some (Spec.encS uimmB rdp rs1p 0#3 Spec.opcStore)
          else if b6 == 0#1 then some (Spec.encS uimmH rdp rs1p 1#3 Spec.opcStore)
          else none
        else none
      else none
    match (match rvcSpec with | some w => some w | none => zcbSpec) with
    | some i32 => out.1 = 1#1 ∧ out.2 = i32
    | none     => out.1 = 0#1 ∧ out.2 = 0#32 := by
  rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hA : (immAddi4spn == 0#12) <;>
      (dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp];
       simp only [bne, hA]; exact ⟨rfl, rfl⟩)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rcases bv1_cases b12 with rfl | rfl
    · rcases bv2_cases subOp with rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · rcases bv1_cases b6 with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rcases bv1_cases b6 with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem qRvcZcbBody_q1_f3_3
    (b12 : BitVec 1) (subOp op2 : BitVec 2)
    (b6 : BitVec 1) (rs2p3 : BitVec 3) (rd5 rs2_5 rs1p rdp : BitVec 5)
    (immAddi4spn immLwSw : BitVec 12) (imm6 : BitVec 6) (imm12S : BitVec 12)
    (nz10 : BitVec 10) (immLwsp immSwsp uimmB uimmH : BitVec 12)
    (jOff21 : BitVec 21) (bOff13 : BitVec 13) :
    let out := (qRvcZcbBody (var := QType.interp) (fn := QType.interpFn)
      (.var 1#2) (.var 3#3) (.var b12) (.var subOp) (.var op2) (.var b6) (.var rs2p3)
      (.var rd5) (.var rs2_5) (.var rs1p) (.var rdp) (.var immAddi4spn) (.var immLwSw)
      (.var imm6) (.var imm12S) (.var nz10) (.var immLwsp) (.var immSwsp)
      (.var uimmB) (.var uimmH) (.var jOff21) (.var bOff13)).interp
    let rvcSpec : Option (BitVec 32) :=
      if rd5 == 2#5 then
        if nz10 == 0#10 then none
        else some (Spec.encI (nz10.signExtend 12) 2#5 0#3 2#5 Rv32iSpec.opcOpImm)
      else
        if imm6 == 0#6 then none
        else some (Spec.encU (imm6.signExtend 20) rd5 Rv32iSpec.opcLui)
    match (match rvcSpec with | some w => some w | none => (none : Option (BitVec 32))) with
    | some i32 => out.1 = 1#1 ∧ out.2 = i32
    | none     => out.1 = 0#1 ∧ out.2 = 0#32 := by
  by_cases hRd2 : rd5 = 2#5
  · subst hRd2
    cases hNz : (nz10 == 0#10) <;>
      (dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp];
       simp only [bne, hNz]; exact ⟨rfl, rfl⟩)
  · have hBeq : (rd5 == 2#5) = false := beq_false_of_ne hRd2
    cases hI6 : (imm6 == 0#6) <;>
      (dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp];
       simp only [bne, hBeq, hI6]; exact ⟨rfl, rfl⟩)

private theorem qRvcZcbBody_q1
    (f3 : BitVec 3) (b12 : BitVec 1) (subOp op2 : BitVec 2)
    (b6 : BitVec 1) (rs2p3 : BitVec 3) (rd5 rs2_5 rs1p rdp : BitVec 5)
    (immAddi4spn immLwSw : BitVec 12) (imm6 : BitVec 6) (imm12S : BitVec 12)
    (nz10 : BitVec 10) (immLwsp immSwsp uimmB uimmH : BitVec 12)
    (jOff21 : BitVec 21) (bOff13 : BitVec 13) :
    let out := (qRvcZcbBody (var := QType.interp) (fn := QType.interpFn)
      (.var 1#2) (.var f3) (.var b12) (.var subOp) (.var op2) (.var b6) (.var rs2p3)
      (.var rd5) (.var rs2_5) (.var rs1p) (.var rdp) (.var immAddi4spn) (.var immLwSw)
      (.var imm6) (.var imm12S) (.var nz10) (.var immLwsp) (.var immSwsp)
      (.var uimmB) (.var uimmH) (.var jOff21) (.var bOff13)).interp
    let rvcSpec : Option (BitVec 32) :=
      if f3 == 0#3 then some (Spec.encI imm12S rd5 0#3 rd5 Rv32iSpec.opcOpImm)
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
          if b12 != 0#1 then none
          else some (Spec.encI (0#7 ++ rs2_5) rs1p 5#3 rs1p Rv32iSpec.opcOpImm)
        else if subOp == 1#2 then
          if b12 != 0#1 then none
          else some (Spec.encI (0x20#7 ++ rs2_5) rs1p 5#3 rs1p Rv32iSpec.opcOpImm)
        else if subOp == 2#2 then some (Spec.encI imm12S rs1p 7#3 rs1p Rv32iSpec.opcOpImm)
        else
          if b12 != 0#1 then none
          else if op2 == 0#2 then some (Spec.encR 0x20#7 rdp rs1p 0#3 rs1p Rv32iSpec.opcOp)
          else if op2 == 1#2 then some (Spec.encR 0x00#7 rdp rs1p 4#3 rs1p Rv32iSpec.opcOp)
          else if op2 == 2#2 then some (Spec.encR 0x00#7 rdp rs1p 6#3 rs1p Rv32iSpec.opcOp)
          else some (Spec.encR 0x00#7 rdp rs1p 7#3 rs1p Rv32iSpec.opcOp)
      else if f3 == 5#3 then some (Spec.encJ jOff21 0#5)
      else if f3 == 6#3 then some (Spec.encB bOff13 0#5 rs1p 0#3)
      else some (Spec.encB bOff13 0#5 rs1p 1#3)
    let zcbSpec : Option (BitVec 32) :=
      if f3 == 4#3 then
        if b12 == 1#1 then
          if subOp == 3#2 then
            if op2 == 2#2 then some (Spec.encR 0x01#7 rdp rs1p 0#3 rs1p Rv32iSpec.opcOp)
            else if op2 == 3#2 then
              if rs2p3 == 0#3 then some (Spec.encI 0x0FF#12 rs1p 7#3 rs1p Rv32iSpec.opcOpImm)
              else if rs2p3 == 1#3 then some (Spec.encI 0x604#12 rs1p 1#3 rs1p Rv32iSpec.opcOpImm)
              else if rs2p3 == 2#3 then some (Spec.encR 0x04#7 0#5 rs1p 4#3 rs1p Rv32iSpec.opcOp)
              else if rs2p3 == 3#3 then some (Spec.encI 0x605#12 rs1p 1#3 rs1p Rv32iSpec.opcOpImm)
              else if rs2p3 == 5#3 then some (Spec.encI 0xFFF#12 rs1p 4#3 rs1p Rv32iSpec.opcOpImm)
              else none
            else none
          else none
        else none
      else none
    match (match rvcSpec with | some w => some w | none => zcbSpec) with
    | some i32 => out.1 = 1#1 ∧ out.2 = i32
    | none     => out.1 = 0#1 ∧ out.2 = 0#32 := by
  rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact qRvcZcbBody_q1_f3_3 b12 subOp op2 b6 rs2p3 rd5 rs2_5 rs1p rdp
      immAddi4spn immLwSw imm6 imm12S nz10 immLwsp immSwsp uimmB uimmH jOff21 bOff13
  · rcases bv2_cases subOp with rfl | rfl | rfl | rfl
    · rcases bv1_cases b12 with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rcases bv1_cases b12 with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rcases bv1_cases b12 with rfl | rfl
      · rcases bv2_cases op2 with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · rcases bv2_cases op2 with rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases bv3_cases rs2p3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem qRvcZcbBody_q2_f3_4
    (b12 : BitVec 1) (subOp op2 : BitVec 2)
    (b6 : BitVec 1) (rs2p3 : BitVec 3) (rd5 rs2_5 rs1p rdp : BitVec 5)
    (immAddi4spn immLwSw : BitVec 12) (imm6 : BitVec 6) (imm12S : BitVec 12)
    (nz10 : BitVec 10) (immLwsp immSwsp uimmB uimmH : BitVec 12)
    (jOff21 : BitVec 21) (bOff13 : BitVec 13) :
    let out := (qRvcZcbBody (var := QType.interp) (fn := QType.interpFn)
      (.var 2#2) (.var 4#3) (.var b12) (.var subOp) (.var op2) (.var b6) (.var rs2p3)
      (.var rd5) (.var rs2_5) (.var rs1p) (.var rdp) (.var immAddi4spn) (.var immLwSw)
      (.var imm6) (.var imm12S) (.var nz10) (.var immLwsp) (.var immSwsp)
      (.var uimmB) (.var uimmH) (.var jOff21) (.var bOff13)).interp
    let rvcSpec : Option (BitVec 32) :=
      if b12 == 0#1 then
        if rs2_5 == 0#5 then
          if rd5 == 0#5 then none
          else some (Spec.encI 0#12 rd5 0#3 0#5 Rv32iSpec.opcJalr)
        else some (Spec.encR 0#7 rs2_5 0#5 0#3 rd5 Rv32iSpec.opcOp)
      else
        if rs2_5 == 0#5 then
          if rd5 == 0#5 then some 0x00100073#32
          else some (Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr)
        else some (Spec.encR 0#7 rs2_5 rd5 0#3 rd5 Rv32iSpec.opcOp)
    match (match rvcSpec with | some w => some w | none => (none : Option (BitVec 32))) with
    | some i32 => out.1 = 1#1 ∧ out.2 = i32
    | none     => out.1 = 0#1 ∧ out.2 = 0#32 := by
  rcases bv1_cases b12 with rfl | rfl
  · by_cases hRs : rs2_5 = 0#5
    · subst hRs
      by_cases hRd : rd5 = 0#5
      · subst hRd; exact ⟨rfl, rfl⟩
      · have hBeq : (rd5 == 0#5) = false := beq_false_of_ne hRd
        dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
        simp only [bne, hBeq]; exact ⟨rfl, rfl⟩
    · have hBeq : (rs2_5 == 0#5) = false := beq_false_of_ne hRs
      dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
      simp only [bne, hBeq]; exact ⟨rfl, rfl⟩
  · by_cases hRs : rs2_5 = 0#5
    · subst hRs
      by_cases hRd : rd5 = 0#5
      · subst hRd; exact ⟨rfl, rfl⟩
      · have hBeq : (rd5 == 0#5) = false := beq_false_of_ne hRd
        dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
        simp only [hBeq]; exact ⟨rfl, rfl⟩
    · have hBeq : (rs2_5 == 0#5) = false := beq_false_of_ne hRs
      dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp]
      simp only [bne, hBeq]; exact ⟨rfl, rfl⟩

private theorem qRvcZcbBody_q2
    (f3 : BitVec 3) (b12 : BitVec 1) (subOp op2 : BitVec 2)
    (b6 : BitVec 1) (rs2p3 : BitVec 3) (rd5 rs2_5 rs1p rdp : BitVec 5)
    (immAddi4spn immLwSw : BitVec 12) (imm6 : BitVec 6) (imm12S : BitVec 12)
    (nz10 : BitVec 10) (immLwsp immSwsp uimmB uimmH : BitVec 12)
    (jOff21 : BitVec 21) (bOff13 : BitVec 13) :
    let out := (qRvcZcbBody (var := QType.interp) (fn := QType.interpFn)
      (.var 2#2) (.var f3) (.var b12) (.var subOp) (.var op2) (.var b6) (.var rs2p3)
      (.var rd5) (.var rs2_5) (.var rs1p) (.var rdp) (.var immAddi4spn) (.var immLwSw)
      (.var imm6) (.var imm12S) (.var nz10) (.var immLwsp) (.var immSwsp)
      (.var uimmB) (.var uimmH) (.var jOff21) (.var bOff13)).interp
    let rvcSpec : Option (BitVec 32) :=
      if f3 == 0#3 then
        if b12 != 0#1 then none
        else some (Spec.encI (0#7 ++ rs2_5) rd5 1#3 rd5 Rv32iSpec.opcOpImm)
      else if f3 == 2#3 then
        if rd5 == 0#5 then none
        else some (Spec.encI immLwsp 2#5 2#3 rd5 Spec.opcLoad)
      else if f3 == 4#3 then
        if b12 == 0#1 then
          if rs2_5 == 0#5 then
            if rd5 == 0#5 then none
            else some (Spec.encI 0#12 rd5 0#3 0#5 Rv32iSpec.opcJalr)
          else some (Spec.encR 0#7 rs2_5 0#5 0#3 rd5 Rv32iSpec.opcOp)
        else
          if rs2_5 == 0#5 then
            if rd5 == 0#5 then some 0x00100073#32
            else some (Spec.encI 0#12 rd5 0#3 1#5 Rv32iSpec.opcJalr)
          else some (Spec.encR 0#7 rs2_5 rd5 0#3 rd5 Rv32iSpec.opcOp)
      else if f3 == 6#3 then some (Spec.encS immSwsp rs2_5 2#5 2#3 Spec.opcStore)
      else none
    match (match rvcSpec with | some w => some w | none => (none : Option (BitVec 32))) with
    | some i32 => out.1 = 1#1 ∧ out.2 = i32
    | none     => out.1 = 0#1 ∧ out.2 = 0#32 := by
  rcases bv3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases bv1_cases b12 with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · cases hRd : (rd5 == 0#5) <;>
      (dsimp only [qRvcZcbBody, QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp];
       simp only [bne, hRd]; exact ⟨rfl, rfl⟩)
  · exact ⟨rfl, rfl⟩
  · exact qRvcZcbBody_q2_f3_4 b12 subOp op2 b6 rs2p3 rd5 rs2_5 rs1p rdp
      immAddi4spn immLwSw imm6 imm12S nz10 immLwsp immSwsp uimmB uimmH jOff21 bOff13
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **Bit-Exact `RV32EC + Zcb` Decompressor Equivalence (`qRvcZcbDecomp_eq_spec`, `<= std3`):**
For EVERY `h : BitVec 16`, `qRvcZcbDecomp.interp h` agrees bit-for-bit with `rvcZcbExpand h`! -/
theorem qRvcZcbDecomp_eq_spec (h : BitVec 16) :
    let out := RvcOut.ofQ ((qRvcZcbDecomp (var := QType.interp) (fn := QType.interpFn)).interp h)
    match rvcZcbExpand h with
    | some i32 => out.valid = 1#1 ∧ out.instr32 = i32
    | none     => out.valid = 0#1 ∧ out.instr32 = 0#32 := by
  dsimp only [qRvcZcbDecomp, rvcZcbExpand, Spec.rvcExpand, zcbExpand, Spec.rvcRegPrime,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structUpdAt, RvcOut.qtype, RvcOut.ofQ,
    QType.default, QType.defaultStruct]
  rcases bv2_cases (h.extractLsb' 0 2) with hq | hq | hq | hq
  · simp only [hq]
    exact qRvcZcbBody_q0 (h.extractLsb' 13 3) (h.extractLsb' 12 1) (h.extractLsb' 10 2)
      (h.extractLsb' 5 2) (h.extractLsb' 6 1) (h.extractLsb' 2 3) (h.extractLsb' 7 5)
      (h.extractLsb' 2 5) (1#2 ++ h.extractLsb' 7 3) (1#2 ++ h.extractLsb' 2 3)
      (0#2 ++ h.extractLsb' 7 4 ++ h.extractLsb' 11 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 6 1 ++ 0#2)
      (0#5 ++ h.extractLsb' 5 1 ++ h.extractLsb' 10 3 ++ h.extractLsb' 6 1 ++ 0#2)
      (h.extractLsb' 12 1 ++ h.extractLsb' 2 5)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 2 5).signExtend 12)
      (h.extractLsb' 12 1 ++ h.extractLsb' 3 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 2 1 ++ h.extractLsb' 6 1 ++ 0#4)
      (0#4 ++ h.extractLsb' 2 2 ++ h.extractLsb' 12 1 ++ h.extractLsb' 4 3 ++ 0#2)
      (0#4 ++ h.extractLsb' 7 2 ++ h.extractLsb' 9 4 ++ 0#2)
      ((0#10 ++ h.extractLsb' 5 1) ++ h.extractLsb' 6 1)
      ((0#10 ++ h.extractLsb' 5 1) ++ 0#1)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 8 1 ++ h.extractLsb' 9 2 ++
        h.extractLsb' 6 1 ++ h.extractLsb' 7 1 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 11 1 ++ h.extractLsb' 3 3 ++ 0#1).signExtend 21)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 5 2 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 10 2 ++ h.extractLsb' 3 2 ++ 0#1).signExtend 13)
  · simp only [hq]
    exact qRvcZcbBody_q1 (h.extractLsb' 13 3) (h.extractLsb' 12 1) (h.extractLsb' 10 2)
      (h.extractLsb' 5 2) (h.extractLsb' 6 1) (h.extractLsb' 2 3) (h.extractLsb' 7 5)
      (h.extractLsb' 2 5) (1#2 ++ h.extractLsb' 7 3) (1#2 ++ h.extractLsb' 2 3)
      (0#2 ++ h.extractLsb' 7 4 ++ h.extractLsb' 11 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 6 1 ++ 0#2)
      (0#5 ++ h.extractLsb' 5 1 ++ h.extractLsb' 10 3 ++ h.extractLsb' 6 1 ++ 0#2)
      (h.extractLsb' 12 1 ++ h.extractLsb' 2 5)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 2 5).signExtend 12)
      (h.extractLsb' 12 1 ++ h.extractLsb' 3 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 2 1 ++ h.extractLsb' 6 1 ++ 0#4)
      (0#4 ++ h.extractLsb' 2 2 ++ h.extractLsb' 12 1 ++ h.extractLsb' 4 3 ++ 0#2)
      (0#4 ++ h.extractLsb' 7 2 ++ h.extractLsb' 9 4 ++ 0#2)
      ((0#10 ++ h.extractLsb' 5 1) ++ h.extractLsb' 6 1)
      ((0#10 ++ h.extractLsb' 5 1) ++ 0#1)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 8 1 ++ h.extractLsb' 9 2 ++
        h.extractLsb' 6 1 ++ h.extractLsb' 7 1 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 11 1 ++ h.extractLsb' 3 3 ++ 0#1).signExtend 21)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 5 2 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 10 2 ++ h.extractLsb' 3 2 ++ 0#1).signExtend 13)
  · simp only [hq]
    exact qRvcZcbBody_q2 (h.extractLsb' 13 3) (h.extractLsb' 12 1) (h.extractLsb' 10 2)
      (h.extractLsb' 5 2) (h.extractLsb' 6 1) (h.extractLsb' 2 3) (h.extractLsb' 7 5)
      (h.extractLsb' 2 5) (1#2 ++ h.extractLsb' 7 3) (1#2 ++ h.extractLsb' 2 3)
      (0#2 ++ h.extractLsb' 7 4 ++ h.extractLsb' 11 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 6 1 ++ 0#2)
      (0#5 ++ h.extractLsb' 5 1 ++ h.extractLsb' 10 3 ++ h.extractLsb' 6 1 ++ 0#2)
      (h.extractLsb' 12 1 ++ h.extractLsb' 2 5)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 2 5).signExtend 12)
      (h.extractLsb' 12 1 ++ h.extractLsb' 3 2 ++ h.extractLsb' 5 1 ++
        h.extractLsb' 2 1 ++ h.extractLsb' 6 1 ++ 0#4)
      (0#4 ++ h.extractLsb' 2 2 ++ h.extractLsb' 12 1 ++ h.extractLsb' 4 3 ++ 0#2)
      (0#4 ++ h.extractLsb' 7 2 ++ h.extractLsb' 9 4 ++ 0#2)
      ((0#10 ++ h.extractLsb' 5 1) ++ h.extractLsb' 6 1)
      ((0#10 ++ h.extractLsb' 5 1) ++ 0#1)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 8 1 ++ h.extractLsb' 9 2 ++
        h.extractLsb' 6 1 ++ h.extractLsb' 7 1 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 11 1 ++ h.extractLsb' 3 3 ++ 0#1).signExtend 21)
      ((h.extractLsb' 12 1 ++ h.extractLsb' 5 2 ++ h.extractLsb' 2 1 ++
        h.extractLsb' 10 2 ++ h.extractLsb' 3 2 ++ 0#1).signExtend 13)
  · simp only [hq]
    exact ⟨rfl, rfl⟩

/-- Invalid and Quadrant-11 halfwords always output `{ valid := 0#1, instr32 := 0#32 }`
(`<= std3`). -/
theorem qRvcZcbDecomp_none_zero (h : BitVec 16) (hn : rvcZcbExpand h = none) :
    RvcOut.ofQ ((qRvcZcbDecomp (var := QType.interp) (fn := QType.interpFn)).interp h) =
      { valid := 0#1, instr32 := 0#32 } := by
  have he := qRvcZcbDecomp_eq_spec h
  rw [hn] at he
  rcases he with ⟨hv, hi⟩
  cases ho : RvcOut.ofQ ((qRvcZcbDecomp (var := QType.interp) (fn := QType.interpFn)).interp h)
  rw [ho] at hv hi
  dsimp only at hv hi
  subst hv; subst hi; rfl

/-- Golden bit-exact checks covering all 11 ratified RV32 `Zcb` opcodes + 4 reserved encodings. -/
theorem rvcZcb_golden_checks :
    rvcZcbExpand 0x8060#16 = some (Spec.encI 3#12 8#5 4#3 8#5 Spec.opcLoad) ∧   -- c.lbu x8, 3(x8)
    rvcZcbExpand 0x8420#16 = some (Spec.encI 2#12 8#5 5#3 8#5 Spec.opcLoad) ∧   -- c.lhu x8, 2(x8)
    rvcZcbExpand 0x8460#16 = some (Spec.encI 2#12 8#5 1#3 8#5 Spec.opcLoad) ∧   -- c.lh  x8, 2(x8)
    rvcZcbExpand 0x8860#16 = some (Spec.encS 3#12 8#5 8#5 0#3 Spec.opcStore) ∧  -- c.sb  x8, 3(x8)
    rvcZcbExpand 0x8C20#16 = some (Spec.encS 2#12 8#5 8#5 1#3 Spec.opcStore) ∧  -- c.sh  x8, 2(x8)
    rvcZcbExpand 0x8C40#16 = none ∧                                            -- reserved (sh b6=1)
    rvcZcbExpand 0x9C45#16 = some (Spec.encR 1#7 9#5 8#5 0#3 8#5 Rv32iSpec.opcOp) ∧ -- c.mul x8, x9
    -- c.zext.b x8
    rvcZcbExpand 0x9C61#16 = some (Spec.encI 0x0FF#12 8#5 7#3 8#5 Rv32iSpec.opcOpImm) ∧
    -- c.sext.b x8
    rvcZcbExpand 0x9C65#16 = some (Spec.encI 0x604#12 8#5 1#3 8#5 Rv32iSpec.opcOpImm) ∧
    -- c.zext.h x8
    rvcZcbExpand 0x9C69#16 = some (Spec.encR 0x04#7 0#5 8#5 4#3 8#5 Rv32iSpec.opcOp) ∧
    -- c.sext.h x8
    rvcZcbExpand 0x9C6D#16 = some (Spec.encI 0x605#12 8#5 1#3 8#5 Rv32iSpec.opcOpImm) ∧
    rvcZcbExpand 0x9C75#16 = some (Spec.encI 0xFFF#12 8#5 4#3 8#5 Rv32iSpec.opcOpImm) ∧ -- c.not x8
    rvcZcbExpand 0x9C71#16 = none ∧                                              -- RV64 c.zext.w
    rvcZcbExpand 0x9C01#16 = none ∧                                              -- RV64 c.subw
    rvcZcbExpand 0x9C21#16 = none := by                                          -- RV64 c.addw
  decide

#assert_std3 qZcbSubFn_wf
#assert_std3 qRvcZcbDecomp_wf
#assert_std3 rvcZcbExpand_extends_rvc
#assert_std3 qRvcZcbDecomp_eq_spec
#assert_std3 qRvcZcbDecomp_none_zero
#assert_std3 rvcZcb_golden_checks

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
