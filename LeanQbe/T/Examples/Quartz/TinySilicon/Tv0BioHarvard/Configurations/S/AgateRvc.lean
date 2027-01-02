/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateTypes
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `RV32EC + Zcb` Compressed (`16 → 32`) Decompressor (`AgateRvc`)

Pure combinational (`0`-FF) Agate decompressor expanding 16-bit parcels (`h[1:0] ≠ 3`) across
Quadrants `0`/`1`/`2` into canonical 32-bit RV32EMC+Zbb instructions; reserved encodings return
`(valid := false, instr32 := 0)` so `AgateCore` halts cleanly.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_struct! AgateRvcOut where (valid : BitVec 1) (instr32 : BitVec 32)
end

@[expose] public section
def aRvcDecomp : AFns (.bits 16) AgateRvcOut.qtype :=
  (agate|
    fn simple_rvc_decomp (h) :=
      let bad := (false, 0#32); let x0 := 0#5; let ra := 1#5; let sp := 2#5
      let f3 := h[15:13]; let b12 := h[12]; let subOp := h[11:10]; let op2 := h[6:5]
      let b6 := h[6]; let b5 := h[5]; let rd5 := h[11:7]; let rs2 := h[6:2]
      let rs1p := 1#2 ++ h[9:7]; let rdp := 1#2 ++ h[4:2]
      let imm4spn := 0#2 ++ h[10:7] ++ h[12:11] ++ b5 ++ b6 ++ 0#2
      let immLwSw := 0#5 ++ b5 ++ h[12:10] ++ b6 ++ 0#2
      let imm6 := b12 ++ rs2; let imm12S := sext(12, imm6)
      let nz10 := b12 ++ h[4:3] ++ b5 ++ h[2] ++ b6 ++ 0#4
      let immLwsp := 0#4 ++ h[3:2] ++ b12 ++ h[6:4] ++ 0#2
      let immSwsp := 0#4 ++ h[8:7] ++ h[12:9] ++ 0#2
      let uimmB := 0#10 ++ b5 ++ b6; let uimmH := 0#10 ++ b5 ++ 0#1
      let jOff21 := sext(21, b12 ++ h[8] ++ h[10:9] ++ b6 ++ h[7] ++ h[2] ++ h[11] ++ h[5:3] ++ 0#1)
      let bOff13 := sext(13, b12 ++ op2 ++ h[2] ++ subOp ++ h[4:3] ++ 0#1)
      -- Quadrant 0: C.ADDI4SPN, C.LW, Zcb (C.LBU/LHU/LH/SB/SH), C.SW
      let q0 := match f3 with
        | 0 => if imm4spn == 0 then bad else $aOkI(imm4spn, sp, 0, rdp, RvOpc.opImm)
        | 2 => $aOkI(immLwSw, rs1p, 2, rdp, RvOpc.load)
        | 4 => if b12 then bad else (match subOp with
                 | 0 => $aOkI(uimmB, rs1p, 4, rdp, RvOpc.load)
                 | 1 => $aOkI(uimmH, rs1p, if !b6 then 5#3 else 1, rdp, RvOpc.load)
                 | 2 => $aOkS(uimmB, rdp, rs1p, 0)
                 | _ => if !b6 then $aOkS(uimmH, rdp, rs1p, 1) else bad)
        | 6 => $aOkS(immLwSw, rdp, rs1p, 2)
        | _ => bad
      -- Quadrant 1: C.ADDI, C.JAL, C.LI, C.ADDI16SP/LUI, ALU/Zcb, C.J, C.BEQZ, C.BNEZ
      let q1Alu := match subOp with
        | 0 => if b12 then bad else $aOkI(0#7 ++ rs2, rs1p, 5, rs1p, RvOpc.opImm)
        | 1 => if b12 then bad else $aOkI(0x20#7 ++ rs2, rs1p, 5, rs1p, RvOpc.opImm)
        | 2 => $aOkI(imm12S, rs1p, 7, rs1p, RvOpc.opImm)
        | _ => (match b12 ++ op2 with
                 | 0 => $aOkR(0x20, rdp, rs1p, 0, rs1p) | 1 => $aOkR(0, rdp, rs1p, 4, rs1p)
                 | 2 => $aOkR(0, rdp, rs1p, 6, rs1p)    | 3 => $aOkR(0, rdp, rs1p, 7, rs1p)
                 | 6 => $aOkR(1, rdp, rs1p, 0, rs1p)
                 | 7 => (match h[4:2] with
                          | 0 => $aOkI(0x0FF, rs1p, 7, rs1p, RvOpc.opImm)
                          | 1 => $aOkI(0x604, rs1p, 1, rs1p, RvOpc.opImm)
                          | 2 => $aOkR(4, x0, rs1p, 4, rs1p)
                          | 3 => $aOkI(0x605, rs1p, 1, rs1p, RvOpc.opImm)
                          | 5 => $aOkI(0xFFF, rs1p, 4, rs1p, RvOpc.opImm)
                          | _ => bad)
                 | _ => bad)
      let q1 := match f3 with
        | 0 => $aOkI(imm12S, rd5, 0, rd5, RvOpc.opImm) | 1 => $aOkJ(jOff21, ra)
        | 2 => $aOkI(imm12S, x0, 0, rd5, RvOpc.opImm)
        | 3 => if imm6 == 0 then bad
               else if rd5 == sp then $aOkI(sext(12, nz10), sp, 0, sp, RvOpc.opImm)
               else $aOkU(sext(20, imm6), rd5)
        | 4 => q1Alu | 5 => $aOkJ(jOff21, x0)
        | _ => $aOkB(bOff13, x0, rs1p, if f3 == 6 then 0#3 else 1)
      -- Quadrant 2: C.SLLI, C.LWSP, C.JR/MV/EBREAK/JALR/ADD, C.SWSP
      let q2 := match f3 with
        | 0 => if b12 then bad else $aOkI(0#7 ++ rs2, rd5, 1, rd5, RvOpc.opImm)
        | 2 => if rd5 == x0 then bad else $aOkI(immLwsp, sp, 2, rd5, RvOpc.load)
        | 4 => if rs2 == x0 then
                 if !b12 then (if rd5 == x0 then bad else $aOkI(0, rd5, 0, x0, RvOpc.jalr))
                 else if rd5 == x0 then (true, SysInst.ebreak)
                 else $aOkI(0, rd5, 0, ra, RvOpc.jalr)
               else $aOkR(0, rs2, if b12 then rd5 else x0, 0, rd5)
        | 6 => $aOkS(immSwsp, rs2, sp, 2)
        | _ => bad
      let (v, inst) := match h[1:0] with | 0 => q0 | 1 => q1 | 2 => q2 | _ => bad
      { valid := v, instr32 := inst })
end

agate_lower qAgateRvcDecomp := aRvcDecomp
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
