/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.Dsl
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Quartz.Agate.DslElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Boundary Types, ISA Enums & Agate Bit/Math Combinators (`AgateTypes`)

- **Chip Boundary:** `AgateSocIn` (`50b`: TT inputs + `32b` SRAM dout) and `AgateSocOut` (`105b`:
  `clk_en`, TT outputs, `RM_IHPSG13_1P_256x32` SRAM port).
- **Hardware Enums:** `RvOpc` (`7b`), `CsrAddr` (`12b`), `BioReg` (`5b`, `x20..x25`),
  `SysInst` (`32b`: `EBREAK`/`WFI`/`MRET`), and `QspiReq` (`2b`: Flash/PSRAM/Raw-SPI).
- **Agate Combinators:** zero-`zext` `Nat` popcount (`aCpop32`), shift mux/one-hot, `CLZ`/`ORC.B`/
  `ZIP`/`UNZIP`/bit-reverse, shared `MUL`/`CLMUL` & IRQ predicates, and RV32 encoders.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section
quartz_struct! AgateSocIn where
  (ui_in uio_in : BitVec 8) (ena rst_n : BitVec 1) (sram_dout : BitVec 32)
quartz_struct! AgateSocOut where
  (clk_en : BitVec 1) (uo_out uio_out uio_oe : BitVec 8)
  (sram_men sram_wen sram_ren : BitVec 1) (sram_addr : BitVec 8) (sram_din sram_bm : BitVec 32)
  (sram_dly sram_bist_en sram_bist_men sram_bist_wen sram_bist_ren : BitVec 1)
quartz_enum! (width := 7) RvOpc where
  | load := 0x03 | fence := 0x0F | opImm := 0x13 | auipc := 0x17
  | store := 0x23 | op := 0x33 | lui := 0x37 | branch := 0x63
  | jalr := 0x67 | jal := 0x6F | system := 0x73
quartz_enum! (width := 12) CsrAddr where
  | mstatus := 0x300 | misa := 0x301 | mie := 0x304 | mtvec := 0x305
  | mepc := 0x341 | mcause := 0x342 | mip := 0x344 | tcontrol := 0x7A1
  | bringup := 0x7C0 | mcycle := 0xB00 | cycle := 0xC00
  | mvendorid := 0xF11 | marchid := 0xF12 | mimpid := 0xF13 | mhartid := 0xF14
quartz_enum! (width := 5) BioReg where
  | qwait := 20 | data := 21 | set := 22 | clr := 23 | dir := 24 | mask := 25
quartz_enum! (width := 32) SysInst where
  | ebreak := 0x00100073 | wfi := 0x10500073 | mret := 0x30200073
quartz_enum! (width := 2) QspiReq where
  | flashRd := 0 | psramRd := 1 | psramWr := 2 | rawSpi := 3
end

@[expose] public section
abbrev AB (n : Nat) := AExpr (.base (.bits n))
abbrev ABool := AExpr (.base .bool)
abbrev ASeqFns (s i o : QType) := AFns (.pair s i) (.pair s o)
abbrev QSeqFns (var : QType → Type) (fn : QType → QType → Type) (s i o : QType) :=
  QFns var fn (.pair s i) (.pair s o)
abbrev AEncOut := AExpr (.base (.pair .bool (.bits 32)))

@[reducible] def aRegClrEn {w} (clr en : ABool) (v cur : AB w) : AB w :=
  (agate| if $clr then default else if $en then $v else $cur)
@[reducible] def aMux4 {t} (idx : AB 2) (a b c d : AExpr t) : AExpr t :=
  (agate| match $idx with | 0 => $a | 1 => $b | 2 => $c | _ => $d)
@[reducible] def aMux8 (v : AB 8) (sel : AB 3) : ABool :=
  (agate| ($v >>> $sel)[0])
@[reducible] def aOneHot4 (idx : AB 2) : AB 4 :=
  (agate| 1#4 <<< $idx)
@[reducible] def aExpandMask4 (m : AB 4) : AB 32 :=
  (agate| (if $m[3] then 0xFF#8 else 0#8) ++ (if $m[2] then 0xFF#8 else 0#8) ++
          (if $m[1] then 0xFF#8 else 0#8) ++ (if $m[0] then 0xFF#8 else 0#8))
@[reducible] def aOrcB32 (x : AB 32) : AB 32 :=
  (agate| $aExpandMask4(($x[31:24] != 0) ++ ($x[23:16] != 0) ++
                        ($x[15:8]  != 0) ++ ($x[7:0]   != 0)))
@[reducible] def aBitRev8 (b : AB 8) : AB 8 :=
  (agate| $b[0] ++ $b[1] ++ $b[2] ++ $b[3] ++ $b[4] ++ $b[5] ++ $b[6] ++ $b[7])
def aBitRev32 (w : AB 32) : AEExpr (.base (.bits 32)) :=
  (agate| let w := $w
          $aBitRev8(w[7:0]) ++ $aBitRev8(w[15:8]) ++ $aBitRev8(w[23:16]) ++ $aBitRev8(w[31:24]))
def aBrev8_32 (w : AB 32) : AEExpr (.base (.bits 32)) :=
  (agate| let w := $w
          $aBitRev8(w[31:24]) ++ $aBitRev8(w[23:16]) ++ $aBitRev8(w[15:8]) ++ $aBitRev8(w[7:0]))
@[reducible] def aByteSwap32 (w : AB 32) : AB 32 :=
  (agate| $w[7:0] ++ $w[15:8] ++ $w[23:16] ++ $w[31:24])
@[reducible] def aIsClmulOp (f3 : AB 3) (f7 : AB 7) : ABool :=
  (agate| ($f7 == 5) && (($f3 == 1) || ($f3 == 3)))
@[reducible] def aIsMulDivOp (f3 : AB 3) (f7 : AB 7) : ABool :=
  (agate| ($f7 == 1) || $aIsClmulOp($f3, $f7))
@[reducible] def aIrqCause (sw flt uart : ABool) : AB 3 :=
  (agate| if $sw then 4#3 else if $flt then 3 else if $uart then 1 else 0)

/-- Count leading zeros (`0..32`) via readable binary halving. -/
def aClz32 (x : AB 32) : AEExpr (.base (.bits 32)) :=
  (agate|
    let v0 := $x
    let n4 := v0[31:16] == 0; let v1 := if n4 then v0[15:0] else v0[31:16]
    let n3 := v1[15:8]  == 0; let v2 := if n3 then v1[7:0]  else v1[15:8]
    let n2 := v2[7:4]   == 0; let v3 := if n2 then v2[3:0]  else v2[7:4]
    let n1 := v3[3:2]   == 0; let v4 := if n1 then v3[1:0]  else v3[3:2]
    if v0 == 0 then 32 else zext(n4 ++ n3 ++ n2 ++ n1 ++ (!v4[1])))

/-- Zero-`zext` `Nat` nibble & balanced 32-bit popcount (`[0, 32]` proven statically). -/
@[reducible] def aPop4 (y : AB 4) : AExpr .nat :=
  (agate| ($y[0].toNat + $y[1].toNat) + ($y[2].toNat + $y[3].toNat))
def aCpop32 (x : AB 32) : AEExpr (.base (.bits 32)) :=
  (agate|
    let v := $x
    let q0 := $aPop4(v[3:0])   + $aPop4(v[7:4])
    let q1 := $aPop4(v[11:8])  + $aPop4(v[15:12])
    let q2 := $aPop4(v[19:16]) + $aPop4(v[23:20])
    let q3 := $aPop4(v[27:24]) + $aPop4(v[31:28])
    fitU((q0 + q1) + (q2 + q3)))

/-- `Zbkb` bit interleave (`ZIP`) & deinterleave (`UNZIP`) via 4-bit nibble helpers. -/
@[reducible] def aZip4 (hi lo : AB 4) : AB 8 :=
  (agate| $hi[3] ++ $lo[3] ++ $hi[2] ++ $lo[2] ++ $hi[1] ++ $lo[1] ++ $hi[0] ++ $lo[0])
@[reducible] def aOdd4 (b : AB 8) : AB 4 := (agate| $b[7] ++ $b[5] ++ $b[3] ++ $b[1])
@[reducible] def aEvn4 (b : AB 8) : AB 4 := (agate| $b[6] ++ $b[4] ++ $b[2] ++ $b[0])
def aZip32 (x : AB 32) : AEExpr (.base (.bits 32)) :=
  (agate| let x := $x
          $aZip4(x[31:28], x[15:12]) ++ $aZip4(x[27:24], x[11:8]) ++
          $aZip4(x[23:20], x[7:4])   ++ $aZip4(x[19:16], x[3:0]))
def aUnzip32 (x : AB 32) : AEExpr (.base (.bits 32)) :=
  (agate| let x := $x
          $aOdd4(x[31:24]) ++ $aOdd4(x[23:16]) ++ $aOdd4(x[15:8]) ++ $aOdd4(x[7:0]) ++
          $aEvn4(x[31:24]) ++ $aEvn4(x[23:16]) ++ $aEvn4(x[15:8]) ++ $aEvn4(x[7:0]))

/-- Standard RV32 instruction encoders returning `(valid := true, instr32)`. -/
@[reducible] def aOkR (f7 : AB 7) (rs2 rs1 : AB 5) (f3 : AB 3) (rd : AB 5) : AEncOut :=
  (agate| (true, $f7 ++ $rs2 ++ $rs1 ++ $f3 ++ $rd ++ RvOpc.op))
@[reducible] def aOkI (imm12 : AB 12) (rs1 : AB 5) (f3 : AB 3) (rd : AB 5) (opc : AB 7) : AEncOut :=
  (agate| (true, $imm12 ++ $rs1 ++ $f3 ++ $rd ++ $opc))
@[reducible] def aOkS (imm12 : AB 12) (rs2 rs1 : AB 5) (f3 : AB 3) : AEncOut :=
  (agate| (true, $imm12[11:5] ++ $rs2 ++ $rs1 ++ $f3 ++ $imm12[4:0] ++ RvOpc.store))
@[reducible] def aOkB (imm13 : AB 13) (rs2 rs1 : AB 5) (f3 : AB 3) : AEncOut :=
  (agate| (true, $imm13[12] ++ $imm13[10:5] ++ $rs2 ++ $rs1 ++ $f3 ++
                 $imm13[4:1] ++ $imm13[11] ++ RvOpc.branch))
@[reducible] def aOkU (imm20 : AB 20) (rd : AB 5) : AEncOut :=
  (agate| (true, $imm20 ++ $rd ++ RvOpc.lui))
@[reducible] def aOkJ (imm21 : AB 21) (rd : AB 5) : AEncOut :=
  (agate| (true, $imm21[20] ++ $imm21[10:1] ++ $imm21[11] ++ $imm21[19:12] ++ $rd ++ RvOpc.jal))
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
