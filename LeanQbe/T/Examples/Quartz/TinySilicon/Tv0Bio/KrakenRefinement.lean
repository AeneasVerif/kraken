/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Syntax
public import Kraken.RISCV.Decode
public import Kraken.RISCV.Semantics
public import Kraken.RISCV.Regs
public import Kraken.RISCV.ByteSem
public import Kraken.OmniSemantics
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement
public import Kraken.Mem
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Complete All-Cases Refinement from `TV0Bio` Quartz RTL to Kraken RISC-V ISA
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` `bv_decide`, `0` `native_decide`, `#assert_std3` on every
public theorem) end-to-end refinement connecting our actual synthesizable Quartz RTL
(`RvcDecomp.qRvcDecomp` + `Core.qTv0Core`) directly to the WIP Kraken RISC-V ISA model
(`Kraken.RISCV.byteStep1 rv32icCfg` and `Kraken.Eventually`):

1. **Exact RVC Decompressor Alignment (ALL `2^16` halfwords):**
   - `kraken_expandRvc_implies_spec` & `kraken_expandRvc_implies_qRvcDecomp`.
2. **RV32E State Relation & 32-Bit Word Bus Interface:**
   - `rv32icCfg`, `isRv32eReg`, `isTv0Rv32eInstr`, `archRel`, `memWord32`, `applyTv0MemOp`,
     with exact `extractLoadData ↔ Kraken.Mem.loadInt` and `alignStoreData ↔ Kraken.Mem.storeInt`
     equivalence lemmas across `LB`/`LH`/`LW`/`LBU`/`LHU` and `SB`/`SH`/`SW`.
3. **Master All-Cases Single-Step Core Refinement (`qTv0Core_refines_kraken_execDecoded`):**
   - Connects `qTv0Core.interp` directly to `Kraken.RISCV.execDecoded rv32icCfg` across all 10
     RV32E opcode families (`LUI`, `AUIPC`, `JAL`, `JALR`, `BRANCH`, `LOAD`, `STORE`, `OP-IMM`,
     `OP`, `FENCE`) via `CoreRefinement.qTv0Core_refines_spec`.
4. **Master All-Cases Harvard Byte-Fetching Refinement (`qTv0Core_refines_kraken_byteStep1`):**
   - Connects `qRvcDecomp` + `qTv0Core` (`qTv0HarvardStep`) directly to `Kraken.RISCV.byteStep1`.
5. **Multi-Step `Eventually` Transfer (`qTv0Core_eventually_refines_kraken`):**
   - Transfers ANY multi-step program correctness proof in Kraken RISC-V directly onto a finite
     multi-step execution trace of our synthesizable Quartz `qRvcDecomp` + `qTv0Core` RTL.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
  (AluOp BranchOp instrOpcode instrRd instrFunct3 instrRs1 instrRs2 instrFunct7
   immI immS immB immU immJ opcLui opcAuipc opcJal opcJalr opcBranch opcOpImm opcOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec (Tv0ArchState Tv0MemOp)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.RvcDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Core
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.CoreRefinement

@[expose] public section

/-! ## 1. Kraken Configuration, RV32E Predicate, State Relation, & Memory Bus -/

/-- Kraken RISC-V configuration matching `TV0Bio`'s base ISA (`RV32IC`: 32-bit, no M, with C). -/
abbrev rv32icCfg : Kraken.RISCV.Config :=
  { xlen := .RV32, hasM := false, hasC := true }

/-- True iff `r` is an RV32E architectural register (`x0..x15`). -/
def isRv32eReg (r : Kraken.RISCV.Reg) : Bool :=
  r.toNat < 16

/-- Computable RV32E instruction filter: all register operands lie in `x0..x15` and `op` is a
supported base RV32E instruction (excluding `FENCE_I`, M-ext, RV64-only, `ECALL`, `EBREAK`). -/
def isTv0Rv32eInstrBool (ins : Kraken.RISCV.Instr) : Bool :=
  match ins.op with
  | .LUI rd _ | .AUIPC rd _ | .JAL rd _ => isRv32eReg rd
  | .JALR rd rs1 _ => isRv32eReg rd && isRv32eReg rs1
  | .BEQ rs1 rs2 _ | .BNE rs1 rs2 _ | .BLT rs1 rs2 _
  | .BGE rs1 rs2 _ | .BLTU rs1 rs2 _ | .BGEU rs1 rs2 _ =>
      isRv32eReg rs1 && isRv32eReg rs2
  | .LB rd src | .LH rd src | .LW rd src | .LBU rd src | .LHU rd src =>
      isRv32eReg rd && isRv32eReg src.base
  | .SB rs2 dst | .SH rs2 dst | .SW rs2 dst =>
      isRv32eReg rs2 && isRv32eReg dst.base
  | .ADDI rd rs1 _ | .SLTI rd rs1 _ | .SLTIU rd rs1 _
  | .XORI rd rs1 _ | .ORI rd rs1 _ | .ANDI rd rs1 _
  | .SLLI rd rs1 _ | .SRLI rd rs1 _ | .SRAI rd rs1 _ =>
      isRv32eReg rd && isRv32eReg rs1
  | .ADD rd rs1 rs2 | .SUB rd rs1 rs2 | .SLL rd rs1 rs2
  | .SLT rd rs1 rs2 | .SLTU rd rs1 rs2 | .XOR rd rs1 rs2
  | .SRL rd rs1 rs2 | .SRA rd rs1 rs2 | .OR rd rs1 rs2 | .AND rd rs1 rs2 =>
      isRv32eReg rd && isRv32eReg rs1 && isRv32eReg rs2
  | .FENCE _ _ => true
  | _ => false

/-- Proposition asserting that `ins` is a legal RV32E instruction supported by `TV0Bio`. -/
def isTv0Rv32eInstr (ins : Kraken.RISCV.Instr) : Prop :=
  isTv0Rv32eInstrBool ins = true

/-- Architectural state correspondence between `TV0Bio` (`Tv0ArchState`) and Kraken RISC-V
(`Kraken.RISCV.MachineState 32`). -/
def archRel (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32) : Prop :=
  s.halted = false ∧
  s.pc.getLsbD 0 = false ∧
  kst.pc = Int64.ofBitVec (s.pc.zeroExtend 64) ∧
  ∀ (i : Fin 16), s.regs i = kst.data.regs.get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩)

/-- 32-bit lane-aligned read bus sourced from `Mem.loadInt` for access `(addr, f3)`,
placing the loaded 1/2/4-byte value in its natural byte lane `(addr[1:0] * 8)` for `qTv0Core`'s
hardware `qExtractLoadData` shifter. -/
noncomputable def memWord32 (dmem : Mem 32) (addr : BitVec 32) (f3 : BitVec 3) : BitVec 32 :=
  let sh := (addr.extractLsb' 0 2).toNat * 8
  match f3 with
  | 0#3 | 4#3 =>
    match Mem.loadInt dmem addr 1 with
    | some i => (BitVec.ofInt 8 i).setWidth 32 <<< sh
    | none   => 0#32
  | 1#3 | 5#3 =>
    match Mem.loadInt dmem addr 2 with
    | some i => (BitVec.ofInt 16 i).setWidth 32 <<< sh
    | none   => 0#32
  | 2#3 =>
    match Mem.loadInt dmem addr 4 with
    | some i => BitVec.ofInt 32 i
    | none   => 0#32
  | _ => 0#32

/-- Apply a hardware 32-bit byte-strobe memory write (`Tv0MemOp`) onto Kraken byte memory `dmem`,
checking the hardware strobe `m.wstrb` and writing the active byte lane(s) via `Mem.storeInt`. -/
noncomputable def applyTv0MemOp (dmem : Mem 32) (m : Tv0MemOp) : Mem 32 :=
  if !m.isStore then dmem
  else
    let off := (m.addr.extractLsb' 0 2).toNat
    let raw := m.wdata >>> (off * 8)
    match m.funct3 with
    | 0#3 =>
      if m.wstrb == 1#4 <<< off then
        Mem.storeInt dmem m.addr 1 (raw.extractLsb' 0 8).toInt
      else dmem
    | 1#3 =>
      if m.wstrb == 3#4 <<< off then
        Mem.storeInt dmem m.addr 2 (raw.extractLsb' 0 16).toInt
      else dmem
    | 2#3 =>
      if m.wstrb == 0xF#4 then
        Mem.storeInt dmem m.addr 4 m.wdata.toInt
      else dmem
    | _ => dmem

/-- Data-bus address presented by `qTv0Core` for a load instruction `word` in state `st`. -/
def coreDataAddr (st : tv0CoreStateTy.interp) (bioIn : BitVec 8) (cyc : BitVec 32)
    (word : BitVec 32) : BitVec 32 :=
  Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word

/-- Fetch one instruction from Harvard image `(img, baseAddr)` at `pc` using our actual
synthesizable Quartz **`qRvcDecomp`** circuit for 16-bit compressed instructions (`lo16[1:0] ≠ 3`)
and `readU32LE` for 32-bit instructions (`lo16[1:0] = 3`). Returns `(word32, valid, isComp)`. -/
def qTv0Fetch (img : ByteArray) (baseAddr pc : BitVec 32) : BitVec 32 × BitVec 1 × BitVec 1 :=
  let off := pc.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    (Kraken.RISCV.readU32LE img off, 1#1, 0#1)
  else
    let o := RvcOut.ofQ ((qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp lo16)
    (o.instr32, o.valid, 1#1)

/-- One complete Harvard cycle of our synthesizable Quartz **`qRvcDecomp` + `qTv0Core`** RTL over
code image `(img, baseAddr)` and data memory `dmem`:
- Inside `[baseAddr, baseAddr + img.size)`: fetches via `qTv0Fetch` (`qRvcDecomp`), reads the
  32-bit word bus via `memWord32`, steps `qTv0Core.interp` with `en = 1#1`, and updates `dmem`
  via `applyTv0MemOp`.
- Outside `[baseAddr, baseAddr + img.size)`: steps `qTv0Core.interp` with `en = 0#1` (clean
  stutter matching `Kraken.RISCV.stepB`). -/
noncomputable def qTv0HarvardStep (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreStateTy.interp) (dmem : Mem 32)
    (bioIn : BitVec 8) (cyc : BitVec 32) :
    tv0CoreStateTy.interp × Mem 32 :=
  let pc := (coreStateToArch st).pc
  if Kraken.RISCV.pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) then
    let (word, valid, isComp) := qTv0Fetch img baseAddr pc
    let inp : Tv0CoreIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := valid, isComp := isComp
      , rdata := memWord32 dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
      , bioIn := bioIn, cycleCnt := cyc }
    let res := qTv0Core.interp (st, inp.toQ)
    (res.1, applyTv0MemOp dmem (coreOutToMemOp (Tv0CoreOut.ofQ res.2)))
  else
    let inp : Tv0CoreIn :=
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, bioIn := bioIn, cycleCnt := cyc }
    let res := qTv0Core.interp (st, inp.toQ)
    (res.1, dmem)

/-- Multi-step execution of our synthesizable Quartz `qRvcDecomp` + `qTv0Core` Harvard machine over
`(img, baseAddr)` driven by an arbitrary external `(bioIn, cycleCnt)` stream. -/
noncomputable def qTv0HarvardRun (img : ByteArray) (baseAddr : BitVec 32)
    (bioStream : Nat → BitVec 8 × BitVec 32) :
    Nat → tv0CoreStateTy.interp × Mem 32 → tv0CoreStateTy.interp × Mem 32
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := qTv0HarvardStep img baseAddr cur.1 cur.2 (bioStream 0).1 (bioStream 0).2
    qTv0HarvardRun img baseAddr (fun k => bioStream (k + 1)) n nxt

/-- Predicate asserting that the instruction fetched at `pc` from `(img, baseAddr)` (if inside the
image and decodable) satisfies `isTv0Rv32eInstr`. -/
def fetchedIsTv0Rv32e (img : ByteArray) (baseAddr : BitVec 32) (pc : Int64) : Prop :=
  Kraken.RISCV.pcInImage baseAddr img.size pc →
  let off := pc.toUInt64.toNat - baseAddr.toNat
  let lo16 := Kraken.RISCV.readU16LE img off
  if lo16.extractLsb' 0 2 == 3#2 then
    ∀ ins, Kraken.RISCV.decode32 .RV32 (Kraken.RISCV.readU32LE img off) = some ins →
      isTv0Rv32eInstr ins
  else
    ∀ ins, Kraken.RISCV.decode16 .RV32 lo16 = some ins →
      isTv0Rv32eInstr ins

/-- Whole-image RV32E predicate: every reachable instruction in `(img, baseAddr)` satisfies
`isTv0Rv32eInstr`. -/
def imageIsTv0Rv32e (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ pc : Int64, fetchedIsTv0Rv32e img baseAddr pc

end

/-! ## 2. Exact RVC Decompressor Alignment (ALL `2^16` Halfwords, `<= std3`) -/

public section

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x; decide

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
    x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  revert x; decide

private theorem bv_app_assoc {a b c n : Nat} (h1 : a + (b + c) = n) (h2 : (a + b) + c = n)
    (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    (x ++ (y ++ z)).cast h1 = ((x ++ y) ++ z).cast h2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hc : i < c
  · simp [hc, show i < b + c by omega]
  · by_cases hbc : i < b + c
    · simp [hc, hbc, show i - c < b by omega]
    · simp [hc, hbc, show ¬(i - c < b) by omega, show i - c - b = i - (b + c) by omega]

private theorem bv_app4 {a b c d n : Nat}
    (h1 : a + (b + (c + d)) = n) (h2 : ((a + b) + c) + d = n)
    (x1 : BitVec a) (x2 : BitVec b) (x3 : BitVec c) (x4 : BitVec d) :
    (x1 ++ (x2 ++ (x3 ++ x4))).cast h1 = (((x1 ++ x2) ++ x3) ++ x4).cast h2 := by
  have hm : (a + b) + (c + d) = n := by omega
  exact (bv_app_assoc h1 hm x1 x2 (x3 ++ x4)).trans (bv_app_assoc hm h2 (x1 ++ x2) x3 x4)

private theorem bv_app5 {a b c d e n : Nat}
    (h1 : a + (b + (c + (d + e))) = n) (h2 : (((a + b) + c) + d) + e = n)
    (x1 : BitVec a) (x2 : BitVec b) (x3 : BitVec c) (x4 : BitVec d) (x5 : BitVec e) :
    (x1 ++ (x2 ++ (x3 ++ (x4 ++ x5)))).cast h1 =
      ((((x1 ++ x2) ++ x3) ++ x4) ++ x5).cast h2 := by
  have hm : (a + b) + (c + (d + e)) = n := by omega
  exact (bv_app_assoc h1 hm x1 x2 (x3 ++ (x4 ++ x5))).trans
    (bv_app4 hm h2 (x1 ++ x2) x3 x4 x5)

private theorem bv_app6 {a b c d e f n : Nat}
    (h1 : a + (b + (c + (d + (e + f)))) = n) (h2 : ((((a + b) + c) + d) + e) + f = n)
    (x1 : BitVec a) (x2 : BitVec b) (x3 : BitVec c) (x4 : BitVec d)
    (x5 : BitVec e) (x6 : BitVec f) :
    (x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ x6))))).cast h1 =
      (((((x1 ++ x2) ++ x3) ++ x4) ++ x5) ++ x6).cast h2 := by
  have hm : (a + b) + (c + (d + (e + f))) = n := by omega
  exact (bv_app_assoc h1 hm x1 x2 (x3 ++ (x4 ++ (x5 ++ x6)))).trans
    (bv_app5 hm h2 (x1 ++ x2) x3 x4 x5 x6)

private theorem bv_app7 {a b c d e f g n : Nat}
    (h1 : a + (b + (c + (d + (e + (f + g))))) = n)
    (h2 : (((((a + b) + c) + d) + e) + f) + g = n)
    (x1 : BitVec a) (x2 : BitVec b) (x3 : BitVec c) (x4 : BitVec d)
    (x5 : BitVec e) (x6 : BitVec f) (x7 : BitVec g) :
    (x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ x7)))))).cast h1 =
      ((((((x1 ++ x2) ++ x3) ++ x4) ++ x5) ++ x6) ++ x7).cast h2 := by
  have hm : (a + b) + (c + (d + (e + (f + g)))) = n := by omega
  exact (bv_app_assoc h1 hm x1 x2 (x3 ++ (x4 ++ (x5 ++ (x6 ++ x7))))).trans
    (bv_app6 hm h2 (x1 ++ x2) x3 x4 x5 x6 x7)

private theorem bv_app8 {a b c d e f g k n : Nat}
    (h1 : a + (b + (c + (d + (e + (f + (g + k)))))) = n)
    (h2 : ((((((a + b) + c) + d) + e) + f) + g) + k = n)
    (x1 : BitVec a) (x2 : BitVec b) (x3 : BitVec c) (x4 : BitVec d)
    (x5 : BitVec e) (x6 : BitVec f) (x7 : BitVec g) (x8 : BitVec k) :
    (x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ x8))))))).cast h1 =
      (((((((x1 ++ x2) ++ x3) ++ x4) ++ x5) ++ x6) ++ x7) ++ x8).cast h2 := by
  have hm : (a + b) + (c + (d + (e + (f + (g + k))))) = n := by omega
  exact (bv_app_assoc h1 hm x1 x2 (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ x8)))))).trans
    (bv_app7 hm h2 (x1 ++ x2) x3 x4 x5 x6 x7 x8)

private theorem bv_app9 {a b c d e f g k m n : Nat}
    (h1 : a + (b + (c + (d + (e + (f + (g + (k + m))))))) = n)
    (h2 : (((((((a + b) + c) + d) + e) + f) + g) + k) + m = n)
    (x1 : BitVec a) (x2 : BitVec b) (x3 : BitVec c) (x4 : BitVec d)
    (x5 : BitVec e) (x6 : BitVec f) (x7 : BitVec g) (x8 : BitVec k) (x9 : BitVec m) :
    (x1 ++ (x2 ++ (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ (x8 ++ x9)))))))).cast h1 =
      ((((((((x1 ++ x2) ++ x3) ++ x4) ++ x5) ++ x6) ++ x7) ++ x8) ++ x9).cast h2 := by
  have hm : (a + b) + (c + (d + (e + (f + (g + (k + m)))))) = n := by omega
  exact (bv_app_assoc h1 hm x1 x2 (x3 ++ (x4 ++ (x5 ++ (x6 ++ (x7 ++ (x8 ++ x9))))))).trans
    (bv_app8 hm h2 (x1 ++ x2) x3 x4 x5 x6 x7 x8 x9)

private theorem kraken_encR_eq_spec (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    Kraken.RISCV.encR f7 rs2 rs1 f3 rd op = Spec.encR f7 rs2 rs1 f3 rd op :=
  bv_app6 rfl rfl f7 rs2 rs1 f3 rd op

private theorem kraken_encI_eq_spec (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) :
    Kraken.RISCV.encI imm12 rs1 f3 rd op = Spec.encI imm12 rs1 f3 rd op :=
  bv_app5 rfl rfl imm12 rs1 f3 rd op

private theorem kraken_encS_eq_spec (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) :
    Kraken.RISCV.encS imm12 rs2 rs1 f3 op = Spec.encS imm12 rs2 rs1 f3 op :=
  kraken_encR_eq_spec (imm12.extractLsb' 5 7) rs2 rs1 f3 (imm12.extractLsb' 0 5) op

private theorem kraken_encU_eq_spec (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    Kraken.RISCV.encU imm20 rd op = Spec.encU imm20 rd op :=
  bv_app_assoc rfl rfl imm20 rd op

private theorem kraken_encB_eq_spec (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    Kraken.RISCV.encB imm13 rs2 rs1 f3 = Spec.encB imm13 rs2 rs1 f3 := by
  unfold Kraken.RISCV.encB Spec.encB Kraken.RISCV.opBranch opcBranch
  exact bv_app8 rfl rfl (imm13.extractLsb' 12 1) (imm13.extractLsb' 5 6) rs2 rs1 f3
    (imm13.extractLsb' 1 4) (imm13.extractLsb' 11 1) 0x63#7

private theorem kraken_encJ_eq_spec (imm21 : BitVec 21) (rd : BitVec 5) :
    Kraken.RISCV.encJ imm21 rd = Spec.encJ imm21 rd := by
  unfold Kraken.RISCV.encJ Spec.encJ Kraken.RISCV.opJal opcJal
  exact bv_app6 rfl rfl (imm21.extractLsb' 20 1) (imm21.extractLsb' 1 10)
    (imm21.extractLsb' 11 1) (imm21.extractLsb' 12 8) rd 0x6F#7

private theorem rvc_addi4_imm_eq (c : BitVec 16) :
    (0#2 ++ (c.extractLsb' 7 4 ++ (c.extractLsb' 11 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 6 1 ++ 0#2)))) : BitVec 12) =
    0#2 ++ c.extractLsb' 7 4 ++ c.extractLsb' 11 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 6 1 ++ 0#2 :=
  bv_app6 rfl rfl 0#2 (c.extractLsb' 7 4) (c.extractLsb' 11 2)
    (c.extractLsb' 5 1) (c.extractLsb' 6 1) 0#2

private theorem rvc_addi4_nz (c : BitVec 16) (h : (c.extractLsb' 5 8 != 0#8) = true) :
    (0#2 ++ c.extractLsb' 7 4 ++ c.extractLsb' 11 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 6 1 ++ 0#2 == 0#12) = false := by
  apply Bool.eq_false_iff.mpr; intro hz
  have hEq : 0#2 ++ c.extractLsb' 7 4 ++ c.extractLsb' 11 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 6 1 ++ 0#2 = 0#12 := beq_iff_eq.mp hz
  have h8 : c.extractLsb' 5 8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb (k : Nat) :
        (0#2 ++ c.extractLsb' 7 4 ++ c.extractLsb' 11 2 ++ c.extractLsb' 5 1 ++
          c.extractLsb' 6 1 ++ 0#2).getLsbD k = false := by
      rw [hEq]; exact BitVec.getLsbD_zero
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero] at hb ⊢
    match i, hi with
    | 0, _ => simpa using hb 3
    | 1, _ => simpa using hb 2
    | 2, _ => simpa using hb 6
    | 3, _ => simpa using hb 7
    | 4, _ => simpa using hb 8
    | 5, _ => simpa using hb 9
    | 6, _ => simpa using hb 4
    | 7, _ => simpa using hb 5
    | _ + 8, hi => omega
  rw [h8] at h; cases h

private theorem rvc_lw_imm_eq (c : BitVec 16) :
    (0#5 ++ (c.extractLsb' 5 1 ++ (c.extractLsb' 10 3 ++ (c.extractLsb' 6 1 ++ 0#2))) : BitVec 12) =
    0#5 ++ c.extractLsb' 5 1 ++ c.extractLsb' 10 3 ++ c.extractLsb' 6 1 ++ 0#2 :=
  bv_app5 rfl rfl 0#5 (c.extractLsb' 5 1) (c.extractLsb' 10 3) (c.extractLsb' 6 1) 0#2

private theorem rvc_joff_imm_eq (c : BitVec 16) :
    (c.extractLsb' 12 1 ++ (c.extractLsb' 8 1 ++ (c.extractLsb' 9 2 ++
      (c.extractLsb' 6 1 ++ (c.extractLsb' 7 1 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 11 1 ++ (c.extractLsb' 3 3 ++ 0#1))))))) : BitVec 12) =
    c.extractLsb' 12 1 ++ c.extractLsb' 8 1 ++ c.extractLsb' 9 2 ++
      c.extractLsb' 6 1 ++ c.extractLsb' 7 1 ++ c.extractLsb' 2 1 ++
      c.extractLsb' 11 1 ++ c.extractLsb' 3 3 ++ 0#1 :=
  bv_app9 rfl rfl (c.extractLsb' 12 1) (c.extractLsb' 8 1) (c.extractLsb' 9 2)
    (c.extractLsb' 6 1) (c.extractLsb' 7 1) (c.extractLsb' 2 1)
    (c.extractLsb' 11 1) (c.extractLsb' 3 3) 0#1

private theorem rvc_boff_imm_eq (c : BitVec 16) :
    (c.extractLsb' 12 1 ++ (c.extractLsb' 5 2 ++ (c.extractLsb' 2 1 ++
      (c.extractLsb' 10 2 ++ (c.extractLsb' 3 2 ++ 0#1)))) : BitVec 9) =
    c.extractLsb' 12 1 ++ c.extractLsb' 5 2 ++ c.extractLsb' 2 1 ++
      c.extractLsb' 10 2 ++ c.extractLsb' 3 2 ++ 0#1 :=
  bv_app6 rfl rfl (c.extractLsb' 12 1) (c.extractLsb' 5 2) (c.extractLsb' 2 1)
    (c.extractLsb' 10 2) (c.extractLsb' 3 2) 0#1

private theorem bv6_sext8_app4_eq_sext12 (v : BitVec 6) :
    (v.signExtend 8 ++ 0#4 : BitVec 12) = (v ++ 0#4 : BitVec 10).signExtend 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
    hi, decide_true, Bool.true_and]
  by_cases h4 : i < 4
  · simp [h4, show i < 10 by omega]
  · by_cases h10 : i < 10
    · simp [h4, h10, show i - 4 < 8 by omega, show i - 4 < 6 by omega]
    · simp [h4, h10, show i - 4 < 8 by omega, show ¬(i - 4 < 6) by omega]

private theorem rvc_addi16_imm_eq (c : BitVec 16) :
    (BitVec.signExtend 8
      (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
        (c.extractLsb' 2 1 ++ c.extractLsb' 6 1)))) ++ 0#4 : BitVec 12) =
    (c.extractLsb' 12 1 ++ c.extractLsb' 3 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 2 1 ++ c.extractLsb' 6 1 ++ 0#4 : BitVec 10).signExtend 12 := by
  have h6 : (c.extractLsb' 12 1 ++ (c.extractLsb' 3 2 ++ (c.extractLsb' 5 1 ++
      (c.extractLsb' 2 1 ++ c.extractLsb' 6 1))) : BitVec 6) =
      c.extractLsb' 12 1 ++ c.extractLsb' 3 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 2 1 ++ c.extractLsb' 6 1 :=
    bv_app5 rfl rfl (c.extractLsb' 12 1) (c.extractLsb' 3 2) (c.extractLsb' 5 1)
      (c.extractLsb' 2 1) (c.extractLsb' 6 1)
  rw [h6]
  exact bv6_sext8_app4_eq_sext12 _

private theorem rvc_addi16_nz (c : BitVec 16)
    (h : (c.extractLsb' 12 1 ++ c.extractLsb' 2 5 != 0#6) = true) :
    (c.extractLsb' 12 1 ++ c.extractLsb' 3 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 2 1 ++ c.extractLsb' 6 1 ++ 0#4 == 0#10) = false := by
  apply Bool.eq_false_iff.mpr; intro hz
  have hEq : c.extractLsb' 12 1 ++ c.extractLsb' 3 2 ++ c.extractLsb' 5 1 ++
      c.extractLsb' 2 1 ++ c.extractLsb' 6 1 ++ 0#4 = 0#10 := beq_iff_eq.mp hz
  have h6 : c.extractLsb' 12 1 ++ c.extractLsb' 2 5 = 0#6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb (k : Nat) :
        (c.extractLsb' 12 1 ++ c.extractLsb' 3 2 ++ c.extractLsb' 5 1 ++
          c.extractLsb' 2 1 ++ c.extractLsb' 6 1 ++ 0#4).getLsbD k = false := by
      rw [hEq]; exact BitVec.getLsbD_zero
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero] at hb ⊢
    match i, hi with
    | 0, _ => simpa using hb 5
    | 1, _ => simpa using hb 7
    | 2, _ => simpa using hb 8
    | 3, _ => simpa using hb 6
    | 4, _ => simpa using hb 4
    | 5, _ => simpa using hb 9
    | _ + 6, hi => omega
  rw [h6] at h; cases h

private theorem rvc_lwsp_imm_eq (c : BitVec 16) :
    (0#4 ++ (c.extractLsb' 2 2 ++ (c.extractLsb' 12 1 ++ (c.extractLsb' 4 3 ++ 0#2))) : BitVec 12) =
    0#4 ++ c.extractLsb' 2 2 ++ c.extractLsb' 12 1 ++ c.extractLsb' 4 3 ++ 0#2 :=
  bv_app5 rfl rfl 0#4 (c.extractLsb' 2 2) (c.extractLsb' 12 1) (c.extractLsb' 4 3) 0#2

private theorem rvc_swsp_imm_eq (c : BitVec 16) :
    (0#4 ++ (c.extractLsb' 7 2 ++ (c.extractLsb' 9 4 ++ 0#2)) : BitVec 12) =
    0#4 ++ c.extractLsb' 7 2 ++ c.extractLsb' 9 4 ++ 0#2 :=
  bv_app4 rfl rfl 0#4 (c.extractLsb' 7 2) (c.extractLsb' 9 4) 0#2

private theorem extract12_eq_zero_iff (c : BitVec 16) :
    c.extractLsb' 12 1 = 0#1 ↔ c[12] = false := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 1 => v[0]) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp [h]

/-- **All-Cases RVC Spec Alignment (ALL `2^16` halfwords, `<= std3`):**
Every 16-bit compressed halfword expanded by `Kraken.RISCV.expandRvc .RV32` expands bit-for-bit
identically under `Spec.rvcExpand`. -/
theorem kraken_expandRvc_implies_spec (c : BitVec 16) (w : BitVec 32)
    (h : Kraken.RISCV.expandRvc .RV32 c = some w) :
    Spec.rvcExpand c = some w := by
  unfold Kraken.RISCV.expandRvc Kraken.RISCV.rvcLegal at h
  unfold Spec.rvcExpand Spec.rvcRegPrime
  dsimp only at h ⊢
  rcases bv2_cases (c.extractLsb' 0 2) with hop | hop | hop | hop
  · -- Quadrant 00
    rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · -- C.ADDI4SPN
      cases hnz : (c.extractLsb' 5 8 != 0#8)
      · simp [hop, hf3, hnz] at h
      · simp [hop, hf3, hnz] at h
        simp [hop, hf3, rvc_addi4_nz c hnz]
        rw [← h, rvc_addi4_imm_eq, kraken_encI_eq_spec]; rfl
    · simp [hop, hf3] at h
    · -- C.LW
      simp [hop, hf3] at h ⊢
      rw [← h, rvc_lw_imm_eq, kraken_encI_eq_spec]; rfl
    · simp [hop, hf3] at h
    · simp [hop, hf3] at h
    · simp [hop, hf3] at h
    · -- C.SW
      simp [hop, hf3] at h ⊢
      rw [← h, rvc_lw_imm_eq, kraken_encS_eq_spec]; rfl
    · simp [hop, hf3] at h
  · -- Quadrant 01
    rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · simp [hop, hf3] at h ⊢; rw [← h, kraken_encI_eq_spec]; rfl
    · simp [hop, hf3] at h ⊢; rw [← h, rvc_joff_imm_eq, kraken_encJ_eq_spec]
    · simp [hop, hf3] at h ⊢; rw [← h, kraken_encI_eq_spec]; rfl
    · -- C.ADDI16SP / C.LUI
      cases hnz : (c.extractLsb' 12 1 ++ c.extractLsb' 2 5 != 0#6)
      · simp [hop, hf3, hnz] at h
      · cases hrd2 : (c.extractLsb' 7 5 == 2#5)
        · simp [hop, hf3, hnz, hrd2] at h
          have himm6F : (c.extractLsb' 12 1 ++ c.extractLsb' 2 5 == 0#6) = false := by
            simpa [bne] using hnz
          simp [hop, hf3, himm6F]
          rw [← h, kraken_encU_eq_spec]; rfl
        · simp [hop, hf3, hnz, hrd2] at h
          simp [hop, hf3, rvc_addi16_nz c hnz]
          rw [← h, rvc_addi16_imm_eq, kraken_encI_eq_spec]; rfl
    · -- C.SRLI / C.SRAI / C.ANDI / C.SUB/XOR/OR/AND
      rcases bv2_cases (c.extractLsb' 10 2) with hsub | hsub | hsub | hsub
      · cases hb12 : c[12]
        · have he12 := (extract12_eq_zero_iff c).mpr hb12
          simp [hop, hf3, hsub, hb12] at h
          simp [hop, hf3, hsub, he12]
          rw [← h, kraken_encI_eq_spec]; rfl
        · simp [hop, hf3, hsub, hb12] at h
      · cases hb12 : c[12]
        · have he12 := (extract12_eq_zero_iff c).mpr hb12
          simp [hop, hf3, hsub, hb12] at h
          simp [hop, hf3, hsub, he12]
          rw [← h, kraken_encI_eq_spec]; rfl
        · simp [hop, hf3, hsub, hb12] at h
      · simp [hop, hf3, hsub] at h ⊢; rw [← h, kraken_encI_eq_spec]; rfl
      · cases hb12 : c[12]
        · have he12 := (extract12_eq_zero_iff c).mpr hb12
          rcases bv2_cases (c.extractLsb' 5 2) with hop2 | hop2 | hop2 | hop2 <;>
          · simp [hop, hf3, hsub, hb12, hop2] at h
            simp [hop, hf3, hsub, he12, hop2]
            rw [← h, kraken_encR_eq_spec]; rfl
        · simp [hop, hf3, hsub, hb12] at h
    · simp [hop, hf3] at h ⊢; rw [← h, rvc_joff_imm_eq, kraken_encJ_eq_spec]
    · simp [hop, hf3] at h ⊢; rw [← h, rvc_boff_imm_eq, kraken_encB_eq_spec]
    · simp [hop, hf3] at h ⊢; rw [← h, rvc_boff_imm_eq, kraken_encB_eq_spec]
  · -- Quadrant 10
    rcases bv3_cases (c.extractLsb' 13 3) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
    · cases hb12 : c[12]
      · have he12 := (extract12_eq_zero_iff c).mpr hb12
        simp [hop, hf3, hb12] at h
        simp [hop, hf3, he12]
        rw [← h, kraken_encI_eq_spec]; rfl
      · simp [hop, hf3, hb12] at h
    · simp [hop, hf3] at h
    · cases hrdNz : (c.extractLsb' 7 5 != 0#5)
      · simp [hop, hf3, hrdNz] at h
      · have hrd0 : (c.extractLsb' 7 5 == 0#5) = false := by simpa [bne] using hrdNz
        simp [hop, hf3, hrdNz] at h
        simp [hop, hf3, hrd0]
        rw [← h, rvc_lwsp_imm_eq, kraken_encI_eq_spec]; rfl
    · simp [hop, hf3] at h
    · -- C.JR / C.MV / C.EBREAK / C.JALR / C.ADD
      rcases bv1_cases (c.extractLsb' 12 1) with hb12 | hb12
      · have hg12 : c[12] = false := (extract12_eq_zero_iff c).mp hb12
        cases hrs2 : (c.extractLsb' 2 5 == 0#5)
        · have hrs2Nz : (c.extractLsb' 2 5 != 0#5) = true := by simp [bne, hrs2]
          simp [hop, hf3, hb12, hrs2, hrs2Nz] at h
          simp [hop, hf3, hb12]
          rw [← h, kraken_encR_eq_spec]; rfl
        · have hrs2Nz : (c.extractLsb' 2 5 != 0#5) = false := by simp [bne, hrs2]
          cases hrd : (c.extractLsb' 7 5 == 0#5)
          · have hrdNz : (c.extractLsb' 7 5 != 0#5) = true := by simp [bne, hrd]
            simp [hop, hf3, hb12, hrs2, hrdNz] at h
            simp [hop, hf3, hb12]
            rw [← h, kraken_encI_eq_spec]; rfl
          · have hrdNz : (c.extractLsb' 7 5 != 0#5) = false := by simp [bne, hrd]
            simp [hop, hf3, hg12, hrs2Nz, hrdNz] at h
      · have hg12 : c[12] = true := by
          cases hg : c[12]
          · have := (extract12_eq_zero_iff c).mpr hg; rw [hb12] at this; cases this
          · rfl
        cases hrs2 : (c.extractLsb' 2 5 == 0#5)
        · simp [hop, hf3, hb12, hg12, hrs2] at h
          simp [hop, hf3, hb12]
          rw [← h, kraken_encR_eq_spec]; rfl
        · cases hrd : (c.extractLsb' 7 5 == 0#5)
          · have hrdNz : (c.extractLsb' 7 5 != 0#5) = true := by simp [bne, hrd]
            simp [hop, hf3, hb12, hg12, hrs2, hrdNz] at h
            simp [hop, hf3, hb12]
            rw [← h, kraken_encI_eq_spec]; rfl
          · have hrdNz : (c.extractLsb' 7 5 != 0#5) = false := by simp [bne, hrd]
            simp [hop, hf3, hb12, hg12, hrs2, hrdNz] at h
            simp [hop, hf3, hb12]; exact h
    · simp [hop, hf3] at h
    · simp [hop, hf3] at h ⊢; rw [← h, rvc_swsp_imm_eq, kraken_encS_eq_spec]; rfl
    · simp [hop, hf3] at h
  · -- Quadrant 11
    simp [hop] at h

/-- **All-Cases Quartz RVC Decompressor Alignment (ALL `2^16` halfwords, `<= std3`):**
Every 16-bit compressed halfword expanded by `Kraken.RISCV.expandRvc .RV32` is decoded identically
by our actual synthesizable Quartz **`qRvcDecomp`** circuit (`valid = 1#1 ∧ instr32 = w`). -/
theorem kraken_expandRvc_implies_qRvcDecomp (c : BitVec 16) (w : BitVec 32)
    (h : Kraken.RISCV.expandRvc .RV32 c = some w) :
    let o := RvcOut.ofQ ((qRvcDecomp (var := QType.interp) (fn := QType.interpFn)).interp c)
    o.valid = 1#1 ∧ o.instr32 = w := by
  have hSpec := kraken_expandRvc_implies_spec c w h
  have hQ := RvcDecomp.qRvcDecomp_eq_spec c
  dsimp only at hQ ⊢
  rw [hSpec] at hQ
  exact hQ

/-! ## 3. BitVec, `Int64`, Register-File, & Memory-Bus Equivalence Lemmas (`<= std3`) -/

private theorem int64_zext32_toUInt64_toNat (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem int64_zext32_setWidth32 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]

private theorem int64_eq_zext32_of_lt (t : Int64) (h : t.toUInt64.toNat < 2 ^ 32) :
    t = Int64.ofBitVec ((t.toBitVec.setWidth 32).zeroExtend 64) := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  have ht : t.toBitVec.toNat < 2 ^ 32 := h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (Nat.lt_trans ht (by decide))]

private theorem int64_add_setWidth32 (a b : Int64) :
    (a + b).toBitVec.setWidth 32 = a.toBitVec.setWidth 32 + b.toBitVec.setWidth 32 := by
  rw [Int64.toBitVec_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 : (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 64 % 2 ^ 32 =
      (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 32 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rw [h1, Nat.add_mod]

private theorem bv_signExtend64_setWidth32 {k : Nat} (x : BitVec k) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
    show i < 64 by omega, decide_true, Bool.true_and]

private theorem rvImmI_setWidth32 (w : BitVec 32) :
    (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32 = immI w := by
  unfold Kraken.RISCV.rvImmI immI
  rw [Int64.toBitVec_ofBitVec]
  exact bv_signExtend64_setWidth32 _

private theorem rvImmS_setWidth32 (w : BitVec 32) :
    (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32 = immS w := by
  unfold Kraken.RISCV.rvImmS immS
  rw [Int64.toBitVec_ofBitVec]
  exact bv_signExtend64_setWidth32 _

private theorem rvImmB_setWidth32 (w : BitVec 32) :
    (Kraken.RISCV.rvImmB w).toBitVec.setWidth 32 = immB w := by
  unfold Kraken.RISCV.rvImmB immB
  rw [Int64.toBitVec_ofBitVec, bv_signExtend64_setWidth32]
  exact congrArg (BitVec.signExtend 32) (bv_app5 rfl rfl (w.extractLsb' 31 1)
    (w.extractLsb' 7 1) (w.extractLsb' 25 6) (w.extractLsb' 8 4) 0#1)

private theorem rvImmJ_setWidth32 (w : BitVec 32) :
    (Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32 = immJ w := by
  unfold Kraken.RISCV.rvImmJ immJ
  rw [Int64.toBitVec_ofBitVec, bv_signExtend64_setWidth32]
  exact congrArg (BitVec.signExtend 32) (bv_app5 rfl rfl (w.extractLsb' 31 1)
    (w.extractLsb' 12 8) (w.extractLsb' 20 1) (w.extractLsb' 21 10) 0#1)

private theorem rvImmU_shl12 (w : BitVec 32) :
    ((Kraken.RISCV.rvImmU w).toBitVec.setWidth 32) <<< 12 = immU w := by
  unfold Kraken.RISCV.rvImmU immU
  have hSw : (Int64.ofNat (w.extractLsb' 12 20).toNat).toBitVec.setWidth 32 =
      (w.extractLsb' 12 20).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have h64 : (Int64.ofNat (w.extractLsb' 12 20).toNat).toBitVec.toNat =
        (w.extractLsb' 12 20).toNat := by
      simp [Int64.toBitVec_ofNat']; omega
    rw [h64]
  rw [hSw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h12 : i < 12
  · simp [h12]
  · simp [h12, show 12 ≤ i by omega, hi, show i - 12 < 32 by omega]

private theorem bv32_getLsbD0_iff_mod2 (x : BitVec 32) :
    x.getLsbD 0 = false ↔ x.toNat % 2 = 0 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

private theorem bv32_add_even (a b : BitVec 32)
    (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by
  rw [bv32_getLsbD0_iff_mod2] at ha hb ⊢
  rw [BitVec.toNat_add]; omega

private theorem bv32_and_not1_even (x : BitVec 32) :
    (x &&& 0xFFFFFFFE#32).getLsbD 0 = false := by
  simp

private theorem bv32_not_slt_eq_sle (a b : BitVec 32) : (!a.slt b) = b.sle a := by
  simp only [BitVec.slt, BitVec.sle]
  by_cases h : a.toInt < b.toInt
  · simp [h, show ¬(b.toInt ≤ a.toInt) by omega]
  · simp [h, show b.toInt ≤ a.toInt by omega]

private theorem bv32_not_ult_eq_ule (a b : BitVec 32) : (!a.ult b) = b.ule a := by
  simp only [BitVec.ult, BitVec.ule]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬(b.toNat ≤ a.toNat) by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem bv32_and31_toNat (v : BitVec 32) : (v &&& 31#32).toNat = v.toNat % 32 := by
  rw [BitVec.toNat_and]
  change (v.toNat &&& 31) = v.toNat % 32
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem shamt_immI_eq (w : BitVec 32) :
    (immI w &&& 31#32).toNat = (w.extractLsb' 20 5).toNat := by
  have hEq : (immI w &&& 31#32) = (w.extractLsb' 20 5).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [immI, BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · have hm : (31#32 : BitVec 32).getLsbD i = true := by
        match i, h5 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
        | _ + 5, h5 => omega
      simp [h5, show i < 12 by omega, hm]
    · have hm : (31#32 : BitVec 32).getLsbD i = false := by
        simp only [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h5, hm]
  have hLt := Nat.lt_trans (w.extractLsb' 20 5).isLt (by decide : 2 ^ 5 < 2 ^ 32)
  rw [hEq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hLt]

private theorem reg_ofBitVec5_toNat (r : BitVec 5) :
    (Kraken.RISCV.Reg.ofBitVec5 r).toNat = r.toNat :=
  congrArg Fin.val (Kraken.RISCV.Reg.toFin_ofFin ⟨r.toNat, r.isLt⟩)

private theorem isRv32eReg_iff_lt16 (r : BitVec 5) :
    isRv32eReg (Kraken.RISCV.Reg.ofBitVec5 r) = true ↔ r.toNat < 16 := by
  simp [isRv32eReg, reg_ofBitVec5_toNat]

private theorem isLegalReg_of_lt16 (r : BitVec 5) (h : r.toNat < 16) :
    Spec.isLegalReg r = true := by
  simp [Spec.isLegalReg, Spec.isGprIdx, h]

private theorem readRegBio_eq_kraken {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (bioIn : BitVec 8) (cyc : BitVec 32)
    (r : BitVec 5) (hr : r.toNat < 16) :
    Spec.readRegBio s bioIn cyc r = kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 r) := by
  unfold Spec.readRegBio
  simp only [hr, ↓reduceDIte]
  by_cases h0 : r == 0#5
  · simp only [h0, ↓reduceIte]
    have hr0 : r = 0#5 := beq_iff_eq.mp h0
    subst hr0; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact hRel.2.2.2 ⟨r.toNat, hr⟩

private theorem archRel_writeRegBio {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (rd : BitVec 5) (hrd : rd.toNat < 16) (v : BitVec 32)
    (pc' : BitVec 32) (hPcEven : pc'.getLsbD 0 = false) (dmem' : Mem 32) :
    archRel
      { Spec.writeRegBio { s with qwaitReq := false } rd v with pc := pc' }
      ⟨{ regs := kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 rd) v, dmem := dmem'
       , csrs := kst.data.csrs },
        Int64.ofBitVec (pc'.zeroExtend 64)⟩ := by
  refine ⟨?_, hPcEven, rfl, ?_⟩
  · unfold Spec.writeRegBio
    by_cases h0 : (rd == 0#5) = true
    · simp [h0, hRel.1]
    · simp [h0, hrd, hRel.1]
  · intro i
    unfold Spec.writeRegBio; dsimp only
    by_cases h0 : (rd == 0#5) = true
    · have hrd0 : rd = 0#5 := beq_iff_eq.mp h0
      subst hrd0
      simp only [beq_self_eq_true, ↓reduceIte]
      change s.regs i = (kst.data.regs.set .x0 v).get (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩)
      rw [Kraken.RISCV.RegFile.set_x0]
      exact hRel.2.2.2 i
    · have h0F : (rd == 0#5) = false := Bool.eq_false_iff.mpr h0
      have hrdNe0 : rd.toNat ≠ 0 := by
        intro hz; apply h0; exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)
      have hRegNe0 : Kraken.RISCV.Reg.ofBitVec5 rd ≠ .x0 := by
        intro hEq
        have := congrArg Kraken.RISCV.Reg.toNat hEq
        rw [reg_ofBitVec5_toNat] at this; exact hrdNe0 this
      simp only [h0F, Bool.false_eq_true, ↓reduceIte, hrd]
      by_cases hi : i.val = rd.toNat
      · simp only [hi, beq_self_eq_true, ↓reduceIte]
        change v =
          (kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 rd) v).get (Kraken.RISCV.Reg.ofBitVec5 rd)
        exact (Kraken.RISCV.RegFile.get_set_same _ hRegNe0 v).symm
      · have hiF : (i.val == rd.toNat) = false := beq_eq_false_iff_ne.mpr hi
        simp only [hiF, Bool.false_eq_true, ↓reduceIte]
        have hRegNe : Kraken.RISCV.Reg.ofBitVec5 rd ≠
            Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩ := by
          intro hEq
          have := congrArg Kraken.RISCV.Reg.toNat hEq
          rw [reg_ofBitVec5_toNat] at this
          have hiN : (Kraken.RISCV.Reg.ofFin ⟨i.val, by omega⟩).toNat = i.val :=
            congrArg Fin.val (Kraken.RISCV.Reg.toFin_ofFin ⟨i.val, by omega⟩)
          omega
        rw [Kraken.RISCV.RegFile.get_set_of_ne _ hRegNe]
        exact hRel.2.2.2 i

private theorem archRel_updPc {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    (hRel : archRel s kst) (pc' : BitVec 32) (hPcEven : pc'.getLsbD 0 = false)
    (dmem' : Mem 32) :
    archRel { s with qwaitReq := false, pc := pc' }
      ⟨{ kst.data with dmem := dmem' }, Int64.ofBitVec (pc'.zeroExtend 64)⟩ :=
  ⟨hRel.1, hPcEven, rfl, hRel.2.2.2⟩

/-! ### Memory Bus `extractLoadData ↔ Mem.loadInt` and `alignStoreData ↔ Mem.storeInt` -/

private theorem bv32_shl_shr_byte (x : BitVec 8) (k : Nat) (hk : k < 4) :
    ((x.setWidth 32 <<< (k * 8)) >>> (k * 8)).extractLsb' 0 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    Nat.zero_add, hi, decide_true, Bool.true_and]
  have h1 : k * 8 + i < 32 := by omega
  have h2 : ¬(k * 8 + i < k * 8) := by omega
  have h3 : k * 8 + i - k * 8 = i := by omega
  have h4 : i < 32 := by omega
  simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_false, Bool.true_and]

private theorem bv32_shl_shr_half (x : BitVec 16) (k : Nat) (hk : k ≤ 2) :
    ((x.setWidth 32 <<< (k * 8)) >>> (k * 8)).extractLsb' 0 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    Nat.zero_add, hi, decide_true, Bool.true_and]
  have h1 : k * 8 + i < 32 := by omega
  have h2 : ¬(k * 8 + i < k * 8) := by omega
  have h3 : k * 8 + i - k * 8 = i := by omega
  have h4 : i < 32 := by omega
  simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_false, Bool.true_and]

private theorem bv32_extract0_8_eq_setWidth (v : BitVec 32) :
    v.extractLsb' 0 8 = v.setWidth 8 :=
  (BitVec.setWidth_eq_extractLsb' (by decide)).symm

private theorem bv32_extract0_16_eq_setWidth (v : BitVec 32) :
    v.extractLsb' 0 16 = v.setWidth 16 :=
  (BitVec.setWidth_eq_extractLsb' (by decide)).symm

private theorem addr_mod4_le2_of_isAligned_W16 (addr : BitVec 32)
    (hAl : Kraken.RISCV.isAligned .W16 addr = true) :
    addr.toNat % 4 ≤ 2 := by
  have hBit0 : addr.getLsbD 0 = false := by simpa [Kraken.RISCV.isAligned] using hAl
  have hMod2 : addr.toNat % 2 = 0 := (bv32_getLsbD0_iff_mod2 addr).mp hBit0
  omega

/-- Exact byte-load equivalence: `Spec.extractLoadData (memWord32 dmem addr f3)` agrees with
`Mem.loadInt dmem addr 1` for both `LB` (`0#3`) and `LBU` (`4#3`). -/
theorem extractLoadData_byte_eq_loadInt (dmem : Mem 32) (addr : BitVec 32) (i : Int)
    (hLoad : Mem.loadInt dmem addr 1 = some i) :
    Spec.extractLoadData (memWord32 dmem addr 0#3) (addr.extractLsb' 0 2) 0#3 =
      (BitVec.ofInt 8 i).signExtend 32 ∧
    Spec.extractLoadData (memWord32 dmem addr 4#3) (addr.extractLsb' 0 2) 4#3 =
      (BitVec.ofInt 8 i).zeroExtend 32 := by
  simp [Spec.extractLoadData, memWord32, hLoad]
  rw [bv32_shl_shr_byte _ (addr.toNat % 4) (Nat.mod_lt _ (by decide))]
  exact ⟨rfl, rfl⟩

/-- Exact halfword-load equivalence: `Spec.extractLoadData (memWord32 dmem addr f3)` agrees with
`Mem.loadInt dmem addr 2` for aligned `LH` (`1#3`) and `LHU` (`5#3`). -/
theorem extractLoadData_half_eq_loadInt (dmem : Mem 32) (addr : BitVec 32) (i : Int)
    (hAl : Kraken.RISCV.isAligned .W16 addr = true)
    (hLoad : Mem.loadInt dmem addr 2 = some i) :
    Spec.extractLoadData (memWord32 dmem addr 1#3) (addr.extractLsb' 0 2) 1#3 =
      (BitVec.ofInt 16 i).signExtend 32 ∧
    Spec.extractLoadData (memWord32 dmem addr 5#3) (addr.extractLsb' 0 2) 5#3 =
      (BitVec.ofInt 16 i).zeroExtend 32 := by
  simp [Spec.extractLoadData, memWord32, hLoad]
  rw [bv32_shl_shr_half _ (addr.toNat % 4) (addr_mod4_le2_of_isAligned_W16 addr hAl)]
  exact ⟨rfl, rfl⟩

/-- Exact word-load equivalence: `Spec.extractLoadData (memWord32 dmem addr 2#3)` agrees with
`Mem.loadInt dmem addr 4` for aligned `LW` (`2#3`). -/
theorem extractLoadData_word_eq_loadInt (dmem : Mem 32) (addr : BitVec 32) (i : Int)
    (_hAl : Kraken.RISCV.isAligned .W32 addr = true)
    (hLoad : Mem.loadInt dmem addr 4 = some i) :
    Spec.extractLoadData (memWord32 dmem addr 2#3) (addr.extractLsb' 0 2) 2#3 =
      (BitVec.ofInt 32 i).signExtend 32 := by
  simp [Spec.extractLoadData, memWord32, hLoad]

/-- Exact byte-store equivalence: `applyTv0MemOp` for `SB` (`0#3`) equals `Mem.storeInt`. -/
theorem applyTv0MemOp_sb_eq_storeInt (dmem : Mem 32) (addr v : BitVec 32) :
    let (wd, ws) := Spec.alignStoreData v (addr.extractLsb' 0 2) 0#3
    applyTv0MemOp dmem { isStore := true, addr := addr, wdata := wd, wstrb := ws, funct3 := 0#3 } =
      Mem.storeInt dmem addr 1 (v.setWidth 8).toInt := by
  dsimp only [Spec.alignStoreData, applyTv0MemOp]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [bv32_shl_shr_byte _ (addr.extractLsb' 0 2).toNat (addr.extractLsb' 0 2).isLt,
    bv32_extract0_8_eq_setWidth]

/-- Exact halfword-store equivalence: `applyTv0MemOp` for aligned `SH` (`1#3`) equals
`Mem.storeInt`. -/
theorem applyTv0MemOp_sh_eq_storeInt (dmem : Mem 32) (addr v : BitVec 32)
    (hAl : Kraken.RISCV.isAligned .W16 addr = true) :
    let (wd, ws) := Spec.alignStoreData v (addr.extractLsb' 0 2) 1#3
    applyTv0MemOp dmem { isStore := true, addr := addr, wdata := wd, wstrb := ws, funct3 := 1#3 } =
      Mem.storeInt dmem addr 2 (v.setWidth 16).toInt := by
  dsimp only [Spec.alignStoreData, applyTv0MemOp]
  simp only [show (1#3 == 0#3) = false from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true]
  have hk : (addr.extractLsb' 0 2).toNat ≤ 2 := by
    simpa using addr_mod4_le2_of_isAligned_W16 addr hAl
  rw [bv32_shl_shr_half _ (addr.extractLsb' 0 2).toNat hk, bv32_extract0_16_eq_setWidth]

/-- Exact word-store equivalence: `applyTv0MemOp` for aligned `SW` (`2#3`) equals
`Mem.storeInt`. -/
theorem applyTv0MemOp_sw_eq_storeInt (dmem : Mem 32) (addr v : BitVec 32)
    (_hAl : Kraken.RISCV.isAligned .W32 addr = true) :
    let (wd, ws) := Spec.alignStoreData v (addr.extractLsb' 0 2) 2#3
    applyTv0MemOp dmem { isStore := true, addr := addr, wdata := wd, wstrb := ws, funct3 := 2#3 } =
      Mem.storeInt dmem addr 4 v.toInt := by
  simp [Spec.alignStoreData, applyTv0MemOp]

/-! ## 4. Clean `Spec.tv0Step` Reduction Lemmas & Per-Opcode Refinement (`<= std3`) -/

private theorem rvRd_eq (w : BitVec 32) : Kraken.RISCV.rvRd w = instrRd w := rfl
private theorem rvFunct3_eq (w : BitVec 32) : Kraken.RISCV.rvFunct3 w = instrFunct3 w := rfl
private theorem rvRs1_eq (w : BitVec 32) : Kraken.RISCV.rvRs1 w = instrRs1 w := rfl
private theorem rvRs2_eq (w : BitVec 32) : Kraken.RISCV.rvRs2 w = instrRs2 w := rfl
private theorem rvFunct7_eq (w : BitVec 32) : Kraken.RISCV.rvFunct7 w = instrFunct7 w := rfl
private theorem rv32icCfg_ialign : rv32icCfg.ialign = 2 := rfl

private theorem execDecoded_nextPc_eq (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (hRel : archRel s kst) (isComp : BitVec 1) :
    let sz := if isComp == 1#1 then 2 else 4
    let pcInc : BitVec 32 := if isComp == 1#1 then 2#32 else 4#32
    Int64.ofBitVec (((kst.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofBitVec ((s.pc + pcInc).zeroExtend 64) := by
  dsimp only
  rw [hRel.2.2.1, int64_zext32_setWidth32]
  cases (isComp == 1#1) <;> rfl

private theorem pcNextSeq_even (s : Tv0ArchState) (hEven : s.pc.getLsbD 0 = false) (isComp : Bool) :
    (s.pc + (if isComp then 2#32 else 4#32)).getLsbD 0 = false := by
  apply bv32_add_even _ _ hEven
  cases isComp <;> decide

private theorem tv0Step_lui (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcLui)
    (hRd : Spec.isLegalReg (instrRd w) = true) :
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w) (immU w) with
         pc := s.pc + (if ic then 2#32 else 4#32) }, {}) := by
  unfold Spec.tv0Step; simp [hH, hO, hRd]

private theorem tv0Step_auipc (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcAuipc)
    (hRd : Spec.isLegalReg (instrRd w) = true) :
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w) (s.pc + immU w) with
         pc := s.pc + (if ic then 2#32 else 4#32) }, {}) := by
  unfold Spec.tv0Step; simp [hH, hO, hRd, opcLui, opcAuipc]

private theorem tv0Step_jal (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcJal)
    (hRd : Spec.isLegalReg (instrRd w) = true) (hT : (s.pc + immJ w).getLsbD 0 = false) :
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w)
           (s.pc + (if ic then 2#32 else 4#32)) with
         pc := s.pc + immJ w }, {}) := by
  have hT' : (s.pc + immJ w)[0] = false := by
    rw [← BitVec.getLsbD_eq_getElem]; exact hT
  unfold Spec.tv0Step; simp [hH, hO, hRd, hT', opcLui, opcAuipc, opcJal]

private theorem tv0Step_jalr (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcJalr)
    (hF3 : instrFunct3 w = 0#3) (hRs1 : Spec.isLegalReg (instrRs1 w) = true)
    (hRd : Spec.isLegalReg (instrRd w) = true) :
    let tgt := (Spec.readRegBio s bio cyc (instrRs1 w) + immI w) &&& 0xFFFFFFFE#32
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w)
           (s.pc + (if ic then 2#32 else 4#32)) with pc := tgt }, {}) := by
  unfold Spec.tv0Step
  simp [hH, hO, hF3, hRs1, hRd, opcLui, opcAuipc, opcJal, opcJalr]

private theorem tv0Step_branch (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcBranch)
    (hV : Spec.isValidBranchF3 (instrFunct3 w) = true)
    (hRs1 : Spec.isLegalReg (instrRs1 w) = true) (hRs2 : Spec.isLegalReg (instrRs2 w) = true)
    (cond : Bool)
    (hC : (BranchOp.ofBv (instrFunct3 w)).eval
      (Spec.readRegBio s bio cyc (instrRs1 w)) (Spec.readRegBio s bio cyc (instrRs2 w)) = cond)
    (hEv : cond = true → (s.pc + immB w).getLsbD 0 = false) :
    let pc' := if cond then s.pc + immB w else s.pc + (if ic then 2#32 else 4#32)
    Spec.tv0Step s w true ic rd bio cyc =
      ({ s with qwaitReq := false, pc := pc' }, {}) := by
  unfold Spec.tv0Step
  cases cond
  · simp [hH, hO, hV, hRs1, hRs2, hC, opcLui, opcAuipc, opcJal, opcJalr, opcBranch]
  · have hT' : (s.pc + immB w)[0] = false := by
      rw [← BitVec.getLsbD_eq_getElem]; exact hEv rfl
    simp [hH, hO, hV, hRs1, hRs2, hC, hT', opcLui, opcAuipc, opcJal, opcJalr, opcBranch]

private theorem tv0Step_load (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = Spec.opcLoad)
    (hV : Spec.isValidLoadF3 (instrFunct3 w) = true)
    (hRs1 : Spec.isLegalReg (instrRs1 w) = true) (hRd : Spec.isLegalReg (instrRd w) = true)
    (hAl : Spec.memAligned (Spec.readRegBio s bio cyc (instrRs1 w) + immI w)
      (instrFunct3 w) = true) :
    let addr := Spec.readRegBio s bio cyc (instrRs1 w) + immI w
    let ldVal := Spec.extractLoadData rd (addr.extractLsb' 0 2) (instrFunct3 w)
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w) ldVal with
         pc := s.pc + (if ic then 2#32 else 4#32) },
       { isLoad := true, addr := addr, funct3 := instrFunct3 w }) := by
  unfold Spec.tv0Step
  simp [hH, hO, hV, hRs1, hRd, hAl, opcLui, opcAuipc, opcJal, opcJalr, opcBranch, Spec.opcLoad]

private theorem tv0Step_store (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = Spec.opcStore)
    (hV : Spec.isValidStoreF3 (instrFunct3 w) = true)
    (hRs1 : Spec.isLegalReg (instrRs1 w) = true) (hRs2 : Spec.isLegalReg (instrRs2 w) = true)
    (hAl : Spec.memAligned (Spec.readRegBio s bio cyc (instrRs1 w) + immS w)
      (instrFunct3 w) = true) :
    let addr := Spec.readRegBio s bio cyc (instrRs1 w) + immS w
    let (wd, ws) := Spec.alignStoreData (Spec.readRegBio s bio cyc (instrRs2 w))
                      (addr.extractLsb' 0 2) (instrFunct3 w)
    Spec.tv0Step s w true ic rd bio cyc =
      ({ s with qwaitReq := false, pc := s.pc + (if ic then 2#32 else 4#32) },
       { isStore := true, addr := addr, wdata := wd, wstrb := ws, funct3 := instrFunct3 w }) := by
  unfold Spec.tv0Step
  simp [hH, hO, hV, hRs1, hRs2, hAl, opcLui, opcAuipc, opcJal, opcJalr, opcBranch,
    Spec.opcLoad, Spec.opcStore]

private theorem tv0Step_opImm (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcOpImm)
    (hRs1 : Spec.isLegalReg (instrRs1 w) = true) (hRd : Spec.isLegalReg (instrRd w) = true)
    (hSh : ((instrFunct3 w == 1#3 || instrFunct3 w == 5#3) &&
      !((instrFunct3 w == 1#3 && instrFunct7 w == 0x00#7) ||
        (instrFunct3 w == 5#3 && (instrFunct7 w == 0x00#7 || instrFunct7 w == 0x20#7)))) = false)
    (op : AluOp)
    (hOp : AluOp.ofBv ((if instrFunct3 w == 5#3 && (instrFunct7 w).getLsbD 5 then 1#1 else 0#1) ++
      instrFunct3 w) = op) :
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w)
           (op.eval (Spec.readRegBio s bio cyc (instrRs1 w)) (immI w)) with
         pc := s.pc + (if ic then 2#32 else 4#32) }, {}) := by
  unfold Spec.tv0Step
  dsimp only
  rw [hH, hO, hRs1, hRd, hSh, hOp]
  simp [opcLui, opcAuipc, opcJal, opcJalr, opcBranch, Spec.opcLoad, Spec.opcStore, opcOpImm]

private theorem tv0Step_op (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = opcOp)
    (hRs1 : Spec.isLegalReg (instrRs1 w) = true) (hRs2 : Spec.isLegalReg (instrRs2 w) = true)
    (hRd : Spec.isLegalReg (instrRd w) = true)
    (hF7 : (instrFunct7 w == 0x00#7 ||
      (instrFunct7 w == 0x20#7 && (instrFunct3 w == 0#3 || instrFunct3 w == 5#3))) = true)
    (op : AluOp)
    (hOp : AluOp.ofBv ((if (instrFunct7 w).getLsbD 5 then 1#1 else 0#1) ++ instrFunct3 w) = op) :
    Spec.tv0Step s w true ic rd bio cyc =
      ({ Spec.writeRegBio { s with qwaitReq := false } (instrRd w)
           (op.eval (Spec.readRegBio s bio cyc (instrRs1 w))
             (Spec.readRegBio s bio cyc (instrRs2 w))) with
         pc := s.pc + (if ic then 2#32 else 4#32) }, {}) := by
  unfold Spec.tv0Step
  dsimp only
  rw [hH, hO, hRs1, hRs2, hRd, hF7, hOp]
  simp [opcLui, opcAuipc, opcJal, opcJalr, opcBranch,
    Spec.opcLoad, Spec.opcStore, opcOpImm, opcOp]

private theorem tv0Step_fence (s : Tv0ArchState) (w : BitVec 32) (ic : Bool) (rd : BitVec 32)
    (bio : BitVec 8) (cyc : BitVec 32) (hH : s.halted = false) (hO : instrOpcode w = Spec.opcMiscM)
    (hF3 : instrFunct3 w = 0#3) :
    Spec.tv0Step s w true ic rd bio cyc =
      ({ s with qwaitReq := false, pc := s.pc + (if ic then 2#32 else 4#32) }, {}) := by
  unfold Spec.tv0Step
  simp [hH, hO, hF3, opcLui, opcAuipc, opcJal, opcJalr, opcBranch,
    Spec.opcLoad, Spec.opcStore, opcOpImm, opcOp, Spec.opcMiscM]

private theorem memAligned_of_isAligned_W16 (addr : BitVec 32)
    (h : Kraken.RISCV.isAligned .W16 addr = true) :
    ((addr.extractLsb' 0 2).extractLsb' 0 1 == 0#1) = true := by
  have hb0 : addr[0] = false := by simpa [Kraken.RISCV.isAligned] using h
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0; simp [hb0]

private theorem step_lui_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opLui)
    (hRv32e : isTv0Rv32eInstr ⟨.LUI (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
      (.int64 (Kraken.RISCV.rvImmU word))⟩)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.LUI (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
        (.int64 (Kraken.RISCV.rvImmU word))⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  have hrd16 : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.Effects.All] at hExec
  rw [rvImmU_shl12, BitVec.signExtend_eq, execDecoded_nextPc_eq s kst hRel isComp,
    rvRd_eq] at hExec
  dsimp only
  rw [tv0Step_lui s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp (isLegalReg_of_lt16 _ hrd16)]
  exact ⟨_, archRel_writeRegBio hRel _ hrd16 (immU word) _ (pcNextSeq_even s hRel.2.1 _)
    kst.data.dmem, rfl, hExec⟩

private theorem step_auipc_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opAuipc)
    (hRv32e : isTv0Rv32eInstr ⟨.AUIPC (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
      (.int64 (Kraken.RISCV.rvImmU word))⟩)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.AUIPC (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
        (.int64 (Kraken.RISCV.rvImmU word))⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  have hrd16 : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.Effects.All] at hExec
  rw [rvImmU_shl12, BitVec.signExtend_eq, execDecoded_nextPc_eq s kst hRel isComp,
    hRel.2.2.1, int64_zext32_setWidth32, rvRd_eq] at hExec
  dsimp only
  rw [tv0Step_auipc s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp (isLegalReg_of_lt16 _ hrd16)]
  exact ⟨_, archRel_writeRegBio hRel _ hrd16 (s.pc + immU word) _ (pcNextSeq_even s hRel.2.1 _)
    kst.data.dmem, rfl, hExec⟩

private theorem step_jal_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opJal)
    (hRv32e : isTv0Rv32eInstr ⟨.JAL (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
      (.int64 (Kraken.RISCV.rvImmJ word))⟩)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.JAL (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
        (.int64 (Kraken.RISCV.rvImmJ word))⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  have hrd16 : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
  rw [rv32icCfg_ialign] at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.Effects.All] at hExec
  rw [execDecoded_nextPc_eq s kst hRel isComp, int64_zext32_setWidth32, rvRd_eq] at hExec
  have hTgt32 : (kst.pc + Kraken.RISCV.rvImmJ word).toBitVec.setWidth 32 =
      s.pc + immJ word := by
    rw [int64_add_setWidth32, hRel.2.2.1, int64_zext32_setWidth32, rvImmJ_setWidth32]
  rw [hTgt32] at hExec
  by_cases hal : (s.pc + immJ word).toNat % 2 = 0
  · simp only [hal, ↓reduceIte, Kraken.Effects.All] at hExec
    have hTgtEven : (s.pc + immJ word).getLsbD 0 = false :=
      (bv32_getLsbD0_iff_mod2 _).mpr hal
    dsimp only
    rw [tv0Step_jal s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp
      (isLegalReg_of_lt16 _ hrd16) hTgtEven]
    exact ⟨_, archRel_writeRegBio hRel _ hrd16 _ _ hTgtEven kst.data.dmem, rfl, hExec⟩
  · simp only [hal, ↓reduceIte, Kraken.Effects.All] at hExec

private theorem step_jalr_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opJalr)
    (hF3 : Kraken.RISCV.rvFunct3 word = 0#3)
    (hRv32e : isTv0Rv32eInstr ⟨.JALR (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
      (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word))
      (.int64 (Kraken.RISCV.rvImmI word))⟩)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.JALR (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
        (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word))
        (.int64 (Kraken.RISCV.rvImmI word))⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
  have hrd16 : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
  have hrs16 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
  rw [rv32icCfg_ialign] at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.Effects.All] at hExec
  rw [execDecoded_nextPc_eq s kst hRel isComp, int64_zext32_setWidth32, rvImmI_setWidth32,
    rvRd_eq, rvRs1_eq, ← readRegBio_eq_kraken hRel bioIn cyc (instrRs1 word) hrs16] at hExec
  have hMask : (~~~1#32 : BitVec 32) = 0xFFFFFFFE#32 := by decide
  rw [hMask] at hExec
  let tgt32 : BitVec 32 :=
    (Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word) &&& 0xFFFFFFFE#32
  have hTgtEven : tgt32.getLsbD 0 = false := bv32_and_not1_even _
  have hTgtMod : tgt32.toNat % 2 = 0 := (bv32_getLsbD0_iff_mod2 tgt32).mp hTgtEven
  rw [int64_zext32_setWidth32] at hExec
  simp only [tgt32] at hTgtMod
  simp only [hTgtMod, ↓reduceIte, Kraken.Effects.All] at hExec
  dsimp only
  rw [tv0Step_jalr s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp hF3
    (isLegalReg_of_lt16 _ hrs16) (isLegalReg_of_lt16 _ hrd16)]
  exact ⟨_, archRel_writeRegBio hRel _ hrd16 _ _ hTgtEven kst.data.dmem, rfl, hExec⟩

private theorem step_branch_close
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opBranch)
    (f3 : BitVec 3) (cond : Bool) (hf3 : instrFunct3 word = f3)
    (hValid : Spec.isValidBranchF3 f3 = true)
    (hCond : (BranchOp.ofBv f3).eval (Spec.readRegBio s bioIn cyc (instrRs1 word))
      (Spec.readRegBio s bioIn cyc (instrRs2 word)) = cond)
    (hrs1 : (instrRs1 word).toNat < 16) (hrs2 : (instrRs2 word).toNat < 16)
    (hBr : (if cond then
        let tgtWord := (kst.pc + Kraken.RISCV.rvImmB word).toBitVec.setWidth 32
        if tgtWord.toNat % 2 = 0 then
          Kraken.Effects.done ⟨kst.data, Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
        else .gp_unaligned tgtWord 2
      else
        .done ⟨kst.data,
          Int64.ofBitVec ((s.pc + (if isComp == 1#1 then 2#32 else 4#32)).zeroExtend 64)⟩
      ).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hBr
    rw [tv0Step_branch s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp (hf3 ▸ hValid)
      (isLegalReg_of_lt16 _ hrs1) (isLegalReg_of_lt16 _ hrs2) false (hf3 ▸ hCond)
      (fun h => by cases h)]
    exact ⟨_, archRel_updPc hRel _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem, rfl, hBr⟩
  | true =>
    simp only [↓reduceIte] at hBr
    have hTgt32 : (kst.pc + Kraken.RISCV.rvImmB word).toBitVec.setWidth 32 =
        s.pc + immB word := by
      rw [int64_add_setWidth32, hRel.2.2.1, int64_zext32_setWidth32, rvImmB_setWidth32]
    rw [hTgt32] at hBr
    by_cases hal : (s.pc + immB word).toNat % 2 = 0
    · simp only [hal, ↓reduceIte, Kraken.Effects.All] at hBr
      have hTgtEven : (s.pc + immB word).getLsbD 0 = false :=
        (bv32_getLsbD0_iff_mod2 _).mpr hal
      rw [tv0Step_branch s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp (hf3 ▸ hValid)
        (isLegalReg_of_lt16 _ hrs1) (isLegalReg_of_lt16 _ hrs2) true (hf3 ▸ hCond)
        (fun _ => hTgtEven)]
      exact ⟨_, archRel_updPc hRel _ hTgtEven kst.data.dmem, rfl, hBr⟩
    · simp only [hal, ↓reduceIte, Kraken.Effects.All] at hBr

private theorem step_branch_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {ins : Kraken.RISCV.Instr} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opBranch)
    (hDec : Kraken.RISCV.decodeBranch word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ins .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  unfold Kraken.RISCV.decodeBranch at hDec
  dsimp only at hDec
  rw [rvFunct3_eq] at hDec
  rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have h1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have h2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
    rw [rv32icCfg_ialign] at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvRs1_eq, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h1,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h2] at hExec
    exact step_branch_close hRel hOp 0#3 _ hf3 rfl rfl h1 h2 hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have h1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have h2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
    rw [rv32icCfg_ialign] at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvRs1_eq, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h1,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h2] at hExec
    exact step_branch_close hRel hOp 1#3 _ hf3 rfl rfl h1 h2 hExec
  · simp [hf3] at hDec
  · simp [hf3] at hDec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have h1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have h2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
    rw [rv32icCfg_ialign] at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvRs1_eq, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h1,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h2] at hExec
    exact step_branch_close hRel hOp 4#3 _ hf3 rfl rfl h1 h2 hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have h1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have h2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
    rw [rv32icCfg_ialign] at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvRs1_eq, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h1, ← readRegBio_eq_kraken hRel bioIn cyc _ h2,
      bv32_not_slt_eq_sle] at hExec
    exact step_branch_close hRel hOp 5#3 _ hf3 rfl rfl h1 h2 hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have h1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have h2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
    rw [rv32icCfg_ialign] at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvRs1_eq, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h1,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h2] at hExec
    exact step_branch_close hRel hOp 6#3 _ hf3 rfl rfl h1 h2 hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have h1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have h2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.ConstExpr.evalBranchTarget at hExec
    rw [rv32icCfg_ialign] at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvRs1_eq, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ h1, ← readRegBio_eq_kraken hRel bioIn cyc _ h2,
      bv32_not_ult_eq_ule] at hExec
    exact step_branch_close hRel hOp 7#3 _ hf3 rfl rfl h1 h2 hExec

private theorem step_load_byte
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {bioIn : BitVec 8} {cyc : BitVec 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opLoad)
    (isU : Bool) (hf3 : instrFunct3 word = match isU with | false => 0#3 | true => 4#3)
    (hrd : (instrRd word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨match isU with
       | false =>
         .LB (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
           { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
             offset := .int64 (Kraken.RISCV.rvImmI word) }
       | true =>
         .LBU (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
           { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
             offset := .int64 (Kraken.RISCV.rvImmI word) }⟩ .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := Spec.tv0Step s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  have hAddrEq :
      kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32 =
      Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word := by
    rw [rvImmI_setWidth32, rvRs1_eq, readRegBio_eq_kraken hRel bioIn cyc _ hrs1]
  cases isU <;> dsimp only at hf3 hExec ⊢
  · unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.load Kraken.RISCV.MachineData.setReg
      Kraken.RISCV.MemExpr.eval Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.RISCV.isAligned,
      Kraken.Effects.All] at hExec
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_read_access] at hExec
    cases hL : Mem.loadInt kst.data.dmem
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) 1 with
    | none => simp only [hL, Kraken.Effects.All] at hExec
    | some iv =>
      simp only [hL, Kraken.Effects.All] at hExec
      rw [hAddrEq] at hL
      rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq,
        ← (extractLoadData_byte_eq_loadInt kst.data.dmem _ iv hL).1] at hExec
      rw [tv0Step_load s word (isComp == 1#1) _ bioIn cyc hRel.1 hOp
        (by simp [Spec.isValidLoadF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
        (isLegalReg_of_lt16 _ hrd) (by simp [Spec.memAligned, hf3])]
      dsimp only; rw [hf3]
      exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
        rfl, hExec⟩
  · unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.load Kraken.RISCV.MachineData.setReg
      Kraken.RISCV.MemExpr.eval Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.RISCV.isAligned,
      Kraken.Effects.All] at hExec
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_read_access] at hExec
    cases hL : Mem.loadInt kst.data.dmem
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) 1 with
    | none => simp only [hL, Kraken.Effects.All] at hExec
    | some iv =>
      simp only [hL, Kraken.Effects.All] at hExec
      rw [hAddrEq] at hL
      rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq,
        ← (extractLoadData_byte_eq_loadInt kst.data.dmem _ iv hL).2] at hExec
      rw [tv0Step_load s word (isComp == 1#1) _ bioIn cyc hRel.1 hOp
        (by simp [Spec.isValidLoadF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
        (isLegalReg_of_lt16 _ hrd) (by simp [Spec.memAligned, hf3])]
      dsimp only; rw [hf3]
      exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
        rfl, hExec⟩

private theorem step_load_half
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {bioIn : BitVec 8} {cyc : BitVec 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opLoad)
    (isU : Bool) (hf3 : instrFunct3 word = match isU with | false => 1#3 | true => 5#3)
    (hrd : (instrRd word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨match isU with
       | false =>
         .LH (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
           { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
             offset := .int64 (Kraken.RISCV.rvImmI word) }
       | true =>
         .LHU (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
           { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
             offset := .int64 (Kraken.RISCV.rvImmI word) }⟩ .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := Spec.tv0Step s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  have hAddrEq :
      kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32 =
      Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word := by
    rw [rvImmI_setWidth32, rvRs1_eq, readRegBio_eq_kraken hRel bioIn cyc _ hrs1]
  cases isU <;> dsimp only at hf3 hExec ⊢
  · unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.load Kraken.RISCV.MachineData.setReg
      Kraken.RISCV.MemExpr.eval Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.Effects.All] at hExec
    cases hAl : Kraken.RISCV.isAligned .W16
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) with
    | false => simp only [hAl, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hExec
    | true =>
      simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All_require_read_access] at hExec
      cases hL : Mem.loadInt kst.data.dmem
          (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
            (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) 2 with
      | none => simp only [hL, Kraken.Effects.All] at hExec
      | some iv =>
        simp only [hL, Kraken.Effects.All] at hExec
        rw [hAddrEq] at hAl hL
        rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq,
          ← (extractLoadData_half_eq_loadInt kst.data.dmem _ iv hAl hL).1] at hExec
        rw [tv0Step_load s word (isComp == 1#1) _ bioIn cyc hRel.1 hOp
          (by simp [Spec.isValidLoadF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
          (isLegalReg_of_lt16 _ hrd)
          (by simp only [Spec.memAligned, hf3]; exact memAligned_of_isAligned_W16 _ hAl)]
        dsimp only; rw [hf3]
        exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
          rfl, hExec⟩
  · unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.load Kraken.RISCV.MachineData.setReg
      Kraken.RISCV.MemExpr.eval Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.Effects.All] at hExec
    cases hAl : Kraken.RISCV.isAligned .W16
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) with
    | false => simp only [hAl, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hExec
    | true =>
      simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All_require_read_access] at hExec
      cases hL : Mem.loadInt kst.data.dmem
          (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
            (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) 2 with
      | none => simp only [hL, Kraken.Effects.All] at hExec
      | some iv =>
        simp only [hL, Kraken.Effects.All] at hExec
        rw [hAddrEq] at hAl hL
        rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq,
          ← (extractLoadData_half_eq_loadInt kst.data.dmem _ iv hAl hL).2] at hExec
        rw [tv0Step_load s word (isComp == 1#1) _ bioIn cyc hRel.1 hOp
          (by simp [Spec.isValidLoadF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
          (isLegalReg_of_lt16 _ hrd)
          (by simp only [Spec.memAligned, hf3]; exact memAligned_of_isAligned_W16 _ hAl)]
        dsimp only; rw [hf3]
        exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
          rfl, hExec⟩

private theorem step_load_word
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {bioIn : BitVec 8} {cyc : BitVec 32}
    {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opLoad)
    (hf3 : instrFunct3 word = 2#3)
    (hrd : (instrRd word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.LW (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRd word))
        { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
          offset := .int64 (Kraken.RISCV.rvImmI word) }⟩ .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := Spec.tv0Step s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  have hAddrEq :
      kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32 =
      Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word := by
    rw [rvImmI_setWidth32, rvRs1_eq, readRegBio_eq_kraken hRel bioIn cyc _ hrs1]
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.load Kraken.RISCV.MachineData.setReg
    Kraken.RISCV.MemExpr.eval Kraken.RISCV.ConstExpr.interp! at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.Effects.All] at hExec
  cases hAl : Kraken.RISCV.isAligned .W32
      (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) with
  | false => simp only [hAl, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hExec
  | true =>
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_read_access] at hExec
    cases hL : Mem.loadInt kst.data.dmem
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmI word).toBitVec.setWidth 32) 4 with
    | none => simp only [hL, Kraken.Effects.All] at hExec
    | some iv =>
      simp only [hL, Kraken.Effects.All] at hExec
      rw [hAddrEq] at hAl hL
      rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq,
        ← extractLoadData_word_eq_loadInt kst.data.dmem _ iv hAl hL] at hExec
      have hMa : Spec.memAligned (Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word)
          (instrFunct3 word) = true := by simp only [Spec.memAligned, hf3]; exact hAl
      rw [tv0Step_load s word (isComp == 1#1) _ bioIn cyc hRel.1 hOp
        (by simp [Spec.isValidLoadF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
        (isLegalReg_of_lt16 _ hrd) hMa]
      dsimp only; rw [hf3]
      exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
        rfl, hExec⟩

private theorem step_load_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {ins : Kraken.RISCV.Instr}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opLoad)
    (hDec : Kraken.RISCV.decodeLoad .RV32 word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := Spec.tv0Step s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  unfold Kraken.RISCV.decodeLoad at hDec
  dsimp only at hDec
  rw [rvFunct3_eq] at hDec
  rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_load_byte hRel hOp false hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_load_half hRel hOp false hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_load_word hRel hOp hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_load_byte hRel hOp true hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_load_half hRel hOp true hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec
  · simp [hf3] at hDec

private theorem step_store_sb
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opStore)
    (hf3 : instrFunct3 word = 0#3)
    (hrs2 : (instrRs2 word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.SB (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs2 word))
        { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
          offset := .int64 (Kraken.RISCV.rvImmS word) }⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  have hAddrEq :
      kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32 =
      Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word := by
    rw [rvImmS_setWidth32, rvRs1_eq, readRegBio_eq_kraken hRel bioIn cyc _ hrs1]
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.store Kraken.RISCV.MemExpr.eval
    Kraken.RISCV.ConstExpr.interp! at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.RISCV.isAligned,
    Kraken.Effects.All] at hExec
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Kraken.Effects.All_require_write_access] at hExec
  cases hL : Mem.loadInt kst.data.dmem
      (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32) 1 with
  | none => simp only [hL, Kraken.Effects.All] at hExec
  | some _ =>
    simp only [hL, Kraken.Effects.All] at hExec
    rw [hAddrEq, execDecoded_nextPc_eq s kst hRel isComp, rvRs2_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2] at hExec
    have hMa : Spec.memAligned (Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word)
        (instrFunct3 word) = true := by simp [Spec.memAligned, hf3]
    rw [tv0Step_store s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp
      (by simp [Spec.isValidStoreF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
      (isLegalReg_of_lt16 _ hrs2) hMa]
    dsimp only; rw [hf3]
    exact ⟨_, archRel_updPc hRel _ (pcNextSeq_even s hRel.2.1 _) _,
      (applyTv0MemOp_sb_eq_storeInt kst.data.dmem _ _).symm, hExec⟩

private theorem step_store_sh
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opStore)
    (hf3 : instrFunct3 word = 1#3)
    (hrs2 : (instrRs2 word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.SH (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs2 word))
        { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
          offset := .int64 (Kraken.RISCV.rvImmS word) }⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  have hAddrEq :
      kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32 =
      Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word := by
    rw [rvImmS_setWidth32, rvRs1_eq, readRegBio_eq_kraken hRel bioIn cyc _ hrs1]
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.store Kraken.RISCV.MemExpr.eval
    Kraken.RISCV.ConstExpr.interp! at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.Effects.All] at hExec
  cases hAl : Kraken.RISCV.isAligned .W16
      (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32) with
  | false => simp only [hAl, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hExec
  | true =>
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_write_access] at hExec
    cases hL : Mem.loadInt kst.data.dmem
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32) 2 with
    | none => simp only [hL, Kraken.Effects.All] at hExec
    | some _ =>
      simp only [hL, Kraken.Effects.All] at hExec
      rw [hAddrEq] at hAl
      rw [hAddrEq, execDecoded_nextPc_eq s kst hRel isComp, rvRs2_eq,
        ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2] at hExec
      have hMa : Spec.memAligned (Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word)
          (instrFunct3 word) = true := by
        simp only [Spec.memAligned, hf3]; exact memAligned_of_isAligned_W16 _ hAl
      rw [tv0Step_store s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp
        (by simp [Spec.isValidStoreF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
        (isLegalReg_of_lt16 _ hrs2) hMa]
      dsimp only; rw [hf3]
      exact ⟨_, archRel_updPc hRel _ (pcNextSeq_even s hRel.2.1 _) _,
        (applyTv0MemOp_sh_eq_storeInt kst.data.dmem _ _ hAl).symm, hExec⟩

private theorem step_store_sw
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opStore)
    (hf3 : instrFunct3 word = 2#3)
    (hrs2 : (instrRs2 word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ⟨.SW (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs2 word))
        { base := Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word),
          offset := .int64 (Kraken.RISCV.rvImmS word) }⟩ .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  have hAddrEq :
      kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32 =
      Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word := by
    rw [rvImmS_setWidth32, rvRs1_eq, readRegBio_eq_kraken hRel bioIn cyc _ hrs1]
  unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
    Kraken.RISCV.MachineData.store Kraken.RISCV.MemExpr.eval
    Kraken.RISCV.ConstExpr.interp! at hExec
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
    Kraken.RISCV.MemWidth.bits, Kraken.RISCV.MemWidth.bytes, Kraken.Effects.All] at hExec
  cases hAl : Kraken.RISCV.isAligned .W32
      (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
        (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32) with
  | false => simp only [hAl, Bool.not_false, ↓reduceIte, Kraken.Effects.All] at hExec
  | true =>
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_write_access] at hExec
    cases hL : Mem.loadInt kst.data.dmem
        (kst.data.regs.get (Kraken.RISCV.Reg.ofBitVec5 (Kraken.RISCV.rvRs1 word)) +
          (Kraken.RISCV.rvImmS word).toBitVec.setWidth 32) 4 with
    | none => simp only [hL, Kraken.Effects.All] at hExec
    | some _ =>
      simp only [hL, Kraken.Effects.All] at hExec
      rw [hAddrEq] at hAl
      rw [hAddrEq, execDecoded_nextPc_eq s kst hRel isComp, rvRs2_eq,
        ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2, BitVec.setWidth_eq] at hExec
      have hMa : Spec.memAligned (Spec.readRegBio s bioIn cyc (instrRs1 word) + immS word)
          (instrFunct3 word) = true := by simp only [Spec.memAligned, hf3]; exact hAl
      rw [tv0Step_store s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp
        (by simp [Spec.isValidStoreF3, hf3]) (isLegalReg_of_lt16 _ hrs1)
        (isLegalReg_of_lt16 _ hrs2) hMa]
      dsimp only; rw [hf3]
      exact ⟨_, archRel_updPc hRel _ (pcNextSeq_even s hRel.2.1 _) _,
        (applyTv0MemOp_sw_eq_storeInt kst.data.dmem _ _ hAl).symm, hExec⟩

private theorem step_store_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {ins : Kraken.RISCV.Instr} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opStore)
    (hDec : Kraken.RISCV.decodeStore .RV32 word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ins .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  unfold Kraken.RISCV.decodeStore at hDec
  dsimp only at hDec
  rw [rvFunct3_eq] at hDec
  rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_store_sb hRel hOp hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_store_sh hRel hOp hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    exact step_store_sw hRel hOp hf3
      ((isRv32eReg_iff_lt16 _).mp hRv32e.1) ((isRv32eReg_iff_lt16 _).mp hRv32e.2) hExec
  · simp [hf3] at hDec
  · simp [hf3] at hDec
  · simp [hf3] at hDec
  · simp [hf3] at hDec
  · simp [hf3] at hDec

private theorem step_opImm_close
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opImm)
    (hrd : (instrRd word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hSh : ((instrFunct3 word == 1#3 || instrFunct3 word == 5#3) &&
      !((instrFunct3 word == 1#3 && instrFunct7 word == 0x00#7) ||
        (instrFunct3 word == 5#3 &&
          (instrFunct7 word == 0x00#7 || instrFunct7 word == 0x20#7)))) = false)
    (op : AluOp)
    (hAlu : AluOp.ofBv ((if instrFunct3 word == 5#3 && (instrFunct7 word).getLsbD 5
      then 1#1 else 0#1) ++ instrFunct3 word) = op)
    (hPost : post ⟨{ kst.data with
      regs := kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 (instrRd word))
        (op.eval (Spec.readRegBio s bioIn cyc (instrRs1 word)) (immI word)) },
      Int64.ofBitVec ((s.pc + (if isComp == 1#1 then 2#32 else 4#32)).zeroExtend 64)⟩) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  rw [tv0Step_opImm s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp
    (isLegalReg_of_lt16 _ hrs1) (isLegalReg_of_lt16 _ hrd) hSh op hAlu]
  exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
    rfl, hPost⟩

private theorem step_opImm_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {ins : Kraken.RISCV.Instr} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opImm)
    (hDec : Kraken.RISCV.decodeOpImm .RV32 word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ins .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  unfold Kraken.RISCV.decodeOpImm at hDec
  dsimp only at hDec
  rw [rvFunct3_eq, rvFunct7_eq] at hDec
  rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
  · -- ADDI
    simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvImmI_setWidth32, rvRd_eq, rvRs1_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1] at hExec
    exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3]; rfl) .add
      (by simp [hf3, AluOp.ofBv]) hExec
  · -- SLLI
    simp [hf3] at hDec
    by_cases hf7 : instrFunct7 word = 0#7
    · simp [hf7] at hDec; subst hDec
      simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
      have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
      have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
        Kraken.Effects.All] at hExec
      have hLt : decide (word.toNat >>> 20 % 32 < 32) = true :=
        decide_eq_true (Nat.mod_lt _ (by decide))
      rw [hLt] at hExec
      dsimp only [Kraken.Effects.All] at hExec
      have hSh : word.toNat >>> 20 % 32 = (word.extractLsb' 20 5).toNat := rfl
      rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq,
        ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1, hSh, ← shamt_immI_eq word] at hExec
      exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3, hf7]; rfl) .sll
        (by simp [hf3, AluOp.ofBv]) hExec
    · simp [hf7] at hDec
  · -- SLTI
    simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvImmI_setWidth32, rvRd_eq, rvRs1_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1] at hExec
    exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3]; rfl) .slt
      (by simp [hf3, AluOp.ofBv]) hExec
  · -- SLTIU
    simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvImmI_setWidth32, rvRd_eq, rvRs1_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1] at hExec
    exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3]; rfl) .sltu
      (by simp [hf3, AluOp.ofBv]) hExec
  · -- XORI
    simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvImmI_setWidth32, rvRd_eq, rvRs1_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1] at hExec
    exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3]; rfl) .xor
      (by simp [hf3, AluOp.ofBv]) hExec
  · -- SRLI / SRAI
    simp [hf3] at hDec
    by_cases hf70 : instrFunct7 word = 0#7
    · simp [hf70] at hDec; subst hDec
      simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
      have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
      have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
        Kraken.Effects.All] at hExec
      have hLt : decide (word.toNat >>> 20 % 32 < 32) = true :=
        decide_eq_true (Nat.mod_lt _ (by decide))
      rw [hLt] at hExec
      dsimp only [Kraken.Effects.All] at hExec
      have hSh : word.toNat >>> 20 % 32 = (word.extractLsb' 20 5).toNat := rfl
      rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq,
        ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1, hSh, ← shamt_immI_eq word] at hExec
      exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3, hf70]; rfl) .srl
        (by rw [hf3, hf70]; rfl) hExec
    · simp [hf70] at hDec
      by_cases hf720 : instrFunct7 word = 0x20#7
      · simp [hf720] at hDec; subst hDec
        simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
        have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
        have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
          Kraken.Effects.All] at hExec
        have hLt : decide (word.toNat >>> 20 % 32 < 32) = true :=
          decide_eq_true (Nat.mod_lt _ (by decide))
        rw [hLt] at hExec
        dsimp only [Kraken.Effects.All] at hExec
        have hSh : word.toNat >>> 20 % 32 = (word.extractLsb' 20 5).toNat := rfl
        rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1, hSh, ← shamt_immI_eq word] at hExec
        exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3, hf720]; rfl) .sra
          (by rw [hf3, hf720]; rfl) hExec
      · simp [hf720] at hDec
  · -- ORI
    simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvImmI_setWidth32, rvRd_eq, rvRs1_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1] at hExec
    exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3]; rfl) .or
      (by simp [hf3, AluOp.ofBv]) hExec
  · -- ANDI
    simp [hf3] at hDec; subst hDec
    simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
    have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1
    have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
      Kraken.RISCV.MachineData.setReg Kraken.RISCV.ConstExpr.interp! at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp, rvImmI_setWidth32, rvRd_eq, rvRs1_eq,
      ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1] at hExec
    exact step_opImm_close hRel hOp hrd hrs1 (by rw [hf3]; rfl) .and
      (by simp [hf3, AluOp.ofBv]) hExec

private theorem step_op_close
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg)
    (hrd : (instrRd word).toNat < 16) (hrs1 : (instrRs1 word).toNat < 16)
    (hrs2 : (instrRs2 word).toNat < 16)
    (hF7 : (instrFunct7 word == 0x00#7 ||
      (instrFunct7 word == 0x20#7 &&
        (instrFunct3 word == 0#3 || instrFunct3 word == 5#3))) = true)
    (op : AluOp)
    (hAlu : AluOp.ofBv ((if (instrFunct7 word).getLsbD 5 then 1#1 else 0#1) ++
      instrFunct3 word) = op)
    (hPost : post ⟨{ kst.data with
      regs := kst.data.regs.set (Kraken.RISCV.Reg.ofBitVec5 (instrRd word))
        (op.eval (Spec.readRegBio s bioIn cyc (instrRs1 word))
          (Spec.readRegBio s bioIn cyc (instrRs2 word))) },
      Int64.ofBitVec ((s.pc + (if isComp == 1#1 then 2#32 else 4#32)).zeroExtend 64)⟩) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  rw [tv0Step_op s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp
    (isLegalReg_of_lt16 _ hrs1) (isLegalReg_of_lt16 _ hrs2) (isLegalReg_of_lt16 _ hrd) hF7 op hAlu]
  exact ⟨_, archRel_writeRegBio hRel _ hrd _ _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem,
    rfl, hPost⟩

private theorem step_op_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {ins : Kraken.RISCV.Instr} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opReg)
    (hDec : Kraken.RISCV.decodeOpReg word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ins .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  unfold Kraken.RISCV.decodeOpReg at hDec
  dsimp only at hDec
  rw [rvFunct3_eq, rvFunct7_eq] at hDec
  cases hf70 : (instrFunct7 word == 0#7)
  · cases hf720 : (instrFunct7 word == 0b0100000#7)
    · cases hf71 : (instrFunct7 word == 1#7)
      · simp [hf70, hf720, hf71] at hDec
      · simp [hf70, hf720, hf71] at hDec
        rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;>
        · simp [hf3] at hDec; subst hDec; simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e
    · -- SUB / SRA (`f7 = 0x20#7`)
      have hf7' : instrFunct7 word = 0x20#7 := beq_iff_eq.mp hf720
      simp [hf70, hf720] at hDec
      rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3
      · simp [hf3] at hDec; subst hDec
        simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
        have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1.1
        have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1.2
        have hrs2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
          Kraken.Effects.All] at hExec
        rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq, rvRs2_eq,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2] at hExec
        exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf3, hf7']; rfl) .sub
          (by rw [hf3, hf7']; rfl) hExec
      · simp [hf3] at hDec
      · simp [hf3] at hDec
      · simp [hf3] at hDec
      · simp [hf3] at hDec
      · simp [hf3] at hDec; subst hDec
        simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
        have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1.1
        have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1.2
        have hrs2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
        unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
          Kraken.RISCV.MachineData.setReg at hExec
        dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
          Kraken.Effects.All] at hExec
        rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq, rvRs2_eq,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1,
          ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2, ← bv32_and31_toNat] at hExec
        exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf3, hf7']; rfl) .sra
          (by rw [hf3, hf7']; rfl) hExec
      · simp [hf3] at hDec
      · simp [hf3] at hDec
  · -- Base R-type (`f7 = 0#7`): ADD, SLL, SLT, SLTU, XOR, SRL, OR, AND
    have hf7' : instrFunct7 word = 0#7 := beq_iff_eq.mp hf70
    simp [hf70] at hDec
    rcases bv3_cases (instrFunct3 word) with hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 | hf3 <;> (
      simp [hf3] at hDec; subst hDec
      simp only [isTv0Rv32eInstr, isTv0Rv32eInstrBool, Bool.and_eq_true] at hRv32e
      have hrd : (instrRd word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1.1
      have hrs1 : (instrRs1 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.1.2
      have hrs2 : (instrRs2 word).toNat < 16 := (isRv32eReg_iff_lt16 _).mp hRv32e.2
      unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp
        Kraken.RISCV.MachineData.setReg at hExec
      dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
        Kraken.Effects.All] at hExec
      rw [execDecoded_nextPc_eq s kst hRel isComp, rvRd_eq, rvRs1_eq, rvRs2_eq,
        ← readRegBio_eq_kraken hRel bioIn cyc _ hrs1,
        ← readRegBio_eq_kraken hRel bioIn cyc _ hrs2] at hExec)
    · exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .add
        (by rw [hf3, hf7']; rfl) hExec
    · rw [← bv32_and31_toNat] at hExec
      exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .sll
        (by rw [hf3, hf7']; rfl) hExec
    · exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .slt
        (by rw [hf3, hf7']; rfl) hExec
    · exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .sltu
        (by rw [hf3, hf7']; rfl) hExec
    · exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .xor
        (by rw [hf3, hf7']; rfl) hExec
    · rw [← bv32_and31_toNat] at hExec
      exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .srl
        (by rw [hf3, hf7']; rfl) hExec
    · exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .or
        (by rw [hf3, hf7']; rfl) hExec
    · exact step_op_close hRel hOp hrd hrs1 hrs2 (by rw [hf7']; rfl) .and
        (by rw [hf3, hf7']; rfl) hExec

private theorem step_fence_refines
    {s : Tv0ArchState} {kst : Kraken.RISCV.MachineState 32}
    {word : BitVec 32} {isComp : BitVec 1} {ins : Kraken.RISCV.Instr} {rdata : BitVec 32}
    {bioIn : BitVec 8} {cyc : BitVec 32} {post : Kraken.RISCV.MachineState 32 → Prop}
    (hRel : archRel s kst) (hOp : Kraken.RISCV.rvOpcode word = Kraken.RISCV.opMiscMem)
    (hDec : Kraken.RISCV.decodeMiscMem word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst (if isComp == 1#1 then 2 else 4)
      ins .done).All post) :
    let res := Spec.tv0Step s word true (isComp == 1#1) rdata bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  dsimp only
  unfold Kraken.RISCV.decodeMiscMem at hDec
  by_cases hf3 : Kraken.RISCV.rvFunct3 word = 0#3
  · simp [hf3] at hDec; subst hDec
    have hf3' : instrFunct3 word = 0#3 := by rwa [rvFunct3_eq] at hf3
    unfold Kraken.RISCV.execDecoded Kraken.RISCV.Instr.interp Kraken.RISCV.Operation.interp at hExec
    dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All] at hExec
    rw [execDecoded_nextPc_eq s kst hRel isComp] at hExec
    rw [tv0Step_fence s word (isComp == 1#1) rdata bioIn cyc hRel.1 hOp hf3']
    exact ⟨_, archRel_updPc hRel _ (pcNextSeq_even s hRel.2.1 _) kst.data.dmem, rfl, hExec⟩
  · by_cases hf31 : Kraken.RISCV.rvFunct3 word = 1#3
    · simp [hf31] at hDec; subst hDec
      simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e
    · simp [hf3, hf31] at hDec
      rcases hDec with ⟨_, rfl⟩
      simp [isTv0Rv32eInstr, isTv0Rv32eInstrBool] at hRv32e

/-! ## 5. Master All-Cases `execDecoded`, `byteStep1`, & Multi-Step `Eventually` Refinement -/

private noncomputable def optIsTv0 : Option Kraken.RISCV.Instr → Bool
  | some i => isTv0Rv32eInstrBool i
  | none => false

/-- Pure architectural single-step refinement connecting `Spec.tv0Step` directly to
`Kraken.RISCV.execDecoded rv32icCfg` across all 10 RV32E opcode families (`<= std3`). -/
theorem tv0Step_refines_kraken_execDecoded
    (s : Tv0ArchState) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel s kst)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let addr := Spec.readRegBio s bioIn cyc (instrRs1 word) + immI word
    let res := Spec.tv0Step s word true (isComp == 1#1)
                 (memWord32 kst.data.dmem addr (instrFunct3 word)) bioIn cyc
    ∃ kst', archRel res.1 kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem res.2 ∧ post kst' := by
  unfold Kraken.RISCV.decode32 at hDec
  dsimp only at hDec
  by_cases hLui : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLui) = true
  · simp only [hLui, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
    exact step_lui_refines hRel (beq_iff_eq.mp hLui) hRv32e hExec
  rw [ite_eq_right hLui] at hDec
  by_cases hAuipc : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAuipc) = true
  · simp only [hAuipc, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
    exact step_auipc_refines hRel (beq_iff_eq.mp hAuipc) hRv32e hExec
  rw [ite_eq_right hAuipc] at hDec
  by_cases hJal : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJal) = true
  · simp only [hJal, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
    exact step_jal_refines hRel (beq_iff_eq.mp hJal) hRv32e hExec
  rw [ite_eq_right hJal] at hDec
  by_cases hJalr : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opJalr) = true
  · simp only [hJalr, ↓reduceIte] at hDec
    by_cases hf3 : (Kraken.RISCV.rvFunct3 word == 0#3) = true
    · simp only [hf3, ↓reduceIte, Option.some.injEq] at hDec; subst hDec
      exact step_jalr_refines hRel (beq_iff_eq.mp hJalr) (beq_iff_eq.mp hf3) hRv32e hExec
    · simp [hf3] at hDec
  rw [ite_eq_right hJalr] at hDec
  by_cases hBr : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opBranch) = true
  · simp only [hBr, ↓reduceIte] at hDec
    exact step_branch_refines hRel (beq_iff_eq.mp hBr) hDec hRv32e hExec
  rw [ite_eq_right hBr] at hDec
  by_cases hLd : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opLoad) = true
  · simp only [hLd, ↓reduceIte] at hDec
    exact step_load_refines hRel (beq_iff_eq.mp hLd) hDec hRv32e hExec
  rw [ite_eq_right hLd] at hDec
  by_cases hSt : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opStore) = true
  · simp only [hSt, ↓reduceIte] at hDec
    exact step_store_refines hRel (beq_iff_eq.mp hSt) hDec hRv32e hExec
  rw [ite_eq_right hSt] at hDec
  by_cases hImm : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm) = true
  · simp only [hImm, ↓reduceIte] at hDec
    exact step_opImm_refines hRel (beq_iff_eq.mp hImm) hDec hRv32e hExec
  rw [ite_eq_right hImm] at hDec
  by_cases hImm32 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opImm32) = true
  · simp [hImm32, Kraken.RISCV.decodeOpImm32] at hDec
  rw [ite_eq_right hImm32] at hDec
  by_cases hReg : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg) = true
  · simp only [hReg, ↓reduceIte] at hDec
    exact step_op_refines hRel (beq_iff_eq.mp hReg) hDec hRv32e hExec
  rw [ite_eq_right hReg] at hDec
  by_cases hReg32 : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opReg32) = true
  · simp [hReg32, Kraken.RISCV.decodeOpReg32] at hDec
  rw [ite_eq_right hReg32] at hDec
  by_cases hMisc : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opMiscMem) = true
  · simp only [hMisc, ↓reduceIte] at hDec
    exact step_fence_refines hRel (beq_iff_eq.mp hMisc) hDec hRv32e hExec
  rw [ite_eq_right hMisc] at hDec
  by_cases hAmo : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opAmo) = true
  · exfalso
    simp only [hAmo, ↓reduceIte] at hDec
    have hF : optIsTv0 (Kraken.RISCV.decodeAmo word) = false := by
      dsimp only [Kraken.RISCV.decodeAmo]
      simp only [apply_ite optIsTv0, optIsTv0.eq_1, optIsTv0.eq_2, isTv0Rv32eInstrBool, ite_self]
    rw [hDec] at hF
    simp only [optIsTv0] at hF
    exact absurd hRv32e (by simp [isTv0Rv32eInstr, hF])
  rw [ite_eq_right hAmo] at hDec
  by_cases hSys : (Kraken.RISCV.rvOpcode word == Kraken.RISCV.opSystem) = true
  · exfalso
    simp only [hSys, ↓reduceIte] at hDec
    have hF : optIsTv0 (Kraken.RISCV.decodeSystem word) = false := by
      dsimp only [Kraken.RISCV.decodeSystem]
      simp only [apply_ite optIsTv0, optIsTv0.eq_1, optIsTv0.eq_2, isTv0Rv32eInstrBool, ite_self]
    rw [hDec] at hF
    simp only [optIsTv0] at hF
    exact absurd hRv32e (by simp [isTv0Rv32eInstr, hF])
  · simp [hSys] at hDec

/-- **Master All-Cases Single-Step Quartz RTL Core Refinement
(`qTv0Core_refines_kraken_execDecoded`, `<= std3`):**
For EVERY Quartz core state `st`, Kraken state `kst`, instruction word `word`, compression bit
`isComp`, decoded RV32E instruction `ins`, and postcondition `post`, executing our ACTUAL
synthesizable Quartz `qTv0Core.interp` circuit refines `Kraken.RISCV.execDecoded rv32icCfg`. -/
theorem qTv0Core_refines_kraken_execDecoded
    (st : tv0CoreStateTy.interp) (kst : Kraken.RISCV.MachineState 32)
    (word : BitVec 32) (isComp : BitVec 1) (ins : Kraken.RISCV.Instr)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hDec : Kraken.RISCV.decode32 .RV32 word = some ins)
    (hRv32e : isTv0Rv32eInstr ins)
    (hExec : (Kraken.RISCV.execDecoded rv32icCfg kst
                (if isComp == 1#1 then 2 else 4) ins .done).All post) :
    let inp : Tv0CoreIn :=
      { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
      , rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
      , bioIn := bioIn, cycleCnt := cyc }
    let res := qTv0Core.interp (st, inp.toQ)
    ∃ kst',
      archRel (coreStateToArch res.1) kst' ∧
      kst'.data.dmem = applyTv0MemOp kst.data.dmem (coreOutToMemOp (Tv0CoreOut.ofQ res.2)) ∧
      post kst' := by
  have hHalt0 : st.2.2.1 = 0#1 := by
    rcases st with ⟨regs, pcHi, hlt, bioOut, bioDir, bioMask, qwr, qwm, ⟨⟩⟩
    have hF : (hlt == 1#1) = false := hRel.1
    rcases bv1_cases hlt with rfl | rfl
    · rfl
    · simp at hF
  let inp : Tv0CoreIn :=
    { rstN := 1#1, en := 1#1, instr := word, instrValid := 1#1, isComp := isComp
    , rdata := memWord32 kst.data.dmem (coreDataAddr st bioIn cyc word) (instrFunct3 word)
    , bioIn := bioIn, cycleCnt := cyc }
  have hCore := qTv0Core_refines_spec st inp rfl rfl hHalt0 rfl
  have hSpec := tv0Step_refines_kraken_execDecoded (coreStateToArch st) kst word isComp ins post
    bioIn cyc hRel hDec hRv32e hExec
  dsimp only [inp, coreDataAddr] at hCore hSpec ⊢
  cases hStep : Spec.tv0Step (coreStateToArch st) word true (isComp == 1#1)
      (memWord32 kst.data.dmem
        (Spec.readRegBio (coreStateToArch st) bioIn cyc (instrRs1 word) + immI word)
        (instrFunct3 word)) bioIn cyc with
  | mk s' m' =>
    rw [hStep] at hCore hSpec
    dsimp only at hCore hSpec
    rw [hCore.1, hCore.2]
    exact hSpec

/-- **Master All-Cases Harvard Byte-Fetching Refinement (`qTv0Core_refines_kraken_byteStep1`,
`<= std3`):**
Executing our synthesizable Quartz **`qRvcDecomp` + `qTv0Core`** Harvard machine (`qTv0HarvardStep`)
refines `Kraken.RISCV.byteStep1 rv32icCfg img baseAddr` across both 16-bit compressed instructions,
32-bit instructions, and out-of-image stutters. -/
theorem qTv0Core_refines_kraken_byteStep1
    (img : ByteArray) (baseAddr : BitVec 32)
    (st : tv0CoreStateTy.interp) (kst : Kraken.RISCV.MachineState 32)
    (post : Kraken.RISCV.MachineState 32 → Prop)
    (bioIn : BitVec 8) (cyc : BitVec 32)
    (hRel : archRel (coreStateToArch st) kst)
    (hRv32e : fetchedIsTv0Rv32e img baseAddr kst.pc)
    (hStep : Kraken.RISCV.byteStep1 rv32icCfg img baseAddr kst post) :
    let res := qTv0HarvardStep img baseAddr st kst.data.dmem bioIn cyc
    ∃ kst', archRel (coreStateToArch res.1) kst' ∧ kst'.data.dmem = res.2 ∧ post kst' := by
  unfold Kraken.RISCV.byteStep1 Kraken.RISCV.stepB at hStep
  rw [rv32icCfg_ialign] at hStep
  dsimp only [rv32icCfg, Kraken.RISCV.Config.bits, Kraken.RISCV.Xlen.bits] at hStep
  unfold qTv0HarvardStep
  dsimp only
  rw [← hRel.2.2.1]
  by_cases hIn : Kraken.RISCV.pcInImage baseAddr img.size kst.pc
  · simp only [hIn, ↓reduceIte] at hStep ⊢
    have hPcNat : kst.pc.toUInt64.toNat = (coreStateToArch st).pc.toNat := by
      rw [hRel.2.2.1]; exact int64_zext32_toUInt64_toNat _
    have hAl : kst.pc.toUInt64.toNat % 2 = 0 := by
      rw [hPcNat]; exact (bv32_getLsbD0_iff_mod2 _).mp hRel.2.1
    simp only [hAl, ↓reduceIte] at hStep
    by_cases h2 : kst.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hStep
      have hFet := hRv32e hIn
      dsimp only at hFet
      unfold qTv0Fetch
      dsimp only
      rw [← hPcNat]
      generalize kst.pc.toUInt64.toNat - baseAddr.toNat = off at hStep hFet ⊢
      generalize Kraken.RISCV.readU16LE img off = lo16 at hStep hFet ⊢
      by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hStep hFet ⊢
        by_cases h4 : off + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hStep
          cases hDec : Kraken.RISCV.decode32 .RV32 (Kraken.RISCV.readU32LE img off) with
          | none => rw [hDec] at hStep; exact hStep.elim
          | some ins =>
            rw [hDec] at hStep
            exact qTv0Core_refines_kraken_execDecoded st kst (Kraken.RISCV.readU32LE img off)
              0#1 ins post bioIn cyc hRel hDec (hFet ins hDec) hStep
        · simp only [h4, ↓reduceIte, Kraken.Effects.All] at hStep
      · simp only [h32] at hStep hFet ⊢
        cases hDec16 : Kraken.RISCV.decode16 .RV32 lo16 with
        | none => rw [hDec16] at hStep; exact hStep.elim
        | some ins =>
          rw [hDec16] at hStep
          have hInsOk : isTv0Rv32eInstr ins := hFet ins hDec16
          unfold Kraken.RISCV.decode16 at hDec16
          cases hExp : Kraken.RISCV.expandRvc .RV32 lo16 with
          | none => simp [hExp] at hDec16
          | some w =>
            simp only [hExp, Option.bind_some] at hDec16
            have ⟨hVal, hW⟩ := kraken_expandRvc_implies_qRvcDecomp lo16 w hExp
            rw [hVal, hW]
            exact qTv0Core_refines_kraken_execDecoded st kst w 1#1 ins post bioIn cyc
              hRel hDec16 hInsOk hStep
    · simp only [h2, ↓reduceIte, Kraken.Effects.All] at hStep
  · simp only [hIn, ↓reduceIte, Kraken.Effects.All] at hStep
    simp only [hIn, ↓reduceIte]
    have hStut := qTv0Core_stutter_disabled st
      { rstN := 1#1, en := 0#1, instr := 0#32, instrValid := 0#1, isComp := 0#1
      , rdata := 0#32, bioIn := bioIn, cycleCnt := cyc } rfl rfl
    rw [hStut]
    exact ⟨kst, hRel, rfl, hStep⟩

/-- **Master Multi-Step `Eventually` Transfer Theorem (`qTv0Core_eventually_refines_kraken`,
`<= std3`):**
By structural induction on `Eventually (byteStep1 rv32icCfg img baseAddr) Q kst₀`,
ANY multi-step program correctness proof in Kraken RISC-V transfers directly onto a finite
multi-step execution trace (`qTv0HarvardRun`) of our synthesizable Quartz **`qRvcDecomp` +
`qTv0Core`** RTL for every external `(bioIn, cycleCnt)` stream! -/
theorem qTv0Core_eventually_refines_kraken
    (img : ByteArray) (baseAddr : BitVec 32)
    (Q : Kraken.RISCV.MachineState 32 → Prop)
    (kst₀ : Kraken.RISCV.MachineState 32)
    (hImg : imageIsTv0Rv32e img baseAddr)
    (hEv : Eventually (Kraken.RISCV.byteStep1 rv32icCfg img baseAddr) Q kst₀) :
    ∀ (st₀ : tv0CoreStateTy.interp) (bioStream : Nat → BitVec 8 × BitVec 32),
      archRel (coreStateToArch st₀) kst₀ →
      ∃ (n : Nat) (kst' : Kraken.RISCV.MachineState 32),
        let res := qTv0HarvardRun img baseAddr bioStream n (st₀, kst₀.data.dmem)
        archRel (coreStateToArch res.1) kst' ∧ kst'.data.dmem = res.2 ∧ Q kst' := by
  induction hEv with
  | done kst hQ =>
    intro st₀ bioStream hRel
    exact ⟨0, kst, hRel, rfl, hQ⟩
  | step kst mid hStep _ ih =>
    intro st₀ bioStream hRel
    obtain ⟨kst₁, hRel₁, hDmem₁, hMid⟩ :=
      qTv0Core_refines_kraken_byteStep1 img baseAddr st₀ kst mid
        (bioStream 0).1 (bioStream 0).2 hRel (hImg kst.pc) hStep
    obtain ⟨n, kst', hRel', hDmem', hQ⟩ :=
      ih kst₁ hMid
        (qTv0HarvardStep img baseAddr st₀ kst.data.dmem (bioStream 0).1 (bioStream 0).2).1
        (fun k => bioStream (k + 1)) hRel₁
    refine ⟨n + 1, kst', ?_⟩
    dsimp only [qTv0HarvardRun]
    have hPair :
        qTv0HarvardStep img baseAddr st₀ kst.data.dmem (bioStream 0).1 (bioStream 0).2 =
          ((qTv0HarvardStep img baseAddr st₀ kst.data.dmem (bioStream 0).1 (bioStream 0).2).1,
            kst₁.data.dmem) :=
      Prod.ext rfl hDmem₁.symm
    rw [hPair]
    exact ⟨hRel', hDmem', hQ⟩

#assert_std3 kraken_expandRvc_implies_spec
#assert_std3 kraken_expandRvc_implies_qRvcDecomp
#assert_std3 extractLoadData_byte_eq_loadInt
#assert_std3 extractLoadData_half_eq_loadInt
#assert_std3 extractLoadData_word_eq_loadInt
#assert_std3 applyTv0MemOp_sb_eq_storeInt
#assert_std3 applyTv0MemOp_sh_eq_storeInt
#assert_std3 applyTv0MemOp_sw_eq_storeInt

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement.tv0Step_refines_kraken_execDecoded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tv0Step_refines_kraken_execDecoded

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement.qTv0Core_refines_kraken_execDecoded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qTv0Core_refines_kraken_execDecoded

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement.qTv0Core_refines_kraken_byteStep1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qTv0Core_refines_kraken_byteStep1

/-- info:
'LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement.qTv0Core_eventually_refines_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qTv0Core_eventually_refines_kraken

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.KrakenRefinement
