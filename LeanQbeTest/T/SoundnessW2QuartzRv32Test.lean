/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.AigLowerCore
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.RModule
import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Quartz.Backend.Flatten
import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
import LeanQbe.T.Examples.Quartz.Backend.QuartzRModule
import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
import LeanQbe.T.Examples.Quartz.Emit.Sv
import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
import LeanQbe.T.Examples.Quartz.Rv32im.Cpu
import LeanQbe.T.Examples.Quartz.Rv32im.Isa
import LeanQbe.T.Examples.Quartz.Rv32im.Refinement
import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Netlist.AigLowerCore
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Quartz.Backend.BitsPack
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzRModule
meta import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
meta import LeanQbe.T.Examples.Quartz.Emit.Sv
meta import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
meta import LeanQbe.T.Examples.Quartz.Rv32im.Cpu
meta import LeanQbe.T.Examples.Quartz.Rv32im.Isa
meta import LeanQbe.T.Examples.Quartz.Rv32im.Refinement
meta import LeanQbe.T.Examples.Quartz.Syntax

/-!
# Wave-2 P0 Soundness Regression & Axiom Audit Suite (`SoundnessW2QuartzRv32Test`)

Private M6 leaf test closing and verifying (`<= std3`, `0` unsafe axioms):
1. **S5-04 (`Cec.Netlist.AigLowerCore`)**: Constant-clocked DFFs (`.CLK(1'b0)` / `.CLK(1'b1)`)
   are rejected by `checkSingleDynamicClockDomain` / `lowerElabToAigChecked`, and hold state
   (while honoring async reset) under `evalFlopNextClockAware` / `lowerElabToAigClockAware`.
2. **S5-31 (`Quartz.Backend.QuartzRModule`)**: Hardware-reset-verified
   `RModule.ofLoweredNetlistHwInit` and `checkNetlistQuartzResetCompat` reject unreset (`.undef`)
   and wrong-polarity hardware flops, and certify true hardware-init `RModule.Refines` with zero
   synthetic `initOk` overwrite.
3. **S5-32 & S5-33 (`Quartz.Emit.Sv`)**: Sound 0-bit (`unit`) SystemVerilog emission (`~tt -> tt`,
   `app 0 m -> e2`, etc.) and unbounded `Pp.natToHex` exactness past `16,384` bits.
4. **RV32I / RV32IM (`Rv32iSpec`, `Rv32im.{Isa,Cpu,Refinement}`)**: Full byte-addressed `Mem32`
   (`LB/LH/LW/LBU/LHU`, `SB/SH/SW`, `FENCE`, `ECALL`, `EBREAK`), strict illegal-instruction
   rejection (illegal `funct7`, `BRANCH f3∈{2,3}`, `JALR f3≠0`, bad `LOAD`/`STORE` `f3`),
   precise misaligned target/load/store traps suppressing `rd`/`mem` side effects, and triple
   parity between `Isa`, `rv32imFullCore`, and flattened `rv32imFullCoreWordNetlist`.
5. **Kernel `#assert_std3` Audits**: Every new Wave-2 headline theorem checked `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessW2QuartzRv32Test

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Emit
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu
open LeanQbe.T.Examples.Quartz.Rv32im.Refinement

/-! ## 1. S5-04 Constant-Clocked DFF Regression Tests -/

private def constClkFlop0 : ElabFlop :=
  { instName := "u_const0", laneIdx := 0, qId := 1, dSig := .net 0
  , enConds := [], rst := {}, rootClock := .const false, clkPol := .posedge }

private def constClkFlopArst : ElabFlop :=
  { instName := "u_const1_arst", laneIdx := 0, qId := 2, dSig := .net 0
  , enConds := []
  , rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false }
  , rootClock := .const true, clkPol := .posedge }

private def dynClkFlop : ElabFlop :=
  { instName := "u_dyn", laneIdx := 0, qId := 2, dSig := .net 1
  , enConds := [], rst := {}, rootClock := .net 0, clkPol := .posedge }

private def nlConstClk : ElabNetlist :=
  { numNets := 2, piIds := #[0], poSigs := #[.net 1], flops := #[constClkFlop0], drivers := [] }

private def nlConstClkArst : ElabNetlist :=
  { numNets := 3, piIds := #[0, 1], poSigs := #[.net 2]
  , flops := #[constClkFlopArst], drivers := [] }

private def nlDynClk : ElabNetlist :=
  { numNets := 3, piIds := #[0, 1], poSigs := #[.net 2], flops := #[dynClkFlop], drivers := [] }

-- Negative: constant-clocked flops fail `checkDynamicClocks`, `checkSingleDynamicClockDomain`,
-- and `lowerElabToAigChecked`!
#guard checkDynamicClocks nlConstClk == false
#guard checkSingleDynamicClockDomain nlConstClk == false
#guard (lowerElabToAigChecked nlConstClk).isOk == false
#guard checkSingleDynamicClockDomain nlConstClkArst == false
#guard (lowerElabToAigChecked nlConstClkArst).isOk == false

-- Clock-aware lowering holds `curQ` on constant clock (`D = true, Q = false -> Q' = false`),
-- while still honoring async reset (`rst = true, Q = true -> Q' = false`)!
#guard
  match lowerElabToAigClockAware nlConstClk with
  | .ok (aig, nextLits, _) =>
      let inp : Bits 1 := fun _ => true
      let st0 : Bits 1 := fun _ => false
      let st1 : Bits 1 := fun _ => true
      aig.evalLit (encodeEnv nlConstClk inp st0) (nextLits.getD 0 0) == false &&
      aig.evalLit (encodeEnv nlConstClk inp st1) (nextLits.getD 0 0) == true
  | .error _ => false

#guard
  match lowerElabToAigClockAware nlConstClkArst with
  | .ok (aig, nextLits, _) =>
      let inpNoRst : Bits 2 := fun i => if i.val == 0 then true else false
      let inpRst : Bits 2 := fun _ => true
      let st1 : Bits 1 := fun _ => true
      let st0 : Bits 1 := fun _ => false
      -- Without async reset: holds state (1 -> 1, 0 -> 0) even though D = 1!
      aig.evalLit (encodeEnv nlConstClkArst inpNoRst st1) (nextLits.getD 0 0) == true &&
      aig.evalLit (encodeEnv nlConstClkArst inpNoRst st0) (nextLits.getD 0 0) == false &&
      -- With async reset active: resets immediately (1 -> 0)!
      aig.evalLit (encodeEnv nlConstClkArst inpRst st1) (nextLits.getD 0 0) == false
  | .error _ => false

-- Positive: dynamic-clocked flop passes `lowerElabToAigChecked` and clocks `D` normally.
#guard checkSingleDynamicClockDomain nlDynClk == true
#guard
  match lowerElabToAigChecked nlDynClk with
  | .ok (aig, nextLits, _) =>
      let inp : Bits 2 := fun i => i.val == 1
      let st0 : Bits 1 := fun _ => false
      aig.evalLit (encodeEnv nlDynClk inp st0) (nextLits.getD 0 0) == true
  | .error _ => false

/-! ## 2. S5-31 Quartz ↔ Netlist `initOk` Bypass Closure Tests -/

private def qReg1Zero : QSeqModule .bool .bool .bool where
  name := "QReg1Zero"
  initState := .det 0#1
  step _ _ := .retFn "qreg1_step" "si" fun si =>
    .ret (.binop .mkPair
      (.get (.pairR .bool .hole) (.var si) .tt)
      (.get (.pairL .hole .bool) (.var si) .tt))

private def mkLcWithReset (rst : ElabReset) : LoweredCircuit :=
  let nl : ElabNetlist :=
    { numNets := 2, piIds := #[0], poSigs := #[.net 1]
    , flops := #[{ instName := "u_r", laneIdx := 0, qId := 1, dSig := .net 0
                 , enConds := [], rst := rst, rootClock := .net 0, clkPol := .posedge }]
    , drivers := [] }
  { elabNet := nl
  , trace := { moduleName := "m", flops := [], asyncResetCount := 0
             , syncResetCount := 0, noResetCount := 0 }
  , aig := { A := 2, nodes := #[] }
  , nextLits := #[2]
  , outLits := #[4] }

-- Gold Quartz `qReg1Zero` has deterministic `.zero` reset (`latchReset = #[.zero]`).
-- Unreset hardware flop (`.undef`) and inverted async reset (`.one`) are REJECTED;
-- matching async reset (`.zero`) is ACCEPTED!
#guard
  match compileQSeqToAigSeq qReg1Zero with
  | some g =>
      let lcNoRst := mkLcWithReset {}
      let lcWrongRst := mkLcWithReset { kind := .async, sig? := none, resetVal := true }
      let lcGoodRst := mkLcWithReset { kind := .async, sig? := none, resetVal := false }
      !checkNetlistQuartzResetCompat g lcNoRst &&
      !checkNetlistQuartzResetCompat g lcWrongRst &&
      checkNetlistQuartzResetCompat g lcGoodRst
  | none => false

/-! ## 3. S5-32 & S5-33 `Quartz/Emit/Sv.lean` Regression Tests -/

-- S5-32: 0-bit (`unit`) unary & binary SV operators emit valid `tt` / `1'd1` / width-exact SV!
#guard EmitSv.ppUnop (.not (n := 0)) "tt" == "tt"
#guard EmitSv.ppUnop (.opp (n := 0)) "tt" == "tt"
#guard EmitSv.ppUnop (.isZero (n := 0)) "tt" == "1'd1"
#guard EmitSv.ppUnop (.resize false (n := 0) (m := 8)) "tt" == "8'd0"
#guard EmitSv.ppUnop (.resize true (n := 0) (m := 8)) "tt" == "8'd0"
#guard EmitSv.ppUnop (.resize false (n := 8) (m := 0)) "x" == "tt"
#guard EmitSv.ppUnop (.slice (n := 8) 2 0) "x" == "tt"
#guard EmitSv.ppUnop (.slice (n := 0) 0 4) "tt" == "4'd0"
#guard EmitSv.ppBinop (.add (n := 0)) "tt" "tt" == "tt"
#guard EmitSv.ppBinop (.mul (n := 8) (m := 8) (z := 0)) "a" "b" == "tt"
#guard EmitSv.ppBinop (.mul (n := 0) (m := 8) (z := 8)) "tt" "b" == "8'd0"
#guard EmitSv.ppBinop (.eqBits (n := 0)) "tt" "tt" == "1'd1"
#guard EmitSv.ppBinop (.compare false .lt (n := 0)) "tt" "tt" == "1'd0"
#guard EmitSv.ppBinop (.compare false .le (n := 0)) "tt" "tt" == "1'd1"
#guard EmitSv.ppBinop (.app (n := 0) (m := 8)) "tt" "8'd5" == "8'd5"
#guard EmitSv.ppBinop (.app (n := 8) (m := 0)) "8'd5" "tt" == "8'd5"
#guard EmitSv.ppBinop (.app (n := 0) (m := 0)) "tt" "tt" == "tt"

-- S5-33: Unbounded `Pp.natToHex` & `Pp.ppBitsHex` preserve high bits well past 16,384 bits!
#guard
  let nBig : Nat := (1 <<< 16384) + 0xdeadbeef
  let hex := Pp.natToHex nBig
  hex.length == 4097 &&
  hex.startsWith "1000" &&
  hex.endsWith "deadbeef" &&
  Pp.parseHex hex == some nBig

#guard
  let vWide : BitVec 20000 := BitVec.ofNat 20000 ((1 <<< 19996) + 0x5a)
  let s := Pp.ppBitsHex vWide
  s.startsWith "20000'h1000" && s.endsWith "5a"

/-! ## 4. Strict RV32I / RV32IM Decode, Memory, Traps, & Triple Parity Tests -/

-- 4a. Strict decoder rejects illegal `funct7`, `BRANCH f3∈{2,3}`, `JALR f3≠0`,
--     and invalid `LOAD`/`STORE` `funct3` encodings.
#guard
  let dBadOpF7 := decodeRv32imStrict (encodeR 0x02#7 2#5 1#5 0#3 3#5 opcOp)
  let dBadAndAlt := decodeRv32imStrict (encodeR 0x20#7 2#5 1#5 7#3 3#5 opcOp)
  let dBadSlliF7 := decodeRv32imStrict (encodeI (0x02#7 ++ 1#5) 1#5 1#3 3#5 opcOpImm)
  let dBadSrliF7 := decodeRv32imStrict (encodeI (0x02#7 ++ 1#5) 1#5 5#3 3#5 opcOpImm)
  let dBadBr2 := decodeRv32imStrict (encodeB 8#13 2#5 1#5 2#3 opcBranch)
  let dBadBr3 := decodeRv32imStrict (encodeB 8#13 2#5 1#5 3#3 opcBranch)
  let dBadJalr := decodeRv32imStrict (encodeI 0#12 1#5 1#3 3#5 opcJalr)
  let dBadLoad := decodeRv32imStrict (encodeLoad 0#12 1#5 3#3 3#5)
  let dBadStore := decodeRv32imStrict (encodeS 0#12 2#5 1#5 3#3)
  let dGoodMul := decodeRv32imStrict (encodeMulDiv .mul 2#5 1#5 3#5)
  let dGoodFence := decodeRv32imStrict (encodeFence 0#4 0xF#4 0xF#4 0#5 0#5)
  dBadOpF7.base.isIllegal && !dBadOpF7.base.regWe &&
  dBadAndAlt.base.isIllegal && !dBadAndAlt.base.regWe &&
  dBadSlliF7.base.isIllegal && !dBadSlliF7.base.regWe &&
  dBadSrliF7.base.isIllegal && !dBadSrliF7.base.regWe &&
  dBadBr2.base.isIllegal && !dBadBr2.base.isBranch &&
  dBadBr3.base.isIllegal && !dBadBr3.base.isBranch &&
  dBadJalr.base.isIllegal && !dBadJalr.base.isJalr && !dBadJalr.base.regWe &&
  dBadLoad.base.isIllegal && !dBadLoad.base.isLoad &&
  dBadStore.base.isIllegal && !dBadStore.base.isStore &&
  !dGoodMul.base.isIllegal && dGoodMul.isMulDiv && dGoodMul.base.regWe &&
  !dGoodFence.base.isIllegal && dGoodFence.base.isFence

-- 4b. Precise traps: illegal instr (mcause=2), ECALL (11), EBREAK (3), misaligned target (0)
-- suppressing `rd` write, misaligned load (4), misaligned store (6) suppressing `mem` write!
#guard
  let s0 := Rv32FullState.init Mem32.empty 0x100#32
  let s1 := { s0 with regs := writeReg s0.regs 1#5 0x00000002#32 }
  -- Illegal OP funct7=0x02 -> mcause=2, pc=mtvec=0x100, rd NOT written
  let (rIll, oIll) := rv32imFullStep s1 (encodeR 0x02#7 1#5 1#5 0#3 5#5 opcOp)
  -- Misaligned JALR (x1=2, imm=0 -> target=2, bit 1 == 1) -> mcause=0, rd x5 NOT written!
  let (rMisJ, oMisJ) := rv32imFullStep s1 (encodeI 0#12 1#5 0#3 5#5 opcJalr)
  -- Misaligned LW (addr=2) -> mcause=4, rd x5 NOT written!
  let (rMisL, oMisL) := rv32imFullStep s1 (encodeLoad 0#12 1#5 2#3 5#5)
  -- Misaligned SW (addr=2) -> mcause=6, mem NOT modified!
  let (rMisS, oMisS) := rv32imFullStep s1 (encodeS 0#12 1#5 1#5 2#3)
  -- ECALL -> mcause=11; EBREAK -> mcause=3
  let (_, oEc) := rv32imFullStep s1 instrEcall
  let (_, oEb) := rv32imFullStep s1 instrEbreak
  oIll.trap && oIll.trapCause == mcauseIllegalInstr && rIll.pc == 0x100#32 &&
    rIll.regs 5 == 0#32 && !oIll.wbWe &&
  oMisJ.trap && oMisJ.trapCause == mcauseInstrAddrMisaligned && oMisJ.trapVal == 2#32 &&
    rMisJ.pc == 0x100#32 && rMisJ.regs 5 == 0#32 && !oMisJ.wbWe &&
  oMisL.trap && oMisL.trapCause == mcauseLoadAddrMisaligned && oMisL.trapVal == 2#32 &&
    rMisL.regs 5 == 0#32 && !oMisL.wbWe &&
  oMisS.trap && oMisS.trapCause == mcauseStoreAddrMisaligned && oMisS.trapVal == 2#32 &&
    !oMisS.memWe && readWord rMisS.mem 2#32 == 0#32 &&
  oEc.trap && oEc.trapCause == mcauseEcallM &&
  oEb.trap && oEb.trapCause == mcauseBreakpoint

-- 4c. Closed-loop memory-backed RV32IM program:
-- Loads/stores (SW/LW/SH/LH/LHU/SB/LB/LBU), FENCE, RV32M MUL/DIV, and misaligned JALR trap
-- jumping to trap handler at `mtvec = 0x100`!
-- Triple parity: `Isa.rv32imFullRunFetchTrace` == `rv32imFullCoreRunWithMem` == `WordModule`!
private def loadProgramMem : Mem32 :=
  let prog : List (BitVec 32 × BitVec 32) :=
    [ (0x00#32, encodeI 0x200#12 0#5 0#3 1#5)                      -- x1 = 0x200 (data base)
    , (0x04#32, encodeI (BitVec.ofInt 12 (-128)) 0#5 0#3 2#5)      -- x2 = 0xFFFFFF80 (-128)
    , (0x08#32, encodeI 3#12 0#5 0#3 3#5)                          -- x3 = 3
    , (0x0C#32, encodeMulDiv .mul 3#5 2#5 4#5)                     -- x4 = -384 (0xFFFFFE80)
    , (0x10#32, encodeS 0#12 4#5 1#5 2#3)                          -- SW x4, 0(x1)
    , (0x14#32, encodeFence 0#4 0xF#4 0xF#4 0#5 0#5)               -- FENCE
    , (0x18#32, encodeLoad 0#12 1#5 2#3 5#5)                       -- LW x5, 0(x1)   -> 0xFFFFFE80
    , (0x1C#32, encodeLoad 0#12 1#5 0#3 6#5)                       -- LB x6, 0(x1)   -> 0xFFFFFF80
    , (0x20#32, encodeLoad 0#12 1#5 4#3 7#5)                       -- LBU x7, 0(x1)  -> 0x00000080
    , (0x24#32, encodeLoad 0#12 1#5 1#3 8#5)                       -- LH x8, 0(x1)   -> 0xFFFFFE80
    , (0x28#32, encodeLoad 0#12 1#5 5#3 9#5)                       -- LHU x9, 0(x1)  -> 0x0000FE80
    , (0x2C#32, encodeI 2#12 0#5 0#3 10#5)                         -- x10 = 2 (misaligned target)
    , (0x30#32, encodeI 0#12 10#5 0#3 11#5 opcJalr)                -- JALR x11, 0(x10) -> TRAPS!
    -- Trap handler at mtvec = 0x100:
    , (0x100#32, encodeI 0x77#12 0#5 0#3 12#5) ]                   -- ADDI x12, x0, 0x77
  prog.foldl (fun m (addr, word) => writeWord m addr word) Mem32.empty

#guard
  let s0 := Rv32FullState.init loadProgramMem 0x100#32
  let st0 := specToFullState s0
  let rsts : List Bool := [true] ++ List.replicate 14 false
  let (sSpec, outSpec) := rv32imFullRunFetchTrace s0 rsts
  let (stHw, memHw, outHw) := rv32imFullCoreRunWithMem st0 loadProgramMem rsts
  let sHw := fullStateToSpec stHw memHw
  -- Also step the flattened silicon-ready `WordModule` netlist over the exact same trace
  let (wSt, wMem, wOuts) := rsts.foldl
    (fun (acc : BitVec rv32imFullStateTy.size × Mem32 × List Rv32FullOut) rst =>
      let stU := rv32imFullStateTy.unpack acc.1
      let sCur := fullStateToSpec stU acc.2.1
      let instr := fetchInstr acc.2.1 sCur.pc
      let d := decodeRv32imStrict instr
      let rdata := readWord acc.2.1 (readReg sCur.regs d.base.rs1 + d.base.imm)
      let ((sn, _), (ow, _)) := rv32imFullCoreWordNetlist.step
        (rv32imFullInTy.pack (mkFullIn instr rdata rst), ()) (acc.1, ())
      let oSpec := fullOutToSpec (rv32imFullOutTy.unpack ow)
      (sn, applyMemBusWrite acc.2.1 oSpec, acc.2.2 ++ [oSpec]))
    (rv32imFullStateTy.pack st0, loadProgramMem, [])
  let sW := fullStateToSpec (rv32imFullStateTy.unpack wSt) wMem
  sHw.pc == sSpec.pc && sW.pc == sSpec.pc &&
  sHw.mepc == 0x30#32 && sHw.mcause == mcauseInstrAddrMisaligned && sHw.mtval == 2#32 &&
  (List.finRange 32).all (fun k => sHw.regs k == sSpec.regs k && sW.regs k == sSpec.regs k) &&
  outHw == outSpec && wOuts == outSpec &&
  readWord memHw 0x200#32 == 0xFFFFFE80#32 &&
  readWord wMem 0x200#32 == 0xFFFFFE80#32 &&
  sHw.regs 5 == 0xFFFFFE80#32 &&
  sHw.regs 6 == 0xFFFFFF80#32 &&
  sHw.regs 7 == 0x00000080#32 &&
  sHw.regs 8 == 0xFFFFFE80#32 &&
  sHw.regs 9 == 0x0000FE80#32 &&
  sHw.regs 11 == 0#32 &&  -- JALR trap suppressed rd write!
  sHw.regs 12 == 0x77#32  -- Trap handler at mtvec = 0x100 ran!

-- 4d. Silicon-ready SystemVerilog emission succeeds cleanly on strict decoder & full CPU
#guard
  let svDec := EmitSv.ppUpstream rv32imStrictDecodeFns
  let svCore := EmitSv.ppUpstream (rv32imFullCore.step _ _)
  (svDec.splitOn "`error").length == 1 && (svDec.splitOn "rv32imStrictDecode").length > 1 &&
  (svCore.splitOn "`error").length == 1 && (svCore.splitOn "rv32im_full_core_step").length > 1

/-! ## 5. Kernel `#assert_std3` Axiom Audits (`<= std3`, `0` unsafe) -/

-- S5-04 (`Cec.Netlist.AigLowerCore`)
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.checkSingleDynamicClockDomain_implies_dynamic
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalFlopNextClockAware_const_clock_holds
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.evalFlopNextClockAware_const_clock_async_rst
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAigClockAware_sound
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAigClockAware_lits_wf
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAigChecked_rejects_const_clock
#assert_std3 LeanQbe.T.Examples.Cec.Netlist.lowerElabToAigChecked_sound

-- S5-31 (`Quartz.Backend.QuartzRModule`)
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.checkNetlistQuartzResetCompat_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.checkNetlistQuartzResetCompat_rejects_mismatch
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.loweredNetlistHwInit_refines_quartz_of_traceEquiv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.loweredNetlistHwInit_refines_quartz_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.quartz_par_netlistHwInit_refines

-- S5-32 & S5-33 (`Quartz.Emit.Sv`)
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.Pp.parseHex_natToHex
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppUnop_not_zero
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppUnop_opp_zero
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppUnop_isZero_zero
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppBinop_app_zero_left
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppBinop_app_zero_right
#assert_std3 LeanQbe.T.Examples.Quartz.Emit.EmitSv.ppBinop_app_zero_zero

-- RV32I / RV32IM (`Rv32iSpec`, `Rv32im.{Isa,Cpu,Refinement}`)
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.decode_encodeS_fields
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.readByte_writeByte_same
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.readHalf_writeHalf_same
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.readWord_writeWord_same
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.decodeRv32iStrict_illegal_op_f7
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.decodeRv32iStrict_illegal_branch_f3
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.decodeRv32iStrict_illegal_jalr_f3
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.Rv32FullState.step_preserves_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.Rv32FullState.stepFetch_preserves_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec.Rv32FullState.step_trap_no_side_effects
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.decodeRv32imStrict_encodeMulDiv
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.decodeRv32imStrict_illegal_op_f7
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.decodeRv32imStrict_illegal_branch_f3
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.decodeRv32imStrict_illegal_jalr_f3
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.rv32imFullStep_nonMulDiv_eq_rv32iFull
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.rv32imFullStep_preserves_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.rv32imFullStepFetchWithRst_preserves_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.rv32imFullRunFetchTrace_preserves_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Isa.rv32imFullStep_trap_no_side_effects
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Cpu.rv32imStrictDecodeFns_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Cpu.rv32imFullCore_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Cpu.rv32imStrictDecodeWordNetlist_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Cpu.rv32imFullCoreWordNetlist_wf
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Cpu.rv32imStrictDecodeFns_equiv_spec
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Refinement.rv32imStrictDecodeWordNetlist_refines_isa
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Refinement.rv32imFullCore_step_equiv_spec
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Refinement.rv32imFullCore_runTrace_equiv_spec
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Refinement.rv32imFullCore_x0_invariant
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Refinement.rv32imFullCoreWordNetlist_refines_isa_step
#assert_std3 LeanQbe.T.Examples.Quartz.Rv32im.Refinement.rv32imFullCoreWordNetlist_x0_safe

end LeanQbeTest.T.SoundnessW2QuartzRv32Test
