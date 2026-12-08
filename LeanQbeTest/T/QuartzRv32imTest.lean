/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Examples.Cec.BvFraigVerify
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Quartz.Backend.CecBridge
import LeanQbe.T.Examples.Quartz.Backend.FastLower
import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
import LeanQbe.T.Examples.Quartz.Emit.Cpp
import LeanQbe.T.Examples.Quartz.Emit.Sv
import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
import LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
import LeanQbe.T.Examples.Quartz.Rv32im.Cpu
import LeanQbe.T.Examples.Quartz.Rv32im.Isa
import LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
import LeanQbe.T.Examples.Quartz.Rv32im.Refinement
import LeanQbe.T.Examples.Quartz.Syntax
import LeanQbe.T.Examples.Quartz.Transform
import LeanQbe.T.Examples.Quartz.Wf
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.BvFraigVerify
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Ref.Miter
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Quartz.Backend.BitsPack
meta import LeanQbe.T.Examples.Quartz.Backend.CecBridge
meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
meta import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
meta import LeanQbe.T.Examples.Quartz.Emit.Cpp
meta import LeanQbe.T.Examples.Quartz.Emit.Sv
meta import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
meta import LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
meta import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
meta import LeanQbe.T.Examples.Quartz.Rv32im.Cpu
meta import LeanQbe.T.Examples.Quartz.Rv32im.Isa
meta import LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
meta import LeanQbe.T.Examples.Quartz.Rv32im.Refinement
meta import LeanQbe.T.Examples.Quartz.Syntax
meta import LeanQbe.T.Examples.Quartz.Transform
meta import LeanQbe.T.Examples.Quartz.Wf

/-!
# End-to-End RV32IM Hardware-to-ISA Refinement, Edge-Case, Netlist, & Axiom Audit Test Suite
  (`LeanQbeTest.T.QuartzRv32imTest`)

Private M6 leaf test verifying (`<= std3`, `0` unsafe axioms):
1. All 8 RV32M operations (`MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`, `REMU`) across
   RISC-V Unprivileged Spec §7.1–§7.2 edge cases: division by zero, signed `INT_MIN / -1` overflow,
   signed truncation toward zero, remainder sign matching dividend, and triple parity between
   `Rv32im.Isa.MulDivOp.eval`, `rv32imMulDivFns`, and `rv32imMulDivWordNetlist`.
2. Pure structural standard-cell Verilog emission (`INV/AND2/BUF`, zero behavioral RTL),
   `parseModule` + `lowerNetlist genericCellLib` + `verifyCecFraig` round-trip on `rv32imMDecElab`,
   plus AIGER encode/decode round-trip.
3. Full RV32IM multi-instruction execution mixing RV32I and all 8 RV32M instructions (including
   div-by-zero, `INT_MIN / -1`, `x0` suppression, EX/WB forwarding into RV32M operands, and
   backward compatibility with PR-QZ-5 `rv32iCore`) across `rv32imCore`, `rv32imRunTrace`, and
   silicon-ready `rv32imCoreWordNetlist`.
4. Upstream Quartz SystemVerilog (`EmitSv.ppUpstream`) and C++17 (`EmitCpp.ppSeqCpp17Driver`)
   emission checks across all RV32IM modules.
5. Kernel `#assert_std3` axiom audits across all 65 headline theorems in `Rv32im.{Isa,MulDiv,Cpu,
   Refinement}`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.QuartzRv32imTest

open LeanQbe.T.Native
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open FraigDSL
open LeanQbe.T.Examples.Quartz.Emit
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
open LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.MulDiv
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu
open LeanQbe.T.Examples.Quartz.Rv32im.Refinement

/-! ## 1. RV32M Edge Cases (RISC-V Unprivileged Spec §7.1–§7.2) & Triple Parity -/

private def allMulDivOps : List MulDivOp :=
  [.mul, .mulh, .mulhsu, .mulhu, .div, .divu, .rem, .remu]

private def edgePairs : List (BitVec 32 × BitVec 32) :=
  [ -- Division by zero across representative dividends
    (0x00000000#32, 0x00000000#32)
  , (0x00000001#32, 0x00000000#32)
  , (0xFFFFFFFF#32, 0x00000000#32)
  , (0x80000000#32, 0x00000000#32)
  , (0x7FFFFFFF#32, 0x00000000#32)
  , (0x12345678#32, 0x00000000#32)
    -- Signed overflow INT_MIN / -1 & INT_MIN boundaries
  , (0x80000000#32, 0xFFFFFFFF#32)
  , (0x80000000#32, 0x80000000#32)
  , (0x80000000#32, 0x00000002#32)
  , (0x80000000#32, 0x00000003#32)
  , (0x80000000#32, 0xFFFFFFFD#32)
  , (0x00000001#32, 0x80000000#32)
    -- Signed truncation toward zero & remainder sign matching dividend
  , (0xFFFFFFF9#32, 0x00000002#32)  -- -7,  2
  , (0x00000007#32, 0xFFFFFFFE#32)  --  7, -2
  , (0xFFFFFFF9#32, 0xFFFFFFFE#32)  -- -7, -2
  , (0x00000007#32, 0x00000002#32)  --  7,  2
    -- Full-width multiply / mixed-sign boundaries
  , (0xFFFFFFFF#32, 0xFFFFFFFF#32)
  , (0x7FFFFFFF#32, 0x7FFFFFFF#32)
  , (0xFFFFFFFF#32, 0x00000002#32)
  , (0x12345678#32, 0x9ABCDEF0#32) ]

-- Explicit RISC-V §7.2 Table 7.1 division-by-zero checks
#guard
  ([0#32, 1#32, 7#32, 0x7FFFFFFF#32, 0x80000000#32, 0xFFFFFFFF#32, 0x12345678#32]).all fun x =>
    MulDivOp.eval .div x 0#32 == 0xFFFFFFFF#32 &&
    MulDivOp.eval .divu x 0#32 == 0xFFFFFFFF#32 &&
    MulDivOp.eval .rem x 0#32 == x &&
    MulDivOp.eval .remu x 0#32 == x

-- Explicit RISC-V §7.2 Table 7.1 INT_MIN / -1 signed overflow vs unsigned division checks
#guard
  MulDivOp.eval .div 0x80000000#32 0xFFFFFFFF#32 == 0x80000000#32 &&
  MulDivOp.eval .rem 0x80000000#32 0xFFFFFFFF#32 == 0x00000000#32 &&
  MulDivOp.eval .divu 0x80000000#32 0xFFFFFFFF#32 == 0x00000000#32 &&
  MulDivOp.eval .remu 0x80000000#32 0xFFFFFFFF#32 == 0x80000000#32

-- Signed truncation toward zero and remainder sign == dividend sign
#guard
  MulDivOp.eval .div (BitVec.ofInt 32 (-7)) 2#32 == BitVec.ofInt 32 (-3) &&
  MulDivOp.eval .rem (BitVec.ofInt 32 (-7)) 2#32 == BitVec.ofInt 32 (-1) &&
  MulDivOp.eval .div 7#32 (BitVec.ofInt 32 (-2)) == BitVec.ofInt 32 (-3) &&
  MulDivOp.eval .rem 7#32 (BitVec.ofInt 32 (-2)) == 1#32 &&
  MulDivOp.eval .div (BitVec.ofInt 32 (-7)) (BitVec.ofInt 32 (-2)) == 3#32 &&
  MulDivOp.eval .rem (BitVec.ofInt 32 (-7)) (BitVec.ofInt 32 (-2)) == BitVec.ofInt 32 (-1)

-- MUL / MULH / MULHSU / MULHU golden spot checks
#guard
  -- (-1) * (-1) = +1 (signed hi = 0), (-1) * (2^32 - 1) = -(2^32 - 1) (signed*unsigned hi = -1),
  -- (2^32 - 1) * (2^32 - 1) = 2^64 - 2^33 + 1 (unsigned hi = 0xFFFFFFFE, lo = 1)
  MulDivOp.eval .mul 0xFFFFFFFF#32 0xFFFFFFFF#32 == 0x00000001#32 &&
  MulDivOp.eval .mulh 0xFFFFFFFF#32 0xFFFFFFFF#32 == 0x00000000#32 &&
  MulDivOp.eval .mulhsu 0xFFFFFFFF#32 0xFFFFFFFF#32 == 0xFFFFFFFF#32 &&
  MulDivOp.eval .mulhu 0xFFFFFFFF#32 0xFFFFFFFF#32 == 0xFFFFFFFE#32 &&
  -- INT_MIN * INT_MIN = 2^62 = 0x40000000_00000000 (signed), 2^62 (unsigned)
  -- INT_MIN *u 2^31 = -2^62 = 0xC0000000_00000000 (signed * unsigned)
  MulDivOp.eval .mul 0x80000000#32 0x80000000#32 == 0x00000000#32 &&
  MulDivOp.eval .mulh 0x80000000#32 0x80000000#32 == 0x40000000#32 &&
  MulDivOp.eval .mulhsu 0x80000000#32 0x80000000#32 == 0xC0000000#32 &&
  MulDivOp.eval .mulhu 0x80000000#32 0x80000000#32 == 0x40000000#32

-- Triple parity: `Isa.MulDivOp.eval` == `rv32imMulDivFns` == `rv32imMulDivWordNetlist`
#guard
  allMulDivOps.all fun op =>
    edgePairs.all fun (a, b) =>
      let spec := op.eval a b
      let qVal := (@rv32imMulDivFns QType.interp QType.interpFn).interp (mkMulDivIn op.toBv a b)
      let wVal := (rv32imMulDivWordNetlist.evalComb
        (rv32imMulDivInTy.pack (mkMulDivIn op.toBv a b), ())).1
      qVal == spec && wVal == spec

/-! ## 2. Structural Standard-Cell Verilog Round-Trip & Gate-Level `QuartzCec` -/

private def sigToVerilog : NetSig → String
  | .const false => "c0"
  | .const true => "c1"
  | .net id => s!"n{id}"

private def elabToStructuralVerilog (modName : String) (nl : ElabNetlist) : String := Id.run do
  let mut ports : Array String := #[]
  for idx in [0:nl.piIds.size] do ports := ports.push s!"pi{idx}"
  for idx in [0:nl.poSigs.size] do ports := ports.push s!"po{idx}"
  let mut lines : Array String :=
    #[s!"module {modName} ({String.intercalate ", " ports.toList});"]
  for idx in [0:nl.piIds.size] do lines := lines.push s!"  input pi{idx};"
  for idx in [0:nl.poSigs.size] do lines := lines.push s!"  output po{idx};"
  for idx in [0:nl.numNets] do lines := lines.push s!"  wire n{idx};"
  lines := lines.push "  wire c0; wire c1; TIE0 u_c0 (.Y(c0)); TIE1 u_c1 (.Y(c1));"
  for idx in [0:nl.piIds.size] do
    lines := lines.push s!"  BUF u_pi{idx} (.A(pi{idx}), .Y(n{nl.piIds[idx]!}));"
  let mut gIdx := 0
  for d in nl.drivers do
    let y := s!"n{d.outId}"
    let gate :=
      match d.expr with
      | .const false => s!"  TIE0 u_g{gIdx} (.Y({y}));"
      | .const true => s!"  TIE1 u_g{gIdx} (.Y({y}));"
      | .net a => s!"  BUF u_g{gIdx} (.A(n{a}), .Y({y}));"
      | .not (.net a) => s!"  INV u_g{gIdx} (.A(n{a}), .Y({y}));"
      | .and (.net a) (.net b) => s!"  AND2 u_g{gIdx} (.A(n{a}), .B(n{b}), .Y({y}));"
      | .or (.net a) (.net b) => s!"  OR2 u_g{gIdx} (.A(n{a}), .B(n{b}), .Y({y}));"
      | .xor (.net a) (.net b) => s!"  XOR2 u_g{gIdx} (.A(n{a}), .B(n{b}), .Y({y}));"
      | .ite (.net s) (.net t) (.net f) =>
          s!"  MUX2 u_g{gIdx} (.S(n{s}), .A(n{f}), .B(n{t}), .Y({y}));"
      | _ => s!"  TIE0 u_g{gIdx} (.Y({y}));"
    lines := lines.push gate
    gIdx := gIdx + 1
  for idx in [0:nl.poSigs.size] do
    lines := lines.push s!"  BUF u_po{idx} (.A({sigToVerilog nl.poSigs[idx]!}), .Y(po{idx}));"
  lines := lines.push "endmodule"
  return String.intercalate "\n" lines.toList

private def mdecSvSteps : List FraigStep :=
  [fsS 26 (z 13 ++ [33, 34, 39, 35, 40, 36, 41, 37, 42, 38, 43, 44, 45]), fsO []]

-- Structural Verilog -> parseModule -> lowerNetlist genericCellLib -> verifyCecFraig
#guard
  let sv := elabToStructuralVerilog "rv32im_mdec" rv32imMDecElab
  let pureGate :=
    (sv.splitOn "always").length == 1 &&
    (sv.splitOn "assign").length == 1 &&
    (sv.splitOn "initial").length == 1 &&
    (sv.splitOn "AND2").length == 14 &&
    (sv.splitOn "INV").length == 10
  let cecOk :=
    match fastCompileQFnsToAigSeq (fun _ _ => rv32imMDecFns),
          parseModule sv >>= (lowerNetlist · genericCellLib) with
    | some gold, .ok lc =>
        lc.elabNet.piIds.size == 32 &&
        lc.elabNet.flops.size == 0 &&
        lc.elabNet.poSigs.size == 4 &&
        (parseAigerSeq (encodeAigerSeq gold) == some gold) &&
        verifyCecFraig 64 (fastMergeMiterProb gold.toAig gold.outs.toList
          lc.aig lc.outLits.toList) mdecSvSteps
    | _, _ => false
  pureGate && cecOk

/-! ## 3. Full RV32IM Multi-Instruction Program, Forwarding, & Backward Compatibility -/

-- Mixed RV32I + all 8 RV32M instructions including div-by-zero, INT_MIN / -1, and x0 protection
private def rv32imProgram : List (Bool × BitVec 32) :=
  [ (true,  0#32)                                          -- Reset
  , (false, encodeI (BitVec.ofInt 12 (-7)) 0#5 0#3 1#5)    -- ADDI x1, x0, -7
  , (false, encodeI 2#12 0#5 0#3 2#5)                      -- ADDI x2, x0, 2
  , (false, encodeI (BitVec.ofInt 12 (-1)) 0#5 0#3 3#5)    -- ADDI x3, x0, -1 (0xFFFFFFFF)
  , (false, encodeU 0x80000#20 4#5 opcLui)                 -- LUI  x4, 0x80000 (INT_MIN)
  , (false, encodeMulDiv .mul    2#5 1#5 5#5)              -- MUL    x5, x1, x2   -> -14
  , (false, encodeMulDiv .mulh   3#5 3#5 6#5)              -- MULH   x6, x3, x3   -> 0
  , (false, encodeMulDiv .mulhsu 3#5 3#5 7#5)              -- MULHSU x7, x3, x3   -> -1
  , (false, encodeMulDiv .mulhu  3#5 3#5 8#5)              -- MULHU  x8, x3, x3   -> 0xFFFFFFFE
  , (false, encodeMulDiv .div    2#5 1#5 9#5)              -- DIV    x9, x1, x2   -> -3
  , (false, encodeMulDiv .rem    2#5 1#5 10#5)             -- REM    x10, x1, x2  -> -1
  , (false, encodeMulDiv .div    3#5 4#5 11#5)             -- DIV    x11, x4, x3  -> INT_MIN (ovf)
  , (false, encodeMulDiv .rem    3#5 4#5 12#5)             -- REM    x12, x4, x3  -> 0       (ovf)
  , (false, encodeMulDiv .div    0#5 1#5 13#5)             -- DIV    x13, x1, x0  -> -1      (/0)
  , (false, encodeMulDiv .rem    0#5 1#5 14#5)             -- REM    x14, x1, x0  -> -7      (%0)
  , (false, encodeMulDiv .divu   0#5 4#5 15#5)             -- DIVU   x15, x4, x0  -> 0xFFFFFFFF
  , (false, encodeMulDiv .remu   0#5 4#5 16#5)             -- REMU   x16, x4, x0  -> INT_MIN
  , (false, encodeMulDiv .divu   2#5 4#5 17#5)             -- DIVU   x17, x4, x2  -> 0x40000000
  , (false, encodeMulDiv .remu   2#5 1#5 18#5)             -- REMU   x18, x1, x2  -> 1
  , (false, encodeMulDiv .mul    2#5 1#5 0#5)              -- MUL    x0, x1, x2   -> x0 stays 0!
  , (false, encodeR 0x00#7 10#5 9#5 0#3 19#5 opcOp)        -- ADD    x19, x9, x10 -> -4
  , (false, encodeB 16#13 12#5 0#5 0#3 opcBranch)          -- BEQ    x0, x12, +16 (taken: 0 == 0)
  , (false, encodeJ 24#21 20#5 opcJal) ]                   -- JAL    x20, +24

#guard
  let s0 := rv32imCore.initState.defaultState
  let inps := rv32imProgram.map fun (r, i) => mkCoreIn i r
  let qRes := rv32imCore.runTrace s0 inps
  let sRes := rv32imRunTrace Rv32iState.init rv32imProgram
  -- Step the silicon-ready flattened `WordModule` netlist over the exact same trace
  let wRes := inps.foldl
    (fun (acc : BitVec rv32iCoreStateTy.size × List (BitVec rv32iCoreOutTy.size)) inp =>
      let ((sn, _), (o, _)) := rv32imCoreWordNetlist.step (rv32iCoreInTy.pack inp, ()) (acc.1, ())
      (sn, acc.2 ++ [o]))
    (rv32iCoreStateTy.pack s0, [])
  let specQ := coreStateToSpec qRes.1
  let specW := coreStateToSpec (rv32iCoreStateTy.unpack wRes.1)
  let outQ := qRes.2.map coreOutToSpec
  let outW := wRes.2.map (fun b => coreOutToSpec (rv32iCoreOutTy.unpack b))
  specQ.pc == sRes.1.pc &&
  specW.pc == sRes.1.pc &&
  (List.finRange 32).all
    (fun k => specQ.regs k == sRes.1.regs k && specW.regs k == sRes.1.regs k) &&
  outQ == sRes.2 &&
  outW == sRes.2 &&
  -- Exact architectural results check
  specQ.regs 0 == 0#32 &&
  specQ.regs 5 == BitVec.ofInt 32 (-14) &&
  specQ.regs 6 == 0#32 &&
  specQ.regs 7 == 0xFFFFFFFF#32 &&
  specQ.regs 8 == 0xFFFFFFFE#32 &&
  specQ.regs 9 == BitVec.ofInt 32 (-3) &&
  specQ.regs 10 == BitVec.ofInt 32 (-1) &&
  specQ.regs 11 == 0x80000000#32 &&
  specQ.regs 12 == 0#32 &&
  specQ.regs 13 == 0xFFFFFFFF#32 &&
  specQ.regs 14 == BitVec.ofInt 32 (-7) &&
  specQ.regs 15 == 0xFFFFFFFF#32 &&
  specQ.regs 16 == 0x80000000#32 &&
  specQ.regs 17 == 0x40000000#32 &&
  specQ.regs 18 == 1#32 &&
  specQ.regs 19 == BitVec.ofInt 32 (-4)

-- Backward compatibility on pure RV32I program: `rv32imCore` == PR-QZ-5 `rv32iCore`
private def pureRv32iProg : List (Bool × BitVec 32) :=
  [ (true,  0#32)
  , (false, encodeI 100#12 0#5 0#3 1#5 opcOpImm)
  , (false, encodeU 0x12345#20 2#5 opcLui)
  , (false, encodeR 0x20#7 1#5 2#5 0#3 3#5 opcOp)
  , (false, encodeB 16#13 1#5 1#5 0#3 opcBranch)
  , (false, encodeI 5#12 1#5 0#3 7#5 opcJalr) ]

#guard
  let inps := pureRv32iProg.map fun (r, i) => mkCoreIn i r
  let rIm := rv32imCore.runTrace rv32imCore.initState.defaultState inps
  let rI := rv32iCore.runTrace rv32iCore.initState.defaultState inps
  rv32iCoreStateTy.pack rIm.1 == rv32iCoreStateTy.pack rI.1 &&
  rIm.2.map coreOutToSpec == rI.2.map coreOutToSpec

-- EX/WB forwarding bypass into RV32M `MUL` & `DIV` operands + `x0` suppression
#guard
  let s0 := specToCoreState Rv32iState.init
  let instrMul := encodeMulDiv .mul 1#5 1#5 2#5           -- MUL x2, x1, x1
  let instrDiv := encodeMulDiv .div 1#5 1#5 3#5           -- DIV x3, x1, x1
  let rMulFwd := rv32imFwdCore.stepFn s0 (mkFwdIn 12#32 1#5 true instrMul false)
  let rDivFwd := rv32imFwdCore.stepFn s0 (mkFwdIn 42#32 1#5 true instrDiv false)
  let rDivX0 := rv32imFwdCore.stepFn s0 (mkFwdIn 42#32 0#5 true instrDiv false)
  (coreOutToSpec rMulFwd.2).wbData == 144#32 &&
  (coreOutToSpec rDivFwd.2).wbData == 1#32 &&
  (coreOutToSpec rDivX0.2).wbData == 0xFFFFFFFF#32

/-! ## 4. Silicon-Ready SystemVerilog & C++17 Emission Checks -/

private def checkSvOk {a b : QType} (needle : String) (fs : QFns Emit.Pp.QVar Emit.Pp.QFnName a b) :
    Bool :=
  let sv := EmitSv.ppUpstream fs
  (sv.splitOn "`error").length == 1 && (sv.splitOn needle).length > 1

#guard checkSvOk "rv32imMDec" rv32imMDecFns
#guard checkSvOk "rv32imDecode" rv32imDecodeFns
#guard checkSvOk "rv32imMul" rv32imMulFns
#guard checkSvOk "rv32imDiv" rv32imDivFns
#guard checkSvOk "rv32imMulDiv" rv32imMulDivFns
#guard checkSvOk "rv32im_core_step" (rv32imCore.step _ _)
#guard checkSvOk "rv32im_fwd_core_step" (rv32imFwdCore.step _ _)

#guard
  let cpp := EmitCpp.ppSeqCpp17Driver rv32imCore [mkCoreIn (encodeMulDiv .mul 2#5 1#5 3#5) false]
  (cpp.splitOn "rv32im_core_step").length > 1 && (cpp.splitOn "`error").length == 1

/-! ## 5. Kernel `#assert_std3` Axiom Audits (`<= std3`, `0` unsafe) -/

-- `Rv32im.Isa`
#assert_std3 mulDivOp_ofBv_toBv
#assert_std3 mulDivOp_toBv_ofBv
#assert_std3 mulDivOp_isDivRem_eq_bit2
#assert_std3 mul_eq_low32_mul64_unsigned
#assert_std3 mul_eq_low32_mul64_signed
#assert_std3 mulhu_eq_nat_div
#assert_std3 div_by_zero
#assert_std3 divu_by_zero
#assert_std3 rem_by_zero
#assert_std3 remu_by_zero
#assert_std3 div_overflow_int_min
#assert_std3 rem_overflow_int_min
#assert_std3 divu_remu_identity
#assert_std3 div_rem_identity
#assert_std3 decodeRv32im_encodeMulDiv
#assert_std3 rv32imStep_nonMulDiv_eq_rv32i
#assert_std3 rv32imStepWithRst_nonMulDiv_eq_rv32i
#assert_std3 rv32imRunTrace_rv32i_compat
#assert_std3 rv32imStep_preserves_wf
#assert_std3 rv32imStepWithRst_preserves_wf
#assert_std3 rv32imRunTrace_preserves_wf

-- `Rv32im.MulDiv`
#assert_std3 rv32imMulDivInTy_wf
#assert_std3 rv32imMulU64Fns_wf
#assert_std3 rv32imMulFns_wf
#assert_std3 rv32imDivFns_wf
#assert_std3 rv32imMulDivFns_wf
#assert_std3 rv32imMulU64Fns_equiv_spec
#assert_std3 rv32imMulBody_equiv_spec
#assert_std3 rv32imMulFns_equiv_spec
#assert_std3 udiv32LoopPure_32_spec
#assert_std3 rv32imDivBody_equiv_spec
#assert_std3 rv32imDivFns_equiv_spec
#assert_std3 rv32imMulDivBody_equiv_spec
#assert_std3 rv32imMulDivBody_equiv_ofBv
#assert_std3 rv32imMulDivFns_equiv_spec
#assert_std3 rv32imMulDivFns_equiv_ofBv

-- `Rv32im.Cpu`
#assert_std3 rv32imMDecOutTy_wf
#assert_std3 rv32imDecOutTy_wf
#assert_std3 rv32imMDecFns_wf
#assert_std3 rv32imDecodeFns_wf
#assert_std3 rv32imCore_wf
#assert_std3 rv32imFwdCore_wf
#assert_std3 rv32imMDecWordNetlist_wf
#assert_std3 rv32imDecodeWordNetlist_wf
#assert_std3 rv32imMulDivWordNetlist_wf
#assert_std3 rv32imCoreWordNetlist_wf
#assert_std3 rv32imFwdCoreWordNetlist_wf
#assert_std3 rv32imMDecBody_equiv_spec
#assert_std3 rv32imMDecFns_equiv_spec
#assert_std3 rv32imDecodeFns_equiv_spec

-- `Rv32im.Refinement`
#assert_std3 rv32imCore_step_equiv_spec
#assert_std3 rv32imCore_runTrace_equiv_spec
#assert_std3 rv32imCore_x0_invariant
#assert_std3 rv32imCore_rv32i_backward_compat
#assert_std3 rv32imFwdCore_nop_equiv_core
#assert_std3 rv32imFwdCore_bypass_equiv
#assert_std3 rv32imMulDivWordNetlist_refines_isa
#assert_std3 rv32imDecodeWordNetlist_refines_isa
#assert_std3 rv32imCoreWordNetlist_refines_isa_step
#assert_std3 rv32imCoreWordNetlist_refines_isa_trace
#assert_std3 rv32imCoreWordNetlist_x0_safe
#assert_std3 rv32imMDec_eq_netlist
#assert_std3 rv32imMulU64_eq_of_arisca
#assert_std3 rv32imMulDiv_eq_of_ariscaMiter
#assert_std3 rv32imCore_traceEquiv_netlist

end LeanQbeTest.T.QuartzRv32imTest
