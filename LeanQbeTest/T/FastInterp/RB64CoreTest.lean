/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbeTest.T.Common.MemFixtures
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64-PR0 Core Conformance, Lowering Parity, Compiler & Axiom Tests

Validates:
1. RV64I/Zbb conformance, `*zw` zero-extension, `srlzw`/`srlizw` canonical-operand traps, and
   `sraizw` hot-tier lowering (`0` cold escapes).
2. 1:1 FI division intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`).
3. Analysis-free lowering windows (`W2`, `W2'`, `W2''`, `W3`, `W4`), `Prog.privOk`, and safe
   window-free fallback when `privOk = false`.
4. Direct `QbeToRB64.compileModule` → `RB64.compileVM` parity vs legacy `FastInterp.compile` on
   `collatzFiMod` and a multi-op QBE test module (`dirtyOk == true`, `checkPacked == true`).
5. `<= std3` axiom audit on `RB64.SemLemmas` and `RB64.Statements.rb64_verifiedModSpec_of`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64CoreTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64
open LeanQbeTest.T.Common.MemFixtures

private def runRB64 (P : RB64.Prog) (entry : String) (args : List UInt64)
    (m : Mem 64 := emptyMem) (fuel : Nat := 10000) : Option (List UInt64) :=
  match RB64.run P fuel (RB64.init P entry args m) with
  | .done rs _ => some rs
  | _ => none

private def runRB64Trap (P : RB64.Prog) (entry : String) (args : List UInt64)
    (m : Mem 64 := emptyMem) (fuel : Nat := 1000) : Bool :=
  match RB64.run P fuel (RB64.init P entry args m) with
  | .trap => true
  | _ => false

private def runFI (P : FastInterp.Prog) (entry : String) (args : List UInt64)
    (m : Mem 64 := emptyMem) (fuel : Nat := 10000) : Option (List UInt64) :=
  match FastInterp.AVM.run P fuel (FastInterp.AVM.init P entry args m) with
  | .done rs _ => some rs
  | _ => none

/-! ## 1. Zero-Extended `*zw` Ops, Canonical-Operand Contract, & Hot `sraizw` -/

#guard
  let P : RB64.Prog := {
    code := #[
      .movi 0 0xffffffff,
      .addizw 1 0 2,           -- 1 (zero-extended)
      .movi 2 0x80000000,
      .addzw 3 2 2,            -- 0
      .subzw 4 1 0,            -- 2
      .mulzw 5 2 4,            -- 0
      .sllizw 6 1 31,          -- 0x80000000
      .srlizw 7 6 30,          -- 2 (canonical input)
      .sraizw 8 6 31,          -- 0xffffffff (zero-extended)
      .sllzw 9 1 7,            -- 4
      .srlzw 10 6 4,           -- 0x20000000 (canonical input)
      .srazw 11 6 4,           -- 0xe0000000 (zero-extended)
      .sextb 12 0,             -- -1
      .sexth 13 0,             -- -1
      .sextw 14 6,             -- 0xffffffff80000000
      .zexth 15 12,            -- 0xffff
      .zextw 16 14,            -- 0x80000000
      .xor 0 1 3,
      .xor 0 0 4,
      .xor 0 0 5,
      .xor 0 0 6,
      .xor 0 0 8,
      .xor 0 0 9,
      .xor 0 0 10,
      .xor 0 0 11,
      .xor 0 0 12,
      .xor 0 0 13,
      .xor 0 0 14,
      .xor 0 0 15,
      .xor 0 0 16,
      .bret 0
    ]
    fns := #[RB64.FnInfo.ofSimple 0 31 0 1 17]
    fnNames := #["main"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && P.privOk && cp.isReady &&
      runRB64 P "main" [] == some [0xffffffffbfff0007] &&
      runFI cp.lir "main" [] == runRB64 P "main" [] &&
      runFI cp.optLir "main" [] == runRB64 P "main" []

-- `sraizw` lowers to hot secondary + primary ops (zero cold escapes in `packProg`).
#guard
  let P : RB64.Prog := {
    code := #[
      .movi 0 0x80000000,
      .sraizw 1 0 4,
      .bret 1
    ]
    fns := #[RB64.FnInfo.ofSimple 0 3 0 1 2]
    fnNames := #["sraizw_hot"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    cp.isReady && cp.coldCount == 0 &&
      runRB64 P "sraizw_hot" [] == some [0xf8000000] &&
      runFI cp.optLir "sraizw_hot" [] == some [0xf8000000]

-- Canonical-operand trap contract on `srlzw` and `srlizw` (`a = 0x1_0000_0000` traps).
#guard
  let pImm : RB64.Prog := {
    code := #[.movi 0 0x100000000, .srlizw 1 0 1, .bret 1]
    fns := #[RB64.FnInfo.ofSimple 0 3 0 1 2]
    fnNames := #["t"]
  }
  let pReg : RB64.Prog := {
    code := #[.movi 0 0x100000000, .movi 1 1, .srlzw 2 0 1, .bret 2]
    fns := #[RB64.FnInfo.ofSimple 0 4 0 1 3]
    fnNames := #["t"]
  }
  pImm.wf && pReg.wf && runRB64Trap pImm "t" [] && runRB64Trap pReg "t" []

/-! ## 2. 1:1 FI Division Intrinsics & Zbb Bitmanip Conformance -/

#guard
  let P : RB64.Prog := {
    code := #[
      .movi 0 42,
      .movi 1 5,
      .movi 2 0,
      .movi 3 0x8000000000000000,
      .movi 4 0xffffffffffffffff,
      .movi 5 0x80,           -- -128 in i8
      .movi 6 0xff,           -- -1 in i8
      .udivt 7 0 1,           -- 8
      .uremt 8 0 1,           -- 2
      .sdivt 9 0 1 0 mask64,  -- 8
      .sremt 10 0 1 0 mask64, -- 2
      .udivz 11 0 2,          -- 0
      .sdivz 12 3 4 0 mask64, -- INT64_MIN
      .sdivz 13 5 6 56 0xff,  -- 0x80 (i8 intMin / -1)
      .sdivz 14 5 2 56 0xff,  -- 0 (i8 / 0)
      .bret 7
    ]
    fns := #[RB64.FnInfo.ofSimple 0 16 0 8 15]
    fnNames := #["div_ok"]
  }
  let pTrap0 : RB64.Prog := {
    code := #[.movi 0 42, .movi 1 0, .udivt 2 0 1, .bret 2]
    fns := #[RB64.FnInfo.ofSimple 0 4 0 1 3]
    fnNames := #["t"]
  }
  let pTrapOvf : RB64.Prog := {
    code := #[
      .movi 0 0x8000000000000000,
      .movi 1 0xffffffffffffffff,
      .sdivt 2 0 1 0 mask64,
      .bret 2
    ]
    fns := #[RB64.FnInfo.ofSimple 0 4 0 1 3]
    fnNames := #["t"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    cp.isReady &&
      runRB64 P "div_ok" [] == some [8, 2, 8, 2, 0, 0x8000000000000000, 0x80, 0] &&
      runFI cp.lir "div_ok" [] == runRB64 P "div_ok" [] &&
      runFI cp.optLir "div_ok" [] == runRB64 P "div_ok" [] &&
      runRB64Trap pTrap0 "t" [] && runRB64Trap pTrapOvf "t" []

#guard
  let P : RB64.Prog := {
    code := #[
      .movi 0 0x0123456789abcdef,
      .movi 1 8,
      .movi 2 0,
      .clz 3 0,               -- 7
      .clz 4 2,               -- 64
      .ctz 5 1,               -- 3
      .ctz 6 2,               -- 64
      .cpop 7 0,              -- 32
      .rol 8 0 1,             -- 0x23456789abcdef01
      .ror 9 8 1,             -- 0x0123456789abcdef
      .rori 10 0 8,           -- 0xef0123456789abcd
      .rev8 11 0,             -- 0xefcdab8967452301
      .bret 3
    ]
    fns := #[RB64.FnInfo.ofSimple 0 13 0 9 12]
    fnNames := #["zbb"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    cp.isReady &&
      runRB64 P "zbb" [] ==
        some [7, 64, 3, 64, 32, 0x23456789abcdef01, 0x0123456789abcdef,
              0xef0123456789abcd, 0xefcdab8967452301] &&
      runFI cp.lir "zbb" [] == runRB64 P "zbb" [] &&
      runFI cp.optLir "zbb" [] == runRB64 P "zbb" []

/-! ## 3. Memory, Branches, `bcall`/`bret`, Intrinsics, & Lowering Windows (`W2..W4`) -/

#guard
  let m0 := seedMemRange 0x1000#64 32 0
  let P : RB64.Prog := {
    code := #[
      .movi 0 0x1000,
      .movi 1 0x80,
      .sb 1 0 0,
      .movi 2 0x8001,
      .sh 2 0 2,              -- disp != 0 uses scratch slot
      .movi 3 0x80000002,
      .sw 3 0 4,
      .movi 4 0xfedcba9876543210,
      .sd 4 0 8,
      .lb 5 0 0,
      .lbu 6 0 0,
      .lh 7 0 2,
      .lhu 8 0 2,
      .lw 9 0 4,
      .lwu 10 0 4,
      .ld 11 0 8,
      .blt 5 6 18,            -- -128 <s 128 taken (uses scratch slot)
      .trap,
      .bge 6 5 20,            -- 128 >=s -128 taken
      .trap,
      .bltu 6 5 22,
      .trap,
      .bgeu 5 6 24,
      .trap,
      .bret 5
    ]
    fns := #[⟨0, 25, 0, 7, 13, 12⟩]
    fnNames := #["mem_br"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && P.privOk && cp.isReady &&
      runRB64 P "mem_br" [] m0 ==
        some [0xffffffffffffff80, 0x80, 0xffffffffffff8001, 0x8001,
              0xffffffff80000002, 0x80000002, 0xfedcba9876543210] &&
      runFI cp.lir "mem_br" [] m0 == runRB64 P "mem_br" [] m0 &&
      runFI cp.optLir "mem_br" [] m0 == runRB64 P "mem_br" [] m0

-- Exercises all 5 lowering window families (`W2`, `W2'`, `W2''`, `W3`, `W4`) and checks
-- exact `WindowStats` counts + `privOk` + `dirtyOk` + parity.
#guard
  let P : RB64.Prog := {
    code := #[
      -- inputs: slot 0 = 0xfe (-2 as i8), slot 1 = 5
      -- W2 (2-op): sextb + slti -> cmpI 6
      .sextb 2 0,
      .slti 2 2 0,                -- (-2 <s 0) = 1
      -- W2 (3-op): sextb + slti + xori 1 -> cmpI 9
      .sextb 3 0,
      .slti 3 3 0,
      .xori 3 3 1,                -- (-2 >=s 0) = 0
      -- W2' (3-op): sextb + sextb(priv=10) + slt -> cmp 6
      .sextb 4 0,
      .sextb 10 1,
      .slt 4 4 10,                -- (-2 <s 5) = 1
      -- W2' (4-op): sextb + sextb(priv=10) + slt + xori 1 -> cmp 9
      .sextb 5 1,
      .sextb 10 0,
      .slt 5 5 10,
      .xori 5 5 1,                -- (5 >=s -2) = 1
      -- W3: sltu + xori 1 -> cmp 5
      .sltu 6 1 0,
      .xori 6 6 1,                -- (5 >=u 0xfe) = 0
      -- W4: clz + addi (-32), ori (1<<8) + ctz, rev8 + srli 48
      .clz 7 1,
      .addi 7 7 (0 - 32),         -- clz32(5) = 29
      .ori 8 1 256,
      .ctz 8 8,                   -- ctz8(5) = 0
      .rev8 9 0,
      .srli 9 9 48,               -- bswap16(0x00fe) = 0xfe00
      -- W2'' (3-op): sextb(priv=10) + sextb(priv=11) + blt -> cmp 6 + jnz
      .sextb 10 0,
      .sextb 11 1,
      .blt 10 11 24,
      .trap,
      .bret 2
    ]
    fns := #[⟨0, 25, 2, 8, 12, 10⟩]
    fnNames := #["wins"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && P.privOk && cp.isReady &&
      cp.windowStats.w2 == 2 &&
      cp.windowStats.w2p == 2 &&
      cp.windowStats.w2pp == 1 &&
      cp.windowStats.w3 == 1 &&
      cp.windowStats.w4 == 3 &&
      runRB64 P "wins" [0xfe, 5] == some [1, 0, 1, 1, 0, 29, 0, 0xfe00] &&
      runFI cp.lir "wins" [0xfe, 5] == runRB64 P "wins" [0xfe, 5] &&
      runFI cp.optLir "wins" [0xfe, 5] == runRB64 P "wins" [0xfe, 5]

-- Window-free fallback when `privOk = false` remains sound and produces exact results.
#guard
  let P : RB64.Prog := {
    code := #[
      .movi 1 40,
      .addi 1 1 2,
      .blt 0 1 4,
      .trap,
      .bret 1
    ]
    -- privBase = 1, but slot 1 is used outside any window -> privOk = false!
    fns := #[⟨0, 5, 1, 1, 2, 1⟩]
    fnNames := #["fallback"]
  }
  match RB64.lower P with
  | .error _ => false
  | .ok lir =>
    P.wf && P.closed && !(P.privOk) && lir.wf &&
      runRB64 P "fallback" [10] == some [42] &&
      runFI lir "fallback" [10] == some [42]

/-! ## 4. End-to-End `QbeToRB64.compileModule` → `RB64.compileVM` vs Legacy `FastInterp.compile` -/

#guard
  match QbeToRB64.compileModule LeanQbe.T.Examples.FastInterp.collatzFiMod,
        FastInterp.compile LeanQbe.T.Examples.FastInterp.collatzFiMod with
  | .ok R, .ok leg =>
    match RB64.compileVM R with
    | .error _ => false
    | .ok cp =>
      let mCol := baToMem64 (frameToHi [27, 200])
      let args : List UInt64 := [0, 16, 16, 0, 16, 0]
      let parCompOk := match QbeToRB64.compileModulePar
          LeanQbe.T.Examples.FastInterp.collatzFiMod 4 1 with
        | .ok R' => R' == R
        | _ => false
      let parLowOk := match RB64.lowerPar R 4 1 with
        | .ok lir' => lir' == cp.lir
        | _ => false
      R.wf && R.closed && R.privOk && cp.isReady && parCompOk && parLowOk &&
        runRB64 R "collatz_check" [27, 200] == some [1] &&
        runFI cp.lir "collatz_check" [27, 200] == runFI leg "collatz_check" [27, 200] &&
        runFI cp.optLir "collatz_check" [27, 200] == runFI leg "collatz_check" [27, 200] &&
        runRB64 R "collatz_fi" args mCol == some [1] &&
        runFI cp.lir "collatz_fi" args mCol == runFI leg "collatz_fi" args mCol &&
        runFI cp.optLir "collatz_fi" args mCol == runFI leg "collatz_fi" args mCol
  | _, _ => false

/-- Multi-op QBE module testing wide ops (`addc`, `subb`, `umulw`, `smulw`), `sdiv0 8/32/64`,
`udiv`/`urem`, `rotl`/`rotr` (16/64), `bswap`/`clz`/`ctz`/`popcnt`, signed sub-64 cmp, and
`.bool` load/store against legacy `FastInterp.compile`. -/
private def rb64ParityMod : Module :=
  let fArith : Fn := {
    name := "arith_mix"
    as := [i64, i64, i32, i32, .bits 8, .bits 8, .bits 16, i64]
    rs := [i64]
    body := fun _ _ (a64, b64, a32, b32, a8, b8, a16, ptr, ()) =>
      .let_ (op2 (.sdiv0 8) (.var a8) (.var b8)) fun (d8, ()) =>
      .let_ (op2 (.sdiv0 32) (.var a32) (.var b32)) fun (d32, ()) =>
      .let_ (op2 (.udiv 64) (.var a64) (.var b64)) fun (u64, ()) =>
      .let_ (op2 (.urem 64) (.var a64) (.var b64)) fun (r64, ()) =>
      .let_ (op2 (.smulw 32) (.var a32) (.var b32)) fun (smlo, smhi, ()) =>
      .let_ (op2 (.umulw 16) (.var a16) (.imm (3#16))) fun (umlo, umhi, ()) =>
      .let_ (op3 (.addc 16) (.var umlo) (.var umhi) (.imm true)) fun (acSum, acC, ()) =>
      .let_ (op2 (.rotl (.bits 16)) (.var acSum) (.imm (5#16))) fun (rl16, ()) =>
      .let_ (op2 (.rotr (.bits 64)) (.var a64) (.imm (7#64))) fun (rr64, ()) =>
      .let_ (op1 (.bswap (.bits 16)) (.var rl16)) fun (bs16, ()) =>
      .let_ (op1 (.clz 16) (.var bs16)) fun (cl16, ()) =>
      .let_ (op1 (.ctz 16) (.var bs16)) fun (ct16, ()) =>
      .let_ (op2 (.cmp .sge (.bits 8)) (.var a8) (.var b8)) fun (cmp8, ()) =>
      .store (.var cmp8) (.var ptr) <|
      .load .bool (.var ptr) fun lb =>
      .let_ (op1 (.ofBool 64) (.var lb)) fun (lb64, ()) =>
      .let_ (op1 (.zext 8 64) (.var d8)) fun (d8e, ()) =>
      .let_ (op1 (.zext 32 64) (.var d32)) fun (d32e, ()) =>
      .let_ (op1 (.zext 32 64) (.var smlo)) fun (smloe, ()) =>
      .let_ (op1 (.zext 32 64) (.var smhi)) fun (smhie, ()) =>
      .let_ (op1 (.zext 16 64) (.var cl16)) fun (cl16e, ()) =>
      .let_ (op1 (.zext 16 64) (.var ct16)) fun (ct16e, ()) =>
      .let_ (op1 (.ofBool 64) (.var acC)) fun (acCe, ()) =>
      .let_ (op2 (.xor i64) (.var u64) (.var r64)) fun (t0, ()) =>
      .let_ (op2 (.xor i64) (.var t0) (.var d8e)) fun (t1, ()) =>
      .let_ (op2 (.xor i64) (.var t1) (.var d32e)) fun (t2, ()) =>
      .let_ (op2 (.xor i64) (.var t2) (.var smloe)) fun (t3, ()) =>
      .let_ (op2 (.xor i64) (.var t3) (.var smhie)) fun (t4, ()) =>
      .let_ (op2 (.xor i64) (.var t4) (.var rr64)) fun (t5, ()) =>
      .let_ (op2 (.xor i64) (.var t5) (.var cl16e)) fun (t6, ()) =>
      .let_ (op2 (.xor i64) (.var t6) (.var ct16e)) fun (t7, ()) =>
      .let_ (op2 (.xor i64) (.var t7) (.var acCe)) fun (t8, ()) =>
      .let_ (op2 (.add i64) (.var t8) (.var lb64)) fun (res, ()) =>
      .ret (.var res, ())
  }
  { fns := [fArith] }

#guard
  match QbeToRB64.compileModule rb64ParityMod, FastInterp.compile rb64ParityMod with
  | .ok R, .ok leg =>
    match RB64.compileVM R with
    | .error _ => false
    | .ok cp =>
      let m0 := seedMemRange 0x2000#64 16 0
      let args1 : List UInt64 := [1000, 7, 0xfffffff0, 0, 0x80, 0, 0x1234, 0x2000]
      let args2 : List UInt64 := [987654321, 13, 0x80000000, 0xffffffff, 0xfe, 5, 0xabcd, 0x2000]
      R.wf && R.closed && R.privOk && cp.isReady &&
        runRB64 R "arith_mix" args1 m0 == runFI leg "arith_mix" args1 m0 &&
        runFI cp.lir "arith_mix" args1 m0 == runFI leg "arith_mix" args1 m0 &&
        runFI cp.optLir "arith_mix" args1 m0 == runFI leg "arith_mix" args1 m0 &&
        runRB64 R "arith_mix" args2 m0 == runFI leg "arith_mix" args2 m0 &&
        runFI cp.lir "arith_mix" args2 m0 == runFI leg "arith_mix" args2 m0 &&
        runFI cp.optLir "arith_mix" args2 m0 == runFI leg "arith_mix" args2 m0
  | _, _ => false

/-! ## 5. `<= std3` Axiom Audit on PR0 Core Lemmas & Composition Theorem -/

#assert_std3 LeanQbe.T.FastInterp.RB64.run_done_mono
#assert_std3 LeanQbe.T.FastInterp.RB64.reachIn_trans
#assert_std3 LeanQbe.T.FastInterp.RB64.reachIn_run_done
#assert_std3 LeanQbe.T.FastInterp.RB64.codeSliceAt_append
#assert_std3 LeanQbe.T.FastInterp.RB64.prog_wf_fn_props
#assert_std3 LeanQbe.T.FastInterp.RB64.wfRange_getElem
#assert_std3 LeanQbe.T.FastInterp.RB64.closed_next_in_range
#assert_std3 LeanQbe.T.FastInterp.RB64.frameAgreeBelow_initFrame
#assert_std3 LeanQbe.T.FastInterp.RB64.rb64_verifiedModSpec_of

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.RB64.run_zero,
  ``LeanQbe.T.FastInterp.RB64.run_succ,
  ``LeanQbe.T.FastInterp.RB64.run_step_next,
  ``LeanQbe.T.FastInterp.RB64.run_step_done,
  ``LeanQbe.T.FastInterp.RB64.run_step_trap,
  ``LeanQbe.T.FastInterp.RB64.run_done_mono,
  ``LeanQbe.T.FastInterp.RB64.run_trap_mono,
  ``LeanQbe.T.FastInterp.RB64.reachIn_zero,
  ``LeanQbe.T.FastInterp.RB64.reachIn_step,
  ``LeanQbe.T.FastInterp.RB64.reachIn_trans,
  ``LeanQbe.T.FastInterp.RB64.reachIn_run_done,
  ``LeanQbe.T.FastInterp.RB64.codeSliceAt_cons,
  ``LeanQbe.T.FastInterp.RB64.codeSliceAt_append,
  ``LeanQbe.T.FastInterp.RB64.init_of_findFn,
  ``LeanQbe.T.FastInterp.RB64.prog_wf_fn_props,
  ``LeanQbe.T.FastInterp.RB64.prog_closed_fn,
  ``LeanQbe.T.FastInterp.RB64.wfRange_getElem,
  ``LeanQbe.T.FastInterp.RB64.closed_next_in_range,
  ``LeanQbe.T.FastInterp.RB64.frameAgreeBelow_frameGet,
  ``LeanQbe.T.FastInterp.RB64.frameAgreeBelow_frameSet_both,
  ``LeanQbe.T.FastInterp.RB64.frameAgreeBelow_frameSet_ge_left,
  ``LeanQbe.T.FastInterp.RB64.frameAgreeBelow_readSlice,
  ``LeanQbe.T.FastInterp.RB64.frameAgreeBelow_writeSlice,
  ``LeanQbe.T.FastInterp.RB64.frameAgreeBelow_initFrame,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_srlzw_ok,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_srlzw_trap,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_udivt,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_sdivz,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_bcall,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_bret_nil,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_bret_cons,
  ``LeanQbe.T.FastInterp.RB64.rb64_verifiedModSpec_of
]

end LeanQbeTest.T.FastInterp.RB64CoreTest
