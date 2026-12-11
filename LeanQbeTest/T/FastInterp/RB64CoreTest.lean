/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.RB64.ToFILemmas
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbeTest.T.Common.MemFixtures
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64-PR0 Core Conformance, Lowering Parity, Compiler & Axiom Tests

Validates:
1. RV64I/Zbb conformance, `*zw` zero-extension, total `srlzw`, and RV64 `sraiw`
   (`0` cold escapes).
2. 1:1 FI division intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`) with typed
   `RB64.Width` tags (`w8 | w16 | w32 | w64`).
3. Analysis-free lowering windows (`W2`, `W3`, `W4`) and 1:1 `lhu`/`sh` (`disp = 0`).
4. Direct `QbeToRB64.compileModule` → `RB64.compileVM` parity vs legacy `FastInterp.compile` on
   `collatzFiMod` and a multi-op QBE test module (`checkPacked == true`).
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

/-! ## 1. Zero-Extended `*zw` Ops, Total `srlzw`, & RV64 `sraiw` -/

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
      .srli 7 6 30,            -- 2
      .sraiw 8 6 31,           -- 0xffffffffffffffff
      .zextw 8 8,              -- 0xffffffff (zero-extended)
      .sllzw 9 1 7,            -- 4
      .srlzw 10 6 4,           -- 0x20000000
      .srazw 11 6 4,           -- 0xe0000000 (zero-extended)
      .sextb 12 0,             -- -1
      .sexth 13 0,             -- -1
      .sextw 14 6,             -- 0xffffffff80000000
      .andi 15 12 0xffff,      -- 0xffff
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
    fns := #[RB64.FnInfo.ofSimple 0 32 0 1 17]
    fnNames := #["main"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && cp.isReady &&
      runRB64 P "main" [] == some [0xffffffffbfff0007] &&
      runFI cp.lir "main" [] == runRB64 P "main" [] &&
      runFI cp.optLir "main" [] == runRB64 P "main" []

-- `sraiw` + `zextw` lowers 1:1 with zero cold escapes in `packProg`.
#guard
  let P : RB64.Prog := {
    code := #[
      .movi 0 0x80000000,
      .sraiw 1 0 4,
      .zextw 2 1,
      .bret 1
    ]
    fns := #[RB64.FnInfo.ofSimple 0 4 0 2 3]
    fnNames := #["sraiw_hot"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    cp.isReady && cp.coldCount == 0 &&
      runRB64 P "sraiw_hot" [] == some [0xfffffffff8000000, 0xf8000000] &&
      runFI cp.lir "sraiw_hot" [] == some [0xfffffffff8000000, 0xf8000000] &&
      runFI cp.optLir "sraiw_hot" [] == some [0xfffffffff8000000, 0xf8000000]

-- `srlzw` is total (`a >>> (b &&& 31)` — no trap on non-zero upper 32 bits).
#guard
  let pReg : RB64.Prog := {
    code := #[.movi 0 0x100000000, .movi 1 1, .srlzw 2 0 1, .bret 2]
    fns := #[RB64.FnInfo.ofSimple 0 4 0 1 3]
    fnNames := #["t"]
  }
  match RB64.compileVM pReg with
  | .error _ => false
  | .ok cp =>
    pReg.wf && pReg.closed && cp.isReady &&
      runRB64 pReg "t" [] == some [0x80000000] &&
      runFI cp.lir "t" [] == some [0x80000000] &&
      runFI cp.optLir "t" [] == some [0x80000000]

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
      .sdivt 9 0 1 .w64,      -- 8
      .sremt 10 0 1 .w64,     -- 2
      .udivz 11 0 2,          -- 0
      .sdivz 12 3 4 .w64,     -- INT64_MIN
      .sdivz 13 5 6 .w8,      -- 0x80 (i8 intMin / -1)
      .sdivz 14 5 2 .w8,      -- 0 (i8 / 0)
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
      .sdivt 2 0 1 .w64,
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
      .addi 12 0 2,           -- 0x1002 for disp=0 sh/lhu
      .movi 1 0x80,
      .sb 1 0 0,
      .movi 2 0x8001,
      .sh 2 12 0,
      .movi 3 0x80000002,
      .sw 3 0 4,
      .movi 4 0xfedcba9876543210,
      .sd 4 0 8,
      .lbu 5 0 0,
      .lhu 6 12 0,
      .lwu 7 0 4,
      .ld 8 0 8,
      .bltu 5 6 16,           -- 0x80 <u 0x8001 taken
      .trap,
      .bgeu 6 5 18,           -- 0x8001 >=u 0x80 taken
      .trap,
      .bret 5
    ]
    fns := #[RB64.FnInfo.ofSimple 0 19 0 4 13]
    fnNames := #["mem_br"]
  }
  let pBadSh : RB64.Prog := {
    code := #[.sh 0 1 2, .bret 0]
    fns := #[RB64.FnInfo.ofSimple 0 2 2 1 2]
    fnNames := #["bad_sh"]
  }
  let pBadLhu : RB64.Prog := {
    code := #[.lhu 0 1 2, .bret 0]
    fns := #[RB64.FnInfo.ofSimple 0 2 2 1 2]
    fnNames := #["bad_lhu"]
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && !(pBadSh.wf) && !(pBadLhu.wf) && cp.isReady &&
      runRB64 P "mem_br" [] m0 == some [0x80, 0x8001, 0x80000002, 0xfedcba9876543210] &&
      runFI cp.lir "mem_br" [] m0 == runRB64 P "mem_br" [] m0 &&
      runFI cp.optLir "mem_br" [] m0 == runRB64 P "mem_br" [] m0

-- Exercises unified 4-family `OptOp` (`cmp`, `cmpi`, `subi`, `clzw`, `ctzw`, `bswapw`),
-- `FbrOp` (`jeqi`, `jnei`, `jtst`, `jntst`, `jsgt8`, `jslt8`, `incjlt`), `canon` + `fromFI?`
-- round-trip and exact `toFI` parity.
#guard
  let P : RB64.Prog := {
    code := #[
      -- inputs: slot 0 = 0xfe (-2 as i8), slot 1 = 5
      .opt (.cmpi 6 2 0 0 .w8),   -- (-2 <s 0) = 1
      .opt (.cmpi 9 3 0 0 .w8),   -- (-2 >=s 0) = 0
      .opt (.cmp 5 4 1 0 .w64),   -- (5 >=u 0xfe) = 0
      .opt (.clzw 5 1 32),        -- clz32(5) = 29
      .opt (.ctzw 6 1 8),         -- ctz8(5) = 0
      .opt (.bswapw 7 0 48),      -- bswap16(0x00fe) = 0xfe00
      .fbr (.jnei 1 0 8),         -- 5 != 0 taken (allows imm == 0 per A3!)
      .trap,
      .fbr (.jeqi 1 5 10),        -- 5 == 5 taken
      .trap,
      .bret 2
    ]
    fns := #[RB64.FnInfo.ofSimple 0 11 2 6 8]
    fnNames := #["opt_fbr"]
  }
  let canonCheck := P.canon &&
    P.code.all (fun i => RB64.Instr.fromFI? i.toFI == some i) &&
    !(RB64.Instr.canon (.fbr (.jeqi 0 0 0))) &&
    RB64.Instr.canon (.fbr (.jnei 0 0 0)) &&
    !(RB64.Instr.canon (.opt (.clzw 0 0 0))) &&
    !(RB64.Instr.canon (.opt (.ctzw 0 0 64))) &&
    !(RB64.Instr.canon (.opt (.bswapw 0 0 0)))
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && canonCheck && cp.isReady &&
      runRB64 P "opt_fbr" [0xfe, 5] == some [1, 0, 0, 29, 0, 0xfe00] &&
      runFI cp.lir "opt_fbr" [0xfe, 5] == runRB64 P "opt_fbr" [0xfe, 5] &&
      runFI cp.optLir "opt_fbr" [0xfe, 5] == runRB64 P "opt_fbr" [0xfe, 5]

/-! ## 4. End-to-End `QbeToRB64.compileModule` → `RB64.compileVM` vs `FlatInterp` Reference -/

#guard
  match QbeToRB64.compileModule LeanQbe.T.Examples.FastInterp.collatzFiMod with
  | .ok R =>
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
      let specCollatz := match interpModule LeanQbe.T.Examples.FastInterp.collatzFiMod 10000
          "collatz_check" [i64, i64] [i64] (27#64, 200#64, ()) emptyMem with
        | .ok r _ => some (encTup r)
        | _ => none
      let specFi := match interpModule LeanQbe.T.Examples.FastInterp.collatzFiMod 10000
          "collatz_fi" [i64, i64, i64, i64, i64, i64] [i64]
          (0#64, 16#64, 16#64, 0#64, 16#64, 0#64, ()) mCol with
        | .ok r _ => some (encTup r)
        | _ => none
      R.wf && R.closed && cp.isReady && parCompOk && parLowOk &&
        specCollatz == some [1] &&
        runRB64 R "collatz_check" [27, 200] == specCollatz &&
        runFI cp.lir "collatz_check" [27, 200] == specCollatz &&
        runFI cp.optLir "collatz_check" [27, 200] == specCollatz &&
        specFi == some [1] &&
        runRB64 R "collatz_fi" args mCol == specFi &&
        runFI cp.lir "collatz_fi" args mCol == specFi &&
        runFI cp.optLir "collatz_fi" args mCol == specFi
  | _ => false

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
  match QbeToRB64.compileModule rb64ParityMod with
  | .ok R =>
    match RB64.compileVM R with
    | .error _ => false
    | .ok cp =>
      let m0 := seedMemRange 0x2000#64 16 0
      let asTy : List Ty := [i64, i64, i32, i32, .bits 8, .bits 8, .bits 16, i64]
      let args1T : Tup Val asTy :=
        (1000#64, 7#64, 0xfffffff0#32, 0#32, 0x80#8, 0#8, 0x1234#16, 0x2000#64, ())
      let args2T : Tup Val asTy :=
        (987654321#64, 13#64, 0x80000000#32, 0xffffffff#32, 0xfe#8, 5#8, 0xabcd#16, 0x2000#64, ())
      let args1 : List UInt64 := [1000, 7, 0xfffffff0, 0, 0x80, 0, 0x1234, 0x2000]
      let args2 : List UInt64 := [987654321, 13, 0x80000000, 0xffffffff, 0xfe, 5, 0xabcd, 0x2000]
      let spec1 := match interpModule rb64ParityMod 10000 "arith_mix" asTy [i64] args1T m0 with
        | .ok r _ => some (encTup r)
        | _ => none
      let spec2 := match interpModule rb64ParityMod 10000 "arith_mix" asTy [i64] args2T m0 with
        | .ok r _ => some (encTup r)
        | _ => none
      R.wf && R.closed && cp.isReady && spec1.isSome && spec2.isSome &&
        runRB64 R "arith_mix" args1 m0 == spec1 &&
        runFI cp.lir "arith_mix" args1 m0 == spec1 &&
        runFI cp.optLir "arith_mix" args1 m0 == spec1 &&
        runRB64 R "arith_mix" args2 m0 == spec2 &&
        runFI cp.lir "arith_mix" args2 m0 == spec2 &&
        runFI cp.optLir "arith_mix" args2 m0 == spec2
  | _ => false

/-- Post-`exp/ir-next` `IC-3` `.callTable` (opcode `131`) & `QbeToRB64.compileFlat` end-to-end
verification through native `RB64.compileVM` (`slotAlloc ≫ optProg (checkProgOpt) ≫ Prog.toFI ≫
packProg ≫ checkPacked`). -/
private def rb64CallTableMod : Module :=
  let fAdd : Fn := {
    name := "ct_add", as := [i64, i64], rs := [i64]
    body := fun _ _ (a, b, ()) =>
      .let_ (op2 (.add i64) (.var a) (.var b)) fun (s, ()) => .ret (.var s, ())
  }
  let fSub : Fn := {
    name := "ct_sub", as := [i64, i64], rs := [i64]
    body := fun _ _ (a, b, ()) =>
      .let_ (op2 (.sub i64) (.var a) (.var b)) fun (s, ()) => .ret (.var s, ())
  }
  let tbl : CallTable := { name := "arith_tbl", targets := ["ct_add", "ct_sub"] }
  let fDisp : Fn := {
    name := "ct_dispatch", as := [i32, i64, i64], rs := [i64]
    body := fun _ _ (idx, a, b, ()) =>
      .callTable tbl (as := [i64, i64]) (bs := [i64]) (.var idx) (.var a, .var b, ())
        fun (r, ()) => .ret (.var r, ())
  }
  { fns := [fAdd, fSub, fDisp] }

#guard
  let flatFns := rb64CallTableMod.fns.map fnToTFlatFn
  match QbeToRB64.compileModule rb64CallTableMod, QbeToRB64.compileFlat [] flatFns with
  | .ok R, .ok Rflat =>
    match RB64.compileVM R with
    | .error _ => false
    | .ok cp =>
      R.wf && R.closed && R == Rflat && R.callTables == #[#[0, 1]] &&
        cp.isReady && cp.optLir.callTables == #[#[0, 1]] &&
        runRB64 R "ct_dispatch" [0, 30, 12] == some [42] &&
        runRB64 R "ct_dispatch" [1, 30, 12] == some [18] &&
        runRB64Trap R "ct_dispatch" [2, 30, 12] &&
        runFI cp.optLir "ct_dispatch" [0, 30, 12] == some [42] &&
        runFI cp.optLir "ct_dispatch" [1, 30, 12] == some [18]
  | _, _ => false

-- Post-`exp/ir-next` `SA-3` `.stackAddr` (opcode `132`) + multi-frame `fnStackBytes`/`spInit`
-- isolation through native `RB64.compileVM` (`slotAlloc ≫ optProg (checkProgOpt) ≫ Prog.toFI ≫
-- packProg ≫ checkPacked`).
#guard
  let m0 := seedMemRange 0#64 0x100 0
  let P : RB64.Prog := {
    code := #[
      -- fn 0 (`inner`, slab 16B): stores `arg0 + 7` at `[sp + 0]`, loads back and returns it
      .core (.stackAddr 1 0),
      .core (.addi 2 0 7),
      .core (.sd 2 1 0),
      .core (.ld 3 1 0),
      .core (.bret 3),
      -- fn 1 (`outer`, slab 16B): stores `arg0` at `[sp + 0]`, calls `inner(arg0)`,
      -- reloads `[sp + 0]` and returns `reloaded + inner_res`
      .core (.stackAddr 1 0),
      .core (.sd 0 1 0),
      .core (.mov 2 0),
      .core (.bcall 0 2 3),
      .core (.ld 4 1 0),
      .core (.add 5 4 3),
      .core (.bret 5)
    ]
    fns := #[RB64.FnInfo.ofSimple 0 5 1 1 4, RB64.FnInfo.ofSimple 5 7 1 1 6]
    fnNames := #["inner", "outer"]
    fnStackBytes := #[16, 16]
    spInit := 0x100
  }
  match RB64.compileVM P with
  | .error _ => false
  | .ok cp =>
    P.wf && P.closed && P.stackActive && cp.isReady &&
      cp.optLir.stackActive && cp.optLir.fnStackBytes == #[16, 16] && cp.optLir.spInit == 0x100 &&
      runRB64 P "outer" [10] m0 == some [27] &&
      runFI cp.lir "outer" [10] m0 == some [27] &&
      runFI cp.optLir "outer" [10] m0 == some [27]

/-! ## 5. `<= std3` Axiom Audit on PR0 Core Lemmas & Composition Theorem -/

#assert_std3 LeanQbe.T.FastInterp.RB64.run_done_mono
#assert_std3 LeanQbe.T.FastInterp.RB64.reachIn_trans
#assert_std3 LeanQbe.T.FastInterp.RB64.reachIn_run_done
#assert_std3 LeanQbe.T.FastInterp.RB64.codeSliceAt_append
#assert_std3 LeanQbe.T.FastInterp.RB64.prog_wf_fn_props
#assert_std3 LeanQbe.T.FastInterp.RB64.wfRange_getElem
#assert_std3 LeanQbe.T.FastInterp.RB64.closed_next_in_range
#assert_std3 LeanQbe.T.FastInterp.RB64.rb64_verifiedModSpec_of
#assert_std3 LeanQbe.T.FastInterp.RB64.prog_toFI_wf
#assert_std3 LeanQbe.T.FastInterp.RB64.prog_toFI_closed
#assert_std3 LeanQbe.T.FastInterp.RB64.toFI_execIns
#assert_std3 LeanQbe.T.FastInterp.RB64.toFI_run_eq
#assert_std3 LeanQbe.T.FastInterp.RB64.toFI_injective_on_canon
#assert_std3 LeanQbe.T.FastInterp.RB64.lower_shape
#assert_std3 LeanQbe.T.FastInterp.RB64.lower_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.lowerPar_eq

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
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_srlzw,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_sraiw,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_udivt,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_sdivz,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_bcall,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_bret_nil,
  ``LeanQbe.T.FastInterp.RB64.step_of_codeAt_bret_cons,
  ``LeanQbe.T.FastInterp.RB64.rb64_verifiedModSpec_of,
  ``LeanQbe.T.FastInterp.RB64.prog_toFI_wf,
  ``LeanQbe.T.FastInterp.RB64.prog_toFI_closed,
  ``LeanQbe.T.FastInterp.RB64.toFI_execIns,
  ``LeanQbe.T.FastInterp.RB64.toFI_run_eq,
  ``LeanQbe.T.FastInterp.RB64.toFI_injective_on_canon,
  ``LeanQbe.T.FastInterp.RB64.lower_shape,
  ``LeanQbe.T.FastInterp.RB64.lower_sound,
  ``LeanQbe.T.FastInterp.RB64.lowerPar_eq
]

end LeanQbeTest.T.FastInterp.RB64CoreTest
