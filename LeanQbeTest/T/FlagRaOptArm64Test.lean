module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.Arm64DirPreds
meta import Kraken.AArch64.Print

/-!
# Flag Fusion, Flag-Coloring Fixpoint & Per-Call Live-Range Splitting on AArch64

AArch64 twin of `LeanQbeTest.T.FlagRaOptTest` (x64), kept in its own module so the two targets'
Kraken ISAs are never co-imported. Every check compiles through the verified `Rega.lowerFn` via
`checkCompile` on `armTarget`:

1. Flag fusion over `GprIsa.cmpFlags`: all `240` `cmp` cases (`10` `CmpOp`s, `4` widths, `3`
   operand forms, `select`/`jnz` consumers) compile with zero `cset` (`CSINC`).
2. `Bignum` keeps compiling with no more `cset`s than before (`mul4x4`: `21`).
3. The `SpillFlags` fixpoint keeps `addcAfterUlt`/`addcAfterCmp`/`addcAfterSlt` compiling.
4. Per-call splitting: the `sel`-style cold-branch call leaves the fast path spill-free.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.FlagRaOptArm64Test

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.Arm64DirPreds

/-! ## 1. Flag fusion: `240` `cmp` cases, zero `cset` -/

#guard cmpCases.length == 240
#guard cmpCases.all fun f => armChk [f]
#guard (cmpCases.map fun f => countDirs isCsetDir (armCode [f])).sum == 0

/-! ## 2. `Bignum` keeps compiling without extra `cset`s -/

#guard armChk Examples.Bignum.mul4x4Module.fns
#guard countDirs isCsetDir (armCode Examples.Bignum.mul4x4Module.fns) ≤ 21
#guard armChk Examples.Bignum.addMod25519Module.fns && armChk Examples.Bignum.subMod25519Module.fns

/-! ## 3. `SpillFlags` fixpoint: no failed `adcx`/`adox` speculation -/

#guard armChk [addcAfter "addcAfterUlt" .ult]
#guard armChk [addcAfter "addcAfterCmp" .eq]
#guard armChk [addcAfter "addcAfterSlt" .slt]

/-! ## 4. Per-call splitting: cold-branch call, spill-free fast path -/

meta def selMid : Fn := selFn.mid armLegalTarget
meta def selHints : armIsa.Hints := Spill.hints armIsa selMid
meta def selTree : Live.Tree × List (Nat × Ty) × Nat × Nat × Nat × Trie Ty := Live.Tree.ofFn selMid

#guard armChk [slowFn, selFn]
#guard selHints.saved.isEmpty
#guard
  let cs := callIps selTree.1
  let ips := slotMoveIps selHints selTree.2.2.2.2.1
  cs.length == 1 && ips.length == 2 && ips.all fun ip => cs.any fun c => ip == c || ip == c + 1

/-! ## 5. `[base + disp]` addressing on AArch64 (`armSupportsAddrDisp`) -/

/-- Scaled positive offset (`+16` for `i32`/`i64`) is elided cleanly across `cmp` (`0 cset`). -/
meta def addrDispFn : Fn :=
  ⟨"addrDispArm64", [i64, i64], [i64], fun _ _ (p, y, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var p) (.var y)) fun (c, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 16)) fun (p1, ()) =>
    .load i32 (.var p1) fun a =>
    .let_ (op1 (.zext 32 64) (.var a)) fun (az, ()) =>
    .store (t := i64) (.var az) (.var p1) (
    .let_ (op3 (.select i64) (.var c) (.var p) (.var y)) fun (r, ()) =>
    .ret (.var r, ()))⟩

/-- Elided `add64 +24` across `call slow`: keeps `p` across the call and folds `[x, #24]`. -/
meta def addrCallFn : Fn :=
  ⟨"addrCallArm64", [i64, i64], [i64], fun _ _ (p, k, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 24)) fun (p1, ()) =>
    .call "slow" (as := [i64]) (bs := [i64]) (.var k, ()) fun (_r, ()) =>
    .load i64 (.var p1) fun x =>
    .ret (.var x, ())⟩

/-- Unaligned outside `LDUR` (`+260` for `i64`), negative outside `LDUR` (`sub 264`), and
out-of-range (`4096 * 8`) offsets must NOT be elided on Arm64 (would force `.X16` fallback inside
`armSetupAddr`). Small negative/unaligned offsets in `-256..255` are elided via `LDUR`/`STUR`. -/
meta def addrSkipArm64Fn : Fn :=
  ⟨"addrSkipArm64", [i64], [i64], fun _ _ (p, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 260)) fun (pUnalign, ()) =>
    .load i64 (.var pUnalign) fun a =>
    .let_ (op2 (.sub i64) (.var p) (.imm 264)) fun (pNeg, ()) =>
    .load i32 (.var pNeg) fun b =>
    .let_ (op2 (.add i64) (.var p) (.imm (BitVec.ofNat 64 (4096 * 8)))) fun (pOor, ()) =>
    .load i64 (.var pOor) fun c =>
    .let_ (op1 (.zext 32 64) (.var b)) fun (bz, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var bz)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var c)) fun (s2, ()) =>
    .ret (.var s2, ())⟩

#guard armChk [addrDispFn]
#guard countDirs isArmAddSubOrPoolDir (armCode [addrDispFn]) == 0
#guard countDirs isCsetDir (armCode [addrDispFn]) == 0
#guard armChk [slowFn, addrCallFn]
#guard (Fn.computeHints armIsa armLegalTarget addrCallFn).elide.getD 0 false == true
#guard armChk [addrSkipArm64Fn]
#guard (Fn.computeHints armIsa armLegalTarget addrSkipArm64Fn).elide.getD 0 false == false
#guard (Fn.computeHints armIsa armLegalTarget addrSkipArm64Fn).elide.getD 2 false == false
#guard (Fn.computeHints armIsa armLegalTarget addrSkipArm64Fn).elide.getD 4 false == false

/-! ## 6. `[base, idx, lsl #k]` scaled-index addressing (`armSupportsAddrIdx`) -/

/-- `(idx <<< 2) + base` and `base + (idx <<< 3)` are folded into `[xb, xm, lsl #2/#3]`. -/
meta def sibIdx64Fn : Fn :=
  ⟨"sibIdx64Arm64", [i64, i64, i64], [i64], fun _ _ (base, idx, y, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var idx) (.var y)) fun (c, ()) =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (off4, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var off4)) fun (p4, ()) =>
    .load i32 (.var p4) fun w =>
    .let_ (op1 (.zext 32 64) (.var w)) fun (wz, ()) =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (off8, ()) =>
    .let_ (op2 (.add i64) (.var off8) (.var base)) fun (p8, ()) =>
    .store (t := i64) (.var wz) (.var p8) (
    .let_ (op3 (.select i64) (.var c) (.var idx) (.var y)) fun (r, ()) =>
    .ret (.var r, ()))⟩

/-- Elides `shl 3` + `add` across `call slow`, keeping `(base, idx)`
    and folding `[xb, xm, lsl #3]`. -/
meta def sibCallFn : Fn :=
  ⟨"sibCallArm64", [i64, i64, i64], [i64], fun _ _ (base, idx, k, ()) =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (off, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var off)) fun (p, ()) =>
    .call "slow" (as := [i64]) (bs := [i64]) (.var k, ()) fun (_r, ()) =>
    .load i64 (.var p) fun x =>
    .ret (.var x, ())⟩

/-- `shl 3` for mismatched `i32` load is NOT SIB-elided at `pBad1` (`[x2]`), while `offBad1` IS
    elided into 1 `ADD_s`; `shl 4` (`offBad2`) is NOT elided (`1` `ubfm`, `[xb, xm, lsl #0]`). -/
meta def sibSkipArm64Fn : Fn :=
  ⟨"sibSkipArm64", [i64, i64], [i64], fun _ _ (base, idx, ()) =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (offBad1, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var offBad1)) fun (pBad1, ()) =>
    .load i32 (.var pBad1) fun a =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 4)) fun (offBad2, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var offBad2)) fun (pBad2, ()) =>
    .load i64 (.var pBad2) fun b =>
    .let_ (op1 (.zext 32 64) (.var a)) fun (az, ()) =>
    .let_ (op2 (.add i64) (.var az) (.var b)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

#guard armChk [sibIdx64Fn]
#guard (Fn.computeHints armIsa armLegalTarget sibIdx64Fn).elide.getD 1 false == true
#guard (Fn.computeHints armIsa armLegalTarget sibIdx64Fn).elide.getD 2 false == true
#guard (Fn.computeHints armIsa armLegalTarget sibIdx64Fn).elide.getD 5 false == true
#guard (Fn.computeHints armIsa armLegalTarget sibIdx64Fn).elide.getD 6 false == true
#guard countDirs isArmAddSubShlOrPoolDir (armCode [sibIdx64Fn]) == 0
#guard countDirs isCsetDir (armCode [sibIdx64Fn]) == 0
#guard countDirs isArmSibDir (armCode [sibIdx64Fn]) == 2
#guard armChk [slowFn, sibCallFn]
#guard (Fn.computeHints armIsa armLegalTarget sibCallFn).elide.getD 0 false == true
#guard (Fn.computeHints armIsa armLegalTarget sibCallFn).elide.getD 1 false == true
#guard countDirs isArmSibDir (armCode [slowFn, sibCallFn]) == 1
#guard armChk [sibSkipArm64Fn]
#guard (Fn.computeHints armIsa armLegalTarget sibSkipArm64Fn).elide.getD 0 false == true
#guard (Fn.computeHints armIsa armLegalTarget sibSkipArm64Fn).elide.getD 1 false == false
#guard (Fn.computeHints armIsa armLegalTarget sibSkipArm64Fn).elide.getD 3 false == false
#guard (Fn.computeHints armIsa armLegalTarget sibSkipArm64Fn).elide.getD 4 false == true
#guard countDirs isArmSibDir (armCode [sibSkipArm64Fn]) == 0
#guard countDirs
  (fun | .instr { operation := .ADD_s .., .. } => true | _ => false)
  (armCode [sibSkipArm64Fn]) == 1
#guard countDirs isArmOrrWOrUbfmDir (armCode [sibSkipArm64Fn]) == 1

/-! ## 7. Upper-32 zeroing parity (`zext 32->64` elision vs `sext 32->64`) -/

/-- `zext 32 64` after `load i32`, `add i32`, and `sext 8->32` is elided (`0` `orr w`/`ubfm`). -/
meta def zextElideArm64Fn : Fn :=
  ⟨"zextElideArm64", [i64, i32, i32, i8], [i64], fun _ _ (p, x, y, b, ()) =>
    .load i32 (.var p) fun ld =>
    .let_ (op1 (.zext 32 64) (.var ld)) fun (z0, ()) =>
    .let_ (op2 (.add i32) (.var x) (.var y)) fun (s, ()) =>
    .let_ (op1 (.zext 32 64) (.var s)) fun (z1, ()) =>
    .let_ (op1 (.sext 8 32) (.var b)) fun (s8, ()) =>
    .let_ (op1 (.zext 32 64) (.var s8)) fun (z2, ()) =>
    .let_ (op2 (.add i64) (.var z0) (.var z1)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.var z2)) fun (res, ()) =>
    .ret (.var res, ())⟩

/-- `load i32` + single-use `sext 32 64` fuses into `ldrsw x, [p]` (W5 `b6c0f6c5`; replaces
`ldr w + sbfm x, x, #0, #31`) and must never be elided to unsigned `ldr w`. -/
meta def sextKeepArm64Fn : Fn :=
  ⟨"sextKeepArm64", [i64], [i64], fun _ _ (p, ()) =>
    .load i32 (.var p) fun x =>
    .let_ (op1 (.sext 32 64) (.var x)) fun (sx, ()) =>
    .ret (.var sx, ())⟩

/-- When `load i32` has a second use preventing `ldrsw` fusion, `sext 32 64` must NOT be elided
(`sbfm x, x, #0, #31` must remain). -/
meta def sextKeepMultiUseArm64Fn : Fn :=
  ⟨"sextKeepMultiUseArm64", [i64], [i32, i64], fun _ _ (p, ()) =>
    .load i32 (.var p) fun x =>
    .let_ (op1 (.sext 32 64) (.var x)) fun (sx, ()) =>
    .ret (.var x, .var sx, ())⟩

#guard armChk [zextElideArm64Fn]
#guard countDirs isArmOrrWOrUbfmDir (armCode [zextElideArm64Fn]) == 0
#guard armChk [sextKeepArm64Fn]
#guard countDirs isLdrswDir (armCode [sextKeepArm64Fn]) == 1 &&
  countDirs isArmSext32Dir (armCode [sextKeepArm64Fn]) == 0
#guard armChk [sextKeepMultiUseArm64Fn]
#guard countDirs isArmSext32Dir (armCode [sextKeepMultiUseArm64Fn]) == 1

/-! ## 8. Carry-flag backedge preservation across `SUB` + `CBNZ`/`CBZ` -/

/-- Bottom-tested counted `add_n` loop (`sub; cbnz`): keeps `NZCV.C` (`.cs`) live across the
backedge via plain `SUB` + `CBNZ`/`CBZ` with `0 cset` inside the loop (`≤1` total for `ofBool`).
-/
meta def addNBottomTestedArm64Fn : Fn :=
  ⟨"addNBottomTestedArm64", [i64, i64, i64, i64], [i64], fun _ _ (rp0, ap0, bp0, n0, ()) =>
    .group (sig := [[i64, i64, i64, i64, .bool]])
      (fun (loopL, ()) =>
        .cons (fun (rp, ap, bp, cnt, c, ()) =>
          .load i64 (.var ap) fun a =>
          .load i64 (.var bp) fun b =>
          .let_ (op3 (.addc 64) (.var a) (.var b) (.var c)) fun (s, c', ()) =>
          .store (t := i64) (.var s) (.var rp) (
          .let_ (op2 (.add i64) (.var rp) (.imm 8)) fun (rp', ()) =>
          .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (ap', ()) =>
          .let_ (op2 (.add i64) (.var bp) (.imm 8)) fun (bp', ()) =>
          .let_ (op2 (.sub i64) (.var cnt) (.imm 1)) fun (cnt', ()) =>
          .let_ (op2 (.cmp .ne i64) (.var cnt') (.imm 0#64)) fun (more, ()) =>
          .jnz (.var more)
            (.jump loopL (.var rp', .var ap', .var bp', .var cnt', .var c', ()))
            (.let_ (op1 (.ofBool 64) (.var c')) fun (rc, ()) =>
             .ret (.var rc, ())))) .nil)
      (fun (loopL, ()) =>
        .jump loopL (.var rp0, .var ap0, .var bp0, .var n0, .imm false, ()))⟩

/-- `addmul1_bt4_ne` shape (`sub; cbz`): 2× `umulw` + `addc` chain keeps `NZCV.C` (`.cs`) live
across the backedge with `0 cset` inside the loop. -/
meta def addmul1Bt4NeArm64Fn : Fn :=
  ⟨"addmul1Bt4NeArm64", [i64, i64, i64, i64], [i64], fun _ _ (rp0, sp0, b, n0, ()) =>
    .group (sig := [[i64, i64, i64, i64, .bool]])
      (fun (loopL, ()) =>
        .cons (fun (rp, sp, cnt, hiPrev, c, ()) =>
          .load i64 (.var sp) fun a0 =>
          .let_ (op2 (.add i64) (.var sp) (.imm 8)) fun (sp1, ()) =>
          .load i64 (.var sp1) fun a1 =>
          .let_ (op2 (.umulw 64) (.var a0) (.var b)) fun (lo0, hi0, ()) =>
          .let_ (op2 (.umulw 64) (.var a1) (.var b)) fun (lo1, hi1, ()) =>
          .let_ (op3 (.addc 64) (.var hiPrev) (.var lo0) (.var c)) fun (o0, c1, ()) =>
          .let_ (op3 (.addc 64) (.var hi0) (.var lo1) (.var c1)) fun (o1, c2, ()) =>
          .store (t := i64) (.var o0) (.var rp) (
          .let_ (op2 (.add i64) (.var rp) (.imm 8)) fun (rp1, ()) =>
          .store (t := i64) (.var o1) (.var rp1) (
          .let_ (op2 (.add i64) (.var rp) (.imm 16)) fun (rp', ()) =>
          .let_ (op2 (.add i64) (.var sp) (.imm 16)) fun (sp', ()) =>
          .let_ (op2 (.sub i64) (.var cnt) (.imm 1)) fun (cnt', ()) =>
          .let_ (op2 (.cmp .eq i64) (.var cnt') (.imm 0#64)) fun (done, ()) =>
          .jnz (.var done)
            (.let_ (op3 (.addc 64) (.var hi1) (.imm 0#64) (.var c2)) fun (res, _, ()) =>
             .ret (.var res, ()))
            (.jump loopL (.var rp', .var sp', .var cnt', .var hi1, .var c2, ()))))) .nil)
      (fun (loopL, ()) =>
        .jump loopL (.var rp0, .var sp0, .var n0, .imm 0#64, .imm false, ()))⟩

#guard armChk [addNBottomTestedArm64Fn]
#guard countDirs isSubImmDir (armCode [addNBottomTestedArm64Fn]) >= 1
#guard countDirs isCbnzDir (armCode [addNBottomTestedArm64Fn]) +
  countDirs isCbzDir (armCode [addNBottomTestedArm64Fn]) >= 1
#guard countDirs isCsetDir (armCode [addNBottomTestedArm64Fn]) <= 1
#guard match (armHintsOf [addNBottomTestedArm64Fn]).head? with
  | some h => (List.range 8).any fun i => match h.entry.find? i with
    | some en => en.ploc.contains (.flag .cs)
    | none => false
  | none => false

#guard armChk [addmul1Bt4NeArm64Fn]
#guard countDirs isSubImmDir (armCode [addmul1Bt4NeArm64Fn]) >= 1
#guard countDirs isCbzDir (armCode [addmul1Bt4NeArm64Fn]) +
  countDirs isCbnzDir (armCode [addmul1Bt4NeArm64Fn]) >= 1
#guard countDirs isCsetDir (armCode [addmul1Bt4NeArm64Fn]) == 0
#guard match (armHintsOf [addmul1Bt4NeArm64Fn]).head? with
  | some h => (List.range 8).any fun i => match h.entry.find? i with
    | some en => en.ploc.contains (.flag .cs)
    | none => false
  | none => false

end LeanQbeTest.T.FlagRaOptArm64Test
