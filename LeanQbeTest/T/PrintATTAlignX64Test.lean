module

import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Examples.LitmusProgs
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Examples.ChaCha
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Driver
import LeanQbe.T.Notation
import Kraken.X64.PrintATT
import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Amd64.DebugAsm
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.LitmusProgs
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Examples.ChaCha
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Notation
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.MainHints

/-!
# x86-64 Entry & Loop-Header Alignment Printer Tests (`PrintATTAlignX64Test`)

Unit and compiled-IR `#guard` checks for `LeanQbe.T.Amd64.PrintATTAlign`:
* `toATTWithAlign none` matches `Kraken.X64.toATT` verbatim;
* `toATTAligned` emits `.p2align 4` before non-local function-entry labels (and never `.p2align 5`
  or `.p2align 4` on local `.L*` labels);
* backward `.jcc`, `.jmp (.rel (.label _))`, and `.jmp (.rel (.sub (.label _) ...))` emit
  `.p2align 5,,12` immediately before the target loop-header label only;
* mixed forward + multiple backward jumps to the same loop header emit exactly one loop `.p2align`;
* real compiled `LeanQbe.T` programs (`sumto`, `chacha20Block`, `mul4x4`, `lratBytesFns`)
  align entries (`.p2align 4`) and loop headers (`.p2align 5,,12`) while leaving straight-line
  `mul4x4` free of loop alignment.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.PrintATTAlignX64Test

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Notation

private def mkJcc (cc : CondCode) (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jcc cc l))

private def mkJmpLabel (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.label l))))

private def mkJmpSub (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))

private def mkRet : Directive :=
  .instr (.regular .W64 .W64 .ret)

private def mkNop : Directive :=
  .instr (.regular .W64 .W64 (.nop 1))

private def straightProg : List Directive :=
  [.label "fn", mkNop, mkRet]

private def forwardOnlyProg : List Directive :=
  [ .label "fn"
  , mkJcc .z "fn.Lexit"
  , mkNop
  , mkJmpSub "fn.Ljoin"
  , .label "fn.Ljoin"
  , mkNop
  , .label "fn.Lexit"
  , mkRet
  ]

private def backJccProg : List Directive :=
  [ .label "fn"
  , .label "fn.Lloop"
  , mkNop
  , mkJcc .nz "fn.Lloop"
  , .label "fn.Lexit"
  , mkRet
  ]

private def backJmpLabelProg : List Directive :=
  [ .label "fn"
  , .label "fn.Lhdr"
  , mkNop
  , mkJmpLabel "fn.Lhdr"
  , .label "fn.Lcold"
  , mkRet
  ]

private def backJmpSubProg : List Directive :=
  [ .label "fn"
  , mkJmpSub "fn.Lhdr"
  , .label "fn.Lhdr"
  , mkJcc .z "fn.Lexit"
  , mkNop
  , mkJmpSub "fn.Lhdr"
  , mkJcc .nz "fn.Lhdr"
  , .label "fn.Lexit"
  , mkRet
  ]

private def multiLoopProg : List Directive :=
  [ .label "fn"
  , .label "fn.Louter"
  , .label "fn.Linner"
  , mkJcc .nz "fn.Linner"
  , mkJmpSub "fn.Louter"
  , .label "fn.Lcold"
  , mkRet
  ]

private def compileFns (fns : List Fn) : List Directive :=
  let hs := fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  match compile x64Target.toIsa x64LegalTarget fns hs with
  | .ok ds => ds
  | .error _ => []

private def allAlignsBeforeLabels (asm : String) : Bool :=
  let lines := asm.splitOn "\n"
  let rec go : List String → Bool
    | [] => true
    | ln :: rest =>
      let t := ln.trimAscii.toString
      if t == loopAlignDirective then
        match rest with
        | nxt :: _ =>
          nxt.endsWith ":" && PrintAlignCommon.isLocalLabel (nxt.dropEnd 1).toString && go rest
        | [] => false
      else if t == entryAlignDirective then
        match rest with
        | nxt :: _ =>
          nxt.endsWith ":" && !PrintAlignCommon.isLocalLabel (nxt.dropEnd 1).toString && go rest
        | [] => false
      else
        go rest
  go lines

private def countAligns (asm : String) : Nat :=
  (asm.splitOn "\n").foldl (fun acc ln =>
    if ln.trimAscii.toString == loopAlignDirective then acc + 1 else acc) 0

private def countEntryAligns (asm : String) : Nat :=
  (asm.splitOn "\n").foldl (fun acc ln =>
    if ln.trimAscii.toString == entryAlignDirective then acc + 1 else acc) 0

-- 1. Empty stays empty; non-local straight-line and forward-only programs emit entry `.p2align 4`
--    only (zero `.p2align 5,,12`).
#guard toATTAligned [] == Kraken.X64.toATT []
#guard detectLoopHeaders [] == []
#guard toATTAligned straightProg == ".p2align 4\n" ++ Kraken.X64.toATT straightProg
#guard countAligns (toATTAligned straightProg) == 0
#guard countEntryAligns (toATTAligned straightProg) == 1
#guard detectLoopHeaders straightProg == []

-- 2. Forward-only branches do NOT emit loop .p2align and only emit entry .p2align 4.
#guard detectLoopHeaders forwardOnlyProg == []
#guard toATTAligned forwardOnlyProg == ".p2align 4\n" ++ Kraken.X64.toATT forwardOnlyProg
#guard countAligns (toATTAligned forwardOnlyProg) == 0

-- 3. `toATTWithAlign none` matches Kraken.X64.toATT verbatim; entry-only aligns non-local entries.
#guard toATTWithAlign none backJccProg == Kraken.X64.toATT backJccProg
#guard toATTWithAlign none multiLoopProg == Kraken.X64.toATT multiLoopProg
#guard toATTWithAlign none backJccProg (some entryAlignDirective) ==
  ".p2align 4\n" ++ Kraken.X64.toATT backJccProg

-- 4. Function entry emits .p2align 4; backward jcc/jmp emit .p2align 5,,12.
#guard detectLoopHeaders backJccProg == ["fn.Lloop"]
#guard toATTAligned backJccProg ==
  ".p2align 4\nfn:\n.p2align 5,,12\nfn.Lloop:\nnop\njne fn.Lloop\nfn.Lexit:\nret"

#guard detectLoopHeaders backJmpLabelProg == ["fn.Lhdr"]
#guard toATTAligned backJmpLabelProg ==
  ".p2align 4\nfn:\n.p2align 5,,12\nfn.Lhdr:\nnop\njmp fn.Lhdr\nfn.Lcold:\nret"

#guard detectLoopHeaders backJmpSubProg == ["fn.Lhdr"]
#guard toATTAligned backJmpSubProg ==
  ".p2align 4\nfn:\njmp fn.Lhdr\n.p2align 5,,12\nfn.Lhdr:\nje fn.Lexit\n" ++
  "nop\njmp fn.Lhdr\njne fn.Lhdr\nfn.Lexit:\nret"

-- 5. Nested loops + multi-function modules: `.p2align 4` on every entry, `.p2align 5,,12` on loops.
#guard detectLoopHeaders multiLoopProg == ["fn.Louter", "fn.Linner"]
#guard countAligns (toATTAligned multiLoopProg) == 2
#guard countEntryAligns (toATTAligned multiLoopProg) == 1
#guard allAlignsBeforeLabels (toATTAligned multiLoopProg)

#guard
  let multiFn :=
    [ .label "fn_a", .label ".Lfn_a.0", mkNop, mkJcc .ne ".Lfn_a.0", mkRet
    , .label "fn_b", .label ".Lfn_b.0", mkRet ]
  let asm := toATTAligned multiFn
  asm ==
    ".p2align 4\nfn_a:\n.p2align 5,,12\n.Lfn_a.0:\nnop\njne .Lfn_a.0\nret\n" ++
    ".p2align 4\nfn_b:\n.Lfn_b.0:\nret" &&
  countEntryAligns asm == 2 && countAligns asm == 1 && allAlignsBeforeLabels asm &&
  (asm.splitOn ".p2align 5\n").length == 1

-- 6. Real compiled programs: sumto, chacha20Block, mul4x4, lratBytes.
private def sumtoCode : List Directive := compileFns [LeanQbe.T.Examples.Litmus.sumto]
private def chachaCode : List Directive := compileFns LeanQbe.T.Examples.ChaCha.chacha20Module.fns
private def mul4x4Code : List Directive := compileFns LeanQbe.T.Examples.Bignum.mul4x4Module.fns
private def lratCode : List Directive := compileFns LeanQbe.T.Examples.LratBytes.lratBytesFns

#guard !(detectLoopHeaders sumtoCode).isEmpty
#guard allAlignsBeforeLabels (toATTAligned sumtoCode)
#guard countAligns (toATTAligned sumtoCode) == (detectLoopHeaders sumtoCode).length
#guard countEntryAligns (toATTAligned sumtoCode) == 1

#guard (detectLoopHeaders chachaCode).length == 1
#guard allAlignsBeforeLabels (toATTAligned chachaCode)
#guard countEntryAligns (toATTAligned chachaCode) == 1

#guard (detectLoopHeaders mul4x4Code).isEmpty
#guard toATTAligned mul4x4Code == ".p2align 4\n" ++ Kraken.X64.toATT mul4x4Code
#guard countAligns (toATTAligned mul4x4Code) == 0
#guard countEntryAligns (toATTAligned mul4x4Code) == 1

#guard (detectLoopHeaders lratCode).length >= 20
#guard allAlignsBeforeLabels (toATTAligned lratCode)
#guard countAligns (toATTAligned lratCode) == (detectLoopHeaders lratCode).length
#guard countEntryAligns (toATTAligned lratCode) == LeanQbe.T.Examples.LratBytes.lratBytesFns.length

-- 7. DebugAsm alignment parity (non-leaf loop function).
private def dbgLoopFn : Fn := tqbe $dbg_loop(%n:l, %acc:l) -> l {
  loop @lp(%i:l = %n, %s:l = %acc) {
    %w =w trunc %i
    %c =b cnew %w, 0
    jnz %c, {
      %r =l call $c_probe(%i, %s)
      %s1 =l add %s, %r
      %i1 =l sub %i, 1
      continue @lp(%i1, %s1)
    }, {
      ret %s
    }
  }
}

private def dbgLoopCheck : Bool :=
  let hs := [Fn.computeHints x64Target.toIsa x64LegalTarget dbgLoopFn]
  match compile x64Target.toIsa x64LegalTarget [dbgLoopFn] hs with
  | .error _ => false
  | .ok dirs =>
    match emitX64DebugAsmChecked [dbgLoopFn] dirs (some hs) [] false true,
          emitX64DebugAsmChecked [dbgLoopFn] dirs (some hs) [] false false with
    | .ok aOn, .ok aOff =>
      countAligns aOn == (detectLoopHeaders dirs).length &&
      countAligns aOn >= 1 &&
      allAlignsBeforeLabels aOn &&
      countAligns aOff == 0
    | _, _ => false

#guard dbgLoopCheck

-- 8. Mutual & self tail-call regression: function-entry labels never trigger .p2align,
--    matching DebugAsm's per-function alignment parity.
private def myEvenFn : Fn := tqbe $my_even(%n:l) -> l {
  %w =w trunc %n
  %z =b ceqw %w, 0
  jnz %z, {
    %r =l call $c_probe(%n)
    ret %r
  }, {
    %m =l sub %n, 1
    exit $my_odd(%m)
  }
}

private def myOddFn : Fn := tqbe $my_odd(%n:l) -> l {
  %w =w trunc %n
  %z =b ceqw %w, 0
  jnz %z, {
    %r =l call $c_probe(%n)
    ret %r
  }, {
    %m =l sub %n, 1
    exit $my_even(%m)
  }
}

private def mySelfTailFn : Fn := tqbe $my_self(%n:l) -> l {
  %w =w trunc %n
  %z =b ceqw %w, 0
  jnz %z, {
    %r =l call $c_probe(%n)
    ret %r
  }, {
    %m =l sub %n, 1
    exit $my_self(%m)
  }
}

private def tailCallParityCheck (fns : List Fn) : Bool :=
  let hs := fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let ex := fns.map (·.name)
  match compile x64Target.toIsa x64LegalTarget fns hs with
  | .error _ => false
  | .ok dirs =>
    let hdrs := detectLoopHeaders dirs
    match emitX64DebugAsmChecked fns dirs (some hs) ex false true with
    | .error _ => false
    | .ok dbg =>
      hdrs.isEmpty && countAligns (toATTAligned dirs) == 0 &&
      countEntryAligns (toATTAligned dirs) == fns.length && countAligns dbg == 0

#guard tailCallParityCheck [myEvenFn, myOddFn]
#guard tailCallParityCheck [mySelfTailFn]

end LeanQbeTest.T.PrintATTAlignX64Test
