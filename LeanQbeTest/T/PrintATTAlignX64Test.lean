module

import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.DebugAsm
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Examples.LitmusProgsProg
import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Examples.ChaChaProg
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Driver
import LeanQbe.T.Notation
import Kraken.X64.PrintATT
import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.DebugAsm
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.LitmusProgsProg
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.ChaChaProg
meta import LeanQbe.T.Examples.LratBytesProg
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
  `.p2align 5,,12` immediately before zero-fallthrough, nested call-free scan (`<= 12` insns),
  and `>= 3`-backedge call-free fallthrough loop-header labels;
* mixed forward + multiple backward jumps to the same loop header emit exactly one loop `.p2align`;
* real compiled `LeanQbe.T` programs (`sumto`, `chacha20Block`, `mul4x4`, `lratBytesFns`)
  align entries (`.p2align 4`) and loop headers while leaving straight-line `mul4x4` free of loop
  alignment;
* `AsmV2.ElfLower.lowerDirectives` agrees with `toATTAligned` on `tinyFall`, `nestedScan`, and
  `multiBackEdge` padding.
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
  let hs := fns.map (Fn.computeHints x64Isa x64LegalTarget)
  match compile x64Isa x64LegalTarget fns hs with
  | .ok ds => ds
  | .error _ => []

private def allAlignsBeforeLabels (asm : String) : Bool :=
  let lines := asm.splitOn "\n"
  let rec go : List String → Bool
    | [] => true
    | ln :: rest =>
      let t := ln.trimAscii.toString
      if t == loopAlignDirective || t == innerLoopAlignDirective then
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
    let t := ln.trimAscii.toString
    if t == loopAlignDirective || t == innerLoopAlignDirective then acc + 1 else acc) 0

private def countInnerAligns (asm : String) : Nat :=
  (asm.splitOn "\n").foldl (fun acc ln =>
    if ln.trimAscii.toString == innerLoopAlignDirective then acc + 1 else acc) 0

private def countOuterAligns (asm : String) : Nat :=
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

-- 4. Function entry emits .p2align 4; tiny (<= 8 insn) top-level conditional scan loops emit
--    .p2align 5 even on fallthrough, jmp-backedge / nested / >8-insn fallthrough loops emit zero
--    .p2align NOPs (FallNOP=0), and zero-fallthrough small innermost loops emit .p2align 5.
#guard detectLoopHeaders backJccProg == ["fn.Lloop"]
#guard detectNoFallLoopHeaders backJccProg == []
#guard detectSmallInnerLoopHeaders backJccProg == []
#guard detectTinyFallLoopHeaders backJccProg == ["fn.Lloop"]
#guard toATTAligned backJccProg ==
  ".p2align 4\nfn:\n.p2align 5\nfn.Lloop:\nnop\njne fn.Lloop\nfn.Lexit:\nret"

#guard detectLoopHeaders backJmpLabelProg == ["fn.Lhdr"]
#guard detectNoFallLoopHeaders backJmpLabelProg == []
#guard detectSmallInnerLoopHeaders backJmpLabelProg == []
#guard toATTAligned backJmpLabelProg ==
  ".p2align 4\nfn:\nfn.Lhdr:\nnop\njmp fn.Lhdr\nfn.Lcold:\nret"

#guard detectLoopHeaders backJmpSubProg == ["fn.Lhdr"]
#guard detectNoFallLoopHeaders backJmpSubProg == ["fn.Lhdr"]
#guard detectSmallInnerLoopHeaders backJmpSubProg == ["fn.Lhdr"]
#guard toATTAligned backJmpSubProg ==
  ".p2align 4\nfn:\njmp fn.Lhdr\n.p2align 5\nfn.Lhdr:\nje fn.Lexit\n" ++
  "nop\njmp fn.Lhdr\njne fn.Lhdr\nfn.Lexit:\nret"

-- 5. Nested loops + call/size/fallthrough gates + multi-function modules:
#guard detectLoopHeaders multiLoopProg == ["fn.Louter", "fn.Linner"]
#guard detectNoFallLoopHeaders multiLoopProg == []
#guard detectSmallInnerLoopHeaders multiLoopProg == []
#guard countAligns (toATTAligned multiLoopProg) == 0
#guard countOuterAligns (toATTAligned multiLoopProg) == 0
#guard countInnerAligns (toATTAligned multiLoopProg) == 0
#guard countEntryAligns (toATTAligned multiLoopProg) == 1
#guard allAlignsBeforeLabels (toATTAligned multiLoopProg)

#guard
  let nestNoFallProg : List Directive :=
    [ .label "fn", mkJmpSub ".Lfn.outer", .label ".Lfn.outer"
    , mkJmpSub ".Lfn.inner", .label ".Lfn.inner"
    , mkNop, mkJcc .nz ".Lfn.inner", mkJcc .nz ".Lfn.outer", mkRet ]
  let callLoopProg : List Directive :=
    [ .label "fn", mkJmpSub ".Lfn.call", .label ".Lfn.call"
    , .instr (.regular .W64 .W64 (.call (.rel (.label "ext_fn"))))
    , mkJcc .ne ".Lfn.call", mkRet ]
  let bigLoopProg : List Directive :=
    [.label "fn", mkJmpSub ".Lfn.big", .label ".Lfn.big"] ++
      List.replicate 25 mkNop ++ [mkJcc .ne ".Lfn.big", mkRet]
  detectSmallInnerLoopHeaders nestNoFallProg == [".Lfn.inner"] &&
    countOuterAligns (toATTAligned nestNoFallProg) == 1 &&
    countInnerAligns (toATTAligned nestNoFallProg) == 1 &&
    detectSmallInnerLoopHeaders callLoopProg == [] &&
    countOuterAligns (toATTAligned callLoopProg) == 1 &&
    countInnerAligns (toATTAligned callLoopProg) == 0 &&
    detectSmallInnerLoopHeaders bigLoopProg == [] &&
    countOuterAligns (toATTAligned bigLoopProg) == 1 &&
    countInnerAligns (toATTAligned bigLoopProg) == 0

#guard
  let multiFn :=
    [ .label "fn_a", mkJmpSub ".Lfn_a.0", .label ".Lfn_a.0", mkNop, mkJcc .ne ".Lfn_a.0", mkRet
    , .label "fn_b", .label ".Lfn_b.0", mkRet ]
  let asm := toATTAligned multiFn
  asm ==
    ".p2align 4\nfn_a:\njmp .Lfn_a.0\n.p2align 5\n.Lfn_a.0:\nnop\njne .Lfn_a.0\nret\n" ++
    ".p2align 4\nfn_b:\n.Lfn_b.0:\nret" &&
  countEntryAligns asm == 2 && countAligns asm == 1 &&
  countInnerAligns asm == 1 && allAlignsBeforeLabels asm

-- 6. Real compiled programs: sumto, chacha20Block, mul4x4, lratBytes.
private def sumtoCode : List Directive := compileFns [LeanQbe.T.Examples.Litmus.sumto]
private def chachaCode : List Directive := compileFns [LeanQbe.T.Examples.ChaCha.chacha20Fn]
private def mul4x4Code : List Directive := compileFns [LeanQbe.T.Examples.Bignum.mul4x4Fn]
private def lratCode : List Directive := compileFns LeanQbe.T.Examples.LratBytes.lratBytesFns

private def unionLen (a b : List Label) : Nat :=
  (a ++ b.filter (fun l => !a.contains l)).length

#guard !(detectLoopHeaders sumtoCode).isEmpty
#guard allAlignsBeforeLabels (toATTAligned sumtoCode)
#guard countAligns (toATTAligned sumtoCode) ==
  unionLen (detectNoFallLoopHeaders sumtoCode) (detectTinyFallLoopHeaders sumtoCode)
#guard countInnerAligns (toATTAligned sumtoCode) ==
  unionLen (detectSmallInnerLoopHeaders sumtoCode) (detectTinyFallLoopHeaders sumtoCode)
#guard countEntryAligns (toATTAligned sumtoCode) == 1

-- Collatz check loop: rotated non-fallthrough small inner loop gets unconditional `.p2align 5`.
private def collatzMiniFn : Fn := tqbe $collatz_mini(%n:l, %fuel:l) -> l {
  loop @lp(%x:l = %n, %f:l = %fuel) {
    %is1 =b ceql %x, 1
    jnz %is1, { ret 1 }, {
      %nofuel =b ceql %f, 0
      jnz %nofuel, { ret 0 }, {
        %f1 =l sub %f, 1
        %lsb =l and %x, 1
        %odd =b cnel %lsb, 0
        jnz %odd, {
          %t =l mul %x, 3
          %nx =l add %t, 1
          continue @lp(%nx, %f1)
        }, {
          %nx =l lshr %x, 1
          continue @lp(%nx, %f1)
        } } } }
}

#guard
  let ds := compileFns [collatzMiniFn]
  countAligns (toATTAligned ds) == (detectNoFallLoopHeaders ds).length &&
    countInnerAligns (toATTAligned ds) == (detectSmallInnerLoopHeaders ds).length &&
    allAlignsBeforeLabels (toATTAligned ds)

#guard (detectLoopHeaders chachaCode).length == 1
#guard allAlignsBeforeLabels (toATTAligned chachaCode)
#guard countEntryAligns (toATTAligned chachaCode) == 1

#guard (detectLoopHeaders mul4x4Code).isEmpty
#guard toATTAligned mul4x4Code == ".p2align 4\n" ++ Kraken.X64.toATT mul4x4Code
#guard countAligns (toATTAligned mul4x4Code) == 0
#guard countEntryAligns (toATTAligned mul4x4Code) == 1

private def unionAllLen (lists : List (List Label)) : Nat :=
  (lists.foldl (fun acc xs => acc ++ xs.filter (fun l => !acc.contains l)) []).length

#guard (detectLoopHeaders lratCode).length >= 20
#guard allAlignsBeforeLabels (toATTAligned lratCode)
#guard !(detectNestedScanLoopHeaders lratCode).isEmpty
#guard !(detectMultiBackEdgeLoopHeaders lratCode).isEmpty
#guard countAligns (toATTAligned lratCode) ==
  unionAllLen
    [ detectNoFallLoopHeaders lratCode
    , detectTinyFallLoopHeaders lratCode
    , detectNestedScanLoopHeaders lratCode
    , detectMultiBackEdgeLoopHeaders lratCode ]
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
  let hs := [Fn.computeHints x64Isa x64LegalTarget dbgLoopFn]
  match compile x64Isa x64LegalTarget [dbgLoopFn] hs with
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
  let hs := fns.map (Fn.computeHints x64Isa x64LegalTarget)
  let ex := fns.map (·.name)
  match compile x64Isa x64LegalTarget fns hs with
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

-- 9. W7-2: Nested scan loops (<= 12 insns, conditional & jmp-backedge), multi-backedge (>= 3)
--    fallthrough loops, negative guards (adjacent label / post-call / epilogue / >12 insns),
--    and AsmV2/ElfLower parity.
private def mkCall (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.label l))))

private def nestedScanCondProg : List Directive :=
  [ .label "fn"
  , .label ".Lfn.outer"
  ] ++ List.replicate 18 mkNop ++
  [ .label ".Lfn.scan"
  ] ++ List.replicate 5 mkNop ++
  [ mkJcc .c ".Lfn.scan"
  , mkJcc .nz ".Lfn.outer"
  , mkRet ]

private def nestedScanJmpProg : List Directive :=
  [ .label "fn"
  , .label ".Lfn.outer"
  ] ++ List.replicate 18 mkNop ++
  [ .label ".Lfn.ins"
  ] ++ List.replicate 8 mkNop ++
  [ mkJcc .c ".Lfn.out"
  , mkNop
  , mkJcc .ae ".Lfn.out"
  , mkJmpSub ".Lfn.ins"
  , .label ".Lfn.out"
  , mkJcc .nz ".Lfn.outer"
  , mkRet ]

private def nestedScanNegProg : List Directive :=
  [ .label "fn"
  , .label ".Lfn.outer"
  , mkNop
  -- >12 insns (13 insns) nested fallthrough
  , .label ".Lfn.big13"
  ] ++ List.replicate 12 mkNop ++
  [ mkJcc .c ".Lfn.big13"
  -- call inside nested loop
  , mkNop
  , .label ".Lfn.call"
  , mkCall "ext_helper"
  , mkJcc .nz ".Lfn.call"
  -- internal jmp strictly before backedge
  , mkNop
  , .label ".Lfn.ijmp"
  , mkJcc .z ".Lfn.ijmp_t"
  , mkJmpSub ".Lfn.ijmp_t"
  , .label ".Lfn.ijmp_t"
  , mkJcc .nz ".Lfn.ijmp"
  -- immediately after call
  , mkCall "ext_helper"
  , .label ".Lfn.aftercall"
  , mkNop
  , mkJcc .nz ".Lfn.aftercall"
  -- immediately after another label
  , .label ".Lfn.prevlbl"
  , .label ".Lfn.adj"
  , mkNop
  , mkJcc .nz ".Lfn.adj"
  , mkJcc .nz ".Lfn.outer"
  , mkRet ]

private def multiBackProg : List Directive :=
  [ .label "fn"
  ] ++ List.replicate 28 mkNop ++
  [ .label ".Lfn.hot"
  ] ++ List.replicate 10 mkNop ++
  [ mkJcc .c ".Lfn.hot"
  , mkNop
  , mkJcc .nz ".Lfn.hot"
  , mkNop
  , mkJcc .a ".Lfn.hot"
  , mkRet ]

private def multiBackNegProg : List Directive :=
  [ .label "fn"
  , mkNop
  -- 2-backedge (>12 insns) fallthrough stays FallNOP=0
  , .label ".Lfn.two"
  ] ++ List.replicate 12 mkNop ++
  [ mkJcc .c ".Lfn.two"
  , mkJcc .nz ".Lfn.two"
  -- 3-backedge epilogue trampoline (ret inside span, 0 jcc) is excluded
  , mkNop
  , .label ".Lfn.epi"
  , mkRet
  , mkJmpSub ".Lfn.epi"
  , mkJmpSub ".Lfn.epi"
  , mkJmpSub ".Lfn.epi"
  -- 3-backedge post-call join block is excluded
  , mkCall "ext_helper"
  , .label ".Lfn.postcall"
  , mkNop
  , mkJcc .c ".Lfn.postcall"
  , mkJcc .nz ".Lfn.postcall"
  , mkJcc .a ".Lfn.postcall"
  -- 3-backedge (>8 insns) adjacent label is excluded
  , .label ".Lfn.prevlbl"
  , .label ".Lfn.adj3"
  ] ++ List.replicate 8 mkNop ++
  [ mkJcc .c ".Lfn.adj3"
  , mkJcc .nz ".Lfn.adj3"
  , mkJcc .a ".Lfn.adj3"
  , mkRet ]

#guard detectNestedScanLoopHeaders nestedScanCondProg == [".Lfn.scan"]
#guard countOuterAligns (toATTAligned nestedScanCondProg) == 1
#guard countInnerAligns (toATTAligned nestedScanCondProg) == 0
#guard allAlignsBeforeLabels (toATTAligned nestedScanCondProg)

#guard detectNestedScanLoopHeaders nestedScanJmpProg == [".Lfn.ins"]
#guard countOuterAligns (toATTAligned nestedScanJmpProg) == 1
#guard countInnerAligns (toATTAligned nestedScanJmpProg) == 0
#guard allAlignsBeforeLabels (toATTAligned nestedScanJmpProg)

#guard detectNestedScanLoopHeaders nestedScanNegProg == []
#guard countAligns (toATTAligned nestedScanNegProg) == 0

#guard detectMultiBackEdgeLoopHeaders multiBackProg == [".Lfn.hot"]
#guard countOuterAligns (toATTAligned multiBackProg) == 1
#guard countInnerAligns (toATTAligned multiBackProg) == 0
#guard allAlignsBeforeLabels (toATTAligned multiBackProg)
#guard
  let asm8 := toATTWithAlign (some loopAlignDirective) multiBackProg
    (some entryAlignDirective) (some innerLoopAlignDirective)
    PrintAlignCommon.defaultTinyFallLoopMaxInsns
    PrintAlignCommon.defaultNestedScanLoopMaxInsns
    PrintAlignCommon.defaultMultiBackEdgeMin
    (some ".p2align 5,,8")
  (asm8.splitOn "\n").any (fun l => l.trimAscii.toString == ".p2align 5,,8")

#guard detectMultiBackEdgeLoopHeaders multiBackNegProg == []
#guard countAligns (toATTAligned multiBackNegProg) == 0

private def elfLabelOffset? (dirs : List Directive) (lbl : String) : Option Nat :=
  match LeanQbe.T.Amd64.AsmV2.lowerDirectives ["fn"] dirs true true with
  | .error _ => none
  | .ok lm => (lm.labels.find? (fun l => l.name == lbl)).map (·.offset)

private def tinyFallElfProg : List Directive :=
  [ .label "fn"
  ] ++ List.replicate 5 mkNop ++
  [ .label ".Lfn.tiny"
  , mkNop
  , mkJcc .nz ".Lfn.tiny"
  , mkRet ]

private def nestedScanElfProg (pfxNops : Nat) : List Directive :=
  [ .label "fn"
  , .label ".Lfn.outer"
  ] ++ List.replicate pfxNops mkNop ++
  [ .label ".Lfn.scan"
  ] ++ List.replicate 5 mkNop ++
  [ mkJcc .c ".Lfn.scan"
  , mkJcc .nz ".Lfn.outer"
  , mkRet ]

private def oneBackLongProg : List Directive :=
  [ .label "fn"
  ] ++ List.replicate 28 mkNop ++
  [ .label ".Lfn.one"
  ] ++ List.replicate 13 mkNop ++
  [ mkJcc .nz ".Lfn.one"
  , mkRet ]

#guard elfLabelOffset? tinyFallElfProg ".Lfn.tiny" == some 32
#guard elfLabelOffset? (nestedScanElfProg 24) ".Lfn.scan" == some 32
#guard elfLabelOffset? (nestedScanElfProg 16) ".Lfn.scan" == some 16
#guard elfLabelOffset? multiBackProg ".Lfn.hot" == some 32
#guard elfLabelOffset? oneBackLongProg ".Lfn.one" == some 28

end LeanQbeTest.T.PrintATTAlignX64Test
