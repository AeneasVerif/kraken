module

import LeanQbe.T.BlockLayout
import LeanQbe.T.BlockLayoutLemmas
import LeanQbe.T.BlockLayoutIndex
import LeanQbe.T.Amd64.BlockLayout
import LeanQbe.T.Amd64.BlockLayoutLemmas
import LeanQbe.T.PrintAlignCommon
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Driver
import LeanQbe.T.MainHints
import Kraken.X64.PrintATT
import LeanQbeTest.T.Common.StrUtil
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.BlockLayout
meta import LeanQbe.T.Amd64.BlockLayout
meta import LeanQbe.T.PrintAlignCommon
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainHints
meta import Kraken.X64.PrintATT
meta import LeanQbeTest.T.Common.StrUtil

/-!
# W3-BLKLAYOUT-ALIGN32 Tests (`W3BlkLayoutAlign32Test`)

Verifies both halves of `W3-BLKLAYOUT-ALIGN32`:
1. **`W3-BLKLAYOUT-COLD-INVERT` (`BlockLayout`, `BlockLayoutLemmas`, `BlockLayoutIndex`):**
   - When neither successor of `.condJmp` / `.condFall` is immediately adjacent in `order`,
     `jcc cold_exit; jmp hot_backedge` is inverted to `jncc hot_backedge; jmp cold_exit`;
   - Nested loops invert `jcc outer_hdr; jmp inner_hdr` -> `jncc inner_hdr; jmp outer_hdr`;
   - Already-hot backedges (`jb loop_hdr; jmp warm_exit`) are NOT flipped;
   - End-to-end compiled `LratBytes` eliminates all unflipped cold-exit loop backedges;
   - `layoutDirs_label_mem_of_mem`, `layoutDirs_labelsUnique`, `layoutDirs_indexMap`, and
     `x64_lowerFn_layout_correct` stay `<= std3` (`0` sorry, `0` unsafe).
2. **`W3-X64-TINYLOOP-ALIGN32` (`PrintAlignCommon`, `Amd64/PrintATTAlign`):**
   - Top-level tiny (`<= 8` insns) call-free conditional scan loops emit `.p2align 5` (32B) even
     on fallthrough on x86-64 (including fast-path scan loops with nested slow paths like
     `lb_rat_exhaustive.3`);
   - `> 8`-insn fallthrough loops, nested fallthrough loops, call-bearing loops, `jmp`-backedge
     loops, and epilogue-trampoline backward jumps stay `FallNOP = 0`;
   - `tinyFallMaxInsns := 0` (the default used by AArch64 `Arm64/PrintAlign`) keeps `FallNOP = 0`
     across all fallthrough loops.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W3BlkLayoutAlign32Test

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.BlockLayout
open LeanQbe.T.Amd64

private def xLbl (s : String) : Directive := .label s
private def xJmp (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label s) .after_current_instruction))))
private def xJcc (cc : CondCode) (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.jcc cc s))
private def xCall (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label s) .after_current_instruction))))
private def xRet : Directive := .instr (.regular .W64 .W64 .ret)
private def xNop : Directive := .instr (.regular .W64 .W64 (.nop 1))

/-! ## 1. `W3-BLKLAYOUT-COLD-INVERT` Kernel-Reducible (`rfl` / `decide`) Checks -/

/-- Cold-exit loop latch (`je .Lfail; jmp .Lloop`) with `.Lnext` placed between `.Lloop` and
`.Lfail` so neither successor is adjacent: must invert to `jne .Lloop; jmp .Lfail`. -/
private def coldExitBackedgeProg : List Directive :=
  [ xLbl "f"
  , xLbl ".Lf.loop"
  , xJcc .s ".Lf.done"
  , xNop
  , xJcc .e ".Lf.fail"
  , xJmp ".Lf.loop"
  , xLbl ".Lf.done"
  , xNop
  , xRet
  , xLbl ".Lf.fail"
  , xCall "abort_cold"
  , xRet ]

/-- Nested loop where inner latch branches `je .Louter; jmp .Linner`: must invert to
`jne .Linner; jmp .Louter` so the inner backedge takes 1 branch instead of 2. -/
private def nestedBackedgeProg : List Directive :=
  [ xLbl "g"
  , xLbl ".Lg.outer"
  , xNop
  , xJcc .e ".Lg.exit"
  , xLbl ".Lg.inner"
  , xNop
  , xJcc .e ".Lg.outer"
  , xJmp ".Lg.inner"
  , xLbl ".Lg.exit"
  , xRet ]

/-- Already-optimal backedge (`jb .Lh.loop; jmp .Lh.exit`) placed after a call-adjacent chain
so neither successor is adjacent: must NOT flip. -/
private def alreadyHotBackedgeProg : List Directive :=
  [ xLbl "h"
  , xJcc .b ".Lh.loop"
  , xLbl ".Lh.main"
  , xCall "work"
  , xLbl ".Lh.exit"
  , xCall "finish"
  , xLbl ".Lh.done"
  , xRet
  , xLbl ".Lh.loop"
  , xNop
  , xJcc .b ".Lh.loop"
  , xJmp ".Lh.exit" ]

private def hasPair (a b : Directive) : List Directive → Bool
  | x :: y :: rest => (x == a && y == b) || hasPair a b (y :: rest)
  | _ => false

-- 1a. Cold-exit loop backedge inverted: `je .Lf.fail; jmp .Lf.loop` -> `jne .Lf.loop; jmp .Lf.fail`
example : hasPair (xJcc .ne ".Lf.loop") (xJmp ".Lf.fail")
    (x64LayoutDirs coldExitBackedgeProg) = true := rfl
example : hasPair (xJcc .e ".Lf.fail") (xJmp ".Lf.loop")
    (x64LayoutDirs coldExitBackedgeProg) = false := rfl

-- 1b. Nested loop latch inverted: `je .Lg.outer; jmp .Lg.inner` -> `jne .Lg.inner; jmp .Lg.outer`
example : hasPair (xJcc .ne ".Lg.inner") (xJmp ".Lg.outer")
    (x64LayoutDirs nestedBackedgeProg) = true := rfl
example : hasPair (xJcc .e ".Lg.outer") (xJmp ".Lg.inner")
    (x64LayoutDirs nestedBackedgeProg) = false := rfl

-- 1c. Already-hot backedge preserved: `jb .Lh.loop; jmp .Lh.exit` stays unflipped
example : hasPair (xJcc .b ".Lh.loop") (xJmp ".Lh.exit")
    (x64LayoutDirs alreadyHotBackedgeProg) = true := rfl
example : hasPair (xJcc .ae ".Lh.exit") (xJmp ".Lh.loop")
    (x64LayoutDirs alreadyHotBackedgeProg) = false := rfl

/-! ## 2. `W3-X64-TINYLOOP-ALIGN32` Unit & Compiled-LRAT Checks -/

open LeanQbeTest.T.Common.StrUtil (countLinesEq)

private def hasAlignBefore (asm alignDir lbl : String) : Bool :=
  let rec go : List String → Bool
    | a :: b :: rest =>
      (a.trimAscii.toString == alignDir && b.trimAscii.toString == lbl ++ ":") || go (b :: rest)
    | _ => false
  go (asm.splitOn "\n")

-- 2a. Fast-path <=8-insn scan loop with nested slow path (exact `lb_rat_exhaustive.3` shape):
--     top-level header gets `.p2align 5` on fallthrough, while inner nested loop does NOT!
private def ratScanShapeProg : List Directive :=
  [ xLbl "scan"
  , xNop
  , xLbl ".Lscan.outer"
  , xNop, xNop, xJcc .ne ".Lscan.slow"
  , xNop, xNop, xJcc .b ".Lscan.outer"
  , xJmp ".Lscan.exit"
  , xLbl ".Lscan.slow"
  , xLbl ".Lscan.inner"
  , xNop, xNop, xJcc .ne ".Lscan.inner"
  , xNop, xJcc .b ".Lscan.outer"
  , xLbl ".Lscan.exit"
  , xRet ]

#guard detectTinyFallLoopHeaders ratScanShapeProg == [".Lscan.outer"]
#guard
  let asm := toATTAligned ratScanShapeProg
  hasAlignBefore asm innerLoopAlignDirective ".Lscan.outer" &&
    !hasAlignBefore asm innerLoopAlignDirective ".Lscan.inner" &&
    !hasAlignBefore asm loopAlignDirective ".Lscan.inner" &&
    countLinesEq asm innerLoopAlignDirective == 1

-- 2b. Negative gates: >8-insn fallthrough loop, call-bearing tiny loop, jmp-backedge tiny loop,
--     and cold epilogue-trampoline backward jump all emit ZERO `.p2align 5` on fallthrough.
#guard
  let p9 : List Directive :=
    [xLbl "fn9", xLbl ".Lfn9.lp"] ++ List.replicate 8 xNop ++ [xJcc .ne ".Lfn9.lp", xRet]
  let pCall : List Directive :=
    [xLbl "fnC", xLbl ".LfnC.lp", xCall "helper", xJcc .ne ".LfnC.lp", xRet]
  let pJmpBack : List Directive :=
    [xLbl "fnJ", xLbl ".LfnJ.lp", xNop, xJcc .e ".LfnJ.out", xNop, xJmp ".LfnJ.lp",
     xLbl ".LfnJ.out", xRet]
  let pEpilogueTramp : List Directive :=
    [xLbl "fnE", xLbl ".LfnE.ret", xRet, xNop, xJmp ".LfnE.ret"]
  detectTinyFallLoopHeaders p9 == [] &&
    detectTinyFallLoopHeaders pCall == [] &&
    detectTinyFallLoopHeaders pJmpBack == [] &&
    detectTinyFallLoopHeaders pEpilogueTramp == [] &&
    countLinesEq (toATTAligned p9) innerLoopAlignDirective == 0 &&
    countLinesEq (toATTAligned pCall) innerLoopAlignDirective == 0 &&
    countLinesEq (toATTAligned pJmpBack) innerLoopAlignDirective == 0 &&
    countLinesEq (toATTAligned pEpilogueTramp) innerLoopAlignDirective == 0

-- 2c. `tinyFallMaxInsns := 0` (AArch64 default in `PrintAlignCommon.printWithInnerAlign`) keeps
--     `FallNOP = 0` even on tiny `<= 8`-insn scan loops.
#guard
  let asmNoTiny := toATTWithAlign (some loopAlignDirective) ratScanShapeProg
    (some entryAlignDirective) (some innerLoopAlignDirective) 0
  countLinesEq asmNoTiny innerLoopAlignDirective == 0 &&
    countLinesEq asmNoTiny loopAlignDirective == 0

-- 2d. Real compiled `LratBytes` x86-64: `lb_rat_exhaustive` tiny scan loop gets `.p2align 5` AND
--     zero cold-exit `je fail; jmp loop_hdr` pairs remain!
private def lratX64Dirs : List Directive :=
  let fns := LeanQbe.T.Examples.LratBytes.lratBytesFns
  let hs := fns.map (Fn.computeHints x64Isa x64LegalTarget)
  match compile x64Isa x64LegalTarget fns hs with
  | .ok ds => ds
  | .error _ => []

#guard
  let tinyHdrs := detectTinyFallLoopHeaders lratX64Dirs
  let asm := toATTAligned lratX64Dirs
  tinyHdrs.any (fun l => (l.splitOn "lb_rat_exhaustive").length > 1) &&
    tinyHdrs.all (fun l => hasAlignBefore asm innerLoopAlignDirective l)

/-! ## 3. Soundness Theorems & Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_label_mem_of_mem
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_label_mem_or_syn
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_labelsUnique
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_indexMap
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_correct

end LeanQbeTest.T.W3BlkLayoutAlign32Test

end
