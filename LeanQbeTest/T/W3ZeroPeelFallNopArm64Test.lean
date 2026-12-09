module

import LeanQbe.T.Arm64.PrintAlign
import LeanQbeTest.T.Common.StrUtil
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Wave-3 V1 (`PrintAlign` FallNOP=0) AArch64 Unit Tests (`W3ZeroPeelFallNopArm64Test`)

AArch64 companion to `W3ZeroPeelFallNopTest` (zero `Kraken.X64` / `Amd64` imports):
* Verifies general (`> 8`-insn) fallthrough loop headers (after entry, ALU, conditional
  branch, or adjacent labels) emit zero loop `.p2align 4` directives under
  `LeanQbe.T.Arm64.toAsmAligned` (`FallNOP=0`), while top-level tiny (`<= 8`-insn)
  conditional-backedge scan loops align (`.p2align 4`);
* Verifies zero-fallthrough loop headers preceded by unconditional `B`, `BR`, or `RET` still
  emit `.p2align 4`;
* Verifies `toAsmWithAlign none` matches `toAsm` verbatim.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W3ZeroPeelFallNopArm64Test

open Kraken.AArch64
open LeanQbe.T.Arm64

open LeanQbeTest.T.Common.StrUtil (countLinesEq)

private def a64Nop : Directive := .instr ⟨.W64, .NOP⟩
private def a64B (l : String) : Directive := .instr ⟨.W64, .B (.label l)⟩
private def a64Br : Directive := .instr ⟨.W64, .BR (.low (.reg .X16) .W64)⟩
private def a64Ret : Directive := .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩
private def a64Bne (l : String) : Directive := .instr ⟨.W64, .B_cond .NE (.label l)⟩
private def a64Cbnz (l : String) : Directive :=
  .instr ⟨.W64, .CBNZ (.low (.reg .X0) .W64) (.label l)⟩

-- Arm64 fallthrough loops: >8-insn general loops emit 0 loop `.p2align 4` (`FallNOP=0`),
-- while top-level tiny (`<= 8` insn) call-free scan loops emit `.p2align 4`.
#guard
  let pLong : List Directive :=
    [ .label "a64_fall_long"
    , a64Nop
    , a64Bne ".La64_fall_long.exit"
    , .label ".La64_fall_long.lp" ] ++
    List.replicate 9 a64Nop ++
    [ a64Cbnz ".La64_fall_long.lp"
    , .label ".La64_fall_long.exit"
    , a64Ret ]
  let asmLong := toAsmAligned pLong
  let pTiny : List Directive :=
    [ .label "a64_fall"
    , a64Nop
    , a64Bne ".La64_fall.exit"
    , .label ".La64_fall.lp"
    , a64Nop
    , a64Cbnz ".La64_fall.lp"
    , .label ".La64_fall.exit"
    , a64Ret ]
  let asmTiny := toAsmAligned pTiny
  detectLoopHeaders pLong == [".La64_fall_long.lp"] &&
    detectNoFallLoopHeaders pLong == [] &&
    detectTinyFallLoopHeaders pLong == [] &&
    asmLong == entryAlignDirective ++ "\n" ++ toAsm pLong &&
    toAsmWithAlign none pLong == toAsm pLong &&
    detectTinyFallLoopHeaders pTiny == [".La64_fall.lp"] &&
    countLinesEq asmTiny loopAlignDirective == 2

-- Arm64 zero-fallthrough loops preceded by `B`, `BR`, and `RET` all align cleanly (`.p2align 4`),
-- while an adjacent fallthrough label `.La64_nf.adj` does NOT emit `.p2align 4`.
#guard
  let p : List Directive :=
    [ .label "a64_nf"
    , a64B ".La64_nf.b"
    , .label ".La64_nf.b"
    , .label ".La64_nf.adj"
    , a64Nop
    , a64Cbnz ".La64_nf.adj"
    , a64Bne ".La64_nf.b"
    , a64Ret
    , .label ".La64_nf.ret"
    , a64Nop
    , a64Cbnz ".La64_nf.ret"
    , a64Br
    , .label ".La64_nf.br"
    , a64Nop
    , a64Cbnz ".La64_nf.br"
    , a64Ret ]
  let asm := toAsmAligned p
  detectLoopHeaders p == [".La64_nf.b", ".La64_nf.adj", ".La64_nf.ret", ".La64_nf.br"] &&
    detectNoFallLoopHeaders p == [".La64_nf.b", ".La64_nf.ret", ".La64_nf.br"] &&
    countLinesEq asm loopAlignDirective == 4

end LeanQbeTest.T.W3ZeroPeelFallNopArm64Test
