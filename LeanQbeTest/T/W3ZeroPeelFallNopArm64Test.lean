module

import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Arm64.PrintAlign

/-!
# Wave-3 V1 (`PrintAlign` FallNOP=0) AArch64 Unit Tests (`W3ZeroPeelFallNopArm64Test`)

AArch64 companion to `W3ZeroPeelFallNopTest` (zero `Kraken.X64` / `Amd64` imports):
* Verifies fallthrough loop headers (after entry, ALU, conditional branch, or adjacent labels)
  emit zero loop `.p2align 4` directives under `LeanQbe.T.Arm64.toAsmAligned` (`FallNOP=0`);
* Verifies zero-fallthrough loop headers preceded by unconditional `B`, `BR`, or `RET` still
  emit `.p2align 4`;
* Verifies `toAsmWithAlign none` matches `toAsm` verbatim.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W3ZeroPeelFallNopArm64Test

open Kraken.AArch64
open LeanQbe.T.Arm64

private def countLinesEq (asm target : String) : Nat :=
  (asm.splitOn "\n").foldl
    (fun acc ln => if ln.trimAscii.toString == target then acc + 1 else acc) 0

private def a64Nop : Directive := .instr ⟨.W64, .NOP⟩
private def a64B (l : String) : Directive := .instr ⟨.W64, .B (.label l)⟩
private def a64Br : Directive := .instr ⟨.W64, .BR (.low (.reg .X16) .W64)⟩
private def a64Ret : Directive := .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩
private def a64Bne (l : String) : Directive := .instr ⟨.W64, .B_cond .NE (.label l)⟩
private def a64Cbnz (l : String) : Directive :=
  .instr ⟨.W64, .CBNZ (.low (.reg .X0) .W64) (.label l)⟩

-- Arm64 fallthrough loops (after entry, after ALU, after conditional branch): 0 loop `.p2align 4`.
#guard
  let p : List Directive :=
    [ .label "a64_fall"
    , a64Nop
    , a64Bne ".La64_fall.exit"
    , .label ".La64_fall.lp"
    , a64Nop
    , a64Cbnz ".La64_fall.lp"
    , .label ".La64_fall.exit"
    , a64Ret ]
  let asm := toAsmAligned p
  detectLoopHeaders p == [".La64_fall.lp"] &&
    detectNoFallLoopHeaders p == [] &&
    asm == entryAlignDirective ++ "\n" ++ toAsm p &&
    toAsmWithAlign none p == toAsm p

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
