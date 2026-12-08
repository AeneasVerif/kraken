module

import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Driver
import LeanQbe.T.Examples.LitmusProgsProg
import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Examples.ChaChaProg
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.MainHints
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.LitmusProgsProg
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.ChaChaProg
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.MainHints

/-!
# AArch64 Function-Entry & Loop-Header Alignment Tests (`PrintAlignArm64Test`)

Unit and compiled-IR `#guard` checks for `LeanQbe.T.Arm64.PrintAlign` and
`LeanQbe.T.Arm64.AsmV2.ElfLower`:
* `toAsmWithAlign none` matches `toAsm` verbatim;
* `toAsmAligned` emits `\t.p2align 4` before non-local function-entry labels and `.p2align 4`
  before backward-branch loop-header local labels (skipping forward branches and tail calls);
* `ElfLower.lowerDirectives` (`loopAlign = true`) aligns both non-local function-entry labels
  and zero-fallthrough backward-branch loop-header labels to 16-byte boundaries
  (`offset % 16 == 0`), suppresses fallthrough loop-header NOPs, and
  `lowerDirectives_closed_sound` stays `<= std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.PrintAlignArm64Test

open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2

private def mkB (l : String) : Directive := .instr ⟨.W64, .B (.label l)⟩
private def mkBne (l : String) : Directive := .instr ⟨.W64, .B_cond .NE (.label l)⟩
private def mkCbnz (l : String) : Directive :=
  .instr ⟨.W64, .CBNZ (.low (.reg .X0) .W64) (.label l)⟩
private def mkRet : Directive := .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩
private def mkMov01 : Directive :=
  match armGpr.mov (.reg .X0) (.reg .X1) with
  | d :: _ => d
  | [] => mkRet

private def countTrimmedAlign (asm : String) : Nat :=
  (asm.splitOn "\n").foldl (fun a ln =>
    if ln.trimAscii.toString == loopAlignDirective then a + 1 else a) 0

private def countEntryExact (asm : String) : Nat :=
  (asm.splitOn "\n").foldl (fun a ln =>
    if ln == entryAlignDirective then a + 1 else a) 0

private def alignTargets (asm : String) : List String :=
  let lines := (asm.splitOn "\n").map (·.trimAscii.toString)
  let rec go : List String → List String → List String
    | [], acc => acc.reverse
    | ln :: rest, acc =>
      let acc' := match rest with
        | lbl :: _ =>
          if ln == loopAlignDirective && lbl.endsWith ":" then
            (lbl.dropEnd 1).toString :: acc
          else acc
        | [] => acc
      go rest acc'
  go lines []

#guard entryAlignDirective == "\t.p2align 4"
#guard toAsmAligned [] == toAsm []

#guard
  let straight : List Directive := [.label "fn", mkMov01, mkRet]
  let selfTail : List Directive := [.label "fn", mkMov01, mkB "fn"]
  detectLoopHeaders straight == [] &&
    toAsmAligned straight == "\t.p2align 4\n" ++ toAsm straight &&
    detectLoopHeaders selfTail == [] &&
    toAsmAligned selfTail == "\t.p2align 4\n" ++ toAsm selfTail &&
    toAsmWithAlign none straight == toAsm straight

#guard
  let multiFn : List Directive :=
    [ .label "fn0", mkMov01, .label ".Lfn0.0", mkMov01, mkCbnz ".Lfn0.0", mkRet
    , .label "fn1", mkBne ".Lfn1.0", mkMov01, .label ".Lfn1.0", mkRet
    , .label "fn2", mkB ".Lfn2.0", .label ".Lfn2.0", mkMov01, mkCbnz ".Lfn2.0", mkRet ]
  let asm := toAsmAligned multiFn
  detectLoopHeaders multiFn == [".Lfn0.0", ".Lfn2.0"] &&
    detectNoFallLoopHeaders multiFn == [".Lfn2.0"] &&
    countEntryExact asm == 3 &&
    countTrimmedAlign asm == 4 &&
    alignTargets asm == ["fn0", "fn1", "fn2", ".Lfn2.0"] &&
    match lowerDirectives ["fn0", "fn1", "fn2"] multiFn true true with
    | .ok lm =>
      lm.relocs.isEmpty &&
      (lm.labels.filter fun l => l.name == ".Lfn0.0").all (fun l => l.offset == 4) &&
      (lm.labels.filter fun l =>
          l.name == "fn0" || l.name == "fn1" ||
          l.name == "fn2" || l.name == ".Lfn2.0").all
        (fun l => l.offset % 16 == 0)
    | .error _ => false

private def compileArmFns (fns : List Fn) : List Directive :=
  let hs := fns.map (Fn.computeHints armIsa armLegalTarget)
  match compile armIsa armLegalTarget fns hs with
  | .ok ds => ds
  | .error _ => []

#guard
  let lratDs := compileArmFns Examples.LratBytes.lratBytesFns
  let asm := toAsmAligned lratDs
  let globals := Examples.LratBytes.lratBytesFns.map (·.name)
  let hdrs := detectLoopHeaders lratDs
  let noFallHdrs := detectNoFallLoopHeaders lratDs
  countEntryExact asm == globals.length &&
    countTrimmedAlign asm == globals.length + noFallHdrs.length &&
    match lowerDirectives globals lratDs true true with
    | .ok lm =>
      lm.relocs.isEmpty &&
      hdrs.length > noFallHdrs.length &&
      (lm.labels.filter fun l => globals.contains l.name || noFallHdrs.contains l.name).all
        (fun l => l.offset % 16 == 0)
    | .error _ => false

#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_closed_sound

end LeanQbeTest.T.PrintAlignArm64Test
