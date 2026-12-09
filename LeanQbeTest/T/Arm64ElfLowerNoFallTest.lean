module

import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.BlockLayout
import LeanQbe.T.Arm64.BlockLayoutLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.BlockLayout

/-!
# Arm64 `ElfLower` Zero-FallNOP & `armLayoutDirs` Tail-Block Dedup Tests (`Arm64ElfLowerNoFallTest`)

Focused unit tests for:
1. `Arm64.AsmV2.ElfLower.lowerDirectives` (`loopAlign = true`):
   - General (`> 8`-insn) fallthrough loop headers insert `0` executed fallthrough `NOP`s
     (matching `PrintAlign`, `FallNOP=0`), while zero-fallthrough, tiny (`<= 8` insn), nested
     scan (`<= 12` insn), and multi-backedge (`>= 3`) headers align to 16B (`% 16 == 0`) with
     `.text` `sh_addralign = 16`;
2. `Arm64.armLayoutDirs` identical tail-block, copy-trampoline, and 2-round cascading deduplication
   plus `BL` return-continuation preservation;
3. `#assert_std3` axiom checks on all modified/downstream Arm64 `ElfLower` and `BlockLayout`
   soundness theorems.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64ElfLowerNoFallTest

open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2

private def aLbl (s : String) : Directive := .label s
private def aB (s : String) : Directive := .instr ⟨.W64, .B (.label s)⟩
private def aBeq (s : String) : Directive := .instr ⟨.W64, .B_cond .EQ (.label s)⟩
private def aCbnz (s : String) : Directive :=
  .instr ⟨.W64, .CBNZ (.low (.reg .X0) .W64) (.label s)⟩
private def aBl (s : String) : Directive := .instr ⟨.W64, .BL (.label s)⟩
private def aRet : Directive := .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩
private def aMov01 : Directive := armMovToX .X0 (.reg .X1)
private def aMov23 : Directive := armMovToX .X2 (.reg .X3)

private def countDir (target : Directive) (ds : List Directive) : Nat :=
  ds.foldl (fun acc d => if d == target then acc + 1 else acc) 0

/-! ## 1. `ElfLower` Fallthrough Loop Header Zero-NOP Parity -/

-- General (>8-insn) fallthrough loop `.Lf.loop` starts at byte 4 (`1` instruction after `f`),
-- NOT padded to 16: total code size is `11 * 4 = 44` bytes (`0` fallthrough NOPs).
#guard
  let fallLoop : List Directive :=
    [aLbl "f", aMov01, aLbl ".Lf.loop"] ++ List.replicate 8 aMov23 ++ [aCbnz ".Lf.loop", aRet]
  detectLoopHeaders fallLoop == [".Lf.loop"] &&
  detectNoFallLoopHeaders fallLoop == [] &&
  detectTinyFallLoopHeaders fallLoop == [] &&
  match lowerDirectives ["f"] fallLoop true true with
  | .ok lm =>
    lm.blob.codeEnd == 44 &&
    lm.blob.bytes.size == 44 &&
    (toElf64Input lm).textAlign == 16 &&
    (lm.labels.find? (·.name == ".Lf.loop")).map (·.offset) == some 4
  | .error _ => false

-- Zero-fallthrough loop `.Lg.loop` (preceded by unconditional `B .Lg.entry`) IS padded to 16B:
-- `1` pre-branch insn (`4 B`) + `3` NOPs (`12 B`) places `.Lg.loop` at byte `16`.
#guard
  let noFallLoop : List Directive :=
    [ aLbl "g", aB ".Lg.entry"
    , aLbl ".Lg.loop", aMov23
    , aLbl ".Lg.entry", aCbnz ".Lg.loop", aRet ]
  detectNoFallLoopHeaders noFallLoop == [".Lg.loop"] &&
  match lowerDirectives ["g"] noFallLoop true true with
  | .ok lm =>
    (lm.labels.find? (·.name == ".Lg.loop")).map (·.offset) == some 16 &&
    (toElf64Input lm).textAlign == 16 &&
    lm.blob.codeEnd == 28
  | .error _ => false

/-! ## 2. `armLayoutDirs` Tail-Block, Cascading, and Call-Continuation Tests (`rfl`) -/

/-- Two identical exit tail blocks (`.Le1` and `.Le2`: `mov x0, x1; ret`) collapse to 1 body. -/
private def armDupExitProg : List Directive :=
  [ aLbl "fn_exit"
  , aBeq ".Le1"
  , aCbnz ".Le2"
  , aRet
  , aLbl ".Le1", aMov01, aRet
  , aLbl ".Le2", aMov01, aRet ]

example : countDir aMov01 (armLayoutDirs armDupExitProg) = 1 := rfl
example : (armLayoutDirs armDupExitProg).contains (aLbl ".Le1") = true := rfl
example : (armLayoutDirs armDupExitProg).contains (aLbl ".Le2") = true := rfl

/-- Two-round cascading duplicate tails:
Round 1 merges `.Lx2 -> .Lx1` (`mov x2, x3; b .Ljoin`), exposing Round 2 merge `.Ly2 -> .Ly1`
(`mov x0, x1; b .Lx1` vs `mov x0, x1; b .Lx2`). -/
private def armCascadeProg : List Directive :=
  [ aLbl "fn_casc"
  , aBeq ".Ly1"
  , aCbnz ".Ly2"
  , aLbl ".Ljoin", aRet
  , aLbl ".Ly1", aMov01, aB ".Lx1"
  , aLbl ".Ly2", aMov01, aB ".Lx2"
  , aLbl ".Lx1", aMov23, aB ".Ljoin"
  , aLbl ".Lx2", aMov23, aB ".Ljoin" ]

example : countDir aMov01 (armLayoutDirs armCascadeProg) = 1 := rfl
example : countDir aMov23 (armLayoutDirs armCascadeProg) = 1 := rfl

/-- Call return-continuation blocks immediately following `BL` must never be dropped even when
identical (`bl work; .Lc1: mov x0, x1; ret` vs `bl work; .Lc2: mov x0, x1; ret`). -/
private def armCallContProg : List Directive :=
  [ aLbl "fn_call"
  , aBeq ".Larm2"
  , aBl "work", aLbl ".Lc1", aMov01, aRet
  , aLbl ".Larm2"
  , aBl "work", aLbl ".Lc2", aMov01, aRet ]

example : countDir aMov01 (armLayoutDirs armCallContProg) = 2 := rfl

/-! ## 3. Constructive Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_closed_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.toElf64Input_wf
#assert_std3 LeanQbe.T.Arm64.AsmV2.toElf64Input_defined_reloc_not_undef
#assert_std3 LeanQbe.T.Arm64.armLayoutDirs_label_mem_of_mem
#assert_std3 LeanQbe.T.Arm64.armLayoutDirs_labelsUnique
#assert_std3 LeanQbe.T.Arm64.arm_lowerFn_layout_pair_correct

end LeanQbeTest.T.Arm64ElfLowerNoFallTest

end
