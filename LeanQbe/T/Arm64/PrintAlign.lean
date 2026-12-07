module

public import LeanQbe.T.PrintAlignCommon
public import Kraken.AArch64.Print

/-!
# AArch64 Entry & Loop-Header Alignment Assembly Printer (`PrintAlign`)

Thin AArch64 instantiation of `LeanQbe.T.PrintAlignCommon`, emitting `\t.p2align 4` (16B)
before non-local function-entry `.label` directives and `.p2align 4` before zero-fallthrough
backward-branch loop-header `.label` directives (suppressing fallthrough `.p2align` NOPs).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Kraken.AArch64
open LeanQbe.T

/-- GNU assembler alignment directive emitted before AArch64 non-local function entries (16B). -/
def entryAlignDirective : String := "\t.p2align 4"

/-- GNU assembler alignment directive emitted before AArch64 backward-branch loop headers. -/
def loopAlignDirective : String := ".p2align 4"

private def labelOf? : Directive → Option String
  | .label l => some l
  | _ => none

private def jmpTarget? : Directive → Option String
  | .instr ⟨_, .B (.label l)⟩ => some l
  | .instr ⟨_, .B_cond _ (.label l)⟩ => some l
  | .instr ⟨_, .CBZ _ (.label l)⟩ => some l
  | .instr ⟨_, .CBNZ _ (.label l)⟩ => some l
  | .instr ⟨_, .TBZ _ _ (.label l)⟩ => some l
  | .instr ⟨_, .TBNZ _ _ (.label l)⟩ => some l
  | _ => none

private def isInsn : Directive → Bool
  | .instr _ => true
  | _ => false

private def isCall : Directive → Bool
  | .instr ⟨_, .BL _⟩ | .instr ⟨_, .BLR _⟩ => true
  | _ => false

private def isUncondTerm : Directive → Bool
  | .instr ⟨_, .B _⟩ | .instr ⟨_, .BR _⟩ | .instr ⟨_, .RET _⟩ => true
  | _ => false

/-- Return whether `l` is a backward-branch loop header in `p`. -/
def isLoopHeader (p : List Directive) (l : String) : Bool :=
  PrintAlignCommon.isLoopHeader labelOf? jmpTarget? p l

/-- Return all backward-branch loop-header labels in `p` in order of appearance. -/
def detectLoopHeaders (p : List Directive) : List String :=
  PrintAlignCommon.detectLoopHeaders labelOf? jmpTarget? p

/-- Return whether `l` is a zero-fallthrough backward-branch loop header in `p`. -/
def isNoFallLoopHeader (p : List Directive) (l : String) : Bool :=
  PrintAlignCommon.isNoFallLoopHeader labelOf? jmpTarget? isUncondTerm p l

/-- Return all zero-fallthrough backward-branch loop-header labels in `p` in order of
appearance. -/
def detectNoFallLoopHeaders (p : List Directive) : List String :=
  PrintAlignCommon.detectNoFallLoopHeaders labelOf? jmpTarget? isUncondTerm p

/-- Print `p` as newline-separated AArch64 assembly text without alignment insertion. -/
def toAsm (p : List Directive) : String :=
  String.intercalate "\n" (p.map Print.directive)

/-- Print `p` as AArch64 assembly, optionally inserting `alignDir?` before zero-fallthrough
backward-branch loop-header labels and `entryAlign?` before non-local function-entry labels.
When both are `none`, output matches `toAsm p` verbatim. -/
def toAsmWithAlign (alignDir? : Option String) (p : List Directive)
    (entryAlign? : Option String := none) : String :=
  PrintAlignCommon.printWithInnerAlign labelOf? jmpTarget? isInsn isCall isUncondTerm
    toAsm Print.directive alignDir? p entryAlign? none

/-- Print `p` as AArch64 assembly with `\t.p2align 4` before non-local function entries and
`.p2align 4` before zero-fallthrough backward-branch loop headers. -/
def toAsmAligned (p : List Directive) : String :=
  toAsmWithAlign (some loopAlignDirective) p (some entryAlignDirective)

end LeanQbe.T.Arm64
