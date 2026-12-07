module

public import LeanQbe.T.PrintAlignCommon
public import Kraken.X64.PrintATT

/-!
# x86-64 Entry & Loop-Header Alignment AT&T Printer (`PrintATTAlign`)

Thin x86-64 instantiation of `LeanQbe.T.PrintAlignCommon`, emitting `.p2align 4` before non-local
function-entry `.label` directives, unconditional `.p2align 5` (32B) before zero-fallthrough
small-innermost call-free backward-branch loop headers, and `.p2align 5,,12` before all other
zero-fallthrough backward-branch loop-header `.label` directives (suppressing fallthrough
`.p2align` NOPs).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open Kraken.X64
open LeanQbe.T

/-- GNU assembler alignment directive emitted before x86-64 function entries (strictly 16B). -/
def entryAlignDirective : String := ".p2align 4"

/-- GNU assembler alignment directive emitted before general x86-64 backward-branch loop headers. -/
def loopAlignDirective : String := ".p2align 5,,12"

/-- GNU assembler alignment directive emitted before small-innermost x86-64 loop headers (32B). -/
def innerLoopAlignDirective : String := ".p2align 5"

private def labelOf? : Directive → Option Label
  | .label l => some l
  | _ => none

private def jmpTarget? : Directive → Option Label
  | .instr (.regular _ _ (.jcc _ l)) => some l
  | .instr (.regular _ _ (.jmp (.rel (.label l)))) => some l
  | .instr (.regular _ _ (.jmp (.rel (.sub (.label l) .after_current_instruction)))) => some l
  | _ => none

private def isInsn : Directive → Bool
  | .instr _ => true
  | _ => false

private def isCall : Directive → Bool
  | .instr (.regular _ _ (.call _)) => true
  | _ => false

private def isUncondTerm : Directive → Bool
  | .instr (.regular _ _ (.jmp _)) => true
  | .instr (.regular _ _ .ret) => true
  | _ => false

/-- Return whether `l` is a backward-branch loop header in `p`. -/
def isLoopHeader (p : List Directive) (l : Label) : Bool :=
  PrintAlignCommon.isLoopHeader labelOf? jmpTarget? p l

/-- Return all backward-branch loop-header labels in `p` in order of appearance. -/
def detectLoopHeaders (p : List Directive) : List Label :=
  PrintAlignCommon.detectLoopHeaders labelOf? jmpTarget? p

/-- Return whether `l` is a zero-fallthrough backward-branch loop header in `p`. -/
def isNoFallLoopHeader (p : List Directive) (l : Label) : Bool :=
  PrintAlignCommon.isNoFallLoopHeader labelOf? jmpTarget? isUncondTerm p l

/-- Return all zero-fallthrough backward-branch loop-header labels in `p` in order of
appearance. -/
def detectNoFallLoopHeaders (p : List Directive) : List Label :=
  PrintAlignCommon.detectNoFallLoopHeaders labelOf? jmpTarget? isUncondTerm p

/-- Return whether `l` is a zero-fallthrough small-innermost call-free loop header in `p`. -/
def isSmallInnerLoopHeader (p : List Directive) (l : Label)
    (maxInsns : Nat := PrintAlignCommon.defaultSmallLoopMaxInsns) : Bool :=
  (PrintAlignCommon.smallInnerLoopHeaderSet
    labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns).contains l

/-- Return all zero-fallthrough small-innermost call-free loop-header labels in `p` in order. -/
def detectSmallInnerLoopHeaders (p : List Directive)
    (maxInsns : Nat := PrintAlignCommon.defaultSmallLoopMaxInsns) : List Label :=
  PrintAlignCommon.detectSmallInnerLoopHeaders
    labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns

/-- Print `p` in AT&T syntax, optionally inserting `innerAlignDir?` before zero-fallthrough
small-innermost loop-header labels, `alignDir?` before other zero-fallthrough backward-branch
loop-header labels (suppressing fallthrough `.p2align` NOPs), and `entryAlign?` before non-local
function-entry labels. -/
def toATTWithAlign (alignDir? : Option String) (p : List Directive)
    (entryAlign? : Option String := none)
    (innerAlignDir? : Option String := none) : String :=
  PrintAlignCommon.printWithInnerAlign labelOf? jmpTarget? isInsn isCall isUncondTerm
    Kraken.X64.toATT ATT.directive alignDir? p entryAlign? innerAlignDir?

/-- Print `p` in AT&T syntax with `.p2align 4` before non-local function entries, `.p2align 5`
before zero-fallthrough small-innermost call-free loop headers, and `.p2align 5,,12` before all
other zero-fallthrough backward-branch loop headers. -/
def toATTAligned (p : List Directive) : String :=
  toATTWithAlign (some loopAlignDirective) p
    (some entryAlignDirective) (some innerLoopAlignDirective)

end LeanQbe.T.Amd64
