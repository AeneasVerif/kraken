module

public import LeanQbe.T.PrintAlignCommon
public import Kraken.X64.PrintATT

/-!
# x86-64 Entry & Loop-Header Alignment AT&T Printer (`PrintATTAlign`)

Thin x86-64 instantiation of `LeanQbe.T.PrintAlignCommon`, emitting `.p2align 4` before non-local
function-entry `.label` directives, unconditional `.p2align 5` (32B) before zero-fallthrough
small-innermost call-free backward-branch loop headers and top-level tiny (`<= 8` insns)
call-free scan loops, and `.p2align 5,,12` before all other zero-fallthrough backward-branch
loop-header `.label` directives, innermost nested call-free scan loops (`<= 12` insns), and
`>= 3`-backedge call-free fallthrough loop headers (keeping `FallNOP = 0` on all remaining
general fallthrough loops).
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

/-- Return all zero-fallthrough small-innermost call-free loop-header labels in `p` in order. -/
def detectSmallInnerLoopHeaders (p : List Directive)
    (maxInsns : Nat := PrintAlignCommon.defaultSmallLoopMaxInsns) : List Label :=
  PrintAlignCommon.detectSmallInnerLoopHeaders
    labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns

/-- Return all top-level tiny call-free scan loop-header labels in `p` in order. -/
def detectTinyFallLoopHeaders (p : List Directive)
    (maxInsns : Nat := PrintAlignCommon.defaultTinyFallLoopMaxInsns) : List Label :=
  PrintAlignCommon.detectTinyFallLoopHeaders
    labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns

/-- Return all innermost call-free nested scan loop-header labels in `p` in order. -/
def detectNestedScanLoopHeaders (p : List Directive)
    (maxInsns : Nat := PrintAlignCommon.defaultNestedScanLoopMaxInsns) : List Label :=
  PrintAlignCommon.detectNestedScanLoopHeaders
    labelOf? jmpTarget? isInsn isCall isUncondTerm p maxInsns

/-- Return all call-free multi-backedge fallthrough loop-header labels in `p` in order. -/
def detectMultiBackEdgeLoopHeaders (p : List Directive)
    (minBackEdges : Nat := PrintAlignCommon.defaultMultiBackEdgeMin) : List Label :=
  PrintAlignCommon.detectMultiBackEdgeLoopHeaders
    labelOf? jmpTarget? isInsn isCall isUncondTerm p minBackEdges

private def nopLenOfWidths? : Width → Width → Option Nat
  | .W64, .W64 => some 1
  | .W64, .W16 => some 2
  | .W64, .W32 => some 3
  | .W64, .W8  => some 4
  | .W32, .W64 => some 5
  | .W32, .W32 => some 6
  | .W32, .W16 => some 7
  | .W32, .W8  => some 8
  | .W16, .W64 => some 9
  | _, _ => none

private def isTablePadNop : Directive → Bool
  | .instr (.regular .W64 .W32 .nop) => true
  | _ => false

private def isRelJmp : Directive → Bool
  | .instr (.regular _ _ (.jmp (.rel _))) => true
  | _ => false

private def tagTableJmpsAux (acc : Array (Directive × Bool)) (prev : Directive) :
    List Directive → List (Directive × Bool)
  | [] => (acc.push (prev, false)).toList
  | dNext :: rest =>
    tagTableJmpsAux (acc.push (prev, isTablePadNop dNext && isRelJmp prev)) dNext rest

private def tagTableJmps : List Directive → List (Directive × Bool)
  | [] => []
  | d :: rest => tagTableJmpsAux #[] d rest

/-- Print a single directive in GNU/LLVM AT&T syntax, emitting `.nops <n>` for multi-byte NOPs
(`n > 1`) because GNU `as` parses `nop <n>` as an 8-byte memory-operand `nopl 0x<n>`. -/
def printATTDir : Directive → String
  | .instr (.regular aw w .nop) =>
    match nopLenOfWidths? aw w with
    | some n => if n ≤ 1 then "nop" else s!".nops {n}"
    | none => "nop"
  | d => ATT.directive d

private def printTaggedATTDir : Directive × Bool → String
  | (.instr (.regular aw _ (.jmp t)), true) => s!"jmp.d32 {ATT.target aw t}"
  | (d, _) => printATTDir d

/-- Print `p` in AT&T syntax, optionally inserting `innerAlignDir?` before zero-fallthrough
small-innermost loop-header labels (and top-level tiny call-free scan loops `<= tinyFallMaxInsns`
even on fallthrough), `alignDir?` before other zero-fallthrough backward-branch loop-header
labels (plus innermost nested call-free scan loops `<= nestedScanMaxInsns` and multi-backedge
`>= multiBackEdgeMin` headers), and `entryAlign?` before non-local function-entry labels.
Call-table trampoline slots `[jmp rel, nop 3]` are emitted as `jmp.d32` + `.nops 3` so GNU `as`
and `clang` preserve the exact 8-byte slot stride. -/
def toATTWithAlign (alignDir? : Option String) (p : List Directive)
    (entryAlign? : Option String := none)
    (innerAlignDir? : Option String := none)
    (tinyFallMaxInsns : Nat := 0)
    (nestedScanMaxInsns : Nat := 0)
    (multiBackEdgeMin : Nat := 0)
    (fallAlignDir? : Option String := none)
    (requireNoFall : Bool := true) : String :=
  let tagged := tagTableJmps p
  let printPlain (xs : List (Directive × Bool)) : String :=
    String.intercalate "\n" (xs.map printTaggedATTDir)
  PrintAlignCommon.printWithInnerAlign (fun x => labelOf? x.1) (fun x => jmpTarget? x.1)
    (fun x => isInsn x.1) (fun x => isCall x.1) (fun x => isUncondTerm x.1)
    printPlain printTaggedATTDir alignDir? tagged entryAlign? innerAlignDir?
    PrintAlignCommon.defaultSmallLoopMaxInsns requireNoFall tinyFallMaxInsns
    nestedScanMaxInsns multiBackEdgeMin fallAlignDir?

/-- Print `p` in AT&T syntax with `.p2align 4` before non-local function entries, `.p2align 5`
before zero-fallthrough small-innermost call-free loop headers and top-level tiny (`<= 8` insns)
call-free scan loops, and `.p2align 5,,12` before all other zero-fallthrough backward-branch loop
headers, innermost nested call-free scan loops (`<= 12` insns), and `>= 3`-backedge call-free
fallthrough loop headers. -/
def toATTAligned (p : List Directive) : String :=
  toATTWithAlign (some loopAlignDirective) p
    (some entryAlignDirective) (some innerLoopAlignDirective)
    PrintAlignCommon.defaultTinyFallLoopMaxInsns
    PrintAlignCommon.defaultNestedScanLoopMaxInsns
    PrintAlignCommon.defaultMultiBackEdgeMin

end LeanQbe.T.Amd64
