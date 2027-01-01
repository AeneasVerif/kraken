module

public import Kraken.Layout

@[expose] public section
/-!
# Shared Assembly Printer Helpers (`Kraken.PrintKit`)
-/
namespace Kraken.PrintKit

def op1 (mn a : String) : String := s!"{mn} {a}"
def op2 (mn a b : String) : String := s!"{mn} {a}, {b}"
def op3 (mn a b c : String) : String := s!"{mn} {a}, {b}, {c}"
def op4 (mn a b c d : String) : String := s!"{mn} {a}, {b}, {c}, {d}"

def parenAdd (a b : String) : String := s!"({a} + {b})"
def parenSub (a b : String) : String := s!"({a} - {b})"

def byteArrayDirective (bs : ByteArray) : String :=
  ".byte " ++ ", ".intercalate (bs.toList.map toString)

def dataWordDirectiveWith (w2 w4 w8 : String) : Nat → String
  | 1 => ".byte" | 2 => w2 | 4 => w4 | 8 => w8
  | n => s!".{n}byte"

def directiveWith {Instr Const : Type}
    (printInstr : Instr → String) (printWordDir : Nat → String) (printConst : Const → String) :
    Directive Instr Const → String
  | .instr i => printInstr i
  | .label l => s!"{l}:"
  | .byteArray bs => byteArrayDirective bs
  | .word n e => s!"{printWordDir n} {printConst e}"
  | .align a none => s!".align {a}"
  | .align a (some p) => s!".align {a}, {p}"
  | .nop none => ".nop"
  | .nop (some n) => s!".nop {n}"
  | .nops n => s!".nops {n}"

def printProgram {Instr Const : Type}
    (printDir : Directive Instr Const → String) (p : Program Instr Const) : String :=
  "\n".intercalate (p.map printDir)

#guard op2 "mov" "rax" "rbx" == "mov rax, rbx"
#guard op3 "add" "x0" "x1" "x2" == "add x0, x1, x2"
#guard op4 "madd" "x0" "x1" "x2" "x3" == "madd x0, x1, x2, x3"
#guard byteArrayDirective ⟨#[1, 2, 255]⟩ == ".byte 1, 2, 255"
#guard dataWordDirectiveWith ".short" ".long" ".quad" 4 == ".long"
#guard dataWordDirectiveWith ".hword" ".word" ".xword" 8 == ".xword"
#guard dataWordDirectiveWith ".half" ".word" ".dword" 3 == ".3byte"

end Kraken.PrintKit
