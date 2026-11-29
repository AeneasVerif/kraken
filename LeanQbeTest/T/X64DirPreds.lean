module

public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.IselLemmas5
public import LeanQbeTest.T.RegaTestKit

/-!
# SysV x64 Directive Inspection Predicates (`X64DirPreds`)

Directive-matching predicates and `RegaTestKit` wrappers for testing instruction selection,
flag reuse, and zero-extension elision on `x64Target`. This module imports ONLY x86-64
constructs and never imports `Kraken.AArch64` or `Arm64`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.X64DirPreds

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.RegaTestKit

export LeanQbeTest.T.RegaTestKit (countDirs)

def x64HintsOf (fs : List Fn) : List x64Target.toIsa.Hints :=
  hintsOf x64Target x64LegalTarget fs

def x64Chk (fs : List Fn) (exs : List (SigEntry × Nat) := []) (maxBound : Nat := 2048) : Bool :=
  chk x64Target x64Layout x64LegalTarget fs exs maxBound

def x64Code (fs : List Fn) (exs : List (SigEntry × Nat) := []) : List Directive :=
  codeOf x64Target x64LegalTarget fs exs

def isJmpDir : Directive → Bool
  | .instr (.regular _ _ (.jmp _)) => true
  | _ => false

def isSetccDir : Directive → Bool
  | .instr (.regular _ _ (.setcc _ _)) => true
  | _ => false

def isSelfMov32 : Directive → Bool
  | .instr (.regular _ .W32 (.mov (.reg (.low a .W32)) (.regOrMem (.reg (.low b .W32))))) =>
    a == b
  | _ => false

def isTestDir : Directive → Bool
  | .instr (.regular _ _ (.test _ _)) => true
  | _ => false

def isCmpDir : Directive → Bool
  | .instr (.regular _ _ (.cmp _ _)) => true
  | _ => false

def isAndDir : Directive → Bool
  | .instr (.regular _ _ (.and _ _)) => true
  | _ => false

def isLabelDir : Directive → Bool
  | .label _ => true
  | _ => false

def isJccDir : Directive → Bool
  | .instr (.regular _ _ (.jcc _ _)) => true
  | _ => false

def isXorDir : Directive → Bool
  | .instr (.regular _ _ (.xor _ _)) => true
  | _ => false

def isMoviZeroDir : Directive → Bool
  | .instr (.regular _ .W32 (.mov (.reg _) (.imm (.int64 ⟨0⟩)))) => true
  | .instr (.regular _ .W64 (.mov (.reg _) (.imm (.int64 ⟨0⟩)))) => true
  | _ => false

def isShlDir : Directive → Bool
  | .instr (.regular _ _ (.shl _ _)) => true
  | _ => false

def isLeaDir : Directive → Bool
  | .instr (.regular _ _ (.lea _ _)) => true
  | _ => false

def isLea32 : Directive → Bool
  | .instr (.regular _ .W32 (.lea _ _)) => true
  | _ => false

def isLea64 : Directive → Bool
  | .instr (.regular _ .W64 (.lea _ _)) => true
  | _ => false

def isLeaAny (d : Directive) : Bool :=
  isLea32 d || isLea64 d

def isMulxDir : Directive → Bool
  | .instr (.regular _ _ (.mulx _ _ _)) => true
  | _ => false

def isMovzxDir : Directive → Bool
  | .instr (.regular _ _ (.movzx _ _)) => true
  | _ => false

def isMovzxOrSxDir : Directive → Bool
  | .instr (.regular _ _ (.movzx _ _)) => true
  | .instr (.regular _ _ (.movsx _ _)) => true
  | _ => false

def isRspAdjDir : Directive → Bool
  | .instr (.regular _ .W64 (.add (.reg (.low .rsp .W64)) _))
  | .instr (.regular _ .W64 (.sub (.reg (.low .rsp .W64)) _)) => true
  | _ => false

end LeanQbeTest.T.X64DirPreds
