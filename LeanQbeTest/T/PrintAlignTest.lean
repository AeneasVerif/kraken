module

import LeanQbe.T.PrintAlignCommon
meta import LeanQbe.T.PrintAlignCommon

/-!
# Target-Generic Entry & Loop Alignment Helper Tests (`PrintAlignTest`)

Arch-neutral unit tests for `LeanQbe.T.PrintAlignCommon` covering:
* `none`/`none` verbatim delegation to `printPlain`;
* combined x86-64 style `.p2align 4` entry alignment + `.p2align 5,,12` loop-header alignment;
* Arm64 style `.p2align 4` loop-header alignment with `entryAlign? := none`;
* cross-function/self tail-call immunity (`isLocalLabel` prevents entry labels from becoming
  loop headers even when targeted by a backward branch).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.PrintAlignTest

open LeanQbe.T.PrintAlignCommon

private inductive MockDir where
  | label (name : String)
  | jback (tgt : String)
  | insn (text : String)
  deriving Repr, BEq

private def mLabelOf? : MockDir → Option String
  | .label l => some l
  | _ => none

private def mJmpTgt? : MockDir → Option String
  | .jback l => some l
  | _ => none

private def mPrintDir : MockDir → String
  | .label l => s!"{l}:"
  | .jback l => s!"  jmp {l}"
  | .insn s => s!"  {s}"

private def mPrintPlain (ds : List MockDir) : String :=
  String.intercalate "\n" (ds.map mPrintDir)

private def twoFnSample : List MockDir :=
  [ .label "fn0", .label ".Lfn0.0", .insn "nop", .jback ".Lfn0.0", .insn "ret"
  , .label "fn1", .jback "fn0", .label ".Lfn1.0", .insn "ret" ]

#guard isLocalLabel ".Lfn0.0" && isLocalLabel "fn0.L1" &&
  !isLocalLabel "fn0" && !isLocalLabel "main"

#guard detectLoopHeaders mLabelOf? mJmpTgt? twoFnSample == [".Lfn0.0"]

#guard printWithAlign mLabelOf? mJmpTgt? mPrintPlain mPrintDir none twoFnSample ==
  mPrintPlain twoFnSample

#guard printWithAlign mLabelOf? mJmpTgt? mPrintPlain mPrintDir (some ".p2align 5,,12")
    twoFnSample (some ".p2align 4") ==
  ".p2align 4\nfn0:\n.p2align 5,,12\n.Lfn0.0:\n  nop\n  jmp .Lfn0.0\n  ret\n" ++
  ".p2align 4\nfn1:\n  jmp fn0\n.Lfn1.0:\n  ret"

#guard printWithAlign mLabelOf? mJmpTgt? mPrintPlain mPrintDir (some ".p2align 4")
    twoFnSample none ==
  "fn0:\n.p2align 4\n.Lfn0.0:\n  nop\n  jmp .Lfn0.0\n  ret\nfn1:\n  jmp fn0\n.Lfn1.0:\n  ret"

end LeanQbeTest.T.PrintAlignTest
