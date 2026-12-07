module

import LeanQbe.T.PrintAlignCommon
meta import LeanQbe.T.PrintAlignCommon

/-!
# Target-Generic Entry & Loop Alignment Helper Tests (`PrintAlignTest`)

Arch-neutral unit tests for `LeanQbe.T.PrintAlignCommon` covering:
* `none`/`none` verbatim delegation to `printPlain`;
* combined x86-64 style `.p2align 4` entry alignment + `.p2align 5,,12` loop-header alignment;
* `printWithInnerAlign` `.p2align 5` zero-fallthrough small-innermost call-free loop promotion,
  `.p2align 5,,12` on other zero-fallthrough loops (outer / call / large), and `FallNOP=0`
  suppression on fallthrough loop headers;
* Arm64 style `.p2align 4` loop-header alignment with `entryAlign? := none`;
* cross-function/self tail-call immunity (`isLocalLabel` prevents entry labels from becoming
  loop headers even when targeted by a backward branch).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.PrintAlignTest

open LeanQbe.T.PrintAlignCommon

private inductive MockDir where
  | label (name : String)
  | jmpl (tgt : String)
  | jccl (tgt : String)
  | call (callee : String)
  | ret
  | insn (text : String)
  deriving Repr, BEq

private def mLabelOf? : MockDir → Option String
  | .label l => some l
  | _ => none

private def mJmpTgt? : MockDir → Option String
  | .jmpl l => some l
  | .jccl l => some l
  | _ => none

private def mIsInsn : MockDir → Bool
  | .label _ => false
  | _ => true

private def mIsCall : MockDir → Bool
  | .call _ => true
  | _ => false

private def mIsUncond : MockDir → Bool
  | .jmpl _ => true
  | .ret => true
  | _ => false

private def mPrintDir : MockDir → String
  | .label l => s!"{l}:"
  | .jmpl l => s!"  jmp {l}"
  | .jccl l => s!"  jne {l}"
  | .call c => s!"  call {c}"
  | .ret => "  ret"
  | .insn s => s!"  {s}"

private def mPrintPlain (ds : List MockDir) : String :=
  String.intercalate "\n" (ds.map mPrintDir)

private def twoFnSample : List MockDir :=
  [ .label "fn0", .label ".Lfn0.0", .insn "nop", .jccl ".Lfn0.0", .ret
  , .label "fn1", .jmpl "fn0", .label ".Lfn1.0", .ret ]

private def innerCasesSample : List MockDir :=
  [ .label "fn_nest"
  , .jmpl ".Louter"
  , .label ".Louter"
  , .jmpl ".Linner"
  , .label ".Linner"
  , .insn "add", .jccl ".Linner"
  , .jccl ".Louter"
  , .ret
  , .label "fn_fall"
  , .label ".Lfall_lp"
  , .insn "add", .jccl ".Lfall_lp"
  , .ret
  , .label "fn_call"
  , .jmpl ".Lcall_lp"
  , .label ".Lcall_lp"
  , .call "helper", .jccl ".Lcall_lp"
  , .ret
  , .label "fn_big"
  , .jmpl ".Lbig_lp"
  , .label ".Lbig_lp"
  , .insn "i1", .insn "i2", .insn "i3", .insn "i4", .jccl ".Lbig_lp"
  , .ret ]

#guard isLocalLabel ".Lfn0.0" && isLocalLabel "fn0.L1" &&
  !isLocalLabel "fn0" && !isLocalLabel "main"

#guard detectLoopHeaders mLabelOf? mJmpTgt? twoFnSample == [".Lfn0.0"]

#guard printWithAlign mLabelOf? mJmpTgt? mPrintPlain mPrintDir none twoFnSample ==
  mPrintPlain twoFnSample

#guard printWithAlign mLabelOf? mJmpTgt? mPrintPlain mPrintDir (some ".p2align 5,,12")
    twoFnSample (some ".p2align 4") ==
  ".p2align 4\nfn0:\n.p2align 5,,12\n.Lfn0.0:\n  nop\n  jne .Lfn0.0\n  ret\n" ++
  ".p2align 4\nfn1:\n  jmp fn0\n.Lfn1.0:\n  ret"

#guard printWithAlign mLabelOf? mJmpTgt? mPrintPlain mPrintDir (some ".p2align 4")
    twoFnSample none ==
  "fn0:\n.p2align 4\n.Lfn0.0:\n  nop\n  jne .Lfn0.0\n  ret\nfn1:\n  jmp fn0\n.Lfn1.0:\n  ret"

#guard detectLoopHeaders mLabelOf? mJmpTgt? innerCasesSample ==
  [".Louter", ".Linner", ".Lfall_lp", ".Lcall_lp", ".Lbig_lp"]

#guard detectNoFallLoopHeaders mLabelOf? mJmpTgt? mIsUncond innerCasesSample ==
  [".Louter", ".Linner", ".Lcall_lp", ".Lbig_lp"]

#guard detectSmallInnerLoopHeaders mLabelOf? mJmpTgt? mIsInsn mIsCall mIsUncond
    innerCasesSample 4 == [".Linner"]

#guard printWithInnerAlign mLabelOf? mJmpTgt? mIsInsn mIsCall mIsUncond mPrintPlain mPrintDir
    (some ".p2align 5,,12") innerCasesSample (some ".p2align 4") (some ".p2align 5") 4 ==
  ".p2align 4\nfn_nest:\n  jmp .Louter\n.p2align 5,,12\n.Louter:\n  jmp .Linner\n" ++
  ".p2align 5\n.Linner:\n  add\n  jne .Linner\n  jne .Louter\n  ret\n" ++
  ".p2align 4\nfn_fall:\n.Lfall_lp:\n  add\n  jne .Lfall_lp\n  ret\n" ++
  ".p2align 4\nfn_call:\n  jmp .Lcall_lp\n.p2align 5,,12\n.Lcall_lp:\n" ++
  "  call helper\n  jne .Lcall_lp\n  ret\n" ++
  ".p2align 4\nfn_big:\n  jmp .Lbig_lp\n.p2align 5,,12\n.Lbig_lp:\n" ++
  "  i1\n  i2\n  i3\n  i4\n  jne .Lbig_lp\n  ret"

end LeanQbeTest.T.PrintAlignTest
