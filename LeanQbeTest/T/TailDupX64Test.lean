module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.X64DirPreds
import LeanQbeTest.T.TailDupDualCommon
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.TailDup
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.X64DirPreds
meta import LeanQbeTest.T.TailDupDualCommon

/-!
# Downstream x86-64 (`x64Target`) Lowering Tests for `LeanQbe.T.TailDup`

Verifies end-to-end compilation (`Rega.lowerFn` + `checkCompile`) through `x64Target`
for `Fn.tailDup` on loop-latch trampolines, multi-predecessor exit joins, 2-hop chains,
and touched `Kissat.Plain` functions, checking strict reduction in emitted x64
unconditional `jmp` and `.label` directives.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.TailDupX64Test

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.X64DirPreds
open LeanQbeTest.T.TailDupDualCommon

meta abbrev chkLeg (f : Fn) : Bool := chkLegIsa x64Isa x64LegalTarget x64Frame.raBytes x64Chk f
meta abbrev codeOfLeg (f : Fn) : List x64Isa.Directive := codeOfLegIsa x64Isa f

abbrev mcmpCnegX64Fn : Fn := tdMcmpCnegFn "td_mcmp_cneg_x64"

#guard (codeOfLeg (mcmpCnegX64Fn.mid x64LegalTarget)).length <
  (codeOfLeg (Fn.midWithCfg { tailDup := false } x64LegalTarget [] mcmpCnegX64Fn)).length

/-! ## Synthetic Trampoline Fixtures & x64 Codegen Assertions -/

abbrev loopLatchFn : Fn := tdLoopLatchFn "td_loop_latch_x64"
abbrev retJoinFn : Fn := tdRetJoinFn "td_ret_join_x64"
abbrev chainFn : Fn := tdChainFn "td_chain_x64"

#guard chkLeg loopLatchFn
#guard chkLeg (Fn.tailDup loopLatchFn)
#guard chkLeg retJoinFn
#guard chkLeg (Fn.tailDup retJoinFn)
#guard chkLeg chainFn
#guard chkLeg (Fn.tailDup chainFn)

#guard countDirs isJmpDir (codeOfLeg (Fn.tailDup (loopLatchFn.legal x64LegalTarget))) <
  countDirs isJmpDir (codeOfLeg (loopLatchFn.legal x64LegalTarget))
#guard countDirs isLabelDir (codeOfLeg (Fn.tailDup (loopLatchFn.legal x64LegalTarget))) <
  countDirs isLabelDir (codeOfLeg (loopLatchFn.legal x64LegalTarget))

#guard countDirs isJmpDir (codeOfLeg (Fn.tailDup (retJoinFn.legal x64LegalTarget))) <
  countDirs isJmpDir (codeOfLeg (retJoinFn.legal x64LegalTarget))
#guard countDirs isLabelDir (codeOfLeg (Fn.tailDup (retJoinFn.legal x64LegalTarget))) <
  countDirs isLabelDir (codeOfLeg (retJoinFn.legal x64LegalTarget))

#guard countDirs isJmpDir (codeOfLeg (Fn.tailDup (chainFn.legal x64LegalTarget))) ≤
  countDirs isJmpDir (codeOfLeg (chainFn.legal x64LegalTarget))
#guard countDirs isLabelDir (codeOfLeg (Fn.tailDup (chainFn.legal x64LegalTarget))) <
  countDirs isLabelDir (codeOfLeg (chainFn.legal x64LegalTarget))

/-! ## Kissat `Plain` Sample `Rega.lowerFn` x64 Verification -/

#guard fidSampleFns.length == 3
#guard checkFidSampleIsa x64Isa x64LegalTarget isJmpDir

#eval printFidSampleIsa "x64" "jmps" x64Isa x64LegalTarget isJmpDir

/-! ## Axiom Audit -/

theorem tailDupX64_wf : (Fn.tailDup loopLatchFn).Wf :=
  Fn.tailDup_wf (by t_wf_reify)

#assert_std3 tailDupX64_wf

end LeanQbeTest.T.TailDupX64Test
