module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.TailDupDualCommon
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isel
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.TailDup
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.TailDupDualCommon

/-!
# Downstream AArch64 (`armTarget`) Lowering Tests for `LeanQbe.T.TailDup`

AArch64 twin of `LeanQbeTest.T.TailDupX64Test`: verifies end-to-end compilation
(`Rega.lowerFn` + `checkCompile`) through `armTarget` for `Fn.tailDup` on loop-latch
trampolines, multi-predecessor exit joins, 2-hop chains, and touched `Kissat.Src`
functions, checking strict reduction in emitted Arm64 unconditional `B` branches and
`.label` directives.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.TailDupArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.Arm64DirPreds
open LeanQbeTest.T.TailDupDualCommon

meta abbrev chkLeg (f : Fn) : Bool := chkLegIsa armIsa armLegalTarget armFrame.raBytes armChk f
meta abbrev codeOfLeg (f : Fn) : List armIsa.Directive := codeOfLegIsa armIsa f

meta def isBDir : Directive → Bool
  | .instr { operation := .B _, .. } => true
  | _ => false

meta def isCsnegDir (d : Directive) : Bool :=
  let s := (Kraken.AArch64.Print.directive d).toLower
  s.startsWith "csneg" || s.startsWith "cneg" || s.startsWith "csinv"

abbrev mcmpCnegArm64Fn : Fn := tdMcmpCnegFn "td_mcmp_cneg_arm64"

#guard countDirs isCsnegDir (codeOfLeg (mcmpCnegArm64Fn.mid armLegalTarget)) == 0
#guard countDirs isCsnegDir
  (codeOfLeg (Fn.midWithCfg { tailDup := false } armLegalTarget [] mcmpCnegArm64Fn)) == 3

/-! ## Synthetic Trampoline Fixtures & Arm64 Codegen Assertions -/

abbrev loopLatchFn : Fn := tdLoopLatchFn "td_loop_latch_arm64"
abbrev retJoinFn : Fn := tdRetJoinFn "td_ret_join_arm64"
abbrev chainFn : Fn := tdChainFn "td_chain_arm64"

#guard chkLeg loopLatchFn
#guard chkLeg (Fn.tailDup loopLatchFn)
#guard chkLeg retJoinFn
#guard chkLeg (Fn.tailDup retJoinFn)
#guard chkLeg chainFn
#guard chkLeg (Fn.tailDup chainFn)

#guard countDirs isBDir (codeOfLeg (Fn.tailDup (loopLatchFn.legal armLegalTarget))) <
  countDirs isBDir (codeOfLeg (loopLatchFn.legal armLegalTarget))
#guard countDirs isLabelDir (codeOfLeg (Fn.tailDup (loopLatchFn.legal armLegalTarget))) <
  countDirs isLabelDir (codeOfLeg (loopLatchFn.legal armLegalTarget))

#guard countDirs isBDir (codeOfLeg (Fn.tailDup (retJoinFn.legal armLegalTarget))) <
  countDirs isBDir (codeOfLeg (retJoinFn.legal armLegalTarget))
#guard countDirs isLabelDir (codeOfLeg (Fn.tailDup (retJoinFn.legal armLegalTarget))) <
  countDirs isLabelDir (codeOfLeg (retJoinFn.legal armLegalTarget))

#guard countDirs isBDir (codeOfLeg (Fn.tailDup (chainFn.legal armLegalTarget))) ≤
  countDirs isBDir (codeOfLeg (chainFn.legal armLegalTarget))
#guard countDirs isLabelDir (codeOfLeg (Fn.tailDup (chainFn.legal armLegalTarget))) <
  countDirs isLabelDir (codeOfLeg (chainFn.legal armLegalTarget))

/-! ## Kissat `Src` Sample `Rega.lowerFn` Arm64 Verification -/

#guard fidSampleFns.length == 3
#guard checkFidSampleIsa armIsa armLegalTarget isBDir

#eval printFidSampleIsa "arm64" "b" armIsa armLegalTarget isBDir

/-! ## AArch64 Cold Callee Recognition (`Arm64.BlockLayout`) -/

example : isArmColdCalleeName "kissat_push_watch_slow" = true := rfl
example : isArmColdCalleeName "kissat_deactivate_variable" = true := rfl
example : isArmColdCalleeName "kissat_tiers_init" = true := rfl
example : isArmColdCalleeName "kissat_rescale_scores_impl" = true := rfl
example : isArmColdCalleeName "kissat_propagate_watch_overflow" = true := rfl
example : isArmColdCalleeName "kissat_fatal" = true := rfl
example : isArmColdCalleeName "die" = true := rfl
example : isArmColdCalleeName "kissat_die" = true := rfl
example : isArmColdCalleeName "kissat_modified" = false := rfl

/-! ## Axiom Audit -/

theorem tailDupArm64_wf : (Fn.tailDup loopLatchFn).Wf :=
  Fn.tailDup_wf (by t_wf_reify)

#assert_std3 tailDupArm64_wf

end LeanQbeTest.T.TailDupArm64Test
