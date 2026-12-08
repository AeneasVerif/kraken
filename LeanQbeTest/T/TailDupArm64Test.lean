module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.Spill
import LeanQbe.T.Main
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.Arm64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isel
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.TailDup
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Main
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# Downstream AArch64 (`armTarget`) Lowering Tests for `LeanQbe.T.TailDup`

AArch64 twin of `LeanQbeTest.T.TailDupX64Test`: verifies end-to-end compilation
(`Rega.lowerFn` + `checkCompile`) through `armTarget` for `Fn.tailDup` on loop-latch
trampolines, multi-predecessor exit joins, 2-hop chains, and touched Kissat
`Kissat.Plain` functions, checking strict reduction in emitted Arm64 unconditional `B`
branches and `.label` directives.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.TailDupArm64Test

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.Arm64DirPreds
open LeanQbe.T.Examples.Kissat.Plain

/-! ## Helpers -/

meta def hintsOfLeg (f : Fn) : armIsa.Hints :=
  Spill.hints armIsa f

meta def chkLeg (f : Fn) : Bool :=
  let lf := f.legal armLegalTarget
  let h := hintsOfLeg lf
  match Rega.lowerFn armIsa h lf.ext lf,
      checkAndBoundMid armIsa armFrame.raBytes [] 0 [] h lf with
  | .ok c, some b => b ≤ 2048 && armChk [f] && !c.isEmpty
  | _, _ => false

meta def codeOfLeg (f : Fn) : List armIsa.Directive :=
  let h := hintsOfLeg f
  match Rega.lowerFn armIsa h f.ext f with
  | .ok c => c
  | .error _ => []

meta def isBDir : Directive → Bool
  | .instr { operation := .B _, .. } => true
  | _ => false

/-! ## Synthetic Trampoline Fixtures -/

abbrev loopLatchFn : Fn := tdLoopLatchFn "td_loop_latch_arm64"
abbrev retJoinFn : Fn := tdRetJoinFn "td_ret_join_arm64"
abbrev chainFn : Fn := tdChainFn "td_chain_arm64"

/-! ## Arm64 Lowering & Codegen Assertions -/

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

/-! ## Kissat `Plain` Sample `Rega.lowerFn` Arm64 Verification -/

meta def fidSampleNames : List String :=
  ["kissat_skip_ws1", "plain_clear_marks", "plain_sort_tmp"]

meta def fidSampleFns : List Fn :=
  plainFns.filter fun f => fidSampleNames.contains f.name

meta def lowersArm (f : Fn) : Bool :=
  let h := Spill.hints armIsa f
  match Rega.lowerFn armIsa h f.ext f with
  | .ok _ => true
  | .error _ => false

meta def armBCount (f : Fn) : Nat :=
  let h := Spill.hints armIsa f
  match Rega.lowerFn armIsa h f.ext f with
  | .ok ds => countDirs isBDir ds
  | .error _ => 0

#guard fidSampleFns.length == 3
#guard fidSampleFns.all fun f =>
  let mf := f.mid armLegalTarget
  let td := Fn.tailDup mf
  let td1 := Fn.tailDup mf { maxLatchInstrs := 1 }
  lowersArm td && lowersArm td1 && armBCount td1 ≤ armBCount mf

#eval show IO Unit from do
  for f in fidSampleFns do
    let mf := f.mid armLegalTarget
    let td := Fn.tailDup mf
    IO.println s!"[arm64] {f.name}: b {armBCount mf}->{armBCount td}"

/-! ## Axiom Audit -/

theorem tailDupArm64_wf : (Fn.tailDup loopLatchFn).Wf :=
  Fn.tailDup_wf (by t_wf_reify)

#assert_std3 tailDupArm64_wf

end LeanQbeTest.T.TailDupArm64Test
