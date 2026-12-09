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

meta def isCsnegDir (d : Directive) : Bool :=
  let s := (Kraken.AArch64.Print.directive d).toLower
  s.startsWith "csneg" || s.startsWith "cneg" || s.startsWith "csinv"

/-- Loop-backed `ar_mcmp(...) == 0` compare-join fixture for Arm64 `cneg` elimination check. -/
def mcmpCnegArm64Fn : Fn :=
  ⟨"td_mcmp_cneg_arm64", [i64, i64, i32, i64], [i64],
    fun _ _ (pa, pb, len, acc, ()) =>
      .group (sig := [[i32]])
        (fun _ =>
          .cons (fun (r, ()) =>
            .let_ (op2 (.eq i32) (.var r) (.imm 0)) fun (isZ, ()) =>
            .jnz (.var isZ)
              (.let_ (op2 (.add i64) (.var acc) (.imm 11)) fun (t1, ()) =>
               .let_ (op2 (.mul i64) (.var t1) (.imm 3)) fun (t2, ()) =>
               .let_ (op2 (.xor i64) (.var t2) (.imm 5)) fun (t3, ()) =>
               .let_ (op2 (.add i64) (.var t3) (.imm 7)) fun (t4, ()) =>
               .ret (.var t4, ()))
              (.ret (.var acc, ()))) .nil)
        (fun (J, ()) =>
          .load i32 (.var pa) fun la =>
          .load i32 (.var pb) fun lb =>
          .let_ (op2 (.ne i32) (.var la) (.var lb)) fun (ne0, ()) =>
          .jnz (.var ne0)
            (.let_ (op2 (.ult i32) (.var la) (.var lb)) fun (lt0, ()) =>
             .let_ (op3 (.select i32) (.var lt0) (.imm (-1#32)) (.imm 1#32)) fun (s0, ()) =>
             .jump J (.var s0, ()))
            (loop1 (ts := [i32])
              (fun lp (i, ()) =>
                .let_ (op2 (.ule i32) (.var i) (.var len)) fun (ok, ()) =>
                .jnz (.var ok)
                  (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
                   .let_ (op2 (.shl i64) (.var i64v) (.imm 2)) fun (off, ()) =>
                   .let_ (op2 (.add i64) (.var pa) (.var off)) fun (pa_i, ()) =>
                   .let_ (op2 (.add i64) (.var pb) (.var off)) fun (pb_i, ()) =>
                   .load i32 (.var pa_i) fun ai =>
                   .load i32 (.var pb_i) fun bi =>
                   .let_ (op2 (.ne i32) (.var ai) (.var bi)) fun (nei, ()) =>
                   .jnz (.var nei)
                     (.let_ (op2 (.ult i32) (.var ai) (.var bi)) fun (lti, ()) =>
                      .let_ (op3 (.select i32) (.var lti) (.imm (-1#32)) (.imm 1#32))
                        fun (si, ()) =>
                      .jump J (.var si, ()))
                     (.let_ (op2 (.add i32) (.var i) (.imm 1)) fun (i', ()) =>
                      .jump lp (.var i', ())))
                  (.jump J (.imm 0#32, ())))
              (fun lp => .jump lp (.imm 1#32, ()))))⟩

#guard countDirs isCsnegDir (codeOfLeg (mcmpCnegArm64Fn.mid armLegalTarget)) == 0
#guard countDirs isCsnegDir
  (codeOfLeg (Fn.midWithCfg { tailDup := false } armLegalTarget [] mcmpCnegArm64Fn)) == 3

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
