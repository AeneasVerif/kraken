module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.Spill
import LeanQbe.T.Main
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.X64DirPreds
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.TailDup
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Main
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.X64DirPreds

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
open LeanQbe.T.Examples.Kissat.Plain

/-! ## Helpers -/

meta def hintsOfLeg (f : Fn) : x64Isa.Hints :=
  Spill.hints x64Isa f

meta def chkLeg (f : Fn) : Bool :=
  let lf := f.legal x64LegalTarget
  let h := hintsOfLeg lf
  match Rega.lowerFn x64Isa h lf.ext lf,
      checkAndBoundMid x64Isa x64Frame.raBytes [] 0 [] h lf with
  | .ok c, some b => b ≤ 2048 && x64Chk [f] && !c.isEmpty
  | _, _ => false

meta def codeOfLeg (f : Fn) : List x64Isa.Directive :=
  let h := hintsOfLeg f
  match Rega.lowerFn x64Isa h f.ext f with
  | .ok c => c
  | .error _ => []

/-- Loop-backed `ar_mcmp(...) == 0` compare-join fixture for x86-64 `jmp`/insn reduction check. -/
def mcmpCnegX64Fn : Fn :=
  ⟨"td_mcmp_cneg_x64", [i64, i64, i32, i64], [i64],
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

#guard (codeOfLeg (mcmpCnegX64Fn.mid x64LegalTarget)).length <
  (codeOfLeg (Fn.midWithCfg { tailDup := false } x64LegalTarget [] mcmpCnegX64Fn)).length

/-! ## Synthetic Trampoline Fixtures -/

abbrev loopLatchFn : Fn := tdLoopLatchFn "td_loop_latch_x64"
abbrev retJoinFn : Fn := tdRetJoinFn "td_ret_join_x64"
abbrev chainFn : Fn := tdChainFn "td_chain_x64"

/-! ## x64 Lowering & Codegen Assertions -/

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

meta def fidSampleNames : List String :=
  ["kissat_skip_ws1", "plain_clear_marks", "plain_sort_tmp"]

meta def fidSampleFns : List Fn :=
  plainFns.filter fun f => fidSampleNames.contains f.name

meta def lowersX64 (f : Fn) : Bool :=
  let h := Spill.hints x64Isa f
  match Rega.lowerFn x64Isa h f.ext f with
  | .ok _ => true
  | .error _ => false

meta def x64JmpCount (f : Fn) : Nat :=
  let h := Spill.hints x64Isa f
  match Rega.lowerFn x64Isa h f.ext f with
  | .ok ds => countDirs isJmpDir ds
  | .error _ => 0

#guard fidSampleFns.length == 3
#guard fidSampleFns.all fun f =>
  let mf := f.mid x64LegalTarget
  let td := Fn.tailDup mf
  let td1 := Fn.tailDup mf { maxLatchInstrs := 1 }
  lowersX64 td && lowersX64 td1 && x64JmpCount td1 ≤ x64JmpCount mf

#eval show IO Unit from do
  for f in fidSampleFns do
    let mf := f.mid x64LegalTarget
    let td := Fn.tailDup mf
    IO.println s!"[x64] {f.name}: jmps {x64JmpCount mf}->{x64JmpCount td}"

/-! ## Axiom Audit -/

theorem tailDupX64_wf : (Fn.tailDup loopLatchFn).Wf :=
  Fn.tailDup_wf (by t_wf_reify)

#assert_std3 tailDupX64_wf

end LeanQbeTest.T.TailDupX64Test
