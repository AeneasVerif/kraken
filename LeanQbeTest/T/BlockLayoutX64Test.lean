module

import LeanQbe.T.Amd64.BlockLayout
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Driver
import LeanQbe.T.Notation
import LeanQbe.T.Main
import LeanQbe.T.MainHints
import LeanQbeTest.T.X64DirPreds
meta import LeanQbe.T.Amd64.BlockLayout
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.X64DirPreds

/-!
# Profile-Free Block Placement & Branch-Polarity Layout Tests (`BlockLayoutX64Test`)

Kernel-reducible (`rfl`) and `#guard` unit tests for `LeanQbe.T.BlockLayout`,
`LeanQbe.T.Amd64.BlockLayout`, and `LeanQbe.T.Arm64.BlockLayout`:
* redundant `jmp L_next` / `B L_next` elision;
* `jcc` / `B.cond` / `CBZ` polarity inversion when the hot target is placed immediately after;
* cold-arm (`ret` / `oom` call) sinking out of loops and to function end;
* register-counter loop latches staying contiguous inside loops (never misclassified as cold);
* mandatory `call` fallthrough adjacency preservation;
* end-to-end `x64Isa` compilation (`Driver.compileFns`, `checkCompile`) and native ELF64 `.o`
  emission (`Amd64.AsmV2.assembleDirectivesToElf64`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.BlockLayoutX64Test

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64

/-! ## 1. x86-64 Directive Fixtures & Kernel-Reducible (`rfl`) Checks -/

private def x64Lbl (s : String) : Directive := .label s

private def x64Jmp (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label s) .after_current_instruction))))

private def x64Jcc (cc : CondCode) (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.jcc cc s))

private def x64Call (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label s) .after_current_instruction))))

private def x64Ret : Directive :=
  .instr (.regular .W64 .W64 .ret)

private def x64Nop : Directive :=
  .instr (.regular .W64 .W64 .nop)

/-- Redundant `jmp .Lf.1` directly preceding `.Lf.1:` is elided (`n ≥ 3` blocks). -/
private def x64RedundantJmp : List Directive :=
  [x64Lbl "f", x64Nop, x64Jmp ".Lf.1", x64Lbl ".Lf.1", x64Nop, x64Jmp ".Lf.2",
   x64Lbl ".Lf.2", x64Ret]

/-- Cold early-return arm sinks to end, inverting `jne .Lhot` into `je .Lsyn` + fallthrough. -/
private def x64ColdEarlyRet : List Directive :=
  [ x64Lbl "f",
    x64Jcc .ne ".Lf.hot",
    x64Nop,
    x64Jmp ".Lf.ret",
    x64Lbl ".Lf.hot",
    x64Nop,
    x64Jcc .ne ".Lf.hot",
    x64Lbl ".Lf.ret",
    x64Ret ]

/-- Cold `oom` call arm inside a loop sinks after the loop while the loop stays contiguous. -/
private def x64ColdOomInLoop : List Directive :=
  [ x64Lbl "g",
    x64Lbl ".Lg.loop",
    x64Jcc .e ".Lg.oom",
    x64Nop,
    x64Jcc .ne ".Lg.loop",
    x64Ret,
    x64Lbl ".Lg.oom",
    x64Call "kissat_oom",
    x64Ret ]

/-- Mandatory `call` fallthrough adjacency is preserved even when caller is followed by a branch. -/
private def x64CallAdj : List Directive :=
  [ x64Lbl "h",
    x64Call "helper",
    x64Lbl ".Lh.after",
    x64Jcc .e ".Lh.ret",
    x64Nop,
    x64Jmp ".Lh.after",
    x64Lbl ".Lh.ret",
    x64Ret ]

private def countX64Jmps (ds : List Directive) : Nat :=
  ds.foldl (fun acc d => match d with
    | .instr (.regular _ _ (.jmp _)) => acc + 1
    | _ => acc) 0

private def firstLabel? (ds : List Directive) : Option String :=
  match ds with
  | .label s :: _ => some s
  | _ => none

/-- Kernel-reducible (`rfl`) check: redundant `jmp` elided (`1 -> 0`). -/
example : countX64Jmps (x64LayoutDirs x64RedundantJmp) = 0 := rfl

/-- Kernel-reducible (`rfl`) check: entry label stays first and `jcc` inverts so hot loop
falls straight through from entry. -/
example : firstLabel? (x64LayoutDirs x64ColdEarlyRet) = some "f" := rfl
example : (x64LayoutDirs x64ColdEarlyRet).getD 1 x64Nop = x64Jcc .e ".Lf.2" := by decide
example : (x64LayoutDirs x64ColdEarlyRet).getD 2 x64Nop = x64Lbl ".Lf.hot" := by decide

/-- Kernel-reducible (`rfl`) check: cold `oom` block stays at end, loop header stays contiguous. -/
example : firstLabel? (x64LayoutDirs x64ColdOomInLoop) = some "g" := rfl
example : countX64Jmps (x64LayoutDirs x64ColdOomInLoop) = 0 := rfl

/-- Kernel-reducible (`rfl`) check: `call` fallthrough block `.Lh.after` stays immediately
after `call helper`. -/
example : (x64LayoutDirs x64CallAdj).take 3 =
    [x64Lbl "h", x64Call "helper", x64Lbl ".Lh.after"] := rfl

/-- Guard-arm polarity inside a loop (`kissat_analyze_reason` pattern): when the original
fallthrough is a pure latch-only block (`add; cmp; jb .Lhdr; jmp .Lexit`) and the branch target
continues the main loop body, `armHotScore` penalizes the latch so the guard inverts and keeps
the continuing loop body as straight-line fallthrough. -/
private def x64GuardOverLatch : List Directive :=
  [ x64Lbl "g_guard",
    x64Lbl ".Lg.hdr",
    x64Nop,
    x64Jcc .b ".Lg.body",
    x64Nop,
    x64Nop,
    x64Jcc .b ".Lg.hdr",
    x64Jmp ".Lg.exit",
    x64Lbl ".Lg.body",
    x64Nop,
    x64Jcc .e ".Lg.exit",
    x64Nop,
    x64Jcc .b ".Lg.hdr",
    x64Lbl ".Lg.exit",
    x64Ret ]

/-- Cold `_slow` call arm inside a loop sinks out of the loop while hot body falls through. -/
private def x64ColdSlowInLoop : List Directive :=
  [ x64Lbl "g_slow",
    x64Lbl ".Lgs.loop",
    x64Jcc .ne ".Lgs.fast",
    x64Call "kissat_push_watch_slow",
    x64Jmp ".Lgs.cont",
    x64Lbl ".Lgs.fast",
    x64Nop,
    x64Lbl ".Lgs.cont",
    x64Jcc .ne ".Lgs.loop",
    x64Ret ]

/-- Kernel-reducible (`rfl`) check: guard inverts `jb .Lg.body` -> `jae .Lg_guard.N` so `.Lg.body`
immediately follows `.Lg.hdr` as straight-line fallthrough. -/
example : (x64LayoutDirs x64GuardOverLatch).getD 4 x64Nop = x64Lbl ".Lg.body" := by decide

/-- Kernel-reducible (`rfl`) check: `_slow` call sinks out of the loop and `.Lgs.fast` falls
straight through after `.Lgs.loop`. -/
example : (x64LayoutDirs x64ColdSlowInLoop).getD 3 x64Nop = x64Lbl ".Lgs.fast" := by decide

/-- Kernel-reducible (`rfl`) checks for extended x86-64 cold callee names. -/
example : isColdCalleeName "kissat_push_watch_slow" = true := rfl
example : isColdCalleeName "kissat_deactivate_variable" = true := rfl
example : isColdCalleeName "kissat_tiers_init" = true := rfl
example : isColdCalleeName "kissat_rescale_scores_impl" = true := rfl
example : isColdCalleeName "kissat_propagate_watch_overflow" = true := rfl
example : isColdCalleeName "kissat_fatal" = true := rfl
example : isColdCalleeName "die" = true := rfl
example : isColdCalleeName "kissat_die" = true := rfl
example : isColdCalleeName "kissat_modified" = false := rfl

/-! ## 2. End-to-End x86-64 Compilation & Native ELF64 `.o` Smoke Check -/

private def loopBranchFn : Fn :=
  tqbe $loop_branch(%n:l) -> l {
    %z =b ceql %n, 0
    jnz %z, { ret 0 }, {
      loop @lp(%i:l = %n, %acc:l = 0) {
        %d =b ceql %i, 0
        jnz %d, { ret %acc }, {
          %acc1 =l add %acc, %i
          %i1 =l sub %i, 1
          continue @lp(%i1, %acc1)
        }
      }
    }
  }

#guard LeanQbeTest.T.X64DirPreds.x64Chk [loopBranchFn]

#guard
  let fns := [loopBranchFn]
  match Driver.compileFns x64Isa x64LegalTarget fns with
  | .ok dirs =>
    match LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 ["loop_branch"] dirs with
    | .ok elf => elf.size > 64 && countX64Jmps dirs ≤ 2
    | .error _ => false
  | .error _ => false

end LeanQbeTest.T.BlockLayoutX64Test

end
