module

import LeanQbe.T.BlockLayout
import LeanQbe.T.BlockLayoutLemmas
import LeanQbe.T.BlockLayoutIndex
import LeanQbe.T.BlockLayoutTarget
import LeanQbe.T.Amd64.BlockLayout
import LeanQbe.T.Amd64.BlockLayoutLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.BlockLayout
meta import LeanQbe.T.Amd64.BlockLayout

/-!
# Target-Generic & x86-64 `BlockLayout` Tail-Block Deduplication Tests (`BlockLayoutDedupTest`)

Kernel-reducible (`rfl`) unit tests and `#assert_std3` guards for `BlockLayout` identical
tail-block and copy-trampoline deduplication:
1. Duplicate `ret` exit tail blocks collapse to one body while retaining all original labels;
2. Duplicate copy-trampolines (`mov %rsi, %rdi; jmp .Ljoin`) merge into the fallthrough
   representative with `0` redundant `jmp` instructions;
3. Cascading 2-round duplicate tails (`A1 -> B1 -> .Lend` and `A2 -> B2 -> .Lend`) collapse both
   tiers in a single `x64LayoutDirs` invocation;
4. Call return-continuation blocks immediately following `call` are never dropped;
5. All generic and x86-64 `BlockLayout*` soundness theorems remain `<= std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.BlockLayoutDedupTest

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.BlockLayout
open LeanQbe.T.Amd64

private def xLbl (s : String) : Directive := .label s
private def xJmp (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label s) .after_current_instruction))))
private def xJcc (cc : CondCode) (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.jcc cc s))
private def xCall (s : String) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label s) .after_current_instruction))))
private def xRet : Directive := .instr (.regular .W64 .W64 .ret)
private def xMovRdiRsi : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rsi .W64)))))
private def xMovRdxRcx : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rcx .W64)))))

private def countDir (target : Directive) (ds : List Directive) : Nat :=
  ds.foldl (fun acc d => if d == target then acc + 1 else acc) 0

private def countJmps (ds : List Directive) : Nat :=
  ds.foldl (fun acc d => match d with
    | .instr (.regular _ _ (.jmp _)) => acc + 1
    | _ => acc) 0

/-! ## 1. Duplicate Exit Tail-Block Merging -/

private def dupRetTailsProg : List Directive :=
  [ xLbl "f_ret"
  , xJcc .e ".Lr1"
  , xJcc .s ".Lr2"
  , xJcc .b ".Lr3"
  , xRet
  , xLbl ".Lr1", xMovRdiRsi, xRet
  , xLbl ".Lr2", xMovRdiRsi, xRet
  , xLbl ".Lr3", xMovRdiRsi, xRet ]

example : countDir xMovRdiRsi (x64LayoutDirs dupRetTailsProg) = 1 := rfl
example : (x64LayoutDirs dupRetTailsProg).contains (xLbl ".Lr1") = true := rfl
example : (x64LayoutDirs dupRetTailsProg).contains (xLbl ".Lr2") = true := rfl
example : (x64LayoutDirs dupRetTailsProg).contains (xLbl ".Lr3") = true := rfl

/-! ## 2. Copy-Trampoline Merging into Fallthrough Representative -/

/-- `.Lc_ft` falls straight through into `.Ljoin`, while `.Lc1` and `.Lc2` jump to `.Ljoin` with
the same copy body: merging picks the fallthrough copy so `0` `jmp`s remain! -/
private def copyTrampFallProg : List Directive :=
  [ xLbl "f_tramp"
  , xJcc .e ".Lc1"
  , xJcc .s ".Lc2"
  , xLbl ".Lc_ft", xMovRdiRsi
  , xLbl ".Ljoin", xRet
  , xLbl ".Lc1", xMovRdiRsi, xJmp ".Ljoin"
  , xLbl ".Lc2", xMovRdiRsi, xJmp ".Ljoin" ]

example : countDir xMovRdiRsi (x64LayoutDirs copyTrampFallProg) = 1 := rfl
example : countJmps (x64LayoutDirs copyTrampFallProg) = 0 := rfl

/-! ## 3. Two-Round Cascading Tail-Block Merging -/

private def cascadeTailsProg : List Directive :=
  [ xLbl "f_casc"
  , xJcc .e ".La1"
  , xJcc .s ".La2"
  , xLbl ".Lend", xRet
  , xLbl ".La1", xMovRdiRsi, xJmp ".Lb1"
  , xLbl ".La2", xMovRdiRsi, xJmp ".Lb2"
  , xLbl ".Lb1", xMovRdxRcx, xJmp ".Lend"
  , xLbl ".Lb2", xMovRdxRcx, xJmp ".Lend" ]

example : countDir xMovRdiRsi (x64LayoutDirs cascadeTailsProg) = 1 := rfl
example : countDir xMovRdxRcx (x64LayoutDirs cascadeTailsProg) = 1 := rfl

/-! ## 4. Mandatory `call` Fallthrough Return-Continuation Preservation -/

private def callContPreservedProg : List Directive :=
  [ xLbl "f_call"
  , xJcc .e ".Lpath2"
  , xCall "callee", xLbl ".Lpost1", xMovRdiRsi, xRet
  , xLbl ".Lpath2"
  , xCall "callee", xLbl ".Lpost2", xMovRdiRsi, xRet ]

example : countDir xMovRdiRsi (x64LayoutDirs callContPreservedProg) = 2 := rfl

/-! ## 5. Constructive Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.BlockLayout.dirListEq_eq_true
#assert_std3 LeanQbe.T.BlockLayout.dedupValid_of_checkDedup
#assert_std3 LeanQbe.T.BlockLayout.tryPlanDedup_sound
#assert_std3 LeanQbe.T.BlockLayout.dedupValid_id
#assert_std3 LeanQbe.T.BlockLayout.emitPerm_exists_dedup
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_label_mem_of_mem
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_label_mem_or_syn
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_labelsUnique
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_indexMap
#assert_std3 LeanQbe.T.BlockLayout.layoutDirs_lowerFn_correct
#assert_std3 LeanQbe.T.Amd64.x64LayoutDirs_label_mem_of_mem
#assert_std3 LeanQbe.T.Amd64.x64LayoutDirs_labelsUnique
#assert_std3 LeanQbe.T.Amd64.x64_lowerFn_layout_correct

end LeanQbeTest.T.BlockLayoutDedupTest

end
