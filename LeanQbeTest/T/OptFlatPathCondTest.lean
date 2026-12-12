/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

import LeanQbe.T.OptFlatPathCondLemmas
import LeanQbe.T.CondThreadOptLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.OptFlatPathCond
meta import LeanQbe.T.Native.Std3Guard

/-!
# Litmus, Parity, Soundness & `#assert_std3` Tests for `OptFlatPathCond` (X6 Dominating-Guard CSE)

Covers:
1. Cross-block dominating bounds guard CSE (`crossGuardCseFn`): entry checks `idx <u len` and
   jumps to a `.group` block that re-tests `idx <u len`, dropping the block guard (`2 → 1` `jnz`).
2. Diamond / multi-predecessor intersection (`diamondIntersectFn`): two callers jump to `join`
   both knowing `idx <u len`, while only one knows `flag != 0`; `idx <u len` folds inside `join`
   while `flag != 0` stays uneliminated (`4 → 3` `jnz`).
3. Backtrack-style guard-head threading + Pass 2 duplicate-guard elimination (`backtrackLoopFn`):
   models `kissat_backtrack_without_updating_phases` where a pre-checked guard / loop header
   threads across a jump in sweep 1 and exposes a redundant inner guard eliminated in sweep 2.
4. Negative non-elimination (`negativeNoDomFn`): one predecessor knows `i <u lim` and another
   does not; `pathCondOptFlat` leaves the guard in `join` intact (`2 → 2` `jnz`).
5. Exact `pathCondOptFlat` / `Func.pathCondOpt` parity (`pathCondOptFlat_eq`), `wfCheck`,
   `Func.spec`, `Expr.callsOk`, `#assert_std3`, and `#print axioms`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.OptFlatPathCondTest

open LeanQbe.T
open LeanQbe.T.OptFlatPathCond

mutual
def countJnz {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countJnz k
  | .jnz _ t e => 1 + countJnz t + countJnz e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countJnzB bs + countJnz k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countJnz k
  | .stackalloc _ _ _ body k => countJnz body + countJnz k

def countJnzB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countJnz b + countJnzB bs
end

/-! ## 1. Cross-block dominating bounds guard CSE -/

/-- Entry checks `idx <u len` before jumping to block `B`; `B` re-tests `idx <u len` as a
dominating-guard redundant bounds check (`2 → 1` `jnz`). -/
def crossGuardCseFn : Func [i64, i64] [i64] := fun _ _ (idx, len, ()) =>
  .group (sig := [[i64]])
    (fun _ => .cons (fun (x, ()) =>
      .let_ (op2 (.ult i64) (.var idx) (.var len)) fun (c2, ()) =>
      .jnz (.var c2)
        (.let_ (op2 (.add i64) (.var x) (.imm 1)) fun (r, ()) => .ret (.var r, ()))
        (.ret (.imm 999, ()))) .nil)
    (fun (B, ()) =>
      .let_ (op2 (.ult i64) (.var idx) (.var len)) fun (c1, ()) =>
      .jnz (.var c1)
        (.jump B (.var idx, ()))
        (.ret (.imm 0, ())))

def crossGuardCseFlat : TFlat [i64] := reifyFunc crossGuardCseFn

#guard crossGuardCseFlat.wfCheck (pushTypes [i64, i64] []) [] == true
#guard countJnz crossGuardCseFlat == 2
#guard countJnz (pathCondOptFlat [i64, i64] crossGuardCseFlat) == 1
#guard (pathCondOptFlat [i64, i64] crossGuardCseFlat).wfCheck (pushTypes [i64, i64] []) [] == true

theorem crossGuardCse_flat_eq :
    pathCondOptFlat [i64, i64] crossGuardCseFlat =
      reifyFunc (as := [i64, i64])
        (Func.pathCondOpt (denoteFunc (as := [i64, i64]) crossGuardCseFlat)) :=
  pathCondOptFlat_eq crossGuardCseFlat rfl

theorem crossGuardCse_flat_wf :
    (pathCondOptFlat [i64, i64] crossGuardCseFlat).wfCheck (pushTypes [i64, i64] []) [] = true :=
  pathCondOptFlat_wfCheck crossGuardCseFlat rfl

theorem crossGuardCse_dropped :
    pathCondOptFlat [i64, i64] crossGuardCseFlat =
      reifyFunc (as := [i64, i64]) (fun _ _ (idx, len, ()) =>
        .group (sig := [[i64]])
          (fun _ => .cons (fun (x, ()) =>
            .let_ (op2 (.add i64) (.var x) (.imm 1)) fun (r, ()) => .ret (.var r, ())) .nil)
          (fun (_, ()) =>
            .let_ (op2 (.ult i64) (.var idx) (.var len)) fun (c1, ()) =>
            .jnz (.var c1)
              (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (r, ()) => .ret (.var r, ()))
              (.ret (.imm 0, ())))) := by
  t_kernel_rfl

/-! ## 2. Multi-predecessor / diamond fact intersection -/

/-- Two predecessors both jump to `join(z)` with `idx <u len` established, while only the first
establishes `flag != 0`. Dominating-guard CSE folds `idx <u len` inside `join` (`4 → 3` `jnz`)
while keeping `flag != 0` intact. -/
def diamondIntersectFn : Func [i64, i64, i64, .bool] [i64] :=
  fun _ _ (idx, len, flag, branch, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (z, ()) =>
        .let_ (op2 (.ult i64) (.var idx) (.var len)) fun (cIdx, ()) =>
        .jnz (.var cIdx)
          (.let_ (op2 (.ne i64) (.var flag) (.imm 0)) fun (cFlg, ()) =>
           .jnz (.var cFlg)
             (.let_ (op2 (.add i64) (.var z) (.imm 7)) fun (r1, ()) => .ret (.var r1, ()))
             (.ret (.var z, ())))
          (.ret (.imm 555, ()))) .nil)
      (fun (join, ()) =>
        .let_ (op2 (.ult i64) (.var idx) (.var len)) fun (ok, ()) =>
        .jnz (.var ok)
          (.jnz (.var branch)
            (.let_ (op2 (.ne i64) (.var flag) (.imm 0)) fun (nz, ()) =>
             .jnz (.var nz)
               (.jump join (.imm 10, ()))
               (.ret (.imm 1, ())))
            (.jump join (.imm 20, ())))
          (.ret (.imm 0, ())))

def diamondIntersectFlat : TFlat [i64] := reifyFunc diamondIntersectFn

#guard countJnz diamondIntersectFlat == 5
#guard countJnz (pathCondOptFlat [i64, i64, i64, .bool] diamondIntersectFlat) == 4
#guard (pathCondOptFlat [i64, i64, i64, .bool] diamondIntersectFlat).wfCheck
  (pushTypes [i64, i64, i64, .bool] []) [] == true

theorem diamondIntersect_flat_eq :
    pathCondOptFlat [i64, i64, i64, .bool] diamondIntersectFlat =
      reifyFunc (as := [i64, i64, i64, .bool])
        (Func.pathCondOpt (denoteFunc (as := [i64, i64, i64, .bool]) diamondIntersectFlat)) :=
  pathCondOptFlat_eq diamondIntersectFlat rfl

/-! ## 3. Backtrack-style guard-head threading + second-sweep CSE -/

/-- Minimal loop modeling `kissat_backtrack_without_updating_phases`:
entry checks `len != 0` and enters `loop(0, acc)`; `loop`'s head checks `i <u len` (known true on
the `0 <u len` entry edge so sweep 1 guard-head-threads `loop(0, acc)`), and the loop body re-tests
the redundant dominating guard `i <u len` inside the true arm. Sweep 2 folds the redundant guard so
total `jnz` count drops across sweeps (`3 → 2`). -/
def backtrackLoopFn : Func [i64, i64] [i64] := fun _ _ (len, initAcc, ()) =>
  .let_ (op2 (.ult i64) (.imm 0) (.var len)) fun (hasOne, ()) =>
  .jnz (.var hasOne)
    (loop1 (ts := [i64, i64])
      (fun loop (i, acc, ()) =>
        .let_ (op2 (.ult i64) (.var i) (.var len)) fun (cHead, ()) =>
        .jnz (.var cHead)
          (.let_ (op2 (.ult i64) (.var i) (.var len)) fun (cDup, ()) =>
           .jnz (.var cDup)
             (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
              .let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
              .jump loop (.var i', .var acc', ()))
             (.ret (.imm 888, ())))
          (.ret (.var acc, ())))
      (fun loop => .jump loop (.imm 0, .var initAcc, ())))
    (.ret (.var initAcc, ()))

def backtrackLoopFlat : TFlat [i64] := reifyFunc backtrackLoopFn

#guard countJnz backtrackLoopFlat == 3
#guard countJnz (pathCondOptFlat [i64, i64] backtrackLoopFlat) == 2
#guard (pathCondOptFlat [i64, i64] backtrackLoopFlat).wfCheck
  (pushTypes [i64, i64] []) [] == true

theorem backtrackLoop_flat_eq :
    pathCondOptFlat [i64, i64] backtrackLoopFlat =
      reifyFunc (as := [i64, i64])
        (Func.pathCondOpt (denoteFunc (as := [i64, i64]) backtrackLoopFlat)) :=
  pathCondOptFlat_eq backtrackLoopFlat rfl

/-! ## 4. Negative test: non-dominated block guard preserved -/

/-- Only one of two predecessors establishes `idx <u len` (and a side-effecting `load` keeps
`join` from guard-head inlining): `pathCondOptFlat` preserves `negativeNoDomFlat` unchanged
(`countJnz = 3`). -/
def negativeNoDomFn : Func [i64, i64, .bool] [i64] := fun _ _ (idx, len, sel, ()) =>
  .group (sig := [[i64]])
    (fun _ => .cons (fun (x, ()) =>
      .load (t := i64) (.var x) fun y =>
      .let_ (op2 (.ult i64) (.var idx) (.var len)) fun (c, ()) =>
      .jnz (.var c)
        (.ret (.var y, ()))
        (.ret (.imm 9, ()))) .nil)
    (fun (join, ()) =>
      .jnz (.var sel)
        (.let_ (op2 (.ult i64) (.var idx) (.var len)) fun (ok, ()) =>
         .jnz (.var ok) (.jump join (.var idx, ())) (.ret (.imm 0, ())))
        (.jump join (.var idx, ())))

def negativeNoDomFlat : TFlat [i64] := reifyFunc negativeNoDomFn

#guard countJnz negativeNoDomFlat == 3
#guard countJnz (pathCondOptFlat [i64, i64, .bool] negativeNoDomFlat) == 3

theorem negativeNoDom_unchanged :
    pathCondOptFlat [i64, i64, .bool] negativeNoDomFlat = negativeNoDomFlat := by
  t_kernel_rfl

/-- Blocks carrying a `.bool` parameter trigger guard-head inlining when the call sites supply
constant `.imm true`/`.imm false` arguments, folding the block's `.jnz` in the continuation
(`boolParamHead_threaded`). -/
def boolParamHeadFn : Func [i64, .bool] [i64] := fun _ _ (x, b, ()) =>
  .group (sig := [[i64], [.bool, i64]])
    (fun (done, _head, ()) => .cons
      (fun (r, ()) => .ret (.var r, ()))
      (.cons (fun (flg, v, ()) =>
        .jnz (.var flg)
          (.jump done (.var v, ()))
          (.let_ (op2 (.add i64) (.var v) (.imm 1)) fun (v1, ()) =>
           .jump done (.var v1, ()))) .nil))
    (fun (_done, head, ()) =>
      .jnz (.var b)
        (.jump head (.imm true, .var x, ()))
        (.jump head (.imm false, .var x, ())))

def boolParamHeadFlat : TFlat [i64] := reifyFunc boolParamHeadFn

#guard countJnz (pathCondOptFlat [i64, .bool] boolParamHeadFlat) == 2
#guard (pathCondOptFlat [i64, .bool] boolParamHeadFlat).wfCheck
  (pushTypes [i64, .bool] []) [] == true

theorem boolParamHead_flat_eq :
    pathCondOptFlat [i64, .bool] boolParamHeadFlat =
      reifyFunc (as := [i64, .bool])
        (Func.pathCondOpt (denoteFunc (as := [i64, .bool]) boolParamHeadFlat)) :=
  pathCondOptFlat_eq boolParamHeadFlat rfl

theorem boolParamHead_flat_wf :
    (pathCondOptFlat [i64, .bool] boolParamHeadFlat).wfCheck
      (pushTypes [i64, .bool] []) [] = true :=
  pathCondOptFlat_wfCheck boolParamHeadFlat rfl

theorem boolParamHead_threaded :
    pathCondOptFlat [i64, .bool] boolParamHeadFlat =
      reifyFunc (as := [i64, .bool]) (fun _ _ (x, b, ()) =>
        .group (sig := [[i64], [.bool, i64]])
          (fun (done, _head, ()) => .cons
            (fun (r, ()) => .ret (.var r, ()))
            (.cons (fun (flg, v, ()) =>
              .jnz (.var flg)
                (.jump done (.var v, ()))
                (.let_ (op2 (.add i64) (.var v) (.imm 1)) fun (v1, ()) =>
                 .jump done (.var v1, ()))) .nil))
          (fun (done, _head, ()) =>
            .jnz (.var b)
              (.jump done (.var x, ()))
              (.let_ (op2 (.add i64) (.var x) (.imm 1)) fun (v1, ()) =>
               .jump done (.var v1, ())))) := by
  t_kernel_rfl

#assert_std3 boolParamHead_threaded

/-! ## 5. Formal `Wf`, `Func.spec`, `callsOk`, `#assert_std3`, and `#print axioms` -/

theorem crossGuardCseFn_wf : crossGuardCseFn.Wf := by t_wf_reify

theorem crossGuardCseFn_spec (Γ : Env) (idx len : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.spec Γ crossGuardCseFn (idx, len, ()) m
      (fun (r, ()) m' => m' = m ∧ r = if idx < len then idx + 1 else 0) X := by
  dsimp only [Func.spec, Func.wp, crossGuardCseFn]
  simp only [wp, Op.wp, op2, vals, Arg.val, OpCode.wp_cmp, liftCmp,
    CmpOp.evalBits, cast_eq]
  intro Js hClosed
  by_cases hlt : idx.toNat < len.toNat
  · have hb : Js.1 (idx, ()) m := by
      apply hClosed.1 (idx, ()) m
      simp [wp, Op.wp, vals, Arg.val, OpCode.wp_cmp, OpCode.wp_add, liftCmp, lift2,
        CmpOp.evalBits, BitVec.ult, hlt, BitVec.lt_def]
    exact ⟨fun _ => hb, fun hne => by simp [BitVec.ult, hlt] at hne⟩
  · refine ⟨fun heq => by simp [BitVec.ult, hlt] at heq, fun _ => ?_⟩
    simp [BitVec.lt_def, hlt]

theorem crossGuardCseFn_pc_spec (Γ : Env) (idx len : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.spec Γ (Func.pathCondOpt crossGuardCseFn) (idx, len, ()) m
      (fun (r, ()) m' => m' = m ∧ r = if idx < len then idx + 1 else 0) X :=
  Func.pathCondOpt_spec crossGuardCseFn_wf (crossGuardCseFn_spec Γ idx len m X)

theorem crossGuardCseFn_callsOk :
    ((Func.pathCondOpt crossGuardCseFn) (fun _ => Unit) (fun _ => Unit)
      (Tup.units _)).callsOk [] [] :=
  Func.pathCondOpt_callsOk crossGuardCseFn_wf (by
    simp [crossGuardCseFn, Expr.callsOk, Blocks.callsOk])

#assert_std3 LeanQbe.T.Func.pathCondOpt_wf
#assert_std3 LeanQbe.T.Func.pathCondOpt_spec
#assert_std3 LeanQbe.T.Func.pathCondOpt_callsOk
#assert_std3 LeanQbe.T.OptFlatPathCond.pathCondOptFlat_eq
#assert_std3 LeanQbe.T.OptFlatPathCond.pathCondOptFlat_wfCheck
#assert_std3 LeanQbe.T.OptFlatPathCond.denoteFunc_pathCondOptFlat
#assert_std3 crossGuardCse_flat_eq
#assert_std3 crossGuardCse_flat_wf
#assert_std3 crossGuardCseFn_pc_spec
#assert_std3 crossGuardCseFn_callsOk

#assert_std3 LeanQbe.T.Func.pathCondOpt_wf
#assert_std3 LeanQbe.T.Func.pathCondOpt_spec
#assert_std3 LeanQbe.T.Func.pathCondOpt_callsOk
#assert_std3 LeanQbe.T.OptFlatPathCond.pathCondOptFlat_eq
#assert_std3 LeanQbe.T.OptFlatPathCond.pathCondOptFlat_wfCheck
#assert_std3 LeanQbeTest.T.OptFlatPathCondTest.crossGuardCseFn_pc_spec
#assert_std3 LeanQbeTest.T.OptFlatPathCondTest.crossGuardCseFn_callsOk

end LeanQbeTest.T.OptFlatPathCondTest
end
