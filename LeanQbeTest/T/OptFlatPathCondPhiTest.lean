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
# Tests for `M2-PC` Path-Condition Phi-Fact Propagation & Semantic Intersection

Covers:
1. `backtrackPhiGuardFn`: models `Kissat/Src/Backtrack.lean:174-176` where `v : i32` is defined
   inside a `.group`, `(u64)v < cv` is checked, and `v` is passed as a block parameter across a
   `.jump` to `else_blk(v)` which re-tests `(u64)v < cv` (`jnz` eliminated via phi-fact
   translation under `zext 32 64`).
2. `impliedIneqJoinFn`: two predecessors jump to `join(x)` with `a <u lim` and `b ≤u lim`;
   semantic intersection keeps `x ≤u lim` (folding the redundant `x ≤u lim` check) while
   preserving `x <u lim` (which does not hold on both edges).
3. `clampJoinFn`: models `if (q > tend) { q = tend; }` (`Backtrack.lean:168`); `join(q_phi)`
   receives `tend` on one edge and `q ≤u tend` on the other, proving `q_phi ≤u tend`.
4. `constVarPhiJoinFn`: one predecessor passes `.imm 0` under `len != 0`, another passes `v`
   under `v <u len`; `join(x)` learns `x <u len` and eliminates the redundant guard.
5. `loopCarriedBoundFn`: loop-carried invariant `i <u len` holds on both entry (`0 <u len`) and
   rotated backedge (`i' <u len`), eliminating an interior redundant `i <u len` bounds check.
6. `negativePhiNoDomFn`: one predecessor establishes `a <u lim` and the other does not; the guard
   in `join(x)` is preserved.
7. Exact `pathCondOptFlat` / `Func.pathCondOpt` parity, `wfCheck`, `Func.spec`, and `#assert_std3`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.OptFlatPathCondPhiTest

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

/-! ## 1. Cross-jump `zext` phi-fact folding (`Kissat/Src/Backtrack.lean:174-176`) -/

/-- Models `Backtrack.lean:174-176`: `v : i32` is loaded inside block `hdr`, tested via
`(u64)v < cv`, and passed as a block parameter across `.jump` to `elseBlk(v)` which re-tests
`(u64)v < cv` after a side-effecting load. `M2-PC` translates the `zext 32 64` fact across the
block parameter and folds the redundant check (`3 → 2` `jnz`). -/
def backtrackPhiGuardFn : Func [i64, i64, i64, .bool] [i64] :=
  fun _ _ (ptr, cv, targetLvl, condLvl, ()) =>
    .group (sig := [[], [i32]])
      (fun (_hdr, elseBlk, ()) =>
        .cons
          (fun () =>
            .load (t := i32) (.var ptr) fun lit =>
            .let_ (op2 (.lshr i32) (.var lit) (.imm 1)) fun (v, ()) =>
            .let_ (op1 (.zext 32 64) (.var v)) fun (vz, ()) =>
            .let_ (op2 (.ult i64) (.var vz) (.var cv)) fun (c1, ()) =>
            .jnz (.var c1)
              (.jnz (.var condLvl)
                (.ret (.var targetLvl, ()))
                (.jump elseBlk (.var v, ())))
              (.ret (.imm 0, ())))
          (.cons
            (fun (vPar, ()) =>
              .load (t := i64) (.var ptr) fun w =>
              .let_ (op1 (.zext 32 64) (.var vPar)) fun (vz2, ()) =>
              .let_ (op2 (.ult i64) (.var vz2) (.var cv)) fun (c2, ()) =>
              .jnz (.var c2)
                (.let_ (op2 (.add i64) (.var w) (.var vz2)) fun (r, ()) => .ret (.var r, ()))
                (.ret (.imm 999, ())))
            .nil))
      (fun (hdr, _elseBlk, ()) => .jump hdr ())

def backtrackPhiGuardFlat : TFlat [i64] := reifyFunc backtrackPhiGuardFn

#guard backtrackPhiGuardFlat.wfCheck (pushTypes [i64, i64, i64, .bool] []) [] == true
#guard countJnz backtrackPhiGuardFlat == 3
#guard countJnz (pathCondOptFlat [i64, i64, i64, .bool] backtrackPhiGuardFlat) == 2
#guard (pathCondOptFlat [i64, i64, i64, .bool] backtrackPhiGuardFlat).wfCheck
  (pushTypes [i64, i64, i64, .bool] []) [] == true

theorem backtrackPhiGuard_flat_eq :
    pathCondOptFlat [i64, i64, i64, .bool] backtrackPhiGuardFlat =
      reifyFunc (as := [i64, i64, i64, .bool])
        (Func.pathCondOpt (denoteFunc (as := [i64, i64, i64, .bool]) backtrackPhiGuardFlat)) :=
  pathCondOptFlat_eq backtrackPhiGuardFlat rfl

/-! ## 2. Multi-predecessor implied inequality join (`a <u lim` ∧ `b ≤u lim` ↦ `x ≤u lim`) -/

/-- Two predecessors pass `a` (knowing `a <u lim`) and `b` (knowing `b ≤u lim`) into `join(x)`.
Semantic intersection proves `x ≤u lim` (folding the first check in `join`) while leaving
`x <u lim` intact (`5 → 4` `jnz`). -/
def impliedIneqJoinFn : Func [i64, i64, i64, i64, .bool] [i64] :=
  fun _ _ (ptr, a, b, lim, sel, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (x, ()) =>
        .load (t := i64) (.var ptr) fun w =>
        .let_ (op2 (.ule i64) (.var x) (.var lim)) fun (cLe, ()) =>
        .jnz (.var cLe)
          (.let_ (op2 (.ult i64) (.var x) (.var lim)) fun (cLt, ()) =>
           .jnz (.var cLt)
             (.let_ (op2 (.add i64) (.var w) (.var x)) fun (r1, ()) => .ret (.var r1, ()))
             (.ret (.var w, ())))
          (.ret (.imm 777, ()))) .nil)
      (fun (join, ()) =>
        .jnz (.var sel)
          (.let_ (op2 (.ult i64) (.var a) (.var lim)) fun (c1, ()) =>
           .jnz (.var c1) (.jump join (.var a, ())) (.ret (.imm 1, ())))
          (.let_ (op2 (.ule i64) (.var b) (.var lim)) fun (c2, ()) =>
           .jnz (.var c2) (.jump join (.var b, ())) (.ret (.imm 2, ()))))

def impliedIneqJoinFlat : TFlat [i64] := reifyFunc impliedIneqJoinFn

#guard countJnz impliedIneqJoinFlat == 5
#guard countJnz (pathCondOptFlat [i64, i64, i64, i64, .bool] impliedIneqJoinFlat) == 4
#guard (pathCondOptFlat [i64, i64, i64, i64, .bool] impliedIneqJoinFlat).wfCheck
  (pushTypes [i64, i64, i64, i64, .bool] []) [] == true

theorem impliedIneqJoin_flat_eq :
    pathCondOptFlat [i64, i64, i64, i64, .bool] impliedIneqJoinFlat =
      reifyFunc (as := [i64, i64, i64, i64, .bool])
        (Func.pathCondOpt (denoteFunc (as := [i64, i64, i64, i64, .bool]) impliedIneqJoinFlat)) :=
  pathCondOptFlat_eq impliedIneqJoinFlat rfl

/-! ## 3. Clamping join (`if (q > tend) { q = tend; }` ↦ `q_phi ≤u tend`) -/

/-- Models `if (q > tend) { q = tend; }` from `Backtrack.lean:168`: `join(q_phi)` receives
`tend` on one edge (`q_phi == tend`) and `q` on the other (`q_phi ≤u tend`), folding
`q_phi ≤u tend` inside `join` (`2 → 1` `jnz`). -/
def clampJoinFn : Func [i64, i64, i64] [i64] := fun _ _ (ptr, q, tend, ()) =>
  .group (sig := [[i64]])
    (fun _ => .cons (fun (qPhi, ()) =>
      .load (t := i64) (.var ptr) fun w =>
      .let_ (op2 (.ule i64) (.var qPhi) (.var tend)) fun (ok, ()) =>
      .jnz (.var ok)
        (.let_ (op2 (.add i64) (.var w) (.var qPhi)) fun (r, ()) => .ret (.var r, ()))
        (.ret (.imm 666, ()))) .nil)
    (fun (join, ()) =>
      .let_ (op2 (.ugt i64) (.var q) (.var tend)) fun (gt, ()) =>
      .jnz (.var gt)
        (.jump join (.var tend, ()))
        (.jump join (.var q, ())))

def clampJoinFlat : TFlat [i64] := reifyFunc clampJoinFn

#guard countJnz clampJoinFlat == 2
#guard countJnz (pathCondOptFlat [i64, i64, i64] clampJoinFlat) == 1

theorem clampJoin_flat_eq :
    pathCondOptFlat [i64, i64, i64] clampJoinFlat =
      reifyFunc (as := [i64, i64, i64])
        (Func.pathCondOpt (denoteFunc (as := [i64, i64, i64]) clampJoinFlat)) :=
  pathCondOptFlat_eq clampJoinFlat rfl

/-! ## 4. Constant + Variable phi join (`0` with `len != 0` ∧ `v <u len` ↦ `x <u len`) -/

def constVarPhiJoinFn : Func [i64, i64, i64, .bool] [i64] :=
  fun _ _ (ptr, v, len, sel, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (x, ()) =>
        .load (t := i64) (.var ptr) fun w =>
        .let_ (op2 (.ult i64) (.var x) (.var len)) fun (ok, ()) =>
        .jnz (.var ok)
          (.let_ (op2 (.add i64) (.var w) (.var x)) fun (r, ()) => .ret (.var r, ()))
          (.ret (.imm 888, ()))) .nil)
      (fun (join, ()) =>
        .jnz (.var sel)
          (.let_ (op2 (.ne i64) (.var len) (.imm 0)) fun (nz, ()) =>
           .jnz (.var nz) (.jump join (.imm 0, ())) (.ret (.imm 1, ())))
          (.let_ (op2 (.ult i64) (.var v) (.var len)) fun (lt, ()) =>
           .jnz (.var lt) (.jump join (.var v, ())) (.ret (.imm 2, ()))))

def constVarPhiJoinFlat : TFlat [i64] := reifyFunc constVarPhiJoinFn

#guard countJnz constVarPhiJoinFlat == 4
#guard countJnz (pathCondOptFlat [i64, i64, i64, .bool] constVarPhiJoinFlat) == 3

/-! ## 5. Loop-carried phi-invariant (`i <u len` on entry and backedge) -/

def loopCarriedBoundFn : Func [i64, i64] [i64] := fun _ _ (ptr, len, ()) =>
  .let_ (op2 (.ult i64) (.imm 0) (.var len)) fun (hasOne, ()) =>
  .jnz (.var hasOne)
    (loop1 (ts := [i64, i64])
      (fun loop (i, acc, ()) =>
        .load (t := i64) (.var ptr) fun w =>
        .let_ (op2 (.ult i64) (.var i) (.var len)) fun (cRedund, ()) =>
        .jnz (.var cRedund)
          (.let_ (op2 (.add i64) (.var acc) (.var w)) fun (acc', ()) =>
           .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
           .let_ (op2 (.ult i64) (.var i') (.var len)) fun (cBack, ()) =>
           .jnz (.var cBack)
             (.jump loop (.var i', .var acc', ()))
             (.ret (.var acc', ())))
          (.ret (.imm 999, ())))
      (fun loop => .jump loop (.imm 0, .imm 0, ())))
    (.ret (.imm 0, ()))

def loopCarriedBoundFlat : TFlat [i64] := reifyFunc loopCarriedBoundFn

#guard countJnz loopCarriedBoundFlat == 3
#guard countJnz (pathCondOptFlat [i64, i64] loopCarriedBoundFlat) == 2

/-! ## 6. Negative test: non-dominated phi guard preserved -/

def negativePhiNoDomFn : Func [i64, i64, i64, i64, .bool] [i64] :=
  fun _ _ (ptr, a, b, lim, sel, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (x, ()) =>
        .load (t := i64) (.var ptr) fun w =>
        .let_ (op2 (.ult i64) (.var x) (.var lim)) fun (ok, ()) =>
        .jnz (.var ok)
          (.let_ (op2 (.add i64) (.var w) (.var x)) fun (r, ()) => .ret (.var r, ()))
          (.ret (.imm 555, ()))) .nil)
      (fun (join, ()) =>
        .jnz (.var sel)
          (.let_ (op2 (.ult i64) (.var a) (.var lim)) fun (c1, ()) =>
           .jnz (.var c1) (.jump join (.var a, ())) (.ret (.imm 1, ())))
          (.jump join (.var b, ())))

def negativePhiNoDomFlat : TFlat [i64] := reifyFunc negativePhiNoDomFn

#guard countJnz negativePhiNoDomFlat == 3
#guard countJnz (pathCondOptFlat [i64, i64, i64, i64, .bool] negativePhiNoDomFlat) == 3

/-! ## 7. Formal `Wf`, `Func.spec`, and `#assert_std3` -/

theorem clampJoinFn_wf : clampJoinFn.Wf := by t_wf_reify

theorem clampJoinFn_spec (Γ : Env) (ptr q tend w : BitVec 64) (m : Mem 64) (X : XPost)
    (hload : loadVal m i64 ptr = some w) :
    Func.spec Γ clampJoinFn (ptr, q, tend, ()) m
      (fun (r, ()) m' => m' = m ∧ r = w + (if tend < q then tend else q)) X := by
  dsimp only [Func.spec, Func.wp, clampJoinFn]
  intro Js hClosed
  simp only [wp, Op.wp, op2, vals, Arg.val, OpCode.wp_cmp, liftCmp,
    CmpOp.evalBits, cast_eq]
  have hJ : ∀ x : BitVec 64, x.toNat ≤ tend.toNat →
      x = (if tend < q then tend else q) → Js.1 (x, ()) m := by
    intro x hle hxeq
    apply hClosed.1 (x, ()) m
    refine ⟨w, hload, ?_⟩
    simp only [wp, Op.wp, op2, vals, Arg.val, OpCode.wp_cmp, OpCode.wp_add, liftCmp, lift2,
      CmpOp.evalBits, cast_eq, BitVec.ule]
    exact ⟨fun _ => ⟨trivial, by rw [hxeq]⟩, fun h => by simp [hle] at h⟩
  by_cases hgt : tend.toNat < q.toNat
  · exact ⟨fun _ => hJ tend (Nat.le_refl _) (by simp [BitVec.lt_def, hgt]),
      fun h => by simp [BitVec.ult, hgt] at h⟩
  · exact ⟨fun h => by simp [BitVec.ult, hgt] at h,
      fun _ => hJ q (by omega) (by simp [BitVec.lt_def, hgt])⟩

theorem clampJoinFn_pc_spec (Γ : Env) (ptr q tend w : BitVec 64) (m : Mem 64) (X : XPost)
    (hload : loadVal m i64 ptr = some w) :
    Func.spec Γ (Func.pathCondOpt clampJoinFn) (ptr, q, tend, ()) m
      (fun (r, ()) m' => m' = m ∧ r = w + (if tend < q then tend else q)) X :=
  Func.pathCondOpt_spec clampJoinFn_wf (clampJoinFn_spec Γ ptr q tend w m X hload)

#assert_std3 LeanQbe.T.Func.pathCondOpt_wf
#assert_std3 LeanQbe.T.Func.pathCondOpt_spec
#assert_std3 LeanQbe.T.Func.pathCondOpt_callsOk
#assert_std3 LeanQbe.T.OptFlatPathCond.pathCondOptFlat_eq
#assert_std3 LeanQbe.T.OptFlatPathCond.pathCondOptFlat_wfCheck
#assert_std3 backtrackPhiGuard_flat_eq
#assert_std3 impliedIneqJoin_flat_eq
#assert_std3 clampJoin_flat_eq
#assert_std3 clampJoinFn_pc_spec

end LeanQbeTest.T.OptFlatPathCondPhiTest

end
