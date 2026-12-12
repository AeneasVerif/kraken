/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Opt
import LeanQbe.T.OptLemmas
import LeanQbe.T.MainFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainLinkReuseCalls
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Ty
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Opt
meta import LeanQbe.T.MainFlat

/-!
# Tests for `MID-1` Post-`TailDup`/`LoopRotate` Cleanup (`Func.lateTailClean` / `lateTailCleanFlat`)

1. Verifies `Func.lateTailClean` (`gvn → memLoad → licmPure → fold → dceP`) eliminates redundant
   loads and exposes constant folding after `Func.tailDup` on an acyclic `tflatSize ≥ 32` diamond
   (`postTailDupLoadFn`: `3 → 1` loads, `99 + 20 → 119#64`), while a pre-`lateTailClean` pipeline
   leaves all `3` loads intact.
2. Verifies `tflatLoops > 0` activation on a rotated loop with shared exit join
   (`postLoopExitLoadFn`: `3 → 1` loads) and verifies tiny acyclic helpers (`tflatLoops = 0`,
   `tflatSize < 32`) are preserved identically by `lateTailCleanFlat`.
3. Verifies `Func.lateOpt` / `midStageFlat` parity, `Func.spec` separation-logic refinement,
   `Expr.callsOk`, and `<= std3` kernel axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MidCleanTest

open LeanQbe.T

/-! ## Helpers -/

mutual
def countLoads {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .store _ _ k | .call _ _ _ k _ => countLoads k
  | .load _ _ k => 1 + countLoads k
  | .jnz _ t e => countLoads t + countLoads e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countLoadsB bs + countLoads k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countLoads k
  | .stackalloc _ _ _ body k => countLoads body + countLoads k

def countLoadsB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countLoads b + countLoadsB bs
end

def mixChain {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → V i64 → V i64 → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | 0, _, _, acc, k => k acc
  | n + 1, x, y, acc, k =>
    .let_ (op2 (.add i64) (.var acc) (.var x)) fun (t1, ()) =>
    .let_ (op2 (.xor i64) (.var t1) (.var y)) fun (t2, ()) =>
    mixChain n x y t2 k

def mixChainVal : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64
  | 0, _, _, acc => acc
  | n + 1, x, y, acc => mixChainVal n x y ((acc + x) ^^^ y)

theorem mixChain_wp {Γ : Env} {rs : List Ty} (n : Nat) (x y acc : BitVec 64)
    (m : Mem 64) {Q : Post rs} {X : XPost}
    {k : Val i64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (mixChainVal n x y acc)) m) :
    wp Γ Q X (mixChain n x y acc k) m := by
  induction n generalizing acc with
  | zero => exact hk
  | succ n ih =>
    dsimp only [mixChain, mixChainVal, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
      lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, cast_eq]
    exact ih ((acc + x) ^^^ y) hk

/-! ## 1. Post-`tailDup` Redundant Load & Fold Diamond (`tflatSize ≥ 32`) -/

/-- Entry loads `*ptr` (`v0`), mixes `(x, y)` so `tflatSize ≥ 32`, branches to read-only `true`
or storing `99 -> ptr` `false`, and merges at a `2`-op tail join that re-loads `*ptr` (`v1`).
Before `tailDup`, `v1` cannot be eliminated because only `false` writes `ptr`; after `tailDup`,
`lateTailClean` eliminates both duplicated loads (`3 → 1`) and folds `99 + 20 → 119#64`. -/
def postTailDupLoadFn : Func [i64, .bool, i64, i64] [i64] :=
  fun _ _ (ptr, cond, x, y, ()) =>
    .load (t := i64) (.var ptr) fun v0 =>
    mixChain 16 x y x fun acc =>
    .let_ (op2 (.and i64) (.var acc) (.imm 1#64)) fun (b, ()) =>
    .let_ (op2 (.ne i64) (.var b) (.imm 0#64)) fun (c1, ()) =>
    .let_ (op2 (.xor .bool) (.var cond) (.var c1)) fun (c2, ()) =>
    .group (sig := [[i64]])
      (fun _ =>
        .cons (fun (off, ()) =>
          .load (t := i64) (.var ptr) fun v1 =>
          .let_ (op2 (.add i64) (.var v1) (.var off)) fun (r, ()) =>
          .ret (.var r, ())) .nil)
      (fun (join, ()) =>
        .jnz (.var c2)
          (.let_ (op2 (.add i64) (.var v0) (.imm 10#64)) fun (offT, ()) =>
            .jump join (.var offT, ()))
          (.store (t := i64) (.imm 99#64) (.var ptr)
            (.jump join (.imm 20#64, ()))))

theorem postTailDupLoadFn_wf : postTailDupLoadFn.Wf := by t_wf_reify

/-- Pre-`lateTailClean` pipeline leaves all `3` loads in place after `tailDup`. -/
def preCleanPostTailDup : TFlat [i64] :=
  reifyFunc (Func.tailDup (Func.dceP (Func.fold (Func.condThreadLateOpt
    (Func.lateLoopRotate (Func.lateCfgPost (Func.lateCfgPre (Func.lateCorePost
      (Func.lateCorePre (Func.legal LegalTarget.x64 postTailDupLoadFn))))))))))

#guard tflatLoops (reifyFunc postTailDupLoadFn) == 0
#guard tflatSize (reifyFunc postTailDupLoadFn) ≥ 32
#guard countLoads preCleanPostTailDup == 3
#guard countLoads (reifyFunc (Func.lateTailClean
  (denoteFunc (as := [i64, .bool, i64, i64]) preCleanPostTailDup))) == 1
#guard tflatSize (reifyFunc (Func.lateTailClean
  (denoteFunc (as := [i64, .bool, i64, i64]) preCleanPostTailDup))) <
  tflatSize preCleanPostTailDup
#guard countLoads (reifyFunc (Func.lateOpt postTailDupLoadFn)) == 1
#guard countLoads (midStageFlat LegalTarget.x64
  ⟨"ptd", [i64, .bool, i64, i64], [i64], reifyFunc postTailDupLoadFn⟩).body == 1

theorem postTailDupLoadFn_lateOpt_wf : (Func.lateOpt postTailDupLoadFn).Wf :=
  Func.lateOpt_wf postTailDupLoadFn_wf

theorem postTailDupLoadFn_lateTailClean_callsOk :
    ((Func.lateTailClean postTailDupLoadFn) (fun _ => Unit) (fun _ => Unit)
      (Tup.units _)).callsOk [] [] :=
  Func.lateTailClean_callsOk postTailDupLoadFn_wf (by
    dsimp only [postTailDupLoadFn, mixChain, Expr.callsOk, Blocks.callsOk]
    repeat constructor)

theorem postTailDupLoadFn_lateOpt_spec (Γ : Env) (ptr v x y : BitVec 64) (cond : Bool)
    {R : Mem 64 → Prop} (m : Mem 64) (hm : (cell64 ptr v ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.lateOpt postTailDupLoadFn) (ptr, cond, x, y, ()) m
      (fun (r, ()) m' =>
        let c2 := cond ^^ ((mixChainVal 16 x y x &&& 1#64) != 0#64)
        if c2 then
          (cell64 ptr v ⋆ R) m' ∧ r = v + (v + 10#64)
        else
          (cell64 ptr 99#64 ⋆ R) m' ∧ r = 99#64 + 20#64) X := by
  apply Func.lateOpt_spec postTailDupLoadFn_wf
  dsimp only [Func.spec, Func.wp, postTailDupLoadFn, wp, Arg.val]
  refine ⟨v, loadVal_cell64 hm, ?_⟩
  refine mixChain_wp 16 x y x m ?_
  dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits,
    Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, cast_eq]
  intro (join, ()) hClosed
  dsimp only [vals, Arg.val, wp]
  constructor
  · intro hcT
    apply hClosed.1 (v + 10#64, ()) m
    dsimp only [wp, Arg.val]
    refine ⟨v, loadVal_cell64 hm, ?_⟩
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, cast_eq]
    cases cond <;> simp_all
  · intro hcF
    obtain ⟨hst, hm'⟩ := store_cell64 99#64 hm
    refine ⟨hst, ?_⟩
    apply hClosed.1 (20#64, ()) (storeMem m i64 ptr 99#64)
    dsimp only [wp, Arg.val]
    refine ⟨99#64, loadVal_cell64 hm', ?_⟩
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, cast_eq]
    cases cond <;> simp_all

/-! ## 2. Post-`loopRotate`/`tailDup` Loop Cleanup (`tflatLoops > 0`) & Tiny Gate -/

/-- Counted loop loading `*ptr` (`v0`) and exiting to a shared join on either a read-only hit
(`hit`) or a storing break (`99 -> ptr`); load-header `loopRotate + tailDup` produces `2` `v0`
loads (pre-entry + loop) plus `3` duplicated exit-join loads (`5` loads pre-clean), and
`lateTailClean` (`tflatLoops > 0`) eliminates all `3` exit-join loads (`5 → 2`). -/
def postLoopExitLoadFn : Func [i64, i64] [i64] :=
  fun _ _ (ptr, n, ()) =>
    .group (sig := [[i64]])
      (fun _ =>
        .cons (fun (off, ()) =>
          .load (t := i64) (.var ptr) fun v1 =>
          .let_ (op2 (.add i64) (.var v1) (.var off)) fun (r, ()) =>
          .ret (.var r, ())) .nil)
      (fun (exitJoin, ()) =>
        loop1 (ts := [i64])
          (fun loop (i, ()) =>
            .let_ (op2 (.ult i64) (.var i) (.var n)) fun (c, ()) =>
            .jnz (.var c)
              (.load (t := i64) (.var ptr) fun v0 =>
               .let_ (op2 (.eq i64) (.var i) (.imm 5#64)) fun (brk, ()) =>
               .jnz (.var brk)
                 (.store (t := i64) (.imm 99#64) (.var ptr)
                   (.jump exitJoin (.imm 20#64, ())))
                 (.let_ (op2 (.eq i64) (.var v0) (.imm 7#64)) fun (hit, ()) =>
                  .jnz (.var hit)
                    (.jump exitJoin (.var v0, ()))
                    (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
                     .jump loop (.var i', ()))))
              (.ret (.imm 0#64, ())))
          (fun loop => .jump loop (.imm 0#64, ())))

def preCleanPostLoopExit : TFlat [i64] :=
  reifyFunc (Func.tailDup (Func.dceP (Func.fold (Func.condThreadLateOpt
    (Func.lateLoopRotate (Func.lateCfgPost (Func.lateCfgPre (Func.lateCorePost
      (Func.lateCorePre (Func.legal LegalTarget.x64 postLoopExitLoadFn))))))))))

#guard tflatLoops (reifyFunc postLoopExitLoadFn) > 0
#guard countLoads preCleanPostLoopExit == 5
#guard countLoads (reifyFunc (Func.lateOpt postLoopExitLoadFn)) == 2
#guard countLoads (midStageFlat LegalTarget.x64
  ⟨"ple", [i64, i64], [i64], reifyFunc postLoopExitLoadFn⟩).body == 2

/-- Tiny acyclic helper (`tflatLoops = 0`, `tflatSize < 32`) is skipped verbatim by
`lateTailCleanFlat`. -/
def tinyHelperFn : Func [i64, i64] [i64] := fun _ _ (x, y, ()) =>
  .let_ (op2 (.add i64) (.var x) (.var y)) fun (s, ()) =>
  .ret (.var s, ())

#guard tflatLoops (reifyFunc tinyHelperFn) == 0
#guard tflatSize (reifyFunc tinyHelperFn) < 32

theorem tinyHelper_lateTailCleanFlat_eq :
    lateTailCleanFlat [i64, i64] (reifyFunc tinyHelperFn) = reifyFunc tinyHelperFn := by
  t_kernel_rfl

theorem postTailDupLoadFn_mid_eq :
    (midStageFlat LegalTarget.x64
      (TFlatFn.mk "ptd" [i64, .bool, i64, i64] [i64] (reifyFunc postTailDupLoadFn))).toFn =
      Fn.midFromEarly LegalTarget.x64
        (TFlatFn.mk "ptd" [i64, .bool, i64, i64] [i64] (reifyFunc postTailDupLoadFn)).toFn :=
  midStageFlat_toFn LegalTarget.x64
    (TFlatFn.mk "ptd" [i64, .bool, i64, i64] [i64] (reifyFunc postTailDupLoadFn))
    (PassFlatKit.reifyFunc_wfCheck postTailDupLoadFn_wf)

#assert_std3 LeanQbe.T.Func.lateTailClean_wf
#assert_std3 LeanQbe.T.Func.lateTailClean_spec
#assert_std3 LeanQbe.T.Func.lateCondThread_wf
#assert_std3 LeanQbe.T.Func.lateCondThread_spec
#assert_std3 LeanQbe.T.Func.lateOpt_wf
#assert_std3 LeanQbe.T.Func.lateOpt_spec
#assert_std3 LeanQbe.T.denoteFunc_lateTailCleanFlat
#assert_std3 LeanQbe.T.midStageFlat_toFn
#assert_std3 postTailDupLoadFn_lateOpt_spec
#assert_std3 postTailDupLoadFn_lateTailClean_callsOk
#assert_std3 postTailDupLoadFn_mid_eq

end LeanQbeTest.T.MidCleanTest
