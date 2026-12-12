module

import LeanQbe.T.TailDupLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Legal
import LeanQbe.T.Main
import LeanQbe.T.MainLemmas
import LeanQbe.T.Spill
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbeTest.T.RegaLitmusTarget
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.TailDup
meta import LeanQbe.T.Main
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbeTest.T.RegaLitmusTarget
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Targeted Unit, Soundness, `RegaLitmus`, `Kissat.Plain`, & Axiom Tests for `TailDup`

Covers:
1. Multi-predecessor join-trampoline elimination (`loopLatchTrampoline`, `retJoinTrampoline`,
   2-hop `chainTrampoline`, `loadStoreTrampoline`), verified via `t_kernel_rfl`.
2. Negative heuristic guards: `> maxPreds` (`3` preds), `> maxInstrs` (`3` instrs),
   self-recursive block, `.jnz` block, `allowMem = false`, and adversarial `DupPlan` rejection.
3. Formal `Func.Wf`, `Func.wp` / `Func.spec` refinement via `tailDup_wp` / `Func.tailDup_spec`,
   and `Func.tailDup_callsOk` / `Fn.tailDup_callsOk`.
4. `LegalTarget.{x64, aarch64}` legality and `Rega.lowerFn` + `checkCompile` on
   `RegaLitmus.litmusTarget`, verifying fewer emitted `jmp`s after `Fn.tailDup`.
5. `Kissat.Plain` (`59` functions) corpus check (`Func.checkTFlat` and static
   jump/block elimination counts).
6. `#print axioms` audit (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.TailDupTest

open LeanQbe.T
open LeanQbe.T.TailDup
open LeanQbe.T.RegaLitmus
open LeanQbe.T.Examples.Kissat.Plain

/-! ## 1. Structural & Kernel-Checked Tail-Duplication Tests -/

/-- Loop with a 2-predecessor, 1-instruction latch trampoline (`join`) matching the
`Rega.lowerBlocks` layout bottleneck (`latch` has two `.jnz` arms jumping to `join`, and
`join` executes `acc + d` then jumps back to `latch`). -/
def loopLatchTrampoline : Func [i64] [i64] := fun _ _ (n, ()) =>
  .group (sig := [[i64, i64], [i64, i64, i64]])
    (fun (latch, join, ()) =>
      .cons (fun (i, acc, ()) =>
        .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op2 (.and i64) (.var i) (.imm 1)) fun (m1, ()) =>
           .let_ (op2 (.ne i64) (.var m1) (.imm 0)) fun (odd, ()) =>
           .jnz (.var odd)
             (.jump join (.var i, .var acc, .var i, ()))
             (.jump join (.var i, .var acc, .imm 1, ())))
          (.ret (.var acc, ())))
      (.cons (fun (i, acc, delta, ()) =>
        .let_ (op2 (.add i64) (.var acc) (.var delta)) fun (acc', ()) =>
        .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
        .jump latch (.var i', .var acc', ()))
      .nil))
    (fun (latch, _, ()) => .jump latch (.var n, .imm 0, ()))

theorem loopLatchTrampoline_td : Func.tailDup loopLatchTrampoline = fun _ _ (n, ()) =>
    .group (sig := [[i64, i64]])
      (fun (latch, ()) =>
        .cons (fun (i, acc, ()) =>
          .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (c, ()) =>
          .jnz (.var c)
            (.let_ (op2 (.and i64) (.var i) (.imm 1)) fun (m1, ()) =>
             .let_ (op2 (.ne i64) (.var m1) (.imm 0)) fun (odd, ()) =>
             .jnz (.var odd)
               (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
                .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                .jump latch (.var i', .var acc', ()))
               (.let_ (op2 (.add i64) (.var acc) (.imm 1)) fun (acc', ()) =>
                .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                .jump latch (.var i', .var acc', ())))
            (.ret (.var acc, ())))
        .nil)
      (fun (latch, ()) => .jump latch (.var n, .imm 0, ())) := by
  t_kernel_rfl

/-- Multi-predecessor 2-instruction `.ret` join trampoline (`exitJoin`) unwrapped completely. -/
def retJoinTrampoline : Func [.bool, i64, i64] [i64] := fun _ _ (c, x, y, ()) =>
  .group (sig := [[i64]])
    (fun _ =>
      .cons (fun (v, ()) =>
        .let_ (op2 (.add i64) (.var v) (.imm 10)) fun (v1, ()) =>
        .let_ (op2 (.xor i64) (.var v1) (.imm 3)) fun (v2, ()) =>
        .ret (.var v2, ())) .nil)
    (fun (exitJoin, ()) =>
      .jnz (.var c)
        (.let_ (op2 (.add i64) (.var x) (.imm 1)) fun (a, ()) =>
         .jump exitJoin (.var a, ()))
        (.let_ (op2 (.sub i64) (.var y) (.imm 1)) fun (b, ()) =>
         .jump exitJoin (.var b, ())))

theorem retJoinTrampoline_td : Func.tailDup retJoinTrampoline = fun _ _ (c, x, y, ()) =>
    .jnz (.var c)
      (.let_ (op2 (.add i64) (.var x) (.imm 1)) fun (a, ()) =>
       .let_ (op2 (.add i64) (.var a) (.imm 10)) fun (v1, ()) =>
       .let_ (op2 (.xor i64) (.var v1) (.imm 3)) fun (v2, ()) =>
       .ret (.var v2, ()))
      (.let_ (op2 (.sub i64) (.var y) (.imm 1)) fun (b, ()) =>
       .let_ (op2 (.add i64) (.var b) (.imm 10)) fun (v1, ()) =>
       .let_ (op2 (.xor i64) (.var v1) (.imm 3)) fun (v2, ()) =>
       .ret (.var v2, ())) := by
  t_kernel_rfl

/-- 2-hop chain of 1-instruction trampolines (`b1 -> b2 -> latch`), collapsed by `maxIters`. -/
def chainTrampoline : Func [.bool, i64] [i64] := fun _ _ (c, n, ()) =>
  .group (sig := [[i64], [i64], [i64]])
    (fun (latch, b1, b2, ()) =>
      .cons (fun (i, ()) =>
        .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (nz, ()) =>
        .jnz (.var nz)
          (.jnz (.var c) (.jump b1 (.var i, ())) (.jump b2 (.var i, ())))
          (.ret (.var i, ())))
      (.cons (fun (x, ()) =>
        .let_ (op2 (.sub i64) (.var x) (.imm 1)) fun (x', ()) =>
        .jump b2 (.var x', ()))
      (.cons (fun (y, ()) =>
        .let_ (op2 (.and i64) (.var y) (.imm 0xff)) fun (y', ()) =>
        .jump latch (.var y', ()))
      .nil)))
    (fun (latch, _, _, ()) => .jump latch (.var n, ()))

theorem chainTrampoline_td : Func.tailDup chainTrampoline = fun _ _ (c, n, ()) =>
    .group (sig := [[i64]])
      (fun (latch, ()) =>
        .cons (fun (i, ()) =>
          .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (nz, ()) =>
          .jnz (.var nz)
            (.jnz (.var c)
              (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (x', ()) =>
               .let_ (op2 (.and i64) (.var x') (.imm 0xff)) fun (y', ()) =>
               .jump latch (.var y', ()))
              (.let_ (op2 (.and i64) (.var i) (.imm 0xff)) fun (y', ()) =>
               .jump latch (.var y', ())))
            (.ret (.var i, ())))
        .nil)
      (fun (latch, ()) => .jump latch (.var n, ())) := by
  t_kernel_rfl

/-- Memory-op join block (`load` + `add`) duplicated under `allowMem = true`, preserved when
`allowMem = false`. -/
def loadJoinTrampoline : Func [.bool, i64, i64] [i64] := fun _ _ (c, p1, p2, ()) =>
  .group (sig := [[i64]])
    (fun _ =>
      .cons (fun (p, ()) =>
        .load i64 (.var p) fun v =>
        .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (r, ()) =>
        .ret (.var r, ())) .nil)
    (fun (J, ()) => .jnz (.var c) (.jump J (.var p1, ())) (.jump J (.var p2, ())))

theorem loadJoinTrampoline_mem_on :
    Func.tailDup loadJoinTrampoline = fun _ _ (c, p1, p2, ()) =>
      .jnz (.var c)
        (.load i64 (.var p1) fun v =>
         .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (r, ()) =>
         .ret (.var r, ()))
        (.load i64 (.var p2) fun v =>
         .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (r, ()) =>
         .ret (.var r, ())) := by
  t_kernel_rfl

theorem loadJoinTrampoline_mem_off :
    reifyFunc (Func.tailDup loadJoinTrampoline { allowMem := false }) =
      reifyFunc loadJoinTrampoline := by
  t_kernel_rfl

/-! ## 2. Negative Heuristic Guards & Adversarial Plan Rejection -/

/-- `3`-predecessor join block exceeds `maxPreds = 2` and is NOT duplicated. -/
def threePredJoin : Func [i64, i64] [i64] := fun _ _ (x, y, ()) =>
  .group (sig := [[i64]])
    (fun _ =>
      .cons (fun (v, ()) =>
        .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (r, ()) =>
        .ret (.var r, ())) .nil)
    (fun (J, ()) =>
      .let_ (op2 (.eq i64) (.var x) (.imm 0)) fun (c0, ()) =>
      .jnz (.var c0) (.jump J (.var y, ()))
        (.let_ (op2 (.eq i64) (.var x) (.imm 1)) fun (c1, ()) =>
         .jnz (.var c1) (.jump J (.var x, ())) (.jump J (.imm 7, ()))))

theorem threePredJoin_keep :
    reifyFunc (Func.tailDup threePredJoin) = reifyFunc threePredJoin := by
  t_kernel_rfl

/-- `3`-instruction join block exceeds `maxInstrs = 2` and is NOT duplicated. -/
def threeInstrJoin : Func [.bool, i64, i64] [i64] := fun _ _ (c, x, y, ()) =>
  .group (sig := [[i64]])
    (fun _ =>
      .cons (fun (v, ()) =>
        .let_ (op2 (.add i64) (.var v) (.imm 1)) fun (a, ()) =>
        .let_ (op2 (.xor i64) (.var a) (.imm 2)) fun (b, ()) =>
        .let_ (op2 (.add i64) (.var b) (.imm 3)) fun (r, ()) =>
        .ret (.var r, ())) .nil)
    (fun (J, ()) => .jnz (.var c) (.jump J (.var x, ())) (.jump J (.var y, ())))

theorem threeInstrJoin_keep :
    reifyFunc (Func.tailDup threeInstrJoin) = reifyFunc threeInstrJoin := by
  t_kernel_rfl

/-- Adversarial invalid `DupPlan` claiming `.dup` when block `0` jumps to `.drop` block `1`. -/
def badDupPlan : DupPlan :=
  .group [.dup, .drop]
    (.cons (.node1 .leaf) (.cons .leaf .nil))
    (.node1 .leaf)

def twoBlockForBadPlan : Func [i64] [i64] := fun _ _ (x, ()) =>
  .group (sig := [[i64], [i64]])
    (fun (_, b1, ()) =>
      .cons (fun (a, ()) => .let_ (op2 (.add i64) (.var a) (.imm 1)) fun (a', ()) =>
        .jump b1 (.var a', ()))
      (.cons (fun (b, ()) => .ret (.var b, ())) .nil))
    (fun (b0, _, ()) => .jump b0 (.var x, ()))

theorem badDupPlan_rejected :
    Func.tailDupWithPlan badDupPlan twoBlockForBadPlan = twoBlockForBadPlan := by
  t_kernel_rfl

/-! ## 3. Formal `Wf`, `tailDup_wp` / `Func.spec`, and `callsOk` Soundness -/

theorem loopLatchTrampoline_wf : loopLatchTrampoline.Wf := by t_wf_reify
theorem loopLatchTrampoline_td_wf : (Func.tailDup loopLatchTrampoline).Wf :=
  Func.tailDup_wf loopLatchTrampoline_wf
theorem loopLatchTrampoline_td_check :
    Func.checkTFlat (Func.tailDup loopLatchTrampoline) = true := by
  t_kernel_rfl

theorem retJoinTrampoline_wf : retJoinTrampoline.Wf := by t_wf_reify
theorem retJoinTrampoline_td_wf : (Func.tailDup retJoinTrampoline).Wf :=
  Func.tailDup_wf retJoinTrampoline_wf
theorem retJoinTrampoline_td_check :
    Func.checkTFlat (Func.tailDup retJoinTrampoline) = true := by
  t_kernel_rfl

theorem chainTrampoline_wf : chainTrampoline.Wf := by t_wf_reify
theorem chainTrampoline_td_check :
    Func.checkTFlat (Func.tailDup chainTrampoline) = true := by
  t_kernel_rfl

theorem retJoinTrampoline_spec (Γ : Env) (c : Bool) (x y : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.spec Γ retJoinTrampoline (c, x, y, ()) m
      (fun (r, ()) m' =>
        m' = m ∧ r = ((if c then x + 1 else y - 1) + 10) ^^^ 3) X := by
  dsimp only [Func.spec, Func.wp, retJoinTrampoline]
  intro (J, ()) hClosed
  have hc := hClosed.1
  dsimp only [wp, vals, Arg.val]
  constructor
  · intro hcTrue
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, cast_eq]
    apply hc (x + 1, ()) m
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, cast_eq]
    exact ⟨rfl, by simp [hcTrue]⟩
  · intro hcFalse
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, cast_eq]
    apply hc (y - 1, ()) m
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat,
      Bool.false_eq_true, ↓reduceIte, cast_eq]
    exact ⟨rfl, by simp [hcFalse]⟩

theorem retJoinTrampoline_td_wp (Γ : Env) (c : Bool) (x y : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.wp Γ (Func.tailDup retJoinTrampoline) (c, x, y, ()) m
      (fun (r, ()) m' =>
        m' = m ∧ r = ((if c then x + 1 else y - 1) + 10) ^^^ 3) X :=
  tailDup_wp retJoinTrampoline_wf defaultConfig (retJoinTrampoline_spec Γ c x y m X)

/-- Specification of `loopLatchTrampoline`: sums `step k = if (k &&& 1 != 0) then k else 1`
down to `0` with memory preserved. -/
def loopStepSum : Nat → BitVec 64
  | 0 => 0
  | k + 1 =>
    let bv := BitVec.ofNat 64 (k + 1)
    let delta := if (bv &&& 1#64) != 0#64 then bv else 1#64
    delta + loopStepSum k

private theorem bv64_ofNat_sub_one {k : Nat} (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - (1 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hk]

theorem loopLatchTrampoline_spec (Γ : Env) (n : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.spec Γ loopLatchTrampoline (n, ()) m
      (fun (r, ()) m' => m' = m ∧ r = loopStepSum n.toNat) X := by
  dsimp only [Func.spec, Func.wp, loopLatchTrampoline]
  intro (J_latch, J_join, ()) hClosed
  have hInv : ∀ (k : Nat) (acc : BitVec 64), k < 2 ^ 64 →
      acc + loopStepSum k = loopStepSum n.toNat →
      J_latch (BitVec.ofNat 64 k, acc, ()) m := by
    intro k
    refine Nat.strongRecOn k fun k ih acc hk hAcc => ?_
    apply hClosed.1 (BitVec.ofNat 64 k, acc, ()) m
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, liftCmp, lift2,
      CmpOp.evalBits, Ty.hasFloat, cast_eq]
    cases k with
    | zero =>
      constructor
      · intro h; simp at h
      · intro _; exact ⟨rfl, by simpa [loopStepSum] using hAcc⟩
    | succ k' =>
      have hne0 : BitVec.ofNat 64 (k' + 1) ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp [Nat.mod_eq_of_lt hk] at this
      constructor
      · intro _
        have hStep : ∀ delta : BitVec 64,
            delta = (if (BitVec.ofNat 64 (k' + 1) &&& 1#64 != 0#64) then
              BitVec.ofNat 64 (k' + 1) else 1#64) →
            J_join (BitVec.ofNat 64 (k' + 1), acc, delta, ()) m := by
          intro delta hdelta
          apply hClosed.2.1 (BitVec.ofNat 64 (k' + 1), acc, delta, ()) m
          dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, Ty.hasFloat, cast_eq]
          rw [bv64_ofNat_sub_one hk]
          refine ih k' (Nat.lt_succ_self k') (acc + delta) (by omega) ?_
          calc
            (acc + delta) + loopStepSum k' = acc + (delta + loopStepSum k') :=
              BitVec.add_assoc acc delta (loopStepSum k')
            _ = acc + loopStepSum (k' + 1) := by simp only [loopStepSum, hdelta]
            _ = loopStepSum n.toNat := hAcc
        constructor
        · intro hodd
          have hne : BitVec.ofNat 64 (k' + 1) &&& 1#64 ≠ 0#64 := by
            simpa using of_decide_eq_true hodd
          exact hStep (BitVec.ofNat 64 (k' + 1)) (by simp [bne_iff_ne, hne])
        · intro heven
          have heq : BitVec.ofNat 64 (k' + 1) &&& 1#64 = 0#64 := by
            simpa using of_decide_eq_false heven
          exact hStep 1#64 (by simp [heq])
      · intro h
        exact absurd hne0 (of_decide_eq_false h)
  dsimp only [wp, vals, Arg.val]
  simpa [BitVec.ofNat_toNat] using hInv n.toNat 0#64 n.isLt (by simp)

theorem loopLatchTrampoline_td_wp (Γ : Env) (n : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.wp Γ (Func.tailDup loopLatchTrampoline) (n, ()) m
      (fun (r, ()) m' => m' = m ∧ r = loopStepSum n.toNat) X :=
  tailDup_wp loopLatchTrampoline_wf defaultConfig (loopLatchTrampoline_spec Γ n m X)

theorem retJoinTrampoline_td_callsOk :
    ((Func.tailDup retJoinTrampoline) UnitV (fun _ => Unit) (Tup.units _)).callsOk [] [] :=
  Func.tailDup_callsOk retJoinTrampoline_wf defaultConfig (by
    simp [retJoinTrampoline, Expr.callsOk, Blocks.callsOk])

/-! ## 4. `LegalTarget.{x64, aarch64}` & `RegaLitmus` Codegen Checks -/

def loopLatchFn : Fn := ⟨"loop_latch_tramp", [i64], [i64], loopLatchTrampoline⟩
def retJoinFn : Fn := ⟨"ret_join_tramp", [.bool, i64, i64], [i64], retJoinTrampoline⟩
def chainFn : Fn := ⟨"chain_tramp", [.bool, i64], [i64], chainTrampoline⟩

#guard (Fn.legal .x64 (Fn.tailDup loopLatchFn)).body.isLegal .x64
#guard (Fn.legal .aarch64 (Fn.tailDup loopLatchFn)).body.isLegal .aarch64
#guard (Fn.legal .x64 (Fn.tailDup retJoinFn)).body.isLegal .x64
#guard (Fn.legal .aarch64 (Fn.tailDup retJoinFn)).body.isLegal .aarch64
#guard (Fn.legal .x64 (Fn.tailDup chainFn)).body.isLegal .x64
#guard (Fn.legal .aarch64 (Fn.tailDup chainFn)).body.isLegal .aarch64

meta def litmusCode (f : Fn) : Option (List Instr) :=
  let h := Spill.hints litmusTarget.toIsa f
  match Rega.lowerFn litmusTarget.toIsa h f.ext f with
  | .ok c => some c
  | .error _ => none

meta def countLitmusJmps (ds : List Instr) : Nat :=
  (ds.filter fun | .jmp _ => true | _ => false).length

def retJoinLitmusFn : Fn := ⟨"ret_join_litmus", [i64, i64, i64], [i64], fun _ _ (a, x, y, ()) =>
  .let_ (op2 (.ne i64) (.var a) (.imm 0)) fun (c, ()) =>
  retJoinTrampoline _ _ (c, x, y, ())⟩

def chainLitmusFn : Fn := ⟨"chain_litmus", [i64, i64], [i64], fun _ _ (a, n, ()) =>
  .let_ (op2 (.ne i64) (.var a) (.imm 0)) fun (c, ()) =>
  chainTrampoline _ _ (c, n, ())⟩

#guard match litmusCode loopLatchFn, litmusCode (Fn.tailDup loopLatchFn) with
  | some c0, some c1 => countLitmusJmps c1 < countLitmusJmps c0
  | _, _ => false

#guard match litmusCode retJoinLitmusFn, litmusCode (Fn.tailDup retJoinLitmusFn) with
  | some c0, some c1 => countLitmusJmps c1 < countLitmusJmps c0
  | _, _ => false

#guard match litmusCode chainLitmusFn, litmusCode (Fn.tailDup chainLitmusFn) with
  | some c0, some c1 => countLitmusJmps c1 ≤ countLitmusJmps c0
  | _, _ => false

/-! ## 5. Kissat `Plain` (`59` Fns) Static Jump/Block Elimination -/

mutual
meta def countTFlatJumps {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countTFlatJumps k
  | .jnz _ t e => countTFlatJumps t + countTFlatJumps e
  | .jump _ _ => 1
  | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countTFlatJumpsB bs + countTFlatJumps k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countTFlatJumps k
  | .stackalloc _ _ _ body k => countTFlatJumps body + countTFlatJumps k

meta def countTFlatJumpsB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countTFlatJumps b + countTFlatJumpsB bs
end

mutual
meta def countTFlatBlocks {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countTFlatBlocks k
  | .jnz _ t e => countTFlatBlocks t + countTFlatBlocks e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := sig) bs k => sig.length + countTFlatBlocksB bs + countTFlatBlocks k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countTFlatBlocks k
  | .stackalloc _ _ _ body k => countTFlatBlocks body + countTFlatBlocks k

meta def countTFlatBlocksB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countTFlatBlocks b + countTFlatBlocksB bs
end

/-- `(name, checkTFlat, jumpsBefore, jumpsAfter, blocksBefore, blocksAfter)` on `Kissat.Plain`. -/
meta def plainTailDupReport : List (String × Bool × Nat × Nat × Nat × Nat) :=
  plainFns.map fun f =>
    let lf := f.earlyOpt.legal LegalTarget.x64
    let s1 := Fn.renorm ⟨lf.name, lf.as, lf.rs, Func.lateCorePre lf.body⟩
    let s2 := Fn.renorm ⟨s1.name, s1.as, s1.rs, Func.lateCorePost s1.body⟩
    let s3 := Fn.renorm ⟨s2.name, s2.as, s2.rs,
      Func.lateCfgPreWith LegalTarget.x64.foldAddrDisp (LegalTarget.x64.keepsPacked v4i32) s2.body⟩
    let s4 := Fn.renorm ⟨s3.name, s3.as, s3.rs, Func.lateLoopRotate s3.body⟩
    let mf := Fn.renorm ⟨s4.name, s4.as, s4.rs,
      Func.dceP (Func.fold (Func.condThreadLateOpt s4.body))⟩
    let td := Fn.tailDup mf
    let tf0 := reifyFunc mf.body
    let tf1 := reifyFunc td.body
    (f.name, Func.checkTFlat td.body, countTFlatJumps tf0, countTFlatJumps tf1,
      countTFlatBlocks tf0, countTFlatBlocks tf1)

#eval show IO Unit from do
  let totJ0 := plainTailDupReport.foldl (fun a r => a + r.2.2.1) 0
  let totJ1 := plainTailDupReport.foldl (fun a r => a + r.2.2.2.1) 0
  let totB0 := plainTailDupReport.foldl (fun a r => a + r.2.2.2.2.1) 0
  let totB1 := plainTailDupReport.foldl (fun a r => a + r.2.2.2.2.2) 0
  let touched := plainTailDupReport.filter fun r =>
    r.2.2.1 != r.2.2.2.1 || r.2.2.2.2.1 != r.2.2.2.2.2
  IO.println
    s!"[Kissat.Plain x64 mid] fns={plainTailDupReport.length} touched={touched.length}"
  IO.println s!"  jumps={totJ0}->{totJ1} (drop={totJ0 - totJ1})"
  IO.println s!"  blocks={totB0}->{totB1} (drop={totB0 - totB1})"

#guard plainTailDupReport.all (·.2.1)
#guard plainTailDupReport.foldl (fun a r => a + r.2.2.1) 0 >
  plainTailDupReport.foldl (fun a r => a + r.2.2.2.1) 0
#guard plainTailDupReport.foldl (fun a r => a + r.2.2.2.2.1) 0 >
  plainTailDupReport.foldl (fun a r => a + r.2.2.2.2.2) 0

/-- Same-group `6`-predecessor `.jnz` loop latch exiting directly via `.ret`: duplicated into all
`6` continue paths (`OPT-14` sibling back-edge latch + `.ret` exit arm). -/
def sixPredRetLatchLoop : Func [i64, i64] [i64] := fun _ _ (tag, n, ()) =>
  .group (sig := [[i64, i64], [i64, i64]])
    (fun (hdr, latch, ()) =>
      .cons (fun (i, acc, ()) =>
        .let_ (op2 (.eq i64) (.var tag) (.imm 0)) fun (c0, ()) =>
        .jnz (.var c0) (.jump latch (.var i, .var acc, ()))
          (.let_ (op2 (.eq i64) (.var tag) (.imm 1)) fun (c1, ()) =>
           .jnz (.var c1)
             (.let_ (op2 (.add i64) (.var acc) (.imm 1)) fun (a1, ()) =>
               .jump latch (.var i, .var a1, ()))
             (.let_ (op2 (.eq i64) (.var tag) (.imm 2)) fun (c2, ()) =>
              .jnz (.var c2)
                (.let_ (op2 (.add i64) (.var acc) (.imm 2)) fun (a2, ()) =>
                  .jump latch (.var i, .var a2, ()))
                (.let_ (op2 (.eq i64) (.var tag) (.imm 3)) fun (c3, ()) =>
                 .jnz (.var c3)
                   (.let_ (op2 (.add i64) (.var acc) (.imm 3)) fun (a3, ()) =>
                     .jump latch (.var i, .var a3, ()))
                   (.let_ (op2 (.eq i64) (.var tag) (.imm 4)) fun (c4, ()) =>
                    .jnz (.var c4)
                      (.let_ (op2 (.add i64) (.var acc) (.imm 4)) fun (a4, ()) =>
                        .jump latch (.var i, .var a4, ()))
                      (.let_ (op2 (.add i64) (.var acc) (.imm 5)) fun (a5, ()) =>
                        .jump latch (.var i, .var a5, ())))))))
      (.cons (fun (li, lacc, ()) =>
        .let_ (op2 (.sub i64) (.var li) (.imm 1)) fun (i', ()) =>
        .let_ (op2 (.ne i64) (.var i') (.imm 0)) fun (nz, ()) =>
        .jnz (.var nz) (.jump hdr (.var i', .var lacc, ())) (.ret (.var lacc, ()))) .nil))
    (fun (hdr, _, ()) => .jump hdr (.var n, .imm 0, ()))

theorem sixPredRetLatchLoop_wf : sixPredRetLatchLoop.Wf := by t_wf_reify
theorem sixPredRetLatchLoop_td_wf : (Func.tailDup sixPredRetLatchLoop).Wf :=
  Func.tailDup_wf sixPredRetLatchLoop_wf

#guard Func.checkTFlat (Func.tailDup sixPredRetLatchLoop) == true
#guard countTFlatBlocks (reifyFunc (Func.tailDup sixPredRetLatchLoop)) == 2
#guard countTFlatBlocks (reifyFunc (Func.tailDup sixPredRetLatchLoop
  { maxLatchPreds := 6, allowBareJnzLatch := true })) == 1
#guard countTFlatBlocks (reifyFunc (Func.tailDup sixPredRetLatchLoop
  { maxLatchPreds := 3, allowBareJnzLatch := true })) == 2

/-- Loop with OOB-skip bare `.jump latch` guard arms (`kissat_analyze_reason` pattern):
even with `2` predecessors, a `.jnz` latch targeted by a bare `.jnz` guard arm must NOT be
duplicated under default config (`maxLatchPreds := 2, allowBareJnzLatch := false`). -/
def oobGuardLatchLoop : Func [i64, i64] [i64] := fun _ _ (lim, n, ()) =>
  .group (sig := [[i64, i64], [i64]])
    (fun (hdr, exitB, ()) =>
      .cons (fun (i, acc, ()) =>
        .group (sig := [[i64, i64]])
          (fun _ =>
            .cons (fun (li, lacc, ()) =>
              .let_ (op2 (.add i64) (.var li) (.imm 1)) fun (i', ()) =>
              .let_ (op2 (.ult i64) (.var i') (.var n)) fun (ok, ()) =>
              .jnz (.var ok)
                (.jump hdr (.var i', .var lacc, ()))
                (.jump exitB (.var lacc, ()))) .nil)
          (fun (latch, ()) =>
            .let_ (op2 (.ult i64) (.var i) (.var lim)) fun (inBnd, ()) =>
            .jnz (.var inBnd)
              (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc1, ()) =>
                .jump latch (.var i, .var acc1, ()))
              (.jump latch (.var i, .var acc, ()))))
      (.cons (fun (r, ()) =>
        .let_ (op2 (.add i64) (.var r) (.imm 1)) fun (r1, ()) =>
        .let_ (op2 (.xor i64) (.var r1) (.imm 2)) fun (r2, ()) =>
        .let_ (op2 (.add i64) (.var r2) (.imm 3)) fun (r3, ()) =>
        .ret (.var r3, ())) .nil))
    (fun (hdr, _, ()) => .jump hdr (.imm 0, .imm 0, ()))

theorem oobGuardLatchLoop_wf : oobGuardLatchLoop.Wf := by t_wf_reify
theorem oobGuardLatchLoop_td_wf : (Func.tailDup oobGuardLatchLoop).Wf :=
  Func.tailDup_wf oobGuardLatchLoop_wf

#guard Func.checkTFlat (Func.tailDup oobGuardLatchLoop) == true
#guard countTFlatBlocks (reifyFunc (Func.tailDup oobGuardLatchLoop)) ==
  countTFlatBlocks (reifyFunc oobGuardLatchLoop)
#guard countTFlatBlocks (reifyFunc (Func.tailDup oobGuardLatchLoop
  { allowBareJnzLatch := true })) < countTFlatBlocks (reifyFunc oobGuardLatchLoop)

/-! ## 5b. Constant-Argument Join Specialization (`constSpec`) -/

/-- Self-recursive `.bool`-tested join block (`.Lar_ttsim.15` pattern): entry jumps with a dynamic
`flag`, while the two `.jnz` arms inside the loop jump recursively with `.imm true` / `.imm false`.
Expects `keepOrig = true` (dynamic entry) + two constant-specialized clones where the `flag` check
and `.bool` `select` fold away. -/
def ttsimJoinLoop : Func [.bool, i64] [i64] := fun _ _ (initFlag, n, ()) =>
  .group (sig := [[.bool, i64, i64]])
    (fun (hdr, ()) =>
      .cons (fun (flag, i, acc, ()) =>
        .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (nz, ()) =>
        .jnz (.var nz)
          (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
           .let_ (op3 (.select i64) (.var flag) (.imm 10) (.imm 3)) fun (step, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var step)) fun (acc', ()) =>
           .jnz (.var flag)
             (.jump hdr (.imm false, .var i', .var acc', ()))
             (.jump hdr (.imm true, .var i', .var acc', ())))
          (.ret (.var acc, ()))) .nil)
    (fun (hdr, ()) => .jump hdr (.var initFlag, .var n, .imm 0, ()))

theorem ttsimJoinLoop_wf : ttsimJoinLoop.Wf := by t_wf_reify
theorem ttsimJoinLoop_td_wf : (Func.tailDup ttsimJoinLoop).Wf :=
  Func.tailDup_wf ttsimJoinLoop_wf

#guard Func.checkTFlat (Func.tailDup ttsimJoinLoop) == true
#guard countTFlatBlocks (reifyFunc (Func.tailDup ttsimJoinLoop)) == 3

def ttsimJoinLoopModel : Bool → Nat → BitVec 64
  | _, 0 => 0
  | true, k + 1 => 10#64 + ttsimJoinLoopModel false k
  | false, k + 1 => 3#64 + ttsimJoinLoopModel true k

theorem ttsimJoinLoop_spec (Γ : Env) (flag : Bool) (n : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.spec Γ ttsimJoinLoop (flag, n, ()) m
      (fun (r, ()) m' => m' = m ∧ r = ttsimJoinLoopModel flag n.toNat) X := by
  dsimp only [Func.spec, Func.wp, ttsimJoinLoop]
  intro (J_hdr, ()) hClosed
  have hGoal : ∀ (k : Nat) (fl : Bool) (acc : BitVec 64), k < 2 ^ 64 →
      acc + ttsimJoinLoopModel fl k = ttsimJoinLoopModel flag n.toNat →
      J_hdr (fl, BitVec.ofNat 64 k, acc, ()) m := by
    intro k
    refine Nat.strongRecOn k fun k ih fl acc hk hAcc => ?_
    apply hClosed.1 (fl, BitVec.ofNat 64 k, acc, ()) m
    dsimp only [wp, Op.wp, OpCode.wp, op2, op3, vals, Arg.val, liftCmp, lift2,
      CmpOp.evalBits, Ty.hasFloat, cast_eq]
    cases k with
    | zero =>
      constructor
      · intro h; simp at h
      · intro _; exact ⟨rfl, by simpa [ttsimJoinLoopModel] using hAcc⟩
    | succ k' =>
      have hne0 : BitVec.ofNat 64 (k' + 1) ≠ 0#64 := by
        intro h0; have := congrArg BitVec.toNat h0; simp [Nat.mod_eq_of_lt hk] at this
      constructor
      · intro _
        rw [bv64_ofNat_sub_one hk]
        cases fl
        · constructor
          · intro hc; cases hc
          · intro _
            refine ih k' (Nat.lt_succ_self k') true (acc + 3#64) (by omega) ?_
            rw [BitVec.add_assoc]; simpa [ttsimJoinLoopModel] using hAcc
        · constructor
          · intro _
            refine ih k' (Nat.lt_succ_self k') false (acc + 10#64) (by omega) ?_
            rw [BitVec.add_assoc]; simpa [ttsimJoinLoopModel] using hAcc
          · intro hc; cases hc
      · intro h; exact absurd hne0 (of_decide_eq_false h)
  dsimp only [wp, vals, Arg.val]
  simpa [BitVec.ofNat_toNat] using hGoal n.toNat flag 0#64 n.isLt (by simp)

theorem ttsimJoinLoop_td_wp (Γ : Env) (flag : Bool) (n : BitVec 64) (m : Mem 64) (X : XPost) :
    Func.wp Γ (Func.tailDup ttsimJoinLoop) (flag, n, ()) m
      (fun (r, ()) m' => m' = m ∧ r = ttsimJoinLoopModel flag n.toNat) X :=
  tailDup_wp ttsimJoinLoop_wf defaultConfig (ttsimJoinLoop_spec Γ flag n m X)

/-- All-constant `.bits 64` multi-caller tested join (`.Lcollatz_sweep.3` pattern): 3 preds
all pass constant `kind` (`1` or `2`), and the join tests `eq kind 1`, so `keepOrig = false` drops
the unspecialized block and creates 2 clones (`countTFlatBlocks == 2`, `0` runtime `jnz`). -/
def bitsConstJoin : Func [i64, i64] [i64] := fun _ _ (c, x, ()) =>
  .group (sig := [[i64, i64]])
    (fun _ =>
      .cons (fun (kind, v, ()) =>
        .let_ (op2 (.eq i64) (.var kind) (.imm 1)) fun (isOne, ()) =>
        .jnz (.var isOne)
          (.let_ (op2 (.add i64) (.var v) (.imm 10)) fun (r1, ()) =>
           .let_ (op2 (.mul i64) (.var r1) (.imm 3)) fun (r2, ()) =>
           .let_ (op2 (.xor i64) (.var r2) (.imm 5)) fun (r3, ()) =>
           .ret (.var r3, ()))
          (.let_ (op2 (.sub i64) (.var v) (.imm 10)) fun (s1, ()) =>
           .let_ (op2 (.xor i64) (.var s1) (.imm 7)) fun (s2, ()) =>
           .let_ (op2 (.add i64) (.var s2) (.imm 9)) fun (s3, ()) =>
           .ret (.var s3, ()))) .nil)
    (fun (J, ()) =>
      .let_ (op2 (.eq i64) (.var c) (.imm 0)) fun (c0, ()) =>
      .jnz (.var c0) (.jump J (.imm 1, .var x, ()))
        (.let_ (op2 (.eq i64) (.var c) (.imm 1)) fun (c1, ()) =>
         .jnz (.var c1) (.jump J (.imm 2, .var x, ()))
           (.jump J (.imm 1, .var x, ()))))

theorem bitsConstJoin_wf : bitsConstJoin.Wf := by t_wf_reify
theorem bitsConstJoin_td_wf : (Func.tailDup bitsConstJoin).Wf := Func.tailDup_wf bitsConstJoin_wf
theorem bitsConstJoin_td_callsOk :
    ((Func.tailDup bitsConstJoin) UnitV (fun _ => Unit) (Tup.units _)).callsOk [] [] :=
  Func.tailDup_callsOk bitsConstJoin_wf defaultConfig (by
    simp [bitsConstJoin, Expr.callsOk, Blocks.callsOk])

#guard Func.checkTFlat (Func.tailDup bitsConstJoin) == true
#guard countTFlatBlocks (reifyFunc (Func.tailDup bitsConstJoin)) == 2

/-- Mixed const + non-const `.bits 64` multi-caller join (`keepOrig = true`): 2 predecessors pass
`.imm 0` / `.imm 1` and 1 predecessor passes dynamic `.var y`, keeping the original block + adding
the 2 constant clones (`countTFlatBlocks == 3`). -/
def mixedBitsConstJoin : Func [i64, i64, i64] [i64] := fun _ _ (c, y, x, ()) =>
  .group (sig := [[i64, i64]])
    (fun _ =>
      .cons (fun (kind, v, ()) =>
        .let_ (op2 (.ne i64) (.var kind) (.imm 0)) fun (nz, ()) =>
        .jnz (.var nz)
          (.let_ (op2 (.add i64) (.var v) (.imm 10)) fun (r1, ()) =>
           .let_ (op2 (.mul i64) (.var r1) (.imm 3)) fun (r2, ()) =>
           .let_ (op2 (.xor i64) (.var r2) (.imm 5)) fun (r3, ()) =>
           .ret (.var r3, ()))
          (.let_ (op2 (.sub i64) (.var v) (.imm 10)) fun (s1, ()) =>
           .let_ (op2 (.xor i64) (.var s1) (.imm 7)) fun (s2, ()) =>
           .let_ (op2 (.add i64) (.var s2) (.imm 9)) fun (s3, ()) =>
           .ret (.var s3, ()))) .nil)
    (fun (J, ()) =>
      .let_ (op2 (.eq i64) (.var c) (.imm 0)) fun (c0, ()) =>
      .jnz (.var c0) (.jump J (.imm 0, .var x, ()))
        (.let_ (op2 (.eq i64) (.var c) (.imm 1)) fun (c1, ()) =>
         .jnz (.var c1) (.jump J (.imm 1, .var x, ()))
           (.jump J (.var y, .var x, ()))))

theorem mixedBitsConstJoin_wf : mixedBitsConstJoin.Wf := by t_wf_reify
theorem mixedBitsConstJoin_td_wf : (Func.tailDup mixedBitsConstJoin).Wf :=
  Func.tailDup_wf mixedBitsConstJoin_wf

#guard Func.checkTFlat (Func.tailDup mixedBitsConstJoin) == true
#guard countTFlatBlocks (reifyFunc (Func.tailDup mixedBitsConstJoin)) == 3

/-- Negative guard (`plain_isqrt` pattern): self-recursive loop whose entry passes `.imm 0` but
whose self-recursive back-edge passes a dynamic `.var flag'`, so `selfImm == 0` with
`keepOrig = true` must NOT clone the loop block. -/
def entryOnlyLoopSpecGuard : Func [i64] [i64] := fun _ _ (n, ()) =>
  .group (sig := [[.bool, i64, i64]])
    (fun (hdr, ()) =>
      .cons (fun (flag, i, acc, ()) =>
        .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (nz, ()) =>
        .jnz (.var nz)
          (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
           .let_ (op3 (.select i64) (.var flag) (.imm 10) (.imm 3)) fun (step, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var step)) fun (acc', ()) =>
           .let_ (op2 (.eq i64) (.var acc') (.imm 42)) fun (nextFlag, ()) =>
           .jump hdr (.var nextFlag, .var i', .var acc', ()))
          (.ret (.var acc, ()))) .nil)
    (fun (hdr, ()) => .jump hdr (.imm true, .var n, .imm 0, ()))

theorem entryOnlyLoopSpecGuard_keep :
    reifyFunc (Func.tailDup entryOnlyLoopSpecGuard) = reifyFunc entryOnlyLoopSpecGuard := by
  t_kernel_rfl

/-- Adversarial invalid `SpecPlan` claiming `keepOrig = false` with only `[false]` when caller
jumps with `true`. -/
def badSpecPlan : SpecPlan :=
  .group [.spec 0 .bool [false] false]
    (.cons (.node1 .leaf) .nil)
    .leaf

def oneBlockForBadSpec : Func [.bool, i64] [i64] := fun _ _ (c, x, ()) =>
  .group (sig := [[.bool, i64]])
    (fun _ =>
      .cons (fun (b, v, ()) => .jnz (.var b) (.ret (.var v, ())) (.ret (.imm 0, ()))) .nil)
    (fun (J, ()) => .jump J (.var c, .var x, ()))

theorem badSpecPlan_rejected :
    Func.constSpecWithPlan badSpecPlan oneBlockForBadSpec = oneBlockForBadSpec := by
  t_kernel_rfl

/-! ## 5c. Multi-Arm `selectConst` (`cneg`/`csel`) Compare-Join Threading (`ar_mcmp` Pattern) -/

mutual
/-- Count 32-bit `.select i32` (`cneg`) instructions across a `TFlat` AST. -/
meta def countTFlatSelects32 {rs : List Ty} : TFlat rs → Nat
  | .let_ ⟨.select (.bits 32), _⟩ k => 1 + countTFlatSelects32 k
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countTFlatSelects32 k
  | .jnz _ t e => countTFlatSelects32 t + countTFlatSelects32 e
  | .group bs k => countTFlatSelects32B bs + countTFlatSelects32 k
  | _ => 0

meta def countTFlatSelects32B {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countTFlatSelects32 b + countTFlatSelects32B bs
end

/-- Multi-predecessor `ar_mcmp(...) == 0` compare join: 2 equal-path jumps pass `.imm 0#32` and 3
mismatch-path jumps pass `select (a <u b) (-1#32) 1#32`. `Func.tailDup` specializes the shared
`0#32` clone once and duplicates `J` into the 3 `selectConst` arms so post-`tailDup` `fold` + `dceP`
eliminates all three `cneg` (`select (-1) 1`) operations and `ult` compares. -/
def mcmpCnegEqJoin : Func [i32, i32, i32, i32, i64] [i64] :=
  fun _ _ (a0, b0, a1, b1, acc, ()) =>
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
        .let_ (op2 (.ne i32) (.var a0) (.var b0)) fun (ne0, ()) =>
        .jnz (.var ne0)
          (.let_ (op2 (.ult i32) (.var a0) (.var b0)) fun (lt0, ()) =>
           .let_ (op3 (.select i32) (.var lt0) (.imm (-1#32)) (.imm 1#32)) fun (s0, ()) =>
           .jump J (.var s0, ()))
          (.let_ (op2 (.eq i32) (.var a0) (.imm 0)) fun (z0, ()) =>
           .jnz (.var z0)
             (.jump J (.imm 0#32, ()))
             (.let_ (op2 (.ne i32) (.var a1) (.var b1)) fun (ne1, ()) =>
              .jnz (.var ne1)
                (.let_ (op2 (.ult i32) (.var a1) (.var b1)) fun (lt1, ()) =>
                 .let_ (op3 (.select i32) (.var lt1) (.imm (-1#32)) (.imm 1#32)) fun (s1, ()) =>
                 .jump J (.var s1, ()))
                (.let_ (op2 (.eq i32) (.var a1) (.imm 0)) fun (z1, ()) =>
                 .jnz (.var z1)
                   (.jump J (.imm 0#32, ()))
                   (.let_ (op2 (.ult i32) (.var b0) (.var b1)) fun (lt2, ()) =>
                    .let_ (op3 (.select i32) (.var lt2) (.imm (-1#32)) (.imm 1#32)) fun (s2, ()) =>
                    .jump J (.var s2, ()))))))

theorem mcmpCnegEqJoin_wf : mcmpCnegEqJoin.Wf := by t_wf_reify
theorem mcmpCnegEqJoin_td_wf : (Func.tailDup mcmpCnegEqJoin).Wf :=
  Func.tailDup_wf mcmpCnegEqJoin_wf

#guard Func.checkTFlat (Func.tailDup mcmpCnegEqJoin) == true
#guard countTFlatSelects32 (reifyFunc mcmpCnegEqJoin) == 3
#guard countTFlatSelects32
  (reifyFunc (Func.dceP (Func.fold (Func.tailDup mcmpCnegEqJoin)))) == 0
#guard countTFlatSelects32
  (reifyFunc (Func.dceP (Func.fold
    (Func.tailDup mcmpCnegEqJoin { allowSelCmpJoin := false })))) == 3

/-- Multi-predecessor `ar_mcmp(...) < 0` `csel` binary-search latch: 2 equal-path jumps pass
`.imm 0#32` and 2 mismatch-path jumps pass `select (a <u b) (-1#32) 1#32`, feeding two 64-bit
`.select`s inside `J(r)` without a head `.jnz` on `r <s 0`. -/
def mcmpCnegCselJoin : Func [i32, i32, i64, i64] [i64] :=
  fun _ _ (a, b, lo, hi, ()) =>
    .group (sig := [[i32]])
      (fun _ =>
        .cons (fun (r, ()) =>
          .let_ (op2 (.slt i32) (.var r) (.imm 0)) fun (isNeg, ()) =>
          .let_ (op2 (.add i64) (.var lo) (.imm 1)) fun (lo1, ()) =>
          .let_ (op3 (.select i64) (.var isNeg) (.var lo1) (.var lo)) fun (nlo, ()) =>
          .let_ (op3 (.select i64) (.var isNeg) (.var hi) (.var lo)) fun (nhi, ()) =>
          .let_ (op2 (.add i64) (.var nlo) (.var nhi)) fun (sum, ()) =>
          .ret (.var sum, ())) .nil)
      (fun (J, ()) =>
        .let_ (op2 (.ne i32) (.var a) (.var b)) fun (ne0, ()) =>
        .jnz (.var ne0)
          (.let_ (op2 (.ult i32) (.var a) (.var b)) fun (lt0, ()) =>
           .let_ (op3 (.select i32) (.var lt0) (.imm (-1#32)) (.imm 1#32)) fun (s0, ()) =>
           .jump J (.var s0, ()))
          (.let_ (op2 (.eq i32) (.var a) (.imm 0)) fun (z0, ()) =>
           .jnz (.var z0)
             (.jump J (.imm 0#32, ()))
             (.let_ (op2 (.eq i32) (.var b) (.imm 0)) fun (z1, ()) =>
              .jnz (.var z1)
                (.jump J (.imm 0#32, ()))
                (.let_ (op2 (.ult i32) (.var b) (.var a)) fun (lt1, ()) =>
                 .let_ (op3 (.select i32) (.var lt1) (.imm (-1#32)) (.imm 1#32)) fun (s1, ()) =>
                 .jump J (.var s1, ())))))

theorem mcmpCnegCselJoin_wf : mcmpCnegCselJoin.Wf := by t_wf_reify
theorem mcmpCnegCselJoin_td_wf : (Func.tailDup mcmpCnegCselJoin).Wf :=
  Func.tailDup_wf mcmpCnegCselJoin_wf

#guard Func.checkTFlat (Func.tailDup mcmpCnegCselJoin) == true
#guard countTFlatSelects32 (reifyFunc mcmpCnegCselJoin) == 2
#guard countTFlatSelects32
  (reifyFunc (Func.dceP (Func.fold (Func.tailDup mcmpCnegCselJoin)))) == 0
#guard countTFlatSelects32
  (reifyFunc (Func.dceP (Func.fold
    (Func.tailDup mcmpCnegCselJoin { allowSelCmpJoin := false })))) == 2
#guard countTFlatBlocks
  (reifyFunc (Func.dceP (Func.fold (Func.tailDup mcmpCnegCselJoin)))) == 0
#guard countTFlatBlocks
  (reifyFunc (Func.dceP (Func.fold
    (Func.tailDup mcmpCnegCselJoin { allowSelCmpJoin := false })))) ≥ 1

/-! ## 6. Axiom Audit (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#assert_std3 LeanQbe.T.Func.tailDupWithPlan_wf
#assert_std3 LeanQbe.T.Func.tailDupWithPlan_spec
#assert_std3 LeanQbe.T.Func.tailDupWithPlan_callsOk
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.Func.tailDupOnce_wf, ``LeanQbe.T.Func.tailDupOnce_spec,
  ``LeanQbe.T.Func.tailDupOnce_callsOk, ``LeanQbe.T.Func.constSpecWithPlan_wf,
  ``LeanQbe.T.Func.constSpecWithPlan_spec, ``LeanQbe.T.Func.constSpecWithPlan_callsOk,
  ``LeanQbe.T.Func.constSpecOnce_wf, ``LeanQbe.T.Func.constSpecOnce_spec,
  ``LeanQbe.T.Func.constSpecOnce_callsOk, ``LeanQbe.T.Func.constSpecLoop_wf,
  ``LeanQbe.T.Func.constSpecLoop_spec, ``LeanQbe.T.Func.constSpecLoop_callsOk,
  ``LeanQbe.T.Func.tailDup_wf, ``LeanQbe.T.Func.tailDup_spec, ``LeanQbe.T.tailDup_wp,
  ``LeanQbe.T.Func.tailDup_callsOk, ``LeanQbe.T.Fn.tailDup_wf, ``LeanQbe.T.Fn.tailDup_spec,
  ``LeanQbe.T.Fn.tailDup_callsOk, ``LeanQbeTest.T.TailDupTest.retJoinTrampoline_td_wp,
  ``LeanQbeTest.T.TailDupTest.loopLatchTrampoline_td_wp,
  ``LeanQbeTest.T.TailDupTest.ttsimJoinLoop_td_wp,
  ``LeanQbeTest.T.TailDupTest.retJoinTrampoline_td_callsOk,
  ``LeanQbeTest.T.TailDupTest.bitsConstJoin_td_callsOk,
  ``LeanQbeTest.T.TailDupTest.mcmpCnegEqJoin_td_wf,
  ``LeanQbeTest.T.TailDupTest.mcmpCnegCselJoin_td_wf]

end LeanQbeTest.T.TailDupTest
