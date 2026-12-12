/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Opt
import LeanQbe.T.OptLemmas
import LeanQbe.T.TailDup
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.ZeroPeel
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.ZeroPeelLemmas4
import LeanQbe.T.OptFlatBranch
import LeanQbe.T.OptFlatBranchLemmas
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
meta import LeanQbe.T.TailDup
meta import LeanQbe.T.ZeroPeel
meta import LeanQbe.T.MainFlat

/-!
# Tests for `MID-2` (`TailDup` Counted-Latch `maxLatchInstrs := 2` & `ZeroPeel` Pure `2×` Unroll)

1. Verifies `ZeroPeel.unrollCountedSingle` / `Func.zeroPeel` `2×`-unrolls a pure read-only
   single-block counted inner loop (`!hasStore`, `zpSize (stripJnzTrue body) ≤ 16`, `1 → 3`
   total loads: `1` residual + `2×` unrolled loop), rather than `4×` (`hasStore` companion gets
   `5` total loads), while an otherwise identical `sz > 16` pure counted loop that still matches
   `ZeroPeel.matchCountedBody` is rejected (`unrollCountedSingle = none`).
2. Verifies `TailDupConfig.maxLatchInstrs = 2` duplicates a `2`-op (`i + 1; cmp i n; jnz`)
   counted-loop back-edge latch by default, while `{ maxLatchInstrs := 1 }` keeps it intact.
3. Verifies `Func.zeroPeel_wf`/`_spec`/`_callsOk`, `Func.tailDup_wf`/`_spec`/`_callsOk`,
   `midStageFlat_toFn` parity, and `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.MidUnrollDupTest

open LeanQbe.T

/-! ## Helpers -/

mutual
def countBlocks {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countBlocks k
  | .jnz _ t e => countBlocks t + countBlocks e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countBlocksB bs + countBlocks k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countBlocks k
  | .stackalloc _ _ _ body k => countBlocks body + countBlocks k

def countBlocksB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => 1 + countBlocks b + countBlocksB bs
end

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

def xorMix {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | 0, x, k => k x
  | n + 1, x, k =>
    .let_ (op2 (.xor i64) (.var x) (.imm 1#64)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.imm 3#64)) fun (t2, ()) =>
    xorMix n t2 k

def xorMixVal : Nat → BitVec 64 → BitVec 64
  | 0, x => x
  | n + 1, x => xorMixVal n ((x ^^^ 1#64) + 3#64)

theorem xorMix_wp {Γ : Env} {rs : List Ty} (n : Nat) (x : BitVec 64)
    (m : Mem 64) {Q : Post rs} {X : XPost}
    {k : Val i64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (xorMixVal n x)) m) :
    wp Γ Q X (xorMix n x k) m := by
  induction n generalizing x with
  | zero => exact hk
  | succ n ih =>
    dsimp only [xorMix, xorMixVal, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
      lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, cast_eq]
    exact ih ((x ^^^ 1#64) + 3#64) hk

/-! ## 1. Pure Read-Only Counted Inner Loop (`ZeroPeel.unrollPureMaxSize = 16`, `2×`) -/

/-- Pure read-only single-block counted loop (`i < n`, single induction var `i : i64`,
`!hasStore`, `zpSize step ≤ 16`): `Func.zeroPeel` unrolls `2×` (`1 → 3` loads: `1` residual +
`2` in the `2×`-unrolled loop). -/
def pureReadOnlyScanFn : Func [i64, i64] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.load (t := i64) (.var ptr) fun v =>
         .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun (v1, ()) =>
         .let_ (op2 (.xor i64) (.var v1) (.var v)) fun (_, ()) =>
         .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
         .jump loop (.var i', ()))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

/-- Store-containing companion (`sz ≤ 36`): `Func.zeroPeel` unrolls `4×` (`1 → 5` loads). -/
def storeScanFn : Func [i64, i64, i64] [i64] := fun _ _ (ptr, out, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.load (t := i64) (.var ptr) fun v =>
         .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun (v1, ()) =>
         .store (t := i64) (.var v1) (.var out)
           (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

/-- Equivalent pure read-only single-block counted loop with `zpSize step > 16` (`8` `xorMix`
stages = `16` extra pure ops): still satisfies `matchCountedBody`, but rejected by
`unrollCountedSingle` because `sz > unrollPureMaxSize`. -/
def largePureReadOnlyScanFn : Func [i64, i64] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.load (t := i64) (.var ptr) fun v =>
         xorMix 8 v fun _ =>
         .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
         .jump loop (.var i', ()))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

/-- Pure read-only `i32` single-block counted loop (`!hasStore`, `zpSize step ≤ 16`):
verifies `is32 = true` also triggers `2×` unrolling (`1 → 3` loads). -/
def pureReadOnlyScan32Fn : Func [i64, i32] [i32] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.load (t := i32) (.var ptr) fun v =>
         .let_ (op2 (.add i32) (.var v) (.imm 1#32)) fun (_, ()) =>
         .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
         .jump loop (.var i', ()))
        (.ret (.var i, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

#guard countLoads (reifyFunc pureReadOnlyScan32Fn) == 1
#guard countLoads (reifyFunc (Func.zeroPeel pureReadOnlyScan32Fn)) == 3
#guard match reifyFunc pureReadOnlyScan32Fn with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    let step := ZeroPeel.stripJnzTrue body
    !ZeroPeel.hasStore step && ZeroPeel.zpSize step ≤ 16 &&
      (ZeroPeel.matchCountedBody true #[] body).isSome &&
      (ZeroPeel.unrollCountedSingle 8 ts0 body k).isSome
  | _ => false

#guard ZeroPeel.unrollPureMaxSize == 16
#guard countLoads (reifyFunc pureReadOnlyScanFn) == 1
#guard countLoads (reifyFunc (Func.zeroPeel pureReadOnlyScanFn { unrollN := 0 })) == 2
#guard countLoads (reifyFunc (Func.zeroPeel pureReadOnlyScanFn)) == 3
#guard countLoads (reifyFunc (Func.zeroPeel storeScanFn)) == 5
#guard countLoads (reifyFunc (Func.zeroPeel largePureReadOnlyScanFn)) ==
  countLoads (reifyFunc (Func.zeroPeel largePureReadOnlyScanFn { unrollN := 0 }))
#guard match reifyFunc pureReadOnlyScanFn with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    let step := ZeroPeel.stripJnzTrue body
    !ZeroPeel.hasStore step && ZeroPeel.zpSize step ≤ 16 &&
      (ZeroPeel.matchCountedBody false #[] body).isSome &&
      (ZeroPeel.unrollCountedSingle 8 ts0 body k).isSome
  | _ => false
#guard match reifyFunc largePureReadOnlyScanFn with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    let step := ZeroPeel.stripJnzTrue body
    !ZeroPeel.hasStore step && ZeroPeel.zpSize step > 16 &&
      (ZeroPeel.matchCountedBody false #[] body).isSome &&
      (ZeroPeel.unrollCountedSingle 8 ts0 body k).isNone
  | _ => false
#guard countLoads (earlyOptFlat
  ⟨"pure_scan", [i64, i64], [i64], reifyFunc pureReadOnlyScanFn⟩).body ≥ 2

theorem pureReadOnlyScanFn_wf : pureReadOnlyScanFn.Wf := by t_wf_reify

theorem pureReadOnlyScanFn_zeroPeel_wf : (Func.zeroPeel pureReadOnlyScanFn).Wf :=
  Func.zeroPeel_wf pureReadOnlyScanFn_wf

theorem pureReadOnlyScanFn_zeroPeel_callsOk :
    ((Func.zeroPeel pureReadOnlyScanFn) (fun _ => Unit) (fun _ => Unit)
      (Tup.units _)).callsOk [] [] :=
  Func.zeroPeel_callsOk pureReadOnlyScanFn_wf (by
    dsimp only [pureReadOnlyScanFn, loop1, Expr.callsOk, Blocks.callsOk]
    repeat constructor)

theorem pureReadOnlyScanFn_zeroPeel_spec (Γ : Env) (ptr n : BitVec 64)
    (m : Mem 64) {Q : Post [i64]} {X : XPost}
    (hs : Func.spec Γ pureReadOnlyScanFn (ptr, n, ()) m Q X) :
    Func.spec Γ (Func.zeroPeel pureReadOnlyScanFn) (ptr, n, ()) m Q X :=
  Func.zeroPeel_spec pureReadOnlyScanFn_wf {} hs

theorem largePureReadOnlyScanFn_wf : largePureReadOnlyScanFn.Wf := by t_wf_reify

theorem pureReadOnlyScanFn_mid_eq :
    (midStageFlat LegalTarget.x64
      (TFlatFn.mk "pure_scan" [i64, i64] [i64] (reifyFunc pureReadOnlyScanFn))).toFn =
      Fn.midFromEarly LegalTarget.x64
        (TFlatFn.mk "pure_scan" [i64, i64] [i64] (reifyFunc pureReadOnlyScanFn)).toFn :=
  midStageFlat_toFn LegalTarget.x64
    (TFlatFn.mk "pure_scan" [i64, i64] [i64] (reifyFunc pureReadOnlyScanFn))
    (PassFlatKit.reifyFunc_wfCheck pureReadOnlyScanFn_wf)

/-! ## 2. Counted-Loop `2`-Op Latch Duplication (`TailDupConfig.maxLatchInstrs := 2`) -/

/-- Standard C counted-loop back-edge latch (`i' = i + 1; cmp i' < n; jnz`):
untouched under `maxLatchInstrs := 1`, duplicated by default `Func.tailDup` (`maxLatchInstrs := 2`).
-/
def countedTwoInsnLatchFn : Func [.bool, i64, i64] [i64] := fun _ _ (c, x, n, ()) =>
  .group (sig := [[i64, i64], [i64]])
    (fun (hdr, exitB, ()) =>
      .cons (fun (i, acc, ()) =>
        .group (sig := [[i64, i64]])
          (fun _ =>
            .cons (fun (li, lacc, ()) =>
              .let_ (op2 (.add i64) (.var li) (.imm 1#64)) fun (i', ()) =>
              .let_ (op2 (.ult i64) (.var i') (.var n)) fun (cond, ()) =>
              .jnz (.var cond)
                (.jump hdr (.var i', .var lacc, ()))
                (.jump exitB (.var lacc, ()))) .nil)
          (fun (latch, ()) =>
            .jnz (.var c)
              (.let_ (op2 (.add i64) (.var acc) (.imm 1#64)) fun (a1, ()) =>
                .jump latch (.var i, .var a1, ()))
              (.let_ (op2 (.add i64) (.var acc) (.imm 3#64)) fun (a2, ()) =>
                .jump latch (.var i, .var a2, ()))))
      (.cons (fun (r, ()) =>
        .let_ (op2 (.add i64) (.var r) (.imm 1#64)) fun (r1, ()) =>
        .let_ (op2 (.xor i64) (.var r1) (.imm 2#64)) fun (r2, ()) =>
        .let_ (op2 (.add i64) (.var r2) (.imm 3#64)) fun (r3, ()) =>
        .ret (.var r3, ())) .nil))
    (fun (hdr, _, ()) => .jump hdr (.imm 0#64, .var x, ()))

#guard ({} : TailDup.TailDupConfig).maxLatchInstrs == 2
#guard countBlocks (reifyFunc (Func.tailDup countedTwoInsnLatchFn { maxLatchInstrs := 1 })) ==
  countBlocks (reifyFunc countedTwoInsnLatchFn)
#guard countBlocks (reifyFunc (Func.tailDup countedTwoInsnLatchFn)) <
  countBlocks (reifyFunc countedTwoInsnLatchFn)
#guard Func.checkTFlat (Func.tailDup countedTwoInsnLatchFn) == true
#guard countBlocks (OptFlatBranch.tailDupFlat [.bool, i64, i64]
  (reifyFunc countedTwoInsnLatchFn) {}) <
  countBlocks (reifyFunc countedTwoInsnLatchFn)

theorem countedTwoInsnLatchFn_wf : countedTwoInsnLatchFn.Wf := by t_wf_reify

theorem countedTwoInsnLatchFn_tailDup_wf : (Func.tailDup countedTwoInsnLatchFn).Wf :=
  Func.tailDup_wf countedTwoInsnLatchFn_wf

theorem countedTwoInsnLatchFn_tailDup_callsOk :
    ((Func.tailDup countedTwoInsnLatchFn) TailDup.UnitV (fun _ => Unit)
      (Tup.units _)).callsOk [] [] :=
  Func.tailDup_callsOk countedTwoInsnLatchFn_wf {} (by
    dsimp only [countedTwoInsnLatchFn, Expr.callsOk, Blocks.callsOk]
    repeat constructor)

theorem countedTwoInsnLatchFn_tailDup_spec (Γ : Env) (c : Bool) (x n : BitVec 64)
    (m : Mem 64) {Q : Post [i64]} {X : XPost}
    (hs : Func.spec Γ countedTwoInsnLatchFn (c, x, n, ()) m Q X) :
    Func.spec Γ (Func.tailDup countedTwoInsnLatchFn) (c, x, n, ()) m Q X :=
  Func.tailDup_spec countedTwoInsnLatchFn_wf {} hs

#assert_std3 LeanQbe.T.ZeroPeel.unrollCountedSingle_wp
#assert_std3 LeanQbe.T.OptFlatBranch.tailDupFlat_eq
#assert_std3 LeanQbe.T.Func.zeroPeel_wf
#assert_std3 LeanQbe.T.Func.zeroPeel_spec
#assert_std3 LeanQbe.T.Func.tailDup_wf
#assert_std3 LeanQbe.T.Func.tailDup_spec
#assert_std3 pureReadOnlyScanFn_zeroPeel_spec
#assert_std3 pureReadOnlyScanFn_zeroPeel_callsOk
#assert_std3 pureReadOnlyScanFn_mid_eq
#assert_std3 countedTwoInsnLatchFn_tailDup_spec
#assert_std3 countedTwoInsnLatchFn_tailDup_callsOk

end LeanQbeTest.T.MidUnrollDupTest
