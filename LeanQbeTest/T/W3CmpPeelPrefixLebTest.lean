module

import LeanQbe.T.ZeroPeel
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.OptFlatValue
import LeanQbe.T.OptFlatSimplifyGroup
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.ZeroPeel
meta import LeanQbe.T.OptFlatValue
meta import LeanQbe.T.OptFlatSimplifyGroup

/-!
# Wave-3 Compiler Proto C Part 1 (`W3-CMP-PEEL-PREFIX-LEB`) Tests

Covers:
1. **`tryPeelSwitchPrefix` (switch-prefix head peeling + shared exit join + tail IV spec):**
   - `evalCmpIvGe` static evaluation across `eq`/`ne`/`ult`/`ule`/`ugt`/`uge` (both operand orders);
   - `u32` (`cec_sim_chunk`-shape) and `u64` counted loops with `≥ 2` constant-IV comparisons
     peel iterations `0..K-1` into straight-line code with a shared exit join block and specialize
     all tail-loop comparisons (`i ≥ K`) to constants, eliminating every switch branch from the
     tail loop after `copyFlat + foldFlat + simplifyGroupFastFlat`;
   - negative gates: single-hit (`hits = 1`) loops (Kissat-style), inclusive-bound (`ule`,
     `isLt = false`) loops, and `{ peelBudget := 0 }` do not fire.
2. **`unrollBoundedStep` (1–4B LEB128 bounded-step full unrolling + `doneCont` outlining):**
   - `readLeb128`-shape 3-param loop `(p, acc, sh)` with `init = 0`, `step = 7`, `sh1 < 28`
     (`trip = 4`) and large `doneCont` (2 free `i64` locals `p1, acc2`) outlines `doneCont` into
     a single shared `[i64, i64]` join block and 4×-unrolls the skeleton; post-`foldFlat` +
     `simplifyGroupFastFlat` leaves `0` loops (`28 < 28 → false` folds away the residual loop);
   - small `doneCont` (`zpSize < 10`) unrolls directly without outlining (`outlineSpine = none`),
     also leaving `0` loops post-cleanup;
   - negative gates: `trip > boundedStepMax` (`sh1 < 35`, `trip = 5`) and `{ peelBudget := 0 }`
     do not fire.
3. **Proof soundness & axiom audit (`<= std3`, `0` sorry, `0` unsafe).**
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W3CmpPeelPrefixLebTest

open LeanQbe.T

/-! ## Helpers -/

private def simplifyPostZp {as rs : List Ty} (f : Func as rs) : TFlat rs :=
  let tf := reifyFunc (Func.zeroPeel f)
  let tf1 := OptFlatValue.foldFlat as (OptFlatValue.copyFlat as tf)
  OptFlatSimplifyGroup.simplifyGroupPlanFlat as
    (OptFlatValue.foldFlat as (OptFlatValue.copyFlat as tf1))

private def countGroupsTF {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countGroupsTF k
  | .jnz _ t e => countGroupsTF t + countGroupsTF e
  | .group bs k => 1 + countGroupsBs bs + countGroupsTF k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countGroupsTF k
  | .stackalloc _ _ _ body k => countGroupsTF body + countGroupsTF k
where
  countGroupsBs {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
    | _, .nil => 0
    | _, .cons b bs => countGroupsTF b + countGroupsBs bs

private def innerTailJnz {rs : List Ty} : TFlat rs → Nat
  | .group (sig := [_]) (.cons b .nil) k =>
    if ZeroPeel.zpJumps 0 b > 0 then ZeroPeel.zpJnz b else innerTailJnz k
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => innerTailJnz k
  | .jnz _ t e => max (innerTailJnz t) (innerTailJnz e)
  | .group _ k => innerTailJnz k
  | _ => 0

/-! ## 1. `evalCmpIvGe` Unit Guards -/

#guard ZeroPeel.evalCmpIvGe .eq 6 5 true == some false
#guard ZeroPeel.evalCmpIvGe .eq 6 6 true == none
#guard ZeroPeel.evalCmpIvGe .ne 6 5 false == some true
#guard ZeroPeel.evalCmpIvGe .ult 6 6 true == some false
#guard ZeroPeel.evalCmpIvGe .ult 6 7 true == none
#guard ZeroPeel.evalCmpIvGe .ule 6 5 true == some false
#guard ZeroPeel.evalCmpIvGe .ule 6 6 true == none
#guard ZeroPeel.evalCmpIvGe .ugt 6 5 true == some true
#guard ZeroPeel.evalCmpIvGe .uge 6 6 true == some true
#guard ZeroPeel.evalCmpIvGe .ult 6 5 false == some true
#guard ZeroPeel.evalCmpIvGe .ule 6 6 false == some true
#guard ZeroPeel.evalCmpIvGe .ugt 6 6 false == some false
#guard ZeroPeel.evalCmpIvGe .uge 6 5 false == some false

/-! ## 2. `tryPeelSwitchPrefix`: `u32` (`cec_sim_chunk`-shape) & `u64` -/

/-- `u32` counted loop (`j = 0; j < n; j++`) with 4 constant-IV dispatch branches (`j == 0..3`)
plus a default arm and a shared non-trivial exit block (models `cec_sim_chunk`). -/
def switchPrefixLoop32 : Func [i64, i32, i64] [i64] := fun _ _ (dst, n, seed, ()) =>
  loop1 (ts := [i32])
    (fun loop (j, ()) =>
      .let_ (op2 (.ult i32) (.var j) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var j)) fun (j64, ()) =>
         .let_ (op2 (.shl i64) (.var j64) (.imm 3#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .let_ (op2 (.add i32) (.var j) (.imm 1#32)) fun (j1, ()) =>
         .group (sig := [[i64]])
           (fun _ => .cons (fun (val, ()) =>
             .store (t := i64) (.var val) (.var pd) (.jump loop (.var j1, ()))) .nil)
           (fun (join, ()) =>
             .let_ (op2 (.eq i32) (.var j) (.imm 0#32)) fun (c0, ()) =>
             .jnz (.var c0)
               (.jump join (.imm 0x5555555555555555#64, ()))
               (.let_ (op2 (.eq i32) (.var j) (.imm 1#32)) fun (c1, ()) =>
                .jnz (.var c1)
                  (.jump join (.imm 0x3333333333333333#64, ()))
                  (.let_ (op2 (.eq i32) (.var j) (.imm 2#32)) fun (c2, ()) =>
                   .jnz (.var c2)
                     (.jump join (.imm 0x0f0f0f0f0f0f0f0f#64, ()))
                     (.let_ (op2 (.eq i32) (.var j) (.imm 3#32)) fun (c3, ()) =>
                      .jnz (.var c3)
                        (.jump join (.imm 0x00ff00ff00ff00ff#64, ()))
                        (.let_ (op2 (.xor i64) (.var seed) (.var j64)) fun (dv, ()) =>
                         .jump join (.var dv, ())))))))
        (.let_ (op1 (.zext 32 64) (.var j)) fun (je, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var je)) fun (res, ()) =>
         .ret (.var res, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- `u64` counted loop (`j = 0; j < n; j++`) with 3 constant-IV checks (`j == 0`, `j == 1`,
`j < 3`) and a default arm. -/
def switchPrefixLoop64 : Func [i64, i64] [i64] := fun _ _ (dst, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (j, ()) =>
      .let_ (op2 (.ult i64) (.var j) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var j) (.imm 3#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .let_ (op2 (.add i64) (.var j) (.imm 1#64)) fun (j1, ()) =>
         .group (sig := [[i64]])
           (fun _ => .cons (fun (val, ()) =>
             .store (t := i64) (.var val) (.var pd) (.jump loop (.var j1, ()))) .nil)
           (fun (join, ()) =>
             .let_ (op2 (.eq i64) (.var j) (.imm 0#64)) fun (c0, ()) =>
             .jnz (.var c0)
               (.jump join (.imm 11#64, ()))
               (.let_ (op2 (.eq i64) (.var j) (.imm 1#64)) fun (c1, ()) =>
                .jnz (.var c1)
                  (.jump join (.imm 22#64, ()))
                  (.let_ (op2 (.ult i64) (.var j) (.imm 3#64)) fun (c2, ()) =>
                   .jnz (.var c2)
                     (.jump join (.imm 33#64, ()))
                     (.jump join (.var j, ()))))))
        (.ret (.var j, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

/-- Negative test: single-hit (`hits = 1`, `j == 0` only, Kissat shape) must NOT peel prefix. -/
def singleHitSwitchLoop32 : Func [i64, i32] [i64] := fun _ _ (dst, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (j, ()) =>
      .let_ (op2 (.ult i32) (.var j) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var j)) fun (j64, ()) =>
         .let_ (op2 (.shl i64) (.var j64) (.imm 3#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .let_ (op2 (.add i32) (.var j) (.imm 1#32)) fun (j1, ()) =>
         .let_ (op2 (.eq i32) (.var j) (.imm 0#32)) fun (c0, ()) =>
         .jnz (.var c0)
           (.store (t := i64) (.imm 1#64) (.var pd) (.jump loop (.var j1, ())))
           (.store (t := i64) (.var j64) (.var pd) (.jump loop (.var j1, ()))))
        (.ret (.var dst, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- Negative test: inclusive bound (`ule`, `isLt = false`) must NOT peel prefix. -/
def inclusiveSwitchLoop32 : Func [i64, i32] [i64] := fun _ _ (dst, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (j, ()) =>
      .let_ (op2 (.ule i32) (.var j) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var j)) fun (j64, ()) =>
         .let_ (op2 (.shl i64) (.var j64) (.imm 3#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .let_ (op2 (.add i32) (.var j) (.imm 1#32)) fun (j1, ()) =>
         .let_ (op2 (.eq i32) (.var j) (.imm 0#32)) fun (c0, ()) =>
         .jnz (.var c0)
           (.store (t := i64) (.imm 1#64) (.var pd) (.jump loop (.var j1, ())))
           (.let_ (op2 (.eq i32) (.var j) (.imm 1#32)) fun (c1, ()) =>
            .jnz (.var c1)
              (.store (t := i64) (.imm 2#64) (.var pd) (.jump loop (.var j1, ())))
              (.store (t := i64) (.var j64) (.var pd) (.jump loop (.var j1, ())))))
        (.ret (.var dst, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem switchPrefixLoop32_wf : switchPrefixLoop32.Wf := by t_wf_reify
theorem switchPrefixLoop64_wf : switchPrefixLoop64.Wf := by t_wf_reify
theorem singleHitSwitchLoop32_wf : singleHitSwitchLoop32.Wf := by t_wf_reify
theorem inclusiveSwitchLoop32_wf : inclusiveSwitchLoop32.Wf := by t_wf_reify

theorem switchPrefixLoop32_zp_wf : (Func.zeroPeel switchPrefixLoop32).Wf :=
  Func.zeroPeel_wf switchPrefixLoop32_wf
theorem switchPrefixLoop64_zp_wf : (Func.zeroPeel switchPrefixLoop64).Wf :=
  Func.zeroPeel_wf switchPrefixLoop64_wf

theorem switchPrefixLoop32_zp_spec (Γ : Env) (Q : Post [i64]) (X : XPost)
    (xs : Tup Val [i64, i32, i64]) (m : Mem 64)
    (h : Func.spec Γ switchPrefixLoop32 xs m Q X) :
    Func.spec Γ (Func.zeroPeel switchPrefixLoop32) xs m Q X :=
  Func.zeroPeel_spec switchPrefixLoop32_wf {} h

theorem switchPrefixLoop64_zp_spec (Γ : Env) (Q : Post [i64]) (X : XPost)
    (xs : Tup Val [i64, i64]) (m : Mem 64)
    (h : Func.spec Γ switchPrefixLoop64 xs m Q X) :
    Func.spec Γ (Func.zeroPeel switchPrefixLoop64) xs m Q X :=
  Func.zeroPeel_spec switchPrefixLoop64_wf {} h

-- `tryPeelSwitchPrefix` fires on `switchPrefixLoop32` (K = 4) and `switchPrefixLoop64` (K = 3).
#guard
  match reifyFunc switchPrefixLoop32 with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    (ZeroPeel.tryPeelSwitchPrefix {} #[] ts0 body k).isSome
  | _ => false

#guard
  match reifyFunc switchPrefixLoop64 with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    (ZeroPeel.tryPeelSwitchPrefix {} #[] ts0 body k).isSome
  | _ => false

-- Negative gates: `hits = 1` and `isLt = false` do NOT trigger `tryPeelSwitchPrefix`.
#guard
  match reifyFunc singleHitSwitchLoop32 with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    (ZeroPeel.tryPeelSwitchPrefix {} #[] ts0 body k).isNone
  | _ => false

#guard
  match reifyFunc inclusiveSwitchLoop32 with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    (ZeroPeel.tryPeelSwitchPrefix {} #[] ts0 body k).isNone
  | _ => false

-- `{ peelBudget := 0 }` leaves `switchPrefixLoop32` completely unchanged.
theorem switchPrefixLoop32_budget0 :
    Func.zeroPeelWith { peelBudget := 0 } switchPrefixLoop32 = switchPrefixLoop32 := by
  t_kernel_rfl

-- Post-`zeroPeel` + `foldFlat` + `simplifyGroupFastFlat`:
-- tail loop in both `u32` and `u64` has ZERO switch branches (`innerTailJnz == 1`, loop guard only)
-- and `checkTFlat` passes cleanly.
#guard Func.checkTFlat (Func.zeroPeel switchPrefixLoop32)
#guard Func.checkTFlat (Func.zeroPeel switchPrefixLoop64)
#guard ZeroPeel.zpLoops (simplifyPostZp switchPrefixLoop32) == 1
#guard innerTailJnz (simplifyPostZp switchPrefixLoop32) == 1
#guard ZeroPeel.zpLoops (simplifyPostZp switchPrefixLoop64) == 1
#guard innerTailJnz (simplifyPostZp switchPrefixLoop64) == 1

/-! ## 3. `unrollBoundedStep`: 1–4B LEB128 Fast Path (`readLeb128` shape) -/

/-- LRAT-style 1–4B LEB128 decoder loop `(p, acc, sh)` with a non-trivial continuation `doneCont`
(`zpSize ≥ 10`, referencing only `p1` and `acc2`) that gets outlined into a shared `[i64, i64]`
join block and 4×-unrolled. -/
def leb128LoopOutlined : Func [i64, i64, i64] [i64] := fun _ _ (p0, pend, outPtr, ()) =>
  loop1 (ts := [i64, i64, i64])
    (fun loop (p, acc, sh, ()) =>
      .let_ (op2 (.ult i64) (.var p) (.var pend)) fun (inBnd, ()) =>
      .jnz (.var inBnd)
        (.load i8 (.var p) fun b8 =>
         .let_ (op1 (.zext 8 64) (.var b8)) fun (b, ()) =>
         .let_ (op2 (.add i64) (.var p) (.imm 1#64)) fun (p1, ()) =>
         .let_ (op2 (.and i64) (.var b) (.imm 127#64)) fun (lo, ()) =>
         .let_ (op2 (.shl i64) (.var lo) (.var sh)) fun (part, ()) =>
         .let_ (op2 (.or i64) (.var acc) (.var part)) fun (acc2, ()) =>
         .let_ (op2 (.and i64) (.var b) (.imm 128#64)) fun (hi, ()) =>
         .let_ (op2 (.ne i64) (.var hi) (.imm 0#64)) fun (more, ()) =>
         .jnz (.var more)
           (.let_ (op2 (.add i64) (.var sh) (.imm 7#64)) fun (sh1, ()) =>
            .let_ (op2 (.ult i64) (.var sh1) (.imm 28#64)) fun (ok, ()) =>
            .jnz (.var ok)
              (.jump loop (.var p1, .var acc2, .var sh1, ()))
              (.ret (.imm 0xffffffffffffffff#64, ())))
           -- Non-trivial `doneCont` (`zpSize >= 10`) using 2 locals `(p1, acc2)` + `outPtr`:
           (.let_ (op2 (.lshr i64) (.var acc2) (.imm 1#64)) fun (lit, ()) =>
            .let_ (op2 (.and i64) (.var acc2) (.imm 1#64)) fun (sign, ()) =>
            .let_ (op2 (.add i64) (.var lit) (.var sign)) fun (v1, ()) =>
            .let_ (op2 (.xor i64) (.var v1) (.var p1)) fun (v2, ()) =>
            .let_ (op2 (.add i64) (.var v2) (.imm 17#64)) fun (v3, ()) =>
            .let_ (op2 (.xor i64) (.var v3) (.imm 0x55#64)) fun (v4, ()) =>
            .let_ (op2 (.add i64) (.var v4) (.var lit)) fun (v5, ()) =>
            .let_ (op2 (.xor i64) (.var v5) (.var p1)) fun (v6, ()) =>
            .store (t := i64) (.var p1) (.var outPtr)
              (.let_ (op2 (.add i64) (.var outPtr) (.imm 8#64)) fun (out2, ()) =>
               .store (t := i64) (.var v6) (.var out2)
                 (.ret (.var v6, ())))))
        (.ret (.imm 0#64, ())))
    (fun loop => .jump loop (.var p0, .imm 0#64, .imm 0#64, ()))

/-- Small-exit 1–4B LEB128 loop (`doneCont` has `zpSize < 10`): unrolls 4× directly without
outlining a join block. -/
def leb128LoopSmallExit : Func [i64, i64] [i64] := fun _ _ (p0, pend, ()) =>
  loop1 (ts := [i64, i64, i64])
    (fun loop (p, acc, sh, ()) =>
      .let_ (op2 (.ult i64) (.var p) (.var pend)) fun (inBnd, ()) =>
      .jnz (.var inBnd)
        (.load i8 (.var p) fun b8 =>
         .let_ (op1 (.zext 8 64) (.var b8)) fun (b, ()) =>
         .let_ (op2 (.add i64) (.var p) (.imm 1#64)) fun (p1, ()) =>
         .let_ (op2 (.and i64) (.var b) (.imm 127#64)) fun (lo, ()) =>
         .let_ (op2 (.shl i64) (.var lo) (.var sh)) fun (part, ()) =>
         .let_ (op2 (.or i64) (.var acc) (.var part)) fun (acc2, ()) =>
         .let_ (op2 (.and i64) (.var b) (.imm 128#64)) fun (hi, ()) =>
         .let_ (op2 (.ne i64) (.var hi) (.imm 0#64)) fun (more, ()) =>
         .jnz (.var more)
           (.let_ (op2 (.add i64) (.var sh) (.imm 7#64)) fun (sh1, ()) =>
            .let_ (op2 (.ult i64) (.var sh1) (.imm 28#64)) fun (ok, ()) =>
            .jnz (.var ok)
              (.jump loop (.var p1, .var acc2, .var sh1, ()))
              (.ret (.imm 0xffffffffffffffff#64, ())))
           (.ret (.var acc2, ())))
        (.ret (.imm 0#64, ())))
    (fun loop => .jump loop (.var p0, .imm 0#64, .imm 0#64, ()))

/-- Negative test: `sh1 < 35` (`trip = 5 > boundedStepMax = 4`) must NOT trigger
`unrollBoundedStep`. -/
def leb128LoopTooWide : Func [i64, i64] [i64] := fun _ _ (p0, pend, ()) =>
  loop1 (ts := [i64, i64, i64])
    (fun loop (p, acc, sh, ()) =>
      .let_ (op2 (.ult i64) (.var p) (.var pend)) fun (inBnd, ()) =>
      .jnz (.var inBnd)
        (.load i8 (.var p) fun b8 =>
         .let_ (op1 (.zext 8 64) (.var b8)) fun (b, ()) =>
         .let_ (op2 (.add i64) (.var p) (.imm 1#64)) fun (p1, ()) =>
         .let_ (op2 (.and i64) (.var b) (.imm 127#64)) fun (lo, ()) =>
         .let_ (op2 (.shl i64) (.var lo) (.var sh)) fun (part, ()) =>
         .let_ (op2 (.or i64) (.var acc) (.var part)) fun (acc2, ()) =>
         .let_ (op2 (.and i64) (.var b) (.imm 128#64)) fun (hi, ()) =>
         .let_ (op2 (.ne i64) (.var hi) (.imm 0#64)) fun (more, ()) =>
         .jnz (.var more)
           (.let_ (op2 (.add i64) (.var sh) (.imm 7#64)) fun (sh1, ()) =>
            .let_ (op2 (.ult i64) (.var sh1) (.imm 35#64)) fun (ok, ()) =>
            .jnz (.var ok)
              (.jump loop (.var p1, .var acc2, .var sh1, ()))
              (.ret (.imm 0xffffffffffffffff#64, ())))
           (.ret (.var acc2, ())))
        (.ret (.imm 0#64, ())))
    (fun loop => .jump loop (.var p0, .imm 0#64, .imm 0#64, ()))

theorem leb128LoopOutlined_wf : leb128LoopOutlined.Wf := by t_wf_reify
theorem leb128LoopSmallExit_wf : leb128LoopSmallExit.Wf := by t_wf_reify
theorem leb128LoopTooWide_wf : leb128LoopTooWide.Wf := by t_wf_reify

theorem leb128LoopOutlined_zp_wf : (Func.zeroPeel leb128LoopOutlined).Wf :=
  Func.zeroPeel_wf leb128LoopOutlined_wf
theorem leb128LoopSmallExit_zp_wf : (Func.zeroPeel leb128LoopSmallExit).Wf :=
  Func.zeroPeel_wf leb128LoopSmallExit_wf

theorem leb128LoopOutlined_zp_spec (Γ : Env) (Q : Post [i64]) (X : XPost)
    (xs : Tup Val [i64, i64, i64]) (m : Mem 64)
    (h : Func.spec Γ leb128LoopOutlined xs m Q X) :
    Func.spec Γ (Func.zeroPeel leb128LoopOutlined) xs m Q X :=
  Func.zeroPeel_spec leb128LoopOutlined_wf {} h

theorem leb128LoopSmallExit_zp_spec (Γ : Env) (Q : Post [i64]) (X : XPost)
    (xs : Tup Val [i64, i64]) (m : Mem 64)
    (h : Func.spec Γ leb128LoopSmallExit xs m Q X) :
    Func.spec Γ (Func.zeroPeel leb128LoopSmallExit) xs m Q X :=
  Func.zeroPeel_spec leb128LoopSmallExit_wf {} h

-- `findBoundedStep` & `outlineSpine` & `unrollBoundedStep` exact behavioral checks:
#guard
  match reifyFunc leb128LoopOutlined with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    ZeroPeel.findBoundedStep ts0.length ts0.length #[] body == some (2, 7, 28, false) &&
    (ZeroPeel.outlineSpine (pushTypes ts0 []) body).isSome &&
    (ZeroPeel.unrollBoundedStep {} #[] ts0 body k).isSome
  | _ => false

#guard
  match reifyFunc leb128LoopSmallExit with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    ZeroPeel.findBoundedStep ts0.length ts0.length #[] body == some (2, 7, 28, false) &&
    (ZeroPeel.outlineSpine (pushTypes ts0 []) body).isNone &&
    (ZeroPeel.unrollBoundedStep {} #[] ts0 body k).isSome
  | _ => false

-- Negative gate: `trip = 5 > boundedStepMax = 4` returns `none`.
#guard
  match reifyFunc leb128LoopTooWide with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    ZeroPeel.findBoundedStep ts0.length ts0.length #[] body == some (2, 7, 35, false) &&
    (ZeroPeel.unrollBoundedStep {} #[] ts0 body k).isNone
  | _ => false

-- `{ peelBudget := 0 }` leaves `leb128LoopOutlined` unchanged.
theorem leb128LoopOutlined_budget0 :
    Func.zeroPeelWith { peelBudget := 0 } leb128LoopOutlined = leb128LoopOutlined := by
  t_kernel_rfl

-- Post-`zeroPeel` + `foldFlat` + `simplifyGroupFastFlat`:
-- `leb128LoopOutlined` eliminates the loop (`zpLoops == 0`) while keeping the single shared
-- outlined exit join block (`countGroupsTF == 1`); `leb128LoopSmallExit` eliminates all groups
-- and loops (`zpLoops == 0`, `countGroupsTF == 0`).
#guard Func.checkTFlat (Func.zeroPeel leb128LoopOutlined)
#guard Func.checkTFlat (Func.zeroPeel leb128LoopSmallExit)
#guard ZeroPeel.zpLoops (simplifyPostZp leb128LoopOutlined) == 0
#guard countGroupsTF (simplifyPostZp leb128LoopOutlined) == 1
#guard ZeroPeel.zpLoops (simplifyPostZp leb128LoopSmallExit) == 0
#guard countGroupsTF (simplifyPostZp leb128LoopSmallExit) == 0

/-! ## 4. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.TFlat.wfCheck_zeroPeelWith
#assert_std3 LeanQbe.T.Func.zeroPeelWith_wf
#assert_std3 LeanQbe.T.Func.zeroPeelWith_spec
#assert_std3 LeanQbe.T.Func.zeroPeelWith_callsOk
#assert_std3 LeanQbe.T.Module.zeroPeel_ok
#assert_std3 switchPrefixLoop32_zp_wf
#assert_std3 switchPrefixLoop64_zp_wf
#assert_std3 switchPrefixLoop32_zp_spec
#assert_std3 switchPrefixLoop64_zp_spec
#assert_std3 leb128LoopOutlined_zp_wf
#assert_std3 leb128LoopSmallExit_zp_wf
#assert_std3 leb128LoopOutlined_zp_spec
#assert_std3 leb128LoopSmallExit_zp_spec

end LeanQbeTest.T.W3CmpPeelPrefixLebTest
