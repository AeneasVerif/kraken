module

import LeanQbe.T.ZeroPeel
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.ZeroPeelAffine
import LeanQbe.T.PrintAlignCommon
import LeanQbe.T.Amd64.PrintATTAlign
import Kraken.X64.PrintATT
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Rules
import LeanQbeTest.T.Common.StrUtil
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.ZeroPeel
meta import LeanQbe.T.ZeroPeelAffine
meta import LeanQbe.T.PrintAlignCommon
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import Kraken.X64.PrintATT
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Wave-3 Compiler Winners V2 (`ZeroPeel` Unroll Gate) & V1 (`PrintAlign` FallNOP=0) Tests

Covers:
1. **V2 (`ZeroPeel` switch/branch-heavy loop unroll gate):**
   - `zpJnz` / `zpJnzB` branch-count accuracy;
   - `unrollCountedSingle` skips branch/switch-bearing loop bodies (`zpJnz step > 0`, e.g.
     `cec_sim_chunk` / `bn_bitwise` shapes) while still `4×`-unrolling straight-line store loops;
   - `constUnrollSingle` skips oversized (`zpSize > 450`) and switch-heavy (`zpJnz > 36`)
     functions (`ar_do_gate` shape) via `effConfig` while still fully unrolling small/medium hot
     constant-trip loops (`zpSize ≤ 450`, `zpJnz ≤ 36`);
   - clean LEB128-style hot loops still peel (`peelSingle`);
   - `ZeroPeelAffine` (`M1-ZP3`) remains 100% intact even inside oversized/switch-heavy functions;
   - `Func.zeroPeel_wf`, `Func.zeroPeel_spec`, `Func.zeroPeel_callsOk`, and `<= std3` axioms.
2. **V1 (`PrintAlign` FallNOP=0 suppression across `PrintAlignCommon` and x86-64; Arm64 companion in
   `W3ZeroPeelFallNopArm64Test`):**
   - fallthrough loop headers (after entry, ALU insns, conditional branches, or adjacent labels)
     emit zero loop `.p2align` directives (`toATTAligned`);
   - zero-fallthrough loop headers (preceded by unconditional `jmp`/`ret`) still align cleanly
     (`.p2align 5` for small innermost, `.p2align 5,,12` for outer/call/large).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W3ZeroPeelFallNopTest

open LeanQbe.T
open Kraken.X64

/-! ## Helpers -/

private def countStoresTF {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .call _ _ _ k _ => countStoresTF k
  | .store _ _ k => 1 + countStoresTF k
  | .jnz _ t e => countStoresTF t + countStoresTF e
  | .group bs k => countStoresBs bs + countStoresTF k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countStoresTF k
  | .stackalloc _ _ _ body k => countStoresTF body + countStoresTF k
where
  countStoresBs {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
    | _, .nil => 0
    | _, .cons b bs => countStoresTF b + countStoresBs bs

private def addChain64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (x : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  match n with
  | 0 => k x
  | n + 1 => .let_ (op2 (.add i64) (.var x) (.imm 1#64)) fun (x', ()) => addChain64 n x' k

private def jnzChain {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (body alt : Expr V L rs) : Expr V L rs :=
  match n with
  | 0 => body
  | n + 1 => .jnz (.imm false) alt (jnzChain n body alt)

/-! ## 1. V2: `unrollCountedSingle` Internal-Branch Gate (`zpJnz step == 0`) -/

/-- Straight-line counted `u32` store loop (`zpJnz step == 0`): eligible for `4×` unrolling. -/
def straightCountedLoop : Func [i64, i64, i32] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun sv =>
         .let_ (op2 (.xor i32) (.var sv) (.imm 0x5a5a5a5a#32)) fun (v, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var v) (.var pd)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var dst, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- Counted `u32` store loop with an internal diamond branch (`zpJnz step == 1`, modeling
`bn_bitwise` / `cec_sim_chunk`): skipped by `unrollCountedSingle` to prevent switch bloat. -/
def branchyCountedLoop : Func [i64, i64, i32, i32] [i64] := fun _ _ (dst, src, n, mode, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun sv =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .let_ (op2 (.eq i32) (.var mode) (.imm 0#32)) fun (m0, ()) =>
         .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
         .group (sig := [[i32]])
           (fun _ => .cons (fun (val, ()) =>
             .store (t := i32) (.var val) (.var pd) (.jump loop (.var i', ()))) .nil)
           (fun (join, ()) =>
             .jnz (.var m0)
               (.let_ (op2 (.and i32) (.var sv) (.imm 0xff#32)) fun (v1, ()) =>
                .jump join (.var v1, ()))
               (.let_ (op2 (.or i32) (.var sv) (.imm 1#32)) fun (v2, ()) =>
                .jump join (.var v2, ()))))
        (.ret (.var dst, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem straightCountedLoop_wf : straightCountedLoop.Wf := by t_wf_reify
theorem branchyCountedLoop_wf : branchyCountedLoop.Wf := by t_wf_reify
theorem straightCountedLoop_zp_wf : (Func.zeroPeel straightCountedLoop).Wf :=
  Func.zeroPeel_wf straightCountedLoop_wf
theorem branchyCountedLoop_zp_wf : (Func.zeroPeel branchyCountedLoop).Wf :=
  Func.zeroPeel_wf branchyCountedLoop_wf

#guard ZeroPeel.zpJnz (reifyFunc straightCountedLoop) == 1
#guard ZeroPeel.zpJnz (reifyFunc branchyCountedLoop) == 2

-- Straight-line store loop still 4×-unrolls (1 original + 4 unrolled = 5 stores, 2 loops).
#guard
  match reifyFunc straightCountedLoop with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    ZeroPeel.zpJnz (ZeroPeel.stripJnzTrue body) == 0 &&
    (ZeroPeel.unrollCountedSingle 8 ts0 body k).isSome
  | _ => false
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel straightCountedLoop)) == 2
#guard countStoresTF (reifyFunc (Func.zeroPeel straightCountedLoop)) == 5

-- Branch-bearing store loop is blocked from `unrollCountedSingle` (`zpJnz step == 1 > 0`).
#guard
  match reifyFunc branchyCountedLoop with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    ZeroPeel.zpJnz (ZeroPeel.stripJnzTrue body) == 1 &&
    (ZeroPeel.unrollCountedSingle 8 ts0 body k).isNone
  | _ => false
theorem branchyCountedLoop_noUnroll :
    Func.zeroPeelWith { peelBudget := 0 } branchyCountedLoop = branchyCountedLoop := by
  t_kernel_rfl
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel branchyCountedLoop)) == 1
#guard countStoresTF (reifyFunc (Func.zeroPeelWith { peelBudget := 0 } branchyCountedLoop)) == 1
#guard Func.checkTFlat (Func.zeroPeel branchyCountedLoop)

/-! ## 2. V2: Per-Function `constUnrollMaxFnSize` (450) & `constUnrollMaxFnJnz` (36) Gates -/

/-- Shared 8-trip constant-bound store loop body (non-constant store value so `widenFill*` and
`widenAffine` do not fire, isolating `constUnrollSingle`). -/
private def constXorBody {V : Ty → Type} {L : List Ty → Type}
    (ptr : V i64) (salt : V i32) : Expr V L [i64] :=
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.imm 8#32)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.xor i32) (.var i) (.var salt)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- Small hot function (`zpSize ≤ 450`, `zpJnz ≤ 36`): `constUnrollSingle` fully unrolls (`0` loops,
`8` straight-line stores). -/
def smallConstFn : Func [i64, i32] [i64] := fun _ _ (ptr, salt, ()) =>
  constXorBody ptr salt

/-- Oversized function (`zpSize > 450`, `zpJnz = 1 ≤ 36`): `effConfig` disables `constUnrollSingle`
so it falls back cleanly to `unrollCountedSingle` (retaining a loop instead of 8× full unroll). -/
def oversizedSizeConstFn : Func [i64, i32] [i64] := fun _ _ (ptr, salt, ()) =>
  addChain64 460 ptr fun _ => constXorBody ptr salt

/-- Switch-heavy function (`zpSize ≤ 450`, `zpJnz > 36`, modeling `ar_do_gate`): `effConfig`
disables `constUnrollSingle` while preserving straight-line counted unrolling. -/
def switchHeavyConstFn : Func [i64, i32] [i64] := fun _ _ (ptr, salt, ()) =>
  jnzChain 38 (constXorBody ptr salt) (.ret (.var ptr, ()))

theorem smallConstFn_wf : smallConstFn.Wf := by t_wf_reify
theorem switchHeavyConstFn_wf : switchHeavyConstFn.Wf := by t_wf_reify
theorem switchHeavyConstFn_zp_wf : (Func.zeroPeel switchHeavyConstFn).Wf :=
  Func.zeroPeel_wf switchHeavyConstFn_wf

-- Small hot constant-trip loop still fully unrolls (`zpLoops == 0`, `8` stores).
#guard ZeroPeel.zpSize (reifyFunc smallConstFn) ≤ 450
#guard ZeroPeel.zpJnz (reifyFunc smallConstFn) ≤ 36
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel smallConstFn)) == 0
#guard countStoresTF (reifyFunc (Func.zeroPeel smallConstFn)) == 8

-- Oversized-size function (`zpSize > 450`) suppresses `constUnrollSingle` (`effConfig` sets
-- `constUnrollMaxTrip := 0`), falling back to `unrollCountedSingle` (`zpLoops == 2`, `5` stores).
#guard ZeroPeel.zpSize (reifyFunc oversizedSizeConstFn) > 450
#guard ZeroPeel.zpJnz (reifyFunc oversizedSizeConstFn) ≤ 36
#guard (ZeroPeel.effConfig {} (reifyFunc oversizedSizeConstFn)).constUnrollMaxTrip == 0
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel oversizedSizeConstFn)) == 2
#guard countStoresTF (reifyFunc (Func.zeroPeel oversizedSizeConstFn)) == 5
-- Raising `constUnrollMaxFnSize` re-enables full unrolling (`zpLoops == 0`, `8` stores).
#guard ZeroPeel.zpLoops
  (reifyFunc (Func.zeroPeelWith { constUnrollMaxFnSize := 600 } oversizedSizeConstFn)) == 0

-- Switch-heavy function (`zpJnz > 36`, `zpSize ≤ 450`) suppresses `constUnrollSingle`.
#guard ZeroPeel.zpSize (reifyFunc switchHeavyConstFn) ≤ 450
#guard ZeroPeel.zpJnz (reifyFunc switchHeavyConstFn) > 36
#guard (ZeroPeel.effConfig {} (reifyFunc switchHeavyConstFn)).constUnrollMaxTrip == 0
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel switchHeavyConstFn)) == 2
#guard countStoresTF (reifyFunc (Func.zeroPeel switchHeavyConstFn)) == 5
-- Raising `constUnrollMaxFnJnz` re-enables full unrolling (`zpLoops == 0`, `8` stores).
#guard ZeroPeel.zpLoops
  (reifyFunc (Func.zeroPeelWith { constUnrollMaxFnJnz := 64 } switchHeavyConstFn)) == 0
#guard Func.checkTFlat (Func.zeroPeel switchHeavyConstFn)

/-! ## 3. Clean Hot-Loop Peeling & `ZeroPeelAffine` Intactness -/

/-- Clean LEB128-style hot loop still triggers 1st-iter peeling (`peelSingle`). -/
def hotPeelLoop : Func [i64] [.bits 8] := fun _ _ (ptr, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (p, n, ()) =>
      .load (.bits 8) (.var p) fun b =>
      .let_ (op2 (.ult (.bits 8)) (.var b) (.imm 128#8)) fun (c, ()) =>
      .jnz (.var c) (.ret (.var b, ()))
        (.let_ (op2 (.add i64) (.var p) (.imm 1)) fun (p', ()) =>
         .let_ (op2 (.add i64) (.var n) (.imm 1)) fun (n', ()) =>
         .let_ (op2 (.ult i64) (.var n') (.imm 10)) fun (ok, ()) =>
         .jnz (.var ok) (.jump loop (.var p', .var n', ())) (.ret (.var b, ()))))
    (fun loop => .jump loop (.var ptr, .imm 0, ()))

#guard ZeroPeel.zpSize (reifyFunc (Func.zeroPeel hotPeelLoop)) >
  ZeroPeel.zpSize (reifyFunc hotPeelLoop)
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel hotPeelLoop)) == 1
#guard Func.checkTFlat (Func.zeroPeel hotPeelLoop)

/-- `ZeroPeelAffine` (`a[i] = i + 1`) embedded inside a switch-heavy (`zpJnz > 36`) function:
still widens `u32 -> u64` (`zpLoops == 2`, `5` stores) because V2 only gates `constUnrollSingle`
and branchy `unrollCountedSingle`, leaving `ZeroPeelAffine.widenAffine` 100% intact. -/
def switchHeavyAffineFn : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  jnzChain 38
    (loop1 (ts := [i32])
      (fun loop (i, ()) =>
        .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
           .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
           .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (v, ()) =>
           .store (t := i32) (.var v) (.var addr) (.jump loop (.var v, ())))
          (.ret (.var ptr, ())))
      (fun loop => .jump loop (.imm 0#32, ())))
    (.ret (.var ptr, ()))

theorem switchHeavyAffineFn_wf : switchHeavyAffineFn.Wf := by t_wf_reify
theorem switchHeavyAffineFn_zp_wf : (Func.zeroPeel switchHeavyAffineFn).Wf :=
  Func.zeroPeel_wf switchHeavyAffineFn_wf

#guard ZeroPeel.zpJnz (reifyFunc switchHeavyAffineFn) > 36
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel switchHeavyAffineFn)) == 2
#guard countStoresTF (reifyFunc (Func.zeroPeel switchHeavyAffineFn)) == 5
#guard Func.checkTFlat (Func.zeroPeel switchHeavyAffineFn)

/-! ## 4. V1: FallNOP=0 Alignment Suppression (`x86-64` & `Arm64`) -/

open LeanQbeTest.T.Common.StrUtil (countLinesEq)

-- 4a. x86-64 (`LeanQbe.T.Amd64.PrintATTAlign`)
private def x64Nop : Directive := .instr (.regular .W64 .W64 (.nop 1))
private def x64Ret : Directive := .instr (.regular .W64 .W64 .ret)
private def x64Jcc (cc : CondCode) (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jcc cc l))
private def x64Jmp (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))
private def x64Call (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.label l))))

-- Fallthrough loop headers: >8-insn fallthrough loops emit zero loop `.p2align` (`FallNOP=0`),
-- while tiny (<= 8 insn) top-level conditional scan loops emit `.p2align 5` (32B) on x86-64.
#guard
  let pLong : List Directive :=
    [ .label "x64_fall_long"
    , x64Jcc .z ".Lx64_fall_long.exit"
    , .label ".Lx64_fall_long.lp" ] ++
    List.replicate 9 x64Nop ++
    [ x64Jcc .nz ".Lx64_fall_long.lp"
    , .label ".Lx64_fall_long.exit"
    , x64Ret ]
  let asmLong := LeanQbe.T.Amd64.toATTAligned pLong
  let pTiny : List Directive :=
    [ .label "x64_fall"
    , x64Jcc .z ".Lx64_fall.exit"
    , .label ".Lx64_fall.lp"
    , x64Nop
    , x64Jcc .nz ".Lx64_fall.lp"
    , .label ".Lx64_fall.exit"
    , x64Ret ]
  let asmTiny := LeanQbe.T.Amd64.toATTAligned pTiny
  LeanQbe.T.Amd64.detectLoopHeaders pLong == [".Lx64_fall_long.lp"] &&
    LeanQbe.T.Amd64.detectNoFallLoopHeaders pLong == [] &&
    countLinesEq asmLong LeanQbe.T.Amd64.entryAlignDirective == 1 &&
    countLinesEq asmLong LeanQbe.T.Amd64.loopAlignDirective == 0 &&
    countLinesEq asmLong LeanQbe.T.Amd64.innerLoopAlignDirective == 0 &&
    LeanQbe.T.Amd64.detectTinyFallLoopHeaders pTiny == [".Lx64_fall.lp"] &&
    countLinesEq asmTiny LeanQbe.T.Amd64.entryAlignDirective == 1 &&
    countLinesEq asmTiny LeanQbe.T.Amd64.loopAlignDirective == 0 &&
    countLinesEq asmTiny LeanQbe.T.Amd64.innerLoopAlignDirective == 1

-- Jump-entered loops still align cleanly (`.p2align 5` for small innermost, `.p2align 5,,12`
-- for call-bearing/outer, and `ret` terminator also permits zero-fallthrough alignment), while
-- an adjacent label after an aligned label falls through and is NOT aligned.
#guard
  let p : List Directive :=
    [ .label "x64_nofall"
    , x64Jmp ".Lx64_nofall.small"
    , .label ".Lx64_nofall.small"
    , .label ".Lx64_nofall.adj"
    , x64Nop
    , x64Jcc .nz ".Lx64_nofall.adj"
    , x64Jcc .nz ".Lx64_nofall.small"
    , x64Ret
    , .label ".Lx64_nofall.call"
    , x64Call "ext_helper"
    , x64Jcc .nz ".Lx64_nofall.call"
    , x64Ret ]
  let asm := LeanQbe.T.Amd64.toATTAligned p
  LeanQbe.T.Amd64.detectLoopHeaders p ==
      [".Lx64_nofall.small", ".Lx64_nofall.adj", ".Lx64_nofall.call"] &&
    LeanQbe.T.Amd64.detectNoFallLoopHeaders p == [".Lx64_nofall.small", ".Lx64_nofall.call"] &&
    countLinesEq asm LeanQbe.T.Amd64.entryAlignDirective == 1 &&
    countLinesEq asm LeanQbe.T.Amd64.loopAlignDirective == 2 &&
    countLinesEq asm LeanQbe.T.Amd64.innerLoopAlignDirective == 0

#guard
  let pSmall : List Directive :=
    [ .label "x64_small"
    , x64Jmp ".Lx64_small.lp"
    , .label ".Lx64_small.lp"
    , x64Nop
    , x64Jcc .nz ".Lx64_small.lp"
    , x64Ret ]
  let asm := LeanQbe.T.Amd64.toATTAligned pSmall
  LeanQbe.T.Amd64.detectNoFallLoopHeaders pSmall == [".Lx64_small.lp"] &&
    LeanQbe.T.Amd64.detectSmallInnerLoopHeaders pSmall == [".Lx64_small.lp"] &&
    countLinesEq asm LeanQbe.T.Amd64.innerLoopAlignDirective == 1 &&
    countLinesEq asm LeanQbe.T.Amd64.loopAlignDirective == 0

-- 4b. Arch-neutral `PrintAlignCommon` FallNOP=0 check (covering `requireNoFall = true` vs `false`)
private inductive MockDir where
  | lbl (s : String) | jmp (t : String) | br (t : String) | ret | op
  deriving Repr, BEq

private def mLbl : MockDir → Option String | .lbl s => some s | _ => none
private def mTgt : MockDir → Option String | .jmp t | .br t => some t | _ => none
private def mUncond : MockDir → Bool | .jmp _ | .ret => true | _ => false
private def mInsn : MockDir → Bool | .lbl _ => false | _ => true
private def mPp : MockDir → String
  | .lbl s => s ++ ":" | .jmp t => "jmp " ++ t | .br t => "br " ++ t | .ret => "ret" | .op => "op"

#guard
  let p : List MockDir :=
    [ .lbl "fn", .lbl ".Lfall", .op, .br ".Lfall", .ret
    , .lbl ".Lnofall", .op, .br ".Lnofall", .ret ]
  let sNoFall := PrintAlignCommon.printWithInnerAlign mLbl mTgt mInsn (fun _ => false) mUncond
    (fun ds => String.intercalate "\n" (ds.map mPp)) mPp (some ".p2align 4") p (some ".p2align 4")
  PrintAlignCommon.detectLoopHeaders mLbl mTgt p == [".Lfall", ".Lnofall"] &&
    PrintAlignCommon.detectNoFallLoopHeaders mLbl mTgt mUncond p == [".Lnofall"] &&
    countLinesEq sNoFall ".p2align 4" == 2

/-! ## 5. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.TFlat.wfCheck_zeroPeelWith
#assert_std3 LeanQbe.T.Func.zeroPeelWith_wf
#assert_std3 LeanQbe.T.Func.zeroPeelWith_spec
#assert_std3 LeanQbe.T.Func.zeroPeelWith_callsOk
#assert_std3 LeanQbe.T.Module.zeroPeel_ok
#assert_std3 straightCountedLoop_zp_wf
#assert_std3 branchyCountedLoop_zp_wf
#assert_std3 switchHeavyConstFn_zp_wf
#assert_std3 switchHeavyAffineFn_zp_wf

end LeanQbeTest.T.W3ZeroPeelFallNopTest
