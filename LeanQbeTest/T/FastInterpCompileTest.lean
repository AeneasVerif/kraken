module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LitmusProgs
import LeanQbe.T.Examples.BignumProg
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Native.Std3Guard

meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.LitmusProgs
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.Examples.LratBytesProg

/-!
# Differential Compiler & Abstract Machine Tests (`FastInterpCompileTest`)

Differential `#guard` tests comparing `AVM.run (compile M)` against `interpModule` / `interpFn`
across:
1. `Prog.wf` and `emit_length` invariants across all test modules.
2. `Collatz` (`collatzMod`) and 6-argument ABI entry shapes (`[i64×6] → [i64]` and `[]`).
3. Small existing example modules (`Litmus`: `tracer`, `ifelse`, `sumto`, `evenodd`, `nested`,
   `swap`, `spill10`, `callinc`, `twice`, `sumcall`).
4. Nested `.group`s with multiple labels and mutual recursion.
5. Two-function `.call` + `ret` (including void, multi-arg, and multi-result internal helpers).
6. Parallel-move swap (`jump` swapping `(a, b) -> (b, a)`), immediate overwrite, and self-move drop.
7. Memory `load`/`store` across widths 1/2/4/8 and `bool` (plus `ldBool`/unmapped traps).
8. Width-generic scalar `OpCode` coverage across widths `1, 8, 16, 32, 64` and `.bool`.
9. Rejection of unsupported modules (externs, `.float`, `.pair`, unsupported ops) and
   `.exit` lowering to `.trap`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpCompileTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Native

/-! ## 1. Differential Harness Helpers -/

private def tupBeq : (ts : List Ty) → Tup Val ts → Tup Val ts → Bool
  | [], (), () => true
  | t :: ts, (a, as), (b, bs) =>
    letI := Val.decEq t
    decide (a = b) && tupBeq ts as bs

private def optTupBeq (ts : List Ty) : Option (Tup Val ts) → Tup Val ts → Bool
  | some a, b => tupBeq ts a b
  | none, _ => false

/-- Compare `AVM.run` on `compile M` against `interpModule` for scalar tuples and optional
post-memory byte probe. -/
private def diffRunOk (M : Module) (entry : Sym) (as rs : List Ty) (args : Tup Val as)
    (m : Mem 64) (fuel : Nat) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match compile M with
  | .error _ => false
  | .ok P =>
    if !P.wf then false
    else
      match interpModule M fuel entry as rs args m,
            AVM.run P fuel (AVM.init P entry (encTup args) m) with
      | .ok rSpec mSpec, .done rAvm mAvm =>
        rAvm == encTup rSpec && probe mSpec && probe mAvm &&
          optTupBeq rs (decTup rs rAvm) rSpec
      | _, _ => false

/-- Check that both `interpModule` returns `.ub` and `AVM.run` traps. -/
private def diffRunTrap (M : Module) (entry : Sym) (as rs : List Ty) (args : Tup Val as)
    (m : Mem 64) (fuel : Nat) : Bool :=
  match compile M with
  | .error _ => false
  | .ok P =>
    if !P.wf then false
    else
      match interpModule M fuel entry as rs args m,
            AVM.run P fuel (AVM.init P entry (encTup args) m) with
      | .ub, .trap => true
      | _, _ => false

/-- Check `QbeToRB64.emit` length matches `QbeToRB64.size` on every function in `M`. -/
private def checkEmitLengths (M : Module) : Bool :=
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  M.fns.all fun fn =>
    let tf := reifyFunc fn.body
    let ctx : Ctx := { depth := fn.as.length, lbls := [], fnTable := fnTable }
    (QbeToRB64.emit 17 ctx tf).length == QbeToRB64.size ctx.toDepth tf

/-- Build a zero-initialized `Mem 64` region `[base, base + n)`. -/
private def mkZeroRegion (base : BitVec 64) (n : Nat) : Mem 64 :=
  (List.replicate n (0 : UInt8)).At base

/-! ## 2. Collatz & Litmus Existing Examples -/

#guard Collatz.collatzMod.fiSupported == true
#guard checkEmitLengths Collatz.collatzMod
#guard [0, 1, 2, 3, 6, 27].all fun n =>
  diffRunOk Collatz.collatzMod "collatz_check" [i64, i64] [i64]
    (BitVec.ofNat 64 n, 200#64, ()) ∅ 2000
#guard diffRunOk Collatz.collatzMod "collatz_check" [i64, i64] [i64]
  (27#64, 50#64, ()) ∅ 2000

#guard Litmus.allSingleModules.all Module.fiSupported
#guard Litmus.callincModule.fiSupported == true
#guard Litmus.sumcallModule.fiSupported == true
#guard Litmus.twiceModule.fiSupported == true
#guard checkEmitLengths Litmus.twiceModule

#guard diffRunOk Litmus.ifelseModule "ifelse" [i64, i64] [i64] (0#64, 9#64, ()) ∅ 100
#guard diffRunOk Litmus.ifelseModule "ifelse" [i64, i64] [i64] (5#64, 9#64, ()) ∅ 100
#guard diffRunOk Litmus.sumtoModule "sumto" [i64] [i64] (10#64, ()) ∅ 500
#guard diffRunOk Litmus.evenoddModule "evenodd" [i64] [i64] (7#64, ()) ∅ 500
#guard diffRunOk Litmus.evenoddModule "evenodd" [i64] [i64] (8#64, ()) ∅ 500
#guard diffRunOk Litmus.nestedModule "nested" [i64, i64, i64] [i64] (4#64, 3#64, 10#64, ()) ∅ 500
#guard diffRunOk Litmus.swapModule "swap" [i64, i64, i64] [i64] (5#64, 11#64, 22#64, ()) ∅ 500
#guard diffRunOk Litmus.swapModule "swap" [i64, i64, i64] [i64] (6#64, 11#64, 22#64, ()) ∅ 500
#guard diffRunOk Litmus.spill10Module "spill10" [i64, i64] [i64] (17#64, 99#64, ()) ∅ 500
#guard diffRunOk Litmus.callincModule "callinc" [i64, i64] [i64] (41#64, 100#64, ()) ∅ 500
#guard diffRunOk Litmus.sumcallModule "sumcall" [i64, i64] [i64] (5#64, 1000#64, ()) ∅ 500
#guard diffRunOk Litmus.twiceModule "twice" [i64, i64] [i64] (5#64, 7#64, ()) ∅ 500
#guard diffRunOk Litmus.tracerModule "tracer" [i64, i64, i64] [i64]
  (13#64, 29#64, 0x1000#64, ()) (mkZeroRegion 0x1000#64 8) 500
  (fun m => loadVal m i64 0x1000#64 == some 42#64)

/-! ## 3. Nested Groups with Multiple Labels -/

private def nestedGroupFn : Fn := ⟨"nested_lbls", [i64, i64], [i64], fun _ _ (n, acc, ()) =>
  .group (sig := [[i64, i64], [i64]])
    (fun (outerLoop, doneLbl, ()) =>
      .cons (fun (i, a, ()) =>
        .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (isZero, ()) =>
        .jnz (.var isZero)
          (.jump doneLbl (.var a, ()))
          (.group (sig := [[i64, i64], [i64, i64]])
            (fun (innerA, innerB, ()) =>
              .cons (fun (j, s, ()) =>
                .let_ (op2 (.eq i64) (.var j) (.imm 0)) fun (jz, ()) =>
                .jnz (.var jz)
                  (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                   .jump outerLoop (.var i', .var s, ()))
                  (.let_ (op2 (.add i64) (.var s) (.var j)) fun (s', ()) =>
                   .let_ (op2 (.sub i64) (.var j) (.imm 1)) fun (j', ()) =>
                   .jump innerB (.var j', .var s', ())))
              (.cons (fun (j, s, ()) =>
                .let_ (op2 (.add i64) (.var s) (.imm 10)) fun (s', ()) =>
                .jump innerA (.var j, .var s', ()))
              .nil))
            (fun (innerA, _, ()) => .jump innerA (.var i, .var a, ()))))
      (.cons (fun (res, ()) => .ret (.var res, ())) .nil))
    (fun (outerLoop, _, ()) => .jump outerLoop (.var n, .var acc, ()))⟩

private def nestedGroupMod : Module := ⟨[nestedGroupFn], [], [], []⟩

#guard checkEmitLengths nestedGroupMod
#guard diffRunOk nestedGroupMod "nested_lbls" [i64, i64] [i64] (4#64, 5#64, ()) ∅ 2000

/-! ## 4. Two-Function Call/Ret & `[i64×6]` Top-Level Shapes -/

private def helperMultiFn : Fn :=
  ⟨"helper_multi", [i8, .bool, i32], [i64, .bool], fun _ _ (x, b, y, ()) =>
    .let_ (op1 (.zext 8 64) (.var x)) fun (x64, ()) =>
    .let_ (op1 (.sext 32 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.add i64) (.var x64) (.var y64)) fun (s, ()) =>
    .let_ (op2 (.ugt i64) (.var s) (.imm 10)) fun (gt, ()) =>
    .let_ (op2 (.xor .bool) (.var gt) (.var b)) fun (flag, ()) =>
    .ret (.var s, .var flag, ())⟩

private def callerTwoFn : Fn :=
  ⟨"caller_two", [i8, .bool, i32], [i64], fun _ _ (x, b, y, ()) =>
    .call "helper_multi" (as := [i8, .bool, i32]) (bs := [i64, .bool])
      (.var x, .var b, .var y, ()) fun (sum, flag, ()) =>
    .let_ (op1 (.ofBool 64) (.var flag)) fun (f64, ()) =>
    .let_ (op2 (.add i64) (.var sum) (.var f64)) fun (out, ()) =>
    .ret (.var out, ())⟩

private def twoFnMod : Module := ⟨[helperMultiFn, callerTwoFn], [], [], []⟩

private def storeHelperFn : Fn :=
  ⟨"store_helper", [i64, i64], [], fun _ _ (ptr, val, ()) =>
    .store (.var val) (.var ptr) (.ret ())⟩

private def entry6RetFn : Fn :=
  ⟨"entry6_ret", [i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (p1, l1, p2, l2, pout, outlen, ()) =>
      .load i64 (.var p1) fun v1 =>
      .load i64 (.var p2) fun v2 =>
      .let_ (op2 (.add i64) (.var v1) (.var v2)) fun (sum, ()) =>
      .let_ (op2 (.add i64) (.var sum) (.var l1)) fun (s1, ()) =>
      .let_ (op2 (.add i64) (.var s1) (.var l2)) fun (s2, ()) =>
      .let_ (op2 (.add i64) (.var s2) (.var outlen)) fun (s3, ()) =>
      .call "store_helper" (as := [i64, i64]) (bs := []) (.var pout, .var s3, ()) fun _ =>
      .ret (.var s3, ())⟩

private def entry6VoidFn : Fn :=
  ⟨"entry6_void", [i64, i64, i64, i64, i64, i64], [],
    fun _ _ (p1, _l1, p2, _l2, pout, _outlen, ()) =>
      .load i64 (.var p1) fun v1 =>
      .load i64 (.var p2) fun v2 =>
      .let_ (op2 (.xor i64) (.var v1) (.var v2)) fun (res, ()) =>
      .call "store_helper" (as := [i64, i64]) (bs := []) (.var pout, .var res, ()) fun _ =>
      .ret ()⟩

private def abi6Mod : Module := ⟨[storeHelperFn, entry6RetFn, entry6VoidFn], [], [], []⟩

#guard diffRunOk twoFnMod "caller_two" [i8, .bool, i32] [i64]
  (20#8, true, 0xffffffff#32, ()) ∅ 200
#guard diffRunOk twoFnMod "caller_two" [i8, .bool, i32] [i64]
  (20#8, false, 5#32, ()) ∅ 200

#guard abi6Mod.fiSupported == true
#guard checkEmitLengths abi6Mod
#guard
  let m0 := storeMem (storeMem (mkZeroRegion 0#64 24) i64 0#64 100#64) i64 8#64 23#64
  diffRunOk abi6Mod "entry6_ret" [i64, i64, i64, i64, i64, i64] [i64]
    (0#64, 8#64, 8#64, 8#64, 16#64, 8#64, ()) m0 200
    (fun m => loadVal m i64 16#64 == some 147#64)
#guard
  let m0 := storeMem (storeMem (mkZeroRegion 0#64 24) i64 0#64 0xaa#64) i64 8#64 0x0f#64
  diffRunOk abi6Mod "entry6_void" [i64, i64, i64, i64, i64, i64] []
    (0#64, 8#64, 8#64, 8#64, 16#64, 8#64, ()) m0 200
    (fun m => loadVal m i64 16#64 == some 0xa5#64)

/-! ## 5. Parallel-Move Swap, Self-Move Drop, and Immediate Overwrite -/

/-- Swap `(a, b) -> (b, a)` `n` times and return `a * 100 + b`. -/
private def swapPairFn : Fn := ⟨"swap_pair", [i64, i64, i64], [i64], fun _ _ (n, a, b, ()) =>
  .group (sig := [[i64, i64, i64]])
    (fun (lp, ()) =>
      .cons (fun (k, x, y, ()) =>
        .let_ (op2 (.eq i64) (.var k) (.imm 0)) fun (done, ()) =>
        .jnz (.var done)
          (.let_ (op2 (.mul i64) (.var x) (.imm 100)) fun (t, ()) =>
           .let_ (op2 (.add i64) (.var t) (.var y)) fun (res, ()) =>
           .ret (.var res, ()))
          (.let_ (op2 (.sub i64) (.var k) (.imm 1)) fun (k', ()) =>
           .jump lp (.var k', .var y, .var x, ())))
      .nil)
    (fun (lp, ()) => .jump lp (.var n, .var a, .var b, ()))⟩

/-- Self-move test: `jump lp (.var x, .var y)` drops both self-moves (`0` `mov` instrs). -/
private def selfMoveFn : Fn := ⟨"self_move", [i64, i64], [i64], fun _ _ (a, b, ()) =>
  .group (sig := [[i64, i64]])
    (fun (lp, ()) =>
      .cons (fun (x, y, ()) =>
        .let_ (op2 (.eq i64) (.var x) (.imm 0)) fun (done, ()) =>
        .jnz (.var done)
          (.ret (.var y, ()))
          (.jump lp (.var x, .var y, ())))
      .nil)
    (fun (lp, ()) => .jump lp (.var a, .var b, ()))⟩

/-- Overwrite hazard with `.imm`: `(x, y) -> (99, x)` while `x` is read by second arg. -/
private def immOverwriteFn : Fn := ⟨"imm_overwrite", [i64, i64], [i64], fun _ _ (a, b, ()) =>
  .group (sig := [[i64, i64]])
    (fun (lp, ()) =>
      .cons (fun (x, y, ()) =>
        .let_ (op2 (.eq i64) (.var y) (.imm 7)) fun (done, ()) =>
        .jnz (.var done)
          (.let_ (op2 (.add i64) (.var x) (.var y)) fun (res, ()) => .ret (.var res, ()))
          (.jump lp (.imm 99, .var x, ())))
      .nil)
    (fun (lp, ()) => .jump lp (.var a, .var b, ()))⟩

private def jumpTestMod : Module := ⟨[swapPairFn, selfMoveFn, immOverwriteFn], [], [], []⟩

#guard diffRunOk jumpTestMod "swap_pair" [i64, i64, i64] [i64] (0#64, 3#64, 7#64, ()) ∅ 200
#guard diffRunOk jumpTestMod "swap_pair" [i64, i64, i64] [i64] (1#64, 3#64, 7#64, ()) ∅ 200
#guard diffRunOk jumpTestMod "swap_pair" [i64, i64, i64] [i64] (2#64, 3#64, 7#64, ()) ∅ 200
#guard diffRunOk jumpTestMod "self_move" [i64, i64] [i64] (0#64, 55#64, ()) ∅ 200
#guard diffRunOk jumpTestMod "imm_overwrite" [i64, i64] [i64] (7#64, 1#64, ()) ∅ 200

/-- Verify self-moves drop (`[jmp 10]`, `0` `mov`s) on `jump 0 (x, y)` and in `selfMoveFn`. -/
private def checkSelfMoveDropped : Bool :=
  let direct := QbeToRB64.emit 0 ⟨2, [⟨10, 0, 2⟩], [], []⟩
    (.jump (ts := [i64, i64]) (rs := [i64]) 0 (.var 1, .var 0, ()))
  let partialSelf := QbeToRB64.emit 0 ⟨2, [⟨10, 0, 2⟩], [], []⟩
    (.jump (ts := [i64, i64]) (rs := [i64]) 0 (.var 1, .imm 7#64, ()))
  match QbeToRB64.compileModule ⟨[selfMoveFn], [], [], []⟩ with
  | .error _ => false
  | .ok R =>
    R.wf &&
    direct == [.jmp 10] &&
    partialSelf == [.movi 1 7, .jmp 10] &&
    (R.code.toList.filter fun ins =>
      match ins with | .core (.mov _ _) => true | _ => false).length == 2

/-- Verify swap in `swapPairFn` triggers scratch-staged `mov`s (`mov` count ≥ 4). -/
private def checkSwapUsesScratch : Bool :=
  match QbeToRB64.compileModule ⟨[swapPairFn], [], [], []⟩ with
  | .error _ => false
  | .ok R =>
    R.wf &&
    (R.code.toList.filter fun ins =>
      match ins with | .core (.mov _ _) => true | _ => false).length ≥ 4

#guard checkSelfMoveDropped
#guard checkSwapUsesScratch

/-! ## 6. Memory Load/Store across Widths 1/2/4/8 and Bool -/

private def memWidthsFn : Fn :=
  ⟨"mem_widths", [i64, i8, i16, i32, i64, .bool], [i64],
    fun _ _ (p, v1, v2, v4, v8, vb, ()) =>
      .store (.var v1) (.var p) <|
      .let_ (op2 (.add i64) (.var p) (.imm 1)) fun (p1, ()) =>
      .store (.var v2) (.var p1) <|
      .let_ (op2 (.add i64) (.var p) (.imm 3)) fun (p2, ()) =>
      .store (.var v4) (.var p2) <|
      .let_ (op2 (.add i64) (.var p) (.imm 7)) fun (p3, ()) =>
      .store (.var v8) (.var p3) <|
      .let_ (op2 (.add i64) (.var p) (.imm 15)) fun (p4, ()) =>
      .store (.var vb) (.var p4) <|
      .load i8 (.var p) fun r1 =>
      .load i16 (.var p1) fun r2 =>
      .load i32 (.var p2) fun r4 =>
      .load i64 (.var p3) fun r8 =>
      .load .bool (.var p4) fun rb =>
      .let_ (op1 (.zext 8 64) (.var r1)) fun (z1, ()) =>
      .let_ (op1 (.zext 16 64) (.var r2)) fun (z2, ()) =>
      .let_ (op1 (.zext 32 64) (.var r4)) fun (z4, ()) =>
      .let_ (op1 (.ofBool 64) (.var rb)) fun (zb, ()) =>
      .let_ (op2 (.add i64) (.var z1) (.var z2)) fun (a1, ()) =>
      .let_ (op2 (.add i64) (.var z4) (.var r8)) fun (a2, ()) =>
      .let_ (op2 (.add i64) (.var a1) (.var a2)) fun (a3, ()) =>
      .let_ (op2 (.add i64) (.var a3) (.var zb)) fun (res, ()) =>
      .ret (.var res, ())⟩

private def memSubWordFn : Fn :=
  ⟨"mem_subword", [i64], [i64], fun _ _ (p, ()) =>
    .store (t := .bits 12) (.imm 0x3ab#12) (.var p) <|
    .load (.bits 12) (.var p) fun x =>
    .let_ (op1 (.zext 12 64) (.var x)) fun (x64, ()) =>
    .ret (.var x64, ())⟩

private def loadBoolFn : Fn :=
  ⟨"load_bool", [i64], [.bool], fun _ _ (p, ()) =>
    .load .bool (.var p) fun b => .ret (.var b, ())⟩

private def memMod : Module := ⟨[memWidthsFn, memSubWordFn, loadBoolFn], [], [], []⟩

#guard checkEmitLengths memMod
#guard diffRunOk memMod "mem_widths" [i64, i8, i16, i32, i64, .bool] [i64]
  (0x2000#64, 0xab#8, 0x1234#16, 0x89abcdef#32, 0x0102030405060708#64, true, ())
  (mkZeroRegion 0x2000#64 16) 200
#guard diffRunOk memMod "mem_widths" [i64, i8, i16, i32, i64, .bool] [i64]
  (0x2000#64, 0xff#8, 0x0001#16, 0x00000002#32, 0x0000000000000003#64, false, ())
  (mkZeroRegion 0x2000#64 16) 200
#guard diffRunOk memMod "mem_subword" [i64] [i64]
  (0x3000#64, ()) (mkZeroRegion 0x3000#64 2) 200
-- RB64 lowers `.load .bool` to `.lbu` (sound under forward refinement since byte >= 2 is UB in
-- QBE `loadVal .bool`; see `RB64/Emit.lean`), while out-of-bounds `.load .bool` still traps.
#guard diffRunTrap memMod "load_bool" [i64] [.bool]
  (0x5000#64, ()) ∅ 100

/-! ## 7. Scalar Width-Generic OpCode Coverage (ALU, Shifts, Cmp, Multi-Result, Div) -/

private def alu16Fn : Fn :=
  ⟨"alu16", [i16, i16, .bool], [i16], fun _ _ (a, b, sel, ()) =>
    .let_ (op2 (.add i16) (.var a) (.var b)) fun (s, ()) =>
    .let_ (op2 (.sub i16) (.imm 1000#16) (.var a)) fun (d, ()) =>
    .let_ (op2 (.mul i16) (.var s) (.imm 3#16)) fun (m, ()) =>
    .let_ (op1 (.neg i16) (.var d)) fun (ng, ()) =>
    .let_ (op1 (.not i16) (.var ng)) fun (nt, ()) =>
    .let_ (op2 (.shl i16) (.var nt) (.var b)) fun (sh, ()) =>
    .let_ (op2 (.lshr i16) (.var sh) (.imm 3#16)) fun (ls, ()) =>
    .let_ (op2 (.ashr i16) (.var m) (.imm 4#16)) fun (as1, ()) =>
    .let_ (op2 (.ashr i16) (.var as1) (.var b)) fun (as2, ()) =>
    .let_ (op2 (.rotl i16) (.var as2) (.imm 5#16)) fun (rl, ()) =>
    .let_ (op2 (.rotr i16) (.var rl) (.var a)) fun (rr, ()) =>
    .let_ (op2 (.slt i16) (.var ls) (.var rr)) fun (c1, ()) =>
    .let_ (op2 (.ugt i16) (.imm 500#16) (.var rr)) fun (c2, ()) =>
    .let_ (op2 (.xor .bool) (.var sel) (.var c1)) fun (c3, ()) =>
    .let_ (op2 (.sgt .bool) (.var c2) (.var c3)) fun (c4, ()) =>
    .let_ (op3 (.select i16) (.var c4) (.var ls) (.var rr)) fun (out, ()) =>
    .ret (.var out, ())⟩

private def multiResAndBitCntFn : Fn :=
  ⟨"multi_bitcnt", [i64, i64, i8, i8], [i64], fun _ _ (a, b, x, y, ()) =>
    .let_ (op3 (.addc 64) (.var a) (.var b) (.imm true)) fun (sum, cout, ()) =>
    .let_ (op3 (.subb 64) (.var sum) (.var b) (.var cout)) fun (diff, bout, ()) =>
    .let_ (op2 (.umulw 64) (.var a) (.var b)) fun (ulo, uhi, ()) =>
    .let_ (op2 (.smulw 64) (.var a) (.var b)) fun (slo, shi, ()) =>
    .let_ (op2 (.smulw 8) (.var x) (.var y)) fun (slo8, shi8, ()) =>
    .let_ (op1 (.clz 8) (.var x)) fun (cz8, ()) =>
    .let_ (op1 (.ctz 8) (.var y)) fun (tz8, ()) =>
    .let_ (op1 (.popcnt 64) (.var ulo)) fun (pc, ()) =>
    .let_ (op1 (.bswap i64) (.var uhi)) fun (bs, ()) =>
    .let_ (op1 (.ofBool 64) (.var bout)) fun (b64, ()) =>
    .let_ (op1 (.zext 8 64) (.var slo8)) fun (s8a, ()) =>
    .let_ (op1 (.zext 8 64) (.var shi8)) fun (s8b, ()) =>
    .let_ (op1 (.zext 8 64) (.var cz8)) fun (c8, ()) =>
    .let_ (op1 (.zext 8 64) (.var tz8)) fun (t8, ()) =>
    .let_ (op2 (.xor i64) (.var diff) (.var slo)) fun (k1, ()) =>
    .let_ (op2 (.xor i64) (.var k1) (.var shi)) fun (k2, ()) =>
    .let_ (op2 (.xor i64) (.var k2) (.var bs)) fun (k3, ()) =>
    .let_ (op2 (.add i64) (.var pc) (.var b64)) fun (k4, ()) =>
    .let_ (op2 (.add i64) (.var s8a) (.var s8b)) fun (k5, ()) =>
    .let_ (op2 (.add i64) (.var c8) (.var t8)) fun (k6, ()) =>
    .let_ (op2 (.add i64) (.var k3) (.var k4)) fun (k7, ()) =>
    .let_ (op2 (.add i64) (.var k5) (.var k6)) fun (k8, ()) =>
    .let_ (op2 (.add i64) (.var k7) (.var k8)) fun (res, ()) =>
    .ret (.var res, ())⟩

private def divOpsFn : Fn :=
  ⟨"div_ops", [i8, i8], [i8], fun _ _ (a, b, ()) =>
    .let_ (op2 (.udiv 8) (.var a) (.var b)) fun (q1, ()) =>
    .let_ (op2 (.urem 8) (.var a) (.var b)) fun (r1, ()) =>
    .let_ (op2 (.sdiv 8) (.var a) (.var b)) fun (q2, ()) =>
    .let_ (op2 (.srem 8) (.var a) (.var b)) fun (r2, ()) =>
    .let_ (op2 (.udiv0 8) (.var a) (.imm 0#8)) fun (q3, ()) =>
    .let_ (op2 (.sdiv0 8) (.imm 0x80#8) (.imm 0xff#8)) fun (q4, ()) =>
    .let_ (op2 (.add i8) (.var q1) (.var r1)) fun (s1, ()) =>
    .let_ (op2 (.add i8) (.var q2) (.var r2)) fun (s2, ()) =>
    .let_ (op2 (.add i8) (.var q3) (.var q4)) fun (s3, ()) =>
    .let_ (op2 (.add i8) (.var s1) (.var s2)) fun (s4, ()) =>
    .let_ (op2 (.add i8) (.var s4) (.var s3)) fun (res, ()) =>
    .ret (.var res, ())⟩

private def opsMod : Module := ⟨[alu16Fn, multiResAndBitCntFn, divOpsFn], [], [], []⟩

#guard opsMod.fiSupported == true
#guard checkEmitLengths opsMod
#guard diffRunOk opsMod "alu16" [i16, i16, .bool] [i16] (0xf123#16, 3#16, true, ()) ∅ 200
#guard diffRunOk opsMod "alu16" [i16, i16, .bool] [i16] (123#16, 17#16, false, ()) ∅ 200
#guard diffRunOk opsMod "multi_bitcnt" [i64, i64, i8, i8] [i64]
  (0xfffffffffffffff0#64, 0x8000000000000015#64, 0xf3#8, 0x18#8, ()) ∅ 200
#guard diffRunOk opsMod "multi_bitcnt" [i64, i64, i8, i8] [i64]
  (0xffffffffffffffff#64, 0xffffffffffffffff#64, 0#8, 0#8, ()) ∅ 200
#guard diffRunOk opsMod "div_ops" [i8, i8] [i8] (0xe5#8, 7#8, ()) ∅ 200
#guard diffRunTrap opsMod "div_ops" [i8, i8] [i8] (0x80#8, 0xff#8, ()) ∅ 200
#guard diffRunTrap opsMod "div_ops" [i8, i8] [i8] (10#8, 0#8, ()) ∅ 200

/-! ## 7b. Width-1/0, Bitcast, CmpOps, and `Bignum`/`UnionFind`/`LratBytes` -/

private def bit1AndCastFn : Fn :=
  ⟨"bit1_cast", [.bits 1, .bits 1, .bool], [.bits 1], fun _ _ (a, b, flag, ()) =>
    .let_ (op3 (.addc 1) (.var a) (.var b) (.var flag)) fun (s1, c1, ()) =>
    .let_ (op3 (.subb 1) (.var s1) (.var b) (.var c1)) fun (d1, b1, ()) =>
    .let_ (op2 (.umulw 1) (.var d1) (.var a)) fun (ulo, uhi, ()) =>
    .let_ (op2 (.smulw 1) (.var d1) (.var a)) fun (slo, shi, ()) =>
    .let_ (op2 (.sdiv0 1) (.var d1) (.var a)) fun (sd0, ()) =>
    .let_ (op1 (.bitcast .bool (.bits 1) rfl) (.var b1)) fun (bc1, ()) =>
    .let_ (op1 (.bitcast (.bits 1) .bool rfl) (.var uhi)) fun (bc2, ()) =>
    .let_ (op1 (.ofBool 1) (.var bc2)) fun (ob, ()) =>
    .let_ (op2 (.xor (.bits 1)) (.var ulo) (.var slo)) fun (x1, ()) =>
    .let_ (op2 (.xor (.bits 1)) (.var shi) (.var sd0)) fun (x2, ()) =>
    .let_ (op2 (.xor (.bits 1)) (.var bc1) (.var ob)) fun (x3, ()) =>
    .let_ (op2 (.xor (.bits 1)) (.var x1) (.var x2)) fun (x4, ()) =>
    .let_ (op2 (.xor (.bits 1)) (.var x4) (.var x3)) fun (res, ()) =>
    .ret (.var res, ())⟩

private def cmp10Fn : Fn :=
  ⟨"cmp10", [i8, i8, .bool, .bool], [i64], fun V L (a, b, p, q, ()) =>
    let mkBit (c : Arg V .bool) (acc : V i64) (k : V i64 → Expr V L [i64]) :=
      .let_ (op1 (.ofBool 64) c) fun (cb, ()) =>
      .let_ (op2 (.shl i64) (.var acc) (.imm 1)) fun (sh, ()) =>
      .let_ (op2 (.or i64) (.var sh) (.var cb)) fun (nx, ()) => k nx
    .let_ (op2 (.eq i8) (.var a) (.var b)) fun (c0, ()) =>
    .let_ (op2 (.ne i8) (.var a) (.var b)) fun (c1, ()) =>
    .let_ (op2 (.ult i8) (.var a) (.var b)) fun (c2, ()) =>
    .let_ (op2 (.ule i8) (.var a) (.var b)) fun (c3, ()) =>
    .let_ (op2 (.ugt i8) (.var a) (.var b)) fun (c4, ()) =>
    .let_ (op2 (.uge i8) (.var a) (.var b)) fun (c5, ()) =>
    .let_ (op2 (.slt i8) (.var a) (.var b)) fun (c6, ()) =>
    .let_ (op2 (.sle i8) (.var a) (.var b)) fun (c7, ()) =>
    .let_ (op2 (.sgt i8) (.var a) (.var b)) fun (c8, ()) =>
    .let_ (op2 (.sge i8) (.var a) (.var b)) fun (c9, ()) =>
    .let_ (op2 (.slt .bool) (.var p) (.var q)) fun (cb1, ()) =>
    .let_ (op2 (.ule .bool) (.var p) (.var q)) fun (cb2, ()) =>
    .let_ (op1 (.copy i64) (.imm 0#64)) fun (z0, ()) =>
    mkBit (.var c0) z0 fun r0 =>
    mkBit (.var c1) r0 fun r1 =>
    mkBit (.var c2) r1 fun r2 =>
    mkBit (.var c3) r2 fun r3 =>
    mkBit (.var c4) r3 fun r4 =>
    mkBit (.var c5) r4 fun r5 =>
    mkBit (.var c6) r5 fun r6 =>
    mkBit (.var c7) r6 fun r7 =>
    mkBit (.var c8) r7 fun r8 =>
    mkBit (.var c9) r8 fun r9 =>
    mkBit (.var cb1) r9 fun r10 =>
    mkBit (.var cb2) r10 fun r11 =>
    .ret (.var r11, ())⟩

private def width0Fn : Fn :=
  ⟨"width0", [.bits 0], [.bits 0], fun _ _ (x, ()) =>
    .let_ (op2 (.add (.bits 0)) (.var x) (.imm 0#0)) fun (a, ()) =>
    .let_ (op2 (.shl (.bits 0)) (.var a) (.imm 0#0)) fun (b, ()) =>
    .let_ (op1 (.zext 0 8) (.var b)) fun (z, ()) =>
    .let_ (op1 (.trunc 8 0) (.var z)) fun (t, ()) =>
    .ret (.var t, ())⟩

private def edgeMod : Module := ⟨[bit1AndCastFn, cmp10Fn, width0Fn], [], [], []⟩

#guard edgeMod.fiSupported == true
#guard checkEmitLengths edgeMod
#guard diffRunOk edgeMod "bit1_cast" [.bits 1, .bits 1, .bool] [.bits 1]
  (1#1, 1#1, true, ()) ∅ 200
#guard diffRunOk edgeMod "bit1_cast" [.bits 1, .bits 1, .bool] [.bits 1]
  (1#1, 0#1, false, ()) ∅ 200
#guard diffRunOk edgeMod "cmp10" [i8, i8, .bool, .bool] [i64]
  (0x80#8, 0x7f#8, true, false, ()) ∅ 200
#guard diffRunOk edgeMod "cmp10" [i8, i8, .bool, .bool] [i64]
  (5#8, 5#8, false, true, ()) ∅ 200
#guard diffRunOk edgeMod "width0" [.bits 0] [.bits 0] (0#0, ()) ∅ 100

private def bignumMod : Module :=
  ⟨[Bignum.mul4x4Fn, Bignum.addMod25519Fn, Bignum.subMod25519Fn], [], [], []⟩
private def ufMod : Module := ⟨UnionFind.ufFns, [], [], []⟩
private def lratMod : Module := ⟨LratBytes.lratBytesFns, [], [], []⟩

#guard bignumMod.fiSupported == true
#guard ufMod.fiSupported == true
#guard lratMod.fiSupported == true
#guard checkEmitLengths bignumMod
#guard checkEmitLengths ufMod
#guard match compile bignumMod, compile ufMod, compile lratMod with
  | .ok P1, .ok P2, .ok P3 => P1.wf && P2.wf && P3.wf
  | _, _, _ => false

#guard
  let m0 := storeMem (storeMem (mkZeroRegion 0#64 128) i64 32#64 12345#64) i64 64#64 67890#64
  diffRunOk bignumMod "mul4x4" [i64, i64, i64] [] (0#64, 32#64, 64#64, ()) m0 2000
    (fun m => loadVal m i64 0#64 == some (12345#64 * 67890#64))

#guard
  let m0 := storeMem (storeMem (storeMem (mkZeroRegion 0#64 32)
    i64 0#64 1#64) i64 8#64 1#64) i64 16#64 2#64
  diffRunOk ufMod "union" [i64, i64, i64] [] (0#64, 0#64, 2#64, ()) m0 500
    (fun m => loadVal m i64 8#64 == some 2#64)

#guard
  let m0 := mkZeroRegion 0#64 256
  diffRunOk lratMod "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
    (0#64, 0#64, 0#64, 0#64, 0#64, 64#64, ()) m0 500

/-! ## 8. Rejection of Unsupported Modules -/

private def extMod : Module := ⟨[], [⟨"ext", [i64], [i64]⟩], [], []⟩
private def floatFn : Fn := ⟨"f", [f64, f64], [f64], fun _ _ (a, b, ()) =>
  .let_ (op2 (.fadd f64) (.var a) (.var b)) fun (r, ()) => .ret (.var r, ())⟩
private def pairFn : Fn := ⟨"p", [i64, i64], [.pair i64 i64], fun _ _ (a, b, ()) =>
  .let_ (op2 (.mkpair i64 i64) (.var a) (.var b)) fun (r, ()) => .ret (.var r, ())⟩
private def badMemFn : Fn := ⟨"m24", [i64], [.bits 24], fun _ _ (p, ()) =>
  .load (.bits 24) (.var p) fun r => .ret (.var r, ())⟩
private def exitOnlyFn : Fn := ⟨"ex", [i64], [i64], fun _ _ (x, ()) =>
  .exit "fail" (as := [i64]) (.var x, ())⟩

private def diffRunExitToTrap (M : Module) (entry : Sym) (as rs : List Ty) (args : Tup Val as)
    (m : Mem 64) (fuel : Nat) : Bool :=
  match compile M with
  | .error _ => false
  | .ok P =>
    if !P.wf then false
    else
      match interpModule M fuel entry as rs args m,
            AVM.run P fuel (AVM.init P entry (encTup args) m) with
      | .exit _ _ _, .trap => true
      | _, _ => false

private def isCompileErr (M : Module) : Bool :=
  match compile M with
  | .error _ => true
  | .ok _ => false

#guard !extMod.fiSupported && isCompileErr extMod
#guard !(Module.mk [floatFn] [] [] []).fiSupported && isCompileErr ⟨[floatFn], [], [], []⟩
#guard !(Module.mk [pairFn] [] [] []).fiSupported && isCompileErr ⟨[pairFn], [], [], []⟩
#guard !(Module.mk [badMemFn] [] [] []).fiSupported && isCompileErr ⟨[badMemFn], [], [], []⟩
#guard (Module.mk [exitOnlyFn] [] [] []).fiSupported
#guard (Module.mk [exitOnlyFn] [] ["fail"] []).fiSupported
#guard diffRunExitToTrap ⟨[exitOnlyFn], [], ["fail"], []⟩ "ex" [i64] [i64] (42#64, ()) ∅ 500
#guard diffRunExitToTrap Litmus.twiceModule "twice" [i64, i64] [i64] (0#64, 7#64, ()) ∅ 500

/-! ## 9. Axiom Cleanliness Check (`<= std3`) -/

private theorem collatz_compile_ok :
    (compile Collatz.collatzMod).isOk = true := by
  decide

#assert_std3 LeanQbe.T.FastInterp.compile
#assert_std3 LeanQbe.T.FastInterp.AVM.run
#assert_std3 LeanQbe.T.Module.fiSupported
#assert_std3 collatz_compile_ok

end LeanQbeTest.T.FastInterpCompileTest
