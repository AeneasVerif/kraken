/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.Frame
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.Examples.BignumProg
import LeanQbeTest.T.FastInterp.BsHarness
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.Frame
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbeTest.T.FastInterp.BsHarness

/-!
# End-to-End Safe Concrete VM Execution: Local Corpus, `Bignum.mul4x4` & Axioms (`VM.CorpusBignum`)

Sharded from `FastInterpVMTest` (Sections 2, 3 local corpus, 4, & 5): nested groups, two-fn
call/ret, parallel-move swap, memory 1/2/4/8+bool, `Bignum.mul4x4`, `Frame.initRegs`, and
`#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.VM.CorpusBignum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples
open LeanQbeTest.T.FastInterp.BsHarness

/-! ## 1. Local Corpus Modules (Nested Group, Two-Fn Call/Ret, Swap, Mem 1/2/4/8+Bool) -/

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

private def jumpTestMod : Module := ⟨[swapPairFn], [], [], []⟩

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

private def loadBoolFn : Fn :=
  ⟨"load_bool", [i64], [.bool], fun _ _ (p, ()) =>
    .load .bool (.var p) fun b => .ret (.var b, ())⟩

private def memMod : Module := ⟨[memWidthsFn, loadBoolFn], [], [], []⟩

/-! ## 2. Constructive Halting Certificates & `#guard` `VM.runSafe` Execution -/

private def nestedGroupP : Prog := progOf nestedGroupMod
private def nestedGroupFnInfo : FnInfo := entryFnAt nestedGroupP 0
private theorem nestedGroup_find : nestedGroupP.findFn "nested_lbls" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem nestedGroup_halts :
    VM.SafeHalts nestedGroupP (initVMState nestedGroupFnInfo [3, 5] ByteArray.empty) :=
  halts_of_avm_done nestedGroupP "nested_lbls" 0 nestedGroupFnInfo [3, 5] ∅ ByteArray.empty 400
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    nestedGroup_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, nestedGroup_find]; decide)
#guard
  (runSafeWith nestedGroupP nestedGroupFnInfo [3, 5] ByteArray.empty nestedGroup_halts).1 == [75]

private def twoFnP : Prog := progOf twoFnMod
private def twoFnInfo : FnInfo := entryFnAt twoFnP 1
private theorem twoFn_find : twoFnP.findFn "caller_two" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem twoFn_halts :
    VM.SafeHalts twoFnP (initVMState twoFnInfo [20, 1, 0xffffffff] ByteArray.empty) :=
  halts_of_avm_done twoFnP "caller_two" 1 twoFnInfo [20, 1, 0xffffffff] ∅ ByteArray.empty 100
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    twoFn_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, twoFn_find]; decide)
#guard (runSafeWith twoFnP twoFnInfo [20, 1, 0xffffffff] ByteArray.empty twoFn_halts).1 == [19]

private def swapPairP : Prog := progOf jumpTestMod
private def swapPairFnInfo : FnInfo := entryFnAt swapPairP 0
private theorem swapPair_find : swapPairP.findFn "swap_pair" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem swapPair_halts :
    VM.SafeHalts swapPairP (initVMState swapPairFnInfo [1, 3, 7] ByteArray.empty) :=
  halts_of_avm_done swapPairP "swap_pair" 0 swapPairFnInfo [1, 3, 7] ∅ ByteArray.empty 100
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    swapPair_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, swapPair_find]; decide)
#guard (runSafeWith swapPairP swapPairFnInfo [1, 3, 7] ByteArray.empty swapPair_halts).1 == [703]

private def memP : Prog := progOf memMod
private def memWidthsInfo : FnInfo := entryFnAt memP 0
private def memInit : ByteArray := initMemRaw ByteArray.empty ByteArray.empty 16
private def memExpected : UInt64 := 0xab + 0x1234 + 0x89abcdef + 0x0102030405060708 + 1
private theorem memWidths_find : memP.findFn "mem_widths" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem memWidths_halts :
    VM.SafeHalts memP
      (initVMState memWidthsInfo [0, 0xab, 0x1234, 0x89abcdef, 0x0102030405060708, 1] memInit) :=
  halts_of_runBs memP "mem_widths" 0 memWidthsInfo
    [0, 0xab, 0x1234, 0x89abcdef, 0x0102030405060708, 1] (List.replicate 16 0) memInit 50
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    memWidths_find (by decide) (by decide) (initMemRaw_lt_usize _ 16 (by decide))
    (by simpa [memInit] using initMemRaw_refines_bs ByteArray.empty 16 (by decide)) (by decide)
#guard
  let res := runSafeWith memP memWidthsInfo
    [0, 0xab, 0x1234, 0x89abcdef, 0x0102030405060708, 1] memInit memWidths_halts
  res.1 == [memExpected] && ld8Spec res.2 7 == 0x0102030405060708

private def loadBoolInfo : FnInfo := entryFnAt memP 1
private def boolOneBs : ByteArray := ByteArray.mk #[1]
private def boolOneMem : ByteArray := initMemRaw boolOneBs ByteArray.empty 0
private theorem loadBool_find : memP.findFn "load_bool" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem loadBool_halts :
    VM.SafeHalts memP (initVMState loadBoolInfo [0] boolOneMem) :=
  halts_of_runBs memP "load_bool" 1 loadBoolInfo [0] [1] boolOneMem 20
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    loadBool_find (by decide) (by decide) (initMemRaw_lt_usize _ 0 (by decide))
    (by simpa [boolOneMem, boolOneBs] using initMemRaw_refines_bs boolOneBs 0 (by decide))
    (by decide)
#guard (runSafeWith memP loadBoolInfo [0] boolOneMem loadBool_halts).1 == [1]

/-! ## 3. `Bignum.mul4x4` End-to-End Execution -/

private def mul4Code : List Instr :=
  (QbeToRB64.emit 0 ⟨3, [], [("mul4x4", 0, [i64, i64, i64], [])], []⟩
    (reifyFunc Bignum.mul4x4Fn.body)).map RB64.Instr.toFI

private def mul4P : Prog := {
  code := mul4Code.toArray
  fns := #[⟨0, 91, 3, 0, 120⟩]
  fnNames := #["mul4x4"]
}

private def mul4x4Info : FnInfo := ⟨0, 91, 3, 0, 120⟩
private def bignumList : List UInt8 :=
  List.replicate 32 0 ++ [0x39, 0x30, 0, 0, 0, 0, 0, 0] ++ List.replicate 24 0 ++
    [0x32, 0x09, 0x01, 0, 0, 0, 0, 0] ++ List.replicate 24 0
private def bignumInBs : ByteArray := ByteArray.mk bignumList.toArray
private def bignumMem : ByteArray := initMemRaw bignumInBs ByteArray.empty 0

#guard match QbeToRB64.compileModule ⟨[Bignum.mul4x4Fn], [], [], []⟩ with
  | .ok R => R.toFI == mul4P
  | .error _ => false

private theorem mul4_find : mul4P.findFn "mul4x4" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

private def mul4MidFrame : List UInt64 :=
  [0, 32, 64, 12345, 40, 0, 48, 0, 56, 0, 67890, 72, 0, 80, 0, 88, 0, 838102050] ++
    List.replicate 102 0

private def mul4Mid : StateBs := ⟨45, mul4MidFrame, 0, bignumList, []⟩

private theorem mul4x4_run_ok :
    runBs mul4P 92 ⟨0, AVM.initFrame 120 [0, 32, 64], 0, bignumList, []⟩ = true := by
  exact runBs_of_check mul4P 45 47 _ mul4Mid (by decide) (by decide)

private theorem mul4x4_halts :
    VM.SafeHalts mul4P (initVMState mul4x4Info [0, 32, 64] bignumMem) :=
  halts_of_runBs mul4P "mul4x4" 0 mul4x4Info [0, 32, 64] bignumList bignumMem 92
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    mul4_find (by decide) (by decide) (initMemRaw_lt_usize _ 0 (by decide))
    (by simpa [bignumMem, bignumInBs] using initMemRaw_refines_bs bignumInBs 0 (by decide))
    mul4x4_run_ok

#guard
  let res := runSafeWith mul4P mul4x4Info [0, 32, 64] bignumMem mul4x4_halts
  res.1 == [] && ld8Spec res.2 0 == 12345 * 67890 && ld8Spec res.2 8 == 0 &&
    ld8Spec res.2 16 == 0 && ld8Spec res.2 24 == 0

#guard
  [0, 1, 16, 17, 62, 256, 257, 300].all fun n : UInt16 =>
    let ba := Frame.initRegs n
    ba.size == n.toNat * 8 && ba == zeroBytes (n.toNat * 8)

/-! ## 4. Axiom Cleanliness Check (`<= std3`) -/

/-- info: 'LeanQbe.T.FastInterp.vm_refines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.vm_refines

/-- info: 'LeanQbe.T.FastInterp.stepSafe_eq_dstep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepSafe_eq_dstep

/-- info: 'LeanQbe.T.FastInterp.stepSafe_sim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepSafe_sim

#assert_std3 LeanQbe.T.FastInterp.Frame.initRegs_eq_zeroBytes

/-- info: 'LeanQbe.T.FastInterp.Frame.get_set_same' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Frame.get_set_same

/-- info: 'LeanQbe.T.FastInterp.Frame.get_set_other' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Frame.get_set_other

/-- info: 'LeanQbe.T.FastInterp.VM.runSafe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.VM.runSafe

/-- info: 'LeanQbe.T.FastInterp.stateRel_of_init' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stateRel_of_init

end LeanQbeTest.T.FastInterp.VM.CorpusBignum
