/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Compile
meta import Kraken.Mem
import LeanQbe.T.FastInterp.SlotAllocFastCertLemmas
import LeanQbe.T.FastInterp.SlotAllocCopyPropLemmas
import LeanQbe.T.FastInterp.SlotAllocLemmas

/-!
# FastInterp `fi11d-copyprop` Tests (`LeanQbeTest.T.FastInterpCopyPropTest`)

Fast unit, differential `AVM.run`, `Verified6` soundness, and axiom-fingerprint tests for
VM copy coalescing, multi-hop copy/constant propagation & folding, immediate/`cmpI`/`jeqI`/`jneI`
specialization, constant-branch folding, loop-safe `movI` sinking, dead-move elimination, and the
fast cert checker (`<= std3`, `0` output lines under `lake env lean`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpCopyPropTest

open LeanQbe.T
open LeanQbe.T.FastInterp

private def mask64 : UInt64 := 0xffffffffffffffff

private def countMov (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .mov _ _ => n + 1 | _ => n) 0

private def countMovI (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .movI _ _ => n + 1 | _ => n) 0

private def countAddI (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .addI .. => n + 1 | _ => n) 0

private def countMulI (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .mulI .. => n + 1 | _ => n) 0

private def countCmpI (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .cmpI .. => n + 1 | _ => n) 0

private def countJeqI (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .jeqI .. => n + 1 | _ => n) 0

private def countJmp (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .jmp _ => n + 1 | _ => n) 0

private def countZext (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .zext _ _ => n + 1 | _ => n) 0

private def countIncJlt (code : Array Instr) : Nat :=
  code.foldl (fun n ins => match ins with | .incjlt .. => n + 1 | _ => n) 0

private def runRes (P : Prog) (nm : String) (args : List UInt64)
    (m : Mem 64 := ([] : List UInt8).At 0#64) : Option (List UInt64) :=
  match AVM.run P 1000 (AVM.init P nm args m) with
  | .done vs _ => some vs
  | _ => none

/-! ## 1. VM Copy Coalescing (`copyChainProg`) -/

private def copyChainProg : Prog := {
  code := #[
    .mov 2 0,
    .mov 3 2,
    .addM 4 3 1 mask64,
    .mov 5 4,
    .mov 6 5,
    .ret 6
  ]
  fns := #[⟨0, 6, 2, 1, 7⟩]
  fnNames := #["copy_chain"]
}

#guard
  let sa := FastInterp.slotAlloc copyChainProg
  let saf := FastInterp.fuse sa
  let cases : List (UInt64 × UInt64 × UInt64) :=
    [ (0, 0, 0),
      (13, 29, 42),
      (0xffffffffffffffff, 1, 0),
      (0x123456789abcdef0, 0x1111, 0x123456789abcf001) ]
  sa.wf && sa.closed &&
  countMov sa.code == 0 &&
  sa.code.size < copyChainProg.code.size &&
  sa.fns[0]!.numSlots < copyChainProg.fns[0]!.numSlots &&
  cases.all fun (a, b, exp) =>
    runRes copyChainProg "copy_chain" [a, b] == some [exp] &&
    runRes sa "copy_chain" [a, b] == some [exp] &&
    runRes saf "copy_chain" [a, b] == some [exp]

/-! ## 2. Forward Constant Propagation & Folding (`constFoldProg`) -/

private def constFoldProg : Prog := {
  code := #[
    .movI 2 7,
    .movI 3 5,
    .addM 4 2 3 mask64,
    .mulM 5 4 2 mask64,
    .subI 6 5 4 mask64,
    .and 7 6 0,
    .xorI 8 2 3,
    .addM 9 7 8 mask64,
    .ret 9
  ]
  fns := #[⟨0, 9, 1, 1, 10⟩]
  fnNames := #["const_fold"]
}

#guard
  let sa := FastInterp.slotAlloc constFoldProg
  let saf := FastInterp.fuse sa
  let inputs : List UInt64 := [0, 0x55, 0xff, 0xffffffffffffffff]
  sa.wf && sa.closed &&
  sa.code.size == 3 &&
  countMov sa.code == 0 &&
  countMovI sa.code == 0 &&
  inputs.all fun x =>
    let exp := (x &&& 80) + 4
    runRes constFoldProg "const_fold" [x] == some [exp] &&
    runRes sa "const_fold" [x] == some [exp] &&
    runRes saf "const_fold" [x] == some [exp]

/-! ## 3. Immediate, `cmpI`, `jeqI`, `jneI`, & `select` Specialization (`immSpecProg`) -/

private def immSpecProg : Prog := {
  code := #[
    .movI 2 10,
    .addM 3 2 0 mask64,
    .mulM 4 3 2 mask64,
    .movI 5 3,
    .cmp 0 6 5 0 0,
    .jeq 5 0 8,
    .jne 5 0 10,
    .ret 4,
    .addI 7 4 100 mask64,
    .ret 7,
    .select 8 6 2 4,
    .ret 8
  ]
  fns := #[⟨0, 12, 1, 1, 9⟩]
  fnNames := #["imm_spec"]
}

#guard
  let sa := FastInterp.slotAlloc immSpecProg
  let saf := FastInterp.fuse sa
  let inputs : List UInt64 := [0, 3, 7, 0xffffffffffffffff]
  sa.wf && sa.closed &&
  countAddI sa.code ≥ 1 &&
  countMulI sa.code ≥ 1 &&
  countCmpI sa.code ≥ 1 &&
  countJeqI sa.code ≥ 1 &&
  inputs.all fun x =>
    let r0 := runRes immSpecProg "imm_spec" [x]
    r0.isSome &&
    runRes sa "imm_spec" [x] == r0 &&
    runRes saf "imm_spec" [x] == r0

/-! ## 4. Constant / Dead Branch Folding (`constBranchFoldProg`) -/

private def constBranchFoldProg : Prog := {
  code := #[
    .movI 2 1,
    .movI 3 1,
    .jnz 2 4,
    .ret 0,
    .jeq 2 3 6,
    .ret 0,
    .addI 4 0 42 mask64,
    .ret 4
  ]
  fns := #[⟨0, 8, 1, 1, 5⟩]
  fnNames := #["const_br"]
}

#guard
  let sa := FastInterp.slotAlloc constBranchFoldProg
  let saf := FastInterp.fuse sa
  let inputs : List UInt64 := [0, 7, 100, 0xffffffffffffffff]
  sa.wf && sa.closed &&
  countJmp sa.code ≥ 1 &&
  sa.code.size ≤ constBranchFoldProg.code.size &&
  inputs.all fun x =>
    runRes constBranchFoldProg "const_br" [x] == some [x + 42] &&
    runRes sa "const_br" [x] == some [x + 42] &&
    runRes saf "const_br" [x] == some [x + 42]

/-! ## 5. Loop-Safe `movI` Sinking, Constant Pooling, & `incjlt` Synergy -/

private def movISinkLoopProg : Prog := {
  code := #[
    .movI 2 10,
    .movI 3 0,
    .movI 4 0,
    .movI 5 20,
    .jult 3 0 6,
    .ret 4,
    .movI 6 10,
    .addM 7 4 6 mask64,
    .addM 8 7 5 mask64,
    .addM 4 8 2 mask64,
    .addI 3 3 1 mask64,
    .jult 3 0 6,
    .ret 4
  ]
  fns := #[⟨0, 13, 1, 1, 9⟩]
  fnNames := #["movi_loop"]
}

private def copyLoopFn : Fn :=
  ⟨"copy_loop", [i64], [i64],
    fun _ _ (lim, ()) =>
      .group (sig := [[i64, i64]])
        (fun (lp, ()) =>
          .cons (fun (i, acc, ()) =>
            .let_ (op1 (.copy i64) (.var i)) fun (ic, ()) =>
            .let_ (op1 (.trunc 64 32) (.var ic)) fun (iw, ()) =>
            .let_ (op1 (.zext 32 64) (.var iw)) fun (iz, ()) =>
            .let_ (op2 (.add i64) (.var iz) (.imm 3)) fun (v, ()) =>
            .let_ (op2 (.add i64) (.var acc) (.var v)) fun (acc', ()) =>
            .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
            .let_ (op2 (.ult i64) (.var iNext) (.var lim)) fun (cont, ()) =>
            .jnz (.var cont)
              (.jump lp (.var iNext, .var acc', ()))
              (.ret (.var acc', ())))
          .nil)
        (fun (lp, ()) =>
          .let_ (op2 (.sub i64) (.var lim) (.var lim)) fun (z0, ()) =>
          .jump lp (.var z0, .var z0, ()))⟩

private def copyLoopMod : Module := ⟨[copyLoopFn], [], [], []⟩

#guard
  let sa := FastInterp.slotAlloc movISinkLoopProg
  let saf := FastInterp.fuse sa
  let loopOk :=
    sa.wf && sa.closed &&
    countMovI sa.code ≤ countMovI movISinkLoopProg.code &&
    [0, 1, 5, 12].all fun n =>
      runRes movISinkLoopProg "movi_loop" [n] == some [n * 40] &&
      runRes sa "movi_loop" [n] == some [n * 40] &&
      runRes saf "movi_loop" [n] == some [n * 40]
  match FastInterp.compile copyLoopMod with
  | .ok pRaw =>
    let pSa := FastInterp.slotAlloc pRaw
    let pSaF := FastInterp.fuse pSa
    loopOk &&
    pSa.wf && pSa.closed &&
    countZext pSa.code == 0 &&
    countMov pSa.code ≤ countMov pRaw.code &&
    countIncJlt pSaF.code == 1 &&
    [1, 4, 9].all fun n =>
      let exp : UInt64 := n * (n - 1) / 2 + 3 * n
      runRes pRaw "copy_loop" [n] == some [exp] &&
      runRes pSa "copy_loop" [n] == some [exp] &&
      runRes pSaF "copy_loop" [n] == some [exp] &&
      runRes pSaF "copy_loop" [0] == runRes pRaw "copy_loop" [0]
  | .error _ => false

/-! ## 6. FI-7 Extended Folding, Branch Folding, Multi-Hop Copy-Prop & Dead-Move Tests -/

private def extConstFoldProg : Prog := {
  code := #[
    .movI 1 0xff,
    .movI 2 4,
    .movI 3 0x12345678,
    .sext 4 1 56 mask64,
    .clz 5 1 56,
    .ctz 6 2 8,
    .popcnt 7 1,
    .bswap 8 3 32,
    .ashrI 9 4 4 0 mask64,
    .rotlI 10 1 2 8 0xff,
    .rotrI 11 1 2 8 0xff,
    .cmp 6 12 4 2 0,
    .cmpI 8 13 4 10 0,
    .udiv 14 3 2,
    .sdiv 15 4 2 0 mask64,
    .subM 16 0 0 mask64,
    .udiv0 17 0 16,
    .sdiv0 18 0 16 0 mask64,
    .xor 19 0 0,
    .cmp 7 20 0 0 0,
    .cmp 6 21 0 0 0,
    .select 22 0 4 4,
    .and 23 0 16,
    .orI 24 0 mask64,
    .shlM 25 16 0 64 mask64,
    .lshr 26 16 0 64,
    .addM 27 4 5 mask64,
    .addM 27 27 6 mask64,
    .addM 27 27 7 mask64,
    .addM 27 27 8 mask64,
    .addM 27 27 9 mask64,
    .addM 27 27 10 mask64,
    .addM 27 27 11 mask64,
    .addM 27 27 12 mask64,
    .addM 27 27 13 mask64,
    .addM 27 27 14 mask64,
    .addM 27 27 15 mask64,
    .addM 27 27 17 mask64,
    .addM 27 27 18 mask64,
    .addM 27 27 19 mask64,
    .addM 27 27 20 mask64,
    .addM 27 27 21 mask64,
    .addM 27 27 22 mask64,
    .addM 27 27 23 mask64,
    .addM 27 27 24 mask64,
    .addM 27 27 25 mask64,
    .addM 27 27 26 mask64,
    .ret 27
  ]
  fns := #[⟨0, 48, 1, 1, 28⟩]
  fnNames := #["ext_cfold"]
}

#guard
  let sa := FastInterp.slotAlloc extConstFoldProg
  let saf := FastInterp.fuse sa
  let inputs : List UInt64 := [0, 1, 42, 0xffffffffffffffff]
  sa.wf && sa.closed &&
  countMov sa.code == 0 &&
  sa.code.size ≤ 6 &&
  inputs.all fun x =>
    let r0 := runRes extConstFoldProg "ext_cfold" [x]
    r0.isSome &&
    runRes sa "ext_cfold" [x] == r0 &&
    runRes saf "ext_cfold" [x] == r0

private def extBranchFoldProg : Prog := {
  code := #[
    .movI 1 0xfb,
    .mov 2 1,
    .mov 3 2,
    .jsgt8 3 5,
    .jslt8 3 6,
    .ret 0,
    .jtst 0 0 8,
    .jntst 0 0 9,
    .ret 0,
    .jeq 0 0 11,
    .ret 0,
    .jne 0 0 13,
    .jult 0 0 13,
    .juge 0 0 15,
    .ret 0,
    .sext 4 3 56 mask64,
    .cmpI 6 5 0 10 0,
    .addM 6 0 4 mask64,
    .addM 7 6 5 mask64,
    .ret 7
  ]
  fns := #[⟨0, 20, 1, 1, 8⟩]
  fnNames := #["ext_brfold"]
}

#guard
  let sa := FastInterp.slotAlloc extBranchFoldProg
  let saf := FastInterp.fuse sa
  let inputs : List UInt64 := [0, 1, 9, 10, 0xffffffffffffffff]
  sa.wf && sa.closed &&
  countMov sa.code == 0 &&
  countJmp sa.code ≥ 3 &&
  inputs.all fun x =>
    let r0 := runRes extBranchFoldProg "ext_brfold" [x]
    r0.isSome &&
    runRes sa "ext_brfold" [x] == r0 &&
    runRes saf "ext_brfold" [x] == r0

#guard
  let srcSlice : Array Instr := #[
    .movI 1 42,
    .mov 2 1,
    .mov 3 2,
    .mov 4 3,
    .addM 4 4 0 mask64,
    .ret 4
  ]
  let pre : Array Instr := #[
    .movI 1 42,
    .mov 2 1,
    .mov 3 2,
    .movI 3 42,
    .addI 1 0 42 mask64,
    .ret 1
  ]
  let fn : FnInfo := ⟨0, 6, 1, 1, 5⟩
  let fn' : FnInfo := ⟨0, 6, 1, 1, 5⟩
  let liveIn : Array (Array Bool) := #[
    #[true, false, false, false, false],
    #[true, true, false, false, false],
    #[true, false, true, false, false],
    #[true, false, false, true, false],
    #[true, false, false, false, true],
    #[false, false, false, false, true]
  ]
  let cmap : Array (Array Slot) := #[
    #[0, 1, 2, 3, 4],
    #[0, 1, 2, 3, 4],
    #[0, 1, 2, 3, 4],
    #[0, 1, 2, 3, 1],
    #[0, 1, 2, 3, 1],
    #[0, 1, 2, 3, 1]
  ]
  let pcMap : Array Nat := #[0, 1, 2, 3, 3, 5]
  let cert := computeCopyPropCert #[fn] fn fn' srcSlice pre liveIn cmap pcMap
  let okFast := checkCopyPropCertFast #[fn] fn fn' srcSlice pre liveIn cmap pcMap cert
  let p0 : Prog := { code := srcSlice, fns := #[fn], fnNames := #["mh"] }
  let p1 : Prog := { code := pre, fns := #[fn'], fnNames := #["mh"] }
  okFast &&
  [0, 7, 0xffffffffffffffff].all fun x =>
    runRes p0 "mh" [x] == runRes p1 "mh" [x]

#guard
  let selfMovProg : Prog := {
    code := #[
      .movI 1 11,
      .mov 2 1,
      .mov 3 2,
      .mov 1 1,
      .movI 1 11,
      .addM 4 3 0 mask64,
      .ret 4
    ]
    fns := #[⟨0, 7, 1, 1, 5⟩]
    fnNames := #["self_mov"]
  }
  let sa := FastInterp.slotAlloc selfMovProg
  let saf := FastInterp.fuse sa
  sa.wf && sa.closed &&
  countMov sa.code == 0 &&
  countMovI sa.code == 0 &&
  countAddI sa.code == 1 &&
  [0, 5, 0xfffffffffffffffe].all fun x =>
    runRes selfMovProg "self_mov" [x] == some [x + 11] &&
    runRes sa "self_mov" [x] == some [x + 11] &&
    runRes saf "self_mov" [x] == some [x + 11]

/-! ## 7. Parametric `Verified6.slotAlloc.fuse.pack64` Soundness & Axiom Audit -/

/--
info: 'LeanQbe.T.FastInterp.checkCopyPropCertFast_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkCopyPropCertFast_sound

/--
info: 'LeanQbe.T.FastInterp.cert_check_of_ctx'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.cert_check_of_ctx

/--
info: 'LeanQbe.T.FastInterp.stepMovIPrefix_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepMovIPrefix_sound

/--
info: 'LeanQbe.T.FastInterp.evalConstInstr_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.evalConstInstr_spec

/--
info: 'LeanQbe.T.FastInterp.constBranchDir_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.constBranchDir_spec

/--
info: 'LeanQbe.T.FastInterp.checkFnSlotAlloc_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkFnSlotAlloc_sound

/--
info: 'LeanQbe.T.FastInterp.slotAlloc_avm_sim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.slotAlloc_avm_sim

/--
info: 'LeanQbe.T.FastInterp.VerifiedProg.slotAlloc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.VerifiedProg.slotAlloc

/--
info: 'LeanQbe.T.FastInterp.Verified6.slotAlloc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Verified6.slotAlloc

end LeanQbeTest.T.FastInterpCopyPropTest

section Verified6Sound

open LeanQbe.T
open LeanQbe.T.FastInterp

/-- Instantiating `Verified6.slotAlloc.fuse.pack64` preserves the verified postcondition. -/
private theorem saPost (V : Verified6) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let Vsf := V.slotAlloc.fuse
    let rc := runFastInterpPackedRc Vsf Vsf.pack64 bs1 bs2 n hPre hFit
    ∃ (mem' : ByteArray) (m' : Mem 64),
      mem'.size = bs1.size + bs2.size + n ∧ MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n rc.toBitVec m' :=
  runFastInterpPackedRc_post V.slotAlloc.fuse V.slotAlloc.fuse.pack64 bs1 bs2 n hPre hFit

/--
info: '_private.LeanQbeTest.T.FastInterpCopyPropTest.0.saPost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms saPost

end Verified6Sound
