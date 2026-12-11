/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.PrintQbe
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.FuseLemmas
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Module
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.PrintQbe
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas

/-!
# Indirect `callTable` FastInterp (`opcode 131`) & `PrintC`/`PrintCpp`/`PrintQbe` Tests (`IC-3`)

End-to-end verification and execution tests for `IC-3`:
1. `callTableDemoMod` covering 0-arg, multi-arg, void-return (with memory side-effects),
   1-return, multi-return, immediate-index, variable-index, nested/chained `callTable`,
   deduplicated `CallTableKey`, and empty-table trapping.
2. `FastInterp` full pipeline (`compile`, `compileFlat`, `slotAlloc`, `fuse`, `packProg`,
   `checkPacked`): verifies opcode `131` (`callTableOpcode`) emission, negative forgery rejection
   on mutated `pp.callTables`, cold-path `255` fallback (`slot ≥ 256`), OOB trapping in `AVM`,
   and bit-exact parity across `AVM.run`, `VM.runSafe`, and `runPackedSafe`.
3. `PrintC.ppTModule`, `PrintC.ppTHeader`, `PrintCpp.ppTModule`, and `PrintQbe.module` emission
   checks for `callTable`.
4. Strict `<= std3` axiom audit on `FastInterp.compile_sound` and `Pack64VM.runPackedSafe_sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CallTableFastInterpPrintCTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Demo `callTable` Module -/

private meta def zeroTbl : CallTable := ⟨"zero_tbl", ["ct_zero_a", "ct_zero_b"]⟩
private meta def arithTbl : CallTable := ⟨"arith_tbl", ["ct_add", "ct_sub", "ct_xor"]⟩
private meta def pairTbl : CallTable := ⟨"pair_tbl", ["ct_swap", "ct_sumdiff"]⟩
private meta def voidTbl : CallTable := ⟨"void_tbl", ["ct_store_a", "ct_store_b"]⟩
private meta def emptyTbl : CallTable := ⟨"empty_tbl", []⟩

private meta def ctZeroA : Func [] [i64] :=
  fun _ _ _ => .ret (.imm 1001#64, ())

private meta def ctZeroB : Func [] [i64] :=
  fun _ _ _ => .ret (.imm 2002#64, ())

private meta def ctAdd : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ ⟨.add i64, (.var a, .var b, ())⟩ fun (r, ()) => .ret (.var r, ())

private meta def ctSub : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ ⟨.sub i64, (.var a, .var b, ())⟩ fun (r, ()) => .ret (.var r, ())

private meta def ctXor : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ ⟨.xor i64, (.var a, .var b, ())⟩ fun (r, ()) => .ret (.var r, ())

private meta def ctSwap : Func [i64, i64] [i64, i64] :=
  fun _ _ (a, b, ()) => .ret (.var b, .var a, ())

private meta def ctSumDiff : Func [i64, i64] [i64, i64] :=
  fun _ _ (a, b, ()) =>
    .let_ ⟨.add i64, (.var a, .var b, ())⟩ fun (s, ()) =>
    .let_ ⟨.sub i64, (.var a, .var b, ())⟩ fun (d, ()) =>
    .ret (.var s, .var d, ())

private meta def ctStoreA : Func [i64, i64] [] :=
  fun _ _ (p, v, ()) =>
    .let_ ⟨.add i64, (.var v, .imm 10#64, ())⟩ fun (w, ()) =>
    .store (t := i64) (.var w) (.var p) (.ret ())

private meta def ctStoreB : Func [i64, i64] [] :=
  fun _ _ (p, v, ()) =>
    .let_ ⟨.mul i64, (.var v, .imm 3#64, ())⟩ fun (w, ()) =>
    .store (t := i64) (.var w) (.var p) (.ret ())

private meta def dispatchZero : Func [i32] [i64] :=
  fun _ _ (tag, ()) =>
    .callTable zeroTbl (as := []) (bs := [i64]) (.var tag) ()
      fun (r, ()) => .ret (.var r, ())

private meta def dispatchArith : Func [i32, i64, i64] [i64] :=
  fun _ _ (tag, a, b, ()) =>
    .callTable arithTbl (as := [i64, i64]) (bs := [i64]) (.var tag) (.var a, .var b, ())
      fun (r, ()) => .ret (.var r, ())

private meta def dispatchArithImm : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .callTable arithTbl (as := [i64, i64]) (bs := [i64]) (.imm 1#32) (.var a, .var b, ())
      fun (r, ()) => .ret (.var r, ())

private meta def dispatchPair : Func [i32, i64, i64] [i64, i64] :=
  fun _ _ (tag, a, b, ()) =>
    .callTable pairTbl (as := [i64, i64]) (bs := [i64, i64]) (.var tag) (.var a, .var b, ())
      fun (r0, r1, ()) => .ret (.var r0, .var r1, ())

private meta def dispatchVoid : Func [i32, i64, i64] [i64] :=
  fun _ _ (tag, p, v, ()) =>
    .callTable voidTbl (as := [i64, i64]) (bs := []) (.var tag) (.var p, .var v, ())
      fun () => .load i64 (.var p) fun out => .ret (.var out, ())

private meta def dispatchNested : Func [i32, i32, i64, i64] [i64] :=
  fun _ _ (t1, t2, a, b, ()) =>
    .callTable arithTbl (as := [i64, i64]) (bs := [i64]) (.var t1) (.var a, .var b, ())
      fun (mid, ()) =>
    .callTable pairTbl (as := [i64, i64]) (bs := [i64, i64]) (.var t2) (.var mid, .var b, ())
      fun (p0, p1, ()) =>
    .let_ ⟨.add i64, (.var p0, .var p1, ())⟩ fun (res, ()) =>
    .ret (.var res, ())

private meta def dispatchEmpty : Func [i32] [i64] :=
  fun _ _ (tag, ()) =>
    .callTable emptyTbl (as := []) (bs := [i64]) (.var tag) ()
      fun (r, ()) => .ret (.var r, ())

private meta def callTableDemoMod : Module :=
  { fns :=
    [ ⟨"ct_zero_a", [], [i64], ctZeroA⟩
    , ⟨"ct_zero_b", [], [i64], ctZeroB⟩
    , ⟨"ct_add", [i64, i64], [i64], ctAdd⟩
    , ⟨"ct_sub", [i64, i64], [i64], ctSub⟩
    , ⟨"ct_xor", [i64, i64], [i64], ctXor⟩
    , ⟨"ct_swap", [i64, i64], [i64, i64], ctSwap⟩
    , ⟨"ct_sumdiff", [i64, i64], [i64, i64], ctSumDiff⟩
    , ⟨"ct_store_a", [i64, i64], [], ctStoreA⟩
    , ⟨"ct_store_b", [i64, i64], [], ctStoreB⟩
    , ⟨"dispatch_zero", [i32], [i64], dispatchZero⟩
    , ⟨"dispatch_arith", [i32, i64, i64], [i64], dispatchArith⟩
    , ⟨"dispatch_arith_imm", [i64, i64], [i64], dispatchArithImm⟩
    , ⟨"dispatch_pair", [i32, i64, i64], [i64, i64], dispatchPair⟩
    , ⟨"dispatch_void", [i32, i64, i64], [i64], dispatchVoid⟩
    , ⟨"dispatch_nested", [i32, i32, i64, i64], [i64], dispatchNested⟩
    , ⟨"dispatch_empty", [i32], [i64], dispatchEmpty⟩
    ] }

private meta def callTableQbeMod : Module :=
  { fns :=
    [ ⟨"ct_zero_a", [], [i64], ctZeroA⟩
    , ⟨"ct_zero_b", [], [i64], ctZeroB⟩
    , ⟨"ct_add", [i64, i64], [i64], ctAdd⟩
    , ⟨"ct_sub", [i64, i64], [i64], ctSub⟩
    , ⟨"ct_xor", [i64, i64], [i64], ctXor⟩
    , ⟨"ct_store_a", [i64, i64], [], ctStoreA⟩
    , ⟨"ct_store_b", [i64, i64], [], ctStoreB⟩
    , ⟨"dispatch_zero", [i32], [i64], dispatchZero⟩
    , ⟨"dispatch_arith", [i32, i64, i64], [i64], dispatchArith⟩
    , ⟨"dispatch_arith_imm", [i64, i64], [i64], dispatchArithImm⟩
    , ⟨"dispatch_void", [i32, i64, i64], [i64], dispatchVoid⟩
    , ⟨"dispatch_empty", [i32], [i64], dispatchEmpty⟩
    ] }

/-! ## 2. Helpers: `MemRefines` & Verified `runPackedSafe` vs `VM.runSafe` vs `AVM.run` -/

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by
    simp only [hp]; rfl
  exact heq.trans hget

private meta def countOpcodeByte (pp : PackedProg) (op : UInt8) : Nat := Id.run do
  let n := pp.words.size / 8
  let mut cnt := 0
  for i in [:n] do
    if pp.words[i * 8]! == op then
      cnt := cnt + 1
  return cnt

private meta def runAllThree (P : Prog) (pp : PackedProg) (entry : String)
    (args : List UInt64) (mem : ByteArray) (fuel : Nat := 1000) :
    Option (List UInt64 × ByteArray) :=
  if hwf : P.wf = true then
    if hcl : progClosed P = true then
      if hchk : checkPacked P pp = true then
        if hmem : mem.size < USize.size then
          match hfind : P.findFn entry with
          | none => none
          | some idx =>
            match hfn : P.fns[idx]? with
            | none => none
            | some fn =>
              if hargs : args.length ≤ fn.arity.toNat then
                let m0 := mem.data.toList.At 0#64
                let a0 := AVM.init P entry args m0
                match hrun : AVM.run P fuel a0 with
                | .done rs _ =>
                  have hcl' : P.closed = true := (progClosed_eq_closed P).symm.trans hcl
                  have hrel : StateRel P a0 (initVMState fn args mem) :=
                    stateRel_of_init hwf hcl' hfind hfn hargs hmem (memRefines_at0 mem hmem)
                  have hs : VM.SafeHalts P (initVMState fn args mem) :=
                    (vm_refines hwf hrel hrun).choose
                  let s0 := initVMState fn args mem
                  let (rsPack, memPack) :=
                    runPackedSafe P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
                  let (rsVm, memVm) :=
                    VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
                  if rsPack == rs && rsVm == rs && memPack == memVm then
                    some (rsPack, memPack)
                  else
                    none
                | _ => none
              else none
        else none
      else none
    else none
  else none

private meta def checkRet (P : Prog) (pp : PackedProg) (entry : String)
    (args : List UInt64) (expected : List UInt64) (memSz : Nat := 64) : Bool :=
  let mem0 := ByteArray.mk (Array.replicate memSz 0)
  match runAllThree P pp entry args mem0 with
  | some (rs, _) => rs == expected
  | none => false

private meta def checkTrap (P : Prog) (entry : String) (args : List UInt64) : Bool :=
  match AVM.run P 1000 (AVM.init P entry args ∅) with
  | .trap => true
  | _ => false

/-! ## 3. FastInterp End-to-End Pipeline & Opcode `131` Execution Tests -/

private meta def testFastInterpCallTablePipeline : Bool :=
  match FastInterp.compile callTableDemoMod with
  | .error _ => false
  | .ok P =>
    let Psa := FastInterp.slotAlloc P
    let Pf := FastInterp.fuse Psa
    let ppRaw := packProg P
    let ppOpt := packProg Pf
    let badCt : PackedProg := { ppOpt with callTables := #[] }
    let okMeta :=
      P.wf && progClosed P && P.callTables.size == 5 &&
      Psa.wf && progClosed Psa && Psa.callTables == P.callTables &&
      Pf.wf && progClosed Pf && Pf.callTables == P.callTables &&
      checkPacked P ppRaw && checkPacked Pf ppOpt &&
      !checkPacked Pf badCt &&
      countOpcodeByte ppRaw callTableOpcode == 8 &&
      countOpcodeByte ppOpt callTableOpcode == 8 &&
      ppOpt.dirtyOk
    let runSuite (Q : Prog) (qp : PackedProg) : Bool :=
      checkRet Q qp "dispatch_zero" [0] [1001] &&
      checkRet Q qp "dispatch_zero" [1] [2002] &&
      checkRet Q qp "dispatch_arith" [0, 30, 12] [42] &&
      checkRet Q qp "dispatch_arith" [1, 30, 12] [18] &&
      checkRet Q qp "dispatch_arith" [2, 0xaa, 0x0f] [0xa5] &&
      checkRet Q qp "dispatch_arith_imm" [50, 8] [42] &&
      checkRet Q qp "dispatch_pair" [0, 7, 99] [99, 7] &&
      checkRet Q qp "dispatch_pair" [1, 50, 8] [58, 42] &&
      checkRet Q qp "dispatch_void" [0, 16, 32] [42] &&
      checkRet Q qp "dispatch_void" [1, 16, 14] [42] &&
      checkRet Q qp "dispatch_nested" [0, 0, 10, 5] [20] &&
      checkRet Q qp "dispatch_nested" [0, 1, 10, 5] [30] &&
      checkRet Q qp "dispatch_nested" [1, 1, 50, 7] [86] &&
      checkRet Q qp "dispatch_nested" [2, 0, 0xff, 0x0f] [0xff] &&
      checkTrap Q "dispatch_zero" [2] &&
      checkTrap Q "dispatch_arith" [3, 1, 2] &&
      checkTrap Q "dispatch_arith" [0xffffffff, 1, 2] &&
      checkTrap Q "dispatch_empty" [0]
    okMeta && runSuite P ppRaw && runSuite Pf ppOpt

/-- info: true -/
#guard_msgs in #eval testFastInterpCallTablePipeline

/-! ## 4. Cold-Path (`255`) Fallback Test for `.callTable` (`idxSlot ≥ 256`) -/

private meta def testCallTableColdFallback : Bool :=
  -- `idxSlot = 260 >= 256` forces `encodeOne` to emit cold escape `255` instead of `131`.
  let P : Prog := {
    code := #[
      .addI 0 0 100 0xffffffffffffffff,           -- fn 0 (`f0`): x + 100
      .ret 0,
      .addI 0 0 200 0xffffffffffffffff,           -- fn 1 (`f1`): x + 200
      .ret 0,
      .mov 260 0,                                 -- fn 2 (`entry`): slot 260 := tag
      .callTable 0 260 1 2 1 1,                   -- cold escape `255` (`260 >= 256`)
      .ret 2
    ]
    fns := #[⟨0, 2, 1, 1, 2⟩, ⟨2, 2, 1, 1, 2⟩, ⟨4, 3, 2, 1, 262⟩]
    fnNames := #["f0", "f1", "entry"]
    callTables := #[#[0, 1]] }
  let pp := packProg P
  checkPacked P pp &&
    countOpcodeByte pp callTableOpcode == 0 &&
    countOpcodeByte pp 255 == 2 &&
    pp.cold.any (fun | .callTable _ 260 _ _ _ _ => true | _ => false) &&
    checkRet P pp "entry" [0, 5] [105] &&
    checkRet P pp "entry" [1, 5] [205] &&
    checkTrap P "entry" [2, 5]

/-- info: true -/
#guard_msgs in #eval testCallTableColdFallback

/-! ## 5. `PrintC`, `PrintCpp`, & `PrintQbe` Emission Checks -/

private meta def hasSub (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private meta def testPrintersEmitCallTable : Bool :=
  let cOk := match PrintC.ppTModule callTableDemoMod, PrintC.ppTHeader callTableDemoMod with
    | .ok cSrc, .ok hSrc =>
      hasSub cSrc "static const" &&
      hasSub cSrc "TQBE_C_UB(\"callTable out of bounds\")" &&
      hasSub cSrc "dispatch_nested" &&
      hasSub hSrc "dispatch_arith"
    | _, _ => false
  let cppOk := match PrintCpp.ppTModule callTableDemoMod with
    | .ok cppSrc =>
      hasSub cppSrc "using _ct_fn =" &&
      hasSub cppSrc "TQBE_UB(\"callTable out of bounds\")"
    | .error _ => false
  let qbeOk := match PrintQbe.module callTableQbeMod with
    | .ok qbeSrc =>
      hasSub qbeSrc "export function l $dispatch_arith" &&
      hasSub qbeSrc "call $ct_add" &&
      hasSub qbeSrc "hlt"
    | .error _ => false
  cOk && cppOk && qbeOk

/-- info: true -/
#guard_msgs in #eval testPrintersEmitCallTable

/-! ## 6. Strict `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.FastInterp.compile_sound
#assert_std3 LeanQbe.T.FastInterp.fuse_sound

/-- info:
'LeanQbe.T.FastInterp.slotAlloc_avm_sim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.slotAlloc_avm_sim

/-- info:
'LeanQbe.T.FastInterp.compilePar_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.compilePar_eq

/-- info:
'LeanQbe.T.FastInterp.compile_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.compile_sound

/-- info:
'LeanQbe.T.FastInterp.Pack64VM.runPackedSafe_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Pack64VM.runPackedSafe_sound

/-- info:
'LeanQbe.T.FastInterp.stepPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked_sound

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe

end LeanQbeTest.T.CallTableFastInterpPrintCTest
