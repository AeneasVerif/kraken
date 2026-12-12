/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.Rodata
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.RelocBase
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocLockstepRo
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave `FN-1` `Det`/`Reloc` Uniform IR Closure Tests (`DetRelocFnPtrTest`)

M6 private-import leaf test verifying (`<= std3`, `#assert_std3`):
1. `OpDet.opsDetCore` accepts `.fnAddr`, `.callInd`, `.roAddr`, AND `.stackalloc`.
2. `Module.relocCheckRo` + `Module.relocCheckRo_lockstep` certifies:
   - `.fnAddr` + `.callInd` (typed `RKind.codePtr`),
   - `.roAddr` loading an 8-byte `CellKind.codePtr` slot from a read-only `.data.rel.ro` struct
     and dispatching through `.callInd`,
   - nullable `RKind.optCodePtr` with `== 0` / `!= 0` `BranchRef.codePtrNonNull` refinement,
   - non-escaping lexical `.stackalloc` with local store/load and scalar return.
3. Negative soundness gates:
   - Pointer bit-inspection / arithmetic on `codePtr` (`<u`, `+`) is **rejected** (`false`).
   - Storing into a `readOnlyRegions` `.rodata`/`.data.rel.ro` address is **rejected** (`false`).
   - Escaping a `.stackalloc` pointer via `.ret` is **rejected** (`false`).
4. Lock-step `FnRelocLockstepRo` theorem extracted from `Module.relocCheckRo_lockstep` with
   strictly `<= std3` axioms.
-/

set_option autoImplicit false

open LeanQbe.T

namespace LeanQbeTest.T.DetRelocFnPtrTest

/-! ## 1. Test IR Functions -/

/-- Pure scalar leaf `inc10(x) = x + 10`. -/
def inc10Body : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 10#64)) fun (r, ()) =>
    .ret (.var r, ())

/-- Direct `.fnAddr` + `.callInd` dispatch. -/
def fnAddrCallBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .fnAddr "inc10" fun fp =>
    .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Loads 8-byte `CellKind.codePtr` from `.data.rel.ro` descriptor `k_vtable` at offset `0` and
invokes it via `.callInd`. -/
def roVtableCallBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .roAddr "k_vtable" fun tbl =>
    .load i64 (.var tbl) fun fp =>
    .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Nullable `optCodePtr` with `!= 0` null check (`BranchRef.codePtrNonNull` refinement). -/
def optCallIndBody : Func [i64, i64] [i64] :=
  fun _ _ (fp, x, ()) =>
    .let_ (op2 (.ne i64) (.var fp) (.imm 0#64)) fun (nz, ()) =>
    .jnz (.var nz)
      (.callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
        .ret (.var r, ()))
      (.ret (.var x, ()))

/-- Lexical `.stackalloc 8 8` storing `x`, loading it back, and calling `inc10` indirectly. -/
def stackAllocFnPtrBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun sp done =>
        .store (t := i64) (.var x) (.var sp) <|
        .load i64 (.var sp) fun xv =>
        .fnAddr "inc10" fun fp =>
        .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var xv, ()) fun (r, ()) =>
        .jump done (.var r, ()))
      (fun (out, ()) => .ret (.var out, ()))

/-- Negative test 1: bit-inspecting a `codePtr` via `<u` MUST fail `relocCheckRo`. -/
def badCodePtrLtBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .fnAddr "inc10" fun fp =>
    .let_ (op2 (.ult i64) (.var fp) (.var x)) fun (c, ()) =>
    .let_ (op1 (.ofBool 64) (.var c)) fun (r, ()) =>
    .ret (.var r, ())

/-- Negative test 2: writing to read-only `.rodata` region MUST fail `relocCheckRo`. -/
def badStoreRoBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .roAddr "k_vtable" fun tbl =>
    .store (t := i64) (.var x) (.var tbl) <|
    .ret (.var x, ())

/-- Negative test 3: escaping a `.stackalloc` pointer via `.ret` MUST fail `relocCheckRo`. -/
def badEscapeStackBody : Func [i64] [i64] :=
  fun _ _ (_, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun sp done => .jump done (.var sp, ()))
      (fun (p, ()) => .ret (.var p, ()))

/-! ## 2. Relocation Configuration & Signatures -/

def scalar1Sig : RelocSig :=
  { argKinds := [.scal .any], retKinds := [.scal .any] }

def optCallSig : RelocSig :=
  { argKinds := [.optCodePtr [i64] [i64] [.scal .any] [.scal .any], .scal .any]
    retKinds := [.scal .any] }

def vtableStruct : StructDesc :=
  { size := 8
    ptrCells := Trie.empty.insert 0 (.codePtr [i64] [i64] scalar1Sig) }

def testRoCfg : RoRelocCfg :=
  { cfg := ⟨[{ alignLog2 := 3, struct? := some vtableStruct }]⟩
    roSyms := [("k_vtable", 0, 0)]
    readOnlyRegions := [0] }

def inc10Fn : Fn := ⟨"inc10", [i64], [i64], inc10Body⟩
def fnAddrCallFn : Fn := ⟨"fn_addr_call", [i64], [i64], fnAddrCallBody⟩
def roVtableCallFn : Fn := ⟨"ro_vtable_call", [i64], [i64], roVtableCallBody⟩
def optCallIndFn : Fn := ⟨"opt_call_ind", [i64, i64], [i64], optCallIndBody⟩
def stackAllocFnPtrFn : Fn := ⟨"stack_alloc_fnptr", [i64], [i64], stackAllocFnPtrBody⟩

def goodMod : Module :=
  { fns := [inc10Fn, fnAddrCallFn, roVtableCallFn, optCallIndFn, stackAllocFnPtrFn] }

def goodTbl : SigTable :=
  [ ("inc10", scalar1Sig)
  , ("fn_addr_call", scalar1Sig)
  , ("ro_vtable_call", scalar1Sig)
  , ("opt_call_ind", optCallSig)
  , ("stack_alloc_fnptr", scalar1Sig) ]

/-! ## 3. Positive Certification, Lock-Step Theorem & Negative Soundness Gates -/

theorem goodMod_opsDetCore : goodMod.opsDetCore = true := by decide

theorem goodMod_relocCheckRo :
    goodMod.relocCheckRo testRoCfg goodTbl (fun _ => Trie.empty) = true := by
  decide

theorem fnAddrCall_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod fnAddrCallFn scalar1Sig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem roVtableCall_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod roVtableCallFn scalar1Sig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem optCallInd_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod optCallIndFn optCallSig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem stackAllocFnPtr_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod stackAllocFnPtrFn scalar1Sig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem badCodePtrLt_rejected :
    badCodePtrLtBody.relocCheckRo testRoCfg goodTbl.lookup
      (goodMod.fnSigLookupOf goodTbl.lookup) Trie.empty scalar1Sig = false := by
  decide

theorem badStoreRo_rejected :
    badStoreRoBody.relocCheckRo testRoCfg goodTbl.lookup
      (goodMod.fnSigLookupOf goodTbl.lookup) Trie.empty scalar1Sig = false := by
  decide

theorem badEscapeStack_rejected :
    badEscapeStackBody.relocCheckRo testRoCfg goodTbl.lookup
      (goodMod.fnSigLookupOf goodTbl.lookup) Trie.empty scalar1Sig = false := by
  decide

#assert_std3 goodMod_opsDetCore
#assert_std3 goodMod_relocCheckRo
#assert_std3 fnAddrCall_lockstep
#assert_std3 roVtableCall_lockstep
#assert_std3 optCallInd_lockstep
#assert_std3 stackAllocFnPtr_lockstep
#assert_std3 badCodePtrLt_rejected
#assert_std3 badStoreRo_rejected
#assert_std3 badEscapeStack_rejected

end LeanQbeTest.T.DetRelocFnPtrTest
