/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Std.Containers.GenContainers
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Containers.GenContainers
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Legal
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.Std.Containers.Proofs.Cert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Legal
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.Std.Containers.Proofs.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified `C0++` Container Generator Test Suite (`C0StdContainersTest`)

End-to-end verification of `LeanQbe.T.Std.Containers`:
1. Instantiates concrete caller-buffer containers (`Vec_u32`, `Vec_u64`, `FxMap_u32_u64`,
   `FxSet_u32`, `UndoTrail_u32`) AND `C0Alloc` page-buddy-backed dynamic containers
   (`Vec_u32_Heap`, `FxMap_u32_u64_Heap`, `FxSet_u32_Heap`, `UndoTrail_u32_Heap` with RAII guards).
2. Verifies `C0++` elaboration, `Func.Wf` (`<= std3`), `c0_record_bytes!` sizes & bijections,
   acyclicity, `0` arch leaks, and `PrintC.ppTModule` / `ppTHeader`.
3. Compiles generated `PrintC` C99 modules (including live `C0Alloc` buddy linkage!) with
   `gcc -std=c99 -O2 -fsanitize=address,undefined -fno-sanitize-recover=all` in `/tmp` and
   executes randomized/exhaustive stress tests across all 4 container families.
4. Verifies `FlatInterp` bit-exact execution across caller-buffer AND `C0Alloc` heap workloads.
5. Proves formal `FrameCalc` WP specs (`<= std3`, `0` sorry, `framecalc.check true`) for `Vec_u32`
   `init`, `push`, `pop`, `get`, `set`, and `clear`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.C0StdContainersTest

open _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Containers
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: generic container tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "C0StdContainersTest leaked arch imports: {arch.toList}"

/-! ## 1. Concrete Container Instantiations (`Vec`, `FxMap`, `FxSet`, `UndoTrail`) -/

c0_vec! (wf := true, spec := true) Vec_u32 u32
c0_vec! (wf := true) Vec_u64 u64
c0_fxmap! (wf := true) FxMap_u32_u64 u32 u64
c0_fxset! (wf := true) FxSet_u32 u32
c0_undo_trail! (wf := true) UndoTrail_u32 u32

-- Also instantiate `C0Alloc`-backed dynamic-growth variants (with RAII guard header for C0++ use!)
c0_vec! (wf := true, c0alloc := true, raii := true) Vec_u32_Heap u32
c0_fxmap! (wf := true, c0alloc := true, raii := true) FxMap_u32_u64_Heap u32 u64
c0_fxset! (wf := true, c0alloc := true, raii := true) FxSet_u32_Heap u32
c0_undo_trail! (wf := true, c0alloc := true, raii := true) UndoTrail_u32_Heap u32

-- Regression coverage for S6-03 sub-word / padded slot layouts (exact LP64 sizeof + heap alloc)
c0_fxset! (wf := true, c0alloc := true) FxSet_u8_Heap u8
c0_fxmap! (wf := true, c0alloc := true) FxMap_u8_u8_Heap u8 u8
c0_fxmap! (wf := true, c0alloc := true) FxMap_u8_u32_Heap u8 u32
c0_fxmap! (wf := true, c0alloc := true) FxMap_u16_u64_Heap u16 u64
c0_fxmap! (wf := true) FxMap_u8_u64 u8 u64
c0_fxmap! (wf := true) FxMap_u64_u64 u64 u64

-- Driver C0++ module using header-emitted `Vec_u32_Raii` + RAII `Vec_u32_Raii_Guard` on `C0Heap *`
c0_vec! (c0alloc := true, raii := true, header := "vec_u32_raii.hpp") Vec_u32_Raii u32

cpp0_decl! (wf := true) vec_raii_drv "
#include \"vec_u32_raii.hpp\"

u64 sum_heap_vec_raii(Vec_u32_Raii * vp, C0Heap * h, u32 count) {
  if (!vp->init_heap(h, 4u)) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  Vec_u32_Raii_Guard guard(vp, h);
  for (u32 i = 0u; i < count; i = i + 1u) {
    if (!vp->push_heap(h, i * 3u + 1u)) {
      return 0xFFFFFFFFFFFFFFFEULL;
    }
  }
  u64 acc = 0ULL;
  for (auto x : vp->as_const_span()) {
    acc += static_cast<u64>(x);
  }
  return acc;
}
"

/-! ## 2. Structural, Layout, Acyclicity & `PrintC` Emission Checks -/

#guard Vec_u32.sizeof == 16
#guard Vec_u64.sizeof == 16
#guard FxMap_u32_u64_Slot.sizeof == 16
#guard FxMap_u32_u64.sizeof == 16
#guard FxSet_u32_Slot.sizeof == 8
#guard FxSet_u32.sizeof == 16
#guard UndoTrail_u32.sizeof == 32
#guard FxSet_u8_Heap_Slot.sizeof ==
  ({ name := "FxSet_u8_Heap", keyTy := "u8" } : FxSetConfig).slotLayout.2
#guard FxSet_u8_Heap_Slot.sizeof == 8
#guard FxMap_u8_u8_Heap_Slot.sizeof ==
  ({ name := "FxMap_u8_u8_Heap", keyTy := "u8", valTy := "u8" } : FxMapConfig).slotLayout.2
#guard FxMap_u8_u8_Heap_Slot.sizeof == 8
#guard FxMap_u8_u32_Heap_Slot.sizeof ==
  ({ name := "FxMap_u8_u32_Heap", keyTy := "u8", valTy := "u32" } : FxMapConfig).slotLayout.2
#guard FxMap_u8_u32_Heap_Slot.sizeof == 12
#guard FxMap_u16_u64_Heap_Slot.sizeof ==
  ({ name := "FxMap_u16_u64_Heap", keyTy := "u16", valTy := "u64" } : FxMapConfig).slotLayout.2
#guard FxMap_u16_u64_Heap_Slot.sizeof == 16
#guard FxMap_u8_u64_Slot.sizeof == 16
#guard FxMap_u64_u64_Slot.sizeof == 24

#guard Vec_u32_module.checkAcyclic == true
#guard Vec_u64_module.checkAcyclic == true
#guard FxMap_u32_u64_module.checkAcyclic == true
#guard FxSet_u32_module.checkAcyclic == true
#guard UndoTrail_u32_module.checkAcyclic == true

#guard Vec_u32_module.externs.isEmpty
#guard Vec_u64_module.externs.isEmpty
#guard FxMap_u32_u64_module.externs.isEmpty
#guard FxSet_u32_module.externs.isEmpty
#guard UndoTrail_u32_module.externs.isEmpty

-- Closed combined module linking all 5 caller-buffer container modules
private def allCallerBufMod : LeanQbe.T.Module :=
  { fns := Vec_u32_fns ++ Vec_u64_fns ++ FxMap_u32_u64_fns ++
           FxSet_u32_fns ++ UndoTrail_u32_fns
    externs := []
    exits := [] }

-- Closed combined module linking `C0Alloc` PageBuddy with all heap containers + RAII driver
private def allHeapAllocMod : LeanQbe.T.Module :=
  { fns := c0BuddyMod.fns ++ Vec_u32_Heap_fns ++ FxMap_u32_u64_Heap_fns ++
           FxSet_u32_Heap_fns ++ UndoTrail_u32_Heap_fns ++
           FxSet_u8_Heap_fns ++ FxMap_u8_u8_Heap_fns ++
           FxMap_u8_u32_Heap_fns ++ FxMap_u16_u64_Heap_fns ++
           vec_raii_drv_fns
    externs := []
    exits := [] }

#guard allCallerBufMod.checkAcyclic == true
#guard allHeapAllocMod.checkAcyclic == true
#guard (PrintC.ppTModule allCallerBufMod).isOk
#guard (PrintC.ppTHeader allCallerBufMod).isOk
#guard (PrintC.ppTModule allHeapAllocMod).isOk
#guard (PrintC.ppTHeader allHeapAllocMod).isOk

/-! ## 3. `FlatInterp` Verified Interpreter Execution Tests -/

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatCall (mMod : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 200000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModule mMod fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"{fn}: ub")
  | .outOfFuel => throw (IO.userError s!"{fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"{fn}: exit {f}")

private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def testFlatInterpAll : IO Unit := do
  let m0 := zeroMemRegion 0x1000#64 0x4000
  let pBuf := allCallerBufMod
  -- 1. Vec_u32: header at 0x1000 (16B), buffer at 0x2000 (cap = 4, 16B)
  let (_, m1) ← runFlatCall pBuf "Vec_u32__init" [i64, i64, i32] []
    (0x1000#64, 0x2000#64, 4#32, ()) m0
  let ((okP1, ()), m2) ← runFlatCall pBuf "Vec_u32__push" [i64, i32] [.bool]
    (0x1000#64, 11#32, ()) m1
  assertEq okP1 true "Vec_u32 push 11"
  let ((okP2, ()), m3) ← runFlatCall pBuf "Vec_u32__push" [i64, i32] [.bool]
    (0x1000#64, 22#32, ()) m2
  assertEq okP2 true "Vec_u32 push 22"
  let ((okS1, ()), m4) ← runFlatCall pBuf "Vec_u32__set" [i64, i32, i32] [.bool]
    (0x1000#64, 0#32, 99#32, ()) m3
  assertEq okS1 true "Vec_u32 set 0 -> 99"
  let ((fG0, vG0, ()), m5) ← runFlatCall pBuf "Vec_u32__get" [i64, i32] [.bool, i32]
    (0x1000#64, 0#32, ()) m4
  assertEq (fG0, vG0) (true, 99#32) "Vec_u32 get 0"
  let ((fG9, _, ()), m6) ← runFlatCall pBuf "Vec_u32__get" [i64, i32] [.bool, i32]
    (0x1000#64, 9#32, ()) m5
  assertEq fG9 false "Vec_u32 get OOB"
  let ((fPop1, vPop1, ()), m7) ← runFlatCall pBuf "Vec_u32__pop" [i64] [.bool, i32]
    (0x1000#64, ()) m6
  assertEq (fPop1, vPop1) (true, 22#32) "Vec_u32 pop -> 22"
  let ((fPop2, vPop2, ()), m8) ← runFlatCall pBuf "Vec_u32__pop" [i64] [.bool, i32]
    (0x1000#64, ()) m7
  assertEq (fPop2, vPop2) (true, 99#32) "Vec_u32 pop -> 99"
  let ((fPop3, _, ()), m9) ← runFlatCall pBuf "Vec_u32__pop" [i64] [.bool, i32]
    (0x1000#64, ()) m8
  assertEq fPop3 false "Vec_u32 pop empty"

  -- 2. Vec_u64: header at 0x1100, buffer at 0x2100 (cap = 3)
  let (_, v1) ← runFlatCall pBuf "Vec_u64__init" [i64, i64, i32] []
    (0x1100#64, 0x2100#64, 3#32, ()) m9
  let (_, v2) ← runFlatCall pBuf "Vec_u64__push" [i64, i64] [.bool]
    (0x1100#64, 0xCAFEBABE12345678#64, ()) v1
  let ((fV64, vV64, ()), v3) ← runFlatCall pBuf "Vec_u64__get" [i64, i32] [.bool, i64]
    (0x1100#64, 0#32, ()) v2
  assertEq (fV64, vV64) (true, 0xCAFEBABE12345678#64) "Vec_u64 get 0"

  -- 3. FxMap_u32_u64: header at 0x1200, slots at 0x3000 (cap = 16 -> 256B)
  let (_, hm1) ← runFlatCall pBuf "FxMap_u32_u64__init" [i64, i64, i32] []
    (0x1200#64, 0x3000#64, 16#32, ()) v3
  let ((ri1, ()), hm2) ← runFlatCall pBuf "FxMap_u32_u64__insert" [i64, i32, i64] [.bool]
    (0x1200#64, 0#32, 1000#64, ()) hm1
  assertEq ri1 true "FxMap insert key 0"
  let ((ri2, ()), hm3) ← runFlatCall pBuf "FxMap_u32_u64__insert" [i64, i32, i64] [.bool]
    (0x1200#64, 0xFFFFFFFF#32, 2000#64, ()) hm2
  assertEq ri2 true "FxMap insert key 0xFFFFFFFF"
  let ((ri3, ()), hm4) ← runFlatCall pBuf "FxMap_u32_u64__insert" [i64, i32, i64] [.bool]
    (0x1200#64, 42#32, 3000#64, ()) hm3
  assertEq ri3 true "FxMap insert key 42"
  let ((riUp, ()), hm5) ← runFlatCall pBuf "FxMap_u32_u64__insert" [i64, i32, i64] [.bool]
    (0x1200#64, 42#32, 3333#64, ()) hm4
  assertEq riUp true "FxMap update key 42"
  let ((fg42, vg42, ()), hm6) ← runFlatCall pBuf "FxMap_u32_u64__get" [i64, i32] [.bool, i64]
    (0x1200#64, 42#32, ()) hm5
  assertEq (fg42, vg42) (true, 3333#64) "FxMap get 42"
  let ((rm0, ()), hm7) ← runFlatCall pBuf "FxMap_u32_u64__remove" [i64, i32] [.bool]
    (0x1200#64, 0#32, ()) hm6
  assertEq rm0 true "FxMap remove 0"
  let ((rc0, ()), hm8) ← runFlatCall pBuf "FxMap_u32_u64__contains" [i64, i32] [.bool]
    (0x1200#64, 0#32, ()) hm7
  assertEq rc0 false "FxMap contains 0 after remove"
  let ((fgFF, vgFF, ()), hm9) ← runFlatCall pBuf "FxMap_u32_u64__get" [i64, i32] [.bool, i64]
    (0x1200#64, 0xFFFFFFFF#32, ()) hm8
  assertEq (fgFF, vgFF) (true, 2000#64) "FxMap get 0xFFFFFFFF after remove 0"

  -- 4. FxSet_u32: header at 0x1300, slots at 0x3400 (cap = 16 -> 128B)
  let (_, s1) ← runFlatCall pBuf "FxSet_u32__init" [i64, i64, i32] []
    (0x1300#64, 0x3400#64, 16#32, ()) hm9
  let ((rs1, ()), s2) ← runFlatCall pBuf "FxSet_u32__insert_status" [i64, i32] [i32]
    (0x1300#64, 77#32, ()) s1
  assertEq rs1 1#32 "FxSet insert 77 new"
  let ((rs2, ()), s3) ← runFlatCall pBuf "FxSet_u32__insert_status" [i64, i32] [i32]
    (0x1300#64, 77#32, ()) s2
  assertEq rs2 2#32 "FxSet insert 77 dup"
  let ((rsDel, ()), s4) ← runFlatCall pBuf "FxSet_u32__remove" [i64, i32] [.bool]
    (0x1300#64, 77#32, ()) s3
  assertEq rsDel true "FxSet remove 77"
  let ((rsHas, ()), s5) ← runFlatCall pBuf "FxSet_u32__contains" [i64, i32] [.bool]
    (0x1300#64, 77#32, ()) s4
  assertEq rsHas false "FxSet contains 77 after remove"

  -- 5. UndoTrail_u32: header at 0x1400, data at 0x3800 (cap = 16), marks at 0x3A00 (cap = 8)
  let (_, t1) ← runFlatCall pBuf "UndoTrail_u32__init" [i64, i64, i32, i64, i32] []
    (0x1400#64, 0x3800#64, 16#32, 0x3A00#64, 8#32, ()) s5
  let (_, t2) ← runFlatCall pBuf "UndoTrail_u32__push" [i64, i32] [.bool] (0x1400#64, 10#32, ()) t1
  let (_, t3) ← runFlatCall pBuf "UndoTrail_u32__checkpoint" [i64] [.bool] (0x1400#64, ()) t2
  let (_, t4) ← runFlatCall pBuf "UndoTrail_u32__push" [i64, i32] [.bool] (0x1400#64, 20#32, ()) t3
  let (_, t5) ← runFlatCall pBuf "UndoTrail_u32__push" [i64, i32] [.bool] (0x1400#64, 30#32, ()) t4
  let (_, t6) ← runFlatCall pBuf "UndoTrail_u32__checkpoint" [i64] [.bool] (0x1400#64, ()) t5
  let (_, t7) ← runFlatCall pBuf "UndoTrail_u32__push" [i64, i32] [.bool] (0x1400#64, 40#32, ()) t6
  let ((fMk, vMk, ()), t8) ← runFlatCall pBuf "UndoTrail_u32__pop_to_level" [i64, i32] [.bool, i32]
    (0x1400#64, 0#32, ()) t7
  assertEq (fMk, vMk) (true, 1#32) "UndoTrail pop_to_level 0 -> mark 1"
  let ((fp1, vp1, ()), t9) ← runFlatCall pBuf "UndoTrail_u32__pop_if_above" [i64, i32] [.bool, i32]
    (0x1400#64, 1#32, ()) t8
  assertEq (fp1, vp1) (true, 40#32) "UndoTrail pop_if_above -> 40"
  let ((fp2, vp2, ()), t10) ← runFlatCall pBuf "UndoTrail_u32__pop_if_above" [i64, i32] [.bool, i32]
    (0x1400#64, 1#32, ()) t9
  assertEq (fp2, vp2) (true, 30#32) "UndoTrail pop_if_above -> 30"
  let (_, t11) ← runFlatCall pBuf "UndoTrail_u32__truncate" [i64, i32] [.bool]
    (0x1400#64, 1#32, ()) t10
  let ((fp0, vp0, ()), _) ← runFlatCall pBuf "UndoTrail_u32__pop" [i64] [.bool, i32]
    (0x1400#64, ()) t11
  assertEq (fp0, vp0) (true, 10#32) "UndoTrail final pop -> 10"

  -- 6. C0Alloc Heap-Backed Containers + RAII Guard (`allHeapAllocMod`, base-0 heap safe!)
  let pHeap := allHeapAllocMod
  let poolCap : Nat := 131072
  let hm0 := zeroMemRegion 0#64 (poolCap + 0x1000)
  let ((hAddr, ()), hm1) ← runFlatCall pHeap "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) hm0 400000
  assertEq (hAddr != 0#64) true "c0_heap_init nonzero"
  let initFree := loadVal hm1 i32 (hAddr + 76#64)
  let vecHdrPtr : BitVec 64 := BitVec.ofNat 64 poolCap
  -- Exercise `sum_heap_vec_raii(vp, h, 40)` (multiple page-buddy growths + RAII cleanup!)
  let ((sumR, ()), hm2) ← runFlatCall pHeap "sum_heap_vec_raii" [i64, i64, i32] [i64]
    (vecHdrPtr, hAddr, 40#32, ()) hm1 800000
  assertEq sumR 2380#64 "sum_heap_vec_raii(40)"
  let afterFree := loadVal hm2 i32 (hAddr + 76#64)
  assertEq afterFree initFree "RAII Vec_u32_Heap_Guard freed all C0Alloc pages!"

  -- 7. S6-03 exact-page tight C0Alloc regression tests for sub-word / padded slot structs
  let s8Ptr : BitVec 64 := BitVec.ofNat 64 (poolCap + 0x100)
  let ((okS8, ()), hm3) ← runFlatCall pHeap "FxSet_u8_Heap__init_heap" [i64, i64, i32] [.bool]
    (s8Ptr, hAddr, 300#32, ()) hm2 400000
  assertEq okS8 true "FxSet_u8_Heap init_heap(300 -> cap 512, 1 page = 4096B)"
  assertEq (loadVal hm3 i32 (s8Ptr + 12#64)) 512#32 "FxSet_u8_Heap cap == 512"
  let ((okInsS8, ()), hm4) ← runFlatCall pHeap "FxSet_u8_Heap__insert_heap"
    [i64, i64, i8] [.bool] (s8Ptr, hAddr, 0xAB#8, ()) hm3 400000
  assertEq okInsS8 true "FxSet_u8_Heap insert_heap(0xAB)"
  let ((hasS8, ()), hm5) ← runFlatCall pHeap "FxSet_u8_Heap__contains"
    [i64, i8] [.bool] (s8Ptr, 0xAB#8, ()) hm4 400000
  assertEq hasS8 true "FxSet_u8_Heap contains(0xAB)"
  let (_, hm6) ← runFlatCall pHeap "FxSet_u8_Heap__free_heap" [i64, i64] []
    (s8Ptr, hAddr, ()) hm5 400000
  assertEq (loadVal hm6 i32 (hAddr + 76#64)) initFree "FxSet_u8_Heap freed all pages"

  let m16Ptr : BitVec 64 := BitVec.ofNat 64 (poolCap + 0x200)
  let ((okM16, ()), hm7) ← runFlatCall pHeap "FxMap_u16_u64_Heap__init_heap" [i64, i64, i32] [.bool]
    (m16Ptr, hAddr, 180#32, ()) hm6 400000
  assertEq okM16 true "FxMap_u16_u64_Heap init_heap(180 -> cap 256, 1 page = 4096B)"
  assertEq (loadVal hm7 i32 (m16Ptr + 12#64)) 256#32 "FxMap_u16_u64_Heap cap == 256"
  let ((okInsM16, ()), hm8) ← runFlatCall pHeap "FxMap_u16_u64_Heap__insert_heap"
    [i64, i64, i16, i64] [.bool]
    (m16Ptr, hAddr, 0xBEEF#16, 0xCAFEBABEDEADBEEF#64, ()) hm7 400000
  assertEq okInsM16 true "FxMap_u16_u64_Heap insert_heap"
  let ((gOk, gVal, ()), hm9) ← runFlatCall pHeap "FxMap_u16_u64_Heap__get"
    [i64, i16] [.bool, i64] (m16Ptr, 0xBEEF#16, ()) hm8 400000
  assertEq (gOk, gVal) (true, 0xCAFEBABEDEADBEEF#64) "FxMap_u16_u64_Heap get"
  let (_, hm10) ← runFlatCall pHeap "FxMap_u16_u64_Heap__free_heap" [i64, i64] []
    (m16Ptr, hAddr, ()) hm9 400000
  assertEq (loadVal hm10 i32 (hAddr + 76#64)) initFree "FxMap_u16_u64_Heap freed all pages"

  let m88Ptr : BitVec 64 := BitVec.ofNat 64 (poolCap + 0x300)
  let ((okM88, ()), hm11) ← runFlatCall pHeap "FxMap_u8_u8_Heap__init_heap" [i64, i64, i32] [.bool]
    (m88Ptr, hAddr, 300#32, ()) hm10 400000
  assertEq okM88 true "FxMap_u8_u8_Heap init_heap(300 -> cap 512, 1 page = 4096B)"
  assertEq (loadVal hm11 i32 (m88Ptr + 12#64)) 512#32 "FxMap_u8_u8_Heap cap == 512"
  let (_, _) ← runFlatCall pHeap "FxMap_u8_u8_Heap__free_heap" [i64, i64] []
    (m88Ptr, hAddr, ()) hm11 400000

#eval testFlatInterpAll

/-! ## 4. `PrintC` C99 + Strict `-fsanitize=address,undefined` Stress Test in `/tmp` -/

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def stressHarnessC : String := "
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include \"containers_c0.h\"

#define ASSERT(c) do { \\
  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\
} while (0)

int main(void) {
  /* 1. Caller-buffer Vec_u32 & Vec_u64 stress */
  uint8_t vec_hdr[16];
  uint32_t vec_buf[64];
  memset(vec_hdr, 0, sizeof(vec_hdr));
  memset(vec_buf, 0, sizeof(vec_buf));
  Vec_u32__init((uint64_t)(uintptr_t)vec_hdr, (uint64_t)(uintptr_t)vec_buf, 64u);
  for (uint32_t i = 0u; i < 70u; i++) {
    bool ok = Vec_u32__push((uint64_t)(uintptr_t)vec_hdr, i * 7u + 3u);
    ASSERT(ok == (i < 64u));
  }
  ASSERT(Vec_u32__size((uint64_t)(uintptr_t)vec_hdr) == 64u);
  for (uint32_t i = 0u; i < 64u; i++) {
    tqbe_ret_b_u32_t g = Vec_u32__get((uint64_t)(uintptr_t)vec_hdr, i);
    ASSERT(g._0 && g._1 == i * 7u + 3u);
    ASSERT(Vec_u32__set((uint64_t)(uintptr_t)vec_hdr, i, i * 11u));
  }
  ASSERT(!Vec_u32__set((uint64_t)(uintptr_t)vec_hdr, 64u, 0u));
  for (uint32_t k = 64u; k > 0u; k--) {
    tqbe_ret_b_u32_t p = Vec_u32__pop((uint64_t)(uintptr_t)vec_hdr);
    ASSERT(p._0 && p._1 == (k - 1u) * 11u);
  }
  ASSERT(!Vec_u32__pop((uint64_t)(uintptr_t)vec_hdr)._0);

  uint8_t vec64_hdr[16];
  uint64_t vec64_buf[16];
  Vec_u64__init((uint64_t)(uintptr_t)vec64_hdr, (uint64_t)(uintptr_t)vec64_buf, 16u);
  for (uint32_t i = 0u; i < 16u; i++) {
    ASSERT(Vec_u64__push((uint64_t)(uintptr_t)vec64_hdr, ((uint64_t)i << 40) | 0xA55AULL));
  }
  uint64_t want64 = (15ULL << 40) | 0xA55AULL;
  ASSERT(Vec_u64__get((uint64_t)(uintptr_t)vec64_hdr, 15u)._1 == want64);

  /* 2. FxMap_u32_u64 Robin-Hood insert/update/backward-shift remove stress */
  uint8_t map_hdr[16];
  uint8_t map_slots[512 * 16];
  FxMap_u32_u64__init((uint64_t)(uintptr_t)map_hdr, (uint64_t)(uintptr_t)map_slots, 512u);
  for (uint32_t i = 0u; i < 360u; i++) {
    uint32_t key = (i == 0u) ? 0u : (i * 2654435761u);
    uint64_t val = ((uint64_t)i << 32) ^ 0x123456789ABCDEF0ULL;
    ASSERT(FxMap_u32_u64__insert((uint64_t)(uintptr_t)map_hdr, key, val));
  }
  ASSERT(FxMap_u32_u64__size((uint64_t)(uintptr_t)map_hdr) == 360u);
  for (uint32_t i = 0u; i < 180u; i++) {
    uint32_t key = (i == 0u) ? 0u : (i * 2654435761u);
    ASSERT(FxMap_u32_u64__remove((uint64_t)(uintptr_t)map_hdr, key));
  }
  ASSERT(FxMap_u32_u64__size((uint64_t)(uintptr_t)map_hdr) == 180u);
  for (uint32_t i = 0u; i < 360u; i++) {
    uint32_t key = (i == 0u) ? 0u : (i * 2654435761u);
    tqbe_ret_b_u64_t g = FxMap_u32_u64__get((uint64_t)(uintptr_t)map_hdr, key);
    if (i < 180u) { ASSERT(!g._0); }
    else { ASSERT(g._0 && g._1 == (((uint64_t)i << 32) ^ 0x123456789ABCDEF0ULL)); }
  }

  /* 3. FxSet_u32 insert/dup/remove stress */
  uint8_t set_hdr[16];
  uint8_t set_slots[256 * 8];
  FxSet_u32__init((uint64_t)(uintptr_t)set_hdr, (uint64_t)(uintptr_t)set_slots, 256u);
  for (uint32_t i = 0u; i < 150u; i++) {
    ASSERT(FxSet_u32__insert_status((uint64_t)(uintptr_t)set_hdr, i * 17u) == 1u);
    ASSERT(FxSet_u32__insert_status((uint64_t)(uintptr_t)set_hdr, i * 17u) == 2u);
  }
  for (uint32_t i = 0u; i < 150u; i += 2u) {
    ASSERT(FxSet_u32__remove((uint64_t)(uintptr_t)set_hdr, i * 17u));
  }
  for (uint32_t i = 0u; i < 150u; i++) {
    bool has = FxSet_u32__contains((uint64_t)(uintptr_t)set_hdr, i * 17u);
    ASSERT(has == ((i & 1u) != 0u));
  }

  /* 4. UndoTrail_u32 checkpoint & rollback stress */
  uint8_t tr_hdr[32];
  uint32_t tr_data[64];
  uint32_t tr_marks[16];
  UndoTrail_u32__init((uint64_t)(uintptr_t)tr_hdr, (uint64_t)(uintptr_t)tr_data, 64u,
                      (uint64_t)(uintptr_t)tr_marks, 16u);
  for (uint32_t lvl = 0u; lvl < 5u; lvl++) {
    ASSERT(UndoTrail_u32__checkpoint((uint64_t)(uintptr_t)tr_hdr));
    for (uint32_t j = 0u; j < 4u; j++) {
      ASSERT(UndoTrail_u32__push((uint64_t)(uintptr_t)tr_hdr, lvl * 100u + j));
    }
  }
  ASSERT(UndoTrail_u32__size((uint64_t)(uintptr_t)tr_hdr) == 20u);
  ASSERT(UndoTrail_u32__rollback_to_level((uint64_t)(uintptr_t)tr_hdr, 2u));
  ASSERT(UndoTrail_u32__size((uint64_t)(uintptr_t)tr_hdr) == 8u);
  ASSERT(UndoTrail_u32__level((uint64_t)(uintptr_t)tr_hdr) == 2u);

  /* 5. C0Alloc dynamic-growth heap stress for ALL 4 containers + zero-leak verify */
  size_t pool_sz = 4u * 1024u * 1024u;
  uint8_t * pool = (uint8_t *)calloc(1u, pool_sz);
  ASSERT(pool != NULL);
  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);
  ASSERT(h != 0ULL);
  uint32_t free0 = *(const uint32_t *)(uintptr_t)(h + 76ULL);

  uint8_t raii_vec[16];
  memset(raii_vec, 0, sizeof(raii_vec));
  /* sum_{i=0}^{4999} (3*i + 1) = 3 * (4999 * 5000 / 2) + 5000 = 37,497,500 */
  ASSERT(sum_heap_vec_raii((uint64_t)(uintptr_t)raii_vec, h, 5000u) == 37497500ULL);
  ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);

  uint8_t hmap[16];
  ASSERT(FxMap_u32_u64_Heap__init_heap((uint64_t)(uintptr_t)hmap, h, 8u));
  for (uint32_t i = 0u; i < 4000u; i++) {
    uint64_t val = (uint64_t)i * 13ULL;
    ASSERT(FxMap_u32_u64_Heap__insert_heap((uint64_t)(uintptr_t)hmap, h, i, val));
  }
  for (uint32_t i = 0u; i < 4000u; i += 3u) {
    ASSERT(FxMap_u32_u64_Heap__remove((uint64_t)(uintptr_t)hmap, i));
  }
  for (uint32_t i = 0u; i < 4000u; i++) {
    tqbe_ret_b_u64_t g = FxMap_u32_u64_Heap__get((uint64_t)(uintptr_t)hmap, i);
    if (i % 3u == 0u) { ASSERT(!g._0); }
    else { ASSERT(g._0 && g._1 == (uint64_t)i * 13ULL); }
  }
  FxMap_u32_u64_Heap__free_heap((uint64_t)(uintptr_t)hmap, h);
  ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);

  uint8_t hset[16];
  ASSERT(FxSet_u32_Heap__init_heap((uint64_t)(uintptr_t)hset, h, 8u));
  for (uint32_t i = 0u; i < 3000u; i++) {
    ASSERT(FxSet_u32_Heap__insert_heap((uint64_t)(uintptr_t)hset, h, i ^ 0x5555u));
  }
  for (uint32_t i = 0u; i < 3000u; i++) {
    ASSERT(FxSet_u32_Heap__contains((uint64_t)(uintptr_t)hset, i ^ 0x5555u));
  }
  FxSet_u32_Heap__free_heap((uint64_t)(uintptr_t)hset, h);
  ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);

  /* 6. S6-03 ASan+UBSan stress on exact slotLayout.2 heap buffers + dynamic buddy rehash */
  uint8_t * exact_s8 = (uint8_t *)malloc(512u * 8u);
  ASSERT(exact_s8 != NULL);
  uint8_t hs8[16];
  FxSet_u8_Heap__init((uint64_t)(uintptr_t)hs8, (uint64_t)(uintptr_t)exact_s8, 512u);
  for (uint32_t k = 0u; k < 250u; k++) {
    ASSERT(FxSet_u8_Heap__insert_status((uint64_t)(uintptr_t)hs8, (uint8_t)k) == 1u);
  }
  for (uint32_t k = 0u; k < 250u; k++) {
    ASSERT(FxSet_u8_Heap__contains((uint64_t)(uintptr_t)hs8, (uint8_t)k));
  }
  free(exact_s8);

  uint8_t hs8_dyn[16];
  ASSERT(FxSet_u8_Heap__init_heap((uint64_t)(uintptr_t)hs8_dyn, h, 300u));
  for (uint32_t k = 0u; k < 256u; k++) {
    ASSERT(FxSet_u8_Heap__insert_heap((uint64_t)(uintptr_t)hs8_dyn, h, (uint8_t)k));
  }
  FxSet_u8_Heap__free_heap((uint64_t)(uintptr_t)hs8_dyn, h);
  ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);

  uint8_t * exact_m88 = (uint8_t *)malloc(512u * 8u);
  ASSERT(exact_m88 != NULL);
  uint8_t hm88[16];
  FxMap_u8_u8_Heap__init((uint64_t)(uintptr_t)hm88, (uint64_t)(uintptr_t)exact_m88, 512u);
  for (uint32_t k = 0u; k < 256u; k++) {
    ASSERT(FxMap_u8_u8_Heap__insert((uint64_t)(uintptr_t)hm88, (uint8_t)k, (uint8_t)(k ^ 0x5Au)));
  }
  for (uint32_t k = 0u; k < 256u; k++) {
    tqbe_ret_b_u8_t g = FxMap_u8_u8_Heap__get((uint64_t)(uintptr_t)hm88, (uint8_t)k);
    ASSERT(g._0 && g._1 == (uint8_t)(k ^ 0x5Au));
  }
  free(exact_m88);

  uint8_t * exact_m8_32 = (uint8_t *)malloc(256u * 12u);
  ASSERT(exact_m8_32 != NULL);
  uint8_t hm8_32[16];
  FxMap_u8_u32_Heap__init((uint64_t)(uintptr_t)hm8_32, (uint64_t)(uintptr_t)exact_m8_32, 256u);
  for (uint32_t k = 0u; k < 180u; k++) {
    ASSERT(FxMap_u8_u32_Heap__insert((uint64_t)(uintptr_t)hm8_32, (uint8_t)k, k * 1009u + 7u));
  }
  for (uint32_t k = 0u; k < 180u; k++) {
    tqbe_ret_b_u32_t g = FxMap_u8_u32_Heap__get((uint64_t)(uintptr_t)hm8_32, (uint8_t)k);
    ASSERT(g._0 && g._1 == k * 1009u + 7u);
  }
  free(exact_m8_32);

  uint8_t hm16[16];
  ASSERT(FxMap_u16_u64_Heap__init_heap((uint64_t)(uintptr_t)hm16, h, 8u));
  for (uint32_t k = 0u; k < 2500u; k++) {
    ASSERT(FxMap_u16_u64_Heap__insert_heap((uint64_t)(uintptr_t)hm16, h,
      (uint16_t)(k * 17u), (uint64_t)k * 0x100000001ULL));
  }
  for (uint32_t k = 0u; k < 2500u; k++) {
    tqbe_ret_b_u64_t g = FxMap_u16_u64_Heap__get((uint64_t)(uintptr_t)hm16, (uint16_t)(k * 17u));
    ASSERT(g._0 && g._1 == (uint64_t)k * 0x100000001ULL);
  }
  FxMap_u16_u64_Heap__free_heap((uint64_t)(uintptr_t)hm16, h);
  ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);

  uint8_t htr[32];
  ASSERT(UndoTrail_u32_Heap__init_heap((uint64_t)(uintptr_t)htr, h, 8u, 4u));
  for (uint32_t i = 0u; i < 2000u; i++) {
    if ((i & 15u) == 0u) {
      ASSERT(UndoTrail_u32_Heap__checkpoint_heap((uint64_t)(uintptr_t)htr, h));
    }
    ASSERT(UndoTrail_u32_Heap__push_heap((uint64_t)(uintptr_t)htr, h, i));
  }
  ASSERT(UndoTrail_u32_Heap__rollback_to_level((uint64_t)(uintptr_t)htr, 10u));
  ASSERT(UndoTrail_u32_Heap__size((uint64_t)(uintptr_t)htr) == 160u);
  UndoTrail_u32_Heap__free_heap((uint64_t)(uintptr_t)htr, h);
  ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);

  free(pool);
  printf(\"ASAN_UBSAN_STRESS_OK\\n\");
  return 0;
}
"

private def combinedPrintCMod : LeanQbe.T.Module :=
  { fns := c0BuddyMod.fns ++ Vec_u32_fns ++ Vec_u64_fns ++ FxMap_u32_u64_fns ++
           FxSet_u32_fns ++ UndoTrail_u32_fns ++ Vec_u32_Heap_fns ++
           FxMap_u32_u64_Heap_fns ++ FxSet_u32_Heap_fns ++ UndoTrail_u32_Heap_fns ++
           FxSet_u8_Heap_fns ++ FxMap_u8_u8_Heap_fns ++
           FxMap_u8_u32_Heap_fns ++ FxMap_u16_u64_Heap_fns ++
           vec_raii_drv_fns
    externs := []
    exits := [] }

#eval show IO Unit from do
  let cSrc ← expectOk (PrintC.ppTModule combinedPrintCMod)
  let hSrc ← expectOk (PrintC.ppTHeader combinedPrintCMod)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/c0std_containers_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "containers_c0.h"
    let cFile := dir / "containers_c0.c"
    let drvFile := dir / "stress_drv.c"
    let binFile := dir / "stress_ubsan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile stressHarnessC
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    if !out.trimAscii.toString.endsWith "ASAN_UBSAN_STRESS_OK" then
      throw (IO.userError s!"unexpected stress output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Formal `FrameCalc` WP Proofs on `Vec_u32` (`<= std3`, `0` sorry) -/

theorem vec_u32_init_wp (Γ : Env) (X : XPost) (pVec buf : BitVec 64)
    (d0 : BitVec 64) (l0 c0 cap : BitVec 32) (initBuf : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq ((Vec_u32.mk d0 l0 c0).At pVec) ⋆ array (t := i32) buf initBuf ⋆ R) m) :
    Func.wp Γ Vec_u32__init_body (pVec, buf, cap, ()) m
      (fun _ m' => (Vec_u32.VecAt pVec buf cap [] initBuf ⋆ R) m') X := by
  dsimp only [Func.wp, Vec_u32__init_body]
  sym =>
    fsteps
    tactic =>
      unfold Vec_u32.VecAt VecStateAt
      dsimp only [List.length_nil, List.nil_append]
      framecalc

theorem vec_u32_clear_wp (Γ : Env) (X : XPost) (pVec data : BitVec 64)
    (cap : BitVec 32) (xs slack : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m) :
    Func.wp Γ Vec_u32__clear_body (pVec, ()) m
      (fun _ m' => (Vec_u32.VecAt pVec data cap [] (xs ++ slack) ⋆ R) m') X := by
  dsimp only [Vec_u32.VecAt, VecStateAt, List.length_nil, List.nil_append] at hm ⊢
  dsimp only [Func.wp, Vec_u32__clear_body]
  sym =>
    fsteps
    tactic =>
      framecalc

theorem vec_u32_get_wp (Γ : Env) (X : XPost) (pVec data : BitVec 64)
    (cap idx : BitVec 32) (xs slack : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcap : xs.length + slack.length = cap.toNat)
    (hm : (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m) :
    Func.wp Γ Vec_u32__get_body (pVec, idx, ()) m
      (fun r m' =>
        (if h : idx.toNat < xs.length then
          r = (true, xs[idx.toNat]'h, ())
        else
          r = (false, 0#32, ())) ∧
        (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m') X := by
  dsimp only [Vec_u32.VecAt, VecStateAt] at hm ⊢
  dsimp only [Func.wp, Vec_u32__get_body]
  have hmod : xs.length % 2 ^ 32 = xs.length := Nat.mod_eq_of_lt (by omega)
  sym =>
    fsteps
    · tactic =>
        rw [hmod] at hc
        have hge : ¬ idx.toNat < xs.length := by omega
        refine ⟨?_, ?_⟩
        · split
          · contradiction
          · rfl
        · framecalc
    · tactic =>
        rw [hmod] at hc
        have hlt : idx.toNat < xs.length := by omega
        refine ⟨?_, ?_⟩
        · split
          · simp [vec_get_list_elem xs slack hlt]
          · contradiction
        · framecalc

theorem vec_u32_set_wp (Γ : Env) (X : XPost) (pVec data : BitVec 64)
    (cap idx val : BitVec 32) (xs slack : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcap : xs.length + slack.length = cap.toNat)
    (hm : (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m) :
    Func.wp Γ Vec_u32__set_body (pVec, idx, val, ()) m
      (fun r m' =>
        (if idx.toNat < xs.length then
          r = (true, ()) ∧
          (Vec_u32.VecAt pVec data cap (xs.set idx.toNat val) slack ⋆ R) m'
        else
          r = (false, ()) ∧
          (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m')) X := by
  dsimp only [Vec_u32.VecAt, VecStateAt] at hm ⊢
  dsimp only [Func.wp, Vec_u32__set_body]
  have hmod : xs.length % 2 ^ 32 = xs.length := Nat.mod_eq_of_lt (by omega)
  sym =>
    fsteps
    · tactic =>
        rw [hmod] at hc
        have hge : ¬ idx.toNat < xs.length := by omega
        split
        · contradiction
        · refine ⟨rfl, ?_⟩
          framecalc
    · tactic =>
        rw [hmod] at hc
        have hlt : idx.toNat < xs.length := by omega
        have hlenEq : (xs.set idx.toNat val).length = xs.length := List.length_set
        split
        · refine ⟨rfl, ?_⟩
          rw [hlenEq, ← vec_set_list_append xs slack val hlt]
          framecalc
        · contradiction

theorem vec_u32_push_wp (Γ : Env) (X : XPost) (pVec data : BitVec 64)
    (cap val : BitVec 32) (xs slack : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcap : xs.length + slack.length = cap.toNat)
    (hm : (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m) :
    Func.wp Γ Vec_u32__push_body (pVec, val, ()) m
      (fun r m' =>
        (if xs.length < cap.toNat then
          ∃ old slack', slack = old :: slack' ∧
            r = (true, ()) ∧
            (Vec_u32.VecAt pVec data cap (xs ++ [val]) slack' ⋆ R) m'
        else
          r = (false, ()) ∧
          (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m')) X := by
  dsimp only [Vec_u32.VecAt, VecStateAt] at hm ⊢
  dsimp only [Func.wp, Vec_u32__push_body]
  have hmod : xs.length % 2 ^ 32 = xs.length := Nat.mod_eq_of_lt (by omega)
  sym =>
    fsteps
    · tactic =>
        rw [hmod] at hc
        have hge : ¬ xs.length < cap.toNat := by omega
        split
        · contradiction
        · refine ⟨rfl, ?_⟩
          framecalc
    · tactic =>
        rw [hmod] at hc
        have hlt : xs.length < cap.toNat := by omega
        have hslackPos : 0 < slack.length := vec_length_add_slack xs slack hcap hlt
        rcases vec_split_slack hslackPos with ⟨old, slack', rfl⟩
        split
        · refine ⟨old, slack', rfl, rfl, ?_⟩
          have hlenSucc :
              BitVec.ofNat 32 xs.length + 1#32 = BitVec.ofNat 32 (xs ++ [val]).length := by
            apply BitVec.eq_of_toNat_eq
            simp [List.length_append, BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [← hlenSucc, ← vec_push_list_set xs slack' old val]
          framecalc
        · contradiction

theorem vec_u32_pop_wp (Γ : Env) (X : XPost) (pVec data : BitVec 64)
    (cap : BitVec 32) (xs slack : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcap : xs.length + slack.length = cap.toNat)
    (hm : (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m) :
    Func.wp Γ Vec_u32__pop_body (pVec, ()) m
      (fun r m' =>
        (if 0 < xs.length then
          ∃ init last, xs = init ++ [last] ∧
            r = (true, last, ()) ∧
            (Vec_u32.VecAt pVec data cap init (last :: slack) ⋆ R) m'
        else
          r = (false, 0#32, ()) ∧
          (Vec_u32.VecAt pVec data cap xs slack ⋆ R) m')) X := by
  dsimp only [Vec_u32.VecAt, VecStateAt] at hm ⊢
  dsimp only [Func.wp, Vec_u32__pop_body]
  have hmod : xs.length % 2 ^ 32 = xs.length := Nat.mod_eq_of_lt (by omega)
  sym =>
    fsteps
    · tactic =>
        have hzero : ¬ 0 < xs.length := by
          have hto := congrArg BitVec.toNat hc
          rw [BitVec.toNat_ofNat, hmod] at hto
          change xs.length = 0 at hto
          omega
        split
        · contradiction
        · refine ⟨rfl, ?_⟩
          framecalc
    · tactic =>
        have hpos : 0 < xs.length := by
          cases Nat.eq_zero_or_pos xs.length with
          | inl hz => simp [hz] at hc
          | inr hp => exact hp
        rcases vec_split_last hpos with ⟨init, last, rfl, hinitLen⟩
        split
        · have hi : (BitVec.ofNat 32 (init ++ [last]).length - 1#32).toNat = init.length := by
            simp [List.length_append, BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          have hlenPred :
              BitVec.ofNat 32 (init ++ [last]).length - 1#32 = BitVec.ofNat 32 init.length := by
            apply BitVec.eq_of_toNat_eq
            simp [List.length_append, BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          have hel : (init ++ (last :: slack))[init.length]'(by simp) = last := by
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp
          refine ⟨init, last, rfl, ?_, ?_⟩
          · simp only [hi, vec_pop_list_append]
            rw [hel]
          · rw [← hlenPred]
            simp only [vec_pop_list_append] at *
            framecalc
        · contradiction

/-! ## 6. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``Vec_u32_fns_wf
    , ``Vec_u64_fns_wf
    , ``FxMap_u32_u64_fns_wf
    , ``FxSet_u32_fns_wf
    , ``UndoTrail_u32_fns_wf
    , ``Vec_u32_Heap_fns_wf
    , ``FxMap_u32_u64_Heap_fns_wf
    , ``FxSet_u32_Heap_fns_wf
    , ``UndoTrail_u32_Heap_fns_wf
    , ``FxSet_u8_Heap_fns_wf
    , ``FxMap_u8_u8_Heap_fns_wf
    , ``FxMap_u8_u32_Heap_fns_wf
    , ``FxMap_u16_u64_Heap_fns_wf
    , ``FxMap_u8_u64_fns_wf
    , ``FxMap_u64_u64_fns_wf
    , ``vec_raii_drv_fns_wf
    , ``Vec_u32.vec_bij
    , ``vec_u32_init_wp
    , ``vec_u32_clear_wp
    , ``vec_u32_get_wp
    , ``vec_u32_set_wp
    , ``vec_u32_push_wp
    , ``vec_u32_pop_wp
    ]

end

section StdContainersP1

open LeanQbe.T.FastInterp
open LeanQbe.T.Std.Containers.Src.Arena
open LeanQbe.T.Std.Containers.Src.Vec
open LeanQbe.T.Std.Containers.Src.HashMap
open LeanQbe.T.Std.Containers.Proofs.Cert

/-! ## 7. Verified `Std/Containers` Structural, ABI & 6-Target `LegalTarget` Checks -/

private def p1LegalTargets6 : List (String × LegalTarget) :=
  [ ("aarch64", LegalTarget.aarch64)
  , ("scalar64", LegalTarget.scalar64)
  , ("x64_scalar", LegalTarget.x64 [])
  , ("x64_SSE", LegalTarget.x64SSE)
  , ("x64_AVX2", LegalTarget.x64AVX2)
  , ("x64_AVX512", LegalTarget.x64AVX512)
  ]

#guard c0ContainersOnlyFns.length == 20
#guard c0ContainersMod.fns.length == 47
#guard c0ContainersMod.externs.isEmpty && c0ContainersMod.exits.isEmpty
#guard c0ArenaMod.checkAcyclic && c0VecMod.checkAcyclic && c0HashMapMod.checkAcyclic
#guard c0ContainersMod.checkAcyclicTrie == true
#guard c0ContainersOnlyFns.all (·.as.length ≤ 4)
#guard c0ContainersMod.fns.all (·.as.length ≤ 4)
#guard (FastInterp.compile c0ContainersMod).isOk
#guard p1LegalTargets6.all fun (_, lt) =>
  c0ContainersMod.fns.all fun f =>
    f.body.isLegal lt && f.body.supportsSource lt && (f.legal lt).body.isLegal lt

/-! ## 8. `FlatInterp` vs `FastInterp` (`AVM.run`) Parity (`poolBase = 0#64` & `0x11000#64`) -/

meta section

private def tupValEq : {ts : List Ty} → Tup Val ts → Tup Val ts → Bool
  | [], (), () => true
  | _ :: _, (a, as), (b, bs) => a == b && tupValEq as bs

private def checkMemBytes8Eq (m1 m2 : Mem 64) (base : BitVec 64) (nbytes : Nat) : Bool :=
  (List.range (nbytes / 8)).all fun i =>
    let a := base + BitVec.ofNat 64 (i * 8)
    m1.loadInt a 8 == m2.loadInt a 8

private def stepParity (P : FastInterp.Prog) (fuel : Nat) (fn : Sym)
    (as rs : List Ty) (args : Tup Val as)
    (mFlat mFast : Mem 64) (base : BitVec 64) (span : Nat) :
    IO (Tup Val rs × Mem 64 × Mem 64) := do
  let rFlat := interpModule c0ContainersMod fuel fn as rs args mFlat
  let rFast := AVM.run P fuel (AVM.init P fn (encTup args) mFast)
  match rFlat, rFast with
  | InterpResult.ok resFlat m1, AVM.RunResult.done resWords m2 =>
    match decTup rs resWords with
    | none => throw <| IO.userError s!"{fn}: decTup failed on {repr resWords}"
    | some resFast =>
      if !tupValEq resFlat resFast then
        throw <| IO.userError s!"{fn}: return value mismatch FlatInterp vs AVM.run"
      if !checkMemBytes8Eq m1 m2 base span then
        throw <| IO.userError s!"{fn}: Mem 64 mismatch FlatInterp vs AVM.run"
      pure (resFlat, m1, m2)
  | InterpResult.ub, _ => throw <| IO.userError s!"{fn}: FlatInterp UB"
  | _, AVM.RunResult.trap => throw <| IO.userError s!"{fn}: FastInterp AVM.run trap"
  | _, _ => throw <| IO.userError s!"{fn}: outOfFuel or exit"

private def assertCheck (label : String) (ok : Bool) : IO Unit := do
  if !ok then throw <| IO.userError s!"parity assertion failed: {label}"

private def runArenaVecMapParity (P : FastInterp.Prog) (poolBase poolCap : BitVec 64)
    (aAddr vAddr mAddr spanBase : BitVec 64) (spanBytes : Nat)
    (initAllocCap : Nat) (initBaseZero : Bool) : IO Unit := do
  let fuel := 2500000
  let m0 : Mem 64 := (List.replicate spanBytes (0 : UInt8)).At spanBase
  let ((h, ()), mf, ma) ←
    stepParity P fuel "c0_heap_init" [i64, i64] [i64] (poolBase, poolCap, ())
      m0 m0 spanBase spanBytes
  if initBaseZero then
    assertCheck "base0 h=16" (h == 16#64)
  else
    assertCheck "nonzero h=poolBase" (h == poolBase)
  assertCheck "h!=0" (h != 0#64)
  -- Arena parity: init, mark, multi-chunk alloc, reset, re-alloc, free
  let (_, mf, ma) ←
    stepParity P fuel "c0_arena_init" [i64, i64] [] (aAddr, 128#64, ()) mf ma spanBase spanBytes
  let ((mc0, mu0, ()), mf, ma) ←
    stepParity P fuel "c0_arena_mark" [i64] [i64, i64] (aAddr, ()) mf ma spanBase spanBytes
  let ((p1, ()), mf, ma) ←
    stepParity P fuel "c0_arena_alloc" [i64, i64, i64] [i64]
      (h, aAddr, 48#64, ()) mf ma spanBase spanBytes
  assertCheck "arena p1!=0 aligned" (p1 != 0#64 && p1.toNat % 16 == 0)
  let ((mc1, mu1, ()), mf, ma) ←
    stepParity P fuel "c0_arena_mark" [i64] [i64, i64] (aAddr, ()) mf ma spanBase spanBytes
  let ((p2, ()), mf, ma) ←
    stepParity P fuel "c0_arena_alloc" [i64, i64, i64] [i64]
      (h, aAddr, 200#64, ()) mf ma spanBase spanBytes
  assertCheck "arena p2!=0 aligned" (p2 != 0#64 && p2.toNat % 16 == 0)
  let (_, mf, ma) ←
    stepParity P fuel "c0_arena_reset" [i64, i64, i64, i64] []
      (h, aAddr, mc1, mu1, ()) mf ma spanBase spanBytes
  let (_, mf, ma) ←
    stepParity P fuel "c0_arena_reset" [i64, i64, i64, i64] []
      (h, aAddr, mc0, mu0, ()) mf ma spanBase spanBytes
  let ((p3, ()), mf, ma) ←
    stepParity P fuel "c0_arena_alloc" [i64, i64, i64] [i64]
      (h, aAddr, 32#64, ()) mf ma spanBase spanBytes
  assertCheck "arena p3!=0" (p3 != 0#64)
  let (_, mf, ma) ←
    stepParity P fuel "c0_arena_free" [i64, i64] [] (h, aAddr, ()) mf ma spanBase spanBytes
  -- Vec parity: init, push (growth), reserve, set, get (hit+OOB), pop, free
  let ((okV, ()), mf, ma) ←
    stepParity P fuel "c0_vec_init" [i64, i64, i64] [Ty.bool]
      (h, vAddr, BitVec.ofNat 64 initAllocCap, ()) mf ma spanBase spanBytes
  assertCheck "vec_init ok" okV
  let mut mf := mf
  let mut ma := ma
  for i in List.range 10 do
    let ((okP, ()), mf', ma') ←
      stepParity P fuel "c0_vec_push" [i64, i64, i64] [Ty.bool]
        (h, vAddr, BitVec.ofNat 64 (i * 11 + 3), ()) mf ma spanBase spanBytes
    assertCheck s!"vec_push {i}" okP
    mf := mf'; ma := ma'
  let ((okR, ()), mf', ma') ←
    stepParity P fuel "c0_vec_reserve" [i64, i64, i64] [Ty.bool]
      (h, vAddr, 20#64, ()) mf ma spanBase spanBytes
  assertCheck "vec_reserve ok" okR
  let ((okS, ()), mf', ma') ←
    stepParity P fuel "c0_vec_set" [i64, i64, i64] [Ty.bool]
      (vAddr, 2#64, 999#64, ()) mf' ma' spanBase spanBytes
  assertCheck "vec_set ok" okS
  let ((g2f, g2v, ()), mf', ma') ←
    stepParity P fuel "c0_vec_get" [i64, i64] [Ty.bool, i64]
      (vAddr, 2#64, ()) mf' ma' spanBase spanBytes
  assertCheck "vec_get 2" (g2f && g2v == 999#64)
  let ((goobF, _, ()), mf', ma') ←
    stepParity P fuel "c0_vec_get" [i64, i64] [Ty.bool, i64]
      (vAddr, 99#64, ()) mf' ma' spanBase spanBytes
  assertCheck "vec_get oob" (!goobF)
  let ((popF, popV, ()), mf', ma') ←
    stepParity P fuel "c0_vec_pop" [i64] [Ty.bool, i64] (vAddr, ()) mf' ma' spanBase spanBytes
  assertCheck "vec_pop 9" (popF && popV == 102#64)
  let (_, mf', ma') ←
    stepParity P fuel "c0_vec_free" [i64, i64] [] (h, vAddr, ()) mf' ma' spanBase spanBytes
  mf := mf'; ma := ma'
  -- HashMap parity: hash, init, put (rehash + overwrite), del (tombstone), get, rehash, free
  let ((hv, ()), mf', ma') ←
    stepParity P fuel "c0_map_hash" [i64] [i64] (0x123456789abcdef0#64, ())
      mf ma spanBase spanBytes
  assertCheck "map_hash!=0" (hv != 0#64)
  let ((okM, ()), mf', ma') ←
    stepParity P fuel "c0_map_init" [i64, i64, i64] [Ty.bool]
      (h, mAddr, BitVec.ofNat 64 initAllocCap, ()) mf' ma' spanBase spanBytes
  assertCheck "map_init ok" okM
  mf := mf'; ma := ma'
  let keys : List Nat := [0, 7, 15, 23, 31, 4, 8, 12, 16, 20]
  for k in keys do
    let ((okP, ()), m1, m2) ←
      stepParity P fuel "c0_map_put" [i64, i64, i64, i64] [Ty.bool]
        (h, mAddr, BitVec.ofNat 64 k, BitVec.ofNat 64 (k * 10 + 1), ())
        mf ma spanBase spanBytes
    assertCheck s!"map_put {k}" okP
    mf := m1; ma := m2
  let ((okOv, ()), mf', ma') ←
    stepParity P fuel "c0_map_put" [i64, i64, i64, i64] [Ty.bool]
      (h, mAddr, 7#64, 777#64, ()) mf ma spanBase spanBytes
  assertCheck "map_put overwrite" okOv
  let ((okD1, ()), mf', ma') ←
    stepParity P fuel "c0_map_del" [i64, i64] [Ty.bool] (mAddr, 15#64, ())
      mf' ma' spanBase spanBytes
  assertCheck "map_del hit" okD1
  let ((okD2, ()), mf', ma') ←
    stepParity P fuel "c0_map_del" [i64, i64] [Ty.bool] (mAddr, 888#64, ())
      mf' ma' spanBase spanBytes
  assertCheck "map_del miss" (!okD2)
  let ((f23, v23, ()), mf', ma') ←
    stepParity P fuel "c0_map_get" [i64, i64] [Ty.bool, i64] (mAddr, 23#64, ())
      mf' ma' spanBase spanBytes
  assertCheck "map_get past tomb" (f23 && v23 == 231#64)
  let ((f15, _, ()), mf', ma') ←
    stepParity P fuel "c0_map_get" [i64, i64] [Ty.bool, i64] (mAddr, 15#64, ())
      mf' ma' spanBase spanBytes
  assertCheck "map_get deleted" (!f15)
  let ((f7, v7, ()), mf', ma') ←
    stepParity P fuel "c0_map_get" [i64, i64] [Ty.bool, i64] (mAddr, 7#64, ())
      mf' ma' spanBase spanBytes
  assertCheck "map_get overwritten" (f7 && v7 == 777#64)
  let ((okRe, ()), mf', ma') ←
    stepParity P fuel "c0_map_rehash" [i64, i64, i64] [Ty.bool] (h, mAddr, 32#64, ())
      mf' ma' spanBase spanBytes
  assertCheck "map_rehash 32" okRe
  let ((okP15, ()), mf', ma') ←
    stepParity P fuel "c0_map_put" [i64, i64, i64, i64] [Ty.bool]
      (h, mAddr, 15#64, 1515#64, ()) mf' ma' spanBase spanBytes
  assertCheck "map_put reinsert" okP15
  let (_, _, _) ←
    stepParity P fuel "c0_map_free" [i64, i64] [] (h, mAddr, ())
      mf' ma' spanBase spanBytes

#eval show IO Unit from do
  let P ← match FastInterp.compile c0ContainersMod with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"FastInterp.compile failed: {repr e}"
  -- Case 1: pool_base = 0#64 (4-page pool [0..16848), structs in [0x4200..0x4248))
  runArenaVecMapParity P 0#64 16848#64 0x4200#64 0x4210#64 0x4228#64 0#64 17920 0 true
  -- Case 2: nonzero base (0x11000#64, 33500 B pool, structs at 0x10000/0x10010/0x10028)
  runArenaVecMapParity P 0x11000#64 33500#64 0x10000#64 0x10010#64 0x10028#64 0x10000#64
    37596 4 false

/-! ## 9. `PrintC` C99 + ASan/UBSan 10,000-Op Stress Test vs Python `list`/`dict` in `/tmp` -/

private def cDriverHdr : String := String.intercalate "\n"
  [ "#include <assert.h>"
  , "#include <inttypes.h>"
  , "#include <stdbool.h>"
  , "#include <stdint.h>"
  , "#include <stdio.h>"
  , "#include <stdlib.h>"
  , "#include <string.h>"
  , "#include \"c0_containers_mod.h\""
  , ""
  , "static uint64_t splitmix64(uint64_t *st) {"
  , "  uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);"
  , "  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;"
  , "  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;"
  , "  return z ^ (z >> 31);"
  , "}"
  , ""
  , "static uint64_t read_u64_hdr(const uint64_t *hdr, size_t idx) { return hdr[idx]; }"
  , ""
  , "typedef struct { uint64_t mc; uint64_t mu; size_t live_cnt; } MarkRec;"
  , "typedef struct { uint64_t ptr; uint64_t sz; uint8_t tag; } AllocRec;"
  , ""
  , "static void test_oom_safety(void) {"
  , "  uint8_t *pool = (uint8_t *)calloc(1, 5120);"
  , "  assert(pool != NULL);"
  , "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, 5120);"
  , "  assert(h != 0);"
  , "  uint64_t a[2] = {0}, v[3] = {0}, m[4] = {0};"
  , "  c0_arena_init((uint64_t)(uintptr_t)a, 128);"
  , "  uint64_t p1 = c0_arena_alloc(h, (uint64_t)(uintptr_t)a, 32);"
  , "  assert(p1 != 0 && (p1 % 16) == 0);"
  , "  uint64_t p_oom = c0_arena_alloc(h, (uint64_t)(uintptr_t)a, 8192);"
  , "  assert(p_oom == 0);"
  , "  c0_arena_free(h, (uint64_t)(uintptr_t)a);"
  , "  assert(c0_vec_init(h, (uint64_t)(uintptr_t)v, 2));"
  , "  assert(c0_vec_push(h, (uint64_t)(uintptr_t)v, 111));"
  , "  assert(!c0_vec_reserve(h, (uint64_t)(uintptr_t)v, 1024));"
  , "  tqbe_ret_b_u64_t g = c0_vec_get((uint64_t)(uintptr_t)v, 0);"
  , "  assert(g._0 && g._1 == 111);"
  , "  c0_vec_free(h, (uint64_t)(uintptr_t)v);"
  , "  assert(c0_map_init(h, (uint64_t)(uintptr_t)m, 8));"
  , "  assert(c0_map_put(h, (uint64_t)(uintptr_t)m, 5, 55));"
  , "  assert(!c0_map_rehash(h, (uint64_t)(uintptr_t)m, 1024));"
  , "  tqbe_ret_b_u64_t mg = c0_map_get((uint64_t)(uintptr_t)m, 5);"
  , "  assert(mg._0 && mg._1 == 55);"
  , "  c0_map_free(h, (uint64_t)(uintptr_t)m);"
  , "  free(pool);"
  , "}"
  , ""
  ]

private def cDriverMain : String := String.intercalate "\n"
  [ "int main(int argc, char **argv) {"
  , "  assert(argc == 2);"
  , "  test_oom_safety();"
  , "  size_t pool_sz = 4u * 1024u * 1024u;"
  , "  uint8_t *pool = (uint8_t *)calloc(1, pool_sz);"
  , "  assert(pool != NULL);"
  , "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);"
  , "  assert(h != 0);"
  , "  uint64_t arena[2] = {0}, vec[3] = {0}, map[4] = {0};"
  , "  uint64_t ap = (uint64_t)(uintptr_t)arena;"
  , "  uint64_t vp = (uint64_t)(uintptr_t)vec;"
  , "  uint64_t mp = (uint64_t)(uintptr_t)map;"
  , "  c0_arena_init(ap, 256);"
  , "  assert(c0_vec_init(h, vp, 0));"
  , "  assert(c0_map_init(h, mp, 0));"
  , "  FILE *fp = fopen(argv[1], \"w\");"
  , "  assert(fp != NULL);"
  , "  MarkRec marks[128]; size_t nm = 0;"
  , "  AllocRec allocs[2048]; size_t na = 0;"
  , "  uint64_t rng = 0x20261207deadbeefULL;"
  , "  for (int it = 0; it < 10000; it++) {"
  , "    uint64_t op = splitmix64(&rng) % 10;"
  , "    uint64_t r1 = splitmix64(&rng), r2 = splitmix64(&rng);"
  , "    if (op == 0) {"
  , "      bool ok = c0_vec_push(h, vp, r1);"
  , "      assert(ok);"
  , "      fprintf(fp, \"0 %d 0\\n\", (int)ok);"
  , "    } else if (op == 1) {"
  , "      tqbe_ret_b_u64_t r = c0_vec_pop(vp);"
  , "      fprintf(fp, \"1 %d %\" PRIu64 \"\\n\", (int)r._0, r._0 ? r._1 : (uint64_t)0);"
  , "    } else if (op == 2) {"
  , "      uint64_t vlen = read_u64_hdr(vec, 1);"
  , "      uint64_t idx = (vlen > 0 && (r1 % 4) != 0) ? (r1 % vlen) : (vlen + (r1 % 5));"
  , "      if ((r2 & 1) == 0) {"
  , "        tqbe_ret_b_u64_t g = c0_vec_get(vp, idx);"
  , "        fprintf(fp, \"2 %d %\" PRIu64 \"\\n\", (int)g._0, g._0 ? g._1 : (uint64_t)0);"
  , "      } else {"
  , "        bool ok = c0_vec_set(vp, idx, r2);"
  , "        fprintf(fp, \"3 %d 0\\n\", (int)ok);"
  , "      }"
  , "    } else if (op == 3 || op == 4) {"
  , "      uint64_t key = (r1 % 512 == 0) ? 0 : ((r1 % 512 == 1) ? UINT64_MAX : (r1 % 257));"
  , "      bool ok = c0_map_put(h, mp, key, r2);"
  , "      assert(ok);"
  , "      fprintf(fp, \"4 %d 0\\n\", (int)ok);"
  , "    } else if (op == 5) {"
  , "      uint64_t key = (r1 % 512 == 0) ? 0 : ((r1 % 512 == 1) ? UINT64_MAX : (r1 % 257));"
  , "      tqbe_ret_b_u64_t g = c0_map_get(mp, key);"
  , "      fprintf(fp, \"5 %d %\" PRIu64 \"\\n\", (int)g._0, g._0 ? g._1 : (uint64_t)0);"
  , "    } else if (op == 6) {"
  , "      uint64_t key = (r1 % 512 == 0) ? 0 : ((r1 % 512 == 1) ? UINT64_MAX : (r1 % 257));"
  , "      bool ok = c0_map_del(mp, key);"
  , "      fprintf(fp, \"6 %d 0\\n\", (int)ok);"
  , "    } else if (op == 7) {"
  , "      uint64_t sz = (r1 % 400) + 1;"
  , "      uint64_t p = c0_arena_alloc(h, ap, sz);"
  , "      assert(p != 0 && (p % 16) == 0);"
  , "      uint8_t tag = (uint8_t)(r2 & 0xff);"
  , "      memset((void *)(uintptr_t)p, (int)tag, (size_t)sz);"
  , "      if (na < 2048) { allocs[na++] = (AllocRec){ p, sz, tag }; }"
  , "      fprintf(fp, \"7 1 0\\n\");"
  , "    } else if (op == 8) {"
  , "      if (nm < 128) {"
  , "        tqbe_ret_u64_u64_t mk = c0_arena_mark(ap);"
  , "        marks[nm++] = (MarkRec){ mk._0, mk._1, na };"
  , "      }"
  , "      fprintf(fp, \"8 1 0\\n\");"
  , "    } else {"
  , "      if (nm > 0) {"
  , "        MarkRec m = marks[--nm];"
  , "        for (size_t j = 0; j < m.live_cnt; j++) {"
  , "          uint8_t *bp = (uint8_t *)(uintptr_t)allocs[j].ptr;"
  , "          for (uint64_t k = 0; k < allocs[j].sz; k++) assert(bp[k] == allocs[j].tag);"
  , "        }"
  , "        c0_arena_reset(h, ap, m.mc, m.mu);"
  , "        na = m.live_cnt;"
  , "      }"
  , "      fprintf(fp, \"9 1 0\\n\");"
  , "    }"
  , "  }"
  , "  uint64_t vlen = read_u64_hdr(vec, 1);"
  , "  fprintf(fp, \"FINAL_VEC %\" PRIu64 \"\\n\", vlen);"
  , "  for (uint64_t i = 0; i < vlen; i++) {"
  , "    tqbe_ret_b_u64_t g = c0_vec_get(vp, i);"
  , "    assert(g._0);"
  , "    fprintf(fp, \"V %\" PRIu64 \"\\n\", g._1);"
  , "  }"
  , "  uint64_t mlen = read_u64_hdr(map, 1);"
  , "  fprintf(fp, \"FINAL_MAP %\" PRIu64 \"\\n\", mlen);"
  , "  for (uint64_t k = 0; k < 257; k++) {"
  , "    tqbe_ret_b_u64_t g = c0_map_get(mp, k);"
  , "    if (g._0) fprintf(fp, \"M %\" PRIu64 \" %\" PRIu64 \"\\n\", k, g._1);"
  , "  }"
  , "  tqbe_ret_b_u64_t g0 = c0_map_get(mp, UINT64_MAX);"
  , "  if (g0._0) fprintf(fp, \"M %\" PRIu64 \" %\" PRIu64 \"\\n\", UINT64_MAX, g0._1);"
  , "  fclose(fp);"
  , "  c0_arena_free(h, ap); c0_vec_free(h, vp); c0_map_free(h, mp);"
  , "  free(pool);"
  , "  return 0;"
  , "}"
  ]

private def pyRefOracle : String := String.intercalate "\n"
  [ "import sys"
  , "MASK = (1 << 64) - 1"
  , "class Rng:"
  , "  def __init__(self, s): self.s = s & MASK"
  , "  def next(self):"
  , "    self.s = (self.s + 0x9e3779b97f4a7c15) & MASK"
  , "    z = self.s"
  , "    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK"
  , "    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK"
  , "    return (z ^ (z >> 31)) & MASK"
  , "with open(sys.argv[1]) as f:"
  , "  lines = [l.strip() for l in f if l.strip()]"
  , "rng = Rng(0x20261207deadbeef)"
  , "py_vec, py_map, pos = [], {}, 0"
  , "for it in range(10000):"
  , "  op = rng.next() % 10"
  , "  r1 = rng.next(); r2 = rng.next()"
  , "  parts = lines[pos].split(); pos += 1"
  , "  kind, cok, cval = int(parts[0]), int(parts[1]), int(parts[2])"
  , "  if op == 0:"
  , "    py_vec.append(r1); assert (kind, cok, cval) == (0, 1, 0)"
  , "  elif op == 1:"
  , "    exp = (1, 1, py_vec.pop()) if py_vec else (1, 0, 0)"
  , "    assert (kind, cok, cval) == exp"
  , "  elif op == 2:"
  , "    vlen = len(py_vec)"
  , "    idx = (r1 % vlen) if (vlen > 0 and (r1 % 4) != 0) else (vlen + (r1 % 5))"
  , "    if (r2 & 1) == 0:"
  , "      exp = (2, 1, py_vec[idx]) if idx < vlen else (2, 0, 0)"
  , "      assert (kind, cok, cval) == exp"
  , "    else:"
  , "      if idx < vlen: py_vec[idx] = r2; assert (kind, cok, cval) == (3, 1, 0)"
  , "      else: assert (kind, cok, cval) == (3, 0, 0)"
  , "  elif op == 3 or op == 4:"
  , "    key = 0 if r1 % 512 == 0 else (MASK if r1 % 512 == 1 else r1 % 257)"
  , "    py_map[key] = r2; assert (kind, cok, cval) == (4, 1, 0)"
  , "  elif op == 5:"
  , "    key = 0 if r1 % 512 == 0 else (MASK if r1 % 512 == 1 else r1 % 257)"
  , "    exp = (5, 1, py_map[key]) if key in py_map else (5, 0, 0)"
  , "    assert (kind, cok, cval) == exp"
  , "  elif op == 6:"
  , "    key = 0 if r1 % 512 == 0 else (MASK if r1 % 512 == 1 else r1 % 257)"
  , "    existed = 1 if key in py_map else 0"
  , "    py_map.pop(key, None); assert (kind, cok, cval) == (6, existed, 0)"
  , "  elif op == 7: assert (kind, cok, cval) == (7, 1, 0)"
  , "  elif op == 8: assert (kind, cok, cval) == (8, 1, 0)"
  , "  else: assert (kind, cok, cval) == (9, 1, 0)"
  , "assert lines[pos] == f'FINAL_VEC {len(py_vec)}'; pos += 1"
  , "for x in py_vec:"
  , "  assert lines[pos] == f'V {x}'; pos += 1"
  , "assert lines[pos] == f'FINAL_MAP {len(py_map)}'; pos += 1"
  , "expected_map = sorted(py_map.items(), key=lambda kv: kv[0])"
  , "for k, v in expected_map:"
  , "  assert lines[pos] == f'M {k} {v}'; pos += 1"
  , "assert pos == len(lines)"
  , "print(f'PYTHON_PARITY_OK ops=10000 vec={len(py_vec)} map={len(py_map)}')"
  ]

private def runP1CmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed ({out.exitCode}): {out.stderr}\n{out.stdout}"
  pure out.stdout

#eval show IO Unit from do
  let cMod ← match PrintC.ppTModule c0ContainersMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModule failed: {e}"
  let hMod ← match PrintC.ppTHeader c0ContainersMod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTHeader failed: {e}"
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/c0_containers_p1_{pid}_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "c0_containers_mod.c"
    let hFile := dir / "c0_containers_mod.h"
    let drvFile := dir / "c0_containers_driver.c"
    let pyFile := dir / "c0_containers_ref.py"
    let binFile := dir / "c0_containers_driver"
    let traceFile := dir / "c0_containers_trace.txt"
    IO.FS.writeFile cFile cMod
    IO.FS.writeFile hFile hMod
    IO.FS.writeFile drvFile (cDriverHdr ++ "\n" ++ cDriverMain ++ "\n")
    IO.FS.writeFile pyFile (pyRefOracle ++ "\n")
    let _ ← runP1CmdChecked "gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined,signed-integer-overflow,shift"
       , "-fno-sanitize-recover=all", "-I", dir.toString, "-ILeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let _ ← runP1CmdChecked binFile.toString #[ traceFile.toString ]
    let pyOut ← runP1CmdChecked "python3" #[ "-B", pyFile.toString, traceFile.toString ]
    if !(pyOut.trimAscii.toString.startsWith "PYTHON_PARITY_OK ops=10000") then
      throw <| IO.userError s!"unexpected python output: {pyOut}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

/-! ## 10. Strict `<= std3` Guards & Axiom Audit on `Std/Containers` Certificates -/

#assert_std3 c0ArenaMod_moduleOk
#assert_std3 c0VecMod_moduleOk
#assert_std3 c0HashMapMod_moduleOk
#assert_std3 c0ContainersMod_moduleOk
#assert_std3 nv_containers_lifecycle

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``c0ArenaMod_moduleOk
    , ``c0VecMod_moduleOk
    , ``c0HashMapMod_moduleOk
    , ``c0ContainersMod_moduleOk
    , ``nv_containers_lifecycle
    , ``c0_arena_init_sound
    , ``c0_arena_alloc_sound
    , ``c0_arena_mark_sound
    , ``c0_arena_reset_sound
    , ``c0_arena_free_sound
    , ``c0_vec_init_sound
    , ``c0_vec_free_sound
    , ``c0_vec_reserve_sound
    , ``c0_vec_push_sound
    , ``c0_vec_pop_sound
    , ``c0_vec_get_sound
    , ``c0_vec_set_sound
    , ``c0_map_hash_sound
    , ``c0_map_insert_fresh_sound
    , ``c0_map_rehash_sound
    , ``c0_map_init_sound
    , ``c0_map_free_sound
    , ``c0_map_get_sound
    , ``c0_map_del_sound
    , ``c0_map_put_sound
    ]

end

end StdContainersP1

end LeanQbeTest.T.C0StdContainersTest
