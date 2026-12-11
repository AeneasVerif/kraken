/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.FastInterp.Fuse
import LeanQbeTest.T.FastInterp.BsHarness
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbeTest.T.FastInterp.BsHarness

/-!
# Superinstruction Fusion Watch-Scan Loop Tests (`Fuse.WatchScan`)

Sharded from `FastInterpFuseTest` (Section 4 & `Ax.kissatWatch`): Kissat-shaped watch-scan
loop exercising `ld4x`, `st4x`, `ld1x`, `st1x`, `ld8d`, `st8d`, `jvgt`, `jvge`, `jtst`, `jntst`,
`jslt8`, `jult`, plus `call`/`ret` (`>= 30%` fewer dispatches) and verified `VM.runSafe`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Fuse.WatchScan

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbeTest.T.FastInterp.BsHarness

private def watchScoreFn : Fn :=
  ⟨"watch_score", [i64, i64], [i64], fun _ _ (x, k, ()) =>
    .let_ (op2 (.add i64) (.var k) (.imm 8)) fun (kp, ()) =>
    .let_ (op2 (.add i64) (.var x) (.var kp)) fun (res, ()) =>
    .ret (.var res, ())⟩

/-- Kissat-shaped watch-scan loop exercising `ld4x`, `st4x`, `ld1x`, `st1x`, `ld8d`, `st8d`,
`jvgt`, `jvge`, `jtst`, `jntst`, `jsgt8`, `jslt8`, `jeq`, `jne`, `jult`, `juge`, `jeqI`, `jneI`,
plus a `call` into `watch_score`. -/
private def watchScanFn : Fn :=
  ⟨"watch_scan", [i64, i64, i64, i64], [i64],
    fun _ _ (watchesPtr, valsPtr, nWatches, outPtr, ()) =>
      .group (sig := [[i64, i64]])
        (fun (lp, ()) =>
          .cons (fun (i, acc, ()) =>
            .let_ (op2 (.ult i64) (.var i) (.var nWatches)) fun (cont, ()) =>
            .jnz (.var cont)
              (.let_ (op2 (.add i64) (.var i) (.imm 0)) fun (i0, ()) =>
               .let_ (op2 (.shl i64) (.var i0) (.imm 2)) fun (off4, ()) =>
               .let_ (op2 (.add i64) (.var watchesPtr) (.var off4)) fun (wAddr, ()) =>
               .load i32 (.var wAddr) fun w32 =>
               .let_ (op1 (.zext 32 64) (.var w32)) fun (w64, ()) =>
               .let_ (op2 (.and i64) (.var w64) (.imm 1)) fun (bit1, ()) =>
               .let_ (op2 (.ne i64) (.var bit1) (.imm 0)) fun (hasBit1, ()) =>
               .jnz (.var hasBit1)
                 (.let_ (op2 (.lshr i64) (.var w64) (.imm 4)) fun (litIdx, ()) =>
                  .let_ (op2 (.add i64) (.var valsPtr) (.var litIdx)) fun (vAddr, ()) =>
                  .load i8 (.var vAddr) fun rawVal =>
                  .let_ (op2 (.sgt i8) (.var rawVal) (.imm 0)) fun (satPos, ()) =>
                  .jnz (.var satPos)
                    (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                     .let_ (op2 (.shl i64) (.var iNext) (.imm 2)) fun (so4, ()) =>
                     .let_ (op2 (.add i64) (.var outPtr) (.var so4)) fun (sAddr, ()) =>
                     .store (.var w32) (.var sAddr) <|
                     .let_ (op2 (.add i64) (.var acc) (.imm 10)) fun (acc', ()) =>
                     .jump lp (.var iNext, .var acc', ()))
                    (.let_ (op2 (.and i64) (.var w64) (.imm 2)) fun (bit2, ()) =>
                     .let_ (op2 (.eq i64) (.var bit2) (.imm 0)) fun (noBit2, ()) =>
                     .jnz (.var noBit2)
                       (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                        .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
                        .jump lp (.var iNext, .var acc', ()))
                       (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                        .let_ (op2 (.add i64) (.var valsPtr) (.var iNext)) fun (bAddr, ()) =>
                        .load i8 (.var bAddr) fun tagB =>
                        .let_ (op2 (.slt i8) (.var tagB) (.imm 0)) fun (negB, ()) =>
                        .jnz (.var negB)
                          (.let_ (op2 (.add i64) (.var acc) (.imm 3)) fun (acc', ()) =>
                           .jump lp (.var iNext, .var acc', ()))
                          (.let_ (op2 (.add i64) (.var valsPtr) (.var iNext)) fun (sbAddr, ()) =>
                           .store (.var tagB) (.var sbAddr) <|
                           .call "watch_score" (as := [i64, i64]) (bs := [i64])
                             (.var acc, .var i, ()) fun (acc', ()) =>
                           .jump lp (.var iNext, .var acc', ())))))
                 (.let_ (op2 (.add i64) (.var valsPtr) (.var i)) fun (vAddr2, ()) =>
                  .load i8 (.var vAddr2) fun raw2 =>
                  .let_ (op2 (.sge i8) (.var raw2) (.imm 0)) fun (nonNeg, ()) =>
                  .jnz (.var nonNeg)
                    (.let_ (op2 (.add i64) (.var outPtr) (.imm 8)) fun (p8, ()) =>
                     .load i64 (.var p8) fun cur =>
                     .let_ (op2 (.add i64) (.var cur) (.imm 1)) fun (cur', ()) =>
                     .let_ (op2 (.add i64) (.var outPtr) (.imm 8)) fun (p8', ()) =>
                     .store (.var cur') (.var p8') <|
                     .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                     .jump lp (.var iNext, .var acc, ()))
                    (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                     .jump lp (.var iNext, .var acc, ()))))
              (.let_ (op2 (.add i64) (.var outPtr) (.imm 8)) fun (p8, ()) =>
               .load i64 (.var p8) fun finalExtra =>
               .let_ (op2 (.add i64) (.var acc) (.var finalExtra)) fun (total, ()) =>
               .ret (.var total, ())))
          .nil)
        (fun (lp, ()) =>
          .let_ (op2 (.sub i64) (.var nWatches) (.var nWatches)) fun (zeroI, ()) =>
          .jump lp (.var zeroI, .var zeroI, ()))⟩

private def kissatWatchMod : Module := ⟨[watchScoreFn, watchScanFn], [], [], []⟩
private def watchFnTbl : List FnEntry :=
  [("watch_score", 0, [i64, i64], [i64]), ("watch_scan", 1, [i64, i64, i64, i64], [i64])]
private def watchCode : List Instr :=
  emit 0 ⟨2, [], watchFnTbl, []⟩ (reifyFunc watchScoreFn.body) ++
  emit 3 ⟨4, [], watchFnTbl, []⟩ (reifyFunc watchScanFn.body)
private def watchP : Prog := {
  code := watchCode.toArray
  fns := #[⟨0, 3, 2, 1, 4⟩, ⟨3, 70, 4, 1, 27⟩]
  fnNames := #["watch_score", "watch_scan"]
}
#guard match compile kissatWatchMod with | .ok P => P == watchP | .error _ => false
private def watchFused : Prog := fuse watchP
private def watchFn : FnInfo := ⟨3, 70, 4, 1, 27⟩
private def watchFusedFn : FnInfo := entryFnAt watchFused 1

-- Verify superinstructions fire in `watchFused`
#guard watchFused.code.size < watchP.code.size
#guard watchFused.code.any (fun | .ld4x _ _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .st4x _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .ld1x _ _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .st1x _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .ld8d _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .st8d _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jvgt _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jvge _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jtst _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jntst _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jslt8 _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jult _ _ _ => true | _ => false)

private def watchInBs : ByteArray := ByteArray.mk #[
  0x01, 0, 0, 0, 0x13, 0, 0, 0, 0x21, 0, 0, 0, 0x30, 0, 0, 0,
  0x41, 0, 0, 0, 0x52, 0, 0, 0, 0x61, 0, 0, 0, 0x73, 0, 0, 0,
  1, 0xff, 0xff, 1, 5, 0xff, 2, 0, 0xfe, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private def watchInitList : List UInt8 := watchInBs.data.toList
private def watchMem : ByteArray := initMemRaw watchInBs ByteArray.empty 0

-- Dispatch reduction on `watch_scan` over 8 watches (`194` -> `101`, `-47.9%` dispatches!)
#guard dispatchCount watchP 1 [0, 32, 8, 48] watchInitList 2000 == 194
#guard dispatchCount watchFused 1 [0, 32, 8, 48] watchInitList 2000 == 101
#guard dispatchCount watchFused 1 [0, 32, 8, 48] watchInitList 2000 * 100 ≤
  dispatchCount watchP 1 [0, 32, 8, 48] watchInitList 2000 * 55

private theorem watchP_wf : watchP.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem watchP_cl : watchP.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem watchP_find : watchP.findFn "watch_scan" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem watch_mem_lt : watchMem.size < USize.size :=
  initMemRaw_lt_usize watchInBs 0 (by decide)
private theorem watch_mem_ref : MemRefines watchMem (watchInitList.At 0#64) := by
  simpa [watchMem, watchInitList] using initMemRaw_refines_bs watchInBs 0 (by decide)

private theorem watch_unfused_halts :
    VM.SafeHalts watchP (initVMState watchFn [0, 32, 2, 48] watchMem) := by
  refine halts_of_avm_done watchP "watch_scan" 1 watchFn [0, 32, 2, 48]
    (watchInitList.At 0#64) watchMem 100 watchP_wf watchP_cl watchP_find (by decide)
    (by decide) watch_mem_lt watch_mem_ref ?_
  rw [AVM.init, watchP_find]; dsimp only
  have hbs : runBs watchP 100
      ⟨watchFn.entry.toNat, AVM.initFrame watchFn.numSlots.toNat [0, 32, 2, 48],
        watchFn.retCount.toNat, watchInitList, []⟩ = true := by decide
  exact runBs_sound watchP 100 _ hbs

theorem kissatWatch_fused_halts :
    VM.SafeHalts watchFused (initVMState watchFusedFn [0, 32, 2, 48] watchMem) :=
  halts_fused_of_runBs watchP "watch_scan" 1 watchFn [0, 32, 2, 48]
    watchInitList watchMem 100 watchP_wf watchP_cl watchP_find (by decide)
    (by decide) watch_mem_lt watch_mem_ref (by decide)

#guard
  let rF := runSafeWith watchFused watchFusedFn [0, 32, 2, 48] watchMem kissatWatch_fused_halts
  let rP := runSafeWith watchP watchFn [0, 32, 2, 48] watchMem watch_unfused_halts
  rF.1 == rP.1 && rF.2 == rP.2 && rF.1 != []

end LeanQbeTest.T.FastInterp.Fuse.WatchScan

namespace Ax
open LeanQbe.T.FastInterp LeanQbeTest.T.FastInterp.Fuse.WatchScan

private theorem kissatWatch :
    VM.SafeHalts watchFused (initVMState watchFusedFn [0, 32, 2, 48] watchMem) :=
  kissatWatch_fused_halts

/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.WatchScan.0.Ax.kissatWatch'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kissatWatch

end Ax
