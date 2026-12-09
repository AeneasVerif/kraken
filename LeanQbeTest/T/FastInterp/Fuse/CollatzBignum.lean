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
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.BignumProg
import LeanQbeTest.T.FastInterp.BsHarness
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbeTest.T.FastInterp.BsHarness

/-!
# Superinstruction Fusion Tests: `Collatz` & `Bignum.mul4x4` (`Fuse.CollatzBignum`)

Sharded from `FastInterpFuseTest` (Sections 2 & 3): `Collatz.collatzMod` (`jtst`/`jeqI`, dispatch
reduction) and `Bignum.mul4x4` (`ld8d`/`st8d` fusion + verified `VM.runSafe` 256-bit product).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Fuse.CollatzBignum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Native
open LeanQbeTest.T.FastInterp.BsHarness

/-! ## 1. `Collatz.collatzMod` Fusion & Dispatch Reduction -/

private def collatzP : Prog := progOf Collatz.collatzMod
private def collatzFused : Prog := fuse collatzP
private def collatzFn : FnInfo := entryFnAt collatzP 0
private def collatzFusedFn : FnInfo := entryFnAt collatzFused 0

-- Code shrinks and `jtst` / `jeqI` fire on `collatz_check`
#guard collatzFused.code.size < collatzP.code.size
#guard collatzFused.code.any (fun | .jtst _ _ _ => true | _ => false)
#guard collatzFused.code.any (fun | .jeqI _ _ _ => true | _ => false)

-- Exact dispatch reduction on `collatz_check(27, 200)` (`1684` -> `1127`, `-33.1%` dispatches)
#guard dispatchCount collatzP 0 [27, 200] [] 5000 == 1684
#guard dispatchCount collatzFused 0 [27, 200] [] 5000 == 1127
#guard dispatchCount collatzFused 0 [27, 200] [] 5000 * 100 ≤
  dispatchCount collatzP 0 [27, 200] [] 5000 * 70

private theorem collatzP_wf : collatzP.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem collatzP_cl : collatzP.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem collatzP_find : collatzP.findFn "collatz_check" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

private theorem collatz_6_halts :
    VM.SafeHalts collatzP (initVMState collatzFn [6, 50] ByteArray.empty) :=
  halts_of_avm_done collatzP "collatz_check" 0 collatzFn [6, 50] ∅ ByteArray.empty 200
    collatzP_wf collatzP_cl collatzP_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, collatzP_find]; decide)

theorem collatz_fused_halts :
    VM.SafeHalts collatzFused (initVMState collatzFusedFn [6, 50] ByteArray.empty) :=
  halts_fused_of_avm_done collatzP "collatz_check" 0 collatzFn [6, 50] ∅ ByteArray.empty
    200 collatzP_wf collatzP_cl collatzP_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, collatzP_find]; decide)

#guard
  (runSafeWith collatzFused collatzFusedFn [6, 50] ByteArray.empty collatz_fused_halts).1 ==
  (runSafeWith collatzP collatzFn [6, 50] ByteArray.empty collatz_6_halts).1

/-! ## 2. `Bignum.mul4x4` Fusion (`ld8d` / `st8d`) -/

private def mul4Code : List Instr :=
  emit 0 ⟨3, [], [("mul4x4", 0, [i64, i64, i64], [])]⟩ (reifyFunc Bignum.mul4x4Fn.body)

private def mul4P : Prog := {
  code := mul4Code.toArray
  fns := #[⟨0, 91, 3, 0, 118⟩]
  fnNames := #["mul4x4"]
}
private def mul4Fused : Prog := fuse mul4P
private def mul4Fn : FnInfo := ⟨0, 91, 3, 0, 118⟩
private def mul4FusedFn : FnInfo := entryFnAt mul4Fused 0

#guard mul4Fused.code.size < mul4P.code.size
#guard mul4Fused.code.any (fun | .ld8d _ _ _ _ => true | _ => false)
#guard mul4Fused.code.any (fun | .st8d _ _ _ => true | _ => false)

private def bignumList : List UInt8 :=
  List.replicate 32 0 ++ [0x39, 0x30, 0, 0, 0, 0, 0, 0] ++ List.replicate 24 0 ++
    [0x32, 0x09, 0x01, 0, 0, 0, 0, 0] ++ List.replicate 24 0
private def bignumInBs : ByteArray := ByteArray.mk bignumList.toArray
private def bignumMem : ByteArray := initMemRaw bignumInBs ByteArray.empty 0

-- 91 -> 78 dispatches on `Bignum.mul4x4` (`-14.3%`, 13 displaced `ld8`/`st8` pairs fused)
#guard dispatchCount mul4P 0 [0, 32, 64] bignumList 200 == 91
#guard dispatchCount mul4Fused 0 [0, 32, 64] bignumList 200 == 78

private theorem mul4P_wf : mul4P.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem mul4P_cl : mul4P.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem mul4P_find : mul4P.findFn "mul4x4" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

private def mul4MidFrame : List UInt64 :=
  [0, 32, 64, 12345, 40, 0, 48, 0, 56, 0, 67890, 72, 0, 80, 0, 88, 0, 838102050] ++
    List.replicate 100 0

private def mul4Mid : StateBs := ⟨45, mul4MidFrame, 0, bignumList, []⟩

private theorem mul4x4_run_ok :
    runBs mul4P 92 ⟨0, AVM.initFrame 118 [0, 32, 64], 0, bignumList, []⟩ = true := by
  exact runBs_of_check mul4P 45 47 _ mul4Mid (by decide) (by decide)

theorem mul4_fused_halts :
    VM.SafeHalts mul4Fused (initVMState mul4FusedFn [0, 32, 64] bignumMem) :=
  halts_fused_of_runBs mul4P "mul4x4" 0 mul4Fn [0, 32, 64] bignumList bignumMem
    92 mul4P_wf mul4P_cl mul4P_find (by decide) (by decide)
    (initMemRaw_lt_usize _ 0 (by decide))
    (by simpa [bignumMem, bignumInBs] using initMemRaw_refines_bs bignumInBs 0 (by decide))
    mul4x4_run_ok

#guard
  let res := runSafeWith mul4Fused mul4FusedFn [0, 32, 64] bignumMem mul4_fused_halts
  res.1 == [] && ld8Spec res.2 0 == 12345 * 67890 && ld8Spec res.2 8 == 0

end LeanQbeTest.T.FastInterp.Fuse.CollatzBignum

namespace Ax
open LeanQbe.T.FastInterp LeanQbeTest.T.FastInterp.Fuse.CollatzBignum

private theorem collatz_ok :
    VM.SafeHalts collatzFused (initVMState collatzFusedFn [6, 50] ByteArray.empty) :=
  collatz_fused_halts

private theorem mul4_ok :
    VM.SafeHalts mul4Fused (initVMState mul4FusedFn [0, 32, 64] bignumMem) :=
  mul4_fused_halts

/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.CollatzBignum.0.Ax.collatz_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collatz_ok

/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.CollatzBignum.0.Ax.mul4_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul4_ok

end Ax
