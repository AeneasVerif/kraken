/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LitmusProgs
import LeanQbeTest.T.FastInterp.BsHarness
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.LitmusProgs
meta import LeanQbeTest.T.FastInterp.BsHarness
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End Safe Concrete VM Execution: Collatz & Litmus (`VM.Litmus`)

Sharded from `FastInterpVMTest` (Section 3, Collatz + Litmus corpus): constructive `VM.SafeHalts`
certificates and `VM.runSafe` checks for `collatzMod` and `Litmus.*` (`ifelse`, `sumto`, `evenodd`,
`nested`, `swap`, `spill10`, `callinc`, `sumcall`, `tracer`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.VM.Litmus

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Native
open LeanQbeTest.T.FastInterp.BsHarness

private def collatzP : Prog := progOf Collatz.collatzMod
private def collatzFn : FnInfo := entryFnAt collatzP 0
private theorem collatz_find : collatzP.findFn "collatz_check" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
theorem collatz_6_halts :
    VM.SafeHalts collatzP (initVMState collatzFn [6, 50] ByteArray.empty) :=
  halts_of_avm_done collatzP "collatz_check" 0 collatzFn [6, 50] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    collatz_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, collatz_find]; decide)
#guard (runSafeWith collatzP collatzFn [6, 50] ByteArray.empty collatz_6_halts).1 == [1]

private def ifelseP : Prog := progOf Litmus.ifelseModule
private def ifelseFn : FnInfo := entryFnAt ifelseP 0
private theorem ifelse_find : ifelseP.findFn "ifelse" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem ifelse_halts :
    VM.SafeHalts ifelseP (initVMState ifelseFn [5, 9] ByteArray.empty) :=
  halts_of_avm_done ifelseP "ifelse" 0 ifelseFn [5, 9] ∅ ByteArray.empty 50
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    ifelse_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, ifelse_find]; decide)
#guard (runSafeWith ifelseP ifelseFn [5, 9] ByteArray.empty ifelse_halts).1 == [14]

private def sumtoP : Prog := progOf Litmus.sumtoModule
private def sumtoFn : FnInfo := entryFnAt sumtoP 0
private theorem sumto_find : sumtoP.findFn "sumto" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem sumto_halts :
    VM.SafeHalts sumtoP (initVMState sumtoFn [10] ByteArray.empty) :=
  halts_of_avm_done sumtoP "sumto" 0 sumtoFn [10] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    sumto_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, sumto_find]; decide)
#guard (runSafeWith sumtoP sumtoFn [10] ByteArray.empty sumto_halts).1 == [55]

private def evenoddP : Prog := progOf Litmus.evenoddModule
private def evenoddFn : FnInfo := entryFnAt evenoddP 0
private theorem evenodd_find : evenoddP.findFn "evenodd" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem evenodd_halts :
    VM.SafeHalts evenoddP (initVMState evenoddFn [7] ByteArray.empty) :=
  halts_of_avm_done evenoddP "evenodd" 0 evenoddFn [7] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    evenodd_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, evenodd_find]; decide)
#guard (runSafeWith evenoddP evenoddFn [7] ByteArray.empty evenodd_halts).1 == [0]

private def nestedP : Prog := progOf Litmus.nestedModule
private def nestedFn : FnInfo := entryFnAt nestedP 0
private theorem nested_find : nestedP.findFn "nested" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem nested_halts :
    VM.SafeHalts nestedP (initVMState nestedFn [3, 4, 10] ByteArray.empty) :=
  halts_of_avm_done nestedP "nested" 0 nestedFn [3, 4, 10] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    nested_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, nested_find]; decide)
#guard (runSafeWith nestedP nestedFn [3, 4, 10] ByteArray.empty nested_halts).1 == [144]

private def swapP : Prog := progOf Litmus.swapModule
private def swapFn : FnInfo := entryFnAt swapP 0
private theorem swap_find : swapP.findFn "swap" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem swap_halts :
    VM.SafeHalts swapP (initVMState swapFn [5, 11, 22] ByteArray.empty) :=
  halts_of_avm_done swapP "swap" 0 swapFn [5, 11, 22] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    swap_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, swap_find]; decide)
#guard (runSafeWith swapP swapFn [5, 11, 22] ByteArray.empty swap_halts).1 == [22]

private def spill10P : Prog := progOf Litmus.spill10Module
private def spill10Fn : FnInfo := entryFnAt spill10P 0
private theorem spill10_find : spill10P.findFn "spill10" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem spill10_halts :
    VM.SafeHalts spill10P (initVMState spill10Fn [17, 99] ByteArray.empty) :=
  halts_of_avm_done spill10P "spill10" 0 spill10Fn [17, 99] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    spill10_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, spill10_find]; decide)
#guard (runSafeWith spill10P spill10Fn [17, 99] ByteArray.empty spill10_halts).1 == [98]

private def callincP : Prog := progOf Litmus.callincModule
private def callincFn : FnInfo := entryFnAt callincP 1
private theorem callinc_find : callincP.findFn "callinc" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem callinc_halts :
    VM.SafeHalts callincP (initVMState callincFn [41, 100] ByteArray.empty) :=
  halts_of_avm_done callincP "callinc" 1 callincFn [41, 100] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    callinc_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, callinc_find]; decide)
#guard (runSafeWith callincP callincFn [41, 100] ByteArray.empty callinc_halts).1 == [142]

private def sumcallP : Prog := progOf Litmus.sumcallModule
private def sumcallFn : FnInfo := entryFnAt sumcallP 1
private theorem sumcall_find : sumcallP.findFn "sumcall" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem sumcall_halts :
    VM.SafeHalts sumcallP (initVMState sumcallFn [5, 1000] ByteArray.empty) :=
  halts_of_avm_done sumcallP "sumcall" 1 sumcallFn [5, 1000] ∅ ByteArray.empty 300
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    sumcall_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, sumcall_find]; decide)
#guard (runSafeWith sumcallP sumcallFn [5, 1000] ByteArray.empty sumcall_halts).1 == [1020]

private def tracerP : Prog := progOf Litmus.tracerModule
private def tracerFn : FnInfo := entryFnAt tracerP 0
private def tracerMem : ByteArray := initMemRaw ByteArray.empty ByteArray.empty 8
private theorem tracer_find : tracerP.findFn "tracer" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem tracer_halts :
    VM.SafeHalts tracerP (initVMState tracerFn [13, 29, 0] tracerMem) :=
  halts_of_runBs tracerP "tracer" 0 tracerFn [13, 29, 0] (List.replicate 8 0) tracerMem 20
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    tracer_find (by decide) (by decide) (initMemRaw_lt_usize _ 8 (by decide))
    (by simpa [tracerMem] using initMemRaw_refines_bs ByteArray.empty 8 (by decide)) (by decide)
#guard
  let res := runSafeWith tracerP tracerFn [13, 29, 0] tracerMem tracer_halts
  res.1 == [42] && ld8Spec res.2 0 == 42

/-- info:
'_private.LeanQbeTest.T.FastInterp.VM.Litmus.0.LeanQbeTest.T.FastInterp.VM.Litmus.collatz_6_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collatz_6_halts

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``collatz_6_halts, ``ifelse_halts, ``sumto_halts, ``evenodd_halts, ``nested_halts,
  ``swap_halts, ``spill10_halts, ``callinc_halts, ``sumcall_halts, ``tracer_halts]

end LeanQbeTest.T.FastInterp.VM.Litmus
