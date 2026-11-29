/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RegaSlotShuffleFixtures
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.RegaFlatLemmas
meta import LeanQbeTest.T.RegaSlotShuffleFixtures
meta import LeanQbe.T.Amd64.Targ

/-!
# x86-64 Slot-Shuffle Unit, Loop, & Parity Tests (`RegaSlotShuffleTest`)

Tests `Rega.shuffle` on `x64Isa` / `x64Target` covering:
* `imm -> .slot`, `.slot -> .slot`, 2-slot swap (`slot0 <-> slot1`), 3-slot cycle, `gpr <-> slot`
* `flag -> .slot`, `scratch -> .slot`, `remat -> .slot`, `.gprZ` preservation
* Vector `immVec -> .slot`, `vecSlot <-> vecSlot`, `vecScratch -> .slot`
* End-to-end `> 16`-param (18-param & 30-param) `.jump` loops with spilled block params (`--wfail`)
* Soundness & flat parity (`compileFlatFn_eq_compileFn`, `<= std3`)
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.RegaSlotShuffleTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.RegaSlotShuffleFixtures

/-! ## 1. Scalar `.slot` & Tight-Register Shuffle Unit Guards (x86-64) -/

#guard immToSlotOk x64Isa
#guard slotToSlotOk x64Isa
#guard slotCycleOk x64Isa
#guard flagScratchRematZextOk x64Isa

private meta def tight17SlotSwapOk : Bool :=
  let st : Rega.SymState x64Isa :=
    { regs := [
        (.var 86, .gprZ .rax), (.var 85, .gprZ .rdx), (.var 77, .gpr .rbx),
        (.var 74, .gpr .rsi),  (.var 73, .gpr .rbp),  (.var 72, .gpr .r13),
        (.var 71, .gpr .r9),   (.var 70, .gpr .r14),  (.var 69, .gpr .rdi),
        (.var 68, .gpr .r12),  (.var 67, .gpr .r8),   (.var 65, .gpr .rcx),
        (.var 63, .gprZ .r15)],
      slots := ((((Trie.empty : Trie Rega.SlotEntry).insert 0 (.gprZ [(.var 76, true)])
        |>.insert 1 (.gprZ [(.var 66, false)]))
        |>.insert 7 (.gpr [(.var 0)]))
        |>.insert 4 (.gpr [(.var 75)])),
      defs := .empty,
      vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 0, .slot 7 .w64), (.var 77, .gpr .rdx), (.var 63, .gpr .r13),
      (.var 86, .gpr .r15),  (.var 66, .gpr .rbx), (.var 85, .gpr .rax),
      (.var 67, .gpr .rbp),  (.var 68, .gpr .r12), (.var 69, .gpr .rsi),
      (.var 70, .gpr .r14),  (.var 71, .gpr .r9),  (.var 72, .gpr .rcx),
      (.var 73, .gpr .rdi),  (.var 65, .gpr .r8),  (.var 74, .slot 0 .w64),
      (.var 75, .slot 4 .w64), (.var 76, .slot 1 .w64) ]
  match Rega.shuffle x64Isa 8 x64Frame.calleeSaved st tgts true with
  | some (_, st') => tgts.all fun (sa, loc) => Rega.holdsLoc x64Isa st' sa loc
  | none => false

#guard tight17SlotSwapOk

private meta def tightKeepScratchSafeOk : Bool :=
  let otherGprs : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rbp, .r8, .r9, .rdi, .r14, .r15]
  let otherRegs := otherGprs.zipIdx.map fun (r, i) => ((.var (i + 10) : SymArg), Rega.RegLoc.gpr r)
  let otherTgts := otherGprs.zipIdx.map fun (r, i) => ((.var (i + 10) : SymArg), Loc.gpr r)
  let st : Rega.SymState x64Isa :=
    { regs := [(.var 467, .gpr .rsi), (.var 459, .gpr .r12), (.var 468, .gpr .r13)] ++ otherRegs,
      slots := (((Trie.empty : Trie Rega.SlotEntry).insert 24 (.gpr [.var 451])).insert 25
        (.gpr [.var 484])),
      defs := .empty, vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 459, .gpr .rsi), (.var 484, .gpr .r12), (.var 451, .gpr .r13),
      (.var 467, .slot 24 .w64), (.var 468, .slot 25 .w64) ] ++ otherTgts
  match Rega.shuffle x64Isa 27 x64Frame.calleeSaved st tgts true with
  | some (_, st') => tgts.all fun (sa, loc) => Rega.holdsLoc x64Isa st' sa loc
  | none => false

#guard tightKeepScratchSafeOk

/-! ## 2. Vector `.slot` Shuffle Unit Guards (x86-64) -/

#guard vecSlotOk x64Isa

/-! ## 3. End-to-End `> 16`-Param Spilled `.jump` Loops & Flat Parity (x86-64) -/

def spilledLoop18X64 : Fn := mkSpilledParamLoop "spilled_loop_18_x64" 16
def spilledLoop30X64 : Fn := mkSpilledParamLoop "spilled_loop_30_x64" 28

def spilledLoop18X64Flat : TFlatFn := Driver.toFlatFn spilledLoop18X64
def spilledLoop30X64Flat : TFlatFn := Driver.toFlatFn spilledLoop30X64
def spilledLoop18X64Mid : TFlatFn := midStageFlat x64LegalTarget (earlyOptFlat spilledLoop18X64Flat)
def spilledLoop30X64Mid : TFlatFn := midStageFlat x64LegalTarget (earlyOptFlat spilledLoop30X64Flat)
def spilledLoop18X64Hints : x64Isa.Hints :=
  dedupPlocHints x64Isa (Spill.hints x64Isa spilledLoop18X64Mid.toFn)
def spilledLoop30X64Hints : x64Isa.Hints :=
  dedupPlocHints x64Isa (Spill.hints x64Isa spilledLoop30X64Mid.toFn)

#guard hasSpilledPloc x64Isa x64LegalTarget spilledLoop18X64
#guard hasSpilledPloc x64Isa x64LegalTarget spilledLoop30X64
#guard hasValidSpilledPloc x64Isa spilledLoop18X64Hints
#guard hasValidSpilledPloc x64Isa spilledLoop30X64Hints
#guard (compileFn x64Isa x64LegalTarget spilledLoop18X64Hints spilledLoop18X64Flat.toFn).isOk
#guard (compileFn x64Isa x64LegalTarget spilledLoop30X64Hints spilledLoop30X64Flat.toFn).isOk
#guard (compileFlatFn x64Isa x64LegalTarget spilledLoop18X64Hints spilledLoop18X64Flat).isOk
#guard (compileFlatFn x64Isa x64LegalTarget spilledLoop30X64Hints spilledLoop30X64Flat).isOk

theorem spilledLoop18X64_wf : spilledLoop18X64Flat.wfCheck = true := by decide
theorem spilledLoop30X64_wf : spilledLoop30X64Flat.wfCheck = true := by decide

theorem spilledLoop18X64_flat_eq (h : x64Target.toIsa.Hints) :
    compileFlatFn x64Target.toIsa x64LegalTarget h spilledLoop18X64Flat =
      compileFn x64Target.toIsa x64LegalTarget h spilledLoop18X64Flat.toFn :=
  compileFlatFn_eq_compileFn _ _ _ _ spilledLoop18X64_wf

theorem spilledLoop30X64_flat_eq (h : x64Target.toIsa.Hints) :
    compileFlatFn x64Target.toIsa x64LegalTarget h spilledLoop30X64Flat =
      compileFn x64Target.toIsa x64LegalTarget h spilledLoop30X64Flat.toFn :=
  compileFlatFn_eq_compileFn _ _ _ _ spilledLoop30X64_wf

#print axioms spilledLoop18X64_flat_eq
#print axioms spilledLoop30X64_flat_eq

end LeanQbeTest.T.RegaSlotShuffleTest
