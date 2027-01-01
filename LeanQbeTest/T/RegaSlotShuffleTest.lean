/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.RegaSlotShuffleFixtures
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.RegaSlotShuffleFixtures
meta import LeanQbe.T.Amd64.Isa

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

open Kraken.X64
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

#assert_std3 spilledLoop18X64_flat_eq
#assert_std3 spilledLoop30X64_flat_eq

private def maxEntryGprs (h : x64Isa.Hints) (maxLbl : Nat := 32) : Nat :=
  (List.range maxLbl).foldl (fun mx l =>
    match h.entry.find? l with
    | none => mx
    | some en =>
      let gs := (en.live.filterMap fun | (_, .gpr r) => some r | _ => none) ++
        (en.ploc.filterMap fun | .gpr r => some r | _ => none)
      max mx gs.eraseDups.length) 0

private def usedHintsSlots (h : x64Isa.Hints) (maxIp : Nat := 128) (maxLbl : Nat := 32) : Nat :=
  let m1 := (List.range maxIp).foldl (fun m ip =>
    match h.pre.find? ip with
    | some ps => Spill.maxSlotInMoves ps.moves m
    | none => m) 0
  (List.range maxLbl).foldl (fun m l =>
    match h.entry.find? l with
    | some en => Spill.maxSlotInLocs (en.live.map Prod.snd) (Spill.maxSlotInLocs en.ploc m)
    | none => m) m1

/-- Regression test for tight `.jump` WAR slot shuffle when block entry `j` has `nG - 1` live-in
GPRs (`hasTight = false`), all `nG` GPRs are live before `.jump j`, and a dying `nG`-th GPR `y`
targets `.slot 0` while `.slot 0` (`z`) is moved to `.slot 1`. -/
def tightJumpWarSlotX64 : Fn :=
  let ts14 := List.replicate 14 i64
  ⟨"tight_jump_war_slot_x64", [i64, i64], [i64], fun _ _ (x, k, ()) =>
    .group (sig := [ts14])
      (fun (_, ()) =>
        .cons (ts := ts14)
          (fun (pc0, pc1, pc2, pc3, pc4, pc5,
                pa0, pa1, pa2, pa3, pa4, pa5, q0, q1, ()) =>
            .let_ (op2 (.add i64) (.var pa0) (.var pa1)) fun (s01, ()) =>
            .let_ (op2 (.add i64) (.var pa2) (.var pa3)) fun (s23, ()) =>
            .let_ (op2 (.add i64) (.var pa4) (.var pa5)) fun (s45, ()) =>
            .let_ (op2 (.add i64) (.var s01) (.var s23)) fun (s03, ()) =>
            .let_ (op2 (.add i64) (.var s03) (.var s45)) fun (sPre, ()) =>
            .call (as := [i64]) (bs := [i64]) "extFn" (.var sPre, ()) fun (r2, ()) =>
            .call (as := [i64]) (bs := [i64]) "extFn" (.var r2, ()) fun (r3, ()) =>
            .let_ (op2 (.add i64) (.var r3) (.var pc0)) fun (u0, ()) =>
            .let_ (op2 (.xor i64) (.var u0) (.var pc0)) fun (u0b, ()) =>
            .let_ (op2 (.add i64) (.var u0b) (.var pc1)) fun (u1, ()) =>
            .let_ (op2 (.xor i64) (.var u1) (.var pc1)) fun (u1b, ()) =>
            .let_ (op2 (.add i64) (.var u1b) (.var pc2)) fun (u2, ()) =>
            .let_ (op2 (.xor i64) (.var u2) (.var pc2)) fun (u2b, ()) =>
            .let_ (op2 (.add i64) (.var u2b) (.var pc3)) fun (u3, ()) =>
            .let_ (op2 (.xor i64) (.var u3) (.var pc3)) fun (u3b, ()) =>
            .let_ (op2 (.add i64) (.var u3b) (.var pc4)) fun (u4, ()) =>
            .let_ (op2 (.xor i64) (.var u4) (.var pc4)) fun (u4b, ()) =>
            .let_ (op2 (.add i64) (.var u4b) (.var pc5)) fun (u5, ()) =>
            .let_ (op2 (.xor i64) (.var u5) (.var pc5)) fun (u5b, ()) =>
            .let_ (op2 (.add i64) (.var u5b) (.var q0)) fun (uq0, ()) =>
            .let_ (op2 (.add i64) (.var uq0) (.var q1)) fun (res, ()) =>
            .ret (.var res, ()))
          .nil)
      (fun (jL, ()) =>
        .let_ (op2 (.add i64) (.var x) (.imm 8)) fun (px1, ()) =>
        .let_ (op2 (.add i64) (.var x) (.imm 16)) fun (px2, ()) =>
        .let_ (op2 (.add i64) (.var x) (.imm 24)) fun (px3, ()) =>
        .let_ (op2 (.add i64) (.var x) (.imm 32)) fun (px4, ()) =>
        .let_ (op2 (.add i64) (.var x) (.imm 40)) fun (px5, ()) =>
        .load i64 (.var x) fun c0 =>
        .load i64 (.var px1) fun c1 =>
        .load i64 (.var px2) fun c2 =>
        .load i64 (.var px3) fun c3 =>
        .load i64 (.var px4) fun c4 =>
        .load i64 (.var px5) fun c5 =>
        .load i64 (.var k) fun z =>
        .call (as := [i64]) (bs := [i64]) "extFn" (.var x, ()) fun (r0, ()) =>
        .call (as := [i64]) (bs := [i64]) "extFn" (.var r0, ()) fun (r, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var r) (.imm 0)) fun (cond, ()) =>
        .jnz (.var cond)
          (.let_ (op2 (.add i64) (.var r) (.imm 1)) fun (a0, ()) =>
           .let_ (op2 (.xor i64) (.var r) (.imm 3)) fun (a1, ()) =>
           .let_ (op2 (.add i64) (.var r) (.imm 5)) fun (a2, ()) =>
           .let_ (op2 (.xor i64) (.var r) (.imm 7)) fun (a3, ()) =>
           .let_ (op2 (.add i64) (.var r) (.imm 9)) fun (a4, ()) =>
           .let_ (op2 (.xor i64) (.var r) (.imm 11)) fun (a5, ()) =>
           .let_ (op2 (.add i64) (.var r) (.imm 13)) fun (y, ()) =>
           .jump jL (.var c0, .var c1, .var c2, .var c3, .var c4, .var c5,
             .var a0, .var a1, .var a2, .var a3, .var a4, .var a5, .var y, .var z, ()))
          (.let_ (op2 (.xor i64) (.var r) (.imm 2)) fun (b0, ()) =>
           .let_ (op2 (.add i64) (.var r) (.imm 4)) fun (b1, ()) =>
           .let_ (op2 (.xor i64) (.var r) (.imm 6)) fun (b2, ()) =>
           .let_ (op2 (.add i64) (.var r) (.imm 8)) fun (b3, ()) =>
           .let_ (op2 (.xor i64) (.var r) (.imm 10)) fun (b4, ()) =>
           .let_ (op2 (.add i64) (.var r) (.imm 12)) fun (b5, ()) =>
           .let_ (op2 (.xor i64) (.var r) (.imm 14)) fun (y2, ()) =>
           .jump jL (.var c0, .var c1, .var c2, .var c3, .var c4, .var c5,
             .var b0, .var b1, .var b2, .var b3, .var b4, .var b5, .var z, .var y2, ())))⟩

def tightJumpWarSlotX64Flat : TFlatFn := Driver.toFlatFn tightJumpWarSlotX64
def tightJumpWarSlotX64Mid : TFlatFn :=
  midStageFlat x64LegalTarget (earlyOptFlat tightJumpWarSlotX64Flat)
def tightJumpWarSlotX64Hints : x64Isa.Hints :=
  Spill.hints x64Isa tightJumpWarSlotX64Mid.toFn

#guard maxEntryGprs tightJumpWarSlotX64Hints <
  x64Frame.allocatable.length + tightJumpWarSlotX64Hints.saved.length
#guard usedHintsSlots tightJumpWarSlotX64Hints < tightJumpWarSlotX64Hints.nslots
#guard match compileFn x64Isa x64LegalTarget
    { tightJumpWarSlotX64Hints with nslots := tightJumpWarSlotX64Hints.nslots - 1 }
    tightJumpWarSlotX64Mid.toFn with
  | .error "jump: shuffle" => true
  | _ => false
#guard (compileFn x64Isa x64LegalTarget tightJumpWarSlotX64Hints
  tightJumpWarSlotX64Mid.toFn).isOk
#guard (compileFlatFn x64Isa x64LegalTarget tightJumpWarSlotX64Hints
  tightJumpWarSlotX64Mid).isOk

theorem tightJumpWarSlotX64_wf : tightJumpWarSlotX64Flat.wfCheck = true := by decide

theorem tightJumpWarSlotX64_flat_eq (h : x64Target.toIsa.Hints) :
    compileFlatFn x64Target.toIsa x64LegalTarget h tightJumpWarSlotX64Flat =
      compileFn x64Target.toIsa x64LegalTarget h tightJumpWarSlotX64Flat.toFn :=
  compileFlatFn_eq_compileFn _ _ _ _ tightJumpWarSlotX64_wf

#assert_std3 tightJumpWarSlotX64_flat_eq

end LeanQbeTest.T.RegaSlotShuffleTest
