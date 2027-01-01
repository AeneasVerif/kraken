/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Driver
import LeanQbe.T.MainFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.RegaShuffle
import LeanQbe.T.Spill
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.RegaShuffle
meta import LeanQbe.T.Spill

/-!
# High-Arity x86-64 `RegaShuffle.pmoveAux` Anti-Oscillation Regression Tests

Guards against high-arity (`22..30`-param) x86-64 parallel-shuffle ping-pong cycles:
1. **`evacScratchIndirect` ↔ `directVarReg` ping-pong (`wasm_fn_18`-style 22-arg join):**
   All 13 GPRs occupied, fan-out GPR copy (`v547 -> rcx, rsi`) while `rsi` holds a var targeting a
   blocked slot, chained blocked slots, and a backed-up GPR (`r15`).
2. **`directStore` / `prepSlotNoBorrow` ping-pong (`wasm_fn_17`-style 30-arg join):**
   A slot-cycle break loads a blocked slot's var into a borrowed GPR so storing into that slot
   makes the borrowed GPR newly `locBlocked`; `directStore` must still fire instead of falling
   through to redundant `prepSlotNoBorrow` register copies (`mov r8 <- r9` ↔ `mov r9 <- r8`).
3. **Adversarial zero-unblocked-slot 24-arg join & hot-potato borrow guard:**
   All GPRs full, fan-out GPR copy, blocked slot cycle, and either zero initial backups (requiring
   temp spill) or multiple backed-up GPRs (guarding against borrow hot-potato).
4. **Atomic pure GPR rotation with extra live var & end-to-end 24-arg `.jump` parity (`<= std3`).**
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.RegaShufflePingPongTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Rega

private meta def mkSlots (xs : List (Nat × SymArg)) : Trie SlotEntry :=
  xs.foldl (fun s (i, sa) => s.insert i (.gpr [sa])) .empty

private meta def checkShuffleBounded (nslots : Nat) (saved : List Reg64)
    (st : SymState x64Isa) (tgts : List (SymArg × x64Isa.Loc)) (maxMoves : Nat) : Bool :=
  let mvs := pmoveAux x64Isa nslots saved (shuffleFuel tgts.length) st tgts []
  mvs.length <= maxMoves &&
  match shuffle x64Isa nslots saved st tgts true with
  | some (_, st') => tgts.all fun (sa, loc) => holdsLoc x64Isa st' sa loc
  | none => false

/-! ## 1. `wasm_fn_18`-style 22-arg high-pressure fan-out + blocked slot chain -/

private meta def wasmFn18PingPong22ArgOk : Bool :=
  let st : SymState x64Isa :=
    { regs := [
        (.var 408, .gpr .rax), (.var 0, .gpr .rbx), (.var 547, .gpr .rcx),
        (.var 544, .gpr .rdx), (.var 579, .gprZ .rsi), (.var 548, .gpr .rdi),
        (.var 4, .gpr .rbp), (.var 413, .gpr .r8), (.var 405, .gpr .r9),
        (.var 119, .gpr .r12), (.var 558, .gpr .r13), (.var 429, .gprZ .r14),
        (.var 411, .gpr .r15)],
      slots := mkSlots [
        (0, .var 546), (2, .var 427), (6, .var 415), (7, .var 408),
        (10, .var 416), (11, .var 414), (12, .var 417), (15, .var 411),
        (16, .var 412), (17, .var 572)],
      defs := .empty, vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 408, .gpr .rax), (.var 0, .gpr .rbx), (.var 547, .gpr .rcx),
      (.var 544, .gpr .rdx), (.var 547, .gpr .rsi), (.var 548, .gpr .rdi),
      (.var 4, .gpr .rbp), (.var 413, .gpr .r8), (.var 405, .gpr .r9),
      (.var 119, .gpr .r12), (.var 558, .gpr .r13), (.var 412, .gpr .r14),
      (.var 411, .gpr .r15),
      (.var 579, .slot 6 .w64), (.var 546, .slot 7 .w64), (.var 572, .slot 10 .w64),
      (.var 429, .slot 11 .w64), (.var 427, .slot 12 .w64), (.var 414, .slot 1 .w64),
      (.var 415, .slot 2 .w64), (.var 416, .slot 4 .w64), (.var 417, .slot 5 .w64) ]
  checkShuffleBounded 24 x64Frame.calleeSaved st tgts 48

#guard wasmFn18PingPong22ArgOk

/-! ## 2. `wasm_fn_17`-style 30-arg high-pressure slot-cycle + `directStore` unblock -/

private meta def wasmFn17PingPong30ArgOk : Bool :=
  let st : SymState x64Isa :=
    { regs := [
        (.var 2192, .gprZ .rax), (.var 4, .gpr .rbx), (.var 2210, .gpr .rcx),
        (.var 2191, .gpr .rdx), (.var 2205, .gpr .rsi), (.var 2206, .gpr .rdi),
        (.var 6, .gpr .rbp), (.var 2204, .gpr .r8), (.var 2197, .gprZ .r9),
        (.var 0, .gpr .r12), (.var 2207, .gpr .r13), (.var 2202, .gprZ .r14),
        (.var 2194, .gprZ .r15)],
      slots := mkSlots [
        (0, .var 2208), (1, .var 2209), (2, .var 2198), (3, .var 2201),
        (4, .var 2221), (5, .var 2200), (6, .var 2203), (7, .var 2199),
        (8, .var 2193), (9, .var 2195), (10, .var 2210), (11, .var 2211),
        (12, .var 2218), (13, .var 2219), (14, .var 2212), (15, .var 2213),
        (16, .var 2214), (17, .var 2215), (18, .var 2216), (19, .var 2217),
        (20, .var 2220), (21, .var 2210)],
      defs := .empty, vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 0, .gpr .r12), (.var 6, .gpr .rbp), (.var 4, .gpr .rbx),
      (.var 2191, .gpr .rdx), (.var 2192, .gpr .rax), (.var 2193, .slot 8 .w64),
      (.var 2194, .gpr .r15), (.var 2195, .slot 9 .w64), (.var 2221, .slot 4 .w64),
      (.var 2197, .slot 13 .w64), (.var 2198, .slot 2 .w64), (.var 2199, .slot 7 .w64),
      (.var 2200, .slot 5 .w64), (.var 2201, .slot 3 .w64), (.var 2202, .gpr .r14),
      (.var 2203, .slot 6 .w64), (.var 2204, .slot 1 .w64), (.var 2205, .gpr .rsi),
      (.var 2206, .gpr .rdi), (.var 2207, .gpr .rcx), (.var 2208, .slot 0 .w64),
      (.var 2209, .slot 20 .w64), (.var 2210, .slot 21 .w64), (.var 2211, .gpr .r13),
      (.var 2212, .slot 14 .w64), (.var 2213, .slot 15 .w64), (.var 2214, .slot 16 .w64),
      (.var 2215, .slot 17 .w64), (.var 2216, .slot 18 .w64), (.var 2217, .slot 19 .w64),
      (.var 2218, .slot 11 .w64), (.var 2219, .slot 12 .w64), (.var 2220, .slot 10 .w64) ]
  checkShuffleBounded 30 x64Frame.calleeSaved st tgts 48

#guard wasmFn17PingPong30ArgOk

/-! ## 3. Adversarial Zero-Unblocked-Slot 24-Arg Join & Borrow Hot-Potato Guard -/

private meta def adversarialNoUnblockedSlot24ArgOk : Bool :=
  let st : SymState x64Isa :=
    { regs := [
        (.var 10, .gpr .rax), (.var 11, .gpr .rbx), (.var 12, .gpr .rcx),
        (.var 13, .gpr .rdx), (.var 14, .gpr .rsi), (.var 15, .gpr .rdi),
        (.var 16, .gpr .rbp), (.var 17, .gpr .r8), (.var 18, .gpr .r9),
        (.var 19, .gpr .r12), (.var 20, .gpr .r13), (.var 21, .gpr .r14),
        (.var 22, .gpr .r15)],
      slots := mkSlots [
        (0, .var 30), (1, .var 31), (2, .var 32), (3, .var 33),
        (4, .var 34), (5, .var 35), (6, .var 36), (7, .var 37),
        (8, .var 38), (9, .var 39), (10, .var 40)],
      defs := .empty, vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 10, .gpr .rax), (.var 11, .gpr .rbx), (.var 12, .gpr .rcx),
      (.var 13, .gpr .rdx), (.var 12, .gpr .rsi), (.var 15, .gpr .rdi),
      (.var 16, .gpr .rbp), (.var 17, .gpr .r8), (.var 18, .gpr .r9),
      (.var 19, .gpr .r12), (.var 20, .gpr .r13), (.var 21, .gpr .r14),
      (.var 22, .gpr .r15),
      (.var 14, .slot 0 .w64), (.var 30, .slot 1 .w64), (.var 31, .slot 2 .w64),
      (.var 32, .slot 3 .w64), (.var 33, .slot 4 .w64), (.var 34, .slot 5 .w64),
      (.var 35, .slot 6 .w64), (.var 36, .slot 7 .w64), (.var 37, .slot 8 .w64),
      (.var 38, .slot 9 .w64), (.var 39, .slot 10 .w64) ]
  checkShuffleBounded 14 x64Frame.calleeSaved st tgts 64

#guard adversarialNoUnblockedSlot24ArgOk

private meta def hotPotatoBorrowGuardOk : Bool :=
  let st : SymState x64Isa :=
    { regs := [
        (.var 10, .gpr .rax), (.var 11, .gpr .rbx), (.var 12, .gpr .rcx),
        (.var 13, .gpr .rdx), (.var 14, .gpr .rsi), (.var 15, .gpr .rdi),
        (.var 16, .gpr .rbp), (.var 17, .gpr .r8), (.var 18, .gpr .r9),
        (.var 19, .gpr .r12), (.var 20, .gpr .r13), (.var 21, .gpr .r14),
        (.var 22, .gpr .r15)],
      slots := mkSlots [
        (0, .var 30), (1, .var 31), (2, .var 32),
        (5, .var 10), (6, .var 11), (7, .var 12)],
      defs := .empty, vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 10, .gpr .rax), (.var 11, .gpr .rbx), (.var 12, .gpr .rcx),
      (.var 13, .gpr .rdx), (.var 10, .gpr .rsi), (.var 15, .gpr .rdi),
      (.var 16, .gpr .rbp), (.var 17, .gpr .r8), (.var 18, .gpr .r9),
      (.var 19, .gpr .r12), (.var 20, .gpr .r13), (.var 21, .gpr .r14),
      (.var 22, .gpr .r15),
      (.var 14, .slot 0 .w64), (.var 30, .slot 1 .w64), (.var 31, .slot 2 .w64),
      (.var 32, .slot 3 .w64) ]
  checkShuffleBounded 9 x64Frame.calleeSaved st tgts 32

#guard hotPotatoBorrowGuardOk

/-! ## 4. Atomic Pure 3-GPR Cycle Rotation With Extra Riding Var (Zero Free GPRs/Slots) -/

private meta def atomicGprCycle3WithRiderOk : Bool :=
  let st : SymState x64Isa :=
    { regs := [
        (.var 0, .gpr .rax), (.var 99, .gpr .rax), (.var 1, .gpr .rbx),
        (.var 2, .gpr .rcx), (.var 3, .gpr .rdx), (.var 4, .gpr .rsi),
        (.var 5, .gpr .rdi), (.var 6, .gpr .rbp), (.var 7, .gpr .r8),
        (.var 8, .gpr .r9), (.var 9, .gpr .r12), (.var 10, .gpr .r13),
        (.var 11, .gpr .r14), (.var 12, .gpr .r15)],
      slots := .empty, defs := .empty, vecWidths := .empty }
  let tgts : List (SymArg × x64Isa.Loc) :=
    [ (.var 1, .gpr .rax), (.var 2, .gpr .rbx), (.var 0, .gpr .rcx),
      (.var 99, .gpr .rcx), (.var 3, .gpr .rdx), (.var 4, .gpr .rsi),
      (.var 5, .gpr .rdi), (.var 6, .gpr .rbp), (.var 7, .gpr .r8),
      (.var 8, .gpr .r9), (.var 9, .gpr .r12), (.var 10, .gpr .r13),
      (.var 11, .gpr .r14), (.var 12, .gpr .r15) ]
  checkShuffleBounded 0 x64Frame.calleeSaved st tgts 4

#guard atomicGprCycle3WithRiderOk

/-! ## 5. End-to-End 24-Arg High-Pressure `.jump` Compile & Flat↔PHOAS Parity (`<= std3`) -/

def buildArgs24 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 : V i64)
    (cont : Tup (Arg V) (List.replicate 24 i64) → Expr V L rs) : Expr V L rs :=
  let rec go : (m : Nat) → (Tup (Arg V) (List.replicate (m + 2) i64) → Expr V L rs) → Expr V L rs
    | 0, f => f (.imm 0, (.var x1, ()))
    | m + 1, f =>
      .let_ (op2 (.add i64) (.var x0) (.imm (BitVec.ofNat 64 (m + 1)))) fun (v, ()) =>
        go m fun (idx, rest) => f (idx, (.var v, rest))
  go 22 cont

def rotateArgs24 {V : Ty → Type} :
    {n : Nat} → Tup V (List.replicate n i64) → Arg V i64 →
    Tup (Arg V) (List.replicate (n + 1) i64)
  | 0, (), tail => (tail, ())
  | _ + 1, (v, vs), tail => (.var v, rotateArgs24 vs tail)

def sumAll24 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {n : Nat} → Tup V (List.replicate n i64) → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | 0, (), acc, k => k acc
  | _ + 1, (v, vs), acc, k =>
    .let_ (op2 (.add i64) (.var acc) (.var v)) fun (a', ()) => sumAll24 vs a' k

def highArity24JoinX64 : Fn :=
  ⟨"high_arity_24_join_x64", [i64, i64, i64], [i64], fun _ _ (x0, x1, n, ()) =>
    .group (sig := [List.replicate 24 i64])
      (fun (loopL, ()) =>
        .cons (ts := List.replicate 24 i64)
          (fun ps =>
            let (idx, (p1, (p2, rest))) := ps
            .let_ (op2 (.cmp .ult i64) (.var idx) (.var n)) fun (cond, ()) =>
            .jnz (.var cond)
              (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (idx', ()) =>
               .let_ (op2 (.xor i64) (.var p1) (.var p2)) fun (p1', ()) =>
               .jump loopL (.var idx', (.var p2, rotateArgs24 rest (.var p1'))))
              (sumAll24 rest p1 fun s =>
               .let_ (op2 (.add i64) (.var s) (.var p2)) fun (res, ()) =>
               .ret (.var res, ())))
          .nil)
      (fun (loopL, ()) => buildArgs24 x0 x1 (.jump loopL))⟩

def highArity24JoinX64Flat : TFlatFn := Driver.toFlatFn highArity24JoinX64

#guard (Driver.compileFns x64Isa x64LegalTarget [highArity24JoinX64]).isOk

theorem highArity24JoinX64_wf : highArity24JoinX64Flat.wfCheck = true := by decide

theorem highArity24JoinX64_flat_eq (h : x64Target.toIsa.Hints) :
    compileFlatFn x64Target.toIsa x64LegalTarget h highArity24JoinX64Flat =
      compileFn x64Target.toIsa x64LegalTarget h highArity24JoinX64Flat.toFn :=
  compileFlatFn_eq_compileFn _ _ _ _ highArity24JoinX64_wf

#assert_std3 highArity24JoinX64_flat_eq

end LeanQbeTest.T.RegaShufflePingPongTest

end
