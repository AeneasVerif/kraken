/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbeTest.T.Arm64DirPreds

/-!
# W5 Arm64 ISel Tests (`cmpZeroMemJcc?`, `preferRegImmArg?`, cross-base `LDP`/`STP`)

1. `GprIsa.cmpZeroMemJcc?` / `cmpZeroMemZextIdxJcc?`: `jnz (cmp co (load iN a) 0)` for
   `N ∈ {8, 16}` lowers to `ldrb`/`ldrh` + `TBZ`/`TBNZ` (no `CMP`, no `B.cond`) with fewer
   instructions than `ldrsb` + `cmp` + `b.cond`; zero tests keep `ldrb` + `CBZ`/`CBNZ`.
2. `GprIsa.preferRegImmArg?`: Arm64 prefers a live GPR for a constant shift LHS (`1 <<< x`),
   while keeping `select` `1#n` and immediate shift amounts (`x <<< 26`) inline (lowering
   `select c x 1` to 1-insn `CSINC` with `XZR` and `0` `MOVZ #1`).
3. `pairStep3?`: `ADD rd, rb, #d; LDR t1, [rd]; LDR t2, [rb, #(d ± sc)]` pairs into
   `ADD rd, rb, #d; LDP`, and the `STR` analogue into `STP`, except across hazards.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W5Arm64IselTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.Arm64DirPreds

/-- `armIsa` without the fused load + zero-compare branch hooks. -/
meta def armIsaNoFuse : Isa :=
  { armIsa with
    gpr := { armGpr with cmpZeroMemJcc? := none, cmpZeroMemZextIdxJcc? := none } }

meta def isLdrbOrLdrhDir : Directive → Bool
  | .instr { operation := .LDRB .., .. } | .instr { operation := .LDURB .., .. }
  | .instr { operation := .LDRH .., .. } | .instr { operation := .LDURH .., .. } => true
  | _ => false

meta def isCbzOrCbnzDir (d : Directive) : Bool :=
  isCbzDir d || isCbnzDir d

/-- `if (cmp co (load (.bits n) p) 0) then a + b else a`. -/
meta def cmpZeroLoadFn (name : String) (n : Nat) (co : CmpOp) : Fn :=
  ⟨name, [i64, i64, i64], [i64], fun _ _ (p, a, b, ()) =>
    .group (sig := [[], []])
      (fun _ => Blocks.cons (fun () => .ret (.var a, ()))
        (Blocks.cons (fun () =>
          .let_ (op2 (.add i64) (.var a) (.var b)) fun (s, ()) => .ret (.var s, ()))
          Blocks.nil))
      fun (j0, j1, ()) =>
        .load (.bits n) (.var p) fun v =>
        .let_ (op2 (.cmp co (.bits n)) (.var v) (.imm 0#n)) fun (c, ()) =>
        .jnz (.var c) (.jump j1 ()) (.jump j0 ())⟩

/-- `if (cmp co (load (.bits n) (p + zext i)) 0) then a + b else a` (`[x, w, uxtw]`). -/
meta def cmpZeroLoadIdxFn (name : String) (n : Nat) (co : CmpOp) : Fn :=
  ⟨name, [i64, i32, i64, i64], [i64], fun _ _ (p, i, a, b, ()) =>
    .group (sig := [[], []])
      (fun _ => Blocks.cons (fun () => .ret (.var a, ()))
        (Blocks.cons (fun () =>
          .let_ (op2 (.add i64) (.var a) (.var b)) fun (s, ()) => .ret (.var s, ()))
          Blocks.nil))
      fun (j0, j1, ()) =>
        .let_ (op1 (.zext 32 64) (.var i)) fun (iz, ()) =>
        .let_ (op2 (.add i64) (.var p) (.var iz)) fun (q, ()) =>
        .load (.bits n) (.var q) fun v =>
        .let_ (op2 (.cmp co (.bits n)) (.var v) (.imm 0#n)) fun (c, ()) =>
        .jnz (.var c) (.jump j1 ()) (.jump j0 ())⟩

/-- Fused lowering: one narrow load, the expected branch kind, no `CMP` / `B.cond`, and fewer
(`strict`) or at most as many instructions as without the hooks. -/
meta def fusedOk (f : Fn) (isBr : Directive → Bool) (strict : Bool := true) : Bool :=
  let on := armCode [f]
  let off := armCodeWith armIsaNoFuse [f]
  armChk [f] && countDirs isLdrbOrLdrhDir on == 1 && countDirs isBr on == 1 &&
    countDirs isSubsDir on == 0 && countDirs isBcondDir on == 0 &&
    (if strict then insnCount on < insnCount off else insnCount on ≤ insnCount off)

/-! ## 1. Fused `ldrb`/`ldrh` + `TBZ`/`TBNZ`/`CBZ`/`CBNZ` -/

-- `kissat_search_propagate` value test: `(signed char) v >= 0` -> `ldrb` + `TBZ`/`TBNZ #7`.
#guard fusedOk (cmpZeroLoadFn "w5LdrbSge" 8 .sge) isTbzOrTbnzDir
#guard fusedOk (cmpZeroLoadFn "w5LdrbSlt" 8 .slt) isTbzOrTbnzDir
#guard fusedOk (cmpZeroLoadIdxFn "w5LdrbIdxSge" 8 .sge) isTbzOrTbnzDir
#guard fusedOk (cmpZeroLoadIdxFn "w5LdrhIdxSlt" 16 .slt) isTbzOrTbnzDir
-- `vanish`-style byte zero tests stay `ldrb` + `CBZ`/`CBNZ` (no `UBFM`, no regression vs. the
-- existing `.gprZ` widening).
#guard fusedOk (cmpZeroLoadFn "w5LdrbEq" 8 .eq) isCbzOrCbnzDir false
#guard fusedOk (cmpZeroLoadFn "w5LdrhNe" 16 .ne) isCbzOrCbnzDir false
#guard fusedOk (cmpZeroLoadIdxFn "w5LdrbIdxUgt" 8 .ugt) isCbzOrCbnzDir false
#guard fusedOk (cmpZeroLoadFn "w5LdrhUle" 16 .ule) isCbzOrCbnzDir false
#guard countDirs isExtDir (armCode [cmpZeroLoadFn "w5LdrbEq" 8 .eq]) == 0
-- Unsupported widths/conditions keep the `cmpMem` lowering.
#guard countDirs isSubsDir (armCode [cmpZeroLoadFn "w5LdrbSgt" 8 .sgt]) == 1
#guard (armGpr.cmpZeroMemJcc?.bind fun f => f .sge 32 (.baseDisp (.reg .X0)) "L").isNone
#guard (armGpr.cmpZeroMemJcc?.bind fun f => f .sge 8 (.baseDisp (.reg .X0)) "L").isSome

/-! ## 2. Operand-Position-Aware `preferRegImmArg?` -/

#guard armGpr.prefersRegImm (.shl i64) 0 64 1#64
#guard armGpr.prefersRegImm (.lshr i32) 0 32 0x80000000#64
#guard !armGpr.prefersRegImm (.shl i64) 1 64 26#64
#guard !armGpr.prefersRegImm (.ashr i64) 1 64 3#64
#guard !armGpr.prefersRegImm (.select i64) 1 64 1#64
#guard !armGpr.prefersRegImm (.select i64) 2 64 1#64
#guard !armGpr.prefersRegImm (.select i64) 2 64 0#64
-- Position-independent preferences are unchanged.
#guard armGpr.prefersRegImm (.and i64) 1 64 0x1234567#64 ==
  armPreferRegImm (.and i64) 64 0x1234567#64

meta def isCsincDir : Directive → Bool
  | .instr { operation := .CSINC .., .. } => true
  | _ => false

meta def isCselDir : Directive → Bool
  | .instr { operation := .CSEL .., .. } => true
  | _ => false

/-- Straight-line `select c x 1` lowers directly to `CSINC` with `0` `MOVZ #1`. -/
meta def selectOneFn : Fn :=
  ⟨"w5_select_one", [i64, i64, i64], [i64], fun _ _ (a, b, x, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var x) (.imm 1#64)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Loop `select c acc 1` keeps `1#64` unhoisted (`CSINC`, `0` `MOVZ`, `0` `CSEL`). -/
meta def selectOneLoopFn : Fn :=
  ⟨"w5_select_one_loop", [i64, i64, i64], [i64], fun _ _ (n0, x0, k, ()) =>
    .group (sig := [[i64, i64]])
      (fun (lp, ()) =>
        .cons (fun (n, acc, ()) =>
          .let_ (op2 (.cmp .ugt i64) (.var n) (.imm 0#64)) fun (c, ()) =>
          .jnz (.var c)
            (.let_ (op2 (.cmp .eq i64) (.var acc) (.var k)) fun (eqc, ()) =>
             .let_ (op3 (.select i64) (.var eqc) (.var acc) (.imm 1#64)) fun (acc1, ()) =>
             .let_ (op2 (.sub i64) (.var n) (.imm 1#64)) fun (n1, ()) =>
             .jump lp (.var n1, .var acc1, ()))
            (.ret (.var acc, ())))
        .nil)
      (fun (lp, ()) => .jump lp (.var n0, .var x0, ()))⟩

#guard armChk [selectOneFn, selectOneLoopFn]
#guard countDirs isCsincDir (armCode [selectOneFn]) == 1 &&
  countDirs isMovzDir (armCode [selectOneFn]) == 0 &&
  countDirs isCselDir (armCode [selectOneFn]) == 0
#guard countDirs isCsincDir (armCode [selectOneLoopFn]) >= 1 &&
  countDirs isMovzDir (armCode [selectOneLoopFn]) == 0 &&
  countDirs isCselDir (armCode [selectOneLoopFn]) == 0

/-! ## 3. Cross-Base `ADD` + `LDR`/`STR` -> `ADD` + `LDP`/`STP` (`pairStep3?`) -/

/-- `LDR w t, [x b, #o]`. -/
meta def ldrW (t b : XReg) (o : Int64) : Directive :=
  (PairCand.load .W32 (.low (.reg t) .W32) (.low (.reg b) .W64) o).toDir

/-- `STR x s, [x b, #o]`. -/
meta def strX (s b : XReg) (o : Int64) : Directive :=
  (PairCand.store .W64 (.low (.reg s) .W64) (.low (.reg b) .W64) o).toDir

-- `add x6, x0, #12; ldr w22, [x6]; ldr w1, [x0, #16]` -> `add; ldp w22, w1, [x0, #12]`.
#guard pairDirs [mkAddImm64 .X6 .X0 12, ldrW .X22 .X6 0, ldrW .X1 .X0 16] ==
  [mkAddImm64 .X6 .X0 12, .instr ⟨.W32, .LDP (.low (.reg .X22) .W32) (.low (.reg .X1) .W32)
    (mkUnindexedImm (.low (.reg .X0) .W64) 12)⟩]
-- Reversed offsets: `[x0, #8]` comes first in the `LDP`.
#guard pairDirs [mkAddImm64 .X6 .X0 12, ldrW .X22 .X6 0, ldrW .X1 .X0 8] ==
  [mkAddImm64 .X6 .X0 12, .instr ⟨.W32, .LDP (.low (.reg .X1) .W32) (.low (.reg .X22) .W32)
    (mkUnindexedImm (.low (.reg .X0) .W64) 8)⟩]
-- `add x6, x0, #16; str x2, [x6]; str x3, [x0, #24]` -> `add; stp x2, x3, [x0, #16]`.
#guard pairDirs [mkAddImm64 .X6 .X0 16, strX .X2 .X6 0, strX .X3 .X0 24] ==
  [mkAddImm64 .X6 .X0 16, .instr ⟨.W64, .STP (.low (.reg .X2) .W64) (.low (.reg .X3) .W64)
    (mkUnindexedImm (.low (.reg .X0) .W64) 16)⟩]
-- Nonzero `[rd, #4]` (`x6 + 4 = x0 + 16`) pairs with `[x0, #20]` into `ldp w22, w1, [x0, #16]`.
#guard pairDirs [mkAddImm64 .X6 .X0 12, ldrW .X22 .X6 4, ldrW .X1 .X0 20] ==
  [mkAddImm64 .X6 .X0 12, .instr ⟨.W32, .LDP (.low (.reg .X22) .W32) (.low (.reg .X1) .W32)
    (mkUnindexedImm (.low (.reg .X0) .W64) 16)⟩]
-- Hazards & non-adjacent offsets stay unpaired: `rd = rb`, overwrite of `rb`/`rd`, `16` vs `24`.
#guard pairDirs [mkAddImm64 .X0 .X0 12, ldrW .X22 .X0 0, ldrW .X1 .X0 16] ==
  [mkAddImm64 .X0 .X0 12, ldrW .X22 .X0 0, ldrW .X1 .X0 16]
#guard pairDirs [mkAddImm64 .X6 .X0 12, ldrW .X0 .X6 0, ldrW .X1 .X0 16] ==
  [mkAddImm64 .X6 .X0 12, ldrW .X0 .X6 0, ldrW .X1 .X0 16]
#guard pairDirs [mkAddImm64 .X6 .X0 12, ldrW .X22 .X6 4, ldrW .X1 .X0 24] ==
  [mkAddImm64 .X6 .X0 12, ldrW .X22 .X6 4, ldrW .X1 .X0 24]
#guard pairDirs [mkAddImm64 .X6 .X0 12, ldrW .X6 .X0 16, ldrW .X1 .X6 4] ==
  [mkAddImm64 .X6 .X0 12, ldrW .X6 .X0 16, ldrW .X1 .X6 4]

end LeanQbeTest.T.W5Arm64IselTest

end
