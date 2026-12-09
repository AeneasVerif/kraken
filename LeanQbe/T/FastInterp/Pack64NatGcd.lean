/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.NatGcdKernel
public import LeanQbe.T.FastInterp.Pack64NatDiv

/-!
# Canonical Relocated `bn_nat_gcd` Closure Recognizer (`LeanQbe.T.FastInterp.Pack64NatGcd`)

M1-clean (0 proof imports) relocation-invariant recognizer and decidable structural validator
(`checkBnNatGcdCanon` / `checkBnNatGcdCanonWith`) matching the compiled, slot-allocated, fused
7-function `bn_nat_gcd` call closure (`bn_nat_gcd`, `bn_load_nat`, `bn_cmp`, `bn_nat_from_limbs`,
`bn_divmod`, `lcnf_nat_alloc`, `lcnf_alloc`) at arbitrary function indices and entry PCs.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Canonical 0-based function metadata and bytecode slice in a closed call graph. -/
public structure CanonClosureFn where
  arity : UInt16
  retCount : UInt16
  numSlots : UInt16
  code : Array Instr
  deriving DecidableEq, Repr, Inhabited

/-- Relocate intra-function branch targets by `entry` and `.call` indices via `fnMap`. -/
@[expose] public def relocCallInstr (entry : UInt32) (fnMap : Array UInt32) : Instr → Instr
  | .call c ab rb => .call (fnMap.getD c.toNat c) ab rb
  | ins => relocInstr entry ins

/-- Chunked canonical 0-based closure fn 0 (`bn_nat_gcd`, `390` ops across `≤ 81`-op chunks). -/
@[expose] public def bnNatGcdCanon0Chunks : Array (Array Instr) :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[#[
    .jtst 1 1 4, .ld8d 3 1 8 m64, .lshrI 3 3 32, .jmp 9, .lshrI 3 1 1, .cmpI 0 3 3 0 0,
    .movI 23 1, .movI 22 0, .select 3 3 22 23, .jtst 2 1 13, .ld8d 4 2 8 m64, .lshrI 4 4 32,
    .jmp 18, .lshrI 4 2 1, .cmpI 0 4 4 0 0, .movI 23 1, .movI 22 0, .select 4 4 22 23,
    .cmpI 5 5 3 33554430 0, .jnz 5 389, .cmpI 5 5 4 33554430 0, .jnz 5 388, .jnz 3 26, .jnz 4 26,
    .movI 23 1, .ret 23, .jeqI 3 0 378, .jeqI 4 0 368, .cmp 4 5 3 4 0, .select 3 5 3 4,
    .shlI 4 3 2 m64, .ld8d 12 0 33672 m64, .ld8d 5 0 33680 m64, .jeqI 12 0 367, .jult 5 4 366,
    .shlI 4 3 3 m64, .addM 6 12 4 m64, .shlI 4 3 4 m64, .addM 9 12 4 m64, .mulI 3 3 24 m64,
    .addM 4 12 3 m64, .mov 11 1, .call 1 11 13, .mov 5 2, .call 1 5 15, .mov 14 6, .call 2 12 1,
    .cmpI 6 1 1 0 0, .select 11 1 15 13, .select 3 1 13 15, .select 10 1 6 12, .select 14 1 12 6,
    .jneI 3 0 56, .mov 9 0, .call 3 9 0, .ret 0, .jeqI 3 1 80, .mov 13 11, .mov 15 10, .mov 8 4,
    .subI 1 13 1 m64, .shlI 21 1 3 m64, .addM 1 15 21 m64, .ld8 1 1 m64, .clz 2 1 0, .jeqI 2 0 96,
    .movI 4 64, .subM 4 4 2 m64, .shlM 1 1 2 64 m64, .subI 5 13 2 m64, .shlI 5 5 3 m64
  ], #[
    .addM 6 15 5 m64, .ld8 6 6 m64, .lshr 6 6 4 64, .or 1 1 6, .jeq 3 13 88, .addI 2 3 1 m64,
    .jeq 2 13 82, .movI 2 0, .jmp 101, .mov 8 14, .jmp 328, .subI 2 3 1 m64, .shlI 2 2 3 m64,
    .addM 2 14 2 m64, .ld8 2 2 m64, .lshr 2 2 4 64, .jmp 101, .addM 6 14 21 m64, .ld8 6 6 m64,
    .shlM 2 6 2 64 m64, .addM 5 14 5 m64, .ld8 5 5 m64, .lshr 4 5 4 64, .or 2 2 4, .jmp 101,
    .jeq 3 13 99, .movI 2 0, .jmp 101, .addM 2 14 21 m64, .ld8 2 2 m64, .lshrI 4 1 1,
    .lshrI 5 2 1, .movI 2 1, .movI 7 1, .movI 6 0, .movI 1 0, .juge 1 5 148, .jult 4 6 146,
    .subM 11 5 1 m64, .addM 10 5 2 m64, .addM 12 4 7 m64, .udiv 12 12 11, .subM 11 4 6 m64,
    .udiv 10 11 10, .jne 12 10 144, .jeqI 12 0 142, .mulM 10 12 1 m64, .addM 11 7 10 m64,
    .mulM 7 12 2 m64, .addM 10 6 7 m64, .mulM 6 12 5 m64, .subM 4 4 6 m64, .juge 10 4 168,
    .jult 5 1 162, .subM 6 4 10 m64, .addM 7 4 11 m64, .addM 12 5 2 m64, .udiv 6 12 6,
    .subM 12 5 1 m64, .udiv 7 12 7, .jne 6 7 156, .jeqI 6 0 150, .mulM 7 6 11 m64,
    .addM 1 1 7 m64, .mulM 7 6 10 m64, .addM 2 2 7 m64, .mulM 6 6 4 m64, .subM 5 5 6 m64
  ], #[
    .mov 7 11, .mov 6 10, .jmp 107, .movI 4 1, .jmp 173, .movI 4 1, .jmp 173, .movI 4 1, .jmp 173,
    .movI 4 1, .jmp 173, .mov 7 1, .mov 6 2, .mov 1 11, .mov 2 10, .movI 4 0, .jmp 173, .mov 7 1,
    .mov 6 2, .mov 1 11, .mov 2 10, .movI 4 0, .jmp 173, .mov 7 1, .mov 6 2, .mov 1 11, .mov 2 10,
    .movI 4 0, .jmp 173, .mov 7 1, .mov 6 2, .mov 1 11, .mov 2 10, .movI 4 0, .jeqI 6 0 286,
    .select 10 4 15 14, .select 11 4 13 3, .select 12 4 14 15, .select 16 4 3 13,
    .select 19 4 7 6, .select 20 4 6 7, .select 17 4 1 2, .select 18 4 2 1, .jeqI 13 0 211,
    .movI 4 0, .movI 1 0, .movI 5 0, .movI 6 0, .jult 1 11 190, .movI 3 0, .jmp 193,
    .shlI 2 1 3 m64, .addM 2 10 2 m64, .ld8 3 2 m64, .jult 1 16 196, .movI 2 0, .jmp 199,
    .shlI 2 1 3 m64, .addM 2 12 2 m64, .ld8 2 2 m64, .umulw 3 7 3 19 64 m64, .movI 22 0,
    .addc 3 5 3 5 22 64 m64, .addc 5 7 7 22 5 64 m64, .umulw 7 2 2 20 64 m64,
    .addc 7 6 7 6 22 64 m64, .addc 6 2 2 22 6 64 m64, .subb 2 4 3 7 4 m64, .shlI 3 1 3 m64,
    .addM 3 9 3 m64, .st8 2 3, .incjlt 1 13 187, .jeqI 13 0 240, .movI 4 0, .movI 1 0, .movI 5 0
  ], #[
    .movI 6 0, .jult 1 11 219, .movI 2 0, .jmp 222, .shlI 2 1 3 m64, .addM 2 10 2 m64,
    .ld8 2 2 m64, .jult 1 16 225, .movI 3 0, .jmp 228, .shlI 3 1 3 m64, .addM 3 12 3 m64,
    .ld8 3 3 m64, .umulw 3 7 3 18 64 m64, .movI 22 0, .addc 3 5 3 5 22 64 m64,
    .addc 5 7 7 22 5 64 m64, .umulw 7 2 2 17 64 m64, .addc 7 6 7 6 22 64 m64,
    .addc 6 2 2 22 6 64 m64, .subb 2 4 3 7 4 m64, .shlI 3 1 3 m64, .addM 3 8 3 m64, .st8 2 3,
    .incjlt 1 13 216, .jneI 13 0 248, .mov 3 13, .jneI 13 0 262, .mov 1 13, .mov 2 9, .mov 9 15,
    .mov 4 14, .jmp 314, .addM 1 9 21 m64, .ld8 1 1 m64, .jneI 1 0 260, .mov 3 13,
    .subI 3 3 1 m64, .jeqI 3 0 242, .subI 1 3 1 m64, .shlI 1 1 3 m64, .addM 1 9 1 m64,
    .ld8 1 1 m64, .jneI 1 0 242, .jmp 252, .mov 3 13, .jmp 242, .addM 1 8 21 m64, .ld8 1 1 m64,
    .jneI 1 0 272, .mov 1 13, .subI 1 1 1 m64, .jneI 1 0 277, .mov 2 9, .mov 9 15, .mov 4 14,
    .jmp 314, .mov 1 13, .mov 2 9, .mov 9 15, .mov 4 14, .jmp 314, .subI 2 1 1 m64,
    .shlI 2 2 3 m64, .addM 2 8 2 m64, .ld8 2 2 m64, .jeqI 2 0 266, .mov 2 9, .mov 9 15, .mov 4 14
  ], #[
    .jmp 314, .mov 16 13, .mov 17 14, .mov 18 3, .mov 19 9, .mov 20 8, .call 4 15 0,
    .subI 1 3 1 m64, .shlI 1 1 3 m64, .addM 1 8 1 m64, .ld8 1 1 m64, .jneI 1 0 303, .mov 1 3,
    .subI 1 1 1 m64, .jneI 1 0 307, .mov 2 14, .mov 4 15, .jmp 314, .mov 1 3, .mov 2 14,
    .mov 4 15, .jmp 314, .subI 2 1 1 m64, .shlI 2 2 3 m64, .addM 2 8 2 m64, .ld8 2 2 m64,
    .jeqI 2 0 298, .mov 2 14, .mov 4 15, .jneI 1 0 319, .mov 1 2, .mov 2 3, .call 3 0 0, .ret 0,
    .jeqI 1 1 326, .mov 13 3, .mov 3 1, .mov 15 2, .mov 14 8, .mov 8 4, .jmp 60, .mov 11 3,
    .mov 10 2, .ld8 1 8 m64, .jeqI 11 1 337, .mov 12 8, .mov 14 9, .mov 15 4, .movI 13 1,
    .call 4 10 0, .ld8 2 4 m64, .jmp 338, .ld8 2 10 m64, .jneI 2 0 344, .st8 1 10, .mov 9 0,
    .movI 11 1, .call 3 9 0, .ret 0, .ctz 4 1 64, .ctz 3 2 64, .cmp 2 5 4 3 0, .select 5 5 4 3,
    .lshr 1 1 4 64, .lshr 2 2 3 64, .jne 1 2 357, .shlM 1 1 5 64 m64, .st8 1 10, .mov 9 0,
    .movI 11 1, .call 3 9 0, .ret 0, .cmp 2 3 1 2 0, .select 4 3 2 1, .select 2 3 1 2,
    .subM 1 4 2 m64, .ctz 3 1 64, .lshr 1 1 3 64, .jne 1 2 357, .shlM 1 1 5 64 m64, .jmp 352
  ], #[
    .trap, .trap, .ld8d 2 0 33672 m64, .ld8d 4 0 33680 m64, .jeqI 2 0 377, .jult 4 3 376,
    .call 1 1 3, .mov 1 0, .call 3 1 0, .ret 0, .trap, .trap, .ld8d 3 0 33672 m64,
    .ld8d 1 0 33680 m64, .jeqI 3 0 387, .jult 1 4 386, .call 1 2 4, .mov 2 0, .call 3 2 0, .ret 0,
    .trap, .trap, .trap, .trap
  ]]

/-- Canonical 0-based closure fn 0: `bn_nat_gcd` (`390` ops, `24` slots). -/
@[expose] public def bnNatGcdCanon0 : Array Instr :=
  bnNatGcdCanon0Chunks.flatten

/-- Canonical 0-based closure fn 1: `bn_load_nat` (`21` ops, `6` slots). -/
@[expose] public def bnNatGcdCanon1 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jtst 0 1 14, .ld8d 2 0 8 m64, .lshrI 3 2 32, .addI 5 0 16 m64, .jneI 3 0 6, .ret 3,
    .movI 0 0, .shlI 2 0 3 m64, .addM 4 1 2 m64, .addM 2 5 2 m64, .ld8 2 2 m64, .st8 2 4,
    .incjlt 0 3 7, .ret 3, .lshrI 0 0 1, .jeqI 0 0 19, .st8 0 1, .movI 0 1, .ret 0, .movI 0 0,
    .ret 0
  ]

/-- Canonical 0-based closure fn 2: `bn_cmp` (`50` ops, `6` slots). -/
@[expose] public def bnNatGcdCanon2 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 1 0 13, .subI 4 1 1 m64, .shlI 4 4 3 m64, .addM 4 0 4 m64, .ld8 4 4 m64, .jneI 4 0 13,
    .subI 1 1 1 m64, .jeqI 1 0 13, .subI 4 1 1 m64, .shlI 4 4 3 m64, .addM 4 0 4 m64,
    .ld8 4 4 m64, .jeqI 4 0 6, .jeqI 3 0 26, .subI 4 3 1 m64, .shlI 4 4 3 m64, .addM 4 2 4 m64,
    .ld8 4 4 m64, .jneI 4 0 26, .subI 3 3 1 m64, .jeqI 3 0 26, .subI 4 3 1 m64, .shlI 4 4 3 m64,
    .addM 4 2 4 m64, .ld8 4 4 m64, .jeqI 4 0 19, .jult 1 3 48, .jult 3 1 46, .jneI 1 0 31,
    .movI 0 0, .jmp 45, .subI 1 1 1 m64, .shlI 4 1 3 m64, .addM 3 0 4 m64, .ld8 3 3 m64,
    .addM 4 2 4 m64, .ld8 4 4 m64, .jult 3 4 44, .jult 4 3 42, .jneI 1 0 31, .movI 0 0, .jmp 45,
    .movI 0 1, .jmp 45, .movI 0 m64, .ret 0, .movI 0 1, .ret 0, .movI 0 m64, .ret 0
  ]

/-- Canonical 0-based closure fn 3: `bn_nat_from_limbs` (`41` ops, `8` slots). -/
@[expose] public def bnNatGcdCanon3 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jneI 2 0 3, .movI 7 1, .ret 7, .subI 3 2 1 m64, .shlI 3 3 3 m64, .addM 3 1 3 m64,
    .ld8 3 3 m64, .jneI 3 0 17, .subI 2 2 1 m64, .jneI 2 0 12, .movI 7 1, .ret 7, .subI 3 2 1 m64,
    .shlI 3 3 3 m64, .addM 3 1 3 m64, .ld8 3 3 m64, .jeqI 3 0 8, .jeqI 2 0 39, .jneI 2 1 25,
    .ld8 3 1 m64, .cmpI 2 4 3 9223372036854775808 0, .jeqI 4 0 25, .shlI 0 3 1 m64, .orI 0 0 1,
    .ret 0, .mov 3 0, .mov 4 2, .call 5 3 5, .addI 6 5 16 m64, .jneI 2 0 31, .ret 5, .movI 0 0,
    .shlI 3 0 3 m64, .addM 4 6 3 m64, .addM 3 1 3 m64, .ld8 3 3 m64, .st8 3 4, .incjlt 0 2 32,
    .ret 5, .movI 7 1, .ret 7
  ]

/-- Chunked canonical 0-based closure fn 4 (`bn_divmod`, `439` ops across `≤ 79`-op chunks). -/
@[expose] public def bnNatGcdCanon4Chunks : Array (Array Instr) :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[#[
    .jeqI 1 0 438, .jeqI 3 0 437, .jult 1 3 416, .jneI 1 1 12, .jneI 3 1 12, .ld8 0 0 m64,
    .ld8 1 2 m64, .udiv 2 0 1, .st8 2 4, .urem 0 0 1, .st8 0 5, .ret 0, .subI 6 3 1 m64,
    .shlI 27 6 3 m64, .addM 6 2 27 m64, .ld8 19 6 m64, .clz 22 19 0, .jne 1 3 54, .jnz 22 54,
    .jneI 3 0 42, .movI 1 0, .movI 2 1, .movI 28 0, .select 2 1 28 2, .st8 2 4, .cmpI 5 2 3 2 0,
    .jeqI 2 0 32, .movI 2 1, .shlI 6 2 3 m64, .addM 6 4 6 m64, .st8 28 6, .incjlt 2 3 28,
    .jeqI 1 0 41, .jeqI 3 0 41, .movI 1 0, .shlI 2 1 3 m64, .addM 4 5 2 m64, .addM 2 0 2 m64,
    .ld8 2 2 m64, .st8 2 4, .incjlt 1 3 35, .ret 0, .movI 6 0, .movI 1 0, .shlI 7 6 3 m64,
    .addM 8 0 7 m64, .ld8 8 8 m64, .addM 9 2 7 m64, .ld8 9 9 m64, .subb 8 1 8 9 1 m64,
    .addM 7 5 7 m64, .st8 8 7, .incjlt 6 3 44, .jmp 21, .jeqI 22 0 67, .jeqI 3 1 66,
    .shlM 6 19 22 64 m64, .subI 7 3 2 m64, .shlI 7 7 3 m64, .addM 7 2 7 m64, .ld8 7 7 m64,
    .movI 30 64, .subM 8 30 22 m64, .lshr 7 7 8 64, .or 19 6 7, .jmp 67, .shlM 19 19 22 64 m64,
    .cmpI 5 6 19 18446744069414584320 0, .jnz 6 161, .lshrI 6 19 32, .addI 6 6 1 m64,
    .movI 29 m64, .udiv 6 29 6, .subI 6 6 4294967296 m64, .shlI 6 6 32 m64,
    .umulw 8 7 6 19 64 m64, .addM 7 7 19 m64, .subM 7 29 7 m64, .umulw 9 8 7 6 64 m64
  ], #[
    .addM 6 6 7 m64, .addM 6 6 8 m64, .umulw 8 7 6 19 64 m64, .addM 7 7 19 m64, .subM 7 29 7 m64,
    .umulw 9 8 7 6 64 m64, .addM 6 6 7 m64, .addM 23 6 8 m64, .umulw 6 7 23 19 64 m64, .movI 28 0,
    .addc 7 8 7 19 28 64 m64, .jnz 8 414, .movI 29 m64, .subM 7 29 7 m64, .subM 6 29 6 m64,
    .jneI 7 0 412, .juge 6 19 410, .jeqI 3 1 340, .jeqI 22 0 178, .movI 30 64, .subM 9 30 22 m64,
    .jneI 1 0 166, .movI 18 0, .jeqI 3 0 114, .movI 0 0, .movI 6 0, .shlI 8 0 3 m64,
    .addM 7 2 8 m64, .ld8 7 7 m64, .addM 8 5 8 m64, .shlM 10 7 22 64 m64, .or 6 10 6, .st8 6 8,
    .lshr 6 7 9 64, .incjlt 0 3 105, .subI 0 3 2 m64, .shlI 0 0 3 m64, .addM 0 5 0 m64,
    .ld8 25 0 m64, .subM 26 1 3 m64, .addI 21 26 1 m64, .jneI 21 0 198, .movI 7 0, .jeqI 22 0 326,
    .movI 30 64, .subM 9 30 22 m64, .cmpI 5 0 3 2 0, .jeqI 0 0 142, .movI 0 0, .shlI 2 0 3 m64,
    .addM 6 5 2 m64, .addM 2 4 2 m64, .ld8 2 2 m64, .lshr 2 2 22 64, .addI 0 0 1 m64,
    .shlI 8 0 3 m64, .addM 8 4 8 m64, .ld8 8 8 m64, .shlM 8 8 9 64 m64, .or 2 2 8, .st8 2 6,
    .addI 2 0 1 m64, .jult 2 3 128, .addM 0 5 27 m64, .addM 2 4 27 m64, .ld8 2 2 m64,
    .lshr 2 2 22 64, .st8 2 0, .jeqI 26 0 158, .movI 0 0, .addI 2 0 1 m64, .shlI 2 2 3 m64
  ], #[
    .addM 2 4 2 m64, .addM 5 3 0 m64, .shlI 5 5 3 m64, .addM 5 4 5 m64, .ld8 5 5 m64, .st8 5 2,
    .incjlt 0 26 149, .st8 7 4, .jult 21 1 335, .ret 0, .cmpI 0 6 19 18446744069414584320 0,
    .negM 7 19 m64, .movI 8 4294967297, .select 23 6 8 7, .jmp 87, .movI 6 0, .movI 18 0,
    .shlI 8 6 3 m64, .addM 7 0 8 m64, .ld8 7 7 m64, .addM 8 4 8 m64, .shlM 10 7 22 64 m64,
    .or 10 10 18, .st8 10 8, .lshr 18 7 9 64, .incjlt 6 1 168, .jmp 102, .jeqI 1 0 186, .movI 6 0,
    .shlI 7 6 3 m64, .addM 8 4 7 m64, .addM 7 0 7 m64, .ld8 7 7 m64, .st8 7 8, .incjlt 6 1 180,
    .jneI 3 0 189, .movI 18 0, .jmp 114, .movI 0 0, .shlI 6 0 3 m64, .addM 7 5 6 m64,
    .addM 6 2 6 m64, .ld8 6 6 m64, .st8 6 7, .incjlt 0 3 190, .movI 18 0, .jmp 114, .mov 20 21,
    .subI 20 20 1 m64, .addM 6 20 3 m64, .subI 0 6 1 m64, .shlI 0 0 3 m64, .addM 24 4 0 m64,
    .ld8 2 24 m64, .juge 18 19 241, .umulw 7 0 23 18 64 m64, .addc 7 8 7 2 28 64 m64,
    .addc 0 8 0 18 8 64 m64, .addI 0 0 1 m64, .mulM 8 0 19 m64, .subM 2 2 8 m64, .cmp 4 8 2 7 0,
    .subI 7 0 1 m64, .addM 9 2 19 m64, .select 7 8 7 0, .select 0 8 9 2, .cmp 5 2 0 19 0,
    .addI 9 7 1 m64, .subM 8 0 19 m64, .select 7 2 9 7, .select 0 2 8 0, .subI 2 6 2 m64,
    .shlI 2 2 3 m64, .addM 2 4 2 m64, .ld8 2 2 m64, .umulw 8 6 7 25 64 m64, .jult 0 6 230
  ], #[
    .jne 6 0 242, .juge 2 8 242, .subI 7 7 1 m64, .addM 0 0 19 m64, .jult 0 19 242,
    .umulw 8 6 7 25 64 m64, .jult 0 6 239, .jne 6 0 242, .juge 2 8 242, .subI 7 7 1 m64, .jmp 242,
    .subI 7 7 1 m64, .jmp 242, .movI 7 m64, .shlI 0 20 3 m64, .addM 6 4 0 m64, .cmpI 5 0 3 4 0,
    .jnz 0 266, .movI 0 0, .movI 2 0, .jult 0 3 313, .juge 18 2 262, .subI 7 7 1 m64, .mov 0 5,
    .mov 2 3, .movI 8 0, .ld8 9 6 m64, .ld8 10 0 m64, .addc 9 8 9 10 8 64 m64, .st8 9 6,
    .addI 6 6 8 m64, .addI 0 0 8 m64, .subI 2 2 1 m64, .jneI 2 0 254, .jeqI 20 0 122,
    .ld8 18 24 m64, .st8 7 24, .jmp 199, .movI 0 0, .movI 2 0, .shlI 8 0 3 m64, .addM 9 5 8 m64,
    .ld8 9 9 m64, .umulw 10 9 9 7 64 m64, .addc 11 12 10 2 28 64 m64, .addI 2 0 1 m64,
    .shlI 2 2 3 m64, .addM 10 5 2 m64, .ld8 10 10 m64, .umulw 13 10 10 7 64 m64,
    .addc 12 13 13 9 12 64 m64, .addI 9 0 2 m64, .shlI 9 9 3 m64, .addM 14 5 9 m64,
    .ld8 14 14 m64, .umulw 15 14 14 7 64 m64, .addc 13 15 15 10 13 64 m64, .addI 10 0 3 m64,
    .shlI 10 10 3 m64, .addM 16 5 10 m64, .ld8 16 16 m64, .umulw 17 16 16 7 64 m64,
    .addc 14 15 17 14 15 64 m64, .addc 15 16 16 28 15 64 m64, .addM 8 6 8 m64, .ld8 16 8 m64,
    .subb 16 11 16 11 28 m64, .st8 16 8, .addM 2 6 2 m64, .ld8 8 2 m64, .subb 11 8 8 12 11 m64
  ], #[
    .st8 11 2, .addM 2 6 9 m64, .ld8 9 2 m64, .subb 9 8 9 13 8 m64, .st8 9 2, .addM 2 6 10 m64,
    .ld8 9 2 m64, .subb 9 8 9 14 8 m64, .st8 9 2, .addc 2 8 15 28 8 64 m64, .addI 0 0 4 m64,
    .addI 8 0 4 m64, .juge 3 8 268, .jmp 248, .shlI 8 0 3 m64, .addM 9 5 8 m64, .ld8 9 9 m64,
    .umulw 10 9 9 7 64 m64, .addc 11 10 10 2 28 64 m64, .addM 2 6 8 m64, .ld8 8 2 m64,
    .subb 11 8 8 11 28 m64, .st8 11 2, .addc 2 9 9 28 10 64 m64, .addc 2 8 2 28 8 64 m64,
    .incjlt 0 3 313, .jmp 249, .jeqI 3 0 147, .movI 0 0, .shlI 2 0 3 m64, .addM 6 5 2 m64,
    .addM 2 4 2 m64, .ld8 2 2 m64, .st8 2 6, .incjlt 0 3 328, .jmp 147, .shlI 0 21 3 m64,
    .addM 0 4 0 m64, .st8 28 0, .incjlt 21 1 335, .ret 0, .jeqI 22 0 384, .movI 30 64,
    .subM 10 30 22 m64, .subI 2 1 1 m64, .shlI 2 2 3 m64, .addM 2 0 2 m64, .ld8 2 2 m64,
    .lshr 2 2 10 64, .subI 1 1 1 m64, .shlI 6 1 3 m64, .addM 3 0 6 m64, .ld8 3 3 m64,
    .shlM 7 3 22 64 m64, .jneI 1 0 356, .movI 3 0, .jmp 361, .subI 3 1 1 m64, .shlI 3 3 3 m64,
    .addM 3 0 3 m64, .ld8 3 3 m64, .lshr 3 3 10 64, .or 3 7 3, .umulw 7 8 23 2 64 m64,
    .addc 7 9 7 3 28 64 m64, .addc 2 8 8 2 9 64 m64, .addI 2 2 1 m64, .mulM 8 2 19 m64,
    .subM 3 3 8 m64, .cmp 4 8 3 7 0, .subI 7 2 1 m64, .addM 9 3 19 m64, .select 7 8 7 2
  ], #[
    .select 2 8 9 3, .cmp 5 3 2 19 0, .addI 9 7 1 m64, .subM 8 2 19 m64, .select 7 3 9 7,
    .select 2 3 8 2, .addM 3 4 6 m64, .st8 7 3, .jneI 1 0 348, .lshr 0 2 22 64, .st8 0 5, .ret 0,
    .movI 2 0, .subI 1 1 1 m64, .shlI 6 1 3 m64, .addM 3 0 6 m64, .ld8 3 3 m64,
    .umulw 7 8 23 2 64 m64, .addc 7 9 7 3 28 64 m64, .addc 2 8 8 2 9 64 m64, .addI 2 2 1 m64,
    .mulM 8 2 19 m64, .subM 3 3 8 m64, .cmp 4 8 3 7 0, .subI 7 2 1 m64, .addM 9 3 19 m64,
    .select 7 8 7 2, .select 2 8 9 3, .cmp 5 3 2 19 0, .addI 9 7 1 m64, .subM 8 2 19 m64,
    .select 7 3 9 7, .select 2 3 8 2, .addM 3 4 6 m64, .st8 7 3, .jneI 1 0 385, .st8 2 5, .ret 0,
    .addI 23 23 1 m64, .jmp 87, .addI 23 23 1 m64, .jmp 87, .subI 23 23 1 m64, .jmp 87,
    .jneI 1 0 420, .movI 2 0, .jult 2 3 431, .ret 0, .movI 2 0, .shlI 6 2 3 m64, .addM 7 5 6 m64,
    .addM 8 0 6 m64, .ld8 8 8 m64, .st8 8 7, .addM 6 4 6 m64, .movI 28 0, .st8 28 6,
    .incjlt 2 1 421, .jmp 418, .shlI 0 2 3 m64, .addM 0 5 0 m64, .movI 28 0, .st8 28 0,
    .incjlt 2 3 431, .ret 0, .ret 0, .ret 0
  ]]

/-- Canonical 0-based closure fn 4: `bn_divmod` (`439` ops, `31` slots). -/
@[expose] public def bnNatGcdCanon4 : Array Instr :=
  bnNatGcdCanon4Chunks.flatten

/-- Canonical 0-based closure fn 5: `lcnf_nat_alloc` (`29` ops, `5` slots). -/
@[expose] public def bnNatGcdCanon5 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .cmpI 0 2 1 0 0, .movI 3 1, .select 3 2 3 1, .cmpI 5 1 3 33554430 0, .jnz 1 28,
    .shlI 1 3 3 m64, .addI 1 1 16 m64, .cmpI 2 2 1 65536 0, .movI 4 0, .select 2 2 1 4,
    .call 6 0 1, .shlI 0 2 32 m64, .orI 0 0 1, .orI 0 0 18014398509481984000, .st8 0 1,
    .addI 0 1 8 m64, .shlI 2 3 32 m64, .or 2 3 2, .st8 2 0, .jneI 3 0 21, .ret 1, .movI 0 0,
    .addI 2 0 2 m64, .shlI 2 2 3 m64, .addM 2 1 2 m64, .st8 4 2, .incjlt 0 3 22, .ret 1, .trap
  ]

/-- Canonical 0-based closure fn 6: `lcnf_alloc` (`85` ops, `7` slots). -/
@[expose] public def bnNatGcdCanon6 : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .cmpI 5 2 1 268435449 0, .jnz 2 84, .addI 1 1 7 m64, .andI 4 1 18446744073709551608,
    .cmpI 2 1 4 16 0, .jnz 1 83, .lshrI 1 4 3, .cmpI 2 2 1 64 0, .jnz 2 43, .addI 5 0 33536 m64,
    .ld8 1 5 m64, .jeqI 1 0 32, .ld8d 2 1 16 m64, .jeq 2 4 21, .mov 2 1, .ld8d 1 2 8 m64,
    .jeqI 1 0 32, .ld8d 3 1 16 m64, .jeq 3 4 22, .mov 2 1, .jmp 15, .movI 2 0, .ld8d 3 1 8 m64,
    .jneI 2 0 26, .st8 3 5, .jmp 27, .st8d 3 2 8, .addI 2 0 33648 m64, .ld8 3 2 m64,
    .addI 3 3 1 m64, .st8 3 2, .jmp 65, .addI 2 0 33552 m64, .ld8 1 2 m64, .ld8d 3 0 33560 m64,
    .jult 3 1 42, .subM 3 3 1 m64, .jult 3 4 41, .addM 3 1 4 m64, .st8 3 2, .jmp 65, .trap, .trap,
    .addI 2 0 33024 m64, .shlI 1 1 3 m64, .addM 2 2 1 m64, .ld8 1 2 m64, .jneI 1 0 59,
    .addI 2 0 33552 m64, .ld8 1 2 m64, .ld8d 3 0 33560 m64, .jult 3 1 58, .subM 3 3 1 m64,
    .jult 3 4 57, .addM 3 1 4 m64, .st8 3 2, .jmp 65, .trap, .trap, .ld8d 3 1 8 m64, .st8 3 2,
    .addI 2 0 33648 m64, .ld8 3 2 m64, .addI 3 3 1 m64, .st8 3 2, .addI 2 0 33608 m64,
    .ld8 3 2 m64, .addI 3 3 1 m64, .st8 3 2, .addI 2 0 33664 m64, .ld8 3 2 m64, .addM 3 3 4 m64,
    .st8 3 2, .addI 3 0 33624 m64, .ld8 2 3 m64, .addI 2 2 1 m64, .st8 2 3, .addI 0 0 33632 m64,
    .ld8 3 0 m64, .jult 3 2 81, .ret 1, .st8 2 0, .ret 1, .trap, .trap
  ]

/-- Full 7-function canonical call closure for Lehmer `bn_nat_gcd`. -/
@[expose] public def bnNatGcdCanonFns : Array CanonClosureFn := #[
  ⟨3, 1, 24, bnNatGcdCanon0⟩,
  ⟨2, 1, 6, bnNatGcdCanon1⟩,
  ⟨4, 1, 6, bnNatGcdCanon2⟩,
  ⟨3, 1, 8, bnNatGcdCanon3⟩,
  ⟨6, 0, 31, bnNatGcdCanon4⟩,
  ⟨2, 1, 5, bnNatGcdCanon5⟩,
  ⟨2, 1, 7, bnNatGcdCanon6⟩
]

public theorem bnNatGcdCanonFns_size : bnNatGcdCanonFns.size = 7 := rfl

/-- Decidable check that `code[entry + idx .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg`. -/
@[expose] public def checkCodeSegRelocCallAux (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size)
    (idx : Nat) : Bool :=
  if h : idx < seg.size then
    (code[entry.toNat + idx]'(by omega) == relocCallInstr entry fnMap (seg[idx]'h)) &&
      checkCodeSegRelocCallAux code entry fnMap seg hle (idx + 1)
  else
    true
termination_by seg.size - idx

/-- Decidable check that `code[entry .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg`. -/
@[expose] public def checkCodeSegRelocCall (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) : Bool :=
  if hle : entry.toNat + seg.size ≤ code.size then
    checkCodeSegRelocCallAux code entry fnMap seg hle 0
  else
    false

private theorem checkCodeSegRelocCallAux_sound (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegRelocCallAux code entry fnMap seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) →
        code[entry.toNat + i]'(by omega) = relocCallInstr entry fnMap (seg[i]'hi)
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegRelocCallAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegRelocCallAux_sound code entry fnMap seg hle (idx + 1) hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegRelocCall_sound {code seg : Array Instr} {entry : UInt32}
    {fnMap : Array UInt32} (h : checkCodeSegRelocCall code entry fnMap seg = true) :
    ∃ hle : entry.toNat + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size),
        code[entry.toNat + i]'(by omega) = relocCallInstr entry fnMap (seg[i]'hi) := by
  unfold checkCodeSegRelocCall at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi =>
      checkCodeSegRelocCallAux_sound code entry fnMap seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

/-- Pointwise canonical instruction equivalence accepting exact matches plus semantics-preserving
RB64 canonicalizations (`cmp 2 d b a 0 ↔ cmp 4 d a b 0`,
`addI d a (0 - imm) m64 ↔ subI d a imm m64`). -/
@[expose] public def relocCallInstrEquiv (actual expected : Instr) : Bool :=
  actual == expected ||
  match expected, actual with
  | .cmp 4 d a b 0, .cmp 2 d' b' a' 0 => d' == d && b' == b && a' == a
  | .subI d a imm m, .addI d' a' imm' m' =>
    m == 0xffffffffffffffff && m' == 0xffffffffffffffff &&
    d' == d && a' == a && imm' == (0 - imm)
  | _, _ => false

/-- Decidable check that `code[entry + idx .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg` modulo `relocCallInstrEquiv`. -/
@[expose] public def checkCodeSegRelocCallEquivAux (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size)
    (idx : Nat) : Bool :=
  if h : idx < seg.size then
    relocCallInstrEquiv (code[entry.toNat + idx]'(by omega))
      (relocCallInstr entry fnMap (seg[idx]'h)) &&
      checkCodeSegRelocCallEquivAux code entry fnMap seg hle (idx + 1)
  else
    true
termination_by seg.size - idx

/-- Decidable check that `code[entry .. entry + seg.size)` matches
`relocCallInstr entry fnMap seg` modulo `relocCallInstrEquiv`. -/
@[expose] public def checkCodeSegRelocCallEquiv (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) : Bool :=
  if hle : entry.toNat + seg.size ≤ code.size then
    checkCodeSegRelocCallEquivAux code entry fnMap seg hle 0
  else
    false

private theorem checkCodeSegRelocCallEquivAux_sound (code : Array Instr) (entry : UInt32)
    (fnMap : Array UInt32) (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegRelocCallEquivAux code entry fnMap seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) →
        relocCallInstrEquiv (code[entry.toNat + i]'(by omega))
          (relocCallInstr entry fnMap (seg[i]'hi)) = true
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegRelocCallEquivAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegRelocCallEquivAux_sound code entry fnMap seg hle (idx + 1)
        hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegRelocCallEquiv_sound {code seg : Array Instr} {entry : UInt32}
    {fnMap : Array UInt32} (h : checkCodeSegRelocCallEquiv code entry fnMap seg = true) :
    ∃ hle : entry.toNat + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size),
        relocCallInstrEquiv (code[entry.toNat + i]'(by omega))
          (relocCallInstr entry fnMap (seg[i]'hi)) = true := by
  unfold checkCodeSegRelocCallEquiv at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi =>
      checkCodeSegRelocCallEquivAux_sound code entry fnMap seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

/-- Decidable check that function `fnMap[k]` of `P` matches canonical closure slot `k`. -/
@[expose] public def checkBnNatGcdCanonSlot (P : Prog) (fnMap : Array UInt32) (k : Nat) : Bool :=
  match fnMap[k]?, bnNatGcdCanonFns[k]? with
  | some fIdx, some cf =>
    match P.fns[fIdx.toNat]? with
    | none => false
    | some info =>
      info.arity == cf.arity &&
      info.retCount == cf.retCount &&
      info.numSlots == cf.numSlots &&
      info.codeLen.toNat == cf.code.size &&
      checkCodeSegRelocCallEquiv P.code info.entry fnMap cf.code
  | _, _ => false

private theorem array_flatten_all {α : Type} (xs : Array (Array α)) (p : α → Bool) :
    xs.flatten.toList.all p = xs.toList.all (fun a => a.toList.all p) := by
  rw [Array.toList_flatten, List.all_flatten]
  simp [List.all_map, Function.comp_def]

private theorem array_flatten_size {α : Type} (xs : Array (Array α)) :
    xs.flatten.size = (xs.toList.map Array.size).sum := by
  rw [Array.size_flatten, ← Array.sum_toList, Array.toList_map]

private theorem array_flatten_last_getD {α : Type} (xs : Array (Array α)) {i : Nat}
    (hsz : xs.size = i + 1) (hb : 0 < (xs[i]'(by omega)).size) (d : α) :
    xs.flatten.getD (xs.flatten.size - 1) d =
      (xs[i]'(by omega)).getD ((xs[i]'(by omega)).size - 1) d := by
  let b : Array α := xs[i]'(by omega)
  change xs.flatten.getD (xs.flatten.size - 1) d = b.getD (b.size - 1) d
  have hb' : 0 < b.size := hb
  have hbl : 0 < b.toList.length := by rw [← Array.size_eq_length_toList]; exact hb'
  have hlen : xs.toList.length = i + 1 := by rw [← Array.size_eq_length_toList]; exact hsz
  have hdrop : xs.toList.drop i = [b] := by
    have h1 := List.getElem_cons_drop (as := xs.toList) (i := i) (by omega)
    rw [List.drop_of_length_le (by omega : xs.toList.length ≤ i + 1)] at h1
    simpa [b, Array.getElem_toList] using h1.symm
  have hxs : xs.toList = xs.toList.take i ++ [b] := by
    rw [← hdrop, List.take_append_drop]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  have hszF : xs.flatten.size = xs.flatten.toList.length := Array.size_eq_length_toList
  have hszB : b.size = b.toList.length := Array.size_eq_length_toList
  rw [hszF, hszB, Array.toList_flatten, hxs]
  simp only [List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append]
  rw [List.getElem?_append_right (by omega)]
  have h2 : (List.map Array.toList (xs.toList.take i)).flatten.length + b.toList.length - 1 -
      (List.map Array.toList (xs.toList.take i)).flatten.length = b.toList.length - 1 := by omega
  rw [h2]

/-- Number of instructions in canonical fn 0 (`bn_nat_gcd`). -/
public theorem bnNatGcdCanon0_size : bnNatGcdCanon0.size = 390 := by
  rw [bnNatGcdCanon0, array_flatten_size]
  decide

/-- Number of instructions in canonical fn 4 (`bn_divmod`). -/
public theorem bnNatGcdCanon4_size : bnNatGcdCanon4.size = 439 := by
  rw [bnNatGcdCanon4, array_flatten_size]
  decide

/-- Chunked `List.all` equivalence for canonical fn 0 (`bn_nat_gcd`). -/
public theorem bnNatGcdCanon0_all (p : Instr → Bool) :
    bnNatGcdCanon0.toList.all p = bnNatGcdCanon0Chunks.toList.all (fun a => a.toList.all p) :=
  array_flatten_all bnNatGcdCanon0Chunks p

/-- Chunked `List.all` equivalence for canonical fn 4 (`bn_divmod`). -/
public theorem bnNatGcdCanon4_all (p : Instr → Bool) :
    bnNatGcdCanon4.toList.all p = bnNatGcdCanon4Chunks.toList.all (fun a => a.toList.all p) :=
  array_flatten_all bnNatGcdCanon4Chunks p

/-- Last instruction of canonical fn 0 (`bn_nat_gcd`) is `.trap`. -/
public theorem bnNatGcdCanon0_last :
    bnNatGcdCanon0.getD (bnNatGcdCanon0.size - 1) .trap = .trap := by
  rw [bnNatGcdCanon0, array_flatten_last_getD bnNatGcdCanon0Chunks (i := 5) rfl (by decide) .trap]
  decide

/-- Last instruction of canonical fn 4 (`bn_divmod`) is `.ret 0`. -/
public theorem bnNatGcdCanon4_last :
    bnNatGcdCanon4.getD (bnNatGcdCanon4.size - 1) .trap = .ret 0 := by
  rw [bnNatGcdCanon4, array_flatten_last_getD bnNatGcdCanon4Chunks (i := 5) rfl (by decide) .trap]
  decide

/-- Check that every `.call c` inside `bnNatGcdCanonFns[k]` has `c < 7` (static closure check). -/
public theorem bnNatGcdCanon_calls_closed :
    (bnNatGcdCanonFns.toList.all fun cf => cf.code.toList.all fun ins =>
      match ins with
      | .call c _ _ => decide (c.toNat < 7)
      | _ => true) = true := by
  simp only [bnNatGcdCanonFns, List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true,
    bnNatGcdCanon0_all, bnNatGcdCanon4_all, Bool.and_eq_true]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Check `0 ≤ k < 7` closure match plus root entry liveness and uniqueness. -/
@[expose] public def checkBnNatGcdCanonWith (P : Prog) (fnMap : Array UInt32) : Bool :=
  fnMap.size == 7 &&
  checkBnNatGcdCanonSlot P fnMap 0 &&
  checkBnNatGcdCanonSlot P fnMap 1 &&
  checkBnNatGcdCanonSlot P fnMap 2 &&
  checkBnNatGcdCanonSlot P fnMap 3 &&
  checkBnNatGcdCanonSlot P fnMap 4 &&
  checkBnNatGcdCanonSlot P fnMap 5 &&
  checkBnNatGcdCanonSlot P fnMap 6 &&
  match fnMap[0]? with
  | none => false
  | some rootIdx =>
    match P.fns[rootIdx.toNat]? with
    | none => false
    | some info =>
      checkEntryArgsLive P rootIdx.toNat 3 &&
      checkFnEntryUnique P rootIdx.toNat info.entry.toNat

/-- Extract per-slot structural guarantees from `checkBnNatGcdCanonWith`. -/
public theorem checkBnNatGcdCanonWith_slot {P : Prog} {fnMap : Array UInt32}
    (h : checkBnNatGcdCanonWith P fnMap = true) {k : Nat} (hk : k < 7) :
    ∃ (hfMap : k < fnMap.size) (hfn : (fnMap[k]'hfMap).toNat < P.fns.size),
      let cf := bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)
      let info := P.fns[(fnMap[k]'hfMap).toNat]'hfn
      info.arity = cf.arity ∧
      info.retCount = cf.retCount ∧
      info.numSlots = cf.numSlots ∧
      info.codeLen.toNat = cf.code.size ∧
      checkCodeSegRelocCallEquiv P.code info.entry fnMap cf.code = true := by
  unfold checkBnNatGcdCanonWith at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsz : fnMap.size = 7 := h.1.1.1.1.1.1.1.1
  have hslot : checkBnNatGcdCanonSlot P fnMap k = true := by
    match k with
    | 0 => exact h.1.1.1.1.1.1.1.2
    | 1 => exact h.1.1.1.1.1.1.2
    | 2 => exact h.1.1.1.1.1.2
    | 3 => exact h.1.1.1.1.2
    | 4 => exact h.1.1.1.2
    | 5 => exact h.1.1.2
    | 6 => exact h.1.2
    | n + 7 => omega
  have hfMap : k < fnMap.size := by omega
  have hcfLt : k < bnNatGcdCanonFns.size := by rw [bnNatGcdCanonFns_size]; exact hk
  unfold checkBnNatGcdCanonSlot at hslot
  rw [Array.getElem?_eq_getElem hfMap, Array.getElem?_eq_getElem hcfLt] at hslot
  dsimp only at hslot
  cases hget : P.fns[(fnMap[k]'hfMap).toNat]? with
  | none => rw [hget] at hslot; cases hslot
  | some info =>
    rw [hget] at hslot
    simp only [Bool.and_eq_true, beq_iff_eq] at hslot
    have hfn := (Array.getElem?_eq_some_iff.mp hget).1
    have hinfoEq := (Array.getElem?_eq_some_iff.mp hget).2
    refine ⟨hfMap, hfn, ?_⟩
    dsimp only
    rw [hinfoEq]
    exact ⟨hslot.1.1.1.1, hslot.1.1.1.2, hslot.1.1.2, hslot.1.2, hslot.2⟩

/-- Decidable relocation-invariant validator checking that function `fnIdx` of `P` is the exact
canonical 7-function Lehmer `bn_nat_gcd` call closure at arbitrary function indices and entries. -/
@[expose] public def checkBnNatGcdCanon (P : Prog) (fnIdx : Nat) : Bool :=
  decide (fnIdx < 65536) &&
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    if info.arity == 3 && info.retCount == 1 &&
        info.numSlots == 24 && info.codeLen == 390 then
      let fnMap := (collectCallClosure P fnIdx).map UInt32.ofNat
      (fnMap[0]? == some (UInt32.ofNat fnIdx)) &&
      checkBnNatGcdCanonWith P fnMap
    else
      false

public theorem checkBnNatGcdCanon_sound {P : Prog} {fnIdx : Nat}
    (h : checkBnNatGcdCanon P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size) (fnMap : Array UInt32),
      fnIdx < 65536 ∧
      fnMap.size = 7 ∧
      fnMap[0]? = some (UInt32.ofNat fnIdx) ∧
      checkBnNatGcdCanonWith P fnMap = true ∧
      checkEntryArgsLive P fnIdx 3 = true ∧
      checkFnEntryUnique P fnIdx (P.fns[fnIdx]'hfn).entry.toNat = true := by
  unfold checkBnNatGcdCanon at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h65, hrest⟩ := h
  cases hf : P.fns[fnIdx]? with
  | none => rw [hf] at hrest; cases hrest
  | some info =>
    rw [hf] at hrest
    dsimp only at hrest
    split at hrest
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨h0, hwith⟩ := hrest
      have hfn : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hf).1
      have hinfoEq : P.fns[fnIdx]'hfn = info := (Array.getElem?_eq_some_iff.mp hf).2
      have htoNat : (UInt32.ofNat fnIdx).toNat = fnIdx := by
        rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have hw2 := hwith
      unfold checkBnNatGcdCanonWith at hw2
      simp only [Bool.and_eq_true, beq_iff_eq] at hw2
      have hsz : ((collectCallClosure P fnIdx).map UInt32.ofNat).size = 7 :=
        hw2.1.1.1.1.1.1.1.1
      have htail := hw2.2
      rw [h0] at htail
      dsimp only at htail
      rw [htoNat, hf] at htail
      dsimp only at htail
      simp only [Bool.and_eq_true] at htail
      exact ⟨hfn, _, h65, hsz, h0, hwith, htail.1, hinfoEq.symm ▸ htail.2⟩
    · cases hrest

/-- Scan all functions in `P` and return indices passing `checkBnNatGcdCanon`. -/
@[expose] public def findBnNatGcdFns (P : Prog) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [:P.fns.size] do
    if checkBnNatGcdCanon P i then
      out := out.push i
  return out

end LeanQbe.T.FastInterp
