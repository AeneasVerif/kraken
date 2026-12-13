/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.ByteArrayLE
public import LeanQbe.T.FastInterp.Descr

/-!
# Mined CFG-Safe Superinstruction Specification & Scanner (`SuperOpSpec`)

Defines the unified 62-entry (`superTable.size = 62`) CFG-safe mixed pair/triple superinstruction
table mined across all 5 mainline FastInterp workloads (`Kissat`, `Arisca`, `BV`, `BigNum`,
`LRAT`), together with:
* Flat `Pack64` opcode layout (`0..40` primary hot base ops & superops, `41..126` & `136..142`
  secondary/promoted base ops & superops, `143..173` extended superops, `255` cold escape),
* `BaseKind` single-word instruction shapes and `decodeBaseWord` field decoding,
* Untrusted CFG-safe peephole scanner (`scanSuperOps`) using straight-line non-target runs,
* Trusted decidable validators (`verifySuperScan` over scan plans and `verifySuperWords` over packed
  bytecodes) ensuring no superinstruction ever fuses across a branch target, function entry/end, or
  call return site.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Reserved cold escape opcode (`255`) placed in a distinct-bodied arm for `disp41`. -/
@[expose] public def coldOpcode : UInt8 := 255

/-- Upper bound on packed bytecode size (`< 2^32`, matching `Pack64.packWordsLimit`). -/
@[expose] public def superWordsLimit : Nat := 4294967296

/-- Base single-word instruction kinds participating in the superinstruction table. -/
public inductive BaseKind where
  | jmp | addM64 | addI64 | jult | shlI64 | ld4x | movI32 | ld4 | ld8
  | jnz | st4 | jeqI8 | lshrI | jneI8 | addI32 | mov | juge | st8 | st1
  | andI32 | ld1x | ld1 | cmpIult32 | cmpIuge32 | cmpIsge8 | or | shlI32 | subb
  | st4x | jne | jtstC8 | jtst8 | jntst8 | select
  | cmpEq | cmpUlt | cmpUgt | cmpUge | cmpIeq32 | cmpIne32
  | ld8d | jsgt8 | orI32 | subI64
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `BaseKind` always falls through sequentially to `pc + 1` (not a jump/branch). -/
@[expose] public def BaseKind.isFallthrough : BaseKind → Bool
  | .jmp | .jult | .jnz | .jeqI8 | .jneI8 | .juge | .jne | .jtstC8 | .jtst8 | .jntst8
  | .jsgt8 => false
  | _ => true

/-- Whether a `BaseKind` may fall through sequentially to `pc + 1` (true for all non-jumps and
all conditional branches; false ONLY for unconditional `.jmp`). -/
@[expose] public def BaseKind.canFallthrough : BaseKind → Bool
  | .jmp => false
  | _ => true

/-- Whether a `BaseKind` decodes an operand from the 64-bit constant pool (`env.consts`). -/
@[expose] public def BaseKind.usesConsts : BaseKind → Bool
  | .jtstC8 => true
  | _ => false

/-- Final `disp41` opcode byte assigned to each `BaseKind`. -/
@[expose] public def BaseKind.opcode : BaseKind → UInt8
  | .jult => 0
  | .jeqI8 => 1
  | .juge => 3
  | .ld4x => 4
  | .st4 => 6
  | .addM64 => 9
  | .movI32 => 10
  | .addI64 => 11
  | .lshrI => 12
  | .jnz => 13
  | .mov => 16
  | .addI32 => 17
  | .ld8d => 18
  | .shlI32 => 21
  | .st4x => 22
  | .ld4 => 25
  | .andI32 => 26
  | .jneI8 => 27
  | .ld8 => 28
  | .shlI64 => 29
  | .or => 32
  | .subI64 => 39
  | .ld1 => 41
  | .st8 => 42
  | .jmp => 45
  | .jne => 46
  | .jtstC8 => 50
  | .jtst8 => 61
  | .ld1x => 66
  | .jntst8 => 72
  | .cmpIuge32 => 74
  | .orI32 => 75
  | .st1 => 77
  | .cmpIult32 => 78
  | .cmpIsge8 => 88
  | .cmpIeq32 => 90
  | .cmpIne32 => 94
  | .cmpEq => 100
  | .cmpUge => 104
  | .cmpUgt => 105
  | .subb => 107
  | .cmpUlt => 110
  | .jsgt8 => 113
  | .select => 136

/-- Classify an `Instr` into a packable `BaseKind` if all slots `< 256` and immediates fit in
the single-word 8-byte format (never constant-pool or cold). -/
@[expose] public def baseKindOf? (ins : Instr) : Option BaseKind :=
  let sOk (s : Slot) := s.toNat < 256
  match ins with
  | .jmp _ => some .jmp
  | .addM d a b m =>
    if sOk d && sOk a && sOk b && m == 0xffffffffffffffff then some .addM64 else none
  | .addI d a imm m =>
    if sOk d && sOk a && imm ≤ 0xffffffff then
      if m == 0xffffffffffffffff then some .addI64
      else if m == 0xffffffff then some .addI32
      else none
    else none
  | .jult a b _ => if sOk a && sOk b then some .jult else none
  | .shlI d a _ m =>
    if sOk d && sOk a then
      if m == 0xffffffffffffffff then some .shlI64
      else if m == 0xffffffff then some .shlI32
      else none
    else none
  | .ld4x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xffffffff then some .ld4x else none
  | .movI d imm => if sOk d && imm ≤ 0xffffffff then some .movI32 else none
  | .ld4 d a m => if sOk d && sOk a && m == 0xffffffff then some .ld4 else none
  | .ld8 d a m => if sOk d && sOk a && m == 0xffffffffffffffff then some .ld8 else none
  | .ld8d d b disp m =>
    if sOk d && sOk b && disp ≤ 0xffffffff && m == 0xffffffffffffffff then some .ld8d else none
  | .subI d a imm m =>
    if sOk d && sOk a && imm ≤ 0xffffffff && m == 0xffffffffffffffff then some .subI64 else none
  | .orI d a imm => if sOk d && sOk a && imm ≤ 0xffffffff then some .orI32 else none
  | .jsgt8 a _ => if sOk a then some .jsgt8 else none
  | .jnz c _ => if sOk c then some .jnz else none
  | .st4 v a => if sOk v && sOk a then some .st4 else none
  | .jeqI a imm _ => if sOk a && imm < 256 then some .jeqI8 else none
  | .lshrI d a _ => if sOk d && sOk a then some .lshrI else none
  | .jneI a imm _ => if sOk a && imm < 256 then some .jneI8 else none
  | .mov d a => if sOk d && sOk a then some .mov else none
  | .juge a b _ => if sOk a && sOk b then some .juge else none
  | .st8 v a => if sOk v && sOk a then some .st8 else none
  | .st1 v a => if sOk v && sOk a then some .st1 else none
  | .andI d a imm => if sOk d && sOk a && imm ≤ 0xffffffff then some .andI32 else none
  | .ld1x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xff then some .ld1x else none
  | .ld1 d a m => if sOk d && sOk a && m == 0xff then some .ld1 else none
  | .cmpI o d a imm sh =>
    if sOk d && sOk a && imm ≤ 0xffffffff then
      if o == 0 then some .cmpIeq32
      else if o == 1 then some .cmpIne32
      else if o == 2 then some .cmpIult32
      else if o == 5 then some .cmpIuge32
      else if o == 9 && sh == 56 then some .cmpIsge8
      else none
    else none
  | .cmp o d a b _ =>
    if sOk d && sOk a && sOk b then
      if o == 0 then some .cmpEq
      else if o == 2 then some .cmpUlt
      else if o == 4 then some .cmpUgt
      else if o == 5 then some .cmpUge
      else none
    else none
  | .st4x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then some .st4x else none
  | .jne a b _ => if sOk a && sOk b then some .jne else none
  | .jtst a imm tgt =>
    if sOk a && tgt.toNat < 536870912 then
      if imm < 256 then some .jtst8 else some .jtstC8
    else none
  | .jntst a imm _ => if sOk a && imm < 256 then some .jntst8 else none
  | .select d c a b => if sOk d && sOk c && sOk a && sOk b then some .select else none
  | .or d a b => if sOk d && sOk a && sOk b then some .or else none
  | .subb d0 d1 a b c m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && sOk c && m == 0xffffffffffffffff then
      some .subb
    else none
  | _ => none

/-- Shape of a superinstruction: adjacent pair or triple of base instruction kinds. -/
public inductive SuperShape where
  | pair (k1 k2 : BaseKind)
  | triple (k1 k2 k3 : BaseKind)
  deriving DecidableEq, Repr, Inhabited

/-- Number of base instructions fused (`2` or `3`). -/
@[expose] public def SuperShape.len : SuperShape → Nat
  | .pair _ _ => 2
  | .triple _ _ _ => 3

/-- Leading base instruction kind of a `SuperShape`. -/
@[expose] public def SuperShape.firstKind : SuperShape → BaseKind
  | .pair k1 _ => k1
  | .triple k1 _ _ => k1

/-- Register-chaining & aliasing contract validated once in `checkPacked` (`verifySuperWords`),
eliminating runtime `BaseWrite` slot-compare branches in `Pack64VMStep` superop executors. -/
public inductive SuperChain where
  | none
  | pairD1EqS2
  | pairD1NeS2
  | pairD1EqS1
  | pairD1EqS1NeS2
  | pairD1NeS1NeS2
  | pairD1EqS3NeS2
  | pairD1NeS2NeS3
  | pairD1EqS2NeS3NeS4
  | pairAny
  | triShlAddLd
  | triAddI32ShlAdd
  | triAddMovSt1
  | triAddLdBr
  | triLdAddAnd
  | triOpLd1xBr
  | triAddLdSt8
  | triShlOrSt8
  | triAddLdSubb
  deriving DecidableEq, Repr, Inhabited

/-- Descriptor for one entry in the 62-entry `superTable` (`superTable.size = 62`).
`skipDead` bitmask: `0` = commit all destinations; `1` = skip `d1` (validated dead/overwritten);
`3` = skip `d1` and `d2` (both validated dead/overwritten). -/
public structure SuperDesc where
  op : UInt8
  shape : SuperShape
  chain : SuperChain := .none
  skipDead : UInt8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Unified 62-entry (`superTable.size = 62`) CFG-safe chain-validated mixed pair/triple
superinstruction table (`0..40` primary, `43..79` secondary, `143..173` extended superops). -/
@[expose] public def superTable : Array SuperDesc := #[
  ⟨2,  .triple .shlI64 .addM64 .ld8,    .triShlAddLd,      1⟩,
  ⟨5,  .pair   .shlI64 .addM64,         .pairD1EqS3NeS2,   0⟩,
  ⟨7,  .triple .shlI64 .addM64 .ld4,    .triShlAddLd,      1⟩,
  ⟨8,  .pair   .addI32 .jmp,            .none,             0⟩,
  ⟨14, .triple .shlI64 .or .st8,        .triShlOrSt8,      3⟩,
  ⟨15, .pair   .addI64 .jult,           .pairD1NeS1NeS2,   0⟩,
  ⟨19, .pair   .addI64 .jmp,            .none,             0⟩,
  ⟨20, .pair   .addI64 .ld4,            .pairD1EqS2,       0⟩,
  ⟨23, .pair   .cmpIult32 .jnz,         .pairD1EqS1,       1⟩,
  ⟨24, .pair   .movI32 .st4,            .pairD1EqS1NeS2,   0⟩,
  ⟨30, .pair   .addM64 .ld4,            .pairD1EqS2,       0⟩,
  ⟨33, .triple .addI32 .shlI64 .addM64, .triAddI32ShlAdd,  3⟩,
  ⟨36, .pair   .mov .jmp,               .none,             0⟩,
  ⟨38, .triple .addM64 .ld8 .st8,       .triAddLdSt8,      3⟩,
  ⟨40, .triple .addM64 .movI32 .st1,    .triAddMovSt1,     1⟩,
  ⟨43, .pair   .movI32 .movI32,         .none,             0⟩,
  ⟨52, .pair   .addI64 .ld8,            .pairAny,          0⟩,
  ⟨53, .pair   .lshrI .juge,            .pairD1EqS1NeS2,   0⟩,
  ⟨54, .triple .addM64 .ld1 .jeqI8,     .triAddLdBr,       0⟩,
  ⟨55, .pair   .movI32 .jmp,            .none,             0⟩,
  ⟨56, .pair   .cmpIuge32 .jnz,         .pairD1EqS1,       1⟩,
  ⟨59, .triple .st8 .addI32 .jmp,       .none,             0⟩,
  ⟨60, .triple .addM64 .ld8 .subb,      .triAddLdSubb,     0⟩,
  ⟨62, .pair   .ld4x .addI64,           .pairD1NeS2,       0⟩,
  ⟨63, .pair   .ld4x .st4,              .pairD1EqS1NeS2,   0⟩,
  ⟨64, .pair   .addM64 .ld4x,           .pairD1EqS3NeS2,   0⟩,
  ⟨69, .triple .ld4 .addI64 .andI32,    .triLdAddAnd,      0⟩,
  ⟨71, .triple .shlI32 .ld1x .jeqI8,    .triOpLd1xBr,      3⟩,
  ⟨73, .pair   .addM64 .ld8,            .pairD1EqS2,       0⟩,
  ⟨76, .triple .ld4x .ld1x .jneI8,      .triOpLd1xBr,      0⟩,
  ⟨79, .pair   .addI32 .jult,           .pairD1EqS1NeS2,   0⟩,
  ⟨143, .pair  .ld4x .jtstC8,           .pairD1EqS1,       0⟩,
  ⟨144, .pair  .ld4x .jtst8,            .pairD1EqS1,       0⟩,
  ⟨145, .pair  .ld1x .jntst8,           .pairD1EqS1,       0⟩,
  ⟨146, .pair  .st4x .st4x,             .none,             0⟩,
  ⟨147, .pair  .ld4x .jne,              .pairD1EqS1NeS2,   0⟩,
  ⟨148, .pair  .st4x .addI64,           .none,             0⟩,
  ⟨149, .pair  .cmpUgt .select,         .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨150, .pair  .cmpUlt .select,         .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨151, .pair  .cmpIne32 .select,       .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨152, .pair  .cmpIeq32 .select,       .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨153, .pair  .cmpUge .select,         .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨154, .pair  .cmpIuge32 .select,      .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨155, .pair  .cmpEq .select,          .pairD1EqS2NeS3NeS4, 1⟩,
  ⟨156, .pair  .ld8d .ld8d,             .pairD1NeS2,       0⟩,
  ⟨157, .pair  .ld8d .jeqI8,            .pairD1EqS1,       0⟩,
  ⟨158, .triple .addM64 .ld1 .jsgt8,    .triAddLdBr,       0⟩,
  ⟨159, .pair  .lshrI .ld4x,            .pairD1EqS3NeS2,   0⟩,
  ⟨160, .pair  .ld4x .ld4x,             .pairD1NeS2NeS3,   0⟩,
  ⟨161, .pair  .ld8 .jeqI8,             .pairD1EqS1,       0⟩,
  ⟨162, .pair  .movI32 .st8,            .pairD1EqS1NeS2,   0⟩,
  ⟨163, .pair  .st4 .st4,               .none,             0⟩,
  ⟨164, .pair  .orI32 .st4,             .pairD1EqS1NeS2,   0⟩,
  ⟨165, .pair  .st4 .addI64,            .none,             0⟩,
  ⟨166, .pair  .jeqI8 .jeqI8,           .none,             0⟩,
  ⟨167, .pair  .jeqI8 .movI32,          .none,             0⟩,
  ⟨168, .pair  .jeqI8 .ld8d,            .none,             0⟩,
  ⟨169, .pair  .jeqI8 .subI64,          .none,             0⟩,
  ⟨170, .pair  .juge .st4x,             .none,             0⟩,
  ⟨171, .pair  .jneI8 .ld1x,            .none,             0⟩,
  ⟨172, .pair  .jtst8 .ld4x,            .none,             0⟩,
  ⟨173, .pair  .jtstC8 .ld4x,           .none,             0⟩
]

/-- Direct `O(1)` lookup from super opcode byte to index `0..61` in `superTable`
(`superTable.size = 62`). -/
@[expose] public def superIdxOfOp? (op : UInt8) : Option Nat :=
  match op with
  | 2   => some 0  | 5   => some 1  | 7   => some 2  | 8   => some 3
  | 14  => some 4  | 15  => some 5  | 19  => some 6  | 20  => some 7
  | 23  => some 8  | 24  => some 9  | 30  => some 10 | 33  => some 11
  | 36  => some 12 | 38  => some 13 | 40  => some 14 | 43  => some 15
  | 52  => some 16 | 53  => some 17 | 54  => some 18 | 55  => some 19
  | 56  => some 20 | 59  => some 21 | 60  => some 22 | 62  => some 23
  | 63  => some 24 | 64  => some 25 | 69  => some 26 | 71  => some 27
  | 73  => some 28 | 76  => some 29 | 79  => some 30 | 143 => some 31
  | 144 => some 32 | 145 => some 33 | 146 => some 34 | 147 => some 35
  | 148 => some 36 | 149 => some 37 | 150 => some 38 | 151 => some 39
  | 152 => some 40 | 153 => some 41 | 154 => some 42 | 155 => some 43
  | 156 => some 44 | 157 => some 45 | 158 => some 46 | 159 => some 47
  | 160 => some 48 | 161 => some 49 | 162 => some 50 | 163 => some 51
  | 164 => some 52 | 165 => some 53 | 166 => some 54 | 167 => some 55
  | 168 => some 56 | 169 => some 57 | 170 => some 58 | 171 => some 59
  | 172 => some 60 | 173 => some 61
  | _ => none

/-- Array-free leading `BaseKind` lookup for super opcodes (`0` external `superTable` symbol). -/
@[expose, always_inline] public def superFirstKind? : UInt8 → Option BaseKind
  | 2  => some .shlI64    | 5  => some .shlI64    | 7  => some .shlI64    | 8  => some .addI32
  | 14 => some .shlI64    | 15 => some .addI64    | 19 => some .addI64    | 20 => some .addI64
  | 23 => some .cmpIult32 | 24 => some .movI32    | 30 => some .addM64    | 33 => some .addI32
  | 36 => some .mov       | 38 => some .addM64    | 40 => some .addM64    | 43 => some .movI32
  | 52 => some .addI64    | 53 => some .lshrI     | 54 => some .addM64
  | 55 => some .movI32    | 56 => some .cmpIuge32 | 59 => some .st8       | 60 => some .addM64
  | 62 => some .ld4x      | 63 => some .ld4x      | 64 => some .addM64    | 69 => some .ld4
  | 71 => some .shlI32    | 73 => some .addM64    | 76 => some .ld4x      | 79 => some .addI32
  | 143 => some .ld4x     | 144 => some .ld4x     | 145 => some .ld1x     | 146 => some .st4x
  | 147 => some .ld4x     | 148 => some .st4x     | 149 => some .cmpUgt   | 150 => some .cmpUlt
  | 151 => some .cmpIne32 | 152 => some .cmpIeq32 | 153 => some .cmpUge   | 154 => some .cmpIuge32
  | 155 => some .cmpEq    | 156 => some .ld8d     | 157 => some .ld8d     | 158 => some .addM64
  | 159 => some .lshrI    | 160 => some .ld4x     | 161 => some .ld8      | 162 => some .movI32
  | 163 => some .st4      | 164 => some .orI32    | 165 => some .st4      | 166 => some .jeqI8
  | 167 => some .jeqI8    | 168 => some .jeqI8    | 169 => some .jeqI8    | 170 => some .juge
  | 171 => some .jneI8    | 172 => some .jtst8    | 173 => some .jtstC8
  | _ => none

/-- Look up the `SuperDesc` for a byte if it is one of the 62 superinstruction opcodes. -/
@[expose, inline] public def superDescOfOp? (op : UInt8) : Option SuperDesc :=
  match superIdxOfOp? op with
  | some sid => superTable[sid]?
  | none => none

/-- Lookup helper for matching a 2-op pattern `(k1, k2)` to its `superTable` index. -/
public def findSuperPair? (k1 k2 : BaseKind) : Option Nat :=
  match k1, k2 with
  | .shlI64,    .addM64  => some 1
  | .addI32,    .jmp     => some 3
  | .addI64,    .jult    => some 5
  | .addI64,    .jmp     => some 6
  | .addI64,    .ld4     => some 7
  | .cmpIult32, .jnz     => some 8
  | .movI32,    .st4     => some 9
  | .addM64,    .ld4     => some 10
  | .mov,       .jmp     => some 12
  | .movI32,    .movI32  => some 15
  | .addI64,    .ld8     => some 16
  | .lshrI,     .juge    => some 17
  | .movI32,    .jmp     => some 19
  | .cmpIuge32, .jnz     => some 20
  | .ld4x,      .addI64  => some 23
  | .ld4x,      .st4     => some 24
  | .addM64,    .ld4x    => some 25
  | .addM64,    .ld8     => some 28
  | .addI32,    .jult    => some 30
  | .ld4x,      .jtstC8  => some 31
  | .ld4x,      .jtst8   => some 32
  | .ld1x,      .jntst8  => some 33
  | .st4x,      .st4x    => some 34
  | .ld4x,      .jne     => some 35
  | .st4x,      .addI64  => some 36
  | .cmpUgt,    .select  => some 37
  | .cmpUlt,    .select  => some 38
  | .cmpIne32,  .select  => some 39
  | .cmpIeq32,  .select  => some 40
  | .cmpUge,    .select  => some 41
  | .cmpIuge32, .select  => some 42
  | .cmpEq,     .select  => some 43
  | .ld8d,      .ld8d    => some 44
  | .ld8d,      .jeqI8   => some 45
  | .lshrI,     .ld4x    => some 47
  | .ld4x,      .ld4x    => some 48
  | .ld8,       .jeqI8   => some 49
  | .movI32,    .st8     => some 50
  | .st4,       .st4     => some 51
  | .orI32,     .st4     => some 52
  | .st4,       .addI64  => some 53
  | .jeqI8,     .jeqI8   => some 54
  | .jeqI8,     .movI32  => some 55
  | .jeqI8,     .ld8d    => some 56
  | .jeqI8,     .subI64  => some 57
  | .juge,      .st4x    => some 58
  | .jneI8,     .ld1x    => some 59
  | .jtst8,     .ld4x    => some 60
  | .jtstC8,    .ld4x    => some 61
  | _, _ => none

/-- Lookup helper for matching a 3-op pattern `(k1, k2, k3)` to its `superTable` index. -/
public def findSuperTriple? (k1 k2 k3 : BaseKind) : Option Nat :=
  match k1, k2, k3 with
  | .shlI64, .addM64,   .ld8    => some 0
  | .shlI64, .addM64,   .ld4    => some 2
  | .shlI64, .or,       .st8    => some 4
  | .addI32, .shlI64,   .addM64 => some 11
  | .addM64, .ld8,      .st8    => some 13
  | .addM64, .movI32,   .st1    => some 14
  | .addM64, .ld1,      .jeqI8  => some 18
  | .st8,    .addI32,   .jmp    => some 21
  | .addM64, .ld8,      .subb   => some 22
  | .ld4,    .addI64,   .andI32 => some 26
  | .shlI32, .ld1x,     .jeqI8  => some 27
  | .ld4x,   .ld1x,     .jneI8  => some 29
  | .addM64, .ld1,      .jsgt8  => some 46
  | _, _, _ => none

/-! ## Word Field Accessors & `BaseKind` Decoding -/

public theorem super_usize_add_lt {off : USize} {k sz : Nat}
    (hoff : off.toNat + 8 ≤ sz) (hsz : sz < superWordsLimit) (hk : k < 8) :
    (off + USize.ofNat k).toNat < sz := by
  unfold superWordsLimit at hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hk_lt : k < 2 ^ System.Platform.numBits := by omega
  have hsum : off.toNat + k < 2 ^ System.Platform.numBits := by omega
  have hof : (USize.ofNat k).toNat = k := by
    change k % USize.size = k
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using hk_lt)
  rw [USize.toNat_add, hof, Nat.mod_eq_of_lt hsum]
  omega

public theorem super_usize_add4_le {off : USize} {sz : Nat}
    (hoff : off.toNat + 8 ≤ sz) (hsz : sz < superWordsLimit) :
    (off + 4).toNat + 4 ≤ sz := by
  unfold superWordsLimit at hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h4_lt : 4 < 2 ^ System.Platform.numBits := by omega
  have hsum : off.toNat + 4 < 2 ^ System.Platform.numBits := by omega
  rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt h4_lt, Nat.mod_eq_of_lt hsum]
  omega

@[expose, always_inline] public def sb0 (w : ByteArray) {off : USize}
    (hoff : off.toNat + 8 ≤ w.size) : UInt8 :=
  w.uget off (by omega)

@[expose, always_inline] public def sb1 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : UInt8 :=
  w.uget (off + 1) (super_usize_add_lt hoff hsz (k := 1) (by decide))

@[expose, always_inline] public def sb2 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : UInt8 :=
  w.uget (off + 2) (super_usize_add_lt hoff hsz (k := 2) (by decide))

@[expose, always_inline] public def sb3 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : UInt8 :=
  w.uget (off + 3) (super_usize_add_lt hoff hsz (k := 3) (by decide))

@[expose, always_inline] public def sb4 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : UInt8 :=
  w.uget (off + 4) (super_usize_add_lt hoff hsz (k := 4) (by decide))

@[expose, always_inline] public def sb5 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : UInt8 :=
  w.uget (off + 5) (super_usize_add_lt hoff hsz (k := 5) (by decide))

@[expose, always_inline] public def ss1 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : Slot :=
  (sb1 w off hoff hsz).toUInt16

@[expose, always_inline] public def ss2 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : Slot :=
  (sb2 w off hoff hsz).toUInt16

@[expose, always_inline] public def ss3 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : Slot :=
  (sb3 w off hoff hsz).toUInt16

@[expose, always_inline] public def ss4 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : Slot :=
  (sb4 w off hoff hsz).toUInt16

@[expose, always_inline] public def ss5 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : Slot :=
  (sb5 w off hoff hsz).toUInt16

@[expose, always_inline] public def simm (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : UInt32 :=
  w.ugetUInt32LE (off + 4) (super_usize_add4_le hoff hsz)

/-- Decode the `Instr` denoted by a `BaseKind` from the 8-byte word at `off`. -/
@[expose, always_inline] public def decodeBaseWord (k : BaseKind) (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < superWordsLimit) : Instr :=
  let b2 := sb2 w off hoff hsz
  let b3 := sb3 w off hoff hsz
  let s1 := ss1 w off hoff hsz
  let s2 := ss2 w off hoff hsz
  let s3 := ss3 w off hoff hsz
  let imm32 := simm w off hoff hsz
  match k with
  | .jmp => .jmp (imm32 >>> 3)
  | .addM64 => .addM s1 s2 s3 0xffffffffffffffff
  | .addI64 => .addI s1 s2 imm32.toUInt64 0xffffffffffffffff
  | .jult => .jult s1 s2 (imm32 >>> 3)
  | .shlI64 => .shlI s1 s2 b3 0xffffffffffffffff
  | .ld4x => .ld4x s1 s2 s3 imm32.toUInt64 0xffffffff
  | .movI32 => .movI s1 imm32.toUInt64
  | .ld4 => .ld4 s1 s2 0xffffffff
  | .ld8 => .ld8 s1 s2 0xffffffffffffffff
  | .jnz => .jnz s1 (imm32 >>> 3)
  | .st4 => .st4 s1 s2
  | .jeqI8 => .jeqI s1 b2.toUInt64 (imm32 >>> 3)
  | .lshrI => .lshrI s1 s2 b3
  | .jneI8 => .jneI s1 b2.toUInt64 (imm32 >>> 3)
  | .addI32 => .addI s1 s2 imm32.toUInt64 0xffffffff
  | .mov => .mov s1 s2
  | .juge => .juge s1 s2 (imm32 >>> 3)
  | .st8 => .st8 s1 s2
  | .st1 => .st1 s1 s2
  | .andI32 => .andI s1 s2 imm32.toUInt64
  | .ld1x => .ld1x s1 s2 s3 imm32.toUInt64 0xff
  | .ld1 => .ld1 s1 s2 0xff
  | .cmpIult32 => .cmpI 2 s1 s2 imm32.toUInt64 b3
  | .cmpIuge32 => .cmpI 5 s1 s2 imm32.toUInt64 b3
  | .cmpIsge8 => .cmpI 9 s1 s2 imm32.toUInt64 56
  | .or => .or s1 s2 s3
  | .shlI32 => .shlI s1 s2 b3 0xffffffff
  | .subb => .subb s1 s2 s3 (ss4 w off hoff hsz) (ss5 w off hoff hsz) 0xffffffffffffffff
  | .st4x => .st4x s1 s2 s3 imm32.toUInt64
  | .jne => .jne s1 s2 (imm32 >>> 3)
  | .jtstC8 => .jtst s1 0 (imm32 >>> 3)
  | .jtst8 => .jtst s1 b2.toUInt64 (imm32 >>> 3)
  | .jntst8 => .jntst s1 b2.toUInt64 (imm32 >>> 3)
  | .select => .select s1 s2 s3 (ss4 w off hoff hsz)
  | .cmpEq => .cmp 0 s1 s2 s3 (sb4 w off hoff hsz)
  | .cmpUlt => .cmp 2 s1 s2 s3 (sb4 w off hoff hsz)
  | .cmpUgt => .cmp 4 s1 s2 s3 (sb4 w off hoff hsz)
  | .cmpUge => .cmp 5 s1 s2 s3 (sb4 w off hoff hsz)
  | .cmpIeq32 => .cmpI 0 s1 s2 imm32.toUInt64 b3
  | .cmpIne32 => .cmpI 1 s1 s2 imm32.toUInt64 b3
  | .ld8d => .ld8d s1 s2 imm32.toUInt64 0xffffffffffffffff
  | .subI64 => .subI s1 s2 imm32.toUInt64 0xffffffffffffffff
  | .orI32 => .orI s1 s2 imm32.toUInt64
  | .jsgt8 => .jsgt8 s1 (imm32 >>> 3)

/-! ## CFG-Safe Target Set, Untrusted Scanner, and Decidable Validators -/

/-- Jump or branch target PC of `ins`, if `ins` transfers control within a function. -/
@[expose] public def instrJumpTgt? : Instr → Option UInt32
  | .jmp t | .jnz _ t | .jeq _ _ t | .jne _ _ t | .jult _ _ t | .juge _ _ t
  | .jeqI _ _ t | .jneI _ _ t | .jtst _ _ t | .jntst _ _ t
  | .jvgt _ _ t | .jvge _ _ t | .jsgt8 _ t | .jslt8 _ t
  | .incjlt _ _ t => some t
  | _ => none

/-- Check whether `ins` is a `.call` or `.callTable` instruction (whose return site `pc + 1` is a
target). -/
@[expose] public def isCallInstr : Instr → Bool
  | .call .. | .callTable .. | .callInd .. => true
  | _ => false

/-- Set `a[idx] := true` if `idx < a.size`. -/
@[expose, inline] public def markTargetIdx (a : Array Bool) (idx : Nat) : Array Bool :=
  a.setIfInBounds idx true

/-- Mark a jump or branch target if present. -/
@[expose, inline] public def markJumpTarget (a : Array Bool) (tgt? : Option UInt32) :
    Array Bool :=
  match tgt? with
  | some t => markTargetIdx a t.toNat
  | none => a

/-- Mark `fn.entry` and `fn.entry + fn.codeLen` for all functions `fns[i..]`. -/
@[expose] public def markFnTargets (fns : Array FnInfo) (i : Nat) (a : Array Bool) : Array Bool :=
  if hi : i < fns.size then
    let fn := fns[i]
    let a1 := markTargetIdx a fn.entry.toNat
    let a2 := markTargetIdx a1 (fn.entry.toNat + fn.codeLen.toNat)
    markFnTargets fns (i + 1) a2
  else a
termination_by fns.size - i

/-- Mark all branch/jump targets and call return sites `i + 1` across `code[i..]`. -/
@[expose] public def markCodeTargets (code : Array Instr) (i : Nat) (a : Array Bool) : Array Bool :=
  if hi : i < code.size then
    let ins := code[i]
    let a1 := markJumpTarget a (instrJumpTgt? ins)
    let a2 := if isCallInstr ins then markTargetIdx a1 (i + 1) else a1
    markCodeTargets code (i + 1) a2
  else a
termination_by code.size - i

/-- Compute `Bool` array of length `P.code.size` marking every PC that may be entered non-
sequentially (PC `0`, every `fn.entry`, every `fn.entry + fn.codeLen`, every jump/branch target,
and every `.call` return site `pc + 1`). -/
@[expose] public def computeSuperTargets (P : Prog) : Array Bool :=
  let a0 := markTargetIdx (Array.replicate P.code.size false) 0
  let a1 := markFnTargets P.fns 0 a0
  markCodeTargets P.code 0 a1

/-- Extract the packed operand slot bytes `(b1, b2, b3, b4, b5)` for any `BaseKind` `Instr`. -/
@[expose] public def baseInstrSlotBytes : Instr → UInt8 × UInt8 × UInt8 × UInt8 × UInt8
  | .jmp _ => (0, 0, 0, 0, 0)
  | .addM d a b _ | .or d a b | .cmp _ d a b _ => (d.toUInt8, a.toUInt8, b.toUInt8, 0, 0)
  | .addI d a _ _ | .subI d a _ _ | .shlI d a _ _ | .lshrI d a _ | .mov d a | .andI d a _
  | .orI d a _ | .cmpI _ d a _ _ | .ld4 d a _ | .ld8 d a _ | .ld8d d a _ _ | .ld1 d a _ =>
    (d.toUInt8, a.toUInt8, 0, 0, 0)
  | .ld4x d b i _ _ | .ld1x d b i _ _ | .st4x d b i _ => (d.toUInt8, b.toUInt8, i.toUInt8, 0, 0)
  | .movI d _ | .jnz d _ | .jeqI d _ _ | .jneI d _ _ | .jtst d _ _ | .jntst d _ _
  | .jsgt8 d _ =>
    (d.toUInt8, 0, 0, 0, 0)
  | .jult a b _ | .juge a b _ | .jne a b _ | .st4 a b | .st8 a b | .st1 a b =>
    (a.toUInt8, b.toUInt8, 0, 0, 0)
  | .select d c a b => (d.toUInt8, c.toUInt8, a.toUInt8, b.toUInt8, 0)
  | .subb d0 d1 a b c _ => (d0.toUInt8, d1.toUInt8, a.toUInt8, b.toUInt8, c.toUInt8)
  | _ => (0, 0, 0, 0, 0)

/-- Pure byte-level predicate checking a pair `SuperChain` over `(b1_1, b1_2, b2_2, b3_2, b4_2)`. -/
@[expose, inline] public def checkSuperChainPairBytes (ch : SuperChain)
    (d1 b1_2 b2_2 b3_2 b4_2 : UInt8) : Bool :=
  match ch with
  | .none | .pairAny => true
  | .pairD1EqS2 => d1 == b2_2
  | .pairD1NeS2 => d1 != b2_2
  | .pairD1EqS1 => d1 == b1_2
  | .pairD1EqS1NeS2 => d1 == b1_2 && d1 != b2_2
  | .pairD1NeS1NeS2 => d1 != b1_2 && d1 != b2_2
  | .pairD1EqS3NeS2 => d1 == b3_2 && d1 != b2_2
  | .pairD1NeS2NeS3 => d1 != b2_2 && d1 != b3_2
  | .pairD1EqS2NeS3NeS4 => d1 == b2_2 && d1 != b3_2 && d1 != b4_2
  | _ => false

/-- Pure byte-level predicate checking a triple `SuperChain` over operand bytes of words 0, 1, 2. -/
@[expose, inline] public def checkSuperChainTripleBytes (ch : SuperChain)
    (d1 d2 b2_2 b3_2 b1_3 b2_3 b3_3 b4_3 b5_3 : UInt8) : Bool :=
  match ch with
  | .none => true
  | .triShlAddLd => d1 == b3_2 && d1 != b2_2 && d2 == b2_3
  | .triAddI32ShlAdd => d1 == b2_2 && d2 == b3_3 && d2 != b2_3 && d1 != b2_3
  | .triAddMovSt1 => d1 != d2 && d2 == b1_3 && d1 == b2_3
  | .triAddLdBr => d1 == b2_2 && d2 == b1_3
  | .triLdAddAnd => d1 != b2_2 && d1 == b2_3 && d2 != b2_3
  | .triOpLd1xBr => d1 == b3_2 && d1 != b2_2 && d2 == b1_3
  | .triAddLdSt8 => d1 == b2_2 && d2 == b1_3 && d2 != b2_3 && d1 != b2_3
  | .triShlOrSt8 => d1 == b3_2 && d1 != b2_2 && d2 == b1_3 && d2 != b2_3 && d1 != b2_3
  | .triAddLdSubb =>
    d1 == b2_2 && d2 == b3_3 && d2 != b4_3 && d2 != b5_3 && d1 != b4_3 && d1 != b5_3
  | _ => false

/-- Check pair `SuperChain` directly on packed `ByteArray` `words` at instruction index `i`. -/
@[expose, inline] public def checkSuperChainPairWords (ch : SuperChain) (words : ByteArray)
    (i : Nat) (h1 : (i + 2) * 8 ≤ words.size) : Bool :=
  checkSuperChainPairBytes ch
    (words[i * 8 + 1]'(by omega))
    (words[(i + 1) * 8 + 1]'(by omega))
    (words[(i + 1) * 8 + 2]'(by omega))
    (words[(i + 1) * 8 + 3]'(by omega))
    (words[(i + 1) * 8 + 4]'(by omega))

/-- Check triple `SuperChain` directly on packed `ByteArray` `words` at instruction index `i`. -/
@[expose, inline] public def checkSuperChainTripleWords (ch : SuperChain) (words : ByteArray)
    (i : Nat) (h2 : (i + 3) * 8 ≤ words.size) : Bool :=
  checkSuperChainTripleBytes ch
    (words[i * 8 + 1]'(by omega))
    (words[(i + 1) * 8 + 1]'(by omega))
    (words[(i + 1) * 8 + 2]'(by omega))
    (words[(i + 1) * 8 + 3]'(by omega))
    (words[(i + 2) * 8 + 1]'(by omega))
    (words[(i + 2) * 8 + 2]'(by omega))
    (words[(i + 2) * 8 + 3]'(by omega))
    (words[(i + 2) * 8 + 4]'(by omega))
    (words[(i + 2) * 8 + 5]'(by omega))

/-- Check pair `SuperChain` on two `Instr`s. -/
@[expose, inline] public def checkSuperChainPairInstrs (ch : SuperChain) (i1 i2 : Instr) : Bool :=
  let (d1, _, _, _, _) := baseInstrSlotBytes i1
  let (b1_2, b2_2, b3_2, b4_2, _) := baseInstrSlotBytes i2
  checkSuperChainPairBytes ch d1 b1_2 b2_2 b3_2 b4_2

/-- Check triple `SuperChain` on three `Instr`s. -/
@[expose, inline] public def checkSuperChainTripleInstrs (ch : SuperChain)
    (i1 i2 i3 : Instr) : Bool :=
  let (d1, _, _, _, _) := baseInstrSlotBytes i1
  let (d2, b2_2, b3_2, _, _) := baseInstrSlotBytes i2
  let (b1_3, b2_3, b3_3, b4_3, b5_3) := baseInstrSlotBytes i3
  checkSuperChainTripleBytes ch d1 d2 b2_2 b3_2 b1_3 b2_3 b3_3 b4_3 b5_3

/-- Untrusted DP tiling inside a maximal non-target straight-line run `[lo, hi)` of `kinds`. -/
private def dpTileRun (code : Array Instr) (kinds : Array (Option BaseKind)) (lo hi : Nat)
    (plan : Array UInt8) : Array UInt8 := Id.run do
  let len := hi - lo
  if len < 2 then return plan
  let mut best : Array Nat := Array.replicate (len + 1) 0
  let mut pick : Array Nat := Array.replicate len 0
  for r in [:len] do
    let d := len - 1 - r
    let pc := lo + d
    let mut b := best[d + 1]!
    let mut ch : Nat := 0
    match kinds[pc]! with
    | some k1 =>
      if k1.canFallthrough && d + 2 ≤ len then
        match kinds[pc + 1]! with
        | some k2 =>
          match findSuperPair? k1 k2 with
          | some sid =>
            let desc := superTable[sid]!
            if checkSuperChainPairInstrs desc.chain code[pc]! code[pc + 1]! then
              let cand := 1 + best[d + 2]!
              if cand > b then
                b := cand
                ch := sid + 1
          | none => pure ()
          if k1.isFallthrough && k2.isFallthrough && d + 3 ≤ len then
            match kinds[pc + 2]! with
            | some k3 =>
              match findSuperTriple? k1 k2 k3 with
              | some sid =>
                let desc := superTable[sid]!
                if checkSuperChainTripleInstrs desc.chain code[pc]! code[pc + 1]! code[pc + 2]! then
                  let cand := 2 + best[d + 3]!
                  if cand > b then
                    b := cand
                    ch := sid + 1
              | none => pure ()
            | none => pure ()
        | none => pure ()
      else pure ()
    | none => pure ()
    best := best.set! d b
    pick := pick.set! d ch
  let mut out := plan
  let mut d : Nat := 0
  while d < len do
    let ch := pick[d]!
    if ch > 0 then
      let sid := ch - 1
      let stepLen := (superTable[sid]!).shape.len
      out := out.setIfInBounds (lo + d) (UInt8.ofNat ch)
      d := d + stepLen
    else
      d := d + 1
  return out

/-- Untrusted CFG-safe peephole scanner producing a plan array of size `P.code.size` where
`0` = emit base opcode, `sid + 1` (`sid < superTable.size`, `62`) = fuse `superTable[sid]`
starting at `pc`. -/
public def scanSuperOps (P : Prog) : Array UInt8 := Id.run do
  let n := P.code.size
  if n < 2 then return Array.replicate n 0
  let tgts := computeSuperTargets P
  let kinds := P.code.map baseKindOf?
  let mut plan := Array.replicate n (0 : UInt8)
  let mut i : Nat := 0
  while i < n do
    match kinds[i]! with
    | none => i := i + 1
    | some k0 =>
      if !k0.canFallthrough then
        i := i + 1
      else
        let mut e := i + 1
        let mut go := true
        while go && e < n do
          if tgts[e]! then
            go := false
          else
            match kinds[e]! with
            | none => go := false
            | some ke =>
              e := e + 1
              if !ke.canFallthrough then go := false
        plan := dpTileRun P.code kinds i e plan
        i := e
  return plan

/-- Recursive body of `verifySuperScan` checking every `i < P.code.size`. -/
@[expose] public def verifyScanLoop (P : Prog) (tgts : Array Bool) (plan : Array UInt8)
    (hp : plan.size = P.code.size) (ht : tgts.size = P.code.size) (i : Nat) : Bool :=
  if hi : i < P.code.size then
    let tag := (plan[i]'(hp ▸ hi)).toNat
    let ok :=
      if tag == 0 then true
      else
        let sid := tag - 1
        match superTable[sid]? with
        | none => false
        | some desc =>
          match desc.shape with
          | .pair k1 k2 =>
            if h1 : i + 1 < P.code.size then
              !(tgts[i + 1]'(ht ▸ h1)) &&
              plan[i + 1]'(hp ▸ h1) == 0 &&
              k1.canFallthrough &&
              baseKindOf? P.code[i] == some k1 &&
              baseKindOf? P.code[i + 1] == some k2 &&
              checkSuperChainPairInstrs desc.chain P.code[i] P.code[i + 1]
            else false
          | .triple k1 k2 k3 =>
            if h2 : i + 2 < P.code.size then
              !(tgts[i + 1]'(ht ▸ (by omega))) &&
              !(tgts[i + 2]'(ht ▸ h2)) &&
              plan[i + 1]'(hp ▸ (by omega)) == 0 &&
              plan[i + 2]'(hp ▸ h2) == 0 &&
              k1.isFallthrough && k2.isFallthrough &&
              baseKindOf? P.code[i] == some k1 &&
              baseKindOf? P.code[i + 1] == some k2 &&
              baseKindOf? P.code[i + 2] == some k3 &&
              checkSuperChainTripleInstrs desc.chain P.code[i] P.code[i + 1] P.code[i + 2]
            else false
    ok && verifyScanLoop P tgts plan hp ht (i + 1)
  else true
termination_by P.code.size - i

/-- Trusted decidable validator checking that `plan` is length-matched, CFG-safe (never fuses
across any branch target, function entry/end, or call return site), and every fused window
matches its `superTable` `BaseKind` pattern and `SuperChain` register-chaining contract. -/
@[expose] public def verifySuperScan (P : Prog) (plan : Array UInt8) : Bool :=
  let tgts := computeSuperTargets P
  if hp : plan.size = P.code.size then
    if ht : tgts.size = P.code.size then
      verifyScanLoop P tgts plan hp ht 0
    else false
  else false

/-- Recursive byte-level validator checking that every super opcode byte in `words` is followed by
the exact `BaseKind.opcode` bytes of its tail components, satisfies its `SuperChain` byte-level
register-chaining contract, and never crosses `tgts`. -/
@[expose] public def verifySuperWordsLoop (P : Prog) (tgts : Array Bool) (words : ByteArray)
    (ht : tgts.size = P.code.size) (hw : words.size = P.code.size * 8) (i : Nat) : Bool :=
  if hi : i < P.code.size then
    let op := words[i * 8]'(by omega)
    let ok :=
      match superDescOfOp? op with
      | none => true
      | some desc =>
        match desc.shape with
        | .pair k1 k2 =>
          if h1 : i + 1 < P.code.size then
            !(tgts[i + 1]'(ht ▸ h1)) &&
            (k1.isFallthrough || (words[i * 8 + 4]'(by omega) &&& 7) == 0) &&
            words[(i + 1) * 8]'(by omega) == k2.opcode &&
            checkSuperChainPairWords desc.chain words i (by omega)
          else false
        | .triple _ k2 k3 =>
          if h2 : i + 2 < P.code.size then
            !(tgts[i + 1]'(ht ▸ (by omega))) &&
            !(tgts[i + 2]'(ht ▸ h2)) &&
            words[(i + 1) * 8]'(by omega) == k2.opcode &&
            words[(i + 2) * 8]'(by omega) == k3.opcode &&
            checkSuperChainTripleWords desc.chain words i (by omega)
          else false
    ok && verifySuperWordsLoop P tgts words ht hw (i + 1)
  else true
termination_by P.code.size - i

/-- Byte-level CFG-safety & component-opcode validator for packed bytecode `words`. -/
@[expose] public def verifySuperWords (P : Prog) (words : ByteArray) : Bool :=
  let tgts := computeSuperTargets P
  if ht : tgts.size = P.code.size then
    if hw : words.size = P.code.size * 8 then
      verifySuperWordsLoop P tgts words ht hw 0
    else false
  else false

/-! ## Finite Static Table Invariants (`by decide`) -/

/-- All 62 `superTable` entries have distinct `op` bytes `< 255` matching `superIdxOfOp?`, and
every non-final component can fall through (`canFallthrough` for pairs, `isFallthrough` for
triples). -/
public theorem superTable_wf :
    superTable.size = 62 ∧
    (List.range 62).all (fun i =>
      match superTable[i]? with
      | some d =>
        d.op < 255 &&
        superIdxOfOp? d.op == some i &&
        match d.shape with
        | .pair k1 _ => k1.canFallthrough
        | .triple k1 k2 _ => k1.isFallthrough && k2.isFallthrough
      | none => false) = true := by
  decide

/-- Every byte `op` accepted by `superIdxOfOp?` has `sid < superTable.size` (`62`) and
`(superTable[sid]).op = op`. -/
public theorem superIdxOfOp?_spec {op : UInt8} {sid : Nat}
    (h : superIdxOfOp? op = some sid) :
    ∃ (hs : sid < superTable.size), (superTable[sid]'hs).op = op := by
  unfold superIdxOfOp? at h
  split at h <;> cases h <;> exact ⟨by decide, rfl⟩

/-- Every descriptor `desc` returned by `superDescOfOp? op` comes from a valid `superTable[sid]`
entry (`sid < superTable.size`, `62`) with `desc.op = op`. -/
public theorem superDescOfOp?_spec {op : UInt8} {desc : SuperDesc}
    (h : superDescOfOp? op = some desc) :
    ∃ (sid : Nat) (hs : sid < superTable.size),
      superTable[sid]'hs = desc ∧ desc.op = op := by
  unfold superDescOfOp? at h
  cases hidx : superIdxOfOp? op with
  | none => rw [hidx] at h; cases h
  | some sid =>
    rw [hidx] at h
    dsimp only at h
    obtain ⟨hs, hop⟩ := superIdxOfOp?_spec hidx
    rw [Array.getElem?_eq_getElem hs] at h
    cases h
    exact ⟨sid, hs, rfl, hop⟩

/-- Every superinstruction opcode in `superTable` is disjoint from every `BaseKind.opcode` and
`coldOpcode` (`255`), and `BaseKind.opcode` is injective. -/
public theorem superOp_baseOp_disjoint :
    let baseList : List BaseKind :=
      [ .jmp, .addM64, .addI64, .jult, .shlI64, .ld4x, .movI32, .ld4, .ld8,
        .jnz, .st4, .jeqI8, .lshrI, .jneI8, .addI32, .mov, .juge, .st8, .st1,
        .andI32, .ld1x, .ld1, .cmpIult32, .cmpIuge32, .cmpIsge8, .or, .shlI32, .subb,
        .st4x, .jne, .jtstC8, .jtst8, .jntst8, .select,
        .cmpEq, .cmpUlt, .cmpUgt, .cmpUge, .cmpIeq32, .cmpIne32,
        .ld8d, .jsgt8, .orI32, .subI64 ]
    baseList.all (fun k =>
      (superIdxOfOp? k.opcode).isNone &&
      k.opcode != coldOpcode &&
      baseList.all (fun k' => !(k.opcode == k'.opcode) || k == k')) = true ∧
    (superIdxOfOp? coldOpcode).isNone = true := by
  decide

/-- Array-free `superFirstKind?` agrees with `(superDescOfOp? op).map (·.shape.firstKind)`. -/
public theorem superFirstKind?_eq (op : UInt8) :
    superFirstKind? op = (superDescOfOp? op).map (fun d => d.shape.firstKind) := by
  cases op with | ofBitVec op => revert op; decide

end LeanQbe.T.FastInterp
