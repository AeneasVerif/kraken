/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure-`Nat` `LQB0` Bytecode & `SizedBytes` Wire Codec (`Examples/LeanKernel/Accel/Lqb0`)

Minimal, self-contained (`0` project imports, pure `Nat`/`List`/`Bool`/`Option`/`Prod` ONLY —
no `String`, `Array`, `ByteArray`, `Quot`, `BitVec`, `UInt8`, or `NativeAbi` in the `EnvPinned`
kernel trigger closure!) flat integer-indexed bytecode ISA (`30` opcodes `0..29`) shared
identically by Proven-VM (`CoreVM`) and Proven-JIT (`Option J-A`):

1. **Length-Sentineled `SizedBytes` `Nat` Codec**:
   - `encodeBytesNat bs := littleEndianNat bs + (1 <<< (8 * bs.length))`
   - `sizedBytesLen? n`: `O(log L)` 28-step binary search via `Nat.shiftRight` checking
     `n >>> (8 * len) = 1` without unfolding `Nat.log2`, matching `LeanQbe.T.Native.NatBytes`
     bit-for-bit on all buffers `< 2^28` bytes (`256 MiB`).
2. **64-Bit Word-Aligned `LQB0` Binary Wire Format** (`decodeMod0` / `encodeMod0`):
   - Word `0`: `magic = 0x4142514C` (`"LQBA"` LE) in bits `0..31`, `numFns` in bits `32..63`.
   - Word `1`: `outLen` in bits `0..31`, `maxDepth` in bits `32..63`.
   - Per function: 64-bit header `(numArgs:8, numRegs:8, reserved:16=0, codeLen:32)` followed by
     `codeLen` 64-bit instruction words `(op:8, dst:8, src1:8, src2:8, imm:32)`.
   - `decodeMod0` reads 64-bit words directly via `Nat.shiftRight prog (64 * wordIdx)` (`O(n/8)`
     contiguous `LkMpz` limb reads in C0++).
3. **30 Opcodes (`0..29`)**:
   - Constants & moves (`0..2`): `constLo`, `constHi`, `mov`
   - 64-bit ALU (`3..7`): `add`, `sub`, `mul`, `udiv`, `umod`
   - 64-bit bitops (`8..10`): `band`, `bor`, `bxor`
   - 64-bit shifts (`11..13`): `shl`, `lshr`, `ashr`
   - 64-bit comparisons (`14..16`): `ceq`, `cult`, `cslt`
   - SFI-checked memory ops (`17..22`): `load8/32/64`, `store8/32/64`
   - Control flow (`23..26`): `jmp`, `jnz`, `call`, `ret`
   - Explicit inline SFI guards (`27..29`): `sfiCheckMem`, `sfiCheckDepth`, `trap`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Fixed ABI, Bounds, and 30-Opcode Table (`0..29`) -/

abbrev u64Mod : Nat := 18446744073709551616
abbrev u64SignBit : Nat := 9223372036854775808
abbrev u32Mod : Nat := 4294967296
abbrev lqb0Magic : Nat := 0x4142514C
abbrev maxBufLen : Nat := 134217728
abbrev maxArenaLen : Nat := 268435456
abbrev maxAllowedDepth : Nat := 256
abbrev maxRegs : Nat := 255
abbrev abiNumArgs : Nat := 6

abbrev opConstLo : Nat := 0
abbrev opConstHi : Nat := 1
abbrev opMov : Nat := 2
abbrev opAdd : Nat := 3
abbrev opSub : Nat := 4
abbrev opMul : Nat := 5
abbrev opUdiv : Nat := 6
abbrev opUmod : Nat := 7
abbrev opBand : Nat := 8
abbrev opBor : Nat := 9
abbrev opBxor : Nat := 10
abbrev opShl : Nat := 11
abbrev opLshr : Nat := 12
abbrev opAshr : Nat := 13
abbrev opCeq : Nat := 14
abbrev opCult : Nat := 15
abbrev opCslt : Nat := 16
abbrev opLoad8 : Nat := 17
abbrev opLoad32 : Nat := 18
abbrev opLoad64 : Nat := 19
abbrev opStore8 : Nat := 20
abbrev opStore32 : Nat := 21
abbrev opStore64 : Nat := 22
abbrev opJmp : Nat := 23
abbrev opJnz : Nat := 24
abbrev opCall : Nat := 25
abbrev opRet : Nat := 26
abbrev opSfiCheckMem : Nat := 27
abbrev opSfiCheckDepth : Nat := 28
abbrev opTrap : Nat := 29

/-- Compact 14-way opcode dispatch tag grouping the 30 numeric `LQB0` opcodes (`0..29`). -/
inductive OpKind : Type
  | constLo
  | constHi
  | mov
  | binOp
  | load
  | store
  | jmp
  | jnz
  | call
  | ret
  | checkMem
  | checkDepth
  | trap
  | bad

/-- Classify a raw `Nat` opcode into its `OpKind` dispatch tag. -/
def opKind (op : Nat) : OpKind :=
  if Nat.ble op 2 then
    match op with
    | 0 => .constLo
    | 1 => .constHi
    | _ => .mov
  else if Nat.ble op 16 then .binOp
  else if Nat.ble op 19 then .load
  else if Nat.ble op 22 then .store
  else
    match op - 23 with
    | 0 => .jmp
    | 1 => .jnz
    | 2 => .call
    | 3 => .ret
    | 4 => .checkMem
    | 5 => .checkDepth
    | 6 => .trap
    | _ => .bad

/-! ## 2. Core Pure-`Nat` Result & Bytecode Module Types -/

/-- Three-valued execution result matching `WordLoopMem.Res` (fuel-monotone). -/
inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq

def Res.isOk {α : Type} : Res α → Bool
  | .ok _ => true
  | _ => false

def Res.getOk {α : Type} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

/-- One fixed-width 64-bit `LQB0` bytecode instruction `(op:8, dst:8, src1:8, src2:8, imm:32)`. -/
structure Instr0 where
  op : Nat
  dst : Nat
  src1 : Nat
  src2 : Nat
  imm : Nat
  deriving DecidableEq

/-- One integer-indexed `LQB0` function body. -/
structure FlatFn0 where
  numArgs : Nat
  numRegs : Nat
  code : List Instr0
  deriving DecidableEq

/-- Decoded `LQB0` bytecode module (entry function is `fns[0]` with 6-register ABI). -/
structure FlatMod0 where
  outLen : Nat
  maxDepth : Nat
  fns : List FlatFn0
  deriving DecidableEq

/-! ## 3. Pure-`Nat` `SizedBytes` Wire Codec (Kernel-Fast, Zero `Nat.log2`) -/

/-- 28-step binary search for the highest byte position `len < 2^28` with `n >>> (8 * len) ≥ 1`.
Guards recursion on `match n with | 0 => 0 | _ + 1 => ...` so symbolic `whnf` stops at depth `1`
(zero symbolic blowup) while concrete `Nat` literals reduce in `28` kernel shifts via `rfl`. -/
def sizedBytesLenAux (n acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    match n with
    | 0 => 0
    | _ + 1 =>
      let step := Nat.shiftLeft 1 k
      let acc' := if Nat.ble 1 (Nat.shiftRight n (8 * (acc + step))) then acc + step else acc
      sizedBytesLenAux n acc' k

/-- Exact length check for a length-sentineled `SizedBytes` `Nat` (`n >>> (8 * len) = 1`,
`len < 2^28`), using only native kernel `Nat.shiftRight` / `Nat.shiftLeft` / `Nat.ble`. -/
def sizedBytesLen? (n : Nat) : Option Nat :=
  let len := sizedBytesLenAux n 0 28
  if Nat.beq (Nat.shiftRight n (8 * len)) 1 then some len else none

/-- Decode the lowest `k` little-endian bytes (`0..255`) of `n`. -/
def decodeBytesNatAux (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (n % 256) :: decodeBytesNatAux (n / 256) k

/-- Decode a valid length-sentineled `SizedBytes` `Nat` into its exact byte list. -/
def decodeBytesNat? (n : Nat) : Option (List Nat) :=
  match sizedBytesLen? n with
  | none => none
  | some len => some (decodeBytesNatAux n len)

/-- Little-endian natural value of a byte list (each byte reduced mod 256). -/
def littleEndianNat : List Nat → Nat
  | [] => 0
  | b :: bs => (b % 256) + 256 * littleEndianNat bs

/-- Encode a byte list as a length-sentineled `SizedBytes` `Nat` literal. -/
def encodeBytesNat (bs : List Nat) : Nat :=
  littleEndianNat bs + Nat.shiftLeft 1 (8 * bs.length)

/-! ## 4. 64-Bit Word-Aligned `LQB0` Program Decoder & Encoder -/

/-- Extract the `idx`-th 64-bit little-endian word of `prog`. -/
def readWord64 (prog idx : Nat) : Nat :=
  (Nat.shiftRight prog (64 * idx)) % u64Mod

/-- Unpack one 64-bit word into an `Instr0`. -/
def decodeInstr0 (w : Nat) : Instr0 :=
  { op := w % 256
    dst := (Nat.shiftRight w 8) % 256
    src1 := (Nat.shiftRight w 16) % 256
    src2 := (Nat.shiftRight w 24) % 256
    imm := (Nat.shiftRight w 32) % u32Mod }

/-- Decode `count` consecutive 64-bit instruction words starting at `wordIdx`. -/
def decodeInstrs (prog wordIdx : Nat) : Nat → List Instr0
  | 0 => []
  | count + 1 => decodeInstr0 (readWord64 prog wordIdx) :: decodeInstrs prog (wordIdx + 1) count

/-- Decode `remFns` functions sequentially while enforcing `totalWords` bounds. -/
def decodeFns (prog wordIdx totalWords : Nat) : Nat → Option (List FlatFn0 × Nat)
  | 0 => some ([], wordIdx)
  | remFns + 1 =>
    if Nat.ble (wordIdx + 1) totalWords then
      let hdr := readWord64 prog wordIdx
      let numArgs := hdr % 256
      let numRegs := (Nat.shiftRight hdr 8) % 256
      let reserved := (Nat.shiftRight hdr 16) % 65536
      let codeLen := (Nat.shiftRight hdr 32) % u32Mod
      if Nat.beq reserved 0 && Nat.ble codeLen (totalWords - (wordIdx + 1)) then
        let code := decodeInstrs prog (wordIdx + 1) codeLen
        match decodeFns prog (wordIdx + 1 + codeLen) totalWords remFns with
        | some (rest, endIdx) => some ({ numArgs, numRegs, code } :: rest, endIdx)
        | none => none
      else none
    else none

/-- Decode a `SizedBytes` `Nat` program literal into a `FlatMod0` (rejects trailing bytes). -/
def decodeMod0 (prog : Nat) : Option FlatMod0 :=
  match sizedBytesLen? prog with
  | none => none
  | some byteLen =>
    if Nat.beq (byteLen % 8) 0 then
      let totalWords := byteLen / 8
      if Nat.ble 2 totalWords then
        let w0 := readWord64 prog 0
        let w1 := readWord64 prog 1
        let magic := w0 % u32Mod
        let numFns := (Nat.shiftRight w0 32) % u32Mod
        let outLen := w1 % u32Mod
        let maxDepth := (Nat.shiftRight w1 32) % u32Mod
        if Nat.beq magic lqb0Magic then
          match decodeFns prog 2 totalWords numFns with
          | some (fns, endIdx) =>
            if Nat.beq endIdx totalWords then some { outLen, maxDepth, fns } else none
          | none => none
        else none
      else none
    else none

/-- Pack one `Instr0` into a 64-bit word. -/
def encodeInstr0 (ins : Instr0) : Nat :=
  (ins.op % 256) +
  256 * ((ins.dst % 256) +
  256 * ((ins.src1 % 256) +
  256 * ((ins.src2 % 256) +
  256 * (ins.imm % u32Mod))))

/-- Pack one `FlatFn0` into its header word followed by its instruction words. -/
def encodeFn0Words (fn : FlatFn0) : List Nat :=
  let hdr := (fn.numArgs % 256) + 256 * (fn.numRegs % 256) + u32Mod * (fn.code.length % u32Mod)
  hdr :: fn.code.map encodeInstr0

/-- Pack a list of functions into contiguous 64-bit words. -/
def encodeFnsWords : List FlatFn0 → List Nat
  | [] => []
  | fn :: rest => encodeFn0Words fn ++ encodeFnsWords rest

/-- Pack a `FlatMod0` into its full list of 64-bit little-endian words. -/
def encodeMod0Words (m : FlatMod0) : List Nat :=
  let w0 := lqb0Magic + u32Mod * (m.fns.length % u32Mod)
  let w1 := (m.outLen % u32Mod) + u32Mod * (m.maxDepth % u32Mod)
  w0 :: w1 :: encodeFnsWords m.fns

/-- Little-endian natural value of a list of 64-bit words. -/
def littleEndianWords : List Nat → Nat
  | [] => 0
  | w :: ws => (w % u64Mod) + u64Mod * littleEndianWords ws

/-- Encode a `FlatMod0` as a single length-sentineled `SizedBytes` `Nat` literal. -/
def encodeMod0 (m : FlatMod0) : Nat :=
  let ws := encodeMod0Words m
  littleEndianWords ws + Nat.shiftLeft 1 (64 * ws.length)

/-! ## 5. Convenient Instruction Builders (Outside `EnvPinned`) -/

def mkInstr0 (op dst src1 src2 imm : Nat) : Instr0 := { op, dst, src1, src2, imm }
def mkConstLo (dst imm : Nat) : Instr0 := mkInstr0 opConstLo dst 0 0 imm
def mkConstHi (dst imm : Nat) : Instr0 := mkInstr0 opConstHi dst 0 0 imm
def mkMov (dst src1 : Nat) : Instr0 := mkInstr0 opMov dst src1 0 0
def mkBin (op dst src1 src2 : Nat) : Instr0 := mkInstr0 op dst src1 src2 0
def mkLoad (op dst addrReg : Nat) : Instr0 := mkInstr0 op dst addrReg 0 0
def mkStore (op addrReg valReg : Nat) : Instr0 := mkInstr0 op 0 addrReg valReg 0
def mkJmp (target : Nat) : Instr0 := mkInstr0 opJmp 0 0 0 target
def mkJnz (condReg target : Nat) : Instr0 := mkInstr0 opJnz 0 condReg 0 target
def mkCall (dst baseReg argc fnIdx : Nat) : Instr0 := mkInstr0 opCall dst baseReg argc fnIdx
def mkRet (valReg : Nat) : Instr0 := mkInstr0 opRet 0 valReg 0 0
def mkSfiCheckMem (addrReg width : Nat) : Instr0 := mkInstr0 opSfiCheckMem 0 addrReg 0 width
def mkSfiCheckDepth : Instr0 := mkInstr0 opSfiCheckDepth 0 0 0 0
def mkTrap : Instr0 := mkInstr0 opTrap 0 0 0 0

end

end LeanQbe.T.Examples.LeanKernel.Accel
