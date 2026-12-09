/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Core.Slot

/-!
# RB64 Virtual Machine ISA and Program Representation (`LeanQbe.T.FastInterp.RB64.Isa`)

Defines the 81-constructor RV64IM+Zbb-shaped 3-address virtual machine ISA (`RB64.Instr`),
per-function metadata (`RB64.FnInfo`, carrying `privBase` for window-private scratch slots),
compiled module container (`RB64.Prog`), well-formedness (`Instr.wf`, `wfRange`, `Prog.wf`),
control-flow closure (`Instr.isTerminator`, `FnInfo.closed`, `Prog.closed`), and slot-range
helpers (`Instr.tgt?`, `Instr.instrPrivFree`).

Naming conventions:
* Every shared RV64I/Zbb mnemonic (`add`, `sub`, `sll`, `srl`, `sra`, `mul`, `rol`, `ror`, `rori`,
  `slt`, `sltu`, `addi`, `andi`, `ori`, `xori`, `slti`, `sltiu`, `slli`, `srli`, `srai`, `sextb`,
  `sexth`, `sextw`, `zexth`, `zextw`, `clz`, `ctz`, `cpop`, `rev8`, `lb..sd`, `beq..bgeu`) has
  exact RV64 semantics (64-bit shift amounts `& 63`, `clz/ctz(0) = 64`).
* Zero-extended 32-bit operations carry the distinct `*zw` suffix (`addzw`, `subzw`, `mulzw`,
  `sllzw`, `srazw`, `srlzw`, `addizw`, `sllizw`, `sraizw`, `srlizw`). `srlzw` and `srlizw` carry
  a canonical-operand contract (trapping if input `a ≥ 2^32`).
* Division/remainder VM intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`) map 1:1
  onto FastInterp LIR division ops, matching `LeanQbe.T.Ops` UB/total semantics directly.
* CallBank operations use `bcall`/`bret` (avoiding collision with RV64 pseudo-instructions).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-- 81-constructor RB64 virtual-machine instruction set with strictly scalar operands. -/
inductive Instr where
  /-- 64-bit wrapping addition `d := a + b`. -/
  | add (d a b : Slot)
  /-- 64-bit wrapping subtraction `d := a - b`. -/
  | sub (d a b : Slot)
  /-- 64-bit bitwise AND `d := a &&& b`. -/
  | and (d a b : Slot)
  /-- 64-bit bitwise OR `d := a ||| b`. -/
  | or (d a b : Slot)
  /-- 64-bit bitwise XOR `d := a ^^^ b`. -/
  | xor (d a b : Slot)
  /-- 64-bit logical left shift `d := a <<< (b &&& 63)`. -/
  | sll (d a b : Slot)
  /-- 64-bit logical right shift `d := a >>> (b &&& 63)`. -/
  | srl (d a b : Slot)
  /-- 64-bit arithmetic right shift `d := a >>s (b &&& 63)`. -/
  | sra (d a b : Slot)
  /-- 64-bit wrapping multiplication `d := a * b`. -/
  | mul (d a b : Slot)
  /-- 64-bit rotate left `d := rol64(a, b &&& 63)`. -/
  | rol (d a b : Slot)
  /-- 64-bit rotate right `d := ror64(a, b &&& 63)`. -/
  | ror (d a b : Slot)
  /-- 64-bit signed less-than `d := if a <s b then 1 else 0`. -/
  | slt (d a b : Slot)
  /-- 64-bit unsigned less-than `d := if a <u b then 1 else 0`. -/
  | sltu (d a b : Slot)
  /-- 64-bit equality `d := if a == b then 1 else 0`. -/
  | seq (d a b : Slot)
  /-- 64-bit inequality `d := if a != b then 1 else 0`. -/
  | sne (d a b : Slot)
  /-- Zero-extended 32-bit addition `d := (a + b) &&& mask32` (not RV64 sign-extending `addw`). -/
  | addzw (d a b : Slot)
  /-- Zero-extended 32-bit subtraction `d := (a - b) &&& mask32`. -/
  | subzw (d a b : Slot)
  /-- Zero-extended 32-bit multiplication `d := (a * b) &&& mask32`. -/
  | mulzw (d a b : Slot)
  /-- Zero-extended 32-bit logical left shift `d := (a <<< (b &&& 31)) &&& mask32`. -/
  | sllzw (d a b : Slot)
  /-- Zero-extended 32-bit arithmetic right shift `d := zext32(sext32(a) >>s (b &&& 31))`. -/
  | srazw (d a b : Slot)
  /-- Zero-extended 32-bit logical right shift; traps unless `a < 2^32`, else `a >>> (b &&& 31)`. -/
  | srlzw (d a b : Slot)
  /-- 64-bit add immediate `d := a + imm`. -/
  | addi (d a : Slot) (imm : UInt64)
  /-- 64-bit bitwise AND immediate `d := a &&& imm`. -/
  | andi (d a : Slot) (imm : UInt64)
  /-- 64-bit bitwise OR immediate `d := a ||| imm`. -/
  | ori (d a : Slot) (imm : UInt64)
  /-- 64-bit bitwise XOR immediate `d := a ^^^ imm`. -/
  | xori (d a : Slot) (imm : UInt64)
  /-- 64-bit signed less-than immediate `d := if a <s imm then 1 else 0`. -/
  | slti (d a : Slot) (imm : UInt64)
  /-- 64-bit unsigned less-than immediate `d := if a <u imm then 1 else 0`. -/
  | sltiu (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit add immediate `d := (a + imm) &&& mask32`. -/
  | addizw (d a : Slot) (imm : UInt64)
  /-- Zero-extended 32-bit shift-left immediate `d := (a <<< amt) &&& mask32` (`amt < 32`). -/
  | sllizw (d a : Slot) (amt : UInt8)
  /-- Zero-extended 32-bit arithmetic right shift imm `d := zext32(sext32(a) >>s amt)` (`< 32`). -/
  | sraizw (d a : Slot) (amt : UInt8)
  /-- Zero-extended 32-bit logical right shift imm; traps unless `a < 2^32` (`amt < 32`). -/
  | srlizw (d a : Slot) (amt : UInt8)
  /-- 64-bit logical left shift immediate `d := a <<< amt` (`amt < 64`). -/
  | slli (d a : Slot) (amt : UInt8)
  /-- 64-bit logical right shift immediate `d := a >>> amt` (`amt < 64`). -/
  | srli (d a : Slot) (amt : UInt8)
  /-- 64-bit arithmetic right shift immediate `d := a >>s amt` (`amt < 64`). -/
  | srai (d a : Slot) (amt : UInt8)
  /-- 64-bit rotate right immediate `d := ror64(a, amt)` (`amt < 64`). -/
  | rori (d a : Slot) (amt : UInt8)
  /-- Slot-to-slot 64-bit copy `d := a`. -/
  | mov (d a : Slot)
  /-- 64-bit immediate materialization `d := imm`. -/
  | movi (d : Slot) (imm : UInt64)
  /-- 64-bit two's-complement negation `d := 0 - a`. -/
  | neg (d a : Slot)
  /-- 64-bit bitwise complement `d := ~~~a`. -/
  | not (d a : Slot)
  /-- Sign-extend low 8 bits to 64 bits `d := sext8(a)`. -/
  | sextb (d a : Slot)
  /-- Sign-extend low 16 bits to 64 bits `d := sext16(a)`. -/
  | sexth (d a : Slot)
  /-- Sign-extend low 32 bits to 64 bits `d := sext32(a)`. -/
  | sextw (d a : Slot)
  /-- Zero-extend low 16 bits to 64 bits `d := a &&& 0xffff`. -/
  | zexth (d a : Slot)
  /-- Zero-extend low 32 bits to 64 bits `d := a &&& 0xffffffff`. -/
  | zextw (d a : Slot)
  /-- 64-bit count leading zeros (`clz(0) = 64`). -/
  | clz (d a : Slot)
  /-- 64-bit count trailing zeros (`ctz(0) = 64`). -/
  | ctz (d a : Slot)
  /-- 64-bit population count. -/
  | cpop (d a : Slot)
  /-- 64-bit byte-order reversal (RV64 Zbb `rev8`). -/
  | rev8 (d a : Slot)
  /-- Trapping unsigned division (traps on `b == 0`; 1:1 with FI `.udiv`). -/
  | udivt (d a b : Slot)
  /-- Trapping unsigned remainder (traps on `b == 0`; 1:1 with FI `.urem`). -/
  | uremt (d a b : Slot)
  /-- Trapping signed division at width `64 - sh` masked by `m` (traps on `/0`, `intMin / -1`). -/
  | sdivt (d a b : Slot) (sh : UInt8) (m : UInt64)
  /-- Trapping signed remainder at width `64 - sh` masked by `m` (traps on `%0`, `intMin % -1`). -/
  | sremt (d a b : Slot) (sh : UInt8) (m : UInt64)
  /-- Total unsigned division returning `0` on `b == 0` (1:1 with FI `.udiv0`). -/
  | udivz (d a b : Slot)
  /-- Total signed division (`a/0 = 0`, `intMin / -1 = intMin`) at width `64 - sh`, mask `m`. -/
  | sdivz (d a b : Slot) (sh : UInt8) (m : UInt64)
  /-- 1-byte LE sign-extending load from `base + disp` (traps on unmapped memory). -/
  | lb (d base : Slot) (disp : UInt64)
  /-- 2-byte LE sign-extending load from `base + disp` (traps on unmapped memory). -/
  | lh (d base : Slot) (disp : UInt64)
  /-- 4-byte LE sign-extending load from `base + disp` (traps on unmapped memory). -/
  | lw (d base : Slot) (disp : UInt64)
  /-- 1-byte LE zero-extending load from `base + disp` (traps on unmapped memory). -/
  | lbu (d base : Slot) (disp : UInt64)
  /-- 2-byte LE zero-extending load from `base + disp` (traps on unmapped memory). -/
  | lhu (d base : Slot) (disp : UInt64)
  /-- 4-byte LE zero-extending load from `base + disp` (traps on unmapped memory). -/
  | lwu (d base : Slot) (disp : UInt64)
  /-- 8-byte LE load from `base + disp` (traps on unmapped memory). -/
  | ld (d base : Slot) (disp : UInt64)
  /-- 1-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sb (v base : Slot) (disp : UInt64)
  /-- 2-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sh (v base : Slot) (disp : UInt64)
  /-- 4-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sw (v base : Slot) (disp : UInt64)
  /-- 8-byte LE store of `v` to `base + disp` (traps on unmapped memory). -/
  | sd (v base : Slot) (disp : UInt64)
  /-- Unconditional jump to PC `tgt`. -/
  | jmp (tgt : UInt32)
  /-- Branch to `tgt` if `c == 0`. -/
  | beqz (c : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `c != 0`. -/
  | bnez (c : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a == b`. -/
  | beq (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a != b`. -/
  | bne (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a <s b` (64-bit signed). -/
  | blt (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a ≥s b` (64-bit signed). -/
  | bge (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a <u b` (64-bit unsigned). -/
  | bltu (a b : Slot) (tgt : UInt32)
  /-- Branch to `tgt` if `a ≥u b` (64-bit unsigned). -/
  | bgeu (a b : Slot) (tgt : UInt32)
  /-- Conditional select `d := if c != 0 then a else b`. -/
  | select (d c a b : Slot)
  /-- 64-bit add with carry `(dsum, dcout) := evalAddc 64 mask64 a b c`. -/
  | addc (dsum dcout a b c : Slot)
  /-- 64-bit subtract with borrow `(ddiff, dbout) := evalSubb mask64 a b c`. -/
  | subb (ddiff dbout a b c : Slot)
  /-- 64×64→128 unsigned widening multiply `(dlo, dhi) := umul64 a b`. -/
  | umulw (dlo dhi a b : Slot)
  /-- CallBank function call reading `arity` args at `argBase`, writing results at `retBase`. -/
  | bcall (fn : UInt32) (argBase retBase : Slot)
  /-- CallBank return of `retCount` values starting at `resBase`. -/
  | bret (resBase : Slot)
  /-- Unconditional trap (undefined behavior / fault). -/
  | trap
  deriving DecidableEq, Repr, Inhabited

/-- Compiled RB64 function metadata. Slots in `[privBase, numSlots)` are reserved for
window-private and lowering-internal scratch. -/
structure FnInfo where
  entry : UInt32
  codeLen : UInt32
  arity : UInt16
  retCount : UInt16
  numSlots : UInt16
  privBase : UInt16
  deriving DecidableEq, Repr, Inhabited

/-- Construct `FnInfo` with no reserved window-private slots (`privBase := numSlots`). -/
def FnInfo.ofSimple (entry codeLen : UInt32) (arity retCount numSlots : UInt16) : FnInfo :=
  { entry, codeLen, arity, retCount, numSlots, privBase := numSlots }

/-- Project `RB64.FnInfo` to FastInterp LIR `FnInfo` (keeping `numSlots` or overriding it). -/
def FnInfo.toFI (fn : FnInfo) (newEntry newCodeLen : UInt32)
    (newNumSlots : UInt16 := fn.numSlots) : FastInterp.FnInfo :=
  { entry := newEntry
    codeLen := newCodeLen
    arity := fn.arity
    retCount := fn.retCount
    numSlots := newNumSlots }

/-- Compiled RB64 program container (append-only for future extensions). -/
structure Prog where
  code : Array Instr
  fns : Array FnInfo
  fnNames : Array String
  deriving DecidableEq, Repr, Inhabited

/-- Look up a function index by symbol name. -/
def Prog.findFn (P : Prog) (name : String) : Option Nat :=
  P.fnNames.findIdx? (· == name)

/-- Check that a PC target `tgt` falls within `caller`'s code range. -/
def tgtInRange (caller : FnInfo) (tgt : UInt32) : Bool :=
  caller.entry.toNat ≤ tgt.toNat &&
    tgt.toNat < caller.entry.toNat + caller.codeLen.toNat

/-- Extract the branch target `UInt32` of `ins`, if `ins` is a jump or conditional branch. -/
def Instr.tgt? : Instr → Option UInt32
  | .jmp tgt | .beqz _ tgt | .bnez _ tgt
  | .beq _ _ tgt | .bne _ _ tgt | .blt _ _ tgt | .bge _ _ tgt
  | .bltu _ _ tgt | .bgeu _ _ tgt => some tgt
  | _ => none

/-- Instructions that never fall through sequentially to `pc + 1`. -/
def Instr.isTerminator : Instr → Bool
  | .jmp _ | .bret _ | .trap => true
  | _ => false

/-- Check slot and scalar-field well-formedness for one `RB64.Instr` inside `caller`. -/
def Instr.wf (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) : Bool :=
  let ns := caller.numSlots.toNat
  let ok1 (a : Slot) := a.toNat < ns
  let ok2 (a b : Slot) := a.toNat < ns && b.toNat < ns
  let ok3 (a b c : Slot) := a.toNat < ns && b.toNat < ns && c.toNat < ns
  let ok4 (a b c d : Slot) := ok3 a b c && d.toNat < ns
  let ok5 (a b c d e : Slot) := ok4 a b c d && e.toNat < ns
  match ins with
  | .add d a b | .sub d a b | .and d a b | .or d a b | .xor d a b
  | .sll d a b | .srl d a b | .sra d a b | .mul d a b | .rol d a b | .ror d a b
  | .slt d a b | .sltu d a b | .seq d a b | .sne d a b
  | .addzw d a b | .subzw d a b | .mulzw d a b | .sllzw d a b | .srazw d a b | .srlzw d a b
  | .udivt d a b | .uremt d a b | .udivz d a b =>
    ok3 d a b
  | .sdivt d a b shAmt _ | .sremt d a b shAmt _ | .sdivz d a b shAmt _ =>
    ok3 d a b && shAmt.toNat < 64
  | .addi d a _ | .andi d a _ | .ori d a _ | .xori d a _
  | .slti d a _ | .sltiu d a _ | .addizw d a _
  | .mov d a | .neg d a | .not d a
  | .sextb d a | .sexth d a | .sextw d a | .zexth d a | .zextw d a
  | .clz d a | .ctz d a | .cpop d a | .rev8 d a
  | .lb d a _ | .lh d a _ | .lw d a _
  | .lbu d a _ | .lhu d a _ | .lwu d a _ | .ld d a _
  | .sb d a _ | .sh d a _ | .sw d a _ | .sd d a _ =>
    ok2 d a
  | .slli d a amt | .srli d a amt | .srai d a amt | .rori d a amt =>
    ok2 d a && amt.toNat < 64
  | .sllizw d a amt | .sraizw d a amt | .srlizw d a amt =>
    ok2 d a && amt.toNat < 32
  | .movi d _ =>
    ok1 d
  | .jmp tgt =>
    tgtInRange caller tgt
  | .beqz c tgt | .bnez c tgt =>
    ok1 c && tgtInRange caller tgt
  | .beq a b tgt | .bne a b tgt | .blt a b tgt | .bge a b tgt
  | .bltu a b tgt | .bgeu a b tgt =>
    ok2 a b && tgtInRange caller tgt
  | .select d c a b | .umulw d c a b =>
    ok4 d c a b
  | .addc d0 d1 a b c | .subb d0 d1 a b c =>
    ok5 d0 d1 a b c
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee =>
      argBase.toNat + callee.arity.toNat ≤ ns &&
        retBase.toNat + callee.retCount.toNat ≤ ns
  | .bret resBase =>
    resBase.toNat + caller.retCount.toNat ≤ ns
  | .trap => true

/-- Check that every slot read or written by `ins` (including `bcall`/`bret` ranges) lies strictly
below `caller.privBase`. Used by `RB64.fnPrivOk` for instructions outside recognized windows. -/
def Instr.privFree (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) : Bool :=
  let pb := caller.privBase.toNat
  let ok1 (a : Slot) := a.toNat < pb
  let ok2 (a b : Slot) := a.toNat < pb && b.toNat < pb
  let ok3 (a b c : Slot) := a.toNat < pb && b.toNat < pb && c.toNat < pb
  let ok4 (a b c d : Slot) := ok3 a b c && d.toNat < pb
  let ok5 (a b c d e : Slot) := ok4 a b c d && e.toNat < pb
  match ins with
  | .add d a b | .sub d a b | .and d a b | .or d a b | .xor d a b
  | .sll d a b | .srl d a b | .sra d a b | .mul d a b | .rol d a b | .ror d a b
  | .slt d a b | .sltu d a b | .seq d a b | .sne d a b
  | .addzw d a b | .subzw d a b | .mulzw d a b | .sllzw d a b | .srazw d a b | .srlzw d a b
  | .udivt d a b | .uremt d a b | .udivz d a b
  | .sdivt d a b _ _ | .sremt d a b _ _ | .sdivz d a b _ _ =>
    ok3 d a b
  | .addi d a _ | .andi d a _ | .ori d a _ | .xori d a _
  | .slti d a _ | .sltiu d a _ | .addizw d a _
  | .slli d a _ | .srli d a _ | .srai d a _ | .rori d a _
  | .sllizw d a _ | .sraizw d a _ | .srlizw d a _
  | .mov d a | .neg d a | .not d a
  | .sextb d a | .sexth d a | .sextw d a | .zexth d a | .zextw d a
  | .clz d a | .ctz d a | .cpop d a | .rev8 d a
  | .lb d a _ | .lh d a _ | .lw d a _
  | .lbu d a _ | .lhu d a _ | .lwu d a _ | .ld d a _
  | .sb d a _ | .sh d a _ | .sw d a _ | .sd d a _
  | .beq d a _ | .bne d a _ | .blt d a _ | .bge d a _
  | .bltu d a _ | .bgeu d a _ =>
    ok2 d a
  | .movi d _ | .beqz d _ | .bnez d _ =>
    ok1 d
  | .select d c a b | .umulw d c a b =>
    ok4 d c a b
  | .addc d0 d1 a b c | .subb d0 d1 a b c =>
    ok5 d0 d1 a b c
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee =>
      argBase.toNat + callee.arity.toNat ≤ pb &&
        retBase.toNat + callee.retCount.toNat ≤ pb
  | .bret resBase =>
    resBase.toNat + caller.retCount.toNat ≤ pb
  | .jmp _ | .trap => true

/-- Check that every instruction in `[start, start + count)` is well-formed for `caller`. -/
def wfRange (code : Array Instr) (fns : Array FnInfo) (caller : FnInfo)
    (start count : Nat) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    match code[start]? with
    | none => false
    | some ins => ins.wf fns caller && wfRange code fns caller (start + 1) k

/-- Well-formedness of an `RB64.Prog`: valid tables, function ranges, `privBase`, targets, slots. -/
def Prog.wf (P : Prog) : Bool :=
  P.fns.size == P.fnNames.size &&
  P.code.size < 2 ^ 32 &&
  P.fns.size < 2 ^ 32 &&
  namesNodup P.fnNames.toList &&
  P.fns.all fun fn =>
    0 < fn.codeLen.toNat &&
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size &&
    fn.arity.toNat ≤ fn.privBase.toNat &&
    fn.privBase.toNat ≤ fn.numSlots.toNat &&
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat

/-- Check that `fn`'s last instruction is a terminator (`jmp` / `bret` / `trap`). -/
def FnInfo.closed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => ins.isTerminator
  | none => false

/-- Check that every function in `P` ends with a terminator. -/
def Prog.closed (P : Prog) : Bool :=
  P.fns.all (FnInfo.closed P.code)

end LeanQbe.T.FastInterp.RB64
