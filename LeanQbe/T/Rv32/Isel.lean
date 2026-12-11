module

public import LeanQbe.T.Rv32.Base

/-!
# RV32IM Instruction Selection (`LeanQbe.T.Rv32.Isel`)

Pure, kernel-reducible RV32IM instruction sequence builders targeting slot-backed
32-bit stack frames:

* Every emitted sequence is straight-line (`List Kraken.RISCV.Directive`, NO labels,
  NO branches, ONLY `.rv32im` instructions).
* Every store instruction is a full-word `SW` (NEVER `SB` or `SH`), guaranteeing
  100% compatibility with Bao1x's word-level `SyncRamStep` RDW.
* Every heap load for `.bool`, `i8`, `i16`, `i32` is byte-safe (`LBU` + shifts/OR),
  requiring ZERO alignment assumptions on heap addresses.
* Scratch registers are strictly `{t0, t1, t2, t3}` (`x5, x6, x7, x28`), never
  clobbering `sp`, `ra`, `a0`–`a7`, or `s0`–`s11`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV

/-! ## 1. Constant Materialization and Stack-Slot Access -/

/-- Materialize an arbitrary 32-bit constant `v` into `rd` using 1 or 2 RV32I instructions.
Uses `ADDI rd, x0, imm` when `v.toInt ∈ [-2048, 2047]`; otherwise splits `v = (hi20 << 12) + lo`
with signed 12-bit `lo` and unsigned 20-bit `hi20` so `LUI` + `ADDI` is exact for all `2^32`
values and always satisfies `encode32 .RV32` immediate bounds. -/
def emitLi32 (rd : Reg) (v : BitVec 32) : List Directive :=
  if decide (-2048 ≤ v.toInt) && decide (v.toInt ≤ 2047) then
    [.instr ⟨.ADDI rd .x0 (.int64 (Int64.ofInt v.toInt))⟩]
  else
    let lo : BitVec 32 := (v.extractLsb' 0 12).signExtend 32
    let hi20 : BitVec 20 := ((v - lo) >>> 12).extractLsb' 0 20
    [ .instr ⟨.LUI rd (.int64 (Int64.ofNat hi20.toNat))⟩,
      .instr ⟨.ADDI rd rd (.int64 (Int64.ofInt lo.toInt))⟩ ]

/-- Compute `rd := base + BitVec.ofInt 32 off`, using a single `ADDI` if `off ∈ [-2048, 2047]`,
or `emitLi32 .t3` + `ADD rd, base, .t3` otherwise (requires `base ≠ .t3`). -/
def emitAddSpImm (rd base : Reg) (off : Int) : List Directive :=
  if decide (-2048 ≤ off) && decide (off ≤ 2047) then
    [.instr ⟨.ADDI rd base (.int64 (Int64.ofInt off))⟩]
  else
    emitLi32 .t3 (BitVec.ofInt 32 off) ++ [.instr ⟨.ADD rd base .t3⟩]

/-- Load 32-bit word from stack slot `slotIdx` (`sp + 4 * slotIdx`) into `rd`.
Uses `.t3` as scratch only when `4 * slotIdx ≥ 2048`. -/
def emitLoadSlot (rd : Reg) (slotIdx : Nat) : List Directive :=
  let off := 4 * slotIdx
  if off < 2048 then
    [.instr ⟨.LW rd { base := .sp, offset := .int64 (Int64.ofNat off) }⟩]
  else
    emitLi32 .t3 (BitVec.ofNat 32 off) ++
    [ .instr ⟨.ADD .t3 .sp .t3⟩,
      .instr ⟨.LW rd { base := .t3, offset := .int64 0 }⟩ ]

/-- Store 32-bit word from `rs` into stack slot `slotIdx` (`sp + 4 * slotIdx`) via full-word `SW`.
Uses `.t3` as scratch only when `4 * slotIdx ≥ 2048` (requires `rs ≠ .t3`). -/
def emitStoreSlot (rs : Reg) (slotIdx : Nat) : List Directive :=
  let off := 4 * slotIdx
  if off < 2048 then
    [.instr ⟨.SW rs { base := .sp, offset := .int64 (Int64.ofNat off) }⟩]
  else
    emitLi32 .t3 (BitVec.ofNat 32 off) ++
    [ .instr ⟨.ADD .t3 .sp .t3⟩,
      .instr ⟨.SW rs { base := .t3, offset := .int64 0 }⟩ ]

/-- Load an IR operand `a : Arg K t` into register `rd` in canonical `Rv32ValHolds` form.
Rejects illegal types and `i64` immediates `≥ 2^32`. -/
def emitLoadArg (rd : Reg) (t : Ty) (a : Arg K t) (slotOf : Nat → Nat) : Option (List Directive) :=
  if !rv32LegalTy t then none
  else
    match a with
    | .var idx => some (emitLoadSlot rd (slotOf idx))
    | .imm c => (rv32ValToWord t c).map (emitLi32 rd)

/-! ## 2. Sub-Word Canonicalization and Comparison Helpers -/

/-- Supported sub-word and word integer bit-widths for RV32IM scalar ops (`i8`, `i16`, `i32`). -/
def isRv32IntWidth (n : Nat) : Bool :=
  n == 8 || n == 16 || n == 32

/-- Canonicalize low `n` bits of `rd` by zero-extending from width `n` to 32 bits:
* `n = 8`: `ANDI rd, rd, 0xFF`
* `n = 16`: `SLLI rd, rd, 16; SRLI rd, rd, 16`
* `n = 32, 64` (or other): no-op. -/
def emitMaskWidth (rd : Reg) (n : Nat) : List Directive :=
  match n with
  | 8  => [.instr ⟨.ANDI rd rd (.int64 0xFF)⟩]
  | 16 => [.instr ⟨.SLLI rd rd 16⟩, .instr ⟨.SRLI rd rd 16⟩]
  | _  => []

/-- Sign-extend the low `n` bits of `rd` to 32 bits (`SLLI` + `SRAI` for `n ∈ {8, 16}`,
no-op for `n = 32`). -/
def emitSextFrom (rd : Reg) (n : Nat) : List Directive :=
  match n with
  | 8  => [.instr ⟨.SLLI rd rd 24⟩, .instr ⟨.SRAI rd rd 24⟩]
  | 16 => [.instr ⟨.SLLI rd rd 16⟩, .instr ⟨.SRAI rd rd 16⟩]
  | _  => []

/-- Branchless integer comparison of canonical `n`-bit operands in `.t0` and `.t1`,
writing `0#32` or `1#32` to `.t0`. -/
def emitCmp (o : CmpOp) (n : Nat) : List Directive :=
  match o with
  | .eq  => [.instr ⟨.SUB .t0 .t0 .t1⟩, .instr ⟨.SLTIU .t0 .t0 (.int64 1)⟩]
  | .ne  => [.instr ⟨.SUB .t0 .t0 .t1⟩, .instr ⟨.SLTU .t0 .x0 .t0⟩]
  | .ult => [.instr ⟨.SLTU .t0 .t0 .t1⟩]
  | .ugt => [.instr ⟨.SLTU .t0 .t1 .t0⟩]
  | .ule => [.instr ⟨.SLTU .t0 .t1 .t0⟩, .instr ⟨.XORI .t0 .t0 (.int64 1)⟩]
  | .uge => [.instr ⟨.SLTU .t0 .t0 .t1⟩, .instr ⟨.XORI .t0 .t0 (.int64 1)⟩]
  | .slt => emitSextFrom .t0 n ++ emitSextFrom .t1 n ++ [.instr ⟨.SLT .t0 .t0 .t1⟩]
  | .sgt => emitSextFrom .t0 n ++ emitSextFrom .t1 n ++ [.instr ⟨.SLT .t0 .t1 .t0⟩]
  | .sle => emitSextFrom .t0 n ++ emitSextFrom .t1 n ++
            [.instr ⟨.SLT .t0 .t1 .t0⟩, .instr ⟨.XORI .t0 .t0 (.int64 1)⟩]
  | .sge => emitSextFrom .t0 n ++ emitSextFrom .t1 n ++
            [.instr ⟨.SLT .t0 .t0 .t1⟩, .instr ⟨.XORI .t0 .t0 (.int64 1)⟩]

/-- Helper for binary `OpCode` lowering on `.t0, .t1` into `dstSlot`. -/
def emitBinOp (t : Ty) (a b : Arg K t) (body : List Directive) (dstSlot : Nat)
    (slotOf : Nat → Nat) : Option (List Directive) :=
  match emitLoadArg .t0 t a slotOf, emitLoadArg .t1 t b slotOf with
  | some c0, some c1 => some (c0 ++ c1 ++ body ++ emitStoreSlot .t0 dstSlot)
  | _, _ => none

/-- Helper for unary `OpCode` lowering on `.t0` into `dstSlot`. -/
def emitUnOp (t : Ty) (a : Arg K t) (body : List Directive) (dstSlot : Nat)
    (slotOf : Nat → Nat) : Option (List Directive) :=
  match emitLoadArg .t0 t a slotOf with
  | some c0 => some (c0 ++ body ++ emitStoreSlot .t0 dstSlot)
  | none => none

/-- Shift-amount masking snippet for sub-word widths (`n ∈ {8, 16}` → `ANDI .t1, .t1, (n - 1)`,
`n = 32` → `[]`). -/
def emitMaskShiftAmt (n : Nat) : List Directive :=
  match n with
  | 8  => [.instr ⟨.ANDI .t1 .t1 (.int64 7)⟩]
  | 16 => [.instr ⟨.ANDI .t1 .t1 (.int64 15)⟩]
  | _  => []

/-! ## 3. Core Operation Instruction Selection (`emitOp`) -/

/-- Lower any whitelisted `OpCode` (`rv32SupportedOp code = true`) to a straight-line RV32IM
sequence reading operands from `slotOf` and storing the result to `dstSlots = [dstSlot]`. -/
def emitOp {sig rs : List Ty} (code : OpCode sig rs) (args : Tup (Arg K) sig)
    (dstSlots : List Nat) (slotOf : Nat → Nat) : Option (List Directive) :=
  match dstSlots with
  | [dstSlot] =>
    match code, args with
    | .copy t, (a, ()) =>
      emitUnOp t a [] dstSlot slotOf
    | .add t, (a, b, ()) =>
      match t with
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b
            ([.instr ⟨.ADD .t0 .t0 .t1⟩] ++ emitMaskWidth .t0 n) dstSlot slotOf
        else none
      | _ => none
    | .sub t, (a, b, ()) =>
      match t with
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b
            ([.instr ⟨.SUB .t0 .t0 .t1⟩] ++ emitMaskWidth .t0 n) dstSlot slotOf
        else none
      | _ => none
    | .mul t, (a, b, ()) =>
      match t with
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b
            ([.instr ⟨.MUL .t0 .t0 .t1⟩] ++ emitMaskWidth .t0 n) dstSlot slotOf
        else none
      | _ => none
    | .neg t, (a, ()) =>
      match t with
      | .bits n =>
        if isRv32IntWidth n then
          emitUnOp (.bits n) a ([.instr ⟨.SUB .t0 .x0 .t0⟩] ++ emitMaskWidth .t0 n) dstSlot slotOf
        else none
      | _ => none
    | .and t, (a, b, ()) =>
      match t with
      | .bool => emitBinOp .bool a b [.instr ⟨.AND .t0 .t0 .t1⟩] dstSlot slotOf
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b [.instr ⟨.AND .t0 .t0 .t1⟩] dstSlot slotOf
        else none
      | _ => none
    | .or t, (a, b, ()) =>
      match t with
      | .bool => emitBinOp .bool a b [.instr ⟨.OR .t0 .t0 .t1⟩] dstSlot slotOf
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b [.instr ⟨.OR .t0 .t0 .t1⟩] dstSlot slotOf
        else none
      | _ => none
    | .xor t, (a, b, ()) =>
      match t with
      | .bool => emitBinOp .bool a b [.instr ⟨.XOR .t0 .t0 .t1⟩] dstSlot slotOf
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b [.instr ⟨.XOR .t0 .t0 .t1⟩] dstSlot slotOf
        else none
      | _ => none
    | .not t, (a, ()) =>
      match t with
      | .bool => emitUnOp .bool a [.instr ⟨.XORI .t0 .t0 (.int64 1)⟩] dstSlot slotOf
      | .bits n =>
        if isRv32IntWidth n then
          emitUnOp (.bits n) a
            ([.instr ⟨.XORI .t0 .t0 (.int64 (-1))⟩] ++ emitMaskWidth .t0 n) dstSlot slotOf
        else none
      | _ => none
    | .shl t, (a, b, ()) =>
      match t with
      | .bits n =>
        if n == 8 || n == 16 then
          emitBinOp (.bits n) a b
            (emitMaskShiftAmt n ++ [.instr ⟨.SLL .t0 .t0 .t1⟩] ++ emitMaskWidth .t0 n)
            dstSlot slotOf
        else if n == 32 then
          emitBinOp (.bits n) a b [.instr ⟨.SLL .t0 .t0 .t1⟩] dstSlot slotOf
        else none
      | _ => none
    | .lshr t, (a, b, ()) =>
      match t with
      | .bits n =>
        if n == 8 || n == 16 then
          emitBinOp (.bits n) a b (emitMaskShiftAmt n ++ [.instr ⟨.SRL .t0 .t0 .t1⟩]) dstSlot slotOf
        else if n == 32 then
          emitBinOp (.bits n) a b [.instr ⟨.SRL .t0 .t0 .t1⟩] dstSlot slotOf
        else none
      | _ => none
    | .ashr t, (a, b, ()) =>
      match t with
      | .bits n =>
        if n == 8 || n == 16 then
          emitBinOp (.bits n) a b
            (emitSextFrom .t0 n ++ emitMaskShiftAmt n ++ [.instr ⟨.SRA .t0 .t0 .t1⟩] ++
              emitMaskWidth .t0 n) dstSlot slotOf
        else if n == 32 then
          emitBinOp (.bits n) a b [.instr ⟨.SRA .t0 .t0 .t1⟩] dstSlot slotOf
        else none
      | _ => none
    | .udiv n, (a, b, ()) =>
      if isRv32IntWidth n then
        emitBinOp (.bits n) a b [.instr ⟨.DIVU .t0 .t0 .t1⟩] dstSlot slotOf
      else none
    | .urem n, (a, b, ()) =>
      if isRv32IntWidth n then
        emitBinOp (.bits n) a b [.instr ⟨.REMU .t0 .t0 .t1⟩] dstSlot slotOf
      else none
    | .sdiv n, (a, b, ()) =>
      if n == 8 || n == 16 then
        emitBinOp (.bits n) a b
          (emitSextFrom .t0 n ++ emitSextFrom .t1 n ++ [.instr ⟨.DIV .t0 .t0 .t1⟩] ++
            emitMaskWidth .t0 n) dstSlot slotOf
      else if n == 32 then
        emitBinOp (.bits n) a b [.instr ⟨.DIV .t0 .t0 .t1⟩] dstSlot slotOf
      else none
    | .srem n, (a, b, ()) =>
      if n == 8 || n == 16 then
        emitBinOp (.bits n) a b
          (emitSextFrom .t0 n ++ emitSextFrom .t1 n ++ [.instr ⟨.REM .t0 .t0 .t1⟩] ++
            emitMaskWidth .t0 n) dstSlot slotOf
      else if n == 32 then
        emitBinOp (.bits n) a b [.instr ⟨.REM .t0 .t0 .t1⟩] dstSlot slotOf
      else none
    | .cmp o t _ _, (a, b, ()) =>
      match t with
      | .bits n =>
        if isRv32IntWidth n then
          emitBinOp (.bits n) a b (emitCmp o n) dstSlot slotOf
        else none
      | _ => none
    | .select t, (c, a, b, ()) =>
      match emitLoadArg .t0 .bool c slotOf, emitLoadArg .t1 t a slotOf,
            emitLoadArg .t2 t b slotOf with
      | some c0, some c1, some c2 =>
        some (c0 ++ c1 ++ c2 ++
          [ .instr ⟨.SUB .t0 .x0 .t0⟩,
            .instr ⟨.XOR .t1 .t1 .t2⟩,
            .instr ⟨.AND .t1 .t1 .t0⟩,
            .instr ⟨.XOR .t0 .t2 .t1⟩ ] ++
          emitStoreSlot .t0 dstSlot)
      | _, _, _ => none
    | .ofBool n, (c, ()) =>
      if isRv32IntWidth n then
        emitUnOp .bool c [] dstSlot slotOf
      else none
    | .zext m n, (a, ()) =>
      if (m == 8 && (n == 16 || n == 32 || n == 64)) ||
         (m == 16 && (n == 32 || n == 64)) ||
         (m == 32 && n == 64) then
        emitUnOp (.bits m) a [] dstSlot slotOf
      else none
    | .sext m n, (a, ()) =>
      if (m == 8 && n == 16) || (m == 8 && n == 32) || (m == 16 && n == 32) then
        emitUnOp (.bits m) a (emitSextFrom .t0 m ++ emitMaskWidth .t0 n) dstSlot slotOf
      else none
    | .trunc m n, (a, ()) =>
      if (m == 64 && (n == 32 || n == 16 || n == 8)) ||
         (m == 32 && (n == 16 || n == 8)) ||
         (m == 16 && n == 8) then
        emitUnOp (.bits m) a (emitMaskWidth .t0 n) dstSlot slotOf
      else none
    | _, _ => none
  | _ => none

/-! ## 4. Heap Loads (Byte-Safe) and Heap Stores (`SW`-Only) -/

/-- Lower a heap load of type `t ∈ {.bool, i8, i16, i32}` from pointer `addrArg` into `dstSlot`.
Always uses byte-safe `LBU` sequences (1× for `.bool`/`i8`, 2× for `i16`, 4× for `i32`), so
every memory read is 1-byte aligned and never traps on unaligned addresses on Bao1x. -/
def emitLoadHeap (t : Ty) (addrArg : Arg K i64) (dstSlot : Nat) (slotOf : Nat → Nat) :
    Option (List Directive) :=
  match t with
  | .bool =>
    (emitLoadArg .t0 i64 addrArg slotOf).map fun cAddr =>
      cAddr ++
      [.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] ++
      emitStoreSlot .t0 dstSlot
  | .bits n =>
    if n == 8 then
      (emitLoadArg .t0 i64 addrArg slotOf).map fun cAddr =>
        cAddr ++
        [.instr ⟨.LBU .t0 { base := .t0, offset := .int64 0 }⟩] ++
        emitStoreSlot .t0 dstSlot
    else if n == 16 then
      (emitLoadArg .t0 i64 addrArg slotOf).map fun cAddr =>
        cAddr ++
        [ .instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩,
          .instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩,
          .instr ⟨.SLLI .t2 .t2 8⟩,
          .instr ⟨.OR .t0 .t1 .t2⟩ ] ++
        emitStoreSlot .t0 dstSlot
    else if n == 32 then
      (emitLoadArg .t0 i64 addrArg slotOf).map fun cAddr =>
        cAddr ++
        [ .instr ⟨.LBU .t1 { base := .t0, offset := .int64 0 }⟩,
          .instr ⟨.LBU .t2 { base := .t0, offset := .int64 1 }⟩,
          .instr ⟨.SLLI .t2 .t2 8⟩,
          .instr ⟨.OR .t1 .t1 .t2⟩,
          .instr ⟨.LBU .t2 { base := .t0, offset := .int64 2 }⟩,
          .instr ⟨.SLLI .t2 .t2 16⟩,
          .instr ⟨.OR .t1 .t1 .t2⟩,
          .instr ⟨.LBU .t2 { base := .t0, offset := .int64 3 }⟩,
          .instr ⟨.SLLI .t2 .t2 24⟩,
          .instr ⟨.OR .t0 .t1 .t2⟩ ] ++
        emitStoreSlot .t0 dstSlot
    else none
  | _ => none

/-- Lower a heap store of type `t` from `valArg` to pointer `addrArg`.
Intentionally restricts heap stores to full-word `i32` (`SW`), excluding `SB` and `SH`
so every emitted store is 100% compatible with Bao1x's word-level `SyncRamStep` RDW. -/
def emitStoreHeap : (t : Ty) → Arg K t → Arg K i64 → (Nat → Nat) → Option (List Directive)
  | .bits n, valArg, addrArg, slotOf =>
    if h : n = 32 then
      match emitLoadArg .t0 i64 addrArg slotOf, emitLoadArg .t1 (.bits 32) (h ▸ valArg) slotOf with
      | some cAddr, some cVal =>
        some (cAddr ++ cVal ++ [.instr ⟨.SW .t1 { base := .t0, offset := .int64 0 }⟩])
      | _, _ => none
    else none
  | _, _, _, _ => none

/-! ## 5. Parallel Slot-to-Slot Moves (Cycle-Free & Swap-Safe) -/

/-- Phase 1 of `emitParallelMoves`: copy each source slot `src` into `tmpSlot + i`. -/
def emitCopyToTmp : List (Nat × Nat) → Nat → List Directive
  | [], _ => []
  | (src, _) :: rest, tmpSlot =>
    emitLoadSlot .t0 src ++ emitStoreSlot .t0 tmpSlot ++ emitCopyToTmp rest (tmpSlot + 1)

/-- Phase 2 of `emitParallelMoves`: copy each `tmpSlot + i` into destination slot `dst`. -/
def emitCopyFromTmp : List (Nat × Nat) → Nat → List Directive
  | [], _ => []
  | (_, dst) :: rest, tmpSlot =>
    emitLoadSlot .t0 tmpSlot ++ emitStoreSlot .t0 dst ++ emitCopyFromTmp rest (tmpSlot + 1)

/-- Two-phase parallel move of `(src, dst)` stack-slot pairs via scratch slots
`[tmpBaseSlot, tmpBaseSlot + moves.length)`. Trivially cycle-free and swap-safe. -/
def emitParallelMoves (moves : List (Nat × Nat)) (tmpBaseSlot : Nat) : List Directive :=
  emitCopyToTmp moves tmpBaseSlot ++ emitCopyFromTmp moves tmpBaseSlot

end LeanQbe.T.Rv32
