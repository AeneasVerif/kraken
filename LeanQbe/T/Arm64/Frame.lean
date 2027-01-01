module

public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.CleanCode

/-!
# AAPCS64 Arm64 Frame ISA

Defines `armFrame : FrameIsa Reg Directive` implementing AAPCS64 stack frames, slot access,
ABI register canonicalization (`UBFM` / `MOV Wd, Ws`, zero-extending low bits to 64 bits with no
flag clobber), calls (`bl`), tail jumps (`b`), and returns (`ret`).

Frames in `[4096, 16777216)` use `SUB`/`ADD sp, sp, #hi, LSL #12` (optionally followed by `#lo`),
frames `≥ 16777216` and slot offsets beyond the unsigned scaled 64-bit `LDR`/`STR` limit (`32768`)
fall back cleanly via `.X16` literal-pool loads (`ldr x16, =offset` followed by
`[sp, x16]` / `sub sp, sp, x16` / `add sp, sp, x16`), and `.SP` slot/ABI operations route through
scratch `.X16`/`.X17`.

Function entry/exit (`armEnterFn`/`armLeaveFn`) pairs odd callee-saved registers with `x30` and
folds stack adjustment into pre-indexed `STP [sp, #-sz]!` / post-indexed `LDP [sp], #sz` whenever
`sz ≤ 504` and either `nslots = 0` or (`nslots = 1` and `saved.length` is even).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Kraken.AArch64

/-- AAPCS64 16-byte aligned frame size for `ns` 64-bit stack slots plus saved link register `x30`. -/
def armFrameSize (ns : Nat) : Nat :=
  (8 * ns + 8 + 15) / 16 * 16

/-- Boolean check whether `n` fits in an unshifted 12-bit unsigned `ADD`/`SUB` immediate (`< 4096`). -/
abbrev armFitsImm12 (n : Nat) : Bool := Nat.blt n 4096

/-- Boolean check whether `n` fits in `LSL #12` + unshifted `ADD`/`SUB` immediate (`< 2^24`). -/
abbrev armFitsImm24 (n : Nat) : Bool := Nat.blt n 16777216

/-- Boolean check whether byte offset `o` fits in scaled unsigned 64-bit `LDR`/`STR` (`< 32768`). -/
abbrev armFitsMemOff (o : Nat) : Bool := Nat.blt o 32768

/-- Boolean check whether byte offset `o` fits in signed scaled 64-bit `LDP`/`STP` (`≤ 504`). -/
abbrev armFitsPairOff (o : Nat) : Bool := Nat.blt o 505

/-- Pre-indexed memory operand `[sp, #-n]!`. -/
abbrev atSpPre (n : Nat) : AddrExpr :=
  { base := .low .SP .W64, off := .imm { imm := .int64 (-Int64.ofNat n), index := some .Pre } }

/-- Post-indexed memory operand `[sp], #n`. -/
abbrev atSpPost (n : Nat) : AddrExpr :=
  { base := .low .SP .W64, off := .imm { imm := .int64 (Int64.ofNat n), index := some .Post } }

/-- 64-bit unsigned-extended arithmetic operand `x_r, uxtx #0`. -/
abbrev armUxtx (r : XReg) : ExtRegExpr :=
  { reg := ⟨.W64, zr r .W64⟩, ext := { type := .UXTX, amount := .E0 } }

/-- 64-bit unsigned-extended memory index operand `x_r, uxtx #0`. -/
abbrev armMemUxtx (r : XReg) : MemExtRegExpr :=
  { reg := ⟨.W64, zr r .W64⟩, ext := { type := .UXTX, amount := .E0 } }

/-- Memory operand `[sp, x_r]`. -/
abbrev armAtSpIdx (r : XReg) : AddrExpr :=
  { base := .low .SP .W64, off := .reg (armMemUxtx r) }

/-- AArch64 instruction constructor. -/
abbrev armInsI {w : RegWidth} (op : Operation w) : Instr :=
  { operation_size := w, operation := op }

/-- Load unsigned 64-bit constant `c` into `x_d` via literal pool (`Instr`). -/
abbrev armLdrPoolBvI (d : XReg) (c : BitVec 64) : Instr :=
  armInsI (w := .W64) (.LDR (zr d .W64) (.lit (.pool { expr := .int64 (Int64.ofBitVec c) })))

/-- Load unsigned 64-bit constant `n` into `x_d` via literal pool (`Instr`). -/
abbrev armLdrPoolI (d : XReg) (n : Nat) : Instr :=
  armLdrPoolBvI d (BitVec.ofNat 64 n)

/-- Load unsigned 64-bit constant `n` into `x_d` via literal pool (`ldr xd, =n`). -/
abbrev armLdrPool (d : XReg) (n : Nat) : Directive :=
  armLdrPoolBv d (BitVec.ofNat 64 n)

/-- Copy 64-bit GP or stack register `s` into `x_d` (`Instr`). -/
abbrev armMovToXI (d : XReg) (s : Reg) : Instr :=
  armInsI (w := .W64) (.ADD_e (.low (.reg d) .W64) (.low s .W64) imm0)

/-- Copy 64-bit GP register `s` into `sp` (`Instr`). -/
abbrev armMovToSpI (s : XReg) : Instr :=
  armInsI (w := .W64) (.ADD_e (.low .SP .W64) (.low (.reg s) .W64) imm0)

/-- Pre-indexed 64-bit pair store `stp r1, r2, [sp, #-n]!`. -/
abbrev armStpPreSpI (r1 r2 : XRegOrXzr) (n : Nat) : Instr :=
  armInsI (.STP (.low r1 .W64) (.low r2 .W64) (atSpPre n))

/-- Post-indexed 64-bit pair load `ldp rd1, rd2, [sp], #n`. -/
abbrev armLdpPostSpI (rd1 rd2 : XReg) (n : Nat) : Instr :=
  armInsI (.LDP (zr rd1 .W64) (zr rd2 .W64) (atSpPost n))

/-- Internal instruction stream for `armSubSp`. -/
def armSubSpIns (n : Nat) : List Instr :=
  if armFitsImm12 n then
    [armInsI (.SUB_e (.low .SP .W64) (.low .SP .W64)
      (.imm { imm := .int64 (Int64.ofNat n), shift := .S0 }))]
  else if armFitsImm24 n then
    let hi := armInsI (.SUB_e (.low .SP .W64) (.low .SP .W64)
      (.imm { imm := .int64 (Int64.ofNat (n / 4096)), shift := .S12 }))
    if n % 4096 == 0 then [hi]
    else [hi, armInsI (.SUB_e (.low .SP .W64) (.low .SP .W64)
      (.imm { imm := .int64 (Int64.ofNat (n % 4096)), shift := .S0 }))]
  else
    [armLdrPoolI .X16 n, armInsI (.SUB_e (.low .SP .W64) (.low .SP .W64) (.ext (armUxtx .X16)))]

/-- Allocate `n` bytes on `sp` (`sub sp, sp, #n`, `lsl #12`, or literal-pool `x16` fallback). -/
def armSubSp (n : Nat) : List Directive :=
  emitClean (armSubSpIns n)

/-- Internal instruction stream for `armAddSp`. -/
def armAddSpIns (n : Nat) : List Instr :=
  if armFitsImm12 n then
    [armInsI (.ADD_e (.low .SP .W64) (.low .SP .W64)
      (.imm { imm := .int64 (Int64.ofNat n), shift := .S0 }))]
  else if armFitsImm24 n then
    let hi := armInsI (.ADD_e (.low .SP .W64) (.low .SP .W64)
      (.imm { imm := .int64 (Int64.ofNat (n / 4096)), shift := .S12 }))
    if n % 4096 == 0 then [hi]
    else [hi, armInsI (.ADD_e (.low .SP .W64) (.low .SP .W64)
      (.imm { imm := .int64 (Int64.ofNat (n % 4096)), shift := .S0 }))]
  else
    [armLdrPoolI .X16 n, armInsI (.ADD_e (.low .SP .W64) (.low .SP .W64) (.ext (armUxtx .X16)))]

/-- Deallocate `n` bytes on `sp` (`add sp, sp, #n`, `lsl #12`, or literal-pool `x16` fallback). -/
def armAddSp (n : Nat) : List Directive :=
  emitClean (armAddSpIns n)

/-- Internal instruction stream for `armStSpXReg`. -/
def armStSpXRegIns (r : XReg) (o : Nat) : List Instr :=
  if armFitsMemOff o then [armInsI (.STR (zr r .W64) (atOff .SP o))]
  else [armLdrPoolI .X16 o, armInsI (.STR (zr r .W64) (armAtSpIdx .X16))]

/-- Store 64-bit GP register `r` to `[sp, #o]` (with `x16` fallback for `o ≥ 32768`). -/
def armStSpXReg (r : XReg) (o : Nat) : List Directive :=
  emitClean (armStSpXRegIns r o)

/-- Internal instruction stream for `armLdSpXReg`. -/
def armLdSpXRegIns (rd : XReg) (o : Nat) : List Instr :=
  if armFitsMemOff o then [armInsI (.LDR (zr rd .W64) (.addr (atOff .SP o)))]
  else [armLdrPoolI .X16 o, armInsI (.LDR (zr rd .W64) (.addr (armAtSpIdx .X16)))]

/-- Load 64-bit GP register `rd` from `[sp, #o]` (with `x16` fallback for `o ≥ 32768`). -/
def armLdSpXReg (rd : XReg) (o : Nat) : List Directive :=
  emitClean (armLdSpXRegIns rd o)

/-- Internal instruction stream for `armPrologue`. -/
def armPrologueIns (ns : Nat) : List Instr :=
  if ns == 0 then [armStpPreSpI (.reg .X30) .XZR 16]
  else armSubSpIns (armFrameSize ns) ++ armStSpXRegIns .X30 (8 * ns)

/-- AAPCS64 prologue: decrement `sp` by `armFrameSize ns` and save `x30` at `[sp, #(8 * ns)]`. -/
def armPrologue (ns : Nat) : List Directive × FlagMask :=
  (emitClean (armPrologueIns ns), maskNone)

/-- Internal instruction stream for `armEpilogue`. -/
def armEpilogueIns (ns : Nat) : List Instr :=
  if ns == 0 then [armLdpPostSpI .X30 .X16 16]
  else armLdSpXRegIns .X30 (8 * ns) ++ armAddSpIns (armFrameSize ns)

/-- AAPCS64 epilogue: reload `x30` from `[sp, #(8 * ns)]` and increment `sp` by `armFrameSize ns`. -/
def armEpilogue (ns : Nat) : List Directive × FlagMask :=
  (emitClean (armEpilogueIns ns), maskNone)

/-- Internal instruction stream for `armSlotSt`. -/
def armSlotStIns (i : Nat) (r : Reg) : List Instr :=
  match r with
  | .reg x => armStSpXRegIns x (8 * i)
  | .SP => [armMovToXI .X17 .SP] ++ armStSpXRegIns .X17 (8 * i)

/-- Store 64-bit GP or stack register `r` to stack slot `i`. -/
def armSlotSt (i : Nat) (r : Reg) : List Directive :=
  emitClean (armSlotStIns i r)

/-- Internal instruction stream for `armSlotLd`. -/
def armSlotLdIns (rd : Reg) (i : Nat) : List Instr :=
  match rd with
  | .reg x => armLdSpXRegIns x (8 * i)
  | .SP => armLdSpXRegIns .X17 (8 * i) ++ [armMovToSpI .X17]

/-- Load 64-bit GP or stack register `rd` from stack slot `i`. -/
def armSlotLd (rd : Reg) (i : Nat) : List Directive :=
  emitClean (armSlotLdIns rd i)

/-- Internal instruction stream for `armSpOff` (`rd := sp + off`). -/
def armSpOffIns (rd : Reg) (off : Nat) : List Instr :=
  match rd with
  | .reg xd =>
    if armFitsImm12 off then
      [armInsI (.ADD_e (.low (.reg xd) .W64) (.low .SP .W64)
        (.imm { imm := .int64 (Int64.ofNat off), shift := .S0 }))]
    else
      [armLdrPoolI .X16 off,
       armInsI (.ADD_e (.low (.reg xd) .W64) (.low .SP .W64) (.ext (armUxtx .X16)))]
  | .SP => []

/-- Materialize `sp + off` into 64-bit register `rd` (`maskNone` flags). -/
def armSpOff (rd : Reg) (off : Nat) : List Directive :=
  emitClean (armSpOffIns rd off)

/-- Internal instruction stream for `armStpSpXReg`. -/
def armStpSpXRegIns (r1 r2 : XReg) (o : Nat) : List Instr :=
  if armFitsPairOff o then [armInsI (.STP (zr r1 .W64) (zr r2 .W64) (atOff .SP o))]
  else armStSpXRegIns r1 o ++ armStSpXRegIns r2 (o + 8)

/-- Internal instruction stream for `armLdpSpXReg`. -/
def armLdpSpXRegIns (rd1 rd2 : XReg) (o : Nat) : List Instr :=
  if armFitsPairOff o then [armInsI (.LDP (zr rd1 .W64) (zr rd2 .W64) (atOff .SP o))]
  else armLdSpXRegIns rd1 o ++ armLdSpXRegIns rd2 (o + 8)

/-- Internal instruction stream for `armSaveRegs`. -/
def armSaveRegsIns : Nat → List Reg → List Instr
  | _, [] => []
  | i, [r] => armSlotStIns i r
  | i, .reg r1 :: .reg r2 :: rs =>
    armStpSpXRegIns r1 r2 (8 * i) ++ armSaveRegsIns (i + 2) rs
  | i, r :: rs => armSlotStIns i r ++ armSaveRegsIns (i + 1) rs

/-- Save callee-saved registers `[base .. base + rs.length)` pairing adjacent GP registers into
`stp x1, x2, [sp, #off]` when `off ≤ 504` (falling back to `str` otherwise). -/
def armSaveRegs (base : Nat) (rs : List Reg) : List Directive :=
  emitClean (armSaveRegsIns base rs)

/-- Internal instruction stream for `armRestoreRegs`. -/
def armRestoreRegsIns : Nat → List Reg → List Instr
  | _, [] => []
  | i, [r] => armSlotLdIns r i
  | i, .reg r1 :: .reg r2 :: rs =>
    armLdpSpXRegIns r1 r2 (8 * i) ++ armRestoreRegsIns (i + 2) rs
  | i, r :: rs => armSlotLdIns r i ++ armRestoreRegsIns (i + 1) rs

/-- Restore callee-saved registers `[base .. base + rs.length)` pairing adjacent GP registers into
`ldp x1, x2, [sp, #off]` when `off ≤ 504` (falling back to `ldr` otherwise). -/
def armRestoreRegs (base : Nat) (rs : List Reg) : List Directive :=
  emitClean (armRestoreRegsIns base rs)

/-- Internal instruction stream for fused AAPCS64 function entry (`E3`: prologue + callee saves).
Pairs odd callee-saved registers with `x30` and uses pre-indexed `stp ..., [sp, #-sz]!` when
`sz ≤ 504` and either `nslots = 0` or (`nslots = 1` and `saved.length` is even). -/
def armEnterFnIns (nslots : Nat) (saved : List Reg) : List Instr :=
  let sz := armFrameSize (nslots + saved.length)
  let regs := saved ++ [.reg .X30]
  if nslots == 0 && armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armStpPreSpI (.reg r1) .XZR sz]
    | .reg r1 :: .reg r2 :: rest => armStpPreSpI (.reg r1) (.reg r2) sz :: armSaveRegsIns 2 rest
    | _ => armSubSpIns sz ++ armSaveRegsIns nslots regs
  else if nslots == 1 && saved.length % 2 == 0 && armFitsPairOff sz then
    match regs with
    | .reg r1 :: rest => armStpPreSpI .XZR (.reg r1) sz :: armSaveRegsIns 2 rest
    | _ => armSubSpIns sz ++ armSaveRegsIns nslots regs
  else
    armSubSpIns sz ++ armSaveRegsIns nslots regs

/-- Fused AAPCS64 function entry setup (`E3`): allocates stack, saves callee-saved registers and
`x30` with pre-indexed `stp` / odd-`x30` pairing (`maskNone` flags). -/
def armEnterFn (nslots : Nat) (saved : List Reg) : List Directive × FlagMask :=
  (emitClean (armEnterFnIns nslots saved), maskNone)

/-- Internal instruction stream for fused AAPCS64 function exit
(`E3`: callee restores + epilogue). Mirrors `armEnterFnIns` with post-indexed `ldp ..., [sp], #sz`
and odd-`x30` pairing. -/
def armLeaveFnIns (nslots : Nat) (saved : List Reg) : List Instr :=
  let sz := armFrameSize (nslots + saved.length)
  let regs := saved ++ [.reg .X30]
  if nslots == 0 && armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armLdpPostSpI r1 .X16 sz]
    | .reg r1 :: .reg r2 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI r1 r2 sz]
    | _ => armRestoreRegsIns nslots regs ++ armAddSpIns sz
  else if nslots == 1 && saved.length % 2 == 0 && armFitsPairOff sz then
    match regs with
    | .reg r1 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI .X16 r1 sz]
    | _ => armRestoreRegsIns nslots regs ++ armAddSpIns sz
  else
    armRestoreRegsIns nslots regs ++ armAddSpIns sz

/-- Fused AAPCS64 function exit teardown (`E3`): restores callee-saved registers and `x30` with
post-indexed `ldp` / odd-`x30` pairing and deallocates stack (`maskNone` flags). -/
def armLeaveFn (nslots : Nat) (saved : List Reg) : List Directive × FlagMask :=
  (emitClean (armLeaveFnIns nslots saved), maskNone)

/-- Base 8-byte slot index of local spill slot `0` under CSR-bottom AAPCS64 layout (`saved ++ [x30]`
at `[sp, #0 .. #8*(savedLen + 1))`, local slots at `[sp, #8*(savedLen + 1)..]`). -/
abbrev armFusedSlotBase (savedLen : Nat) : Nat :=
  savedLen + 1

/-- Internal instruction stream for `armSlotStAt` (local slot `i` above `savedLen` CSRs + `x30`). -/
def armSlotStAtIns (savedLen i : Nat) (r : Reg) : List Instr :=
  armSlotStIns (armFusedSlotBase savedLen + i) r

/-- Store 64-bit register `r` to local stack slot `i` above `savedLen` saved CSRs + `x30`. -/
def armSlotStAt (savedLen i : Nat) (r : Reg) : List Directive :=
  emitClean (armSlotStAtIns savedLen i r)

/-- Internal instruction stream for `armSlotLdAt` (local slot `i` above `savedLen` CSRs + `x30`). -/
def armSlotLdAtIns (savedLen : Nat) (rd : Reg) (i : Nat) : List Instr :=
  armSlotLdIns rd (armFusedSlotBase savedLen + i)

/-- Load 64-bit register `rd` from local stack slot `i` above `savedLen` saved CSRs + `x30`. -/
def armSlotLdAt (savedLen : Nat) (rd : Reg) (i : Nat) : List Directive :=
  emitClean (armSlotLdAtIns savedLen rd i)

/-- Internal instruction stream for CSR-bottom AAPCS64 function entry (`PR-A10` Part B): places
`saved ++ [x30]` at `[sp, #0..)` and local `nslots` at `[sp, #8*(saved.length + 1)..)`, always
fusing `sub sp` into pre-indexed `stp ..., [sp, #-sz]!` for any `nslots` whenever `sz ≤ 504`. -/
def armEnterFnFusedIns (nslots : Nat) (saved : List Reg) : List Instr :=
  let sz := armFrameSize (nslots + saved.length)
  let regs := saved ++ [.reg .X30]
  if armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armStpPreSpI (.reg r1) .XZR sz]
    | .reg r1 :: .reg r2 :: rest => armStpPreSpI (.reg r1) (.reg r2) sz :: armSaveRegsIns 2 rest
    | _ => armSubSpIns sz ++ armSaveRegsIns 0 regs
  else
    armSubSpIns sz ++ armSaveRegsIns 0 regs

/-- CSR-bottom AAPCS64 fused function entry (`PR-A10` Part B, `maskNone` flags). -/
def armEnterFnFused (nslots : Nat) (saved : List Reg) : List Directive × FlagMask :=
  (emitClean (armEnterFnFusedIns nslots saved), maskNone)

/-- Internal instruction stream for CSR-bottom AAPCS64 function exit (`PR-A10` Part B): restores
`saved ++ [x30]` from `[sp, #0..)` and always fuses `add sp` into post-indexed `ldp ..., [sp], #sz`
for any `nslots` whenever `sz ≤ 504`. -/
def armLeaveFnFusedIns (nslots : Nat) (saved : List Reg) : List Instr :=
  let sz := armFrameSize (nslots + saved.length)
  let regs := saved ++ [.reg .X30]
  if armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armLdpPostSpI r1 .X16 sz]
    | .reg r1 :: .reg r2 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI r1 r2 sz]
    | _ => armRestoreRegsIns 0 regs ++ armAddSpIns sz
  else
    armRestoreRegsIns 0 regs ++ armAddSpIns sz

/-- CSR-bottom AAPCS64 fused function exit (`PR-A10` Part B, `maskNone` flags). -/
def armLeaveFnFused (nslots : Nat) (saved : List Reg) : List Directive × FlagMask :=
  (emitClean (armLeaveFnFusedIns nslots saved), maskNone)

/-- Internal instruction stream for `armCanonAbiXReg`. -/
def armCanonAbiXRegIns (t : Ty) (x : XReg) : List Instr :=
  match t with
  | .bool => [armInsI (.UBFM (zr x .W64) (zr x .W64) 0 7)]
  | .bits n =>
    if n == 8 then [armInsI (.UBFM (zr x .W64) (zr x .W64) 0 7)]
    else if n == 16 then [armInsI (.UBFM (zr x .W64) (zr x .W64) 0 15)]
    else if n == 32 then [armInsI (.ORR_s (zr x .W32) (xzr .W32) (sh x))]
    else []
  | _ => []

/-- ABI zero-extension canonicalization on a GP `XReg`. -/
def armCanonAbiXReg (t : Ty) (x : XReg) : List Directive :=
  emitClean (armCanonAbiXRegIns t x)

/-- Internal instruction stream for `armCanonAbi`. -/
def armCanonAbiIns (t : Ty) (r : Reg) : List Instr :=
  match r with
  | .reg x => armCanonAbiXRegIns t x
  | .SP =>
    match t with
    | .bool => [armMovToXI .X16 .SP] ++ armCanonAbiXRegIns t .X16 ++ [armMovToSpI .X16]
    | .bits n =>
      if n == 8 || n == 16 || n == 32 then
        [armMovToXI .X16 .SP] ++ armCanonAbiXRegIns t .X16 ++ [armMovToSpI .X16]
      else []
    | _ => []

/-- Unified ABI zero-extension canonicalization for integer/bool types (`maskNone` flags). -/
def armCanonAbi (t : Ty) (r : Reg) : List Directive × FlagMask :=
  (emitClean (armCanonAbiIns t r), maskNone)

/-- Direct function call `bl sym`. -/
abbrev armCallI (sym : Sym) : Instr := armInsI (.BL (.label sym))

/-- Direct function call `bl sym`. -/
def armCallD (sym : Sym) : Directive := .instr (armCallI sym)

/-- Direct tail jump `b sym`. -/
abbrev armJmpI (sym : Sym) : Instr := armInsI (.B (.label sym))

/-- Direct tail jump `b sym`. -/
def armJmpD (sym : Sym) : Directive := .instr (armJmpI sym)

/-- Function return `ret` (branch to `x30`). -/
abbrev armRetI : Instr := armInsI (.RET (.low (.reg .X30) .W64))

/-- Function return `ret` (branch to `x30`). -/
def armRetD : Directive := .instr armRetI

/-- Materialize 64-bit address of `sym` into `rd` via `adrp` + `add :lo12:`. -/
def armSymAddrReg (sym : Sym) : Reg → List Directive
  | .reg x => armSymAddr x sym
  | .SP => []

/-- Indirect call `blr r` (no-op for unallocatable `.SP`). -/
def armCallRegIns : Reg → List Instr
  | .reg x => [armInsI (.BLR (.low (.reg x) .W64))]
  | .SP => []

/-- Indirect call `blr r`. -/
def armCallReg (r : Reg) : List Directive :=
  emitClean (armCallRegIns r)

/-- Indirect tail jump `br r` (no-op for unallocatable `.SP`). -/
def armJmpRegIns : Reg → List Instr
  | .reg x => [armInsI (.BR (.low (.reg x) .W64))]
  | .SP => []

/-- Indirect tail jump `br r`. -/
def armJmpReg (r : Reg) : List Directive :=
  emitClean (armJmpRegIns r)

/-- PC-relative symbol address `adr xd, sym` (`±1 MiB`). -/
abbrev armAdrI (d : XReg) (sym : Sym) : Instr :=
  armInsI (.ADR (zr d .W64) (.label sym))

/-- PC-relative symbol address `adr xd, sym` (`±1 MiB`). -/
def armAdr (d : XReg) (sym : Sym) : Directive :=
  .instr (armAdrI d sym)

/-- Indirect jump-table call sequence `[adr x16, tbl; add x16, x16, xr, lsl #2; blr x16]`
(no-op for unallocatable `.SP`). -/
def armCallTableIns (tblName : Sym) : Reg → List Instr
  | .reg x =>
    [ armAdrI .X16 tblName
    , armInsI (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
        { reg := zr x .W64, amount := 2, shift := .LSL })
    , armInsI (.BLR (zr .X16 .W64)) ]
  | .SP => []

/-- Indirect jump-table call sequence `adr x16, tbl; add x16, x16, r, lsl #2; blr x16`. -/
def armCallTable (tblName : Sym) (r : Reg) : List Directive :=
  emitClean (armCallTableIns tblName r)

/-- Large-code-model (`±4 GiB`) indirect jump-table call sequence
`[adrp x16, tbl; add x16, x16, :lo12:tbl; add x16, x16, xr, lsl #2; blr x16]`
(no-op for unallocatable `.SP`). -/
def armCallTableLargeIns (tblName : Sym) : Reg → List Instr
  | .reg x =>
    [ armInsI (.ADRP (zr .X16 .W64) (.label tblName))
    , armInsI (.ADD_e (.low (.reg .X16) .W64) (.low (.reg .X16) .W64)
        (.imm { imm := .lo12 (.label tblName), shift := .S0 }))
    , armInsI (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
        { reg := zr x .W64, amount := 2, shift := .LSL })
    , armInsI (.BLR (zr .X16 .W64)) ]
  | .SP => []

/-- Large-code-model (`±4 GiB`) indirect jump-table call sequence
`adrp x16, tbl; add x16, x16, :lo12:tbl; add x16, x16, r, lsl #2; blr x16`. -/
def armCallTableLarge (tblName : Sym) (r : Reg) : List Directive :=
  emitClean (armCallTableLargeIns tblName r)

/-- SFI bounds-clamped (`IC-4e`) large-code-model (`±4 GiB`) indirect jump-table call sequence
`[cmp xr, #bound; csel x17, xr, xzr, lo; adrp x16, tbl; add x16, x16, :lo12:tbl;
  add x16, x16, x17, lsl #2; blr x16]` (`1 ≤ bound < 4096`; branchless `FEAT_DIT`-safe;
uses only scratch `x16`, `x17` and flags; no-op for unallocatable `.SP`). -/
def armCallTableLargeSfiIns (tblName : Sym) (bound : Nat) : Reg → List Instr
  | .reg x =>
    [ armInsI (.SUBS_e (xzr .W64) (.low (.reg x) .W64)
        (.imm { imm := .int64 (Int64.ofNat bound), shift := .S0 }))
    , armInsI (.CSEL (zr .X17 .W64) (zr x .W64) (xzr .W64) .LO)
    , armInsI (.ADRP (zr .X16 .W64) (.label tblName))
    , armInsI (.ADD_e (.low (.reg .X16) .W64) (.low (.reg .X16) .W64)
        (.imm { imm := .lo12 (.label tblName), shift := .S0 }))
    , armInsI (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
        { reg := zr .X17 .W64, amount := 2, shift := .LSL })
    , armInsI (.BLR (zr .X16 .W64)) ]
  | .SP => []

/-- SFI bounds-clamped (`IC-4e`) large-code-model indirect jump-table call sequence. -/
def armCallTableLargeSfi (tblName : Sym) (bound : Nat) (r : Reg) : List Directive :=
  emitClean (armCallTableLargeSfiIns tblName bound r)

/-- Executable `.text` 4-byte trampoline table `.label tbl.name; b f₀; b f₁; …`. -/
def armEmitTable (tbl : CallTable) : List Directive :=
  .label tbl.name :: emitClean (tbl.targets.map armJmpI)

/-- AAPCS64 Arm64 `FrameIsa` instance (`allocatable`: `x0..x15`, `calleeSaved`: `x19..x29`,
`scratch`: `x16..x17`, `raRegs`: `[x30]`, `argRegs`/`retRegs`: `x0..x7`, `callIdxReg?`: `x9`). -/
@[reducible] def armFrame : FrameIsa Reg Directive where
  label := .label
  sp := .SP
  scratch := armScratch
  allocatable :=
    [.reg .X0, .reg .X1, .reg .X2, .reg .X3, .reg .X4, .reg .X5, .reg .X6, .reg .X7,
     .reg .X8, .reg .X9, .reg .X10, .reg .X11, .reg .X12, .reg .X13, .reg .X14, .reg .X15]
  calleeSaved :=
    [.reg .X19, .reg .X20, .reg .X21, .reg .X22, .reg .X23, .reg .X24,
     .reg .X25, .reg .X26, .reg .X27, .reg .X28, .reg .X29]
  raRegs := [.reg .X30]
  argRegs :=
    [.reg .X0, .reg .X1, .reg .X2, .reg .X3, .reg .X4, .reg .X5, .reg .X6, .reg .X7]
  retRegs :=
    [.reg .X0, .reg .X1, .reg .X2, .reg .X3, .reg .X4, .reg .X5, .reg .X6, .reg .X7]
  bitWidths := [8, 16, 32, 64]
  raBytes := 0
  frameSize := armFrameSize
  prologue := armPrologue
  epilogue := armEpilogue
  slotSt := armSlotSt
  slotLd := armSlotLd
  enterFn? := some armEnterFn
  leaveFn? := some armLeaveFn
  canonAbi := armCanonAbi
  call sym := emitClean [armCallI sym]
  exitJmp sym := emitClean [armJmpI sym]
  ret := emitClean [armRetI]
  leafZeroFrame := true
  callIdxReg? := some (.reg .X9)
  tableStride := 4
  callTable := armCallTable
  emitTable := armEmitTable
  roAddr? := some (fun rd sym => armSymAddrReg sym rd)
  spOff? := some armSpOff
  callIndReg? := some (.reg .X9)
  callInd? := some armCallReg
  fnAddr? := some (fun rd sym => armSymAddrReg sym rd)

/-- Large-code-model (`±4 GiB`) AAPCS64 Arm64 `FrameIsa` using `ADRP + ADD :lo12:` for
indirect jump-table dispatch (`armCallTableLarge`). -/
@[reducible] def armFrameLarge : FrameIsa Reg Directive :=
  { armFrame with callTable := armCallTableLarge }

/-- AAPCS64 Arm64 frame predicates (`Prop`-valued invariants, zero `*Lemmas*` imports). -/
@[reducible] def armFramePreds : FramePreds armMach where
  RetAddr sp _ := region sp 0
  raReg s ra := get s (.reg .X30) = ra.toBitVec
  spEntry sp := sp.toNat % 16 = 0
  spOk sp := sp.toNat % 16 = 0
  Saved sp ra ns :=
    cell64 (sp - BitVec.ofNat 64 (armFrameSize ns) + BitVec.ofNat 64 (8 * ns)) ra.toBitVec ⋆
      region (sp - BitVec.ofNat 64 (armFrameSize ns) + BitVec.ofNat 64 (8 * ns) + 8#64)
        (armFrameSize ns - 8 * ns - 8)
  CsFrame sp ra ns savedVals :=
    let tot := ns + savedVals.length
    let base := sp - BitVec.ofNat 64 (armFrameSize tot)
    cell64 (base + BitVec.ofNat 64 (8 * tot)) ra.toBitVec ⋆
      region (base + BitVec.ofNat 64 (8 * tot) + 8#64) (armFrameSize tot - 8 * tot - 8) ⋆
      array64 (base + BitVec.ofNat 64 (8 * ns)) savedVals

/-- CSR-bottom AAPCS64 saved-register + RA frame footprint (`PR-A10` Part B): `savedVals` live at
`[base, base + 8*savedVals.length)`, `ra` (`x30`) at `base + 8*savedVals.length`, local `ns` slots
(owned separately by the body) at `[base + 8*(savedVals.length + 1) .. base + 8*tot + 8)`, and
16-byte alignment padding at `[base + 8*tot + 8 .. sp)`. -/
@[reducible] def armCsFrameFused (sp : BitVec 64) (ra : Int64) (ns : Nat)
    (savedVals : List (BitVec 64)) : Mem 64 → Prop :=
  let tot := ns + savedVals.length
  let base := sp - BitVec.ofNat 64 (armFrameSize tot)
  array64 base savedVals ⋆
    cell64 (base + BitVec.ofNat 64 (8 * savedVals.length)) ra.toBitVec ⋆
    region (base + BitVec.ofNat 64 (8 * tot) + 8#64) (armFrameSize tot - 8 * tot - 8)

end LeanQbe.T.Arm64
