module

public import KrakenSDM.Generated.Code
public import Kraken.X64.Semantics

open Kraken.X64

/-!
# From a Kraken instruction to a spec form

`encode` gives, for a Kraken instruction in scope, one machine encoding of it: the bytes, the spec
form that decodes them, and the decoder outputs that form receives. This is the executable
counterpart of `Matches` in the statement file, and it is what the differential test uses to run
the same instruction on both sides.

It returns `none` for instructions that have no encoding, such as an index register `rsp` or a
high-byte register next to one that needs a REX prefix. Kraken's syntax admits these because an
assembler would reject them; the soundness theorem holds for them vacuously, and the
differential test counts them separately.

Constants (immediates, displacements, branch targets) may name labels, so their bytes depend on
where the program is placed. The encoder takes an evaluator `val : Val` giving each constant's
value, and writes values, never spellings; the statement passes Kraken's own evaluation at the
instruction's address (`ConstExpr.interp!`).

Structure: each instruction has a list of `Row`s, one per encoding, in the style of the SDM's
opcode tables: the spec form, the operand width, and where each operand goes (`Place`:
`ModRM.reg`, `ModRM.r/m`, `+r`, immediate). The opcode bytes, `/digit`, mandatory prefix and the
operand size the decoder reports come from the form's encoding string (`formRow`), not from the
row. Operands are encoded once, by `Place.apply`, for every instruction; a new instruction adds
rows, not code. `encodings i` is every encoding, and
`encode i choice` picks one, so that a test exercises them all.

Scope: the spike instructions, 64-bit address size, every memory operand with a ModRM encoding
(base register or none, with or without an index, or `rip`); and at a 32-bit address size (`67`,
`rows32`), `movs` and `stos` and the instructions with a `rows32` arm in `rows`, with a memory
operand naming a register (`AddrExpr.inScope32`).
-/

@[expose] public section

namespace KrakenSDM.Spec

def _root_.Kraken.X64.Reg64.num : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def _root_.Kraken.X64.Reg64.all : Array Reg64 :=
  #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def _root_.Kraken.X64.RegMm.all : Array RegMm :=
  #[.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14,
    .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27,
    .mm28, .mm29, .mm30, .mm31]

/-- A vector register's number: `mm0`..`mm31` are declared in order. -/
def _root_.Kraken.X64.RegMm.num (r : RegMm) : Nat := r.ctorIdx

/-- A register's number, whether it needs a REX prefix, and whether it forbids one. -/
def regNum {w} : Reg w → Nat × Bool × Bool
  | .low r .W8 => (r.num, 4 ≤ r.num ∧ r.num < 8, false)
  | .low r _ => (r.num, false, false)
  | .ah => (4, false, true) | .ch => (5, false, true) | .dh => (6, false, true)
  | .bh => (7, false, true)

def leBytes (n v : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v >>> (8 * i))

def fitsSigned (bits : Nat) (v : Int) : Bool := -(2 ^ (bits - 1) : Int) ≤ v ∧ v < 2 ^ (bits - 1)

/-- The value of each constant in an instruction. The statement passes Kraken's own evaluation,
`ConstExpr.interp!`, under which an unresolved label has the opaque value `unresolvedLabel`. -/
abbrev Val := ConstExpr → Int64

/-- A segment-override prefix. Only `CS` (`2E`), which no row emits: it padded the 10- and 11-byte
NOPs, which are directives since kraken#381 (in 64-bit mode the spec's decoder ignores it). -/
inductive SegPrefix
  | cs
  deriving DecidableEq, Repr

def SegPrefix.byte : SegPrefix → UInt8
  | .cs => 0x2E

/-- An `F2` or `F3` prefix: `repne`/`rep`, or part of an opcode as a mandatory prefix. -/
inductive RepPrefix
  | f2
  | f3
  deriving DecidableEq, Repr

def RepPrefix.byte : RepPrefix → UInt8
  | .f2 => 0xF2
  | .f3 => 0xF3

/-- The fields of a VEX prefix besides `REX`'s `R`, `X`, `B` and `W` (SDM Volume 2, section 2.3.5):
the opcode map `mmmmm` (1 for `0F`, 2 for `0F 38`, 3 for `0F 3A`), the vector length `L`, the
mandatory prefix `pp` (`ppOf`), and the register number `vvvv` (stored inverted; 0, giving `1111`,
when the form has no such operand). -/
structure VexFields where
  mmmmm : Nat
  L : Nat
  pp : Nat
  vvvv : Nat
  deriving DecidableEq, Repr

/-- The fields of an EVEX prefix besides `R`, `X`, `B`, `R'` and `W`, which come from `Fields.rexR`,
`rexX`, `rexB` and `rexW` (`Fields.evexBytes`; SDM Volume 2, section 2.7.1): the opcode map `mmm`
(1 for `0F`, 2 for `0F 38`, 3 for `0F 3A`), the vector length `L'L` (0, 1, 2 for 128, 256, 512
bits), the mandatory prefix `pp` (`ppOf`), and the register number `vvvv` with `V'` (0 to 31,
stored inverted; 0 when the form has no such operand). The encoder always emits `U = 1`, `z = 0`,
`b = 0` and `aaa = 0`: no masking, no broadcast, no rounding control. -/
structure EvexFields where
  mmm : Nat
  L : Nat
  pp : Nat
  vvvv : Nat
  deriving DecidableEq, Repr

/-- The parts of an encoding. -/
structure Fields where
  osz : Bool := false
  rexW : Bool := false
  rexR : Nat := 0
  rexX : Nat := 0
  rexB : Nat := 0
  needRex : Bool := false
  noRex : Bool := false
  opcode : List UInt8
  /-- `mod`, `reg` and `r/m`, each without its REX extension. -/
  modrm : Option (Nat × Nat × Nat) := none
  /-- SIB byte and displacement. -/
  tail : List UInt8 := []
  imm : List UInt8 := []
  /-- A second `66` prefix, with `osz`; no row sets it (it served the 11-byte NOP, kraken#381). -/
  osz2 : Bool := false
  /-- A segment-override prefix; no row sets it (it served the long NOPs, kraken#381). -/
  seg : Option SegPrefix := none
  /-- An address-size prefix `67`: an instruction at a 32-bit address size (`Row.withAsz`, `rows32`). -/
  asz : Bool := false
  /-- An `F2` or `F3` prefix: a form's mandatory prefix, or `rep` (`F3`) on a string instruction. -/
  rep : Option RepPrefix := none
  /-- A VEX prefix, which replaces the legacy prefixes, REX and the escape bytes (`Fields.vexBytes`). -/
  vex : Option VexFields := none
  /-- An EVEX prefix (with `vex = none`), which replaces the legacy prefixes, REX and the escape
  bytes (`Fields.evexBytes`). -/
  evex : Option EvexFields := none

/-- The legacy prefixes, in the order the GNU assembler emits them: `67`, the `66`s, the segment
override (as in its NOP sequences, `66 66 2E 0F 1F ...`), then `F2` or `F3` (`66 F3 A5` for
`rep movsw`, `67 66 F3 A5` for `addr32 rep movsw`, `66 F2 0F 38 F1` for `crc32w`), then REX. A segment
override and `67` never occur together, nor a segment override and `F2`/`F3`. -/
def Fields.pre (f : Fields) : List UInt8 :=
  (if f.asz then [0x67] else []) ++ (if f.osz2 then [0x66] else []) ++ (if f.osz then [0x66] else []) ++
    (f.seg.map SegPrefix.byte).toList ++ (f.rep.map RepPrefix.byte).toList

/-- Without `osz2`, `seg` and `asz`, the legacy prefixes are a `66` if `osz`. -/
@[simp] theorem Fields.pre_plain (osz : Bool) (rexW : Bool) (rexR rexX rexB : Nat) (needRex noRex : Bool)
    (opcode : List UInt8) (modrm : Option (Nat × Nat × Nat)) (tail imm : List UInt8) :
    ({ osz, rexW, rexR, rexX, rexB, needRex, noRex, opcode, modrm, tail, imm } : Fields).pre =
      if osz then [0x66] else [] := by
  cases osz <;> rfl

def Fields.rex? (f : Fields) : Option (Option UInt8) :=
  let used := f.rexW || f.rexR != 0 || f.rexX != 0 || f.rexB != 0 || f.needRex
  if used && f.noRex then none
  else some (if used then some (UInt8.ofNat (0x40 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB))
    else none)

/-- An encoded instruction: its bytes, the form that decodes them, and that form's inputs except
the address (`ipOffset` is where the bytes after the opcode and ModRM byte begin). -/
structure Enc where
  bytes : List UInt8
  form : FormName
  ipOffset : Nat
  fields : Fields
  operandSize : Int

/-- The VEX prefix of fields `f` with VEX fields `v`: the two-byte form `C5` where it can say
everything (`X` and `B` clear, `W` clear, map `0F`), as assemblers choose, else the three-byte form
`C4`. `R`, `X`, `B` and `vvvv` are stored inverted. -/
def Fields.vexBytes (f : Fields) (v : VexFields) : List UInt8 :=
  let last := 8 * (15 - v.vvvv) + 4 * v.L + v.pp
  if f.rexX = 0 ∧ f.rexB = 0 ∧ f.rexW = false ∧ v.mmmmm = 1 then
    [0xC5, UInt8.ofNat (128 * (1 - f.rexR) + last)]
  else
    [0xC4, UInt8.ofNat (128 * (1 - f.rexR) + 64 * (1 - f.rexX) + 32 * (1 - f.rexB) + v.mmmmm),
     UInt8.ofNat (128 * f.rexW.toNat + last)]

/-- The EVEX prefix of fields `f` with EVEX fields `v`: `62`, then `P0` (`R X B R' 0 mmm`), `P1`
(`W vvvv 1 pp`) and `P2` (`z L'L b V' aaa`). `R`, `X`, `B`, `R'`, `vvvv` and `V'` are stored
inverted. A register number `n` in `ModRM.reg` sets `rexR` to `n / 8`, whose low bit is `R` and high
bit `R'`; one in `ModRM.r/m` sets `rexB` to `n / 8`, whose low bit is `B` and high bit `X`; a memory
operand's index sets `X` through `rexX`. `P0[3]` is 0: without APX it must be (`Decode_EVEX_Prefix`
raises #UD otherwise), and with APX it is `B4`, the high bit of a base or index register, which
Kraken's registers never have. -/
def Fields.evexBytes (f : Fields) (v : EvexFields) : List UInt8 :=
  let x := f.rexX + f.rexB / 2
  [0x62, UInt8.ofNat (128 * (1 - f.rexR % 2) + 64 * (1 - x) + 32 * (1 - f.rexB % 2) + 16 * (1 - f.rexR / 2) + v.mmm),
   UInt8.ofNat (128 * f.rexW.toNat + 8 * (15 - v.vvvv % 16) + 4 + v.pp),
   UInt8.ofNat (32 * v.L + 8 * (1 - v.vvvv / 16))]

/-- The address-size prefix before a VEX or EVEX prefix: `67` if `asz`, as the GNU assembler emits
it (`67 C5 ...`, `67 62 ...`); the only legacy prefix those encodings take. -/
def Fields.aszBytes (f : Fields) : List UInt8 := if f.asz then [0x67] else []

@[simp] theorem Fields.aszBytes_of_asz (f : Fields) (h : f.asz = false) : f.aszBytes = [] := by
  simp [Fields.aszBytes, h]

/-- The prefix bytes: the legacy prefixes and the REX byte `rex`, or the EVEX prefix, or the VEX
prefix, each of the last two after a `67` if `asz` (`Fields.aszBytes`). -/
def Fields.prefix (f : Fields) (rex : Option UInt8) : List UInt8 :=
  match f.vex with
  | none => match f.evex with
    | none => f.pre ++ rex.toList
    | some x => f.aszBytes ++ f.evexBytes x
  | some v => f.aszBytes ++ f.vexBytes v

@[simp] theorem Fields.prefix_legacy (f : Fields) (rex : Option UInt8) (h : f.vex = none) (he : f.evex = none) :
    f.prefix rex = f.pre ++ rex.toList := by
  simp [Fields.prefix, h, he]

@[simp] theorem Fields.prefix_evex (f : Fields) (rex : Option UInt8) (x : EvexFields) (h : f.vex = none)
    (he : f.evex = some x) : f.prefix rex = f.aszBytes ++ f.evexBytes x := by
  simp [Fields.prefix, h, he]

@[simp] theorem Fields.prefix_vex (f : Fields) (rex : Option UInt8) (v : VexFields) (h : f.vex = some v) :
    f.prefix rex = f.aszBytes ++ f.vexBytes v := by
  simp [Fields.prefix, h]

def Fields.finish (f : Fields) (form : FormName) (operandSize : Int) : Option Enc := do
  let rex ← f.rex?
  let head := match f.vex with
    | none => (match f.evex with
      | none => f.pre ++ rex.toList
      | some x => f.aszBytes ++ f.evexBytes x) ++ f.opcode ++ (f.modrm.map fun (m, r, rm) => UInt8.ofNat (64 * m + 8 * r + rm)).toList
    | some v => f.aszBytes ++ f.vexBytes v ++ f.opcode ++ (f.modrm.map fun (m, r, rm) => UInt8.ofNat (64 * m + 8 * r + rm)).toList
  return { bytes := head ++ f.tail ++ f.imm, form, ipOffset := head.length, fields := f, operandSize }

def scaleBits : Width → Nat | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3

/-- The `mod` field and displacement bytes for base register number `nb` and displacement `d`:
the shortest that holds `d` (none if it is zero, except for `rbp`/`r13`, whose `mod = 0` slot means
something else), or with `wide` always 32 bits. -/
def dispFields (nb : Nat) (wide : Bool) (d : Int) : Nat × List UInt8 :=
  if wide = false ∧ d = 0 ∧ nb % 8 ≠ 5 then (0, [])
  else if wide = false ∧ fitsSigned 8 d then (1, leBytes 1 (d % 256).toNat)
  else (2, leBytes 4 (d % 2 ^ 32).toNat)

/-- A memory operand without a base register (an absolute address, or an index with no base):
`mod = 00`, `r/m = 100` and a SIB byte with base `101`, which at `mod = 00` means no base and a
32-bit displacement (SDM Vol. 2A, Table 2-3). The index field is `100` (none) or the index
register, with REX.X. The displacement is always 32 bits: there is no shorter form, and an EVEX
form's displacement is never compressed. -/
def noBaseFields (d : Int) : Option AddrIndex → Option (Nat × Nat × Nat × Nat × List UInt8)
  | none => some (0, 4, 0, 0, [UInt8.ofNat 0x25] ++ leBytes 4 (d % 2 ^ 32).toNat)
  | some ⟨i, sc⟩ =>
    if i == .rsp then none
    else some (0, 4, 0, i.num / 8, [UInt8.ofNat (64 * scaleBits sc + 8 * (i.num % 8) + 5)] ++ leBytes 4 (d % 2 ^ 32).toNat)

/-- A memory operand in `ModRM.r/m`: (mod, r/m, REX.B, REX.X, SIB and displacement bytes), with
the displacement's value from `val`. A `rip` base takes a 32-bit displacement relative to the end
of the instruction, which is what Kraken's `rip`-relative displacement already is; `rip` with an
index has no encoding. With no base, `noBaseFields`.

With a base register, `dispFields`. An assembler uses the 32-bit form (`wide`) whenever the
displacement names a label, since the value is only known to the linker. -/
def memFields (val : Val) (wide : Bool) (m : AddrExpr) : Option (Nat × Nat × Nat × Nat × List UInt8) := do
  let d := (val m.disp).toInt
  guard (fitsSigned 32 d)
  match m.base, m.idx with
  | some .rip, none => some (0, 5, 0, 0, leBytes 4 (d % 2 ^ 32).toNat)
  | some (.reg b), idx =>
    let nb := b.num
    let (mod, disp) := dispFields nb wide d
    match idx with
    | none =>
      if nb % 8 = 4 then some (mod, 4, nb / 8, 0, [UInt8.ofNat (0x20 + nb % 8)] ++ disp)
      else some (mod, nb % 8, nb / 8, 0, disp)
    | some ⟨i, sc⟩ =>
      guard (i != .rsp)
      let ni := i.num
      some (mod, 4, nb / 8, ni / 8, [UInt8.ofNat (64 * scaleBits sc + 8 * (ni % 8) + nb % 8)] ++ disp)
  | none, idx => noBaseFields d idx
  | _, _ => none

/-- `dispFields` with EVEX's compressed displacement (disp8*N, SDM Volume 2, section 2.7.5): an
8-bit displacement stands for itself times `n`, so it is used when `d` is a multiple of `n` and
`d / n` fits a signed byte, as assemblers do. -/
def dispFieldsN (nb : Nat) (wide : Bool) (n : Nat) (d : Int) : Nat × List UInt8 :=
  if wide = false ∧ d = 0 ∧ nb % 8 ≠ 5 then (0, [])
  else if wide = false ∧ d % n = 0 ∧ fitsSigned 8 (d / n) then (1, leBytes 1 ((d / n) % 256).toNat)
  else (2, leBytes 4 (d % 2 ^ 32).toNat)

/-- `memFields` with EVEX's compressed displacement of scale `n` (`dispFieldsN`); an operand
without a base has no compressed form (`noBaseFields`). -/
def memFieldsN (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) : Option (Nat × Nat × Nat × Nat × List UInt8) := do
  let d := (val m.disp).toInt
  guard (fitsSigned 32 d)
  match m.base, m.idx with
  | some .rip, none => some (0, 5, 0, 0, leBytes 4 (d % 2 ^ 32).toNat)
  | some (.reg b), idx =>
    let nb := b.num
    let (mod, disp) := dispFieldsN nb wide n d
    match idx with
    | none =>
      if nb % 8 = 4 then some (mod, 4, nb / 8, 0, [UInt8.ofNat (0x20 + nb % 8)] ++ disp)
      else some (mod, nb % 8, nb / 8, 0, disp)
    | some ⟨i, sc⟩ =>
      guard (i != .rsp)
      let ni := i.num
      some (mod, 4, nb / 8, ni / 8, [UInt8.ofNat (64 * scaleBits sc + 8 * (ni % 8) + nb % 8)] ++ disp)
  | none, idx => noBaseFields d idx
  | _, _ => none

def isMem {w} : RegOrMem w → Bool | .mem _ => true | .reg _ => false

/-- The operand's memory operand, if it is one. -/
def _root_.Kraken.X64.RegOrMem.mem? {w} : RegOrMem w → Option AddrExpr | .mem m => some m | .reg _ => none

/-- The vector operand's memory operand, if it is one. -/
def _root_.Kraken.X64.AvxRegOrMem.mem? {w} : AvxRegOrMem w → Option AddrExpr | .mem m => some m | .avx _ => none

/-- The operand's memory operand, if it is one. -/
def _root_.Kraken.X64.Operand.mem? {w} : Operand w → Option AddrExpr | .regOrMem rm => rm.mem? | .imm _ => none

/-- The branch target's memory operand, if it is one. -/
def _root_.Kraken.X64.RelRegOrMem.mem? : RelRegOrMem → Option AddrExpr | .mem m => some m | _ => none
/-- The memory operand of a two-operand instruction `op dst, src` (`add`, `cmp`, `test`, ...), the
one its rows put in `ModRM.r/m`; none with two memory operands, which have no rows. -/
def memOf? {w} : RegOrMem w → Operand w → Option AddrExpr
  | .mem m, .regOrMem (.reg _) | .mem m, .imm _ | .reg _, .regOrMem (.mem m) => some m
  | _, _ => none

/-- The memory operand of `movsx`/`movzx dst, src` (`movxRows`): the source's, when the destination
is a register; a memory destination has no rows. -/
def movxMem? {w w'} : RegOrMem w → RegOrMem w' → Option AddrExpr
  | .reg _, s => s.mem?
  | .mem _, _ => none

/-- The memory operand of `movbe dst, src` (`movbeRows`), if exactly one operand is one. -/
def movbeMem? {w} : RegOrMem w → RegOrMem w → Option AddrExpr
  | .reg _, .mem m | .mem m, .reg _ => some m
  | _, _ => none

/-- The memory operands in scope at a 32-bit address size (`67`): those naming a register, a base
register (with or without an index) or an index alone, as the assembler's `addr32` spellings
`(%eax)` and `(,%eax,4)` do. A `rip`-relative operand (`%eip`) and an absolute address are left
out: Kraken's parser never produces them at a 32-bit address size, nor does its printer print them
with `addr32`, so only an `Instr` built directly reaches them. -/
def _root_.Kraken.X64.AddrExpr.inScope32 (m : AddrExpr) : Bool :=
  match m.base, m.idx with
  | some (.reg _), _ | none, some _ => true
  | _, _ => false

/-- An instruction's memory operand (`m`, `none` if it has none) is in scope at a 32-bit address
size (`AddrExpr.inScope32`). An instruction without one has no `67` form: the prefix would change
nothing, and the assembler's `addr32` spelling needs a memory operand. -/
def memInScope32 (m : Option AddrExpr) : Bool := m.any AddrExpr.inScope32

/-- The memory operand of a two-operand SSE instruction `dst, src`, if exactly one of them is one:
the operand its rows at 64 bits put in `ModRM.r/m`. -/
def avxMem? {w} : AvxDst w → AvxRegOrMem w → Option AddrExpr
  | .mem m, .avx _ | .avx _, .mem m => some m
  | _, _ => none

/-- The memory operand of a three-operand vector instruction `dst, src1, src2` with registers as
`dst` and `src1`: `src2`, if it is one, the operand its rows at 64 bits put in `ModRM.r/m` (no row
takes memory elsewhere). -/
def avxMem3? {w} : AvxDst w → AvxRegOrMem w → AvxRegOrMem w → Option AddrExpr
  | .avx _, .avx _, .mem m => some m
  | _, _, _ => none

/-- The memory operand of a shift count: an xmm/m128 count's, if it is memory. -/
def _root_.Kraken.X64.AvxShiftCount.mem? : AvxShiftCount → Option AddrExpr
  | .regOrMem r => r.mem?
  | .imm8 _ => none

/-- The memory operand of `psll`/`psrl dst, count`: the count's, with a register destination (a
memory destination has no rows). -/
def psShiftMem? {w} (dst : AvxDst w) (c : AvxShiftCount) : Option AddrExpr :=
  match dst with
  | .avx _ => c.mem?
  | .mem _ => none

/-- The memory operand of `vpsll`/`vpsrl dst, src, count`, the one its rows put in `ModRM.r/m`:
by an immediate as `avxMem?` (a memory source); by a register or memory count, the count's, with
registers as `dst` and `src` (no row takes memory elsewhere). -/
def vshiftMem? {w} (dst : AvxDst w) (src : AvxRegOrMem w) : AvxShiftCount → Option AddrExpr
  | .imm8 _ => avxMem? dst src
  | .regOrMem c =>
    match dst, src with
    | .avx _, .avx _ => c.mem?
    | _, _ => none

/-- The memory operand of `vinserti64x4 dst, src1, src2`, as `avxMem3?` with a 256-bit `src2`. -/
def avxMemIns? {w} : AvxDst w → AvxRegOrMem w → AvxRegOrMem .W256 → Option AddrExpr
  | .avx _, .avx _, .mem m => some m
  | _, _, _ => none

/-- An immediate operand for an instruction of width `w`, if an assembler accepts it: its bytes in
the short (sign-extended 8-bit) encoding, if there is one, and in the full one. -/
def immFields (w : Width) (v : Int64) : Option (Option (List UInt8) × List UInt8) := do
  let x := v.toInt
  if w == .W64 then guard (fitsSigned 32 x) else guard (-(2 ^ (w.bits - 1) : Int) ≤ x ∧ x < 2 ^ w.bits)
  let t : BitVec w.bits := v.toBitVec.truncate _
  let short := if (t.truncate 8).signExtend w.bits == t then some (leBytes 1 t.toNat) else none
  let full := leBytes (min w.bytes 4) t.toNat
  return (if w == .W8 then some full else short, full)

/-- Where one operand goes in an encoding: the SDM's "Op/En" column, one operand at a time. -/
inductive Place
  /-- A register in `ModRM.reg` (and `REX.R`). -/
  | reg (n : Nat) (needRex noRex : Bool)
  /-- A register in `ModRM.r/m` (and `REX.B`), with `mod = 3`. -/
  | rmReg (n : Nat) (needRex noRex : Bool)
  /-- A memory operand in `ModRM.r/m`, with SIB byte and displacement as needed. -/
  | rmMem (m : AddrExpr)
  /-- A register in the low three bits of the opcode byte (and `REX.B`), the SDM's `+r`. -/
  | opReg (n : Nat) (needRex noRex : Bool)
  /-- An opcode extension in `ModRM.reg` (the SDM's `/digit`). -/
  | digit (n : Nat)
  /-- Immediate or relative-displacement bytes, after everything else. -/
  | imm (bytes : List UInt8)
  /-- A memory operand in `ModRM.r/m` given by its `mod` and `r/m` fields and its SIB and
  displacement bytes, for an operand the instruction never accesses. No row uses it since the
  multi-byte NOPs became directives (kraken#381). -/
  | rmBytes (mod rm : Nat) (tail : List UInt8)
  /-- A memory operand in `ModRM.r/m` of an EVEX form, whose 8-bit displacement is scaled by `n`
  (`memFieldsN`). -/
  | rmMemN (m : AddrExpr) (n : Nat)

/-- A general-purpose register, in `ModRM.reg`. -/
def Place.ofReg {w} (r : Reg w) : Place := let (n, need, no) := regNum r; .reg n need no

/-- A general-purpose register, in the opcode byte (`+r`). -/
def Place.ofOpReg {w} (r : Reg w) : Place := let (n, need, no) := regNum r; .opReg n need no

/-- A register or memory operand, in `ModRM.r/m`. -/
def Place.ofRm {w} : RegOrMem w → Place
  | .reg r => let (n, need, no) := regNum r; .rmReg n need no
  | .mem m => .rmMem m

/-- `op` with the low three bits of its last byte set to `n % 8`. -/
def setLow (op : List UInt8) (n : Nat) : List UInt8 :=
  op.dropLast ++ [UInt8.ofNat ((op.getLast?.getD 0).toNat / 8 * 8 + n % 8)]

/-- Add an operand to the fields. Fails if the operand cannot be encoded (`memFields`). -/
def Place.apply (val : Val) (wide : Bool) (f : Fields) : Place → Option Fields
  | .reg n need no =>
    let (mod, _, rm) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (mod, n % 8, rm), rexR := n / 8, needRex := f.needRex || need,
                  noRex := f.noRex || no }
  | .rmReg n need no =>
    let (_, r, _) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (3, r, n % 8), rexB := n / 8, needRex := f.needRex || need,
                  noRex := f.noRex || no }
  | .rmMem m => do
    let (mod, rm, b, x, tail) ← memFields val wide m
    let (_, r, _) := f.modrm.getD (0, 0, 0)
    return { f with modrm := some (mod, r, rm), rexB := b, rexX := x, tail }
  | .opReg n need no =>
    some { f with opcode := setLow f.opcode n, rexB := n / 8, needRex := f.needRex || need,
                  noRex := f.noRex || no }
  | .digit n =>
    let (mod, _, rm) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (mod, n, rm) }
  | .imm bytes => some { f with imm := bytes }
  | .rmBytes mod rm tail =>
    let (_, r, _) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (mod, r, rm), tail }
  | .rmMemN m n => do
    let (mod, rm, b, x, tail) ← memFieldsN val wide n m
    let (_, r, _) := f.modrm.getD (0, 0, 0)
    return { f with modrm := some (mod, r, rm), rexB := b, rexX := x, tail }

/-- One encoding of an instruction: prefixes and opcode, where each operand goes, the spec form
that decodes the result, and the operand size the decoder reports. -/
structure Row where
  base : Fields
  places : List Place
  form : FormName
  operandSize : Int

def Row.encode (val : Val) (wide : Bool) (r : Row) : Option Enc := do
  let f ← r.places.foldlM (Place.apply val wide) r.base
  f.finish r.form r.operandSize

/-- The escape bytes before the opcode byte in opcode map `m`: none for the one-byte map, `0F` for
the two-byte map, `0F 38` and `0F 3A` for the three-byte maps, and `none` for the VEX and EVEX maps,
which the prefix names instead (`vexMap`). -/
def escOf : Instruction_Map → Option (List UInt8)
  | .Map_Legacy_0 => some []
  | .Map_Legacy_1 => some [0x0F]
  | .Map_Legacy_2 => some [0x0F, 0x38]
  | .Map_Legacy_3 => some [0x0F, 0x3A]
  | _ => none

/-- The `mmmmm` field of a VEX prefix for VEX map `m`. -/
def vexMap : Instruction_Map → Nat
  | .Map_VEX_1 => 1
  | .Map_VEX_2 => 2
  | .Map_VEX_3 => 3
  | _ => 0

/-- A form's opcode bytes, from its encoding string: its map's escape bytes, then its opcode byte
(for a `+r` opcode, with the register bits clear). The `getD` is never taken: `FormName.valid`
(`Proofs/DecodeRun.lean`) checks that every translated form's map has escape bytes, and the
decoding theorem (`decodeForm_run`) fails for a form whose escape bytes the encoder left out. -/
def FormName.opcodeBytes (f : FormName) : List UInt8 :=
  (escOf f.encoding.map).getD [] ++ [UInt8.ofNat f.encoding.opcode]

/-- A form's `/digit`, from its encoding string, as a place: an opcode extension in `ModRM.reg`. -/
def FormName.digits (f : FormName) : List Place :=
  match f.encoding.modrm with
  | some (some n) => [.digit n]
  | _ => []

/-- The operand size `decodeForm` computes for a form from the prefixes' size `os`. -/
def FormEncoding.sizeFor (enc : FormEncoding) (os : Int) : Int :=
  enc.operandSize.getD (if enc.default64 && os == 32 then 64 else os)

/-- The row of form `form` with operands at `places`, with an operand-size prefix if `osz` and
`REX.W` if `rexW`. Everything else comes from the form's encoding string: the opcode bytes, the
`/digit`, a mandatory `66`, and the operand size the decoder reports. A mandatory `F2` or `F3` is
added by `Row.withRep`. -/
def formRow (form : FormName) (osz rexW : Bool) (places : List Place) : Row :=
  let osz := osz || form.encoding.mandatoryPrefix == some 0x66
  { base := { opcode := form.opcodeBytes, osz, rexW }, places := form.digits ++ places, form,
    operandSize := form.encoding.sizeFor (if rexW then 64 else if osz then 16 else 32) }

/-- The row of VEX form `form` with operands at `places` and register number `vvvv` in `VEX.vvvv` (0
for a form without that operand). Everything else comes from the form's encoding string: the map,
the opcode byte, the `/digit`, `pp` from the mandatory prefix, `L` and `W` (0 where the form ignores
them, as assemblers emit), and the operand size the decoder reports (`Operand_Size` counts `VEX.pp = 01`
as a `66` prefix). -/
def vexRow (form : FormName) (vvvv : Nat) (places : List Place) : Row :=
  let enc := form.encoding
  let v := enc.vex.getD { L := none, W := none, z := none }
  let W := v.W.getD false
  { base := { opcode := [UInt8.ofNat enc.opcode], rexW := W,
              vex := some { mmmmm := vexMap enc.map, L := v.L.getD 0, pp := ppOf enc.mandatoryPrefix, vvvv } },
    places := form.digits ++ places, form,
    operandSize := enc.sizeFor (if W then 64 else if ppOf enc.mandatoryPrefix = 1 then 16 else 32) }

/-- The `mmm` field of an EVEX prefix for EVEX map `m`. -/
def evexMmm : Instruction_Map → Nat
  | .Map_EVEX_1 => 1
  | .Map_EVEX_2 => 2
  | .Map_EVEX_3 => 3
  | _ => 0

/-- The row of EVEX form `form` with operands at `places` and register number `vvvv` (0 to 31) in
`EVEX.vvvv` and `EVEX.V'` (0 for a form without that operand). Everything else comes from the form's
encoding string, as for `vexRow`: the map, the opcode byte, the `/digit`, `pp`, `L'L`, `W` (0 where
the form ignores it), and the operand size the decoder reports. -/
def evexRow (form : FormName) (vvvv : Nat) (places : List Place) : Row :=
  let enc := form.encoding
  let v := enc.vex.getD { L := none, W := none, z := none }
  let W := v.W.getD false
  { base := { opcode := [UInt8.ofNat enc.opcode], rexW := W,
              evex := some { mmm := evexMmm enc.map, L := v.L.getD 0, pp := ppOf enc.mandatoryPrefix, vvvv } },
    places := form.digits ++ places, form,
    operandSize := enc.sizeFor (if W then 64 else if ppOf enc.mandatoryPrefix = 1 then 16 else 32) }

/-- A memory operand of EVEX form `form`, with the form's compressed displacement. -/
def Place.evexMem (form : FormName) (m : AddrExpr) : Place := .rmMemN m form.encoding.disp8n

/-- Row `r` with the prefix `rep`: the mandatory `F2` or `F3` of its form's encoding string
(`Row.Ok` requires that they agree). -/
def Row.withRep (r : Row) (rep : RepPrefix) : Row :=
  { r with base := { r.base with rep := some rep } }

/-- Row `r` with an address-size prefix `67` if `asz`. -/
def Row.withAsz (r : Row) (asz : Bool) : Row := { r with base := { r.base with asz } }

/-- The rows at a 32-bit address size of an instruction whose memory operand is `m`: its rows `rs`
at 64 bits, each with a `67` (as the GNU assembler emits it, before every other prefix, `Fields.pre`),
if `m` is in scope at 32 bits (`memInScope32`), else none. -/
def rows32 (m : Option AddrExpr) (rs : List Row) : List Row :=
  if memInScope32 m then rs.map (·.withAsz true) else []

/-- The row of form `form` at operand width `w`: operand-size prefix for 16 bits, `REX.W` for 64. -/
def row (w : Width) (form : FormName) (places : List Place) : Row :=
  formRow form (w == .W16) (w == .W64) places

/-- The row of form `form`, whose operand size defaults to 64 bits (`push`, `pop`, `call`, `jmp`,
`ret`), at operand width `w`: operand-size prefix for 16 bits, and no `REX.W`, which assemblers
omit. -/
def row64 (w : Width) (form : FormName) (places : List Place) : Row :=
  formRow form (w == .W16) false places

/-- The row of a form whose operand size the prefixes do not select (`setcc`, relative branches,
`cld`, `std`, `paddd`): no operand-size prefix and no `REX.W`. -/
def row0 (form : FormName) (places : List Place) : Row :=
  formRow form false false places

/-- The forms of a two-operand ALU operation (`add`, `sub`, `adc`, `sbb`, `and`, `or`, `xor`, `cmp`), in
the order of `aluRows`. -/
structure AluOp where
  rr8_00 : FormName
  rr8_02 : FormName
  rrv_01 : FormName
  rrv_03 : FormName
  mr8 : FormName
  mrv : FormName
  rm8 : FormName
  rmv : FormName
  ri8 : FormName
  mi8 : FormName
  rivb : FormName
  mivb : FormName
  rivz : FormName
  mivz : FormName
  al : FormName
  ax : FormName

def AluOp.add : AluOp :=
  ⟨.ADD_GPR8_GPR8_00, .ADD_GPR8_GPR8_02, .ADD_GPRv_GPRv_01, .ADD_GPRv_GPRv_03, .ADD_MEMb_GPR8,
    .ADD_MEMv_GPRv, .ADD_GPR8_MEMb, .ADD_GPRv_MEMv, .ADD_GPR8_IMMb_80r0, .ADD_MEMb_IMMb_80r0, .ADD_GPRv_IMMb,
    .ADD_MEMv_IMMb, .ADD_GPRv_IMMz, .ADD_MEMv_IMMz, .ADD_AL_IMMb, .ADD_OrAX_IMMz⟩

def AluOp.sub : AluOp :=
  ⟨.SUB_GPR8_GPR8_28, .SUB_GPR8_GPR8_2A, .SUB_GPRv_GPRv_29, .SUB_GPRv_GPRv_2B, .SUB_MEMb_GPR8,
    .SUB_MEMv_GPRv, .SUB_GPR8_MEMb, .SUB_GPRv_MEMv, .SUB_GPR8_IMMb_80r5, .SUB_MEMb_IMMb_80r5, .SUB_GPRv_IMMb,
    .SUB_MEMv_IMMb, .SUB_GPRv_IMMz, .SUB_MEMv_IMMz, .SUB_AL_IMMb, .SUB_OrAX_IMMz⟩

def AluOp.adc : AluOp :=
  ⟨.ADC_GPR8_GPR8_10, .ADC_GPR8_GPR8_12, .ADC_GPRv_GPRv_11, .ADC_GPRv_GPRv_13, .ADC_MEMb_GPR8,
    .ADC_MEMv_GPRv, .ADC_GPR8_MEMb, .ADC_GPRv_MEMv, .ADC_GPR8_IMMb_80r2, .ADC_MEMb_IMMb_80r2, .ADC_GPRv_IMMb,
    .ADC_MEMv_IMMb, .ADC_GPRv_IMMz, .ADC_MEMv_IMMz, .ADC_AL_IMMb, .ADC_OrAX_IMMz⟩

def AluOp.sbb : AluOp :=
  ⟨.SBB_GPR8_GPR8_18, .SBB_GPR8_GPR8_1A, .SBB_GPRv_GPRv_19, .SBB_GPRv_GPRv_1B, .SBB_MEMb_GPR8,
    .SBB_MEMv_GPRv, .SBB_GPR8_MEMb, .SBB_GPRv_MEMv, .SBB_GPR8_IMMb_80r3, .SBB_MEMb_IMMb_80r3, .SBB_GPRv_IMMb,
    .SBB_MEMv_IMMb, .SBB_GPRv_IMMz, .SBB_MEMv_IMMz, .SBB_AL_IMMb, .SBB_OrAX_IMMz⟩

def AluOp.and : AluOp :=
  ⟨.AND_GPR8_GPR8_20, .AND_GPR8_GPR8_22, .AND_GPRv_GPRv_21, .AND_GPRv_GPRv_23, .AND_MEMb_GPR8,
    .AND_MEMv_GPRv, .AND_GPR8_MEMb, .AND_GPRv_MEMv, .AND_GPR8_IMMb_80r4, .AND_MEMb_IMMb_80r4, .AND_GPRv_IMMb,
    .AND_MEMv_IMMb, .AND_GPRv_IMMz, .AND_MEMv_IMMz, .AND_AL_IMMb, .AND_OrAX_IMMz⟩

def AluOp.or : AluOp :=
  ⟨.OR_GPR8_GPR8_08, .OR_GPR8_GPR8_0A, .OR_GPRv_GPRv_09, .OR_GPRv_GPRv_0B, .OR_MEMb_GPR8,
    .OR_MEMv_GPRv, .OR_GPR8_MEMb, .OR_GPRv_MEMv, .OR_GPR8_IMMb_80r1, .OR_MEMb_IMMb_80r1, .OR_GPRv_IMMb,
    .OR_MEMv_IMMb, .OR_GPRv_IMMz, .OR_MEMv_IMMz, .OR_AL_IMMb, .OR_OrAX_IMMz⟩

def AluOp.xor : AluOp :=
  ⟨.XOR_GPR8_GPR8_30, .XOR_GPR8_GPR8_32, .XOR_GPRv_GPRv_31, .XOR_GPRv_GPRv_33, .XOR_MEMb_GPR8,
    .XOR_MEMv_GPRv, .XOR_GPR8_MEMb, .XOR_GPRv_MEMv, .XOR_GPR8_IMMb_80r6, .XOR_MEMb_IMMb_80r6, .XOR_GPRv_IMMb,
    .XOR_MEMv_IMMb, .XOR_GPRv_IMMz, .XOR_MEMv_IMMz, .XOR_AL_IMMb, .XOR_OrAX_IMMz⟩

def AluOp.cmp : AluOp :=
  ⟨.CMP_GPR8_GPR8_38, .CMP_GPR8_GPR8_3A, .CMP_GPRv_GPRv_39, .CMP_GPRv_GPRv_3B, .CMP_MEMb_GPR8,
    .CMP_MEMv_GPRv, .CMP_GPR8_MEMb, .CMP_GPRv_MEMv, .CMP_GPR8_IMMb_80r7, .CMP_MEMb_IMMb_80r7, .CMP_GPRv_IMMb,
    .CMP_MEMv_IMMb, .CMP_GPRv_IMMz, .CMP_MEMv_IMMz, .CMP_AL_IMMb, .CMP_OrAX_IMMz⟩

/-- The rows for a two-operand ALU operation `op dst, src`. -/
def aluRows (op : AluOp) (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : List Row :=
  let b := w == .W8
  match dst, src with
  | .reg d, .regOrMem (.reg s) =>
    [row w (if b then op.rr8_00 else op.rrv_01) [.ofReg s, .ofRm (.reg d)],
     row w (if b then op.rr8_02 else op.rrv_03) [.ofReg d, .ofRm (.reg s)]]
  | .mem m, .regOrMem (.reg s) => [row w (if b then op.mr8 else op.mrv) [.ofReg s, .rmMem m]]
  | .reg d, .regOrMem (.mem m) => [row w (if b then op.rm8 else op.rmv) [.ofReg d, .rmMem m]]
  | .mem _, .regOrMem (.mem _) => []
  | dst, .imm c =>
    match immFields w (val c) with
    | none => []
    | some (short, full) =>
      let mem := isMem dst
      let generic := if b then
          [row w (if mem then op.mi8 else op.ri8) [.ofRm dst, .imm full]]
        else
          (short.toList.map fun s => row w (if mem then op.mivb else op.rivb) [.ofRm dst, .imm s]) ++
          [row w (if mem then op.mivz else op.rivz) [.ofRm dst, .imm full]]
      let acc := match dst with
        | .reg (.low .rax _) => [row w (if b then op.al else op.ax) [.imm full]]
        | _ => []
      generic ++ acc

/-- The rows for `mul src`. -/
def mulRows (w : Width) (src : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem src with
    | true, false => .MUL_GPR8 | true, true => .MUL_MEMb
    | false, false => .MUL_GPRv | false, true => .MUL_MEMv) [.ofRm src]]

/-- The rows for the one-operand `imul src` (`F6 /5`, `F7 /5`): `AX` or `rDX:rAX` gets `rAX`
times `src`, like `mul`. -/
def imul1Rows (w : Width) (src : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem src with
    | true, false => .IMUL_GPR8 | true, true => .IMUL_MEMb
    | false, false => .IMUL_GPRv | false, true => .IMUL_MEMv) [.ofRm src]]

/-- The rows for `div src` (`F6 /6`, `F7 /6`): `AX` or `rDX:rAX` divided by `src`, unsigned. -/
def divRows (w : Width) (src : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem src with
    | true, false => .DIV_GPR8 | true, true => .DIV_MEMb
    | false, false => .DIV_GPRv | false, true => .DIV_MEMv) [.ofRm src]]

/-- The rows for `idiv src` (`F6 /7`, `F7 /7`): as `div`, signed. -/
def idivRows (w : Width) (src : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem src with
    | true, false => .IDIV_GPR8 | true, true => .IDIV_MEMb
    | false, false => .IDIV_GPRv | false, true => .IDIV_MEMv) [.ofRm src]]

/-- The rows for `imul d, s, c` (`6B /r ib`, `69 /r iz`): `d` gets `s` times the immediate `c`, in
the short form when `c` fits in a sign-extended byte. -/
def imulImmRows (val : Val) (w : Width) (d : Reg w) (s : RegOrMem w) (c : ConstExpr) : List Row :=
  match immFields w (val c) with
  | none => []
  | some (short, full) =>
    let mem := isMem s
    (short.toList.map fun b =>
      row w (if mem then .IMUL_GPRv_MEMv_IMMb else .IMUL_GPRv_GPRv_IMMb) [.ofReg d, .ofRm s, .imm b]) ++
    [row w (if mem then .IMUL_GPRv_MEMv_IMMz else .IMUL_GPRv_GPRv_IMMz) [.ofReg d, .ofRm s, .imm full]]

/-- The rows for the two- and three-operand `imul`, which have no 8-bit form: `imul d, s`
(`0F AF /r`), `imul d, c` (the three-operand form with `d` as both destination and source) and
`imul d, s, c`. The destination is a register. -/
def imulRows (val : Val) (w : Width) (dst : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w) :
    List Row :=
  if w == .W8 then [] else
  match dst, src1, src2 with
  | none, .reg d, .regOrMem s => [row w (if isMem s then .IMUL_GPRv_MEMv else .IMUL_GPRv_GPRv) [.ofReg d, .ofRm s]]
  | none, .reg d, .imm c => imulImmRows val w d (.reg d) c
  | some (.reg d), s, .imm c => imulImmRows val w d s c
  | _, _, _ => []

/-- The `ADCX` (`adox` = `false`) or `ADOX` form at 64 bits (`q`) or 32, from memory (`m`) or not. -/
def adxForm (adox q m : Bool) : FormName :=
  match adox, q, m with
  | false, false, false => .ADCX_GPR32d_GPR32d | false, false, true => .ADCX_GPR32d_MEMd
  | false, true, false => .ADCX_GPR64q_GPR64q | false, true, true => .ADCX_GPR64q_MEMq
  | true, false, false => .ADOX_GPR32d_GPR32d | true, false, true => .ADOX_GPR32d_MEMd
  | true, true, false => .ADOX_GPR64q_GPR64q | true, true, true => .ADOX_GPR64q_MEMq

/-- The rows for `adcx d, src` (`66 0F 38 F6 /r`, `adox` = `false`) and `adox d, src`
(`F3 0F 38 F6 /r`), at 32 and 64 bits (`REX.W`). The spec's `ADCX` forms are `NFx`: they accept a
`66`, which assemblers emit and which does not change their fixed operand size. -/
def adxRows (adox : Bool) (w : Width) (d : Reg w) (src : RegOrMem w) : List Row :=
  if w == .W32 || w == .W64 then
    [if adox then (row w (adxForm true (w == .W64) (isMem src)) [.ofReg d, .ofRm src]).withRep .f3
     else formRow (adxForm false (w == .W64) (isMem src)) true (w == .W64) [.ofReg d, .ofRm src]]
  else []

/-- The `MULX` form at 64 bits (`q`) or 32, from memory (`m`) or not. -/
def mulxForm (q m : Bool) : FormName :=
  match q, m with
  | false, false => .MULX_GPR32d_GPR32d_GPR32d_1 | false, true => .MULX_GPR32d_GPR32d_MEMd_1
  | true, false => .MULX_GPR64q_GPR64q_GPR64q | true, true => .MULX_GPR64q_GPR64q_MEMq

/-- The row for `mulx hi, lo, src` (`VEX.LZ.F2.0F38.W0/W1 F6 /r`), at 32 and 64 bits (`VEX.W`): `hi` in
`ModRM.reg`, `lo` in `VEX.vvvv`, `src` in `ModRM.r/m`. -/
def mulxRows (w : Width) (hi lo : Reg w) (src : RegOrMem w) : List Row :=
  if w == .W32 || w == .W64 then [vexRow (mulxForm (w == .W64) (isMem src)) (regNum lo).1 [.ofReg hi, .ofRm src]]
  else []

/-- The BMI2 shifts by a register count: `shlx`, `shrx`, `sarx`. -/
inductive ShiftX where
  | shlx | shrx | sarx
  deriving DecidableEq, Repr

/-- The form of the shift `op` by a register count at 64 bits (`q`) or 32, from memory (`m`) or not. -/
def shiftxForm : ShiftX → (q m : Bool) → FormName
  | .shlx, false, false => .SHLX_GPR32d_GPR32d_GPR32d_1 | .shlx, false, true => .SHLX_GPR32d_MEMd_GPR32d_1
  | .shlx, true, false => .SHLX_GPR64q_GPR64q_GPR64q | .shlx, true, true => .SHLX_GPR64q_MEMq_GPR64q
  | .shrx, false, false => .SHRX_GPR32d_GPR32d_GPR32d_1 | .shrx, false, true => .SHRX_GPR32d_MEMd_GPR32d_1
  | .shrx, true, false => .SHRX_GPR64q_GPR64q_GPR64q | .shrx, true, true => .SHRX_GPR64q_MEMq_GPR64q
  | .sarx, false, false => .SARX_GPR32d_GPR32d_GPR32d_1 | .sarx, false, true => .SARX_GPR32d_MEMd_GPR32d_1
  | .sarx, true, false => .SARX_GPR64q_GPR64q_GPR64q | .sarx, true, true => .SARX_GPR64q_MEMq_GPR64q

/-- The row for `shlx d, src, cnt` (`VEX.LZ.66.0F38.W0/W1 F7 /r`), `shrx` (`F2`) and `sarx` (`F3`),
at 32 and 64 bits (`VEX.W`): `d` in `ModRM.reg`, `src` in `ModRM.r/m`, the count `cnt` in
`VEX.vvvv`. -/
def shiftxRows (op : ShiftX) (w : Width) (d : Reg w) (src : RegOrMem w) (cnt : Reg w) : List Row :=
  if w == .W32 || w == .W64 then [vexRow (shiftxForm op (w == .W64) (isMem src)) (regNum cnt).1 [.ofReg d, .ofRm src]]
  else []

/-- The BMI1 and BMI2 operations with a register in `ModRM.reg`, one in `VEX.vvvv` and a register
or memory operand in `ModRM.r/m`: `andn`, `bextr`, `bzhi`, `pdep`, `pext`. -/
inductive Bmi3 where
  | andn | bextr | bzhi | pdep | pext
  deriving DecidableEq, Repr

/-- The form of `op` at 64 bits (`q`) or 32, from memory (`m`) or not. -/
def bmi3Form : Bmi3 → (q m : Bool) → FormName
  | .andn, false, false => .ANDN_GPR32d_GPR32d_GPR32d_1 | .andn, false, true => .ANDN_GPR32d_GPR32d_MEMd_1
  | .andn, true, false => .ANDN_GPR64q_GPR64q_GPR64q | .andn, true, true => .ANDN_GPR64q_GPR64q_MEMq
  | .bextr, false, false => .BEXTR_GPR32d_GPR32d_GPR32d_1 | .bextr, false, true => .BEXTR_GPR32d_MEMd_GPR32d_1
  | .bextr, true, false => .BEXTR_GPR64q_GPR64q_GPR64q | .bextr, true, true => .BEXTR_GPR64q_MEMq_GPR64q
  | .bzhi, false, false => .BZHI_GPR32d_GPR32d_GPR32d_1 | .bzhi, false, true => .BZHI_GPR32d_MEMd_GPR32d_1
  | .bzhi, true, false => .BZHI_GPR64q_GPR64q_GPR64q | .bzhi, true, true => .BZHI_GPR64q_MEMq_GPR64q
  | .pdep, false, false => .PDEP_GPR32d_GPR32d_GPR32d_1 | .pdep, false, true => .PDEP_GPR32d_GPR32d_MEMd_1
  | .pdep, true, false => .PDEP_GPR64q_GPR64q_GPR64q | .pdep, true, true => .PDEP_GPR64q_GPR64q_MEMq
  | .pext, false, false => .PEXT_GPR32d_GPR32d_GPR32d_1 | .pext, false, true => .PEXT_GPR32d_GPR32d_MEMd_1
  | .pext, true, false => .PEXT_GPR64q_GPR64q_GPR64q | .pext, true, true => .PEXT_GPR64q_GPR64q_MEMq

/-- The row for `andn d, v, src` (`VEX.LZ.0F38.W0/W1 F2 /r`), `bextr d, src, v` (`F7`), `bzhi d, src, v`
(`F5`), `pdep d, v, src` (`VEX.LZ.F2.0F38 F5 /r`) and `pext d, v, src` (`F3`), at 32 and 64 bits
(`VEX.W`): `d` in `ModRM.reg`, `src` in `ModRM.r/m`, `v` in `VEX.vvvv`. -/
def bmi3Rows (op : Bmi3) (w : Width) (d : Reg w) (src : RegOrMem w) (v : Reg w) : List Row :=
  if w == .W32 || w == .W64 then [vexRow (bmi3Form op (w == .W64) (isMem src)) (regNum v).1 [.ofReg d, .ofRm src]]
  else []

/-- The BMI1 operations on the lowest set bit: `blsi`, `blsmsk`, `blsr`. -/
inductive Bls where
  | blsi | blsmsk | blsr
  deriving DecidableEq, Repr

/-- The form of `op` at 64 bits (`q`) or 32, from memory (`m`) or not. -/
def blsForm : Bls → (q m : Bool) → FormName
  | .blsi, false, false => .BLSI_GPR32d_GPR32d_1 | .blsi, false, true => .BLSI_GPR32d_MEMd_1
  | .blsi, true, false => .BLSI_GPR64q_GPR64q | .blsi, true, true => .BLSI_GPR64q_MEMq
  | .blsmsk, false, false => .BLSMSK_GPR32d_GPR32d_1 | .blsmsk, false, true => .BLSMSK_GPR32d_MEMd_1
  | .blsmsk, true, false => .BLSMSK_GPR64q_GPR64q | .blsmsk, true, true => .BLSMSK_GPR64q_MEMq
  | .blsr, false, false => .BLSR_GPR32d_GPR32d_1 | .blsr, false, true => .BLSR_GPR32d_MEMd_1
  | .blsr, true, false => .BLSR_GPR64q_GPR64q | .blsr, true, true => .BLSR_GPR64q_MEMq

/-- The row for `blsi d, src` (`VEX.LZ.0F38.W0/W1 F3 /3`), `blsmsk` (`/2`) and `blsr` (`/1`), at 32
and 64 bits (`VEX.W`): `d` in `VEX.vvvv`, `src` in `ModRM.r/m`, the `/digit` in `ModRM.reg`. -/
def blsRows (op : Bls) (w : Width) (d : Reg w) (src : RegOrMem w) : List Row :=
  if w == .W32 || w == .W64 then [vexRow (blsForm op (w == .W64) (isMem src)) (regNum d).1 [.ofRm src]]
  else []

/-- The `RORX` form at 64 bits (`q`) or 32, from memory (`m`) or not. -/
def rorxForm (q m : Bool) : FormName :=
  match q, m with
  | false, false => .RORX_GPR32d_GPR32d_IMMb_1 | false, true => .RORX_GPR32d_MEMd_IMMb_1
  | true, false => .RORX_GPR64q_GPR64q_IMMb | true, true => .RORX_GPR64q_MEMq_IMMb


/-- A one-operand operation on `ModRM.r/m` (`inc`, `dec`, `neg`, `not`): its four forms. -/
structure UnOp where
  r8 : FormName
  m8 : FormName
  rv : FormName
  mv : FormName

def UnOp.inc : UnOp := ⟨.INC_GPR8, .INC_MEMb, .INC_GPRv_FFr0, .INC_MEMv⟩
def UnOp.dec : UnOp := ⟨.DEC_GPR8, .DEC_MEMb, .DEC_GPRv_FFr1, .DEC_MEMv⟩
def UnOp.neg : UnOp := ⟨.NEG_GPR8, .NEG_MEMb, .NEG_GPRv, .NEG_MEMv⟩
def UnOp.not : UnOp := ⟨.NOT_GPR8, .NOT_MEMb, .NOT_GPRv, .NOT_MEMv⟩

/-- The row for a one-operand operation on `dst`. -/
def unRows (op : UnOp) (w : Width) (dst : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem dst with
    | true, false => op.r8 | true, true => op.m8 | false, false => op.rv | false, true => op.mv) [.ofRm dst]]

/-- The rows for `test a, b`. `TEST` has only `84`/`85 /r` with `a` in `ModRM.r/m`; with `a` a
register and `b` memory, the operands swap, which an AND that writes nothing allows. The `F6 /1`
and `F7 /1` forms are aliases assemblers do not emit. -/
def testRows (val : Val) (w : Width) (a : RegOrMem w) (b : Operand w) : List Row :=
  let w8 := w == .W8
  let rr (r : Reg w) (o : RegOrMem w) :=
    [row w (match w8, isMem o with
        | true, false => .TEST_GPR8_GPR8 | true, true => .TEST_MEMb_GPR8
        | false, false => .TEST_GPRv_GPRv | false, true => .TEST_MEMv_GPRv) [.ofReg r, .ofRm o]]
  match a, b with
  | o, .regOrMem (.reg r) => rr r o
  | .reg r, .regOrMem (.mem m) => rr r (.mem m)
  | .mem _, .regOrMem (.mem _) => []
  | o, .imm c =>
    match immFields w (val c) with
    | none => []
    | some (_, full) =>
      [row w (match w8, isMem o with
          | true, false => .TEST_GPR8_IMMb_F6r0 | true, true => .TEST_MEMb_IMMb_F6r0
          | false, false => .TEST_GPRv_IMMz_F7r0 | false, true => .TEST_MEMv_IMMz_F7r0) [.ofRm o, .imm full]] ++
      match o with
      | .reg (.low .rax _) => [row w (if w8 then .TEST_AL_IMMb else .TEST_OrAX_IMMz) [.imm full]]
      | _ => []

/-- The rows for `shld dst, src, count`. -/
def shldRows (val : Val) (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) : List Row :=
  if w == .W8 then [] else
  let mem := isMem dst
  match count with
  | .cl => [row w (if mem then .SHLD_MEMv_GPRv_CL else .SHLD_GPRv_GPRv_CL) [.ofReg src, .ofRm dst]]
  | .imm8 c =>
    let v := val c
    if -128 ≤ v.toInt ∧ v.toInt < 256 then
      [row w (if mem then .SHLD_MEMv_GPRv_IMMb else .SHLD_GPRv_GPRv_IMMb)
        [.ofReg src, .ofRm dst, .imm (leBytes 1 (v.toInt % 256).toNat)]]
    else []

/-- The rows for `shrd dst, src, count`, as `shldRows`. -/
def shrdRows (val : Val) (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) : List Row :=
  if w == .W8 then [] else
  let mem := isMem dst
  match count with
  | .cl => [row w (if mem then .SHRD_MEMv_GPRv_CL else .SHRD_GPRv_GPRv_CL) [.ofReg src, .ofRm dst]]
  | .imm8 c =>
    let v := val c
    if -128 ≤ v.toInt ∧ v.toInt < 256 then
      [row w (if mem then .SHRD_MEMv_GPRv_IMMb else .SHRD_GPRv_GPRv_IMMb)
        [.ofReg src, .ofRm dst, .imm (leBytes 1 (v.toInt % 256).toNat)]]
    else []

/-- The forms of a one-operand shift or rotate: by one (`D0`/`D1`), by `cl` (`D2`/`D3`) and by an
8-bit immediate (`C0`/`C1`). -/
structure ShiftOp where
  one : UnOp
  cl : UnOp
  imm : UnOp

def ShiftOp.shl : ShiftOp :=
  ⟨⟨.SHL_GPR8_ONE_D0r4, .SHL_MEMb_ONE_D0r4, .SHL_GPRv_ONE_D1r4, .SHL_MEMv_ONE_D1r4⟩,
   ⟨.SHL_GPR8_CL_D2r4, .SHL_MEMb_CL_D2r4, .SHL_GPRv_CL_D3r4, .SHL_MEMv_CL_D3r4⟩,
   ⟨.SHL_GPR8_IMMb_C0r4, .SHL_MEMb_IMMb_C0r4, .SHL_GPRv_IMMb_C1r4, .SHL_MEMv_IMMb_C1r4⟩⟩
def ShiftOp.shr : ShiftOp :=
  ⟨⟨.SHR_GPR8_ONE, .SHR_MEMb_ONE, .SHR_GPRv_ONE, .SHR_MEMv_ONE⟩,
   ⟨.SHR_GPR8_CL, .SHR_MEMb_CL, .SHR_GPRv_CL, .SHR_MEMv_CL⟩,
   ⟨.SHR_GPR8_IMMb, .SHR_MEMb_IMMb, .SHR_GPRv_IMMb, .SHR_MEMv_IMMb⟩⟩
def ShiftOp.sar : ShiftOp :=
  ⟨⟨.SAR_GPR8_ONE, .SAR_MEMb_ONE, .SAR_GPRv_ONE, .SAR_MEMv_ONE⟩,
   ⟨.SAR_GPR8_CL, .SAR_MEMb_CL, .SAR_GPRv_CL, .SAR_MEMv_CL⟩,
   ⟨.SAR_GPR8_IMMb, .SAR_MEMb_IMMb, .SAR_GPRv_IMMb, .SAR_MEMv_IMMb⟩⟩
def ShiftOp.rol : ShiftOp :=
  ⟨⟨.ROL_GPR8_ONE, .ROL_MEMb_ONE, .ROL_GPRv_ONE, .ROL_MEMv_ONE⟩,
   ⟨.ROL_GPR8_CL, .ROL_MEMb_CL, .ROL_GPRv_CL, .ROL_MEMv_CL⟩,
   ⟨.ROL_GPR8_IMMb, .ROL_MEMb_IMMb, .ROL_GPRv_IMMb, .ROL_MEMv_IMMb⟩⟩
def ShiftOp.ror : ShiftOp :=
  ⟨⟨.ROR_GPR8_ONE, .ROR_MEMb_ONE, .ROR_GPRv_ONE, .ROR_MEMv_ONE⟩,
   ⟨.ROR_GPR8_CL, .ROR_MEMb_CL, .ROR_GPRv_CL, .ROR_MEMv_CL⟩,
   ⟨.ROR_GPR8_IMMb, .ROR_MEMb_IMMb, .ROR_GPRv_IMMb, .ROR_MEMv_IMMb⟩⟩
def ShiftOp.rcl : ShiftOp :=
  ⟨⟨.RCL_GPR8_ONE, .RCL_MEMb_ONE, .RCL_GPRv_ONE, .RCL_MEMv_ONE⟩,
   ⟨.RCL_GPR8_CL, .RCL_MEMb_CL, .RCL_GPRv_CL, .RCL_MEMv_CL⟩,
   ⟨.RCL_GPR8_IMMb, .RCL_MEMb_IMMb, .RCL_GPRv_IMMb, .RCL_MEMv_IMMb⟩⟩
def ShiftOp.rcr : ShiftOp :=
  ⟨⟨.RCR_GPR8_ONE, .RCR_MEMb_ONE, .RCR_GPRv_ONE, .RCR_MEMv_ONE⟩,
   ⟨.RCR_GPR8_CL, .RCR_MEMb_CL, .RCR_GPRv_CL, .RCR_MEMv_CL⟩,
   ⟨.RCR_GPR8_IMMb, .RCR_MEMb_IMMb, .RCR_GPRv_IMMb, .RCR_MEMv_IMMb⟩⟩

/-- The rows for a one-operand shift or rotate of `dst` by `count`. A count of 1 also has the
by-one form, which assemblers emit for a literal 1. `SAL` is `SHL` (`/4`); the `/6` aliases are
forms assemblers do not emit. -/
def shiftRows (op : ShiftOp) (val : Val) (w : Width) (dst : Dst w) (count : ShiftCountExpr) : List Row :=
  let form (u : UnOp) : FormName := match w == .W8, isMem dst with
    | true, false => u.r8 | true, true => u.m8 | false, false => u.rv | false, true => u.mv
  match count with
  | .cl => [row w (form op.cl) [.ofRm dst]]
  | .imm8 c =>
    let v := val c
    if -128 ≤ v.toInt ∧ v.toInt < 256 then
      row w (form op.imm) [.ofRm dst, .imm (leBytes 1 (v.toInt % 256).toNat)] ::
        (if v.toInt = 1 then [row w (form op.one) [.ofRm dst]] else [])
    else []

/-- The rows for `paddd dst, src`: SSE2 `66 0F FE /r`, for `xmm0`..`xmm15` (the AVX forms are out
of scope). The `66` prefix is the form's mandatory prefix; the spec's decoder still counts it as an
operand-size prefix, so it reports operand size 16 (PADDD does not read it). -/
def padddRows : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), src =>
    let (s, form) : Option Place × FormName := match src with
      | .avx (.xmm s) => (if s.num < 16 then some (.rmReg s.num false false) else none, .PADDD_XMMdq_XMMdq)
      | .mem m => (some (.rmMem m), .PADDD_XMMdq_MEMdq)
    if d.num < 16 then s.toList.map fun s => row0 form [.reg d.num false false, s] else []
  | _, _, _ => []

/-- The four forms of a legacy SSE move: register to register through `ModRM.reg` (load form) and
through `ModRM.r/m` (store form), load from memory, store to memory. -/
structure SseMov where
  rrLoad : FormName
  rrStore : FormName
  load : FormName
  store : FormName

/-- SSE2 `movdqa`: `66 0F 6F /r` and `66 0F 7F /r`. -/
def SseMov.movdqa : SseMov :=
  ⟨.MOVDQA_XMMdq_XMMdq_0F6F, .MOVDQA_XMMdq_XMMdq_0F7F, .MOVDQA_XMMdq_MEMdq, .MOVDQA_MEMdq_XMMdq⟩

/-- SSE `movups`: `0F 10 /r` and `0F 11 /r`, no mandatory prefix. -/
def SseMov.movups : SseMov :=
  ⟨.MOVUPS_XMMps_XMMps_0F10, .MOVUPS_XMMps_XMMps_0F11, .MOVUPS_XMMps_MEMps, .MOVUPS_MEMps_XMMps⟩

/-- SSE `movaps`: `0F 28 /r` and `0F 29 /r`, no mandatory prefix. -/
def SseMov.movaps : SseMov :=
  ⟨.MOVAPS_XMMps_XMMps_0F28, .MOVAPS_XMMps_XMMps_0F29, .MOVAPS_XMMps_MEMps, .MOVAPS_MEMps_XMMps⟩

/-- SSE2 `movdqu`: `F3 0F 6F /r` and `F3 0F 7F /r`; the mandatory `F3` is added by `movdquRows`. -/
def SseMov.movdqu : SseMov :=
  ⟨.MOVDQU_XMMdq_XMMdq_0F6F, .MOVDQU_XMMdq_XMMdq_0F7F, .MOVDQU_XMMdq_MEMdq, .MOVDQU_MEMdq_XMMdq⟩

/-- The rows for an SSE move `dst, src`, for `xmm0`..`xmm15`: both encodings between registers,
and one each to and from memory. -/
def SseMov.rows (f : SseMov) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), .avx (.xmm s) =>
    if d.num < 16 ∧ s.num < 16 then
      [row0 f.rrLoad [.reg d.num false false, .rmReg s.num false false],
       row0 f.rrStore [.reg s.num false false, .rmReg d.num false false]]
    else []
  | .W128, .avx (.xmm d), .mem m => if d.num < 16 then [row0 f.load [.reg d.num false false, .rmMem m]] else []
  | .W128, .mem m, .avx (.xmm s) => if s.num < 16 then [row0 f.store [.reg s.num false false, .rmMem m]] else []
  | _, _, _ => []

/-- The rows for `movdqu dst, src`: `SseMov.movdqu`'s, with their mandatory `F3`. -/
def movdquRows (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : List Row :=
  (SseMov.movdqu.rows aw dst src).map (·.withRep .f3)

/-- The four forms of a VEX move at one vector length, as `SseMov`. -/
structure VexMov where
  rrLoad : FormName
  rrStore : FormName
  load : FormName
  store : FormName

/-- AVX `vmovdqu` on xmm (`VEX.128.F3.0F 6F /r`, `7F /r`) and on ymm (`VEX.256`). -/
def VexMov.vmovdqu128 : VexMov :=
  ⟨.VMOVDQU_XMMdq_XMMdq_6F, .VMOVDQU_XMMdq_XMMdq_7F, .VMOVDQU_XMMdq_MEMdq, .VMOVDQU_MEMdq_XMMdq⟩
def VexMov.vmovdqu256 : VexMov :=
  ⟨.VMOVDQU_YMMqq_YMMqq_6F, .VMOVDQU_YMMqq_YMMqq_7F, .VMOVDQU_YMMqq_MEMqq, .VMOVDQU_MEMqq_YMMqq⟩

/-- AVX `vmovups` on xmm (`VEX.128.0F 10 /r`, `11 /r`) and on ymm (`VEX.256`). -/
def VexMov.vmovups128 : VexMov :=
  ⟨.VMOVUPS_XMMdq_XMMdq_10, .VMOVUPS_XMMdq_XMMdq_11, .VMOVUPS_XMMdq_MEMdq, .VMOVUPS_MEMdq_XMMdq⟩
def VexMov.vmovups256 : VexMov :=
  ⟨.VMOVUPS_YMMqq_YMMqq_10, .VMOVUPS_YMMqq_YMMqq_11, .VMOVUPS_YMMqq_MEMqq, .VMOVUPS_MEMqq_YMMqq⟩

/-- The rows of a VEX move between registers `d` and `s` (both encodings: the assembler picks the one
that allows the two-byte `C5` prefix), from memory into `d`, or from `s` to memory, for registers 0
to 15 (registers 16 to 31 need EVEX). -/
def VexMov.rowsRR (f : VexMov) (d s : RegMm) : List Row :=
  if d.num < 16 ∧ s.num < 16 then
    [vexRow f.rrLoad 0 [.reg d.num false false, .rmReg s.num false false],
     vexRow f.rrStore 0 [.reg s.num false false, .rmReg d.num false false]]
  else []

def VexMov.rowsLoad (f : VexMov) (d : RegMm) (m : AddrExpr) : List Row :=
  if d.num < 16 then [vexRow f.load 0 [.reg d.num false false, .rmMem m]] else []

def VexMov.rowsStore (f : VexMov) (m : AddrExpr) (s : RegMm) : List Row :=
  if s.num < 16 then [vexRow f.store 0 [.reg s.num false false, .rmMem m]] else []

/-- The rows of a VEX move `dst, src` with forms `x` for xmm and `y` for ymm (no zmm: that is EVEX). -/
def VexMov.rows (x y : VexMov) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), .avx (.xmm s) => x.rowsRR d s
  | .W128, .avx (.xmm d), .mem m => x.rowsLoad d m
  | .W128, .mem m, .avx (.xmm s) => x.rowsStore m s
  | .W256, .avx (.ymm d), .avx (.ymm s) => y.rowsRR d s
  | .W256, .avx (.ymm d), .mem m => y.rowsLoad d m
  | .W256, .mem m, .avx (.ymm s) => y.rowsStore m s
  | _, _, _ => []

/-- The rows of AVX `vmovd`/`vmovq` into `xmm0`..`xmm15` from a 32- or 64-bit register or memory
(`VEX.128.66.0F.W0 6E /r`, `VEX.128.66.0F.W1 6E /r`; from 64-bit memory `VEX.128.F3.0F 7E /r`, as
assemblers emit), and into `xmm16`..`xmm31` with EVEX (`EVEX.128.66.0F.W0/W1 6E /r`, memory too, as
the GNU assembler emits). -/
def vmovInRows : (aw : AvxWidth) → (n : Width) → AvxReg aw → RegOrMem n → List Row
  | _, .W32, .xmm d, .reg (.low r _) =>
    if d.num < 16 then [vexRow .VMOVD_XMMdq_GPR32d_1 0 [.reg d.num false false, .rmReg r.num false false]]
    else [evexRow .VMOVD_XMMu32_GPR32u32_AVX512_1 0 [.reg d.num false false, .rmReg r.num false false]]
  | _, .W64, .xmm d, .reg (.low r _) =>
    if d.num < 16 then [vexRow .VMOVQ_XMMdq_GPR64q 0 [.reg d.num false false, .rmReg r.num false false]]
    else [evexRow .VMOVQ_XMMu64_GPR64u64_AVX512 0 [.reg d.num false false, .rmReg r.num false false]]
  | _, .W32, .xmm d, .mem m =>
    if d.num < 16 then [vexRow .VMOVD_XMMdq_MEMd_1 0 [.reg d.num false false, .rmMem m]]
    else [evexRow .VMOVD_XMMu32_MEMu32_AVX512_1 0
      [.reg d.num false false, .evexMem .VMOVD_XMMu32_MEMu32_AVX512_1 m]]
  | _, .W64, .xmm d, .mem m =>
    if d.num < 16 then [vexRow .VMOVQ_XMMdq_MEMq_7E_1 0 [.reg d.num false false, .rmMem m]]
    else [evexRow .VMOVQ_XMMu64_MEMu64_AVX512_0 0
      [.reg d.num false false, .evexMem .VMOVQ_XMMu64_MEMu64_AVX512_0 m]]
  | _, _, _, _ => []

/-- The rows of AVX `vmovd`/`vmovq` out of `xmm0`..`xmm15` into a 32- or 64-bit register or memory
(`VEX.128.66.0F.W0 7E /r`, `VEX.128.66.0F.W1 7E /r`; to 64-bit memory `VEX.128.66.0F D6 /r`, as
assemblers emit), and out of `xmm16`..`xmm31` with EVEX (`EVEX.128.66.0F.W0/W1 7E /r`, memory too,
as the GNU assembler emits). -/
def vmovOutRows : (aw : AvxWidth) → (n : Width) → Dst n → AvxReg aw → List Row
  | _, .W32, .reg (.low r _), .xmm s =>
    if s.num < 16 then [vexRow .VMOVD_GPR32d_XMMd_1 0 [.reg s.num false false, .rmReg r.num false false]]
    else [evexRow .VMOVD_GPR32u32_XMMu32_AVX512_1 0 [.reg s.num false false, .rmReg r.num false false]]
  | _, .W64, .reg (.low r _), .xmm s =>
    if s.num < 16 then [vexRow .VMOVQ_GPR64q_XMMq 0 [.reg s.num false false, .rmReg r.num false false]]
    else [evexRow .VMOVQ_GPR64u64_XMMu64_AVX512 0 [.reg s.num false false, .rmReg r.num false false]]
  | _, .W32, .mem m, .xmm s =>
    if s.num < 16 then [vexRow .VMOVD_MEMd_XMMd_1 0 [.reg s.num false false, .rmMem m]]
    else [evexRow .VMOVD_MEMu32_XMMu32_AVX512_1 0
      [.reg s.num false false, .evexMem .VMOVD_MEMu32_XMMu32_AVX512_1 m]]
  | _, .W64, .mem m, .xmm s =>
    if s.num < 16 then [vexRow .VMOVQ_MEMq_XMMq_D6_1 0 [.reg s.num false false, .rmMem m]]
    else [evexRow .VMOVQ_MEMu64_XMMu64_AVX512_0 0
      [.reg s.num false false, .evexMem .VMOVQ_MEMu64_XMMu64_AVX512_0 m]]
  | _, _, _, _ => []

/-- The rows of SSE2 `movd`/`movq` into `xmm0`..`xmm15` from a 32- or 64-bit register (`66 0F 6E
/r`, `66 REX.W 0F 6E /r`) or memory operand (`66 0F 6E /r`; from 64-bit memory `F3 0F 7E /r`, as
assemblers emit). Registers 16 to 31 need EVEX, which only `vmovd`/`vmovq` have. -/
def movToAvxRows : (aw : AvxWidth) → (n : Width) → AvxReg aw → RegOrMem n → List Row
  | _, .W32, .xmm d, .reg (.low r _) =>
    if d.num < 16 then [row0 .MOVD_XMMdq_GPR32_0 [.reg d.num false false, .rmReg r.num false false]] else []
  | _, .W64, .xmm d, .reg (.low r _) =>
    if d.num < 16 then [row .W64 .MOVQ_XMMdq_GPR64 [.reg d.num false false, .rmReg r.num false false]] else []
  | _, .W32, .xmm d, .mem m =>
    if d.num < 16 then [row0 .MOVD_XMMdq_MEMd_1 [.reg d.num false false, .rmMem m]] else []
  | _, .W64, .xmm d, .mem m =>
    if d.num < 16 then [(row0 .MOVQ_XMMdq_MEMq_0F7E_1 [.reg d.num false false, .rmMem m]).withRep .f3] else []
  | _, _, _, _ => []

/-- The rows of SSE2 `movd`/`movq` out of `xmm0`..`xmm15` into a 32- or 64-bit register (`66 0F 7E
/r`, `66 REX.W 0F 7E /r`) or memory operand (`66 0F 7E /r`; to 64-bit memory `66 0F D6 /r`, as
assemblers emit). -/
def movFromAvxRows : (aw : AvxWidth) → (n : Width) → Dst n → AvxReg aw → List Row
  | _, .W32, .reg (.low r _), .xmm s =>
    if s.num < 16 then [row0 .MOVD_GPR32_XMMd_0 [.reg s.num false false, .rmReg r.num false false]] else []
  | _, .W64, .reg (.low r _), .xmm s =>
    if s.num < 16 then [row .W64 .MOVQ_GPR64_XMMq [.reg s.num false false, .rmReg r.num false false]] else []
  | _, .W32, .mem m, .xmm s =>
    if s.num < 16 then [row0 .MOVD_MEMd_XMMd_1 [.reg s.num false false, .rmMem m]] else []
  | _, .W64, .mem m, .xmm s =>
    if s.num < 16 then [row0 .MOVQ_MEMq_XMMq_0FD6_1 [.reg s.num false false, .rmMem m]] else []
  | _, _, _, _ => []

/-- The rows of AVX `vmovq xmm, xmm`, for `xmm0`..`xmm15`: `VEX.128.F3.0F 7E /r` with the destination
in `ModRM.reg`, or `VEX.128.66.0F D6 /r` with it in `ModRM.r/m` (the assembler picks the one that
allows the two-byte `C5` prefix); with a register from 16 to 31, `EVEX.128.F3.0F.W1 7E /r` (as the
GNU assembler emits) or `EVEX.128.66.0F.W1 D6 /r`. -/
def vmovqRows : (aw : AvxWidth) → AvxReg aw → AvxReg aw → List Row
  | _, .xmm d, .xmm s =>
    if d.num < 16 ∧ s.num < 16 then
      [vexRow .VMOVQ_XMMdq_XMMq_7E 0 [.reg d.num false false, .rmReg s.num false false],
       vexRow .VMOVQ_XMMdq_XMMq_D6 0 [.reg s.num false false, .rmReg d.num false false]]
    else
      [evexRow .VMOVQ_XMMu64_XMMu64_AVX512_0 0 [.reg d.num false false, .rmReg s.num false false],
       evexRow .VMOVQ_XMMu64_XMMu64_AVX512_1 0 [.reg s.num false false, .rmReg d.num false false]]
  | _, _, _ => []

/-- The VEX rows of AVX `vpaddd dst, src1, src2` (`VEX.128/256.66.0F FE /r`): `dst` in `ModRM.reg`,
`src1` in `VEX.vvvv` and `src2` in `ModRM.r/m`, for registers 0 to 15 (registers 16 to 31 and zmm
need EVEX: `vpadddEvexRows`). -/
def vpadddVexRows : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), .avx (.xmm a), .avx (.xmm b) =>
    if d.num < 16 ∧ a.num < 16 ∧ b.num < 16 then
      [vexRow .VPADDD_XMMdq_XMMdq_XMMdq a.num [.reg d.num false false, .rmReg b.num false false]]
    else []
  | .W128, .avx (.xmm d), .avx (.xmm a), .mem m =>
    if d.num < 16 ∧ a.num < 16 then [vexRow .VPADDD_XMMdq_XMMdq_MEMdq a.num [.reg d.num false false, .rmMem m]]
    else []
  | .W256, .avx (.ymm d), .avx (.ymm a), .avx (.ymm b) =>
    if d.num < 16 ∧ a.num < 16 ∧ b.num < 16 then
      [vexRow .VPADDD_YMMqq_YMMqq_YMMqq a.num [.reg d.num false false, .rmReg b.num false false]]
    else []
  | .W256, .avx (.ymm d), .avx (.ymm a), .mem m =>
    if d.num < 16 ∧ a.num < 16 then [vexRow .VPADDD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]]
    else []
  | _, _, _, _ => []

/-- The VEX rows of AVX `vpsrld dst, src, imm8` (`VEX.128/256.66.0F 72 /2 ib`): `dst` in `VEX.vvvv`,
`src` in `ModRM.r/m`, for registers 0 to 15 and an immediate that fits a byte (Kraken reads its low
byte). The memory source, zmm and registers 16 to 31 need EVEX (`vpsrldEvexRows`). -/
def vpsrldVexRows (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → List Row
  | .W128, .avx (.xmm d), .avx (.xmm s), c =>
    let v := val c
    if d.num < 16 ∧ s.num < 16 ∧ -128 ≤ v.toInt ∧ v.toInt < 256 then
      [vexRow .VPSRLD_XMMdq_XMMdq_IMMb d.num [.rmReg s.num false false, .imm (leBytes 1 (v.toInt % 256).toNat)]]
    else []
  | .W256, .avx (.ymm d), .avx (.ymm s), c =>
    let v := val c
    if d.num < 16 ∧ s.num < 16 ∧ -128 ≤ v.toInt ∧ v.toInt < 256 then
      [vexRow .VPSRLD_YMMqq_YMMqq_IMMb d.num [.rmReg s.num false false, .imm (leBytes 1 (v.toInt % 256).toNat)]]
    else []
  | _, _, _, _ => []

/-! ### EVEX instructions

Kraken's EVEX instructions never mask: every EVEX row names `k0` with `EVEX.z` clear, so its form is
the merging-masking one (`_MASK`), and `EVEX.b` is clear (no broadcast). A memory operand takes its
form's compressed displacement (`Place.evexMem`). -/

/-- One of three forms, by vector length. -/
def byWidth (x y z : FormName) : AvxWidth → FormName
  | .W128 => x
  | .W256 => y
  | .W512 => z

/-- The four forms of an EVEX move at one vector length, as `VexMov`. -/
structure EvexMov where
  rrLoad : FormName
  rrStore : FormName
  load : FormName
  store : FormName

/-- AVX-512 `vmovdqu32` (`EVEX.128/256/512.F3.0F.W0 6F /r`, `7F /r`). -/
def EvexMov.vmovdqu32 : AvxWidth → EvexMov
  | .W128 => ⟨.VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0, .VMOVDQU32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1,
      .VMOVDQU32_XMMu32_MASKmskw_MEMu32_AVX512_MASK, .VMOVDQU32_MEMu32_MASKmskw_XMMu32_AVX512_MASK⟩
  | .W256 => ⟨.VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0, .VMOVDQU32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1,
      .VMOVDQU32_YMMu32_MASKmskw_MEMu32_AVX512_MASK, .VMOVDQU32_MEMu32_MASKmskw_YMMu32_AVX512_MASK⟩
  | .W512 => ⟨.VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0, .VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1,
      .VMOVDQU32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK, .VMOVDQU32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK⟩

/-- AVX-512 `vmovdqa32` (`EVEX.128/256/512.66.0F.W0 6F /r`, `7F /r`). -/
def EvexMov.vmovdqa32 : AvxWidth → EvexMov
  | .W128 => ⟨.VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_0, .VMOVDQA32_XMMu32_MASKmskw_XMMu32_AVX512_MASK_1,
      .VMOVDQA32_XMMu32_MASKmskw_MEMu32_AVX512_MASK, .VMOVDQA32_MEMu32_MASKmskw_XMMu32_AVX512_MASK⟩
  | .W256 => ⟨.VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_0, .VMOVDQA32_YMMu32_MASKmskw_YMMu32_AVX512_MASK_1,
      .VMOVDQA32_YMMu32_MASKmskw_MEMu32_AVX512_MASK, .VMOVDQA32_MEMu32_MASKmskw_YMMu32_AVX512_MASK⟩
  | .W512 => ⟨.VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_0, .VMOVDQA32_ZMMu32_MASKmskw_ZMMu32_AVX512_MASK_1,
      .VMOVDQA32_ZMMu32_MASKmskw_MEMu32_AVX512_MASK, .VMOVDQA32_MEMu32_MASKmskw_ZMMu32_AVX512_MASK⟩

/-- The rows of an EVEX move `dst, src` with forms `f aw`, for any of the 32 registers: between two
registers (both encodings: the destination in `ModRM.reg`, `6F`, as assemblers emit, or the source,
`7F`), from memory, or to memory. -/
def EvexMov.rows (f : AvxWidth → EvexMov) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | aw, .avx d, .avx s =>
    [evexRow (f aw).rrLoad 0 [.reg d.base.num false false, .rmReg s.base.num false false],
     evexRow (f aw).rrStore 0 [.reg s.base.num false false, .rmReg d.base.num false false]]
  | aw, .avx d, .mem m => [evexRow (f aw).load 0 [.reg d.base.num false false, .evexMem (f aw).load m]]
  | aw, .mem m, .avx s => [evexRow (f aw).store 0 [.reg s.base.num false false, .evexMem (f aw).store m]]
  | _, .mem _, .mem _ => []

/-- AVX-512 `vmovups` (`EVEX.128/256/512.0F.W0 10 /r`, `11 /r`). -/
def EvexMov.vmovups : AvxWidth → EvexMov
  | .W128 => ⟨.VMOVUPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_0, .VMOVUPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_1,
      .VMOVUPS_XMMf32_MASKmskw_MEMf32_AVX512_MASK, .VMOVUPS_MEMf32_MASKmskw_XMMf32_AVX512_MASK⟩
  | .W256 => ⟨.VMOVUPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_0, .VMOVUPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_1,
      .VMOVUPS_YMMf32_MASKmskw_MEMf32_AVX512_MASK, .VMOVUPS_MEMf32_MASKmskw_YMMf32_AVX512_MASK⟩
  | .W512 => ⟨.VMOVUPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_0, .VMOVUPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_1,
      .VMOVUPS_ZMMf32_MASKmskw_MEMf32_AVX512_MASK, .VMOVUPS_MEMf32_MASKmskw_ZMMf32_AVX512_MASK⟩

/-- The rows of `vmovups dst, src`: its VEX rows where VEX reaches (xmm or ymm, registers 0 to 15),
the encoding assemblers emit there, and its EVEX rows elsewhere (zmm, or a register from 16 to 31). -/
def vmovupsRows (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : List Row :=
  match VexMov.rows .vmovups128 .vmovups256 aw dst src with
  | [] => EvexMov.rows EvexMov.vmovups aw dst src
  | rs => rs

/-- AVX `vmovaps` on xmm (`VEX.128.0F 28 /r`, `29 /r`) and on ymm (`VEX.256`). -/
def VexMov.vmovaps128 : VexMov :=
  ⟨.VMOVAPS_XMMdq_XMMdq_28, .VMOVAPS_XMMdq_XMMdq_29, .VMOVAPS_XMMdq_MEMdq, .VMOVAPS_MEMdq_XMMdq⟩
def VexMov.vmovaps256 : VexMov :=
  ⟨.VMOVAPS_YMMqq_YMMqq_28, .VMOVAPS_YMMqq_YMMqq_29, .VMOVAPS_YMMqq_MEMqq, .VMOVAPS_MEMqq_YMMqq⟩

/-- AVX `vmovdqa` on xmm (`VEX.128.66.0F 6F /r`, `7F /r`) and on ymm (`VEX.256`). -/
def VexMov.vmovdqa128 : VexMov :=
  ⟨.VMOVDQA_XMMdq_XMMdq_6F, .VMOVDQA_XMMdq_XMMdq_7F, .VMOVDQA_XMMdq_MEMdq, .VMOVDQA_MEMdq_XMMdq⟩
def VexMov.vmovdqa256 : VexMov :=
  ⟨.VMOVDQA_YMMqq_YMMqq_6F, .VMOVDQA_YMMqq_YMMqq_7F, .VMOVDQA_YMMqq_MEMqq, .VMOVDQA_MEMqq_YMMqq⟩

/-- AVX-512 `vmovaps` (`EVEX.128/256/512.0F.W0 28 /r`, `29 /r`). -/
def EvexMov.vmovaps : AvxWidth → EvexMov
  | .W128 => ⟨.VMOVAPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_0, .VMOVAPS_XMMf32_MASKmskw_XMMf32_AVX512_MASK_1,
      .VMOVAPS_XMMf32_MASKmskw_MEMf32_AVX512_MASK, .VMOVAPS_MEMf32_MASKmskw_XMMf32_AVX512_MASK⟩
  | .W256 => ⟨.VMOVAPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_0, .VMOVAPS_YMMf32_MASKmskw_YMMf32_AVX512_MASK_1,
      .VMOVAPS_YMMf32_MASKmskw_MEMf32_AVX512_MASK, .VMOVAPS_MEMf32_MASKmskw_YMMf32_AVX512_MASK⟩
  | .W512 => ⟨.VMOVAPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_0, .VMOVAPS_ZMMf32_MASKmskw_ZMMf32_AVX512_MASK_1,
      .VMOVAPS_ZMMf32_MASKmskw_MEMf32_AVX512_MASK, .VMOVAPS_MEMf32_MASKmskw_ZMMf32_AVX512_MASK⟩

/-- The rows of `vmovdqu dst, src`, as `vmovupsRows`: VEX where VEX reaches, EVEX elsewhere, as
`vmovdqu32` (`EvexMov.vmovdqu32`). Kraken's parser reads `vmovdqu8`, `vmovdqu16` and `vmovdqu64` as
`vmovdqu`, but Kraken never masks, and unmasked they are all the same move as `vmovdqu32`. Kraken's
printers print `vmovdqu`, which GNU as does not encode there (GAPS.md, GAP-16). -/
def vmovdquRows (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : List Row :=
  match VexMov.rows .vmovdqu128 .vmovdqu256 aw dst src with
  | [] => EvexMov.rows EvexMov.vmovdqu32 aw dst src
  | rs => rs

/-- The rows of `vmovaps dst, src`, as `vmovupsRows`: VEX where VEX reaches, EVEX elsewhere. -/
def vmovapsRows (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : List Row :=
  match VexMov.rows .vmovaps128 .vmovaps256 aw dst src with
  | [] => EvexMov.rows EvexMov.vmovaps aw dst src
  | rs => rs

/-- The rows of `vmovdqa dst, src`, as `vmovupsRows`: VEX where VEX reaches, EVEX elsewhere, as
`vmovdqa32` (`EvexMov.vmovdqa32`). Kraken's parser reads `vmovdqa64` as `vmovdqa`, but Kraken never
masks, and an unmasked `vmovdqa32` and `vmovdqa64` are the same instruction. Kraken's printers print
`vmovdqa`, which GNU as does not encode there (GAPS.md, GAP-16). -/
def vmovdqaRows (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : List Row :=
  match VexMov.rows .vmovdqa128 .vmovdqa256 aw dst src with
  | [] => EvexMov.rows EvexMov.vmovdqa32 aw dst src
  | rs => rs

/-- The EVEX rows of AVX-512 `vpaddd dst, src1, src2` (`EVEX.128/256/512.66.0F.W0 FE /r`): `dst` in
`ModRM.reg`, `src1` in `EVEX.vvvv`, `src2` in `ModRM.r/m`, for any of the 32 registers. -/
def vpadddEvexRows : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row
  | aw, .avx d, .avx a, .avx b =>
    [evexRow (byWidth .VPADDD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK
      .VPADDD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK .VPADDD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK aw)
      a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]]
  | aw, .avx d, .avx a, .mem m =>
    let form := byWidth .VPADDD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK
      .VPADDD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPADDD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK aw
    [evexRow form a.base.num [.reg d.base.num false false, .evexMem form m]]
  | _, _, _, _ => []

/-- The rows of `vpaddd dst, src1, src2`: its VEX row where VEX reaches (xmm or ymm, registers 0 to
15), the encoding assemblers emit there, and its EVEX row elsewhere (zmm, or a register from 16 to 31). -/
def vpadddRows (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) : List Row :=
  match vpadddVexRows aw dst a b with
  | [] => vpadddEvexRows aw dst a b
  | rs => rs

/-- An 8-bit immediate operand: the low byte of a value from -128 to 255, which Kraken reads as its
low byte. -/
def imm8Place (val : Val) (c : ConstExpr) : Option Place :=
  let v := val c
  if -128 ≤ v.toInt ∧ v.toInt < 256 then some (.imm (leBytes 1 (v.toInt % 256).toNat)) else none

/-- The row for `rorx d, src, imm8` (`VEX.LZ.F2.0F3A.W0/W1 F0 /r ib`), at 32 and 64 bits (`VEX.W`):
`d` in `ModRM.reg`, `src` in `ModRM.r/m`, `VEX.vvvv` unused (`1111b`). -/
def rorxRows (val : Val) (w : Width) (d : Reg w) (src : RegOrMem w) (c : ConstExpr) : List Row :=
  if w == .W32 || w == .W64 then
    match imm8Place val c with
    | some i => [vexRow (rorxForm (w == .W64) (isMem src)) 0 [.ofReg d, .ofRm src, i]]
    | none => []
  else []

/-- The register form of AVX-512 `vpternlogq` (`EVEX.128/256/512.66.0F3A.W1 25 /r ib`) at quadword
lanes, otherwise of `vpternlogd` (`EVEX.W0`), at vector length `aw`. -/
def ternFormRR : Width → AvxWidth → FormName
  | .W64 => byWidth .VPTERNLOGQ_XMMu64_MASKmskw_XMMu64_XMMu64_IMM8_AVX512_MASK
      .VPTERNLOGQ_YMMu64_MASKmskw_YMMu64_YMMu64_IMM8_AVX512_MASK .VPTERNLOGQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_IMM8_AVX512_MASK
  | _ => byWidth .VPTERNLOGD_XMMu32_MASKmskw_XMMu32_XMMu32_IMM8_AVX512_MASK
      .VPTERNLOGD_YMMu32_MASKmskw_YMMu32_YMMu32_IMM8_AVX512_MASK .VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_IMM8_AVX512_MASK

/-- The memory form of AVX-512 `vpternlogq` at quadword lanes, otherwise of `vpternlogd`, at vector
length `aw`. -/
def ternFormM : Width → AvxWidth → FormName
  | .W64 => byWidth .VPTERNLOGQ_XMMu64_MASKmskw_XMMu64_MEMu64_IMM8_AVX512_MASK
      .VPTERNLOGQ_YMMu64_MASKmskw_YMMu64_MEMu64_IMM8_AVX512_MASK .VPTERNLOGQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK
  | _ => byWidth .VPTERNLOGD_XMMu32_MASKmskw_XMMu32_MEMu32_IMM8_AVX512_MASK
      .VPTERNLOGD_YMMu32_MASKmskw_YMMu32_MEMu32_IMM8_AVX512_MASK .VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_MEMu32_IMM8_AVX512_MASK

/-- The rows of AVX-512 `vpternlogd dst, src2, src3, imm8` (`EVEX.128/256/512.66.0F3A.W0 25 /r ib`)
at doubleword lanes, or `vpternlogq` (`EVEX.W1`) at quadword lanes (`n`): `dst` (also the first
source) in `ModRM.reg`, `src2` in `EVEX.vvvv`, `src3` in `ModRM.r/m`. -/
def vpternlogRows (val : Val) (n : Width) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → ConstExpr → List Row
  | aw, .avx d, .avx a, .avx b, c =>
    match imm8Place val c with
    | some i => [evexRow (ternFormRR n aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false, i]]
    | none => []
  | aw, .avx d, .avx a, .mem m, c =>
    match imm8Place val c with
    | some i => [evexRow (ternFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (ternFormM n aw) m, i]]
    | none => []
  | _, _, _, _, _ => []

/-- The rows of `vpternlog n`: `vpternlogd`'s and `vpternlogq`'s (`vpternlogRows`) at doubleword and
quadword lanes; byte and word lanes have no encoding. -/
def ternRows (val : Val) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (c : ConstExpr) :
    List Row :=
  match n with
  | .W32 | .W64 => vpternlogRows val n aw dst a b c
  | _ => []

/-- The rows of AVX-512 `vprord dst, src, imm8` (`EVEX.128/256/512.66.0F.W0 72 /0 ib`): `dst` in
`EVEX.vvvv`, `src` in `ModRM.r/m`. -/
def vprordRows (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → List Row
  | aw, .avx d, .avx s, c =>
    match imm8Place val c with
    | some i => [evexRow (byWidth .VPRORD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK
        .VPRORD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK .VPRORD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK aw)
        d.base.num [.rmReg s.base.num false false, i]]
    | none => []
  | aw, .avx d, .mem m, c =>
    let form := byWidth .VPRORD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK
      .VPRORD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPRORD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK aw
    match imm8Place val c with
    | some i => [evexRow form d.base.num [.evexMem form m, i]]
    | none => []
  | _, _, _, _ => []

/-- The EVEX rows of AVX-512 `vpsrld dst, src, imm8` (`EVEX.128/256/512.66.0F.W0 72 /2 ib`): `dst` in
`EVEX.vvvv`, `src` in `ModRM.r/m` (a register or memory), for any of the 32 registers. -/
def vpsrldEvexRows (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → List Row
  | aw, .avx d, .avx s, c =>
    match imm8Place val c with
    | some i => [evexRow (byWidth .VPSRLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK
        .VPSRLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK aw)
        d.base.num [.rmReg s.base.num false false, i]]
    | none => []
  | aw, .avx d, .mem m, c =>
    let form := byWidth .VPSRLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK
      .VPSRLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK aw
    match imm8Place val c with
    | some i => [evexRow form d.base.num [.evexMem form m, i]]
    | none => []
  | _, _, _, _ => []

/-- The shapes of `vpsrld` VEX encodes: xmm or ymm registers 0 to 15. -/
def vpsrldVexShape : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → Bool
  | .W128, .avx (.xmm d), .avx (.xmm s) | .W256, .avx (.ymm d), .avx (.ymm s) => d.num < 16 && s.num < 16
  | _, _, _ => false

/-- The rows of `vpsrld dst, src, imm8`: its VEX row in the shapes VEX reaches (xmm or ymm, registers 0
to 15), the encoding assemblers emit there, and its EVEX row elsewhere (zmm, a register from 16 to
31, or a memory source). -/
def vpsrldRows (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : ConstExpr) : List Row :=
  if vpsrldVexShape aw dst src then vpsrldVexRows val aw dst src c else vpsrldEvexRows val aw dst src c

/-- The forms of a vector instruction `dst, src1, src2[, imm8]` laid out as `vpaddd`: `dst` in
`ModRM.reg`, `src1` in `VEX.vvvv` or `EVEX.vvvv`, `src2` in `ModRM.r/m`. `vex aw` is the pair of VEX
forms (register, memory) at vector length `aw`, if assemblers emit VEX there; `evexRR` and `evexRM`
are the EVEX forms by vector length. -/
structure Avx3Forms where
  vex : AvxWidth → Option (FormName × FormName)
  evexRR : AvxWidth → FormName
  evexRM : AvxWidth → FormName

/-- The rows of `dst, src1, src2` with forms `F`, followed by the places `tail` (an immediate, or
none): VEX where `F` has a VEX form and the registers are 0 to 15 (the encoding assemblers emit
there), EVEX elsewhere. -/
def avx3Rows (F : Avx3Forms) (tail : List Place) :
    (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row
  | aw, .avx d, .avx a, .avx b =>
    let ps := [Place.reg d.base.num false false, .rmReg b.base.num false false] ++ tail
    match F.vex aw with
    | some (rr, _) =>
      if d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16 then [vexRow rr a.base.num ps]
      else [evexRow (F.evexRR aw) a.base.num ps]
    | none => [evexRow (F.evexRR aw) a.base.num ps]
  | aw, .avx d, .avx a, .mem m =>
    let evex := [evexRow (F.evexRM aw) a.base.num
      ([Place.reg d.base.num false false, .evexMem (F.evexRM aw) m] ++ tail)]
    match F.vex aw with
    | some (_, rm) =>
      if d.base.num < 16 ∧ a.base.num < 16 then
        [vexRow rm a.base.num ([Place.reg d.base.num false false, .rmMem m] ++ tail)]
      else evex
    | none => evex
  | _, _, _, _ => []

/-- `vpshufb dst, src1, src2` (`VEX.128/256.66.0F38.WIG 00 /r`, `EVEX.128/256/512.66.0F38.WIG 00 /r`). -/
def Avx3Forms.vpshufb : Avx3Forms where
  vex
    | .W128 => some (.VPSHUFB_XMMdq_XMMdq_XMMdq, .VPSHUFB_XMMdq_XMMdq_MEMdq)
    | .W256 => some (.VPSHUFB_YMMqq_YMMqq_YMMqq, .VPSHUFB_YMMqq_YMMqq_MEMqq)
    | .W512 => none
  evexRR := byWidth .VPSHUFB_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK
    .VPSHUFB_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK .VPSHUFB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK
  evexRM := byWidth .VPSHUFB_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK
    .VPSHUFB_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK .VPSHUFB_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK

/-- `vshufps dst, src1, src2, imm8` (`VEX.128/256.0F.WIG C6 /r ib`, `EVEX.128/256/512.0F.W0 C6 /r ib`). -/
def Avx3Forms.vshufps : Avx3Forms where
  vex
    | .W128 => some (.VSHUFPS_XMMdq_XMMdq_XMMdq_IMMb, .VSHUFPS_XMMdq_XMMdq_MEMdq_IMMb)
    | .W256 => some (.VSHUFPS_YMMqq_YMMqq_YMMqq_IMMb, .VSHUFPS_YMMqq_YMMqq_MEMqq_IMMb)
    | .W512 => none
  evexRR := byWidth .VSHUFPS_XMMf32_MASKmskw_XMMf32_XMMf32_IMM8_AVX512_MASK
    .VSHUFPS_YMMf32_MASKmskw_YMMf32_YMMf32_IMM8_AVX512_MASK .VSHUFPS_ZMMf32_MASKmskw_ZMMf32_ZMMf32_IMM8_AVX512_MASK
  evexRM := byWidth .VSHUFPS_XMMf32_MASKmskw_XMMf32_MEMf32_IMM8_AVX512_MASK
    .VSHUFPS_YMMf32_MASKmskw_YMMf32_MEMf32_IMM8_AVX512_MASK .VSHUFPS_ZMMf32_MASKmskw_ZMMf32_MEMf32_IMM8_AVX512_MASK

/-- `vpermi2d dst, src1, src2` (`EVEX.128/256/512.66.0F38.W0 76 /r`). The spec's VEX forms (AVX10)
are not what assemblers emit for it. -/
def Avx3Forms.vpermi2d : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMI2D_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK
    .VPERMI2D_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK .VPERMI2D_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK
  evexRM := byWidth .VPERMI2D_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK
    .VPERMI2D_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPERMI2D_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK

/-- `vpermi2q dst, src1, src2` (`EVEX.128/256/512.66.0F38.W1 76 /r`), as `vpermi2d`. -/
def Avx3Forms.vpermi2q : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMI2Q_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK
    .VPERMI2Q_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK .VPERMI2Q_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK
  evexRM := byWidth .VPERMI2Q_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK
    .VPERMI2Q_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPERMI2Q_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK

/-- The rows of `vshufps dst, src1, src2, imm8`: those of `Avx3Forms.vshufps`, with an immediate that
fits a byte. -/
def vshufpsRows (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (c : ConstExpr) : List Row :=
  match imm8Place val c with
  | some i => avx3Rows .vshufps [i] aw dst a b
  | none => []

/-- `vpclmulqdq dst, src1, src2, imm8` (`VEX.128/256.66.0F3A.WIG 44 /r ib`,
`EVEX.128/256/512.66.0F3A.WIG 44 /r ib`; the EVEX forms have no masking). -/
def Avx3Forms.vpclmulqdq : Avx3Forms where
  vex
    | .W128 => some (.VPCLMULQDQ_XMMdq_XMMdq_XMMdq_IMMb, .VPCLMULQDQ_XMMdq_XMMdq_MEMdq_IMMb)
    | .W256 => some (.VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8, .VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8)
    | .W512 => none
  evexRR := byWidth .VPCLMULQDQ_XMMu128_XMMu64_XMMu64_IMM8_AVX512
    .VPCLMULQDQ_YMMu128_YMMu64_YMMu64_IMM8_AVX512 .VPCLMULQDQ_ZMMu128_ZMMu64_ZMMu64_IMM8_AVX512
  evexRM := byWidth .VPCLMULQDQ_XMMu128_XMMu64_MEMu64_IMM8_AVX512
    .VPCLMULQDQ_YMMu128_YMMu64_MEMu64_IMM8_AVX512 .VPCLMULQDQ_ZMMu128_ZMMu64_MEMu64_IMM8_AVX512

/-- The rows of `vpclmulqdq dst, src1, src2, imm8`: those of `Avx3Forms.vpclmulqdq`, with an
immediate that fits a byte. -/
def vpclmulqdqRows (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (c : ConstExpr) :
    List Row :=
  match imm8Place val c with
  | some i => avx3Rows .vpclmulqdq [i] aw dst a b
  | none => []

/-- The rows of AVX-512 `vinserti64x4 dst, src1, src2, imm8` (`EVEX.512.66.0F3A.W1 3A /r ib`): `dst`
in `ModRM.reg`, `src1` in `EVEX.vvvv`, the 256-bit `src2` (a ymm register or memory) in
`ModRM.r/m`. zmm only, and only for the instruction of width `.W512` (kraken#393 types the operands
`.W512` at every width). -/
def vinserti64x4Rows (val : Val) :
    (aw : AvxWidth) → AvxDst .W512 → AvxRegOrMem .W512 → AvxRegOrMem .W256 → ConstExpr → List Row
  | .W512, .avx d, .avx a, .avx b, c =>
    match imm8Place val c with
    | some i => [evexRow .VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_YMMu64_IMM8_AVX512_MASK a.base.num
        [.reg d.base.num false false, .rmReg b.base.num false false, i]]
    | none => []
  | .W512, .avx d, .avx a, .mem m, c =>
    let form := FormName.VINSERTI64X4_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK
    match imm8Place val c with
    | some i => [evexRow form a.base.num [.reg d.base.num false false, .evexMem form m, i]]
    | none => []
  | _, _, _, _, _ => []

/-- The rows for an SSE4/SSSE3 `op dst, src, imm8` (`palignr`: `66 0F 3A 0F /r ib`, `pblendw`:
`66 0F 3A 0E /r ib`; also SSE2 `pshufd`: `66 0F 70 /r ib` and PCLMULQDQ `pclmulqdq`:
`66 0F 3A 44 /r ib`), for `xmm0`..`xmm15` and an immediate that fits a byte (Kraken reads its low
byte). -/
def sseImmRows (rr mem : FormName) (val : Val) :
    (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → List Row
  | .W128, .avx (.xmm d), src, c =>
    let s : Option (Place × FormName) := match src with
      | .avx (.xmm s) => if s.num < 16 then some (.rmReg s.num false false, rr) else none
      | .mem m => some (.rmMem m, mem)
    let v := val c
    if d.num < 16 ∧ -128 ≤ v.toInt ∧ v.toInt < 256 then
      s.toList.map fun (s, form) =>
        row0 form [.reg d.num false false, s, .imm (leBytes 1 (v.toInt % 256).toNat)]
    else []
  | _, _, _, _ => []

/-- The rows for `addps dst, src` (`rr`, `rm` = `ADDPS_XMMps_XMMps`, `ADDPS_XMMps_MEMps`: SSE
`NP 0F 58 /r`) and `subps dst, src` (the `SUBPS_` forms: `NP 0F 5C /r`), for `xmm0`..`xmm15` (the
AVX forms are out of scope). `NP`: the forms take no `66`, `F2` or `F3` prefix. Also SSSE3 `pshufb`
(`PSHUFB_XMMdq_XMMdq`, `PSHUFB_XMMdq_MEMdq`: `66 0F 38 00 /r`), whose `66` `formRow` adds, and SHA
`sha256rnds2`, `sha256msg1`, `sha256msg2` (`NP 0F 38 CB`/`CC`/`CD /r`; `sha256rnds2` reads `xmm0` too). -/
def psRows (rr rm : FormName) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), src =>
    let (s, form) : Option Place × FormName := match src with
      | .avx (.xmm s) => (if s.num < 16 then some (.rmReg s.num false false) else none, rr)
      | .mem m => (some (.rmMem m), rm)
    if d.num < 16 then s.toList.map fun s => row0 form [.reg d.num false false, s] else []
  | _, _, _ => []

def _root_.Kraken.X64.CondCode.nibble : CondCode → Nat
  | .o => 0 | .no => 1 | .c => 2 | .nc => 3 | .z => 4 | .nz => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

/-- The spec's `CMOVcc` form, with a memory source (`mem`) or a register one. -/
def _root_.Kraken.X64.CondCode.cmovForm : CondCode → Bool → FormName
  | .o, mem => if mem then .CMOVO_GPRv_MEMv else .CMOVO_GPRv_GPRv
  | .no, mem => if mem then .CMOVNO_GPRv_MEMv else .CMOVNO_GPRv_GPRv
  | .c, mem => if mem then .CMOVB_GPRv_MEMv else .CMOVB_GPRv_GPRv
  | .nc, mem => if mem then .CMOVNB_GPRv_MEMv else .CMOVNB_GPRv_GPRv
  | .z, mem => if mem then .CMOVZ_GPRv_MEMv else .CMOVZ_GPRv_GPRv
  | .nz, mem => if mem then .CMOVNZ_GPRv_MEMv else .CMOVNZ_GPRv_GPRv
  | .be, mem => if mem then .CMOVBE_GPRv_MEMv else .CMOVBE_GPRv_GPRv
  | .a, mem => if mem then .CMOVNBE_GPRv_MEMv else .CMOVNBE_GPRv_GPRv
  | .s, mem => if mem then .CMOVS_GPRv_MEMv else .CMOVS_GPRv_GPRv
  | .ns, mem => if mem then .CMOVNS_GPRv_MEMv else .CMOVNS_GPRv_GPRv
  | .p, mem => if mem then .CMOVP_GPRv_MEMv else .CMOVP_GPRv_GPRv
  | .np, mem => if mem then .CMOVNP_GPRv_MEMv else .CMOVNP_GPRv_GPRv
  | .l, mem => if mem then .CMOVL_GPRv_MEMv else .CMOVL_GPRv_GPRv
  | .ge, mem => if mem then .CMOVNL_GPRv_MEMv else .CMOVNL_GPRv_GPRv
  | .le, mem => if mem then .CMOVLE_GPRv_MEMv else .CMOVLE_GPRv_GPRv
  | .g, mem => if mem then .CMOVNLE_GPRv_MEMv else .CMOVNLE_GPRv_GPRv

/-- The spec's `SETcc` form, with a memory destination (`mem`) or a register one. -/
def _root_.Kraken.X64.CondCode.setForm : CondCode → Bool → FormName
  | .o, mem => if mem then .SETO_MEMb else .SETO_GPR8
  | .no, mem => if mem then .SETNO_MEMb else .SETNO_GPR8
  | .c, mem => if mem then .SETB_MEMb else .SETB_GPR8
  | .nc, mem => if mem then .SETNB_MEMb else .SETNB_GPR8
  | .z, mem => if mem then .SETZ_MEMb else .SETZ_GPR8
  | .nz, mem => if mem then .SETNZ_MEMb else .SETNZ_GPR8
  | .be, mem => if mem then .SETBE_MEMb else .SETBE_GPR8
  | .a, mem => if mem then .SETNBE_MEMb else .SETNBE_GPR8
  | .s, mem => if mem then .SETS_MEMb else .SETS_GPR8
  | .ns, mem => if mem then .SETNS_MEMb else .SETNS_GPR8
  | .p, mem => if mem then .SETP_MEMb else .SETP_GPR8
  | .np, mem => if mem then .SETNP_MEMb else .SETNP_GPR8
  | .l, mem => if mem then .SETL_MEMb else .SETL_GPR8
  | .ge, mem => if mem then .SETNL_MEMb else .SETNL_GPR8
  | .le, mem => if mem then .SETLE_MEMb else .SETLE_GPR8
  | .g, mem => if mem then .SETNLE_MEMb else .SETNLE_GPR8

/-- The spec's `Jcc rel8` form. -/
def _root_.Kraken.X64.CondCode.jccForm8 : CondCode → FormName
  | .o => .JO_RELBRb_0 | .no => .JNO_RELBRb_0 | .c => .JB_RELBRb_0 | .nc => .JNB_RELBRb_0
  | .z => .JZ_RELBRb_0 | .nz => .JNZ_RELBRb_0 | .be => .JBE_RELBRb_0 | .a => .JNBE_RELBRb_0
  | .s => .JS_RELBRb_0 | .ns => .JNS_RELBRb_0 | .p => .JP_RELBRb_0 | .np => .JNP_RELBRb_0
  | .l => .JL_RELBRb_0 | .ge => .JNL_RELBRb_0 | .le => .JLE_RELBRb_0 | .g => .JNLE_RELBRb_0

/-- The spec's `Jcc rel32` form. -/
def _root_.Kraken.X64.CondCode.jccForm32 : CondCode → FormName
  | .o => .JO_RELBRd_0 | .no => .JNO_RELBRd_0 | .c => .JB_RELBRd_0 | .nc => .JNB_RELBRd_0
  | .z => .JZ_RELBRd_0 | .nz => .JNZ_RELBRd_0 | .be => .JBE_RELBRd_0 | .a => .JNBE_RELBRd_0
  | .s => .JS_RELBRd_0 | .ns => .JNS_RELBRd_0 | .p => .JP_RELBRd_0 | .np => .JNP_RELBRd_0
  | .l => .JL_RELBRd_0 | .ge => .JNL_RELBRd_0 | .le => .JLE_RELBRd_0 | .g => .JNLE_RELBRd_0

/-- The address of a `moffs` operand, for `mov` between register `r` and memory operand `m`: `r` is
the accumulator (`al`, `ax`, `eax`, `rax`) and `m` is an absolute address (no base, no index). -/
def moffsAddr (val : Val) {w : Width} (r : Reg w) (m : AddrExpr) : Option Int64 :=
  match r, m.base, m.idx with
  | .low .rax _, none, none => some (val m.disp)
  | _, _, _ => none

/-- The `moffs` form of `mov` at width `w`, into the accumulator (`load`) or out of it. -/
def moffsForm (w : Width) (load : Bool) : FormName :=
  match w == .W8, load with
  | true, true => .MOV_AL_MEMb
  | false, true => .MOV_OrAX_MEMv
  | true, false => .MOV_MEMb_AL
  | false, false => .MOV_MEMv_OrAX

/-- The `moffs` row of `mov` between the accumulator and an absolute address: `A0`-`A3` followed by
the full 64-bit address (GNU as's `movabs`). The assembler emits it with the `movabs` mnemonic for
any address, and for `mov` when the address does not fit in a sign-extended 32-bit displacement,
which no ModRM operand reaches. It is offered for every address, so that the instruction's length
does not depend on the value (`Placeable`). -/
def moffsRows (val : Val) {w : Width} (r : Reg w) (m : AddrExpr) (load : Bool) : List Row :=
  match moffsAddr val r m with
  | some a => [row w (moffsForm w load) [.imm (leBytes 8 a.toBitVec.toNat)]]
  | none => []

/-- The rows for `mov dst, src`: `88`/`89 /r` with the source in `ModRM.reg`, `8A`/`8B /r` with
the destination there, between the accumulator and an absolute address also `A0`-`A3`
(`moffsRows`), and for an immediate `C6`/`C7 /0` (at 64 bits a sign-extended 32-bit value) and,
into a register, `B0+r`/`B8+r` (at 64 bits a full 64-bit value). -/
def movRows (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : List Row :=
  let b := w == .W8
  match dst, src with
  | .reg d, .regOrMem (.reg s) =>
    [row w (if b then .MOV_GPR8_GPR8_88 else .MOV_GPRv_GPRv_89) [.ofReg s, .ofRm (.reg d)],
     row w (if b then .MOV_GPR8_GPR8_8A else .MOV_GPRv_GPRv_8B) [.ofReg d, .ofRm (.reg s)]]
  | .mem m, .regOrMem (.reg s) =>
    row w (if b then .MOV_MEMb_GPR8_1 else .MOV_MEMv_GPRv_1) [.ofReg s, .rmMem m] :: moffsRows val s m false
  | .reg d, .regOrMem (.mem m) =>
    row w (if b then .MOV_GPR8_MEMb_1 else .MOV_GPRv_MEMv_1) [.ofReg d, .rmMem m] :: moffsRows val d m true
  | .mem _, .regOrMem (.mem _) => []
  | dst, .imm c =>
    let v := val c
    let generic := match immFields w v with
      | none => []
      | some (_, full) =>
        [row w (match b, isMem dst with
          | true, false => .MOV_GPR8_IMMb_C6r0 | true, true => .MOV_MEMb_IMMb_1
          | false, false => .MOV_GPRv_IMMz | false, true => .MOV_MEMv_IMMz_1) [.ofRm dst, .imm full]]
    let short := match dst with
      | .reg d =>
        let imm := if w == .W64 then some (leBytes 8 v.toBitVec.toNat) else (immFields w v).map (·.2)
        imm.toList.map fun bs => row w (if b then .MOV_GPR8_IMMb_B0 else .MOV_GPRv_IMMv) [.ofOpReg d, .imm bs]
      | .mem _ => []
    generic ++ short

/-- The rows for `movsx dst, src` (`sx`) or `movzx dst, src`, from width `w'` to `w`: `0F BE`/`0F BF`
(`0F B6`/`0F B7`) /r, and `63 /r` for `movsx` from 32 bits. The spec splits a 16-bit memory
source by operand size, and the form must be the one whose operand size the prefixes select. -/
def movxRows (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') : List Row :=
  match dst with
  | .mem _ => []
  | .reg d =>
    let mem := isMem src
    let form : Option FormName := match sx, w', w, mem with
      | true, .W8, .W16, false | true, .W8, .W32, false | true, .W8, .W64, false => some .MOVSX_GPRv_GPR8
      | true, .W8, .W16, true | true, .W8, .W32, true | true, .W8, .W64, true => some .MOVSX_GPRv_MEMb_1
      | true, .W16, .W16, false | true, .W16, .W32, false | true, .W16, .W64, false => some .MOVSX_GPRv_GPR16
      | true, .W16, .W32, true => some .MOVSX_GPR32_MEMw_0
      | true, .W16, .W64, true => some .MOVSX_GPR64_MEMw_0
      | true, .W32, .W32, false | true, .W32, .W64, false => some .MOVSXD_GPRv_GPRz
      | true, .W32, .W64, true => some .MOVSXD_GPR64_MEMd_0
      | false, .W8, .W16, false | false, .W8, .W32, false | false, .W8, .W64, false => some .MOVZX_GPRv_GPR8
      | false, .W8, .W16, true | false, .W8, .W32, true | false, .W8, .W64, true => some .MOVZX_GPRv_MEMb_1
      | false, .W16, .W16, false | false, .W16, .W32, false | false, .W16, .W64, false => some .MOVZX_GPRv_GPR16
      | false, .W16, .W32, true => some .MOVZX_GPR32_MEMw_0
      | false, .W16, .W64, true => some .MOVZX_GPR64_MEMw_0
      | _, _, _, _ => none
    form.toList.map fun f => row w f [.ofReg d, .ofRm src]

/-- The rows for `movbe dst, src`: `0F 38 F0 /r` from memory into a register and `0F 38 F1 /r` from a
register into memory, at 16 bits or more. Two registers or two memory operands have no encoding.
The forms are `NFx`: an `F2` would make them `crc32`, and no row has one. -/
def movbeRows (w : Width) (dst : Dst w) (src : RegOrMem w) : List Row :=
  if w == .W8 then [] else
    match dst, src with
    | .reg d, .mem _ => [row w .MOVBE_GPRv_MEMv [.ofReg d, .ofRm src]]
    | .mem _, .reg s => [row w .MOVBE_MEMv_GPRv [.ofReg s, .ofRm dst]]
    | _, _ => []

/-- The row for `lea dst, m`: `8D /r`, at 16 bits or more. -/
def leaRows (w : Width) (dst : Reg w) (m : AddrExpr) : List Row :=
  if w == .W8 then [] else [row w .LEA_GPRv_AGEN [.ofReg dst, .rmMem m]]

/-- The row for `cmovcc dst, src`: `0F 40+cc /r`, at 16 bits or more. -/
def cmovRows (cc : CondCode) (w : Width) (dst : Reg w) (src : RegOrMem w) : List Row :=
  if w == .W8 then [] else [row w (cc.cmovForm (isMem src)) [.ofReg dst, .ofRm src]]

/-- The row for `setcc dst`: `0F 90+cc`, at 8 bits. The form has no `/digit`; `ModRM.reg` is 0, as
assemblers emit it. -/
def setRows (cc : CondCode) (w : Width) (dst : Dst w) : List Row :=
  if w != .W8 then [] else [row0 (cc.setForm (isMem dst)) [.digit 0, .ofRm dst]]

/-- The row for `bswap dst`: `0F C8+r`, at 32 or 64 bits. -/
def bswapRows (w : Width) (dst : Reg w) : List Row :=
  if w == .W32 || w == .W64 then [row w .BSWAP_GPRv [.ofOpReg dst]] else []

/-- The form of `cbw`, `cwde` and `cdqe` (`cwd`, `cdq` and `cqo` if `cwd`) at width `w`. Each form
fixes its operand size; the word and doubleword forms are those valid only in 64-bit mode, which
raise #UD under `REX.W`. -/
def cbwForm (cwd : Bool) : Width → FormName
  | .W16 => if cwd then .CWD_2 else .CBW_2
  | .W32 => if cwd then .CDQ_2 else .CWDE_2
  | _ => if cwd then .CQO else .CDQE

/-- The row for `cbw` (`cwd` if `cwd`) at width `w`: `98` (`99`), with `66` for 16 bits and `REX.W`
for 64. None at 8 bits, which has no encoding (`Operation.noWidth`). -/
def cbwRows (cwd : Bool) (w : Width) : List Row :=
  if w == .W8 then [] else [row w (cbwForm cwd w) []]

/-- The forms of a bit-count instruction `op d, r/m` (`tzcnt`, `lzcnt`, `popcnt`, `bsf`, `bsr`): from a
register and from memory. -/
structure CntOp where
  r : FormName
  m : FormName
  /-- The form has a mandatory `F3` (`tzcnt`, `lzcnt`, `popcnt`; not `bsf` or `bsr`). -/
  f3 : Bool

def CntOp.tzcnt : CntOp := ⟨.TZCNT_GPRv_GPRv, .TZCNT_GPRv_MEMv, true⟩
def CntOp.lzcnt : CntOp := ⟨.LZCNT_GPRv_GPRv, .LZCNT_GPRv_MEMv, true⟩
def CntOp.popcnt : CntOp := ⟨.POPCNT_GPRv_GPRv, .POPCNT_GPRv_MEMv, true⟩
def CntOp.bsr : CntOp := ⟨.BSR_GPRv_GPRv_0, .BSR_GPRv_MEMv_0, false⟩
def CntOp.bsf : CntOp := ⟨.BSF_GPRv_GPRv_0, .BSF_GPRv_MEMv_0, false⟩

/-- The row for `tzcnt d, src` (`F3 0F BC /r`), `lzcnt` (`F3 0F BD /r`), `popcnt` (`F3 0F B8 /r`)
`bsf` (`0F BC /r`) and `bsr` (`0F BD /r`), at 16 bits or more. The `F3` is the form's mandatory prefix, after a `66`
and before REX, as the GNU assembler emits it (`66 F3 0F BC`, `F3 48 0F BC`). -/
def cntRows (op : CntOp) (w : Width) (d : Reg w) (src : RegOrMem w) : List Row :=
  if w == .W8 then [] else
  let r := row w (if isMem src then op.m else op.r) [.ofReg d, .ofRm src]
  [if op.f3 then r.withRep .f3 else r]

/-- The bit-test instructions `bt`, `bts`, `btr` and `btc`, which share their encodings' shape
(`btRows`) and Kraken's semantics (`MachineData.bitTest`). -/
inductive BtOp
  | bt | bts | btr | btc
  deriving DecidableEq, Repr

/-- Kraken's operation for `op dst, src`. -/
def BtOp.op {w} : BtOp → RegOrMem w → Operand w → Operation w
  | .bt, d, s => .bt d s
  | .bts, d, s => .bts d s
  | .btr, d, s => .btr d s
  | .btc, d, s => .btc d s

/-- The forms of `op r/m, r` (`0F A3`, `0F AB`, `0F B3`, `0F BB` `/r`) and `op r/m, imm8`
(`0F BA /4`, `/5`, `/6`, `/7` `ib`), of a register (`rr`, `ri`) or memory (`mr`, `mi`) operand. -/
def BtOp.rr : BtOp → FormName
  | .bt => .BT_GPRv_GPRv | .bts => .BTS_GPRv_GPRv | .btr => .BTR_GPRv_GPRv | .btc => .BTC_GPRv_GPRv
def BtOp.mr : BtOp → FormName
  | .bt => .BT_MEMv_GPRv | .bts => .BTS_MEMv_GPRv | .btr => .BTR_MEMv_GPRv | .btc => .BTC_MEMv_GPRv
def BtOp.ri : BtOp → FormName
  | .bt => .BT_GPRv_IMMb | .bts => .BTS_GPRv_IMMb | .btr => .BTR_GPRv_IMMb | .btc => .BTC_GPRv_IMMb
def BtOp.mi : BtOp → FormName
  | .bt => .BT_MEMv_IMMb | .bts => .BTS_MEMv_IMMb | .btr => .BTR_MEMv_IMMb | .btc => .BTC_MEMv_IMMb

/-- The row for `op dst, src` (`bt`, `bts`, `btr`, `btc`) at 16 bits or more: `0F xx /r` with the
bit offset a register (`src`, in `ModRM.reg`), `0F BA /n ib` with an immediate, which the assembler
takes from -128 to 255, as the byte it encodes (as for the shift counts, `shiftRows`). A memory bit
offset has no encoding. -/
def btRows (op : BtOp) (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : List Row :=
  if w == .W8 then [] else
  let mem := isMem dst
  match src with
  | .regOrMem (.reg s) => [row w (if mem then op.mr else op.rr) [.ofReg s, .ofRm dst]]
  | .regOrMem (.mem _) => []
  | .imm c =>
    let v := val c
    if -128 ≤ v.toInt ∧ v.toInt < 256 then
      [row w (if mem then op.mi else op.ri) [.ofRm dst, .imm (leBytes 1 (v.toInt % 256).toNat)]]
    else []

/-- The accumulator `al`, `ax`, `eax` or `rax`. -/
def _root_.Kraken.X64.Reg.isAcc {w} : Reg w → Bool
  | .low .rax _ => true
  | _ => false

/-- The row for `xchg dst, src` (Kraken's `xchg dst src`; AT&T `xchg src, dst`), as the GNU
assembler encodes it: `86 /r` at 8 bits and `87 /r` otherwise, with `src` in `ModRM.reg` and `dst`
in `ModRM.r/m`; at 16 bits or more, `90+r` when one register is the accumulator and the other is
not, with the other in the opcode. With the accumulator on both sides, `87 C0` at 32 bits (`90`
would be a `nop`, which does not zero-extend `rax`), and at 16 and 64 bits `66 90` and `90`, which
leave the register unchanged as the exchange does: those are the `NOP_90` form (the interim spec,
`interim/NOP.xml`), as the processor decodes them. A memory destination (`87 /r`, `86 /r`) is out of
scope: the exchange locks implicitly (the spec's `acquire_lock`), which the environment does not model
(GAP-3). -/
def xchgRows (w : Width) (dst : Dst w) (src : Reg w) : List Row :=
  match dst with
  -- Out of scope (`Instr.inScope`): the exchange with memory locks, which the environment does not
  -- model (GAP-3).
  | .mem _ => []
  | .reg d =>
    if w == .W8 then [row w .XCHG_GPR8_GPR8 [.ofReg src, .ofRm dst]] else
    if d.isAcc && src.isAcc then
      match w with
      | .W16 => [formRow .NOP_90 true false []]
      | .W64 => [row0 .NOP_90 []]
      | _ => [row w .XCHG_GPRv_GPRv [.ofReg src, .ofRm dst]]
    else if src.isAcc then [row w .XCHG_GPRv_OrAX_0 [.ofOpReg d]]
    else if d.isAcc then [row w .XCHG_GPRv_OrAX_0 [.ofOpReg src]]
    else [row w .XCHG_GPRv_GPRv [.ofReg src, .ofRm dst]]

/-- The rows for `jcc cc label`, where `rel` is the label's offset from the end of the instruction:
`rel8` if it fits, and `rel32`. -/
def jccRows (cc : CondCode) (rel : Int64) : List Row :=
  let disp := rel.toInt
  let short := if fitsSigned 8 disp then [row0 cc.jccForm8 [.imm (leBytes 1 (disp % 256).toNat)]] else []
  let near := if fitsSigned 32 disp then [row0 cc.jccForm32 [.imm (leBytes 4 (disp % 2 ^ 32).toNat)]] else []
  short ++ near

/-- The rows for `jrcxz label` with the form `form` (`JRCXZ_RELBRb`, or `JECXZ_RELBRb_1` for
`jecxz`, which the caller gives a `67`), where `rel` is the label's offset from the end of the
instruction: `E3 cb`, only if it fits, since there is no `rel32` form. -/
def jrcxzRows (form : FormName) (rel : Int64) : List Row :=
  let disp := rel.toInt
  if fitsSigned 8 disp then [row0 form [.imm (leBytes 1 (disp % 256).toNat)]] else []

/-- The form of `loop`, `loope` or `loopne` (`E2 cb`, `E1 cb`, `E0 cb`); one form serves every
address size, so `loopl` is the same form with a `67`. -/
def loopForm : Option ZfCond → FormName
  | none => .LOOP_RELBRb
  | some .e => .LOOPE_RELBRb_2
  | some .ne => .LOOPNE_RELBRb_2

/-- The rows for `push src`, at 64 or 16 bits: `50+r` and `FF /6` for a register, `FF /6` for
memory, and `6A ib` (if the value fits) and `68 iz` for an immediate (at 64 bits a sign-extended
32-bit value). The forms default to operand size 64, so `row` gives them no `REX.W`. -/
def pushRows (val : Val) (w : Width) (src : Operand w) : List Row :=
  if !(w == .W64 || w == .W16) then [] else
  match src with
  | .regOrMem (.reg r) => [row64 w .PUSH_GPRv_50_0 [.ofOpReg r], row64 w .PUSH_GPRv_FFr6 [.ofRm (.reg r)]]
  | .regOrMem (.mem m) => [row64 w .PUSH_MEMv [.rmMem m]]
  | .imm c =>
    match immFields w (val c) with
    | none => []
    | some (short, full) =>
      short.toList.map (fun bs => row64 w .PUSH_IMMb [.imm bs]) ++ [row64 w .PUSH_IMMz [.imm full]]

/-- The rows for `pop dst`, at 64 or 16 bits: `58+r` and `8F /0` for a register, `8F /0` for
memory. -/
def popRows (w : Width) (dst : Dst w) : List Row :=
  if !(w == .W64 || w == .W16) then [] else
  match dst with
  | .reg r => [row64 w .POP_GPRv_58_0 [.ofOpReg r], row64 w .POP_GPRv_8F [.ofRm (.reg r)]]
  | .mem m => [row64 w .POP_MEMv [.rmMem m]]

/-- The rows for `jmp t` (`call` with `call`): a relative target `rel` (an offset from the end of
the instruction) as `EB cb` if it fits (not for `call`) and `E9 cd` (`E8 cd`); a register or memory
operand as `FF /4` (`FF /2`). -/
def branchRows (val : Val) (call : Bool) (t : RelRegOrMem) : List Row :=
  match t with
  | .rel c =>
    let rel := val c
    let disp := rel.toInt
    (if !call && fitsSigned 8 disp then [row0 .JMP_RELBRb_1 [.imm (leBytes 1 (disp % 256).toNat)]] else []) ++
    (if fitsSigned 32 disp then
      [row0 (if call then .CALL_NEAR_RELBRd else .JMP_RELBRd) [.imm (leBytes 4 (disp % 2 ^ 32).toNat)]]
     else [])
  | .reg r => [row64 .W64 (if call then .CALL_NEAR_GPRv else .JMP_GPRv) [.ofRm (.reg r)]]
  | .mem m => [row64 .W64 (if call then .CALL_NEAR_MEMv else .JMP_MEMv) [.rmMem m]]

/-- The form of `movs` (`stos` if not `movs`) at width `w`, with `rep` if `rep`. Each form fixes its
operand size; the word and doubleword forms are those valid only in 64-bit mode, which raise #UD
under `REX.W`. -/
def stringForm (movs rep : Bool) (w : Width) : FormName :=
  match movs, rep, w with
  | true, false, .W8 => .MOVSB | true, false, .W16 => .MOVSW_2
  | true, false, .W32 => .MOVSD_2 | true, false, .W64 => .MOVSQ
  | true, true, .W8 => .REP_MOVSB_0 | true, true, .W16 => .REP_MOVSW_2
  | true, true, .W32 => .REP_MOVSD_2 | true, true, .W64 => .REP_MOVSQ_0
  | false, false, .W8 => .STOSB | false, false, .W16 => .STOSW_2
  | false, false, .W32 => .STOSD_2 | false, false, .W64 => .STOSQ
  | false, true, .W8 => .REP_STOSB_0 | false, true, .W16 => .REP_STOSW_2
  | false, true, .W32 => .REP_STOSD_2 | false, true, .W64 => .REP_STOSQ_0

/-- The row for `movs` (`stos` if not `movs`) at width `w`, with `rep` if `rep`: `A4`/`A5`
(`AA`/`AB`), with `66` for 16 bits and `REX.W` for 64; the `rep` forms have a mandatory `F3`. -/
def stringRows (movs rep : Bool) (w : Width) : List Row :=
  let form := stringForm movs rep w
  [if rep then (row w form []).withRep .f3 else row w form []]

/-- The offset of label `l` from the end of the instruction, as a constant. -/
def relTo (l : Label) : ConstExpr := .sub (.label l) .after_current_instruction

/-- Whether `op` is a VEX or EVEX instruction (Kraken's `v` constructors), which has no legacy
encoding: its rows are `vexRow`s. -/
def _root_.Kraken.X64.AvxOperation.vex {w} : AvxOperation w → Bool
  | .vmovups .. | .vmovdqu .. | .vmovIn .. | .vmovOut .. | .vmovq .. | .vzeroupper | .vmovdqu32 ..
  | .vmovdqa32 .. | .vpadd .. | .vpror .. | .vpsrl .. | .vpternlog .. | .vmovaps .. | .vmovdqa ..
  | .vpshufb .. | .vshufps .. | .vpermi2 .. | .vinserti64x4 .. | .vpsll .. | .vpand .. | .vpandn ..
  | .vpor .. | .vpxor .. | .vpunpckl .. | .vpunpckh .. | .vperm2i128 .. | .vpcmpeq .. | .vperm ..
  | .vpclmulqdq .. => true
  | _ => false

/-- Whether `op` is a VEX instruction (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`, and the BMI1 and
BMI2 bit operations), which has no legacy encoding: its rows are `vexRow`s. -/
def _root_.Kraken.X64.Operation.vex {w} : Operation w → Bool
  | .mulx .. | .rorx .. | .shlx .. | .shrx .. | .sarx .. => true
  | .andn .. | .bextr .. | .blsi .. | .blsmsk .. | .blsr .. | .bzhi .. | .pdep .. | .pext .. => true
  | _ => false

/-- Whether `i` is encoded with legacy prefixes (not VEX or EVEX). -/
def _root_.Kraken.X64.Instr.legacy : Instr → Bool
  | .avx _ _ op => !op.vex
  | .regular _ _ op => !op.vex

/-! Kraken's generalized vector operations take the lane width as an argument. -/

/-- The forms of a packed logical shift at one lane width (`psllw` ... `vpsrlq`): SSE2 by an
immediate (`66 0F 71/72/73 /6 ib` left, `/2 ib` right), by an xmm register or by memory
(`66 0F F1/F2/F3 /r` left, `D1/D2/D3 /r` right); the same in VEX at 128 and 256 bits (an xmm and a
ymm form each); and in EVEX at every vector length (`byWidth`), where an immediate count may also
shift a memory source (`evexImmMem`). With an immediate the destination is in `VEX.vvvv` and the
source in `ModRM.r/m`; with a register or memory count the destination is in `ModRM.reg`, the source
in `VEX.vvvv` and the count (always 128 bits) in `ModRM.r/m`. -/
structure PShift where
  sseImm : FormName
  sseReg : FormName
  sseMem : FormName
  vexImm : FormName × FormName
  vexReg : FormName × FormName
  vexMem : FormName × FormName
  evexImm : AvxWidth → FormName
  evexImmMem : AvxWidth → FormName
  evexReg : AvxWidth → FormName
  evexMem : AvxWidth → FormName

/-- The forms of a packed logical shift left (`left`) or right at lane width `n`: none for bytes,
which have no SSE, VEX or EVEX encoding that GNU as emits (the spec's `VPSLLB`/`VPSRLB` are
AVX10.2's byte shifts, which the toolchain does not assemble). -/
def pshiftForms : Bool → Width → Option PShift
  | true, .W16 => some
    { sseImm := .PSLLW_XMMdq_IMMb, sseReg := .PSLLW_XMMdq_XMMdq, sseMem := .PSLLW_XMMdq_MEMdq,
      vexImm := (.VPSLLW_XMMdq_XMMdq_IMMb, .VPSLLW_YMMqq_YMMqq_IMMb),
      vexReg := (.VPSLLW_XMMdq_XMMdq_XMMdq, .VPSLLW_YMMqq_YMMqq_XMMq),
      vexMem := (.VPSLLW_XMMdq_XMMdq_MEMdq, .VPSLLW_YMMqq_YMMqq_MEMdq),
      evexImm := byWidth .VPSLLW_XMMu16_MASKmskw_XMMu16_IMM8_AVX512_MASK .VPSLLW_YMMu16_MASKmskw_YMMu16_IMM8_AVX512_MASK .VPSLLW_ZMMu16_MASKmskw_ZMMu16_IMM8_AVX512_MASK,
      evexImmMem := byWidth .VPSLLW_XMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK .VPSLLW_YMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK .VPSLLW_ZMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK,
      evexReg := byWidth .VPSLLW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK .VPSLLW_YMMu16_MASKmskw_YMMu16_XMMu16_AVX512_MASK .VPSLLW_ZMMu16_MASKmskw_ZMMu16_XMMu16_AVX512_MASK,
      evexMem := byWidth .VPSLLW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK .VPSLLW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPSLLW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK }
  | true, .W32 => some
    { sseImm := .PSLLD_XMMdq_IMMb, sseReg := .PSLLD_XMMdq_XMMdq, sseMem := .PSLLD_XMMdq_MEMdq,
      vexImm := (.VPSLLD_XMMdq_XMMdq_IMMb, .VPSLLD_YMMqq_YMMqq_IMMb),
      vexReg := (.VPSLLD_XMMdq_XMMdq_XMMdq, .VPSLLD_YMMqq_YMMqq_XMMq),
      vexMem := (.VPSLLD_XMMdq_XMMdq_MEMdq, .VPSLLD_YMMqq_YMMqq_MEMdq),
      evexImm := byWidth .VPSLLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK .VPSLLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK .VPSLLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK,
      evexImmMem := byWidth .VPSLLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPSLLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPSLLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK,
      evexReg := byWidth .VPSLLD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK .VPSLLD_YMMu32_MASKmskw_YMMu32_XMMu32_AVX512_MASK .VPSLLD_ZMMu32_MASKmskw_ZMMu32_XMMu32_AVX512_MASK,
      evexMem := byWidth .VPSLLD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK .VPSLLD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPSLLD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK }
  | true, .W64 => some
    { sseImm := .PSLLQ_XMMdq_IMMb, sseReg := .PSLLQ_XMMdq_XMMdq, sseMem := .PSLLQ_XMMdq_MEMdq,
      vexImm := (.VPSLLQ_XMMdq_XMMdq_IMMb, .VPSLLQ_YMMqq_YMMqq_IMMb),
      vexReg := (.VPSLLQ_XMMdq_XMMdq_XMMdq, .VPSLLQ_YMMqq_YMMqq_XMMq),
      vexMem := (.VPSLLQ_XMMdq_XMMdq_MEMdq, .VPSLLQ_YMMqq_YMMqq_MEMdq),
      evexImm := byWidth .VPSLLQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK .VPSLLQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK .VPSLLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK,
      evexImmMem := byWidth .VPSLLQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK .VPSLLQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK .VPSLLQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK,
      evexReg := byWidth .VPSLLQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK .VPSLLQ_YMMu64_MASKmskw_YMMu64_XMMu64_AVX512_MASK .VPSLLQ_ZMMu64_MASKmskw_ZMMu64_XMMu64_AVX512_MASK,
      evexMem := byWidth .VPSLLQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK .VPSLLQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPSLLQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK }
  | false, .W16 => some
    { sseImm := .PSRLW_XMMdq_IMMb, sseReg := .PSRLW_XMMdq_XMMdq, sseMem := .PSRLW_XMMdq_MEMdq,
      vexImm := (.VPSRLW_XMMdq_XMMdq_IMMb, .VPSRLW_YMMqq_YMMqq_IMMb),
      vexReg := (.VPSRLW_XMMdq_XMMdq_XMMdq, .VPSRLW_YMMqq_YMMqq_XMMq),
      vexMem := (.VPSRLW_XMMdq_XMMdq_MEMdq, .VPSRLW_YMMqq_YMMqq_MEMdq),
      evexImm := byWidth .VPSRLW_XMMu16_MASKmskw_XMMu16_IMM8_AVX512_MASK .VPSRLW_YMMu16_MASKmskw_YMMu16_IMM8_AVX512_MASK .VPSRLW_ZMMu16_MASKmskw_ZMMu16_IMM8_AVX512_MASK,
      evexImmMem := byWidth .VPSRLW_XMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK .VPSRLW_YMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK .VPSRLW_ZMMu16_MASKmskw_MEMu16_IMM8_AVX512_MASK,
      evexReg := byWidth .VPSRLW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK .VPSRLW_YMMu16_MASKmskw_YMMu16_XMMu16_AVX512_MASK .VPSRLW_ZMMu16_MASKmskw_ZMMu16_XMMu16_AVX512_MASK,
      evexMem := byWidth .VPSRLW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK .VPSRLW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPSRLW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK }
  | false, .W32 => some
    { sseImm := .PSRLD_XMMdq_IMMb, sseReg := .PSRLD_XMMdq_XMMdq, sseMem := .PSRLD_XMMdq_MEMdq,
      vexImm := (.VPSRLD_XMMdq_XMMdq_IMMb, .VPSRLD_YMMqq_YMMqq_IMMb),
      vexReg := (.VPSRLD_XMMdq_XMMdq_XMMdq, .VPSRLD_YMMqq_YMMqq_XMMq),
      vexMem := (.VPSRLD_XMMdq_XMMdq_MEMdq, .VPSRLD_YMMqq_YMMqq_MEMdq),
      evexImm := byWidth .VPSRLD_XMMu32_MASKmskw_XMMu32_IMM8_AVX512_MASK .VPSRLD_YMMu32_MASKmskw_YMMu32_IMM8_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_ZMMu32_IMM8_AVX512_MASK,
      evexImmMem := byWidth .VPSRLD_XMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPSRLD_YMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_MEMu32_IMM8_AVX512_MASK,
      evexReg := byWidth .VPSRLD_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK .VPSRLD_YMMu32_MASKmskw_YMMu32_XMMu32_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_ZMMu32_XMMu32_AVX512_MASK,
      evexMem := byWidth .VPSRLD_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK .VPSRLD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPSRLD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK }
  | false, .W64 => some
    { sseImm := .PSRLQ_XMMdq_IMMb, sseReg := .PSRLQ_XMMdq_XMMdq, sseMem := .PSRLQ_XMMdq_MEMdq,
      vexImm := (.VPSRLQ_XMMdq_XMMdq_IMMb, .VPSRLQ_YMMqq_YMMqq_IMMb),
      vexReg := (.VPSRLQ_XMMdq_XMMdq_XMMdq, .VPSRLQ_YMMqq_YMMqq_XMMq),
      vexMem := (.VPSRLQ_XMMdq_XMMdq_MEMdq, .VPSRLQ_YMMqq_YMMqq_MEMdq),
      evexImm := byWidth .VPSRLQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK .VPSRLQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK .VPSRLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK,
      evexImmMem := byWidth .VPSRLQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK .VPSRLQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK .VPSRLQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK,
      evexReg := byWidth .VPSRLQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK .VPSRLQ_YMMu64_MASKmskw_YMMu64_XMMu64_AVX512_MASK .VPSRLQ_ZMMu64_MASKmskw_ZMMu64_XMMu64_AVX512_MASK,
      evexMem := byWidth .VPSRLQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK .VPSRLQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPSRLQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK }
  | _, .W8 => none

/-- The legacy SSE2 rows of `psll n`/`psrl n dst, count` (forms `f`): `xmm0`..`xmm15`, the count an
8-bit immediate, an xmm register or a 128-bit memory operand. -/
def sseShiftRows (f : PShift) (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxShiftCount → List Row
  | .W128, .avx (.xmm d), .imm8 c =>
    match imm8Place val c with
    | some i => if d.num < 16 then [row0 f.sseImm [.rmReg d.num false false, i]] else []
    | none => []
  | .W128, .avx (.xmm d), .regOrMem (.avx (.xmm s)) =>
    if d.num < 16 ∧ s.num < 16 then [row0 f.sseReg [.reg d.num false false, .rmReg s.num false false]] else []
  | .W128, .avx (.xmm d), .regOrMem (.mem m) =>
    if d.num < 16 then [row0 f.sseMem [.reg d.num false false, .rmMem m]] else []
  | _, _, _ => []

/-- The VEX row of a packed shift with destination register `d` and source register `s` (both 0 to
15), by count `c`: form `imm` (`d` in `VEX.vvvv`, `s` in `ModRM.r/m`), `reg` or `mem` (`d` in
`ModRM.reg`, `s` in `VEX.vvvv`, the count in `ModRM.r/m`). -/
def vexShiftRow (imm reg mem : FormName) (val : Val) (d s : Nat) : AvxShiftCount → List Row
  | .imm8 c =>
    match imm8Place val c with
    | some i => [vexRow imm d [.rmReg s false false, i]]
    | none => []
  | .regOrMem (.avx (.xmm x)) => if x.num < 16 then [vexRow reg s [.reg d false false, .rmReg x.num false false]] else []
  | .regOrMem (.mem m) => [vexRow mem s [.reg d false false, .rmMem m]]

/-- The VEX rows of `vpsll n`/`vpsrl n dst, src, count` (forms `f`), xmm or ymm. -/
def vexShiftRows (f : PShift) (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxShiftCount → List Row
  | .W128, .avx (.xmm d), .avx (.xmm s), c => vexShiftRow f.vexImm.1 f.vexReg.1 f.vexMem.1 val d.num s.num c
  | .W256, .avx (.ymm d), .avx (.ymm s), c => vexShiftRow f.vexImm.2 f.vexReg.2 f.vexMem.2 val d.num s.num c
  | _, _, _, _ => []

/-- The EVEX rows of `vpsll n`/`vpsrl n dst, src, count` (forms `f`), any of the 32 registers at
every vector length: by an immediate from a register or memory source, or by an xmm register or a
128-bit memory count (compressed displacement 16, `Place.evexMem`). -/
def evexShiftRows (f : PShift) (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxShiftCount → List Row
  | aw, .avx d, .avx s, .imm8 c =>
    match imm8Place val c with
    | some i => [evexRow (f.evexImm aw) d.base.num [.rmReg s.base.num false false, i]]
    | none => []
  | aw, .avx d, .mem m, .imm8 c =>
    match imm8Place val c with
    | some i => [evexRow (f.evexImmMem aw) d.base.num [.evexMem (f.evexImmMem aw) m, i]]
    | none => []
  | aw, .avx d, .avx s, .regOrMem (.avx x) =>
    [evexRow (f.evexReg aw) s.base.num [.reg d.base.num false false, .rmReg x.base.num false false]]
  | aw, .avx d, .avx s, .regOrMem (.mem m) =>
    [evexRow (f.evexMem aw) s.base.num [.reg d.base.num false false, .evexMem (f.evexMem aw) m]]
  | _, _, _, _ => []

/-- The shapes of a packed shift VEX encodes: xmm or ymm registers 0 to 15, the count an immediate,
one of `xmm0`..`xmm15` or memory. -/
def vshiftVexShape : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxShiftCount → Bool
  | .W128, .avx (.xmm d), .avx (.xmm s), c | .W256, .avx (.ymm d), .avx (.ymm s), c =>
    d.num < 16 && s.num < 16 && (match c with | .regOrMem (.avx (.xmm x)) => x.num < 16 | _ => true)
  | _, _, _, _ => false

/-- The rows of `vpsll n`/`vpsrl n dst, src, count` (forms `f`): its VEX row in the shapes VEX
reaches, the encoding assemblers emit there, and its EVEX row elsewhere (zmm, a register from 16 to
31, or a memory source). -/
def vshiftRows (f : PShift) (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (c : AvxShiftCount) : List Row :=
  if vshiftVexShape aw dst src c then vexShiftRows f val aw dst src c else evexShiftRows f val aw dst src c

/-- The rows of `psll n dst, count` (`left`) or `psrl n dst, count`. -/
def psShiftRows (left : Bool) (val : Val) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (c : AvxShiftCount) :
    List Row :=
  match pshiftForms left n with
  | some f => sseShiftRows f val aw dst c
  | none => []

/-- The rows of `vpsll n dst, src, count`. -/
def vpsllRows (val : Val) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : AvxShiftCount) :
    List Row :=
  match pshiftForms true n with
  | some f => vshiftRows f val aw dst src c
  | none => []

/-- The rows of AVX-512 `vprorq dst, src, imm8` (`EVEX.128/256/512.66.0F.W1 72 /0 ib`, interim spec
`bugfinders/KrakenSDM/interim/VPRORQ.xml`): as `vprordRows`. -/
def vprorqRows (val : Val) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → List Row
  | aw, .avx d, .avx s, c =>
    match imm8Place val c with
    | some i => [evexRow (byWidth .VPRORQ_XMMu64_MASKmskw_XMMu64_IMM8_AVX512_MASK
        .VPRORQ_YMMu64_MASKmskw_YMMu64_IMM8_AVX512_MASK .VPRORQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512_MASK aw)
        d.base.num [.rmReg s.base.num false false, i]]
    | none => []
  | aw, .avx d, .mem m, c =>
    let form := byWidth .VPRORQ_XMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK
      .VPRORQ_YMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK .VPRORQ_ZMMu64_MASKmskw_MEMu64_IMM8_AVX512_MASK aw
    match imm8Place val c with
    | some i => [evexRow form d.base.num [.evexMem form m, i]]
    | none => []
  | _, _, _, _ => []

/-! `padd` and `vpadd` have rows at every lane width. -/

/-- The rows of `padd n dst, src`: SSE2 `paddb`, `paddw`, `paddd`, `paddq` (`66 0F FC`/`FD`/`FE`/`D4
/r`), for `xmm0`..`xmm15`; `paddd`'s are `padddRows`. -/
def paddRows : Width → (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W8, aw, dst, src => psRows .PADDB_XMMdq_XMMdq .PADDB_XMMdq_MEMdq aw dst src
  | .W16, aw, dst, src => psRows .PADDW_XMMdq_XMMdq .PADDW_XMMdq_MEMdq aw dst src
  | .W32, aw, dst, src => padddRows aw dst src
  | .W64, aw, dst, src => psRows .PADDQ_XMMdq_XMMdq .PADDQ_XMMdq_MEMdq aw dst src

/-- The rows of `pcmpeq n dst, src`: SSE2 `pcmpeqb`, `pcmpeqw`, `pcmpeqd` (`66 0F 74`/`75`/`76 /r`)
and SSE4.1 `pcmpeqq` (`66 0F 38 29 /r`), for `xmm0`..`xmm15`. -/
def pcmpeqRows : Width → (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W8, aw, dst, src => psRows .PCMPEQB_XMMdq_XMMdq .PCMPEQB_XMMdq_MEMdq aw dst src
  | .W16, aw, dst, src => psRows .PCMPEQW_XMMdq_XMMdq .PCMPEQW_XMMdq_MEMdq aw dst src
  | .W32, aw, dst, src => psRows .PCMPEQD_XMMdq_XMMdq .PCMPEQD_XMMdq_MEMdq aw dst src
  | .W64, aw, dst, src => psRows .PCMPEQQ_XMMdq_XMMdq .PCMPEQQ_XMMdq_MEMdq aw dst src

/-- `vpaddb dst, src1, src2` (`VEX.128/256.66.0F.WIG FC /r`, `EVEX.128/256/512.66.0F.WIG FC /r`;
the EVEX forms need AVX512BW, which the spec does not check). -/
def Avx3Forms.vpaddb : Avx3Forms where
  vex
    | .W128 => some (.VPADDB_XMMdq_XMMdq_XMMdq, .VPADDB_XMMdq_XMMdq_MEMdq)
    | .W256 => some (.VPADDB_YMMqq_YMMqq_YMMqq, .VPADDB_YMMqq_YMMqq_MEMqq)
    | .W512 => none
  evexRR := byWidth .VPADDB_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK
    .VPADDB_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK .VPADDB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK
  evexRM := byWidth .VPADDB_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK
    .VPADDB_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK .VPADDB_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK

/-- `vpaddw dst, src1, src2` (`VEX.128/256.66.0F.WIG FD /r`, `EVEX.128/256/512.66.0F.WIG FD /r`;
the EVEX forms need AVX512BW, which the spec does not check). -/
def Avx3Forms.vpaddw : Avx3Forms where
  vex
    | .W128 => some (.VPADDW_XMMdq_XMMdq_XMMdq, .VPADDW_XMMdq_XMMdq_MEMdq)
    | .W256 => some (.VPADDW_YMMqq_YMMqq_YMMqq, .VPADDW_YMMqq_YMMqq_MEMqq)
    | .W512 => none
  evexRR := byWidth .VPADDW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK
    .VPADDW_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK .VPADDW_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK
  evexRM := byWidth .VPADDW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK
    .VPADDW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPADDW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK

/-- `vpaddq dst, src1, src2` (`VEX.128/256.66.0F.WIG D4 /r`, `EVEX.128/256/512.66.0F.W1 D4 /r`). -/
def Avx3Forms.vpaddq : Avx3Forms where
  vex
    | .W128 => some (.VPADDQ_XMMdq_XMMdq_XMMdq, .VPADDQ_XMMdq_XMMdq_MEMdq)
    | .W256 => some (.VPADDQ_YMMqq_YMMqq_YMMqq, .VPADDQ_YMMqq_YMMqq_MEMqq)
    | .W512 => none
  evexRR := byWidth .VPADDQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK
    .VPADDQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK .VPADDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK
  evexRM := byWidth .VPADDQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK
    .VPADDQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPADDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK

/-- The rows of `vpadd n dst, src1, src2`: VEX where VEX reaches, EVEX elsewhere (`avx3Rows`);
`vpaddd`'s are `vpadddRows`. -/
def vpaddRows : Width → (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row
  | .W8, aw, dst, a, b => avx3Rows .vpaddb [] aw dst a b
  | .W16, aw, dst, a, b => avx3Rows .vpaddw [] aw dst a b
  | .W32, aw, dst, a, b => vpadddRows aw dst a b
  | .W64, aw, dst, a, b => avx3Rows .vpaddq [] aw dst a b

/-- The VEX forms of a vector instruction `dst, src1, src2` that has no EVEX form (`vpand`,
`vpandn`, `vpor`, `vpxor`: AVX-512 has only `vpandd`/`vpandq` and so on, and assemblers reject
`vpand` on zmm or on a register from 16 to 31): register and memory forms on xmm and on ymm. -/
structure Vex3Forms where
  rr128 : FormName
  rm128 : FormName
  rr256 : FormName
  rm256 : FormName

/-- The rows of `dst, src1, src2` with VEX-only forms `F`, laid out as `vpaddd`'s VEX rows
(`vpadddVexRows`): xmm or ymm registers 0 to 15, the second source also memory. -/
def vex3Rows (F : Vex3Forms) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), .avx (.xmm a), .avx (.xmm b) =>
    if d.num < 16 ∧ a.num < 16 ∧ b.num < 16 then
      [vexRow F.rr128 a.num [.reg d.num false false, .rmReg b.num false false]]
    else []
  | .W128, .avx (.xmm d), .avx (.xmm a), .mem m =>
    if d.num < 16 ∧ a.num < 16 then [vexRow F.rm128 a.num [.reg d.num false false, .rmMem m]] else []
  | .W256, .avx (.ymm d), .avx (.ymm a), .avx (.ymm b) =>
    if d.num < 16 ∧ a.num < 16 ∧ b.num < 16 then
      [vexRow F.rr256 a.num [.reg d.num false false, .rmReg b.num false false]]
    else []
  | .W256, .avx (.ymm d), .avx (.ymm a), .mem m =>
    if d.num < 16 ∧ a.num < 16 then [vexRow F.rm256 a.num [.reg d.num false false, .rmMem m]] else []
  | _, _, _, _ => []

/-- AVX2 `vpand` (`VEX.128/256.66.0F.WIG DB /r`). -/
def Vex3Forms.vpand : Vex3Forms :=
  ⟨.VPAND_XMMdq_XMMdq_XMMdq, .VPAND_XMMdq_XMMdq_MEMdq, .VPAND_YMMqq_YMMqq_YMMqq, .VPAND_YMMqq_YMMqq_MEMqq⟩
/-- AVX2 `vpandn` (`VEX.128/256.66.0F.WIG DF /r`): `dst := ~src1 & src2`. -/
def Vex3Forms.vpandn : Vex3Forms :=
  ⟨.VPANDN_XMMdq_XMMdq_XMMdq, .VPANDN_XMMdq_XMMdq_MEMdq, .VPANDN_YMMqq_YMMqq_YMMqq, .VPANDN_YMMqq_YMMqq_MEMqq⟩
/-- AVX2 `vpor` (`VEX.128/256.66.0F.WIG EB /r`). -/
def Vex3Forms.vpor : Vex3Forms :=
  ⟨.VPOR_XMMdq_XMMdq_XMMdq, .VPOR_XMMdq_XMMdq_MEMdq, .VPOR_YMMqq_YMMqq_YMMqq, .VPOR_YMMqq_YMMqq_MEMqq⟩
/-- AVX2 `vpxor` (`VEX.128/256.66.0F.WIG EF /r`). -/
def Vex3Forms.vpxor : Vex3Forms :=
  ⟨.VPXOR_XMMdq_XMMdq_XMMdq, .VPXOR_XMMdq_XMMdq_MEMdq, .VPXOR_YMMqq_YMMqq_YMMqq, .VPXOR_YMMqq_YMMqq_MEMqq⟩

/-- The VEX forms of `vpcmpeq n` (`VEX.128/256.66.0F.WIG 74`/`75`/`76 /r`, `VEX.128/256.66.0F38.WIG
29 /r` for quadwords; the ymm forms are AVX2). VEX only: the EVEX `vpcmpeq*` write a mask register,
which Kraken's vector destination is not. -/
def Vex3Forms.vpcmpeq : Width → Vex3Forms
  | .W8 => ⟨.VPCMPEQB_XMMdq_XMMdq_XMMdq, .VPCMPEQB_XMMdq_XMMdq_MEMdq, .VPCMPEQB_YMMqq_YMMqq_YMMqq,
      .VPCMPEQB_YMMqq_YMMqq_MEMqq⟩
  | .W16 => ⟨.VPCMPEQW_XMMdq_XMMdq_XMMdq, .VPCMPEQW_XMMdq_XMMdq_MEMdq, .VPCMPEQW_YMMqq_YMMqq_YMMqq,
      .VPCMPEQW_YMMqq_YMMqq_MEMqq⟩
  | .W32 => ⟨.VPCMPEQD_XMMdq_XMMdq_XMMdq, .VPCMPEQD_XMMdq_XMMdq_MEMdq, .VPCMPEQD_YMMqq_YMMqq_YMMqq,
      .VPCMPEQD_YMMqq_YMMqq_MEMqq⟩
  | .W64 => ⟨.VPCMPEQQ_XMMdq_XMMdq_XMMdq, .VPCMPEQQ_XMMdq_XMMdq_MEMdq, .VPCMPEQQ_YMMqq_YMMqq_YMMqq,
      .VPCMPEQQ_YMMqq_YMMqq_MEMqq⟩

/-- The rows of `vpror n dst, src, imm8`: `vprord`'s (`vprordRows`) for 32-bit lanes, `vprorq`'s
(`vprorqRows`) for 64; byte and word lanes have no encoding. -/
def vprorRows (val : Val) : Width → (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → ConstExpr → List Row
  | .W32, aw, dst, src, c => vprordRows val aw dst src c
  | .W64, aw, dst, src, c => vprorqRows val aw dst src c
  | _, _, _, _, _ => []

/-- The rows of `vpsrl n dst, src, count`: `vpsrld`'s by an immediate (`vpsrldRows`) for 32-bit
lanes by an immediate, otherwise `vshiftRows` (the same forms in that case). -/
def vpsrlRows (val : Val) : Width → (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxShiftCount → List Row
  | .W32, aw, dst, src, .imm8 c => vpsrldRows val aw dst src c
  | n, aw, dst, src, c =>
    match pshiftForms false n with
    | some f => vshiftRows f val aw dst src c
    | none => []

/-- `vpermi2w dst, src1, src2` (`EVEX.128/256/512.66.0F38.W1 75 /r`, AVX512BW), as `vpermi2d`. -/
def Avx3Forms.vpermi2w : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMI2W_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK
    .VPERMI2W_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK .VPERMI2W_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK
  evexRM := byWidth .VPERMI2W_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK
    .VPERMI2W_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPERMI2W_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK

/-- `vpermi2b dst, src1, src2` (`EVEX.128/256/512.66.0F38.W0 75 /r`, AVX512_VBMI), as `vpermi2d`. -/
def Avx3Forms.vpermi2b : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMI2B_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK
    .VPERMI2B_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK .VPERMI2B_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK
  evexRM := byWidth .VPERMI2B_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK
    .VPERMI2B_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK .VPERMI2B_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK

/-- The rows of `vpermi2 n dst, src1, src2`: `vpermi2b`'s, `vpermi2w`'s, `vpermi2d`'s or
`vpermi2q`'s for 8-, 16-, 32- or 64-bit lanes (all EVEX). -/
def vpermi2Rows : Width → (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row
  | .W8, aw, dst, a, b => avx3Rows .vpermi2b [] aw dst a b
  | .W16, aw, dst, a, b => avx3Rows .vpermi2w [] aw dst a b
  | .W32, aw, dst, a, b => avx3Rows .vpermi2d [] aw dst a b
  | .W64, aw, dst, a, b => avx3Rows .vpermi2q [] aw dst a b

/-- AVX2 `vpermd dst, src1, src2` (`VEX.256.66.0F38.W0 36 /r`) and AVX-512 `vpermd`
(`EVEX.256/512.66.0F38.W0 36 /r`): `src1` holds the indices, `src2` the table. There is no xmm
form: `vpermRows` gives no row at `.W128`, so the `.W128` entries here are never used. -/
def Avx3Forms.vpermd : Avx3Forms where
  vex
    | .W256 => some (.VPERMD_YMMqq_YMMqq_YMMqq, .VPERMD_YMMqq_YMMqq_MEMqq)
    | _ => none
  evexRR := byWidth .VPERMD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK
    .VPERMD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK .VPERMD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK
  evexRM := byWidth .VPERMD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK
    .VPERMD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPERMD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK

/-- AVX-512 `vpermq dst, src1, src2` with a vector of indices (`EVEX.256/512.66.0F38.W1 36 /r`), as
`vpermd`. The VEX `vpermq` takes an immediate instead (a different instruction), and the spec's VEX
forms with a vector of indices are AVX10's, which assemblers do not emit. No xmm form either. -/
def Avx3Forms.vpermq : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK
    .VPERMQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK .VPERMQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK
  evexRM := byWidth .VPERMQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK
    .VPERMQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPERMQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK

/-- AVX-512 `vpermw dst, src1, src2` (`EVEX.128/256/512.66.0F38.W1 8D /r`, AVX512BW), as `vpermd`
(the spec's VEX forms are AVX10's). -/
def Avx3Forms.vpermw : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK
    .VPERMW_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK .VPERMW_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK
  evexRM := byWidth .VPERMW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK
    .VPERMW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPERMW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK

/-- AVX-512 `vpermb dst, src1, src2` (`EVEX.128/256/512.66.0F38.W0 8D /r`, AVX512_VBMI), as
`vpermw`. -/
def Avx3Forms.vpermb : Avx3Forms where
  vex _ := none
  evexRR := byWidth .VPERMB_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK
    .VPERMB_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK .VPERMB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK
  evexRM := byWidth .VPERMB_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK
    .VPERMB_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK .VPERMB_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK

/-- The forms of `vperm n`: `vpermb`, `vpermw`, `vpermd` or `vpermq` for 8-, 16-, 32- or 64-bit
lanes. -/
def vpermForms : Width → Avx3Forms
  | .W8 => .vpermb
  | .W16 => .vpermw
  | .W32 => .vpermd
  | .W64 => .vpermq

/-- The vector lengths `vperm n` has at lane width `n`: `vpermd` and `vpermq` have no xmm form. -/
def permWidth : Width → AvxWidth → Bool
  | .W32, .W128 | .W64, .W128 => false
  | _, _ => true

/-- The rows of `vperm n dst, src1, src2`: those of `vpermForms n` (`avx3Rows`), at the vector
lengths it has (`permWidth`). -/
def vpermRows (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) : List Row :=
  if permWidth n aw then avx3Rows (vpermForms n) [] aw dst a b else []

/-- The legacy SSE2 form of `punpckl n` (`high` false: `66 0F 60`/`61`/`62`/`6C /r` for
`bw`/`wd`/`dq`/`qdq`) or `punpckh n` (`high`: `66 0F 68`/`69`/`6A`/`6D /r`), with a memory source
(`mem`) or a register one. -/
def punpckForm : Bool → Width → Bool → FormName
  | false, .W8, false => .PUNPCKLBW_XMMdq_XMMq | false, .W8, true => .PUNPCKLBW_XMMdq_MEMdq
  | false, .W16, false => .PUNPCKLWD_XMMdq_XMMq | false, .W16, true => .PUNPCKLWD_XMMdq_MEMdq
  | false, .W32, false => .PUNPCKLDQ_XMMdq_XMMq | false, .W32, true => .PUNPCKLDQ_XMMdq_MEMdq
  | false, .W64, false => .PUNPCKLQDQ_XMMdq_XMMq | false, .W64, true => .PUNPCKLQDQ_XMMdq_MEMdq
  | true, .W8, false => .PUNPCKHBW_XMMdq_XMMq | true, .W8, true => .PUNPCKHBW_XMMdq_MEMdq
  | true, .W16, false => .PUNPCKHWD_XMMdq_XMMq | true, .W16, true => .PUNPCKHWD_XMMdq_MEMdq
  | true, .W32, false => .PUNPCKHDQ_XMMdq_XMMq | true, .W32, true => .PUNPCKHDQ_XMMdq_MEMdq
  | true, .W64, false => .PUNPCKHQDQ_XMMdq_XMMq | true, .W64, true => .PUNPCKHQDQ_XMMdq_MEMdq

/-- The rows of `punpckl n dst, src` (`high` false) or `punpckh n dst, src` (`high`), as `pshufb`'s
(`psRows`): `xmm0`..`xmm15`, the source also memory; the `66` is the form's mandatory prefix. -/
def punpckRows (high : Bool) (n : Width) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row :=
  psRows (punpckForm high n false) (punpckForm high n true)

/-- The forms of `vpunpckl n` (`high` false) or `vpunpckh n` (`high`): VEX
(`VEX.128/256.66.0F.WIG 60`/`61`/`62`/`6C /r`, `68`/`69`/`6A`/`6D /r` for `vpunpckh`) for xmm and
ymm, EVEX (`EVEX.128/256/512.66.0F`, `W0` for `dq`, `W1` for `qdq`, `WIG` for `bw` and `wd`, which
need AVX512BW) elsewhere. -/
def vpunpckForms : Bool → Width → Avx3Forms
  | false, .W8 => {
      vex := fun | .W128 => some (.VPUNPCKLBW_XMMdq_XMMdq_XMMdq, .VPUNPCKLBW_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKLBW_YMMqq_YMMqq_YMMqq, .VPUNPCKLBW_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKLBW_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK
        .VPUNPCKLBW_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK .VPUNPCKLBW_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK
      evexRM := byWidth .VPUNPCKLBW_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK
        .VPUNPCKLBW_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK .VPUNPCKLBW_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK }
  | false, .W16 => {
      vex := fun | .W128 => some (.VPUNPCKLWD_XMMdq_XMMdq_XMMdq, .VPUNPCKLWD_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKLWD_YMMqq_YMMqq_YMMqq, .VPUNPCKLWD_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKLWD_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK
        .VPUNPCKLWD_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK .VPUNPCKLWD_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK
      evexRM := byWidth .VPUNPCKLWD_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK
        .VPUNPCKLWD_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPUNPCKLWD_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK }
  | false, .W32 => {
      vex := fun | .W128 => some (.VPUNPCKLDQ_XMMdq_XMMdq_XMMdq, .VPUNPCKLDQ_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKLDQ_YMMqq_YMMqq_YMMqq, .VPUNPCKLDQ_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKLDQ_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK
        .VPUNPCKLDQ_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK .VPUNPCKLDQ_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK
      evexRM := byWidth .VPUNPCKLDQ_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK
        .VPUNPCKLDQ_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPUNPCKLDQ_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK }
  | false, .W64 => {
      vex := fun | .W128 => some (.VPUNPCKLQDQ_XMMdq_XMMdq_XMMdq, .VPUNPCKLQDQ_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKLQDQ_YMMqq_YMMqq_YMMqq, .VPUNPCKLQDQ_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKLQDQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK
        .VPUNPCKLQDQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK .VPUNPCKLQDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK
      evexRM := byWidth .VPUNPCKLQDQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK
        .VPUNPCKLQDQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPUNPCKLQDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK }
  | true, .W8 => {
      vex := fun | .W128 => some (.VPUNPCKHBW_XMMdq_XMMdq_XMMdq, .VPUNPCKHBW_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKHBW_YMMqq_YMMqq_YMMqq, .VPUNPCKHBW_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKHBW_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK
        .VPUNPCKHBW_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK .VPUNPCKHBW_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK
      evexRM := byWidth .VPUNPCKHBW_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK
        .VPUNPCKHBW_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK .VPUNPCKHBW_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK }
  | true, .W16 => {
      vex := fun | .W128 => some (.VPUNPCKHWD_XMMdq_XMMdq_XMMdq, .VPUNPCKHWD_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKHWD_YMMqq_YMMqq_YMMqq, .VPUNPCKHWD_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKHWD_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK
        .VPUNPCKHWD_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK .VPUNPCKHWD_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK
      evexRM := byWidth .VPUNPCKHWD_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK
        .VPUNPCKHWD_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK .VPUNPCKHWD_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK }
  | true, .W32 => {
      vex := fun | .W128 => some (.VPUNPCKHDQ_XMMdq_XMMdq_XMMdq, .VPUNPCKHDQ_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKHDQ_YMMqq_YMMqq_YMMqq, .VPUNPCKHDQ_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKHDQ_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK
        .VPUNPCKHDQ_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK .VPUNPCKHDQ_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK
      evexRM := byWidth .VPUNPCKHDQ_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK
        .VPUNPCKHDQ_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK .VPUNPCKHDQ_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK }
  | true, .W64 => {
      vex := fun | .W128 => some (.VPUNPCKHQDQ_XMMdq_XMMdq_XMMdq, .VPUNPCKHQDQ_XMMdq_XMMdq_MEMdq)
                 | .W256 => some (.VPUNPCKHQDQ_YMMqq_YMMqq_YMMqq, .VPUNPCKHQDQ_YMMqq_YMMqq_MEMqq)
                 | .W512 => none
      evexRR := byWidth .VPUNPCKHQDQ_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK
        .VPUNPCKHQDQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK .VPUNPCKHQDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK
      evexRM := byWidth .VPUNPCKHQDQ_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK
        .VPUNPCKHQDQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK .VPUNPCKHQDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK }

/-- The rows of `vpunpckl n dst, src1, src2` (`high` false) or `vpunpckh n` (`high`): VEX where VEX
reaches, EVEX elsewhere (`avx3Rows`). -/
def vpunpckRows (high : Bool) (n : Width) : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → List Row :=
  avx3Rows (vpunpckForms high n) []

/-- The rows of AVX2 `vperm2i128 dst, src1, src2, imm8` (`VEX.256.66.0F3A.W0 46 /r ib`): `dst` in
`ModRM.reg`, `src1` in `VEX.vvvv`, `src2` (a register or memory) in `ModRM.r/m`, ymm registers 0 to
15 only (there is no EVEX form), and an immediate that fits a byte. -/
def vperm2i128Rows (val : Val) : AvxDst .W256 → AvxRegOrMem .W256 → AvxRegOrMem .W256 → ConstExpr → List Row
  | .avx (.ymm d), .avx (.ymm a), .avx (.ymm b), c =>
    match imm8Place val c with
    | some i =>
      if d.num < 16 ∧ a.num < 16 ∧ b.num < 16 then
        [vexRow .VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb a.num [.reg d.num false false, .rmReg b.num false false, i]]
      else []
    | none => []
  | .avx (.ymm d), .avx (.ymm a), .mem m, c =>
    match imm8Place val c with
    | some i =>
      if d.num < 16 ∧ a.num < 16 then
        [vexRow .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb a.num [.reg d.num false false, .rmMem m, i]]
      else []
    | none => []
  | _, _, _, _ => []

/-- The ways the encoder knows to encode `i`, with constants valued by `val`. Empty for
instructions out of scope or with no encoding. -/
def rows (i : Instr) (val : Val) : List Row :=
  match i with
  | .regular .W64 w (.add dst src) => aluRows .add val w dst src
  | .regular .W64 w (.sub dst src) => aluRows .sub val w dst src
  | .regular .W64 w (.adc dst src) => aluRows .adc val w dst src
  | .regular .W64 w (.sbb dst src) => aluRows .sbb val w dst src
  | .regular .W64 w (.and dst src) => aluRows .and val w dst src
  | .regular .W64 w (.or dst src) => aluRows .or val w dst src
  | .regular .W64 w (.xor dst src) => aluRows .xor val w dst src
  | .regular .W64 w (.cmp a b) => aluRows .cmp val w a b
  | .regular .W64 w (.inc d) => unRows .inc w d
  | .regular .W64 w (.dec d) => unRows .dec w d
  | .regular .W64 w (.neg d) => unRows .neg w d
  | .regular .W64 w (.not d) => unRows .not w d
  | .regular .W64 w (.test a b) => testRows val w a b
  | .regular .W64 w (.mul src) => mulRows w src
  | .regular .W64 w (.imul1 src) => imul1Rows w src
  | .regular .W64 w (.div src) => divRows w src
  | .regular .W64 w (.idiv src) => idivRows w src
  | .regular .W64 w (.adcx d src) => adxRows false w d src
  | .regular .W64 w (.adox d src) => adxRows true w d src
  | .regular .W64 w (.mulx hi lo src) => mulxRows w hi lo src
  | .regular .W64 w (.shlx d src cnt) => shiftxRows .shlx w d src cnt
  | .regular .W64 w (.shrx d src cnt) => shiftxRows .shrx w d src cnt
  | .regular .W64 w (.sarx d src cnt) => shiftxRows .sarx w d src cnt
  | .regular .W64 w (.rorx d src c) => rorxRows val w d src c
  | .regular .W64 w (.andn d v src) => bmi3Rows .andn w d src v
  | .regular .W64 w (.bextr d src v) => bmi3Rows .bextr w d src v
  | .regular .W64 w (.bzhi d src v) => bmi3Rows .bzhi w d src v
  | .regular .W64 w (.pdep d v src) => bmi3Rows .pdep w d src v
  | .regular .W64 w (.pext d v src) => bmi3Rows .pext w d src v
  | .regular .W64 w (.blsi d src) => blsRows .blsi w d src
  | .regular .W64 w (.blsmsk d src) => blsRows .blsmsk w d src
  | .regular .W64 w (.blsr d src) => blsRows .blsr w d src
  | .regular .W64 w (.imul dst src1 src2) => imulRows val w dst src1 src2
  | .regular .W64 w (.mov dst src) => movRows val w dst src
  | .regular .W64 w (.movbe dst src) => movbeRows w dst src
  | .regular .W64 w (.movsx (w' := w') dst src) => movxRows true w w' dst src
  | .regular .W64 w (.movzx (w' := w') dst src) => movxRows false w w' dst src
  | .regular .W64 w (.lea dst m) => leaRows w dst m
  | .regular .W64 w (.cmovcc cc dst src) => cmovRows cc w dst src
  | .regular .W64 w (.setcc cc dst) => setRows cc w dst
  | .regular .W64 w (.bswap dst) => bswapRows w dst
  | .regular .W64 w (.tzcnt d src) => cntRows .tzcnt w d src
  | .regular .W64 w (.lzcnt d src) => cntRows .lzcnt w d src
  | .regular .W64 w (.popcnt d src) => cntRows .popcnt w d src
  | .regular .W64 w (.bsf d src) => cntRows .bsf w d src
  | .regular .W64 w (.bsr d src) => cntRows .bsr w d src
  | .regular .W64 w (.bt dst src) => btRows .bt val w dst src
  | .regular .W64 w (.bts dst src) => btRows .bts val w dst src
  | .regular .W64 w (.btr dst src) => btRows .btr val w dst src
  | .regular .W64 w (.btc dst src) => btRows .btc val w dst src
  | .regular .W64 w (.xchg dst src) => xchgRows w dst src
  | .regular .W64 _ .cld => [row0 .CLD []]
  | .regular .W64 _ .std => [row0 .STD []]
  | .regular .W64 w .cbw => cbwRows false w
  | .regular .W64 w .cwd => cbwRows true w
  | .regular .W64 w (.shld dst src count) => shldRows val w dst src count
  | .regular .W64 w (.shrd dst src count) => shrdRows val w dst src count
  | .regular .W64 w (.shl dst count) => shiftRows .shl val w dst count
  | .regular .W64 w (.shr dst count) => shiftRows .shr val w dst count
  | .regular .W64 w (.sar dst count) => shiftRows .sar val w dst count
  | .regular .W64 w (.rol dst count) => shiftRows .rol val w dst count
  | .regular .W64 w (.ror dst count) => shiftRows .ror val w dst count
  | .regular .W64 w (.rcl dst count) => shiftRows .rcl val w dst count
  | .regular .W64 w (.rcr dst count) => shiftRows .rcr val w dst count
  | .regular .W64 _ (.jcc cc l) => jccRows cc (val (relTo l))
  | .regular .W64 _ (.jrcxz l) => jrcxzRows .JRCXZ_RELBRb (val (relTo l))
  | .regular .W64 _ (.loop c l) => jrcxzRows (loopForm c) (val (relTo l))
  | .regular .W64 w (.push src) => pushRows val w src
  | .regular .W64 w (.pop dst) => popRows w dst
  | .regular .W64 _ (.jmp t) => branchRows val false t
  | .regular .W64 _ (.call t) => branchRows val true t
  | .regular .W64 _ .ret => [row64 .W64 .RET_NEAR []]
  | .regular .W64 _ .nop => [row0 .NOP_90 []]
  | .regular .W64 w (.movs rep) => stringRows true rep w
  | .regular .W64 w (.stos rep) => stringRows false rep w
  | .regular .W32 w (.movs rep) => (stringRows true rep w).map (·.withAsz true)
  | .regular .W32 w (.stos rep) => (stringRows false rep w).map (·.withAsz true)
  | .regular .W32 _ (.jrcxz l) => (jrcxzRows .JECXZ_RELBRb_1 (val (relTo l))).map (·.withAsz true)
  | .regular .W32 _ (.loop c l) => (jrcxzRows (loopForm c) (val (relTo l))).map (·.withAsz true)
  | .regular .W32 w (.inc d) => rows32 d.mem? (unRows .inc w d)
  | .regular .W32 w (.dec d) => rows32 d.mem? (unRows .dec w d)
  | .regular .W32 w (.neg d) => rows32 d.mem? (unRows .neg w d)
  | .regular .W32 w (.not d) => rows32 d.mem? (unRows .not w d)
  | .regular .W32 w (.mov dst src) => rows32 (memOf? dst src) (movRows val w dst src)
  | .regular .W32 w (.movbe dst src) => rows32 (movbeMem? dst src) (movbeRows w dst src)
  | .regular .W32 w (.movsx (w' := w') dst src) => rows32 (movxMem? dst src) (movxRows true w w' dst src)
  | .regular .W32 w (.movzx (w' := w') dst src) => rows32 (movxMem? dst src) (movxRows false w w' dst src)
  | .regular .W32 w (.lea dst m) => rows32 (some m) (leaRows w dst m)
  | .regular .W32 w (.cmovcc cc dst src) => rows32 src.mem? (cmovRows cc w dst src)
  | .regular .W32 w (.setcc cc dst) => rows32 dst.mem? (setRows cc w dst)
  | .regular .W32 w (.mul src) => rows32 src.mem? (mulRows w src)
  | .regular .W32 w (.imul1 src) => rows32 src.mem? (imul1Rows w src)
  | .regular .W32 w (.div src) => rows32 src.mem? (divRows w src)
  | .regular .W32 w (.idiv src) => rows32 src.mem? (idivRows w src)
  | .regular .W32 w (.adcx d src) => rows32 src.mem? (adxRows false w d src)
  | .regular .W32 w (.adox d src) => rows32 src.mem? (adxRows true w d src)
  | .regular .W32 w (.push src) => rows32 src.mem? (pushRows val w src)
  | .regular .W32 w (.pop dst) => rows32 dst.mem? (popRows w dst)
  | .regular .W32 _ (.jmp t) => rows32 t.mem? (branchRows val false t)
  | .regular .W32 _ (.call t) => rows32 t.mem? (branchRows val true t)
  | .regular .W32 w (.add dst src) => rows32 (memOf? dst src) (aluRows .add val w dst src)
  | .regular .W32 w (.sub dst src) => rows32 (memOf? dst src) (aluRows .sub val w dst src)
  | .regular .W32 w (.adc dst src) => rows32 (memOf? dst src) (aluRows .adc val w dst src)
  | .regular .W32 w (.sbb dst src) => rows32 (memOf? dst src) (aluRows .sbb val w dst src)
  | .regular .W32 w (.and dst src) => rows32 (memOf? dst src) (aluRows .and val w dst src)
  | .regular .W32 w (.or dst src) => rows32 (memOf? dst src) (aluRows .or val w dst src)
  | .regular .W32 w (.xor dst src) => rows32 (memOf? dst src) (aluRows .xor val w dst src)
  | .regular .W32 w (.cmp a b) => rows32 (memOf? a b) (aluRows .cmp val w a b)
  | .regular .W32 w (.test a b) => rows32 (memOf? a b) (testRows val w a b)
  | .regular .W32 w (.imul dst src1 src2) => rows32 (memOf? src1 src2) (imulRows val w dst src1 src2)
  | .regular .W32 w (.shl dst count) => rows32 dst.mem? (shiftRows .shl val w dst count)
  | .regular .W32 w (.shr dst count) => rows32 dst.mem? (shiftRows .shr val w dst count)
  | .regular .W32 w (.sar dst count) => rows32 dst.mem? (shiftRows .sar val w dst count)
  | .regular .W32 w (.rol dst count) => rows32 dst.mem? (shiftRows .rol val w dst count)
  | .regular .W32 w (.ror dst count) => rows32 dst.mem? (shiftRows .ror val w dst count)
  | .regular .W32 w (.rcl dst count) => rows32 dst.mem? (shiftRows .rcl val w dst count)
  | .regular .W32 w (.rcr dst count) => rows32 dst.mem? (shiftRows .rcr val w dst count)
  | .regular .W32 w (.shld dst src count) => rows32 dst.mem? (shldRows val w dst src count)
  | .regular .W32 w (.shrd dst src count) => rows32 dst.mem? (shrdRows val w dst src count)
  | .regular .W32 w (.tzcnt d src) => rows32 src.mem? (cntRows .tzcnt w d src)
  | .regular .W32 w (.lzcnt d src) => rows32 src.mem? (cntRows .lzcnt w d src)
  | .regular .W32 w (.popcnt d src) => rows32 src.mem? (cntRows .popcnt w d src)
  | .regular .W32 w (.bsf d src) => rows32 src.mem? (cntRows .bsf w d src)
  | .regular .W32 w (.bsr d src) => rows32 src.mem? (cntRows .bsr w d src)
  | .regular .W32 w (.bt dst src) => rows32 (memOf? dst src) (btRows .bt val w dst src)
  | .regular .W32 w (.bts dst src) => rows32 (memOf? dst src) (btRows .bts val w dst src)
  | .regular .W32 w (.btr dst src) => rows32 (memOf? dst src) (btRows .btr val w dst src)
  | .regular .W32 w (.btc dst src) => rows32 (memOf? dst src) (btRows .btc val w dst src)
  | .avx .W32 aw (.vmovdqu dst src) => rows32 (avxMem? dst src) (vmovdquRows aw dst src)
  | .regular .W32 w (.mulx hi lo src) => rows32 src.mem? (mulxRows w hi lo src)
  | .regular .W32 w (.shlx d src cnt) => rows32 src.mem? (shiftxRows .shlx w d src cnt)
  | .regular .W32 w (.shrx d src cnt) => rows32 src.mem? (shiftxRows .shrx w d src cnt)
  | .regular .W32 w (.sarx d src cnt) => rows32 src.mem? (shiftxRows .sarx w d src cnt)
  | .regular .W32 w (.rorx d src c) => rows32 src.mem? (rorxRows val w d src c)
  | .regular .W32 w (.andn d v src) => rows32 src.mem? (bmi3Rows .andn w d src v)
  | .regular .W32 w (.bextr d src v) => rows32 src.mem? (bmi3Rows .bextr w d src v)
  | .regular .W32 w (.bzhi d src v) => rows32 src.mem? (bmi3Rows .bzhi w d src v)
  | .regular .W32 w (.pdep d v src) => rows32 src.mem? (bmi3Rows .pdep w d src v)
  | .regular .W32 w (.pext d v src) => rows32 src.mem? (bmi3Rows .pext w d src v)
  | .regular .W32 w (.blsi d src) => rows32 src.mem? (blsRows .blsi w d src)
  | .regular .W32 w (.blsmsk d src) => rows32 src.mem? (blsRows .blsmsk w d src)
  | .regular .W32 w (.blsr d src) => rows32 src.mem? (blsRows .blsr w d src)
  | .avx .W32 aw (.vmovups dst src) => rows32 (avxMem? dst src) (vmovupsRows aw dst src)
  | .avx .W32 aw (.vmovaps dst src) => rows32 (avxMem? dst src) (vmovapsRows aw dst src)
  | .avx .W32 aw (.vmovdqa dst src) => rows32 (avxMem? dst src) (vmovdqaRows aw dst src)
  | .avx .W32 aw (.vmovdqu32 dst src) => rows32 (avxMem? dst src) (EvexMov.rows EvexMov.vmovdqu32 aw dst src)
  | .avx .W32 aw (.vmovdqa32 dst src) => rows32 (avxMem? dst src) (EvexMov.rows EvexMov.vmovdqa32 aw dst src)
  | .avx .W32 aw (.vpsrl n dst src c) => rows32 (vshiftMem? dst src c) (vpsrlRows val n aw dst src c)
  | .avx .W32 aw (.vpsll n dst src c) => rows32 (vshiftMem? dst src c) (vpsllRows val n aw dst src c)
  | .avx .W32 aw (.psll n dst c) => rows32 (psShiftMem? dst c) (psShiftRows true val n aw dst c)
  | .avx .W32 aw (.psrl n dst c) => rows32 (psShiftMem? dst c) (psShiftRows false val n aw dst c)
  | .avx .W64 aw (.padd n dst src) => paddRows n aw dst src
  | .avx .W64 aw (.pcmpeq n dst src) => pcmpeqRows n aw dst src
  -- SSE2 `pand`, `pandn`, `por`, `pxor` (`66 0F DB`/`DF`/`EB`/`EF /r`), and their AVX2 forms.
  | .avx .W64 aw (.pand dst src) => psRows .PAND_XMMdq_XMMdq .PAND_XMMdq_MEMdq aw dst src
  | .avx .W64 aw (.pandn dst src) => psRows .PANDN_XMMdq_XMMdq .PANDN_XMMdq_MEMdq aw dst src
  | .avx .W64 aw (.por dst src) => psRows .POR_XMMdq_XMMdq .POR_XMMdq_MEMdq aw dst src
  | .avx .W64 aw (.pxor dst src) => psRows .PXOR_XMMdq_XMMdq .PXOR_XMMdq_MEMdq aw dst src
  | .avx .W64 aw (.vpand dst a b) => vex3Rows .vpand aw dst a b
  | .avx .W64 aw (.vpandn dst a b) => vex3Rows .vpandn aw dst a b
  | .avx .W64 aw (.vpor dst a b) => vex3Rows .vpor aw dst a b
  | .avx .W64 aw (.vpxor dst a b) => vex3Rows .vpxor aw dst a b
  | .avx .W64 aw (.vpcmpeq n dst a b) => vex3Rows (.vpcmpeq n) aw dst a b
  | .avx .W64 aw (.movdqa dst src) => SseMov.movdqa.rows aw dst src
  | .avx .W64 aw (.movups dst src) => SseMov.movups.rows aw dst src
  | .avx .W64 aw (.movaps dst src) => SseMov.movaps.rows aw dst src
  | .avx .W64 aw (.movdqu dst src) => movdquRows aw dst src
  | .avx .W64 aw (.vmovdqu dst src) => vmovdquRows aw dst src
  | .avx .W64 aw (.vmovups dst src) => vmovupsRows aw dst src
  | .avx .W64 aw (.vmovaps dst src) => vmovapsRows aw dst src
  | .avx .W64 aw (.vmovdqa dst src) => vmovdqaRows aw dst src
  | .avx .W64 aw (.vmovIn n d src) => vmovInRows aw n d src
  | .avx .W64 aw (.vmovOut n dst s) => vmovOutRows aw n dst s
  | .avx .W64 aw (.movToAvx n d src) => movToAvxRows aw n d src
  | .avx .W64 aw (.movFromAvx n dst s) => movFromAvxRows aw n dst s
  | .avx .W64 aw (.vmovq d s) => vmovqRows aw d s
  | .avx .W64 aw (.vpadd n dst a b) => vpaddRows n aw dst a b
  | .avx .W64 aw (.vpsrl n dst src c) => vpsrlRows val n aw dst src c
  | .avx .W64 aw (.vpsll n dst src c) => vpsllRows val n aw dst src c
  | .avx .W64 aw (.psll n dst c) => psShiftRows true val n aw dst c
  | .avx .W64 aw (.psrl n dst c) => psShiftRows false val n aw dst c
  -- `vzeroupper` (`VEX.128.0F.WIG 77`): the same instruction at every vector width Kraken records.
  | .avx .W64 _ .vzeroupper => [vexRow .VZEROUPPER 0 []]
  | .avx .W64 aw (.vmovdqu32 dst src) => EvexMov.rows EvexMov.vmovdqu32 aw dst src
  | .avx .W64 aw (.vmovdqa32 dst src) => EvexMov.rows EvexMov.vmovdqa32 aw dst src
  | .avx .W64 aw (.vpternlog n dst a b c) => ternRows val n aw dst a b c
  | .avx .W64 aw (.vpror n dst src c) => vprorRows val n aw dst src c
  | .avx .W64 aw (.vpshufb dst a b) => avx3Rows .vpshufb [] aw dst a b
  | .avx .W64 aw (.vshufps dst a b c) => vshufpsRows val aw dst a b c
  | .avx .W64 aw (.vpclmulqdq dst a b c) => vpclmulqdqRows val aw dst a b c
  | .avx .W64 aw (.vpermi2 n dst a b) => vpermi2Rows n aw dst a b
  | .avx .W64 aw (.vperm n dst a b) => vpermRows n aw dst a b
  | .avx .W64 aw (.vpunpckl n dst a b) => vpunpckRows false n aw dst a b
  | .avx .W64 aw (.vpunpckh n dst a b) => vpunpckRows true n aw dst a b
  | .avx .W64 .W256 (.vperm2i128 dst a b c) => vperm2i128Rows val dst a b c
  | .avx .W64 aw (.punpckl n dst src) => punpckRows false n aw dst src
  | .avx .W64 aw (.punpckh n dst src) => punpckRows true n aw dst src
  | .avx .W64 aw (.vinserti64x4 dst a b c) => vinserti64x4Rows val aw dst a b c
  | .avx .W64 aw (.palignr dst src c) =>
    sseImmRows .PALIGNR_XMMdq_XMMdq_IMMb .PALIGNR_XMMdq_MEMdq_IMMb val aw dst src c
  | .avx .W64 aw (.pblendw dst src c) =>
    sseImmRows .PBLENDW_XMMdq_XMMdq_IMMb .PBLENDW_XMMdq_MEMdq_IMMb val aw dst src c
  | .avx .W64 aw (.pclmulqdq dst src c) =>
    sseImmRows .PCLMULQDQ_XMMdq_XMMdq_IMMb .PCLMULQDQ_XMMdq_MEMdq_IMMb val aw dst src c
  | .avx .W64 aw (.addps dst src) => psRows .ADDPS_XMMps_XMMps .ADDPS_XMMps_MEMps aw dst src
  | .avx .W64 aw (.subps dst src) => psRows .SUBPS_XMMps_XMMps .SUBPS_XMMps_MEMps aw dst src
  | .avx .W64 aw (.pshufd dst src c) =>
    sseImmRows .PSHUFD_XMMdq_XMMdq_IMMb .PSHUFD_XMMdq_MEMdq_IMMb val aw dst src c
  | .avx .W64 aw (.pshufb dst src) => psRows .PSHUFB_XMMdq_XMMdq .PSHUFB_XMMdq_MEMdq aw dst src
  | .avx .W64 .W128 (.sha256msg1 dst src) =>
    psRows .SHA256MSG1_XMMi32_XMMi32_SHA .SHA256MSG1_XMMi32_MEMi32_SHA .W128 dst src
  | .avx .W64 .W128 (.sha256msg2 dst src) =>
    psRows .SHA256MSG2_XMMi32_XMMi32_SHA .SHA256MSG2_XMMi32_MEMi32_SHA .W128 dst src
  | .avx .W64 .W128 (.sha256rnds2 dst src) =>
    psRows .SHA256RNDS2_XMMi32_XMMi32_SHA .SHA256RNDS2_XMMi32_MEMi32_SHA .W128 dst src
  -- Legacy SSE at a 32-bit address size: the rows at 64 bits with a `67` (`rows32`).
  | .avx .W32 aw (.padd n dst src) => rows32 (avxMem? dst src) (paddRows n aw dst src)
  | .avx .W32 aw (.pcmpeq n dst src) => rows32 (avxMem? dst src) (pcmpeqRows n aw dst src)
  | .avx .W32 aw (.pand dst src) => rows32 (avxMem? dst src) (psRows .PAND_XMMdq_XMMdq .PAND_XMMdq_MEMdq aw dst src)
  | .avx .W32 aw (.pandn dst src) => rows32 (avxMem? dst src) (psRows .PANDN_XMMdq_XMMdq .PANDN_XMMdq_MEMdq aw dst src)
  | .avx .W32 aw (.por dst src) => rows32 (avxMem? dst src) (psRows .POR_XMMdq_XMMdq .POR_XMMdq_MEMdq aw dst src)
  | .avx .W32 aw (.pxor dst src) => rows32 (avxMem? dst src) (psRows .PXOR_XMMdq_XMMdq .PXOR_XMMdq_MEMdq aw dst src)
  | .avx .W32 aw (.vpand dst a b) => rows32 (avxMem3? dst a b) (vex3Rows .vpand aw dst a b)
  | .avx .W32 aw (.vpandn dst a b) => rows32 (avxMem3? dst a b) (vex3Rows .vpandn aw dst a b)
  | .avx .W32 aw (.vpor dst a b) => rows32 (avxMem3? dst a b) (vex3Rows .vpor aw dst a b)
  | .avx .W32 aw (.vpxor dst a b) => rows32 (avxMem3? dst a b) (vex3Rows .vpxor aw dst a b)
  | .avx .W32 aw (.vpcmpeq n dst a b) => rows32 (avxMem3? dst a b) (vex3Rows (.vpcmpeq n) aw dst a b)
  | .avx .W32 aw (.movdqa dst src) => rows32 (avxMem? dst src) (SseMov.movdqa.rows aw dst src)
  | .avx .W32 aw (.movups dst src) => rows32 (avxMem? dst src) (SseMov.movups.rows aw dst src)
  | .avx .W32 aw (.movaps dst src) => rows32 (avxMem? dst src) (SseMov.movaps.rows aw dst src)
  | .avx .W32 aw (.movdqu dst src) => rows32 (avxMem? dst src) (movdquRows aw dst src)
  | .avx .W32 aw (.addps dst src) => rows32 (avxMem? dst src) (psRows .ADDPS_XMMps_XMMps .ADDPS_XMMps_MEMps aw dst src)
  | .avx .W32 aw (.subps dst src) => rows32 (avxMem? dst src) (psRows .SUBPS_XMMps_XMMps .SUBPS_XMMps_MEMps aw dst src)
  | .avx .W32 .W128 (.sha256msg1 dst src) => rows32 (avxMem? dst src) (psRows .SHA256MSG1_XMMi32_XMMi32_SHA .SHA256MSG1_XMMi32_MEMi32_SHA .W128 dst src)
  | .avx .W32 .W128 (.sha256msg2 dst src) => rows32 (avxMem? dst src) (psRows .SHA256MSG2_XMMi32_XMMi32_SHA .SHA256MSG2_XMMi32_MEMi32_SHA .W128 dst src)
  | .avx .W32 .W128 (.sha256rnds2 dst src) => rows32 (avxMem? dst src) (psRows .SHA256RNDS2_XMMi32_XMMi32_SHA .SHA256RNDS2_XMMi32_MEMi32_SHA .W128 dst src)
  | .avx .W32 aw (.pshufb dst src) => rows32 (avxMem? dst src) (psRows .PSHUFB_XMMdq_XMMdq .PSHUFB_XMMdq_MEMdq aw dst src)
  | .avx .W32 aw (.palignr dst src c) =>
    rows32 (avxMem? dst src) (sseImmRows .PALIGNR_XMMdq_XMMdq_IMMb .PALIGNR_XMMdq_MEMdq_IMMb val aw dst src c)
  | .avx .W32 aw (.pblendw dst src c) =>
    rows32 (avxMem? dst src) (sseImmRows .PBLENDW_XMMdq_XMMdq_IMMb .PBLENDW_XMMdq_MEMdq_IMMb val aw dst src c)
  | .avx .W32 aw (.pclmulqdq dst src c) =>
    rows32 (avxMem? dst src) (sseImmRows .PCLMULQDQ_XMMdq_XMMdq_IMMb .PCLMULQDQ_XMMdq_MEMdq_IMMb val aw dst src c)
  | .avx .W32 aw (.pshufd dst src c) =>
    rows32 (avxMem? dst src) (sseImmRows .PSHUFD_XMMdq_XMMdq_IMMb .PSHUFD_XMMdq_MEMdq_IMMb val aw dst src c)
  | .avx .W32 aw (.vpadd n dst a b) => rows32 (avxMem3? dst a b) (vpaddRows n aw dst a b)
  | .avx .W32 aw (.vpternlog n dst a b c) => rows32 (avxMem3? dst a b) (ternRows val n aw dst a b c)
  | .avx .W32 aw (.vpror n dst src c) => rows32 (avxMem? dst src) (vprorRows val n aw dst src c)
  | .avx .W32 aw (.vpshufb dst a b) => rows32 (avxMem3? dst a b) (avx3Rows .vpshufb [] aw dst a b)
  | .avx .W32 aw (.vshufps dst a b c) => rows32 (avxMem3? dst a b) (vshufpsRows val aw dst a b c)
  | .avx .W32 aw (.vpclmulqdq dst a b c) => rows32 (avxMem3? dst a b) (vpclmulqdqRows val aw dst a b c)
  | .avx .W32 aw (.vpermi2 n dst a b) => rows32 (avxMem3? dst a b) (vpermi2Rows n aw dst a b)
  | .avx .W32 aw (.vperm n dst a b) => rows32 (avxMem3? dst a b) (vpermRows n aw dst a b)
  | .avx .W32 aw (.vpunpckl n dst a b) => rows32 (avxMem3? dst a b) (vpunpckRows false n aw dst a b)
  | .avx .W32 aw (.vpunpckh n dst a b) => rows32 (avxMem3? dst a b) (vpunpckRows true n aw dst a b)
  | .avx .W32 .W256 (.vperm2i128 dst a b c) => rows32 (avxMem3? dst a b) (vperm2i128Rows val dst a b c)
  | .avx .W32 aw (.punpckl n dst src) => rows32 (avxMem? dst src) (punpckRows false n aw dst src)
  | .avx .W32 aw (.punpckh n dst src) => rows32 (avxMem? dst src) (punpckRows true n aw dst src)
  | .avx .W32 aw (.vinserti64x4 dst a b c) => rows32 (avxMemIns? dst a b) (vinserti64x4Rows val aw dst a b c)
  | .avx .W32 aw (.vmovIn n d src) => rows32 src.mem? (vmovInRows aw n d src)
  | .avx .W32 aw (.vmovOut n dst s) => rows32 dst.mem? (vmovOutRows aw n dst s)
  | .avx .W32 aw (.movToAvx n d src) => rows32 src.mem? (movToAvxRows aw n d src)
  | .avx .W32 aw (.movFromAvx n dst s) => rows32 dst.mem? (movFromAvxRows aw n dst s)
  | _ => []

/-- A row's encodings: with the shortest displacement, and with a 32-bit one if that differs. -/
def Row.encodings (val : Val) (r : Row) : List Enc :=
  match r.encode val false, r.encode val true with
  | some a, some b => if a.bytes == b.bytes then [a] else [a, b]
  | a, b => a.toList ++ b.toList

/-- Every encoding of `i` the encoder knows. -/
def encodings (i : Instr) (val : Val) : List Enc := (rows i val).flatMap (Row.encodings val)

/-- One encoding of `i`, if it is in scope and encodable: `choice` picks among `encodings`. -/
def encode (i : Instr) (choice : Nat) (val : Val) : Option Enc :=
  let es := encodings i val
  es[choice % es.length]?

theorem mem_of_encode {i : Instr} {choice : Nat} {val : Val} {e : Enc}
    (h : encode i choice val = some e) : e ∈ encodings i val :=
  List.mem_of_getElem? h

/-- Every encoding comes from a row of `i`, with the shortest or a 32-bit displacement. -/
theorem mem_encodings {i : Instr} {val : Val} {e : Enc} (h : e ∈ encodings i val) :
    ∃ r ∈ rows i val, ∃ wide, r.encode val wide = some e := by
  simp only [encodings, List.mem_flatMap] at h
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, hr, ?_⟩
  simp only [Row.encodings] at he
  cases h0 : r.encode val false <;> cases h1 : r.encode val true <;> simp only [h0, h1] at he
  · simp at he
  · exact ⟨true, by simp at he; simp [he, h1]⟩
  · exact ⟨false, by simp at he; simp [he, h0]⟩
  · split at he
    · exact ⟨false, by simp at he; simp [he, h0]⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨false, h0⟩
      · exact ⟨true, by simp at he; simp [he, h1]⟩

end KrakenSDM.Spec
