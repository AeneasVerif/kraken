module

public import LeanQbe.T.Amd64.Base
public import LeanQbe.T.CleanCode

/-!
# SysV x64 Frame ISA

Target-level `FrameIsa` instantiation for System V AMD64 (`x64Frame`):
* Stack pointer `rsp`, scratch `[r10, r11]`, caller-saved allocatable `[rax, rcx, rdx, rsi, rdi,
  r8, r9]`, callee-saved `[rbx, rbp, r12, r13, r14, r15]`, arg regs `[rdi, rsi, rdx, rcx, r8, r9]`,
  return regs `[rax, rdx, rcx, rsi, rdi, r8, r9]`, `raBytes := 8`, `bitWidths := [8, 16, 32, 64]`.
* `frameSize ns := 8 * ns + (if ns % 2 == 0 then 8 else 0)` (kernel-`rfl` via `==`, ensuring
  `frameSize ns % 16 = 8` so `(rsp - frameSize ns)` is 16-byte aligned at calls).
* `prologue`/`epilogue` and `slotSt`/`slotLd` use immediate operands when `< 2^31` and fall back
  to 64-bit `movabs $c, %r10` + register/indexed addressing for large frames/offsets (`≤ 2^64`).
* Unified `canonAbi`: `movzbl`/`movzwl`/`movl`/`[]` zero-extending low bits to 64 bits with
  `FlagMask.none`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64

open Kraken.X64

/-- Frame byte size for `ns` 8-byte slots, keeping `frameSize ns ≡ 8 (mod 16)` so `rsp` is
16-byte aligned at calls after the 8-byte return address is pushed. -/
def x64FrameSize (ns : Nat) : Nat :=
  8 * ns + (if ns % 2 == 0 then 8 else 0)

/-- Signed 32-bit nonnegative immediate fit (`< 2^31`), kernel-`rfl` via `Nat.blt`. -/
def x64FitsImm31 (n : Nat) : Bool :=
  Nat.blt n 0x80000000

/-- 64-bit x64 instruction constructor. -/
abbrev insI (op : Operation .W64) : Instr := .regular .W64 .W64 op

/-- 32-bit x64 instruction constructor (64-bit address size). -/
abbrev ins32I (op : Operation .W32) : Instr := .regular .W64 .W32 op

/-- `subq $c, %rsp`. -/
abbrev x64SubSpI (c : Int64) : Instr :=
  insI (.sub (.reg (q .rsp)) (.imm (.int64 c)))

/-- `subq $c, %rsp`. -/
def x64SubSpD (c : Int64) : Directive := .instr (x64SubSpI c)

/-- `addq $c, %rsp`. -/
abbrev x64AddSpI (c : Int64) : Instr :=
  insI (.add (.reg (q .rsp)) (.imm (.int64 c)))

/-- `addq $c, %rsp`. -/
def x64AddSpD (c : Int64) : Directive := .instr (x64AddSpI c)

/-- `pushq %r`. -/
abbrev x64PushI (r : Reg64) : Instr :=
  insI (.push (.reg (q r)))

/-- `pushq %r`. -/
def x64PushD (r : Reg64) : Directive := .instr (x64PushI r)

/-- `popq %r`. -/
abbrev x64PopI (r : Reg64) : Instr :=
  insI (.pop (.reg (q r)))

/-- `popq %r`. -/
def x64PopD (r : Reg64) : Directive := .instr (x64PopI r)

/-- `movabs $c, %rd` (64-bit immediate move, preserving flags). -/
abbrev x64MoviI (rd : Reg64) (c : BitVec 64) : Instr :=
  insI (.mov (.reg (q rd)) (.imm (.int64 (Int64.ofBitVec c))))

/-- `movabs $c, %rd` (64-bit immediate move, preserving flags). -/
def x64MoviD (rd : Reg64) (c : BitVec 64) : Directive := .instr (x64MoviI rd c)

/-- `[rsp + off]`. -/
abbrev x64AtSp (off : Int64) : AddrExpr :=
  { base := some (.reg .rsp), idx := none, disp := .int64 off }

/-- `[rsp + r10]`. -/
abbrev x64AtSpR10 : AddrExpr :=
  { base := some (.reg .rsp), idx := some ⟨.r10, .W8⟩ }

/-- `movq %rv, off(%rsp)`. -/
abbrev x64StSpI (rv : Reg64) (off : Int64) : Instr :=
  insI (.mov (.mem (x64AtSp off)) (.reg (q rv)))

/-- `movq %rv, off(%rsp)`. -/
def x64StSpD (rv : Reg64) (off : Int64) : Directive := .instr (x64StSpI rv off)

/-- `movq off(%rsp), %rd`. -/
abbrev x64LdSpI (rd : Reg64) (off : Int64) : Instr :=
  insI (.mov (.reg (q rd)) (.mem (x64AtSp off)))

/-- `movq off(%rsp), %rd`. -/
def x64LdSpD (rd : Reg64) (off : Int64) : Directive := .instr (x64LdSpI rd off)

/-- Internal instruction stream for `x64Prologue`. -/
def x64PrologueIns (ns : Nat) : List Instr :=
  let sz := x64FrameSize ns
  if x64FitsImm31 sz then [x64SubSpI (Int64.ofNat sz)]
  else [x64MoviI .r10 (BitVec.ofNat 64 sz), insI (.sub (.reg (q .rsp)) (.reg (q .r10)))]

/-- Allocate `x64FrameSize ns` bytes on `%rsp`. -/
def x64Prologue (ns : Nat) : List Directive × FlagMask :=
  (emitClean (x64PrologueIns ns), maskAll)

/-- Internal instruction stream for `x64Epilogue`. -/
def x64EpilogueIns (ns : Nat) : List Instr :=
  let sz := x64FrameSize ns
  if x64FitsImm31 sz then [x64AddSpI (Int64.ofNat sz)]
  else [x64MoviI .r10 (BitVec.ofNat 64 sz), insI (.add (.reg (q .rsp)) (.reg (q .r10)))]

/-- Deallocate `x64FrameSize ns` bytes on `%rsp`. -/
def x64Epilogue (ns : Nat) : List Directive × FlagMask :=
  (emitClean (x64EpilogueIns ns), maskAll)

/-- Subtract `rem` bytes from `%rsp` (`[]` when `rem = 0`). -/
def x64SubSpRemIns (rem : Nat) : List Instr :=
  if rem == 0 then []
  else if x64FitsImm31 rem then [x64SubSpI (Int64.ofNat rem)]
  else [x64MoviI .r10 (BitVec.ofNat 64 rem), insI (.sub (.reg (q .rsp)) (.reg (q .r10)))]

/-- Add `rem` bytes to `%rsp` (`[]` when `rem = 0`). -/
def x64AddSpRemIns (rem : Nat) : List Instr :=
  if rem == 0 then []
  else if x64FitsImm31 rem then [x64AddSpI (Int64.ofNat rem)]
  else [x64MoviI .r10 (BitVec.ofNat 64 rem), insI (.add (.reg (q .rsp)) (.reg (q .r10)))]

/-- Fused callee-save `pushq` + residual `%rsp` allocation (`X64-2`). -/
def x64PushPrologueIns (nslots : Nat) (saved : List Reg64) : List Instr :=
  let rem := x64FrameSize (nslots + saved.length) - 8 * saved.length
  saved.map x64PushI ++ x64SubSpRemIns rem

/-- Fused callee-save `pushq` + residual `subq` prologue (`X64-2`). -/
def x64PushPrologue (nslots : Nat) (saved : List Reg64) : List Directive × FlagMask :=
  (emitClean (x64PushPrologueIns nslots saved), maskAll)

/-- Fused residual `%rsp` deallocation + reversed `popq` epilogue (`X64-2`). -/
def x64PopEpilogueIns (nslots : Nat) (saved : List Reg64) : List Instr :=
  let rem := x64FrameSize (nslots + saved.length) - 8 * saved.length
  x64AddSpRemIns rem ++ saved.reverse.map x64PopI

/-- Fused residual `addq` + reversed `popq` epilogue (`X64-2`). -/
def x64PopEpilogue (nslots : Nat) (saved : List Reg64) : List Directive × FlagMask :=
  (emitClean (x64PopEpilogueIns nslots saved), maskAll)

/-- Internal instruction stream for `x64SlotSt`. -/
def x64SlotStIns (i : Nat) (r : Reg64) : List Instr :=
  let off := 8 * i
  if x64FitsImm31 off then [x64StSpI r (Int64.ofNat off)]
  else [x64MoviI .r10 (BitVec.ofNat 64 off), insI (.mov (.mem x64AtSpR10) (.reg (q r)))]

/-- Store 64-bit register `r` into stack slot `i` (`[rsp + 8*i]`), preserving all flags. -/
def x64SlotSt (i : Nat) (r : Reg64) : List Directive :=
  emitClean (x64SlotStIns i r)

/-- Internal instruction stream for `x64SlotLd`. -/
def x64SlotLdIns (rd : Reg64) (i : Nat) : List Instr :=
  let off := 8 * i
  if x64FitsImm31 off then [x64LdSpI rd (Int64.ofNat off)]
  else [x64MoviI .r10 (BitVec.ofNat 64 off), insI (.mov (.reg (q rd)) (.mem x64AtSpR10))]

/-- Load stack slot `i` (`[rsp + 8*i]`) into 64-bit register `rd`, preserving all flags. -/
def x64SlotLd (rd : Reg64) (i : Nat) : List Directive :=
  emitClean (x64SlotLdIns rd i)

/-- Internal instruction stream for `x64SpOff` (`rd := rsp + off`). -/
def x64SpOffIns (rd : Reg64) (off : Nat) : List Instr :=
  if x64FitsImm31 off then [insI (.lea (q rd) (x64AtSp (Int64.ofNat off)))]
  else [x64MoviI .r10 (BitVec.ofNat 64 off), insI (.lea (q rd) x64AtSpR10)]

/-- Materialize `rsp + off` into 64-bit register `rd`, preserving all flags. -/
def x64SpOff (rd : Reg64) (off : Nat) : List Directive :=
  emitClean (x64SpOffIns rd off)

/-- Internal instruction stream for `x64CanonAbi`. -/
def x64CanonAbiIns (t : Ty) (r : Reg64) : List Instr :=
  match t with
  | .bool | .bits 8  => [ins32I (.movzx (.reg (d r)) (.reg (b8 r)))]
  | .bits 16         => [ins32I (.movzx (.reg (d r)) (.reg (h16 r)))]
  | .bits 32         => [ins32I (.mov (.reg (d r)) (.reg (d r)))]
  | _                => []

/-- Zero-extend low bits of `r` to 64 bits (`AbiGprHolds`), preserving all flags. -/
def x64CanonAbi (t : Ty) (r : Reg64) : List Directive × FlagMask :=
  (emitClean (x64CanonAbiIns t r), maskNone)

/-- `call sym`. -/
abbrev x64CallI (sym : Sym) : Instr :=
  insI (.call (.rel (.sub (.label sym) .after_current_instruction)))

/-- `call sym`. -/
def x64CallD (sym : Sym) : Directive := .instr (x64CallI sym)

/-- `jmp sym`. -/
abbrev x64JmpI (sym : Sym) : Instr :=
  insI (.jmp (.rel (.sub (.label sym) .after_current_instruction)))

/-- `jmp sym`. -/
def x64JmpD (sym : Sym) : Directive := .instr (x64JmpI sym)

/-- `ret`. -/
abbrev x64RetI : Instr := insI .ret

/-- `ret`. -/
def x64RetD : Directive := .instr x64RetI

/-- `leaq sym(%rip), %rd`. -/
abbrev x64SymAddrI (sym : Sym) (rd : Reg64) : Instr :=
  insI (.lea (q rd) { base := some .rip, idx := none,
                      disp := .sub (.label sym) .after_current_instruction })

/-- Materialize address of `sym` into `rd` via `leaq sym(%rip), %rd`. -/
def x64SymAddr (sym : Sym) (rd : Reg64) : List Directive :=
  emitClean [x64SymAddrI sym rd]

/-- `call *%r`. -/
abbrev x64CallRegI (r : Reg64) : Instr := insI (.call (.reg (q r)))

/-- Indirect call `call *%r`. -/
def x64CallReg (r : Reg64) : List Directive := emitClean [x64CallRegI r]

/-- `jmp *%r`. -/
abbrev x64JmpRegI (r : Reg64) : Instr := insI (.jmp (.reg (q r)))

/-- Indirect tail jump `jmp *%r`. -/
def x64JmpReg (r : Reg64) : List Directive := emitClean [x64JmpRegI r]

/-- `leaq (%rb, %ri, 8), %rd`. -/
abbrev x64LeaScale8I (rb ri rd : Reg64) : Instr :=
  insI (.lea (q rd) (atSIB rb ri .s8 0))

/-- `leaq (%rb, %ri, 8), %rd`. -/
def x64LeaScale8D (rb ri rd : Reg64) : Directive :=
  .instr (x64LeaScale8I rb ri rd)

/-- Map a `1..9`-byte multi-byte NOP length to `(addrW, opW)` on `.regular addrW opW .nop`. -/
def x64NopWidths : Nat → Width × Width
  | 1 => (.W64, .W64)
  | 2 => (.W64, .W16)
  | 3 => (.W64, .W32)
  | 4 => (.W64, .W8)
  | 5 => (.W32, .W64)
  | 6 => (.W32, .W32)
  | 7 => (.W32, .W16)
  | 8 => (.W32, .W8)
  | 9 => (.W16, .W64)
  | _ => (.W64, .W64)

/-- Recover the `1..9`-byte NOP length tag from `(addrW, opW)` on `.regular addrW opW .nop`. -/
def x64NopLen? : Width → Width → Option Nat
  | .W64, .W64 => some 1
  | .W64, .W16 => some 2
  | .W64, .W32 => some 3
  | .W64, .W8  => some 4
  | .W32, .W64 => some 5
  | .W32, .W32 => some 6
  | .W32, .W16 => some 7
  | .W32, .W8  => some 8
  | .W16, .W64 => some 9
  | _, _ => none

/-- `nop` of exact encoded byte length `len` (`1..9`). -/
abbrev x64NopI (len : Nat) : Instr :=
  let p := x64NopWidths len
  .regular p.1 p.2 .nop

/-- `nop` of exact encoded byte length `len` (`1..9`). -/
def x64NopD (len : Nat) : Directive := .instr (x64NopI len)

/-- Internal instruction stream for `x64CallTable`:
`leaq tbl(%rip), %r10; leaq (%r10, %idxReg, 8), %r10; call *%r10`. -/
def x64CallTableIns (tbl : Sym) (idxReg : Reg64) : List Instr :=
  [x64SymAddrI tbl .r10, x64LeaScale8I .r10 idxReg .r10, x64CallRegI .r10]

/-- Indirect call through 8-byte `.text` trampoline table `tbl` indexed by `idxReg`. -/
def x64CallTable (tbl : Sym) (idxReg : Reg64) : List Directive :=
  emitClean (x64CallTableIns tbl idxReg)

/-- Single 8-byte trampoline slot `[jmp rel32 f; nop 3]` (`5 + 3 = 8` bytes in `AsmV2` when
pinned near, and `4 + 4 = 8` bytes under `x64UniformLayout`). -/
def x64TableSlot (f : Sym) : List Directive :=
  emitClean [x64JmpI f, x64NopI 3]

/-- Emit executable `.text` trampoline table for `tbl`:
`.label tbl.name` followed by one 8-byte `[jmp rel32 f; nop 3]` slot per target `f`. -/
def x64EmitTable (tbl : CallTable) : List Directive :=
  .label tbl.name :: tbl.targets.flatMap x64TableSlot

/-- `vzeroupper` transition instruction before SysV ABI calls and returns when YMM is used. -/
abbrev x64VzeroUpperI : Instr := .avx .W64 .W128 .vzeroupper

/-- Emit `vzeroupper` preserving GPRs, flags, memory, and low 128-bit `XMM0..15` lanes. -/
def x64VzeroUpper : List Directive := emitClean [x64VzeroUpperI]

/-- SysV x64 `FrameIsa` instance. -/
@[reducible] def x64Frame : FrameIsa Reg64 Directive where
  label := .label
  sp := .rsp
  scratch := x64Scratch
  allocatable := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9]
  calleeSaved := [.rbx, .rbp, .r12, .r13, .r14, .r15]
  raRegs := []
  argRegs := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]
  retRegs := [.rax, .rdx, .rcx, .rsi, .rdi, .r8, .r9]
  bitWidths := [8, 16, 32, 64]
  raBytes := 8
  frameSize := x64FrameSize
  prologue := x64Prologue
  epilogue := x64Epilogue
  enterFn? := some x64PushPrologue
  leaveFn? := some x64PopEpilogue
  slotSt := x64SlotSt
  slotLd := x64SlotLd
  canonAbi := x64CanonAbi
  call sym := emitClean [x64CallI sym]
  exitJmp sym := emitClean [x64JmpI sym]
  ret := emitClean [x64RetI]
  leafZeroFrame := true
  callIdxReg? := some .rax
  tableStride := 8
  callTable := x64CallTable
  emitTable := x64EmitTable
  preCallVzero? := none
  epilogueVzero? := some x64VzeroUpper
  roAddr? := some (fun rd sym => x64SymAddr sym rd)
  spOff? := some x64SpOff
  callIndReg? := some .rax
  callInd? := some x64CallReg
  fnAddr? := some (fun rd sym => x64SymAddr sym rd)

/-- SysV x64 frame predicates (`Prop`-valued state/stack invariants, zero `*Lemmas*` imports). -/
@[reducible] def x64FramePreds : FramePreds x64Mach where
  RetAddr sp ra := cell64 sp ra.toBitVec
  raReg _ _ := True
  spEntry sp := (sp + 8#64).toNat % 16 = 0
  spOk _ := True
  Saved sp ra ns :=
    region (sp - BitVec.ofNat 64 (x64FrameSize ns) + BitVec.ofNat 64 (8 * ns))
      (x64FrameSize ns - 8 * ns) ⋆ cell64 sp ra.toBitVec
  CsFrame sp ra ns savedVals :=
    cell64 sp ra.toBitVec ⋆
      region (sp - BitVec.ofNat 64 (x64FrameSize (ns + savedVals.length)) +
          BitVec.ofNat 64 (8 * ns))
        (x64FrameSize (ns + savedVals.length) - 8 * (ns + savedVals.length)) ⋆
      array64 (sp - BitVec.ofNat 64 (8 * savedVals.length)) savedVals.reverse

end LeanQbe.T.Amd64
