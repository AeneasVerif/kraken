module

public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf

/-!
# x86-64 M1 ELF64 Relocatable Object (`ET_REL`) Emitter (`EmitElf`)

Assembles a lowered x86-64 `LoweredModule` into a complete little-endian ELF64 `ET_REL`
`.o` `ByteArray` via shared `LeanQbe.T.Asm.EmitElf` and `serializeElf64`, emitting:
- `.text` (`32`-byte aligned when loop alignment is active, else `16`-byte aligned)
- `.rela.text` (`R_X86_64_PLT32` / `R_X86_64_PC32`)
- `.symtab`, `.strtab`, and `.shstrtab`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T.Asm

/-- Convert a lowered x86-64 module `lm` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : LoweredModule)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64Input .x86_64 (emitText lm) (if lm.loopAlign then 32 else 16)
    lm.codeEnd lm.labels lm.relocs [] exportSyms?

/-- Serialize a lowered x86-64 module `lm` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : LoweredModule)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm exportSyms?)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Lower a single named x86-64 function (`name`, `dirs`) and emit an ELF64 `.o` object. -/
public def assembleFnToElf64 (name : String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerFn name dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Lower a module of named x86-64 functions (`List (String × List Directive)`) and emit
an ELF64 `.o` object. -/
public def assembleModuleToElf64 (fns : List (String × List Directive))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirModule fns loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Lower a module of named x86-64 instruction lists (`List (String × List Instr)`) and
emit an ELF64 `.o` object. -/
public def assembleInstrModuleToElf64 (fns : List (String × List Instr))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerInstrModule fns loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

end LeanQbe.T.Amd64.Asm
