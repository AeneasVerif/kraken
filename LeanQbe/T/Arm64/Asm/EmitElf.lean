module

public import LeanQbe.T.Arm64.Asm.Lower
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf

/-!
# AArch64 M1 ELF64 Relocatable Object (`ET_REL`) Emitter (`EmitElf`)

Assembles a lowered AArch64 `LoweredModule` into a complete little-endian ELF64 `ET_REL`
`.o` `ByteArray` via shared `LeanQbe.T.Asm.EmitElf` and `serializeElf64`, emitting:
- `.text` (8-byte aligned when literal pools are present, else 4-byte aligned)
- `.rela.text` (`R_AARCH64_CALL26` / `R_AARCH64_JUMP26` with `r_addend = 0`)
- `.symtab` (`$x` / `$d` mapping symbols + defined/extern symbols)
- `.strtab` and `.shstrtab`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open Kraken.AArch64
open LeanQbe.T.Asm

/-- Build AArch64 `$x` / `$d` mapping symbols for `.text`. -/
@[expose] public def buildMapSyms (lm : LoweredModule) : List ElfMapSym :=
  if lm.poolEntries.isEmpty then
    [{ name := "$x", textOff := 0 }]
  else
    [{ name := "$x", textOff := 0 }, { name := "$d", textOff := lm.poolStart }]

/-- Convert a lowered AArch64 module `lm` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : LoweredModule)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64Input .aarch64 (emitText lm) (if lm.poolEntries.isEmpty then 4 else 8)
    lm.codeEnd lm.labels lm.relocs (buildMapSyms lm) exportSyms?

/-- Serialize a lowered AArch64 module `lm` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : LoweredModule)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm exportSyms?)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Lower a single named AArch64 function (`name`, `dirs`) and emit an ELF64 `.o` object. -/
public def assembleFnToElf64 (name : String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerFn name dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Lower a module of named AArch64 functions (`List (String × List Directive)`) and emit
an ELF64 `.o` object. -/
public def assembleModuleToElf64 (fns : List (String × List Directive))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirModule fns loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Lower a module of named AArch64 instruction lists (`List (String × List Instr)`) and
emit an ELF64 `.o` object. -/
public def assembleInstrModuleToElf64 (fns : List (String × List Instr))
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerInstrModule fns loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

end LeanQbe.T.Arm64.Asm
