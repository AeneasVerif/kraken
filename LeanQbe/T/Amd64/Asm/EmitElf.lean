module

public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Asm.Elf64
import Std.Data.HashSet

/-!
# x86-64 M1 ELF64 Relocatable Object (`ET_REL`) Emitter (`EmitElf`)

Assembles a lowered x86-64 `LoweredModule` into a complete little-endian ELF64 `ET_REL`
`.o` `ByteArray` via `LeanQbe.T.Asm.serializeElf64`, emitting:
- `.text` (`32`-byte aligned when loop alignment is active, else `16`-byte aligned)
- `.rela.text` (`R_X86_64_PLT32` / `R_X86_64_PC32`)
- `.symtab` (non-block `STB_LOCAL` definitions before `STB_GLOBAL` function definitions and
  `SHN_UNDEF` externs)
- `.strtab` and `.shstrtab`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T.Asm

/-- Collect defined symbol entries (`STB_LOCAL` non-block labels and `STB_GLOBAL`
definitions) from `lm.labels`, omitting local block labels (`.L*` / `{fn}.L*`). -/
@[expose] public def collectDefinedSyms (labels : List LoweredLabel) : List ElfSymDef :=
  labels.filterMap fun lbl =>
    if lbl.isLocalBlock then none
    else some {
      name := lbl.name
      textOff := lbl.offset
      isGlobal := lbl.isGlobal
      isDefined := true
    }

private def collectExternSymsAux (seen : Std.HashSet String)
    (acc : List ElfSymDef) : List ElfReloc → List ElfSymDef
  | [] => acc.reverse
  | r :: rest =>
    if seen.contains r.sym then
      collectExternSymsAux seen acc rest
    else
      let sym : ElfSymDef :=
        { name := r.sym, textOff := 0, isGlobal := true, isDefined := false }
      collectExternSymsAux (seen.insert r.sym) (sym :: acc) rest

/-- Collect undefined `STB_GLOBAL` (`SHN_UNDEF`) symbols referenced by `relocs` that are
not already present in `definedNames`, in deterministic first-seen order. -/
public def collectExternSyms (definedNames : List String)
    (relocs : List ElfReloc) : List ElfSymDef :=
  let seen := definedNames.foldl (fun s nm => s.insert nm) ({} : Std.HashSet String)
  collectExternSymsAux seen [] relocs

/-- Convert a lowered x86-64 module `lm` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : LoweredModule) : Elf64Input :=
  let defSyms := collectDefinedSyms lm.labels
  let extSyms := collectExternSyms (defSyms.map (·.name)) lm.relocs
  { mach := .x86_64
    text := emitText lm
    textAlign := if lm.loopAlign then 32 else 16
    syms := defSyms ++ extSyms
    mapSyms := []
    relocs := lm.relocs
    emitTextSectionSym := true }

/-- Serialize a lowered x86-64 module `lm` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : LoweredModule) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerDirectives globals dirs loopAlign)

/-- Lower a single named x86-64 function (`name`, `dirs`) and emit an ELF64 `.o` object. -/
public def assembleFnToElf64 (name : String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerFn name dirs loopAlign)

/-- Lower a module of named x86-64 functions (`List (String × List Directive)`) and emit
an ELF64 `.o` object. -/
public def assembleModuleToElf64 (fns : List (String × List Directive))
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerDirModule fns loopAlign)

/-- Lower a module of named x86-64 instruction lists (`List (String × List Instr)`) and
emit an ELF64 `.o` object. -/
public def assembleInstrModuleToElf64 (fns : List (String × List Instr))
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerInstrModule fns loopAlign)

end LeanQbe.T.Amd64.Asm
