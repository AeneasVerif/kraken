module

public import LeanQbe.T.Arm64.Asm.Lower
public import LeanQbe.T.Asm.Elf64
import Std.Data.HashSet

/-!
# AArch64 M1 ELF64 Relocatable Object (`ET_REL`) Emitter (`EmitElf`)

Assembles a lowered AArch64 `LoweredModule` into a complete little-endian ELF64 `ET_REL`
`.o` `ByteArray` via `LeanQbe.T.Asm.serializeElf64`, emitting:
- `.text` (8-byte aligned when literal pools are present, else 4-byte aligned)
- `.rela.text` (`R_AARCH64_CALL26` / `R_AARCH64_JUMP26` with `r_addend = 0`)
- `.symtab` (`$x` / `$d` mapping symbols + non-block `STB_LOCAL` definitions before
  `STB_GLOBAL` function definitions and `SHN_UNDEF` externs)
- `.strtab` and `.shstrtab`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open Kraken.AArch64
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

/-- Build AArch64 `$x` / `$d` mapping symbols for `.text`. -/
@[expose] public def buildMapSyms (lm : LoweredModule) : List ElfMapSym :=
  if lm.poolEntries.isEmpty then
    [{ name := "$x", textOff := 0 }]
  else
    [{ name := "$x", textOff := 0 }, { name := "$d", textOff := lm.poolStart }]

/-- Convert a lowered AArch64 module `lm` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : LoweredModule) : Elf64Input :=
  let defSyms := collectDefinedSyms lm.labels
  let extSyms := collectExternSyms (defSyms.map (·.name)) lm.relocs
  { mach := .aarch64
    text := emitText lm
    textAlign := if lm.poolEntries.isEmpty then 4 else 8
    syms := defSyms ++ extSyms
    mapSyms := buildMapSyms lm
    relocs := lm.relocs
    emitTextSectionSym := true }

/-- Serialize a lowered AArch64 module `lm` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : LoweredModule) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerDirectives globals dirs loopAlign)

/-- Lower a single named AArch64 function (`name`, `dirs`) and emit an ELF64 `.o` object. -/
public def assembleFnToElf64 (name : String) (dirs : List Directive)
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerFn name dirs loopAlign)

/-- Lower a module of named AArch64 functions (`List (String × List Directive)`) and emit
an ELF64 `.o` object. -/
public def assembleModuleToElf64 (fns : List (String × List Directive))
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerDirModule fns loopAlign)

/-- Lower a module of named AArch64 instruction lists (`List (String × List Instr)`) and
emit an ELF64 `.o` object. -/
public def assembleInstrModuleToElf64 (fns : List (String × List Instr))
    (loopAlign : Bool := true) : Except String ByteArray := do
  emitElf64 (← lowerInstrModule fns loopAlign)

end LeanQbe.T.Arm64.Asm
