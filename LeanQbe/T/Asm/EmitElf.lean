module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Rodata
import Std.Data.HashSet

/-!
# Shared ELF64 `ET_REL` Symbol Collectors & Input Builder (`EmitElf`)

Target-neutral symbol-table collectors and `Elf64Input` assembly helpers shared across
the AArch64 and x86-64 ELF64 emitters (`LeanQbe.T.{Amd64,Arm64}.Asm.EmitElf` and `AsmV2`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Asm

/-- Target-neutral defined label descriptor for shared ELF64 symbol collection. -/
structure ElfLabel where
  name : String
  offset : Nat
  isGlobal : Bool
  isLocalBlock : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Build defined `STT_FUNC` symbol entries from a filtered list of non-block `ElfLabel`s,
computing byte sizes against `codeEnd` and marking non-exported globals `STV_HIDDEN`. -/
@[expose] def computeDefinedSymsAux (codeEnd : Nat) (isHidden : String → Bool) :
    List ElfLabel → List ElfSymDef
  | [] => []
  | lbl :: rest =>
    let nextOff := match rest with
      | next :: _ => next.offset
      | [] => codeEnd
    { name := lbl.name
      textOff := lbl.offset
      isGlobal := lbl.isGlobal
      isDefined := true
      size := nextOff - lbl.offset
      isFunc := true
      isHidden := lbl.isGlobal && isHidden lbl.name } ::
      computeDefinedSymsAux codeEnd isHidden rest

/-- Collect defined symbol entries (`STB_LOCAL` non-block labels and `STB_GLOBAL` definitions)
from `labels`, omitting local block labels (`.L*` / `{fn}.L*`), with `STT_FUNC`
(`isFunc := true`) and computed byte sizes against `codeEnd`.
When `exportSyms? = some exports`, defined globals not in `exports` are marked `STV_HIDDEN`. -/
@[expose] def collectDefinedSyms (labels : List ElfLabel)
    (codeEnd : Nat := 0) (exportSyms? : Option (List String) := none) : List ElfSymDef :=
  let isHidden : String → Bool := match exportSyms? with
    | none => fun _ => false
    | some exports =>
      let expSet := exports.foldl (fun s nm => s.insert nm) ({} : Std.HashSet String)
      fun nm => !expSet.contains nm
  computeDefinedSymsAux codeEnd isHidden (labels.filter (!·.isLocalBlock))

@[expose] def collectExternSymsAux (seen : Std.HashSet String)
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
@[expose] def collectExternSyms (definedNames : List String)
    (relocs : List ElfReloc) : List ElfSymDef :=
  let seen := definedNames.foldl (fun s nm => s.insert nm) ({} : Std.HashSet String)
  collectExternSymsAux seen [] relocs

/-- Assemble target-neutral `Elf64Input` from lowered `.text` bytes, labels, mapping
symbols, and relocations. -/
@[expose] def mkElf64Input (mach : ElfMach) (text : ByteArray) (textAlign : Nat)
    (codeEnd : Nat) (labels : List ElfLabel) (relocs : List ElfReloc)
    (mapSyms : List ElfMapSym := []) (exportSyms? : Option (List String) := none) :
    Elf64Input :=
  let defSyms := collectDefinedSyms labels codeEnd exportSyms?
  let extSyms := collectExternSyms (defSyms.map (·.name)) relocs
  { mach
    text
    textAlign
    syms := defSyms ++ extSyms
    mapSyms
    relocs
    emitTextSectionSym := true }

/-- Assemble target-neutral `Elf64Input` with separate `.rodata` section (`SHF_ALLOC`,
`STT_OBJECT`, `st_shndx = 2`) from lowered `.text` bytes, labels, mapping symbols, relocations,
and a packed `PackedRodata` image. -/
@[expose] def mkElf64InputWithRodata (mach : ElfMach) (text : ByteArray) (textAlign : Nat)
    (codeEnd : Nat) (labels : List ElfLabel) (relocs : List ElfReloc)
    (packed : PackedRodata) (mapSyms : List ElfMapSym := [])
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  let defFnSyms := collectDefinedSyms labels codeEnd exportSyms?
  let roSyms : List ElfSymDef :=
    packed.entries.map fun e =>
      { name := e.name
        textOff := e.offset
        isGlobal := e.isGlobal
        isDefined := true
        size := e.size
        isFunc := false
        isHidden := false
        inRodata := true }
  let roBytes : ByteArray :=
    if !packed.entries.isEmpty && packed.bytes.isEmpty then ByteArray.mk #[0] else packed.bytes
  let defSyms := defFnSyms ++ roSyms
  let extSyms := collectExternSyms (defSyms.map (·.name)) relocs
  { mach
    text
    textAlign
    rodata := roBytes
    rodataAlign := packed.maxAlign
    syms := defSyms ++ extSyms
    mapSyms
    relocs
    emitTextSectionSym := true }

/-- 64-bit absolute pointer relocation kind for `mach` (`R_X86_64_64` / `R_AARCH64_ABS64`). -/
@[expose] def abs64RelocKind : ElfMach → RelocKind
  | .x86_64 => .x86_64Abs64
  | .aarch64 => .aarch64Abs64

/-- Assemble target-neutral `Elf64Input` routing relocation-free `.rodata` defs to `.rodata`
and relocatable `.fnPtr`/`.roPtr` defs to `.data.rel.ro` + `.rela.data.rel.ro`
(`R_X86_64_64` / `R_AARCH64_ABS64`). -/
@[expose] def mkElf64InputWithRodataAndRelRo (mach : ElfMach) (text : ByteArray) (textAlign : Nat)
    (codeEnd : Nat) (labels : List ElfLabel) (textRelocs : List ElfReloc)
    (packedRo packedRelRo : PackedRodata) (mapSyms : List ElfMapSym := [])
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  let defFnSyms := collectDefinedSyms labels codeEnd exportSyms?
  let roSyms : List ElfSymDef :=
    packedRo.entries.map fun e =>
      { name := e.name, textOff := e.offset, isGlobal := e.isGlobal, isDefined := true,
        size := e.size, isFunc := false, isHidden := false, inRodata := true }
  let relRoSyms : List ElfSymDef :=
    packedRelRo.entries.map fun e =>
      { name := e.name, textOff := e.offset, isGlobal := e.isGlobal, isDefined := true,
        size := e.size, isFunc := false, isHidden := false, inDataRelRo := true }
  let roBytes : ByteArray :=
    if !packedRo.entries.isEmpty && packedRo.bytes.isEmpty then ByteArray.mk #[0]
    else packedRo.bytes
  let relRoBytes : ByteArray :=
    if !packedRelRo.entries.isEmpty && packedRelRo.bytes.isEmpty then ByteArray.mk #[0]
    else packedRelRo.bytes
  let dataRelRoRelocs : List ElfReloc :=
    packedRelRo.relocs.map fun r =>
      { offset := r.offset, sym := r.target, kind := abs64RelocKind mach, addend := r.addend }
  let defSyms := defFnSyms ++ roSyms ++ relRoSyms
  let extSyms := collectExternSyms (defSyms.map (·.name)) (textRelocs ++ dataRelRoRelocs)
  { mach
    text
    textAlign
    rodata := roBytes
    rodataAlign := packedRo.maxAlign
    dataRelRo := relRoBytes
    dataRelRoAlign := max 8 packedRelRo.maxAlign
    dataRelRoRelocs
    syms := defSyms ++ extSyms
    mapSyms
    relocs := textRelocs
    emitTextSectionSym := true }

/-- Partition `ds` into relocation-free `.rodata` and relocatable `.data.rel.ro` sections,
packing each into a `PackedRodata` and assembling `Elf64Input`. -/
@[expose] def mkElf64InputPartitionedRodata (mach : ElfMach) (text : ByteArray) (textAlign : Nat)
    (codeEnd : Nat) (labels : List ElfLabel) (textRelocs : List ElfReloc)
    (ds : List RodataDef) (mapSyms : List ElfMapSym := [])
    (exportSyms? : Option (List String) := none) : Except String Elf64Input := do
  let pureDefs := ds.filter (!·.hasRelocs)
  let relRoDefs := ds.filter (·.hasRelocs)
  let packedRo ← packRodataImage pureDefs
  let packedRelRo ← packRodataImage relRoDefs
  pure (mkElf64InputWithRodataAndRelRo mach text textAlign codeEnd labels textRelocs
    packedRo packedRelRo mapSyms exportSyms?)

/-- Fail-closed ELF64 `.rodata` input builder: rejects `packed` images containing `.fnPtr` /
`.roPtr` relocations until `.data.rel.ro` ELF relocation emission is wired. -/
def mkElf64InputWithRodataChecked (mach : ElfMach) (text : ByteArray) (textAlign : Nat)
    (codeEnd : Nat) (labels : List ElfLabel) (relocs : List ElfReloc)
    (packed : PackedRodata) (mapSyms : List ElfMapSym := [])
    (exportSyms? : Option (List String) := none) : Except String Elf64Input :=
  if !packed.relocs.isEmpty then
    .error "mkElf64InputWithRodataChecked: relocatable .rodata (.fnPtr/.roPtr) is not supported"
  else
    .ok (mkElf64InputWithRodata mach text textAlign codeEnd labels relocs packed mapSyms
      exportSyms?)

theorem mkElf64InputWithRodataChecked_rejects_relocs (mach : ElfMach) (text : ByteArray)
    (textAlign codeEnd : Nat) (labels : List ElfLabel) (relocs : List ElfReloc)
    (packed : PackedRodata) (mapSyms : List ElfMapSym := [])
    (exportSyms? : Option (List String) := none)
    (h : (!packed.relocs.isEmpty) = true) :
    (mkElf64InputWithRodataChecked mach text textAlign codeEnd labels relocs packed mapSyms
      exportSyms?).isOk = false := by
  unfold mkElf64InputWithRodataChecked; simp only [h, ↓reduceIte]; rfl

/-- Run a lowering step and serialize the resulting `Elf64Input` to an ELF64 `ET_REL` object. -/
def emitLoweredElf64 {α : Type} (lower : Except String α) (toInput : α → Elf64Input) :
    Except String ByteArray := do
  let lm ← lower
  serializeElf64 (toInput lm)

/-- Fail-closed ELF64 `.o` emission with `.rodata`: rejects relocatable `.fnPtr`/`.roPtr` entries
before lowering and serialization. -/
def emitLoweredElf64WithRodata {α : Type} (lower : Except String α) (packed : PackedRodata)
    (toInput : α → PackedRodata → Elf64Input) : Except String ByteArray := do
  if !packed.relocs.isEmpty then
    throw "emitLoweredElf64WithRodata: relocatable .rodata (.fnPtr/.roPtr) is not supported"
  let lm ← lower
  serializeElf64 (toInput lm packed)

end LeanQbe.T.Asm
