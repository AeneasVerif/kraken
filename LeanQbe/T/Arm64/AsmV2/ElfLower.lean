module

public import LeanQbe.T.Arm64.AsmV2.Encode
public import LeanQbe.T.Arm64.AsmV2.Sound
public import LeanQbe.T.Arm64.PrintAlign
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

/-!
# AArch64 `Arm64/AsmV2` ELF64 Relocatable Object Lowering & Emitter (`ElfLower`)

Routes AArch64 ELF64 `ET_REL` `.o` emission directly through `Arm64/AsmV2`
(`assembleArm64` + `assembleArm64_sound` over `148` official Arm `ISA_A64_xml` rows)
and shared `LeanQbe.T.Asm.EmitElf`, adding only:
1. `.p2align 4` function-entry and loop-header `RelaxChoices` padding (`!isLocalLabel` +
   `loopAlignHeaderSet`: zero-fallthrough, tiny-fallthrough, nested-scan, and multi-backedge)
   with `.text` `sh_addralign = 16` when `loopAlign = true`.
2. External/global `B` / `BL` relocation recording (`R_AARCH64_JUMP26` / `R_AARCH64_CALL26`).
3. `$x` / `$d` mapping symbols and `STV_HIDDEN` / `STT_FUNC` symbol metadata.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2

open Kraken.AArch64
open LeanQbe.T.Asm

/-- Complete lowered AArch64 ELF64 module assembled via `Arm64/AsmV2`. -/
public structure ElfLoweredModule where
  blob : Arm64CodeBlob
  labels : List ElfLabel
  relocs : List ElfReloc
  globals : List String
  loopAlign : Bool := true
  deriving Repr, BEq

public structure LayoutPlan where
  pc : Nat := 0
  labelsMap : Std.HashMap String Nat := {}
  padMap : Std.HashMap String Nat := {}

@[expose] public def planLayout (loopAlign : Bool) (loopHdrs : Std.HashSet String)
    (dirs : List Directive) : Except String LayoutPlan := do
  let mut st : LayoutPlan := {}
  for d in dirs do
    match d with
    | .label l =>
      if l.isEmpty then
        throw "ElfLower: empty label name"
      if st.labelsMap.contains l then
        throw s!"duplicate label '{l}'"
      let rem := st.pc % 16
      let isAligned := !LeanQbe.T.PrintAlignCommon.isLocalLabel l || loopHdrs.contains l
      let pad := if loopAlign && isAligned && rem != 0 then (16 - rem) / 4 else 0
      let pc' := st.pc + 4 * pad
      let padMap' := if pad > 0 then st.padMap.insert l pad else st.padMap
      st := { pc := pc', labelsMap := st.labelsMap.insert l pc', padMap := padMap' }
    | .instr _ =>
      st := { st with pc := st.pc + 4 }
    | .byteArray _ =>
      throw "ElfLower: .byteArray directive is not supported in AArch64 code stream"
    | .word _ _ =>
      throw "ElfLower: .word directive is not supported in AArch64 code stream"
    | .align _ _ | .nop _ | .nops _ =>
      throw "ElfLower: pseudo directive is not supported in AArch64 code stream"
  pure st

@[expose] public def buildGlobalSet (globals : List String)
    (labelsMap : Std.HashMap String Nat) : Except String (Std.HashSet String) := do
  let mut gset : Std.HashSet String := {}
  for g in globals do
    if g.isEmpty then
      throw "ElfLower: empty global symbol name"
    if gset.contains g then
      throw s!"ElfLower: duplicate global symbol '{g}'"
    if !labelsMap.contains g then
      throw s!"global symbol '{g}' not defined in directives"
    gset := gset.insert g
  pure gset

private def mkRelocStep (err : String) (sym : String) (emit : Bool) (curPc : Nat)
    (kind : RelocKind) (orig repl : Instr) :
    Except String (Instr × Option ElfReloc) :=
  if sym.isEmpty then .error err
  else if emit then .ok (repl, some { offset := curPc, sym, kind, addend := 0 })
  else .ok (orig, none)

public def rewriteRelocInstr (isGlobalOrExt : String → Bool) (curPc : Nat)
    (ins : Instr) : Except String (Instr × Option ElfReloc) :=
  match ins with
  | ⟨w, op⟩ =>
    match op with
    | .B tgt =>
      match tgt with
      | .label sym =>
        mkRelocStep "B: empty branch target symbol" sym (isGlobalOrExt sym) curPc
          .aarch64Jump26 ⟨.W64, .B (.label sym)⟩ ⟨.W64, .B (.int64 0)⟩
      | _ => .ok (⟨.W64, .B tgt⟩, none)
    | .BL tgt =>
      match tgt with
      | .label sym =>
        mkRelocStep "BL: empty call target symbol" sym (isGlobalOrExt sym) curPc
          .aarch64Call26 ⟨.W64, .BL (.label sym)⟩ ⟨.W64, .BL (.int64 0)⟩
      | _ => .ok (⟨.W64, .BL tgt⟩, none)
    | .ADR dst tgt =>
      match tgt with
      | .label sym =>
        mkRelocStep "ADR: empty target symbol" sym (isGlobalOrExt sym) curPc
          .aarch64AdrPrelLo21 ⟨.W64, .ADR dst (.label sym)⟩ ⟨.W64, .ADR dst (.int64 0)⟩
      | _ => .ok (⟨.W64, .ADR dst tgt⟩, none)
    | .ADRP dst tgt =>
      match tgt with
      | .label sym =>
        mkRelocStep "ADRP: empty target symbol" sym true curPc
          .aarch64AdrPrelPgHi21 ⟨.W64, .ADRP dst (.label sym)⟩ ⟨.W64, .ADRP dst (.int64 0)⟩
      | _ => .ok (⟨.W64, .ADRP dst tgt⟩, none)
    | .ADD_e rd rn rhs =>
      match rhs with
      | .imm ⟨.lo12 (.label sym), .S0⟩ =>
        mkRelocStep "ADD :lo12: empty target symbol" sym true curPc
          .aarch64AddAbsLo12Nc ⟨w, .ADD_e rd rn (.imm ⟨.lo12 (.label sym), .S0⟩)⟩
          ⟨w, .ADD_e rd rn (.imm ⟨.int64 0, .S0⟩)⟩
      | _ => .ok (⟨w, .ADD_e rd rn rhs⟩, none)
    | _ => .ok (⟨_, op⟩, none)

@[expose] public def rewriteRelocDirs (choices : RelaxChoices)
    (isGlobalOrExt : String → Bool) (curPc : Nat)
    (accDirs : List Directive) (accRelocs : List ElfReloc) :
    List Directive → Except String (List Directive × List ElfReloc × Nat)
  | [] => .ok (accDirs.reverse, accRelocs.reverse, curPc)
  | .label l :: rest =>
    let pc' := curPc + 4 * choices.padNopsBeforeLabel l
    rewriteRelocDirs choices isGlobalOrExt pc' (.label l :: accDirs) accRelocs rest
  | .instr ins :: rest =>
    match rewriteRelocInstr isGlobalOrExt curPc ins with
    | .error e => .error e
    | .ok (ins', none) =>
      rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
        (.instr ins' :: accDirs) accRelocs rest
    | .ok (ins', some r) =>
      rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
        (.instr ins' :: accDirs) (r :: accRelocs) rest
  | .byteArray _ :: _ =>
    .error "ElfLower: .byteArray directive is not supported in AArch64 code stream"
  | .word _ _ :: _ =>
    .error "ElfLower: .word directive is not supported in AArch64 code stream"
  | .align _ _ :: _ | .nop _ :: _ | .nops _ :: _ =>
    .error "ElfLower: pseudo directive is not supported in AArch64 code stream"

/-- Collect AArch64 loop-header labels targeted for `.p2align 4` padding when `loopAlign` is
enabled: zero-fallthrough, top-level tiny (`<= 8` insns), innermost nested scan (`<= 12` insns),
and `>= 3`-backedge call-free backward-branch loop headers. -/
@[expose] public def loopAlignHeaderSet (dirs : List Directive) : Std.HashSet String :=
  let insertAll (s : Std.HashSet String) (ls : List String) : Std.HashSet String :=
    ls.foldl (fun acc l => acc.insert l) s
  let s := insertAll {} (LeanQbe.T.Arm64.detectNoFallLoopHeaders dirs)
  let s := insertAll s (LeanQbe.T.Arm64.detectTinyFallLoopHeaders dirs)
  let s := insertAll s (LeanQbe.T.Arm64.detectNestedScanLoopHeaders dirs)
  insertAll s (LeanQbe.T.Arm64.detectMultiBackEdgeLoopHeaders dirs)

/-- Lower `dirs` with exported `.globl` names `globals` into an `ElfLoweredModule` via
`Arm64/AsmV2.assembleArm64`. When `loopAlign = true`, non-local function entries and hot
backward-branch loop headers (`loopAlignHeaderSet`) are padded with `.p2align 4` `NOP` words
via `RelaxChoices`. When `bindDefinedGlobalsLocally = true`, intra-module `B`/`BL` calls/jumps to
defined globals resolve directly with zero relocations. -/
@[expose] public def lowerDirectives (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String ElfLoweredModule := do
  let loopHdrs : Std.HashSet String :=
    if loopAlign then loopAlignHeaderSet dirs else {}
  let plan ← planLayout loopAlign loopHdrs dirs
  let globalSet ← buildGlobalSet globals plan.labelsMap
  let choices : RelaxChoices := { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 }
  let isGlobalOrExt : String → Bool := fun sym =>
    (!bindDefinedGlobalsLocally && globalSet.contains sym) || !plan.labelsMap.contains sym
  let (dirsRewritten, relocs, endPc) ← rewriteRelocDirs choices isGlobalOrExt 0 [] [] dirs
  let dirsForAsm := if relocs.isEmpty then dirs else dirsRewritten
  let blob ← assembleArm64 dirsForAsm choices
  if endPc != blob.codeEnd then
    throw "ElfLower: internal codeEnd mismatch"
  let relocSyms : Std.HashSet String :=
    relocs.foldl (fun s r => s.insert r.sym) {}
  let labels : List ElfLabel := blob.labels.map fun (nm, off) =>
    { name := nm
      offset := off
      isGlobal := globalSet.contains nm
      isLocalBlock := !globalSet.contains nm &&
        LeanQbe.T.PrintAlignCommon.isLocalLabel nm &&
        !relocSyms.contains nm }
  pure { blob, labels, relocs, globals, loopAlign }

/-- Build AArch64 `$x` / `$d` mapping symbols for `.text`. -/
@[expose] public def buildMapSyms (blob : Arm64CodeBlob) : List ElfMapSym :=
  if blob.poolEntries.isEmpty then
    [{ name := "$x", textOff := 0 }]
  else
    [{ name := "$x", textOff := 0 }, { name := "$d", textOff := blob.poolStart }]

/-- Convert a lowered AArch64 `ElfLoweredModule` into an `Elf64Input` specification. -/
@[expose] public def toElf64Input (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64Input .aarch64 lm.blob.bytes
    (if lm.loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8)
    lm.blob.codeEnd lm.labels lm.relocs (buildMapSyms lm.blob) exportSyms?

/-- Serialize a lowered AArch64 `ElfLoweredModule` into a relocatable ELF64 `.o` `ByteArray`. -/
public def emitElf64 (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  serializeElf64 (toElf64Input lm exportSyms?)

/-- Lower `dirs` with exported `.globl` symbols `globals` and emit an ELF64 `.o` object. -/
public def assembleDirectivesToElf64 (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray :=
  emitLoweredElf64 (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally)
    (toElf64Input · exportSyms?)

/-- Convert a lowered AArch64 `ElfLoweredModule` and packed `.rodata` image into an `Elf64Input`
with separate `.rodata` (`SHF_ALLOC`, `STT_OBJECT`, `st_shndx = 2`). -/
@[expose] public def toElf64InputRo (lm : ElfLoweredModule) (packed : LeanQbe.T.PackedRodata)
    (exportSyms? : Option (List String) := none) : Elf64Input :=
  mkElf64InputWithRodata .aarch64 lm.blob.bytes
    (if lm.loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8)
    lm.blob.codeEnd lm.labels lm.relocs packed (buildMapSyms lm.blob) exportSyms?

/-- Lower `dirs` with exported `.globl` symbols `globals` and read-only data definitions `rodata`,
emitting an AArch64 ELF64 `.o` object with separate `.rodata` section
(`R_AARCH64_ADR_PREL_PG_HI21` + `R_AARCH64_ADD_ABS_LO12_NC`). -/
public def assembleDirectivesToElf64Ro (globals : List String) (dirs : List Directive)
    (rodata : List LeanQbe.T.RodataDef)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none) : Except String ByteArray := do
  let packed ← LeanQbe.T.packRodataImageNoRelocs rodata
  emitLoweredElf64WithRodata
    (lowerDirectives globals dirs loopAlign bindDefinedGlobalsLocally) packed
    (toElf64InputRo · · exportSyms?)

public theorem assembleDirectivesToElf64Ro_rejects_relocs (globals : List String)
    (dirs : List Directive) (rodata : List LeanQbe.T.RodataDef)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false)
    (exportSyms? : Option (List String) := none)
    (h : rodata.any LeanQbe.T.RodataDef.hasRelocs = true) :
    (assembleDirectivesToElf64Ro globals dirs rodata loopAlign bindDefinedGlobalsLocally
      exportSyms?).isOk = false := by
  unfold assembleDirectivesToElf64Ro LeanQbe.T.packRodataImageNoRelocs
  simp only [h, ↓reduceIte, bind, Except.bind]; rfl

/-! ## Constructive Soundness Theorems (`<= std3`) -/

/-- Per-instruction soundness witness for lowered AArch64 ELF code (both unrelocated and
relocated instructions):
- When `r? = none`: the 32-bit word at `curPc` decodes under `ArmXmlSpec` and satisfies
  `ArmMatchesKraken dec ins curPc labels poolAddr`.
- When `r? = some r`: `r.offset = curPc`, `r.addend = 0`, `r.sym.isEmpty = false`, and the
  32-bit word at `curPc` decodes under `ArmXmlSpec` as the exact zero-immediate placeholder
  instruction matching `(ins, r.kind)` (`B`/`BL`/`ADR`/`ADRP`/`ADD :lo12:`). -/
@[expose] public def Arm64RelocWordSound (bytes : ByteArray)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (curPc : Nat) (ins : Instr) (r? : Option ElfReloc) : Prop :=
  match r? with
  | none =>
    ∃ dec, decodeWord (readU32LE bytes curPc) = some dec ∧
      ArmMatchesKraken dec ins curPc labels poolAddr
  | some r =>
    r.offset = curPc ∧ r.addend = 0 ∧ r.sym.isEmpty = false ∧
    ∃ dec, decodeWord (readU32LE bytes curPc) = some dec ∧
      match ins with
      | ⟨_, .B (.label sym)⟩ =>
        r.sym = sym ∧ r.kind = .aarch64Jump26 ∧
        dec.op = .b ∧ dec.vals.fget .imm26 = 0
      | ⟨_, .BL (.label sym)⟩ =>
        r.sym = sym ∧ r.kind = .aarch64Call26 ∧
        dec.op = .bl ∧ dec.vals.fget .imm26 = 0
      | ⟨_, .ADR dst (.label sym)⟩ =>
        r.sym = sym ∧ r.kind = .aarch64AdrPrelLo21 ∧
        dec.op = .adr ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
        dec.vals.fget .immhi = 0 ∧ dec.vals.fget .immlo = 0
      | ⟨_, .ADRP dst (.label sym)⟩ =>
        r.sym = sym ∧ r.kind = .aarch64AdrPrelPgHi21 ∧
        dec.op = .adrp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
        dec.vals.fget .immhi = 0 ∧ dec.vals.fget .immlo = 0
      | ⟨w, .ADD_e rd rn (.imm ⟨.lo12 (.label sym), .S0⟩)⟩ =>
        r.sym = sym ∧ r.kind = .aarch64AddAbsLo12Nc ∧
        dec.op = .addImm ∧ dec.width = w ∧
        dec.vals.fget .rd = regSpCode rd ∧ dec.vals.fget .rn = regSpCode rn ∧
        dec.vals.fget .sh = 0 ∧ dec.vals.fget .imm12 = 0
      | _ => False

/-- Inductive lockstep soundness over original directives `dirs` and emitted relocations `relocs`
starting at byte offset `pc`: every label offset, alignment NOP pad, unrelocated instruction
(`ArmXmlSpec` + `ArmMatchesKraken`), and relocated instruction (`Arm64RelocWordSound`) is
connected faithfully to `dirs`. -/
public inductive Arm64RelocDirsSound (choices : RelaxChoices) (bytes : ByteArray)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) :
    List Directive → List ElfReloc → Nat → Prop where
  | nil (pc : Nat) :
    Arm64RelocDirsSound choices bytes labels poolAddr [] [] pc
  | label (l : String) (rest : List Directive) (relocs : List ElfReloc) (pc : Nat) :
    (∀ k < choices.padNopsBeforeLabel l, decodeWord (readU32LE bytes (pc + 4 * k)) =
      some { encId := "NOP_HI_hints", op := .nop, width := .W64, vals := [] }) →
    labels l = some (pc + 4 * choices.padNopsBeforeLabel l) →
    Arm64RelocDirsSound choices bytes labels poolAddr rest relocs
      (pc + 4 * choices.padNopsBeforeLabel l) →
    Arm64RelocDirsSound choices bytes labels poolAddr (.label l :: rest) relocs pc
  | instrNoReloc (ins : Instr) (rest : List Directive) (relocs : List ElfReloc) (pc : Nat) :
    Arm64RelocWordSound bytes labels poolAddr pc ins none →
    Arm64RelocDirsSound choices bytes labels poolAddr rest relocs (pc + 4) →
    Arm64RelocDirsSound choices bytes labels poolAddr (.instr ins :: rest) relocs pc
  | instrReloc (ins : Instr) (rest : List Directive) (r : ElfReloc) (relocs : List ElfReloc)
      (pc : Nat) :
    Arm64RelocWordSound bytes labels poolAddr pc ins (some r) →
    Arm64RelocDirsSound choices bytes labels poolAddr rest relocs (pc + 4) →
    Arm64RelocDirsSound choices bytes labels poolAddr (.instr ins :: rest) (r :: relocs) pc

public theorem Arm64RelocDirsSound.of_dirsBytesSound {choices : RelaxChoices} {bytes : ByteArray}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat} :
    ∀ {dirs : List Directive} {pc : Nat},
      DirsBytesSound choices bytes labels poolAddr dirs pc →
      Arm64RelocDirsSound choices bytes labels poolAddr dirs [] pc
  | [], _, _ => .nil _
  | .label l :: rest, pc, ⟨hnops, hlbl, hrest⟩ =>
    .label l rest [] pc hnops hlbl (of_dirsBytesSound hrest)
  | .instr ins :: rest, pc, ⟨hins, hrest⟩ =>
    .instrNoReloc ins rest [] pc hins (of_dirsBytesSound hrest)
  | .byteArray _ :: _, _, h => False.elim h
  | .word _ _ :: _, _, h => False.elim h
  | .align _ _ :: _, _, h | .nop _ :: _, _, h | .nops _ :: _, _, h => False.elim h

public theorem Arm64RelocDirsSound.to_dirsBytesSound {choices : RelaxChoices} {bytes : ByteArray}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {dirs : List Directive} {pc : Nat}
    (h : Arm64RelocDirsSound choices bytes labels poolAddr dirs [] pc) :
    DirsBytesSound choices bytes labels poolAddr dirs pc := by
  generalize hrel : ([] : List ElfReloc) = rs at h
  induction h with
  | nil _ => trivial
  | label _ _ _ _ hnops hlbl _ ih => exact ⟨hnops, hlbl, ih hrel⟩
  | instrNoReloc _ _ _ _ hins _ ih => exact ⟨hins, ih hrel⟩
  | instrReloc _ _ _ _ _ _ _ => cases hrel

private theorem fget_extractFields_lt (word : BitVec 32) (fn : FieldName) (lim : Nat) :
    ∀ (fs : List FieldSlot),
      (match fs.find? (fun s => decide (s.name = fn)) with
       | some s => decide (2 ^ s.len ≤ lim)
       | none => decide (0 < lim)) = true →
      FieldEnv.fget (fs.map fun s => (s.name, (word.extractLsb' s.lo s.len).toNat)) fn < lim
  | [], h => by
    simp only [List.find?, decide_eq_true_eq] at h
    simpa [FieldEnv.fget] using h
  | s :: rest, h => by
    simp only [List.map_cons, FieldEnv.fget]
    by_cases heq : s.name = fn
    · simp only [List.find?, heq, decide_true, decide_eq_true_eq] at h
      simp only [heq, ↓reduceIte]
      exact Nat.lt_of_lt_of_le (word.extractLsb' s.lo s.len).isLt h
    · simp only [List.find?, heq, decide_false] at h
      simp only [heq, ↓reduceIte]
      exact fget_extractFields_lt word fn lim rest h

private theorem armXmlOp_beq_refl : ∀ x : ArmXmlOp, (x == x) = true := by
  intro x; cases x <;> rfl

private theorem decodeWord_field_lt (op : ArmXmlOp) (fn : FieldName) (lim : Nat)
    (htab : armXmlTable.all (fun row =>
      if row.op == op then
        match row.fields.find? (fun s => decide (s.name = fn)) with
        | some s => decide (2 ^ s.len ≤ lim)
        | none => decide (0 < lim)
      else true) = true)
    {w : BitVec 32} {dec : ArmXmlDecoded} (hdec : decodeWord w = some dec)
    (hop : dec.op = op) : dec.vals.fget fn < lim := by
  unfold decodeWord at hdec
  cases hf : armXmlTable.find? (matchRow · w) with
  | none => rw [hf] at hdec; cases hdec
  | some row =>
    rw [hf] at hdec
    simp only [Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hmem : row ∈ armXmlTable := List.mem_of_find?_eq_some hf
    have hall := List.all_eq_true.mp htab row hmem
    have hbeq : (row.op == op) = true := by
      have hro : row.op = op := hop
      rw [hro]; exact armXmlOp_beq_refl op
    simp only [hbeq, ↓reduceIte] at hall
    exact fget_extractFields_lt w fn lim row.fields hall

private theorem bv26_signExtend64_toInt_eq_zero {raw : Nat} (hlt : raw < 2 ^ 26)
    (hz : ((BitVec.ofNat 26 raw).signExtend 64).toInt = 0) : raw = 0 := by
  have h1 : (BitVec.ofNat 26 raw).toInt = 0 := by
    rw [BitVec.toInt_signExtend_of_le (by decide)] at hz; exact hz
  rw [BitVec.toInt_eq_toNat_cond] at h1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  split at h1 <;> omega

private theorem bv21_signExtend64_toInt_eq_zero {raw : Nat} (hlt : raw < 2 ^ 21)
    (hz : ((BitVec.ofNat 21 raw).signExtend 64).toInt = 0) : raw = 0 := by
  have h1 : (BitVec.ofNat 21 raw).toInt = 0 := by
    rw [BitVec.toInt_signExtend_of_le (by decide)] at hz; exact hz
  rw [BitVec.toInt_eq_toNat_cond] at h1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  split at h1 <;> omega

private theorem armXml_imm26_b_lt {w : BitVec 32} {dec : ArmXmlDecoded}
    (hdec : decodeWord w = some dec) (hop : dec.op = .b) : dec.vals.fget .imm26 < 2 ^ 26 :=
  decodeWord_field_lt .b .imm26 (2 ^ 26) (by decide) hdec hop

private theorem armXml_imm26_bl_lt {w : BitVec 32} {dec : ArmXmlDecoded}
    (hdec : decodeWord w = some dec) (hop : dec.op = .bl) : dec.vals.fget .imm26 < 2 ^ 26 :=
  decodeWord_field_lt .bl .imm26 (2 ^ 26) (by decide) hdec hop

private theorem armXml_immhi_adr_lt {w : BitVec 32} {dec : ArmXmlDecoded}
    (hdec : decodeWord w = some dec) (hop : dec.op = .adr) : dec.vals.fget .immhi < 2 ^ 19 :=
  decodeWord_field_lt .adr .immhi (2 ^ 19) (by decide) hdec hop

private theorem armXml_immlo_adr_lt {w : BitVec 32} {dec : ArmXmlDecoded}
    (hdec : decodeWord w = some dec) (hop : dec.op = .adr) : dec.vals.fget .immlo < 4 :=
  decodeWord_field_lt .adr .immlo 4 (by decide) hdec hop

private theorem armXml_immhi_adrp_lt {w : BitVec 32} {dec : ArmXmlDecoded}
    (hdec : decodeWord w = some dec) (hop : dec.op = .adrp) : dec.vals.fget .immhi < 2 ^ 19 :=
  decodeWord_field_lt .adrp .immhi (2 ^ 19) (by decide) hdec hop

private theorem armXml_immlo_adrp_lt {w : BitVec 32} {dec : ArmXmlDecoded}
    (hdec : decodeWord w = some dec) (hop : dec.op = .adrp) : dec.vals.fget .immlo < 4 :=
  decodeWord_field_lt .adrp .immlo 4 (by decide) hdec hop

private theorem signedAdrDelta_eq_zero_iff {immhi immlo : Nat}
    (hhi : immhi < 2 ^ 19) (hlo : immlo < 4)
    (hz : signedAdrDelta immhi immlo = 0) : immhi = 0 ∧ immlo = 0 := by
  unfold signedAdrDelta at hz
  have hcomb : immhi * 4 + immlo = 0 :=
    bv21_signExtend64_toInt_eq_zero (by omega) hz
  omega

private theorem mkRelocStep_spec {err sym : String} {emit : Bool} {curPc : Nat}
    {kind : RelocKind} {orig repl ins' : Instr} {r? : Option ElfReloc}
    (h : mkRelocStep err sym emit curPc kind orig repl = .ok (ins', r?)) :
    sym.isEmpty = false ∧
    ((emit = false ∧ ins' = orig ∧ r? = none) ∨
     (emit = true ∧ ins' = repl ∧ r? = some { offset := curPc, sym, kind, addend := 0 })) := by
  unfold mkRelocStep at h
  cases he : sym.isEmpty
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases hem : emit
    · simp only [hem, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, Or.inl ⟨rfl, h.1.symm, h.2.symm⟩⟩
    · simp only [hem, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, Or.inr ⟨rfl, h.1.symm, h.2.symm⟩⟩
  · simp only [he, ↓reduceIte] at h; cases h

private theorem rewriteRelocInstr_sound {isGlobalOrExt : String → Bool} {curPc : Nat}
    {ins ins' : Instr} {r? : Option ElfReloc}
    (h : rewriteRelocInstr isGlobalOrExt curPc ins = .ok (ins', r?))
    {bytes : ByteArray} {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {dec : ArmXmlDecoded}
    (hdec : decodeWord (readU32LE bytes curPc) = some dec)
    (hm : ArmMatchesKraken dec ins' curPc labels poolAddr) :
    Arm64RelocWordSound bytes labels poolAddr curPc ins r? := by
  rcases ins with ⟨w, op⟩
  unfold rewriteRelocInstr at h
  cases op with
  | B tgt =>
    cases tgt with
    | label sym =>
      rcases mkRelocStep_spec h with ⟨hne, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
      · exact ⟨dec, hdec, hm⟩
      · rcases hm with ⟨hop, hdelta⟩
        unfold pcRelTargetMatches signedWordDelta at hdelta
        have hlt := armXml_imm26_b_lt hdec hop
        have himm0 : dec.vals.fget .imm26 = 0 :=
          bv26_signExtend64_toInt_eq_zero hlt
            (by have : ((BitVec.ofNat 26 (dec.vals.fget .imm26)).signExtend 64).toInt * 4 = 0 :=
                  hdelta; omega)
        exact ⟨rfl, rfl, hne, dec, hdec, rfl, rfl, hop, himm0⟩
    | _ =>
      cases h; exact ⟨dec, hdec, hm⟩
  | BL tgt =>
    cases tgt with
    | label sym =>
      rcases mkRelocStep_spec h with ⟨hne, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
      · exact ⟨dec, hdec, hm⟩
      · rcases hm with ⟨hop, hdelta⟩
        unfold pcRelTargetMatches signedWordDelta at hdelta
        have hlt := armXml_imm26_bl_lt hdec hop
        have himm0 : dec.vals.fget .imm26 = 0 :=
          bv26_signExtend64_toInt_eq_zero hlt
            (by have : ((BitVec.ofNat 26 (dec.vals.fget .imm26)).signExtend 64).toInt * 4 = 0 :=
                  hdelta; omega)
        exact ⟨rfl, rfl, hne, dec, hdec, rfl, rfl, hop, himm0⟩
    | _ =>
      cases h; exact ⟨dec, hdec, hm⟩
  | ADR dst tgt =>
    cases tgt with
    | label sym =>
      rcases mkRelocStep_spec h with ⟨hne, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
      · exact ⟨dec, hdec, hm⟩
      · rcases hm with ⟨hop, hw, hrd, hdelta⟩
        unfold adrTargetMatches at hdelta
        have ⟨hhi, hlo⟩ := signedAdrDelta_eq_zero_iff
          (armXml_immhi_adr_lt hdec hop) (armXml_immlo_adr_lt hdec hop) hdelta
        exact ⟨rfl, rfl, hne, dec, hdec, rfl, rfl, hop, hw, hrd, hhi, hlo⟩
    | _ =>
      cases h; exact ⟨dec, hdec, hm⟩
  | ADRP dst tgt =>
    cases tgt with
    | label sym =>
      rcases mkRelocStep_spec h with ⟨hne, ⟨hbad, _, _⟩ | ⟨_, rfl, rfl⟩⟩
      · cases hbad
      · rcases hm with ⟨hop, hw, hrd, hdelta⟩
        unfold adrpTargetMatches at hdelta
        have hz : signedAdrDelta (dec.vals.fget .immhi) (dec.vals.fget .immlo) = 0 := by
          have : signedAdrDelta (dec.vals.fget .immhi) (dec.vals.fget .immlo) * 4096 = 0 := hdelta
          omega
        have ⟨hhi, hlo⟩ := signedAdrDelta_eq_zero_iff
          (armXml_immhi_adrp_lt hdec hop) (armXml_immlo_adrp_lt hdec hop) hz
        exact ⟨rfl, rfl, hne, dec, hdec, rfl, rfl, hop, hw, hrd, hhi, hlo⟩
    | _ =>
      cases h; exact ⟨dec, hdec, hm⟩
  | ADD_e rd rn rhs =>
    cases rhs with
    | imm im =>
      rcases im with ⟨immE, sh⟩
      cases immE with
      | lo12 inner =>
        cases inner with
        | label sym =>
          cases sh with
          | S0 =>
            rcases mkRelocStep_spec h with ⟨hne, ⟨hbad, _, _⟩ | ⟨_, rfl, rfl⟩⟩
            · cases hbad
            · rcases hm with ⟨hw, hrd, hrn, hop, hsh, v, hev, hveq⟩
              have hv0 : v = 0 := by
                simp only [evalConstInt, Except.ok.injEq] at hev; subst hev; rfl
              rw [hv0] at hveq
              have himm0 : dec.vals.fget .imm12 = 0 := Int.ofNat.inj hveq.symm
              exact ⟨rfl, rfl, hne, dec, hdec, rfl, rfl, hop, hw, hrd, hrn, hsh, himm0⟩
          | S12 => cases h; exact ⟨dec, hdec, hm⟩
        | _ => cases h; exact ⟨dec, hdec, hm⟩
      | _ => cases h; exact ⟨dec, hdec, hm⟩
    | ext _ => cases h; exact ⟨dec, hdec, hm⟩
  | _ => cases h; exact ⟨dec, hdec, hm⟩

private theorem rewriteRelocDirs_map_acc (choices : RelaxChoices) (isGlobalOrExt : String → Bool) :
    ∀ (dirs : List Directive) (curPc : Nat)
      (accDirs : List Directive) (accRelocs : List ElfReloc),
      rewriteRelocDirs choices isGlobalOrExt curPc accDirs accRelocs dirs =
        (rewriteRelocDirs choices isGlobalOrExt curPc [] [] dirs).map
          (fun (ds, rs, ep) => (accDirs.reverse ++ ds, accRelocs.reverse ++ rs, ep))
  | [], _, accDirs, accRelocs => by simp [rewriteRelocDirs, Except.map]
  | .label l :: rest, curPc, accDirs, accRelocs => by
    simp only [rewriteRelocDirs]
    rw [rewriteRelocDirs_map_acc choices isGlobalOrExt rest _ (.label l :: accDirs) accRelocs,
      rewriteRelocDirs_map_acc choices isGlobalOrExt rest _ [.label l] []]
    cases rewriteRelocDirs choices isGlobalOrExt (curPc + 4 * choices.padNopsBeforeLabel l) [] []
      rest <;> simp [Except.map, List.append_assoc]
  | .instr ins :: rest, curPc, accDirs, accRelocs => by
    simp only [rewriteRelocDirs]
    cases hst : rewriteRelocInstr isGlobalOrExt curPc ins with
    | error e => rfl
    | ok p =>
      rcases p with ⟨ins', r?⟩
      cases r? with
      | none =>
        dsimp only
        rw [rewriteRelocDirs_map_acc choices isGlobalOrExt rest (curPc + 4)
              (.instr ins' :: accDirs) accRelocs,
          rewriteRelocDirs_map_acc choices isGlobalOrExt rest (curPc + 4) [.instr ins'] []]
        cases rewriteRelocDirs choices isGlobalOrExt (curPc + 4) [] [] rest <;>
          simp [Except.map, List.append_assoc]
      | some r0 =>
        dsimp only
        rw [rewriteRelocDirs_map_acc choices isGlobalOrExt rest (curPc + 4)
              (.instr ins' :: accDirs) (r0 :: accRelocs),
          rewriteRelocDirs_map_acc choices isGlobalOrExt rest (curPc + 4) [.instr ins'] [r0]]
        cases rewriteRelocDirs choices isGlobalOrExt (curPc + 4) [] [] rest <;>
          simp [Except.map, List.append_assoc]
  | .byteArray _ :: _, _, _, _ => rfl
  | .word _ _ :: _, _, _, _ => rfl
  | .align _ _ :: _, _, _, _ | .nop _ :: _, _, _, _ | .nops _ :: _, _, _, _ => rfl

private theorem rewriteRelocDirs_sound (choices : RelaxChoices) (isGlobalOrExt : String → Bool)
    (bytes : ByteArray) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) :
    ∀ (dirs : List Directive) (curPc : Nat)
      (dirsRew : List Directive) (relocs : List ElfReloc) (endPc : Nat),
      rewriteRelocDirs choices isGlobalOrExt curPc [] [] dirs = .ok (dirsRew, relocs, endPc) →
      DirsBytesSound choices bytes labels poolAddr dirsRew curPc →
      Arm64RelocDirsSound choices bytes labels poolAddr dirs relocs curPc
  | [], curPc, dirsRew, relocs, _, h, _ => by
    simp only [rewriteRelocDirs, List.reverse_nil, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩
    exact .nil curPc
  | .label l :: rest, curPc, dirsRew, relocs, endPc, h, hdbs => by
    simp only [rewriteRelocDirs] at h
    rw [rewriteRelocDirs_map_acc choices isGlobalOrExt rest _ [.label l] []] at h
    cases hrest : rewriteRelocDirs choices isGlobalOrExt
        (curPc + 4 * choices.padNopsBeforeLabel l) [] [] rest with
    | error e => rw [hrest] at h; cases h
    | ok res =>
      rcases res with ⟨ds, rs, ep⟩
      rw [hrest] at h
      simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      rcases hdbs with ⟨hnops, hlbl, hdbsRest⟩
      exact .label l rest rs curPc hnops hlbl
        (rewriteRelocDirs_sound choices isGlobalOrExt bytes labels poolAddr rest _ ds rs ep
          hrest hdbsRest)
  | .instr ins :: rest, curPc, dirsRew, relocs, endPc, h, hdbs => by
    simp only [rewriteRelocDirs] at h
    cases hst : rewriteRelocInstr isGlobalOrExt curPc ins with
    | error e => rw [hst] at h; cases h
    | ok p =>
      rcases p with ⟨ins', r?⟩
      rw [hst] at h
      cases r? with
      | none =>
        dsimp only at h
        rw [rewriteRelocDirs_map_acc choices isGlobalOrExt rest (curPc + 4) [.instr ins'] []] at h
        cases hrest : rewriteRelocDirs choices isGlobalOrExt (curPc + 4) [] [] rest with
        | error e => rw [hrest] at h; cases h
        | ok res =>
          rcases res with ⟨ds, rs, ep⟩
          rw [hrest] at h
          simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          rcases hdbs with ⟨⟨dec, hdec, hm⟩, hdbsRest⟩
          exact .instrNoReloc ins rest rs curPc
            (rewriteRelocInstr_sound hst hdec hm)
            (rewriteRelocDirs_sound choices isGlobalOrExt bytes labels poolAddr rest _ ds rs ep
              hrest hdbsRest)
      | some r0 =>
        dsimp only at h
        rw [rewriteRelocDirs_map_acc choices isGlobalOrExt rest (curPc + 4) [.instr ins'] [r0]] at h
        cases hrest : rewriteRelocDirs choices isGlobalOrExt (curPc + 4) [] [] rest with
        | error e => rw [hrest] at h; cases h
        | ok res =>
          rcases res with ⟨ds, rs, ep⟩
          rw [hrest] at h
          simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          rcases hdbs with ⟨⟨dec, hdec, hm⟩, hdbsRest⟩
          exact .instrReloc ins rest r0 rs curPc
            (rewriteRelocInstr_sound hst hdec hm)
            (rewriteRelocDirs_sound choices isGlobalOrExt bytes labels poolAddr rest _ ds rs ep
              hrest hdbsRest)
  | .byteArray _ :: _, _, _, _, _, h, _ => by simp [rewriteRelocDirs] at h
  | .word _ _ :: _, _, _, _, _, h, _ => by simp [rewriteRelocDirs] at h
  | .align _ _ :: _, _, _, _, _, h, _ | .nop _ :: _, _, _, _, _, h, _
  | .nops _ :: _, _, _, _, _, h, _ => by simp [rewriteRelocDirs] at h

private theorem arm64RelocDirsSound_reloc_meta {choices : RelaxChoices} {bytes : ByteArray}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {dirs : List Directive} {relocs : List ElfReloc} {pc : Nat}
    (h : Arm64RelocDirsSound choices bytes labels poolAddr dirs relocs pc) :
    ∀ r ∈ relocs, r.addend = 0 ∧ r.sym.isEmpty = false := by
  induction h with
  | nil _ => intro _ hm; cases hm
  | label _ _ _ _ _ _ _ ih => exact ih
  | instrNoReloc _ _ _ _ _ _ ih => exact ih
  | instrReloc ins _ r0 _ _ hw _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrest
    · exact ⟨hw.2.1, hw.2.2.1⟩
    · exact ih r hrest

private theorem lookupLabel_of_nodup_mem :
    ∀ {xs : List (String × Nat)} {nm : String} {off : Nat},
      (xs.map Prod.fst).Nodup → (nm, off) ∈ xs → lookupLabel xs nm = some off
  | [], _, _, _, hm => by cases hm
  | (k, v) :: rest, nm, off, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [lookupLabel, List.find?]
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq; simp
    · have hne : k ≠ nm := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(nm, off), hrest, rfl⟩)
      have hbf : (k == nm) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbf]
      exact lookupLabel_of_nodup_mem hnd.2 hrest

private theorem mkRelocStep_offset {err sym : String} {emit : Bool} {curPc : Nat}
    {kind : RelocKind} {orig repl ins' : Instr} {r? : Option ElfReloc}
    (h : mkRelocStep err sym emit curPc kind orig repl = .ok (ins', r?)) :
    ∀ r, r? = some r → r.offset = curPc := by
  unfold mkRelocStep at h
  cases he : sym.isEmpty
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases hem : emit
    · simp only [hem, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      intro _ hr; rw [← h.2] at hr; cases hr
    · simp only [hem, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      intro r hr; rw [← h.2] at hr; cases hr; rfl
  · simp only [he, ↓reduceIte] at h; cases h

private theorem rewriteRelocInstr_offset (isGlobalOrExt : String → Bool) (curPc : Nat)
    (ins ins' : Instr) (r? : Option ElfReloc)
    (h : rewriteRelocInstr isGlobalOrExt curPc ins = .ok (ins', r?)) :
    ∀ r, r? = some r → r.offset = curPc := by
  rcases ins with ⟨w, op⟩
  unfold rewriteRelocInstr at h
  cases op with
  | B tgt =>
    cases tgt with
    | label _ => exact mkRelocStep_offset h
    | _ => cases h; intro _ hr; cases hr
  | BL tgt =>
    cases tgt with
    | label _ => exact mkRelocStep_offset h
    | _ => cases h; intro _ hr; cases hr
  | ADR _ tgt =>
    cases tgt with
    | label _ => exact mkRelocStep_offset h
    | _ => cases h; intro _ hr; cases hr
  | ADRP _ tgt =>
    cases tgt with
    | label _ => exact mkRelocStep_offset h
    | _ => cases h; intro _ hr; cases hr
  | ADD_e _ _ rhs =>
    cases rhs with
    | imm im =>
      rcases im with ⟨immE, sh⟩
      cases immE with
      | lo12 inner =>
        cases inner with
        | label _ =>
          cases sh with
          | S0 => exact mkRelocStep_offset h
          | S12 => cases h; intro _ hr; cases hr
        | _ => cases h; intro _ hr; cases hr
      | _ => cases h; intro _ hr; cases hr
    | ext _ => cases h; intro _ hr; cases hr
  | _ => cases h; intro _ hr; cases hr

private theorem rewriteRelocDirs_relocs_wf (choices : RelaxChoices)
    (isGlobalOrExt : String → Bool) :
    ∀ (dirs : List Directive) (curPc : Nat)
      (accDirs : List Directive) (accRelocs : List ElfReloc)
      (outDirs : List Directive) (outRelocs : List ElfReloc) (endPc : Nat),
      curPc % 4 = 0 →
      (∀ r ∈ accRelocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ curPc) →
      rewriteRelocDirs choices isGlobalOrExt curPc accDirs accRelocs dirs =
        .ok (outDirs, outRelocs, endPc) →
      ∀ r ∈ outRelocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ endPc := by
  intro dirs
  induction dirs with
  | nil =>
    intro curPc accDirs accRelocs outDirs outRelocs endPc _ hacc h r hr
    cases h
    exact hacc r (List.mem_reverse.mp hr)
  | cons d rest ih =>
    intro curPc accDirs accRelocs outDirs outRelocs endPc hpc hacc h r hr
    cases d with
    | label l =>
      refine ih _ _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
      intro r' hr'
      have ⟨hm, hle⟩ := hacc r' hr'
      exact ⟨hm, by omega⟩
    | instr ins =>
      change (match rewriteRelocInstr isGlobalOrExt curPc ins with
        | .error e => Except.error e
        | .ok (ins', none) =>
          rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
            (.instr ins' :: accDirs) accRelocs rest
        | .ok (ins', some r0) =>
          rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
            (.instr ins' :: accDirs) (r0 :: accRelocs) rest) =
        .ok (outDirs, outRelocs, endPc) at h
      cases hstep : rewriteRelocInstr isGlobalOrExt curPc ins with
      | error e => rw [hstep] at h; cases h
      | ok p =>
        rcases p with ⟨ins', r?⟩
        rw [hstep] at h
        cases r? with
        | none =>
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
        | some r0 =>
          have hoff : r0.offset = curPc :=
            rewriteRelocInstr_offset isGlobalOrExt curPc ins ins' (some r0) hstep r0 rfl
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact ⟨hoff ▸ hpc, hoff ▸ Nat.le_refl _⟩
          · have ⟨hm, hle⟩ := hacc r' hr''; exact ⟨hm, by omega⟩
    | byteArray _ => cases h
    | word _ _ => cases h
    | align _ _ | nop _ | nops _ => cases h

private theorem assembleArm64_codeEnd_le_poolStart (dirs : List Directive) (choices : RelaxChoices)
    (blob : Arm64CodeBlob) (h : assembleArm64 dirs choices = .ok blob) :
    blob.codeEnd ≤ blob.poolStart := by
  unfold assembleArm64 at h
  dsimp only [bind, Except.bind] at h
  cases h1 : pass1Aux choices dirs {} with
  | error _ => rw [h1] at h; cases h
  | ok st =>
    rw [h1] at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        dsimp only
        split <;> omega

/-- Full structural & instruction/relocation soundness of `lowerDirectives` for BOTH closed
(`lm.relocs = []`) and relocated (`lm.relocs ≠ []`) modules (`<= std3`). Connects emitted bytes,
alignment NOPs, label offsets, literal-pool entries, and every relocation's offset, kind, symbol,
`addend = 0`, and decoded zero-immediate placeholder word directly to `dirs`. -/
public theorem lowerDirectives_reloc_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm) :
    ∃ choices : RelaxChoices,
      (lm.relocs = [] → assembleArm64 dirs choices = .ok lm.blob) ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd ≤ lm.blob.poolStart ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      (lm.labels.map (·.name)).Nodup ∧
      (∀ lbl ∈ lm.labels,
        (lbl.name, lbl.offset) ∈ lm.blob.labels ∧
        lookupLabel lm.blob.labels lbl.name = some lbl.offset ∧
        lbl.offset % 4 = 0 ∧ lbl.offset ≤ lm.blob.codeEnd) ∧
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) dirs lm.relocs 0 ∧
      (∀ r ∈ lm.relocs,
        r.offset % 4 = 0 ∧ r.offset + 4 ≤ lm.blob.codeEnd ∧
        r.addend = 0 ∧ r.sym.isEmpty = false) ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) ∧
      lm.loopAlign = loopAlign := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind] at h
  cases hp : planLayout loopAlign (if loopAlign then loopAlignHeaderSet dirs else {}) dirs with
  | error _ => simp [hp] at h
  | ok plan =>
    simp only [hp] at h
    cases hg : buildGlobalSet globals plan.labelsMap with
    | error _ => simp [hg] at h
    | ok gset =>
      simp only [hg] at h
      cases hr : rewriteRelocDirs { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 }
          (fun sym => (!bindLocal && gset.contains sym) || !plan.labelsMap.contains sym)
          0 [] [] dirs with
      | error _ => simp [hr] at h
      | ok res =>
        rcases res with ⟨dirsRewritten, relocs, endPc⟩
        simp only [hr] at h
        let choices : RelaxChoices := { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 }
        cases ha' : assembleArm64 (if relocs.isEmpty then dirs else dirsRewritten) choices with
        | error _ => rw [ha'] at h; contradiction
        | ok blob =>
          rw [ha'] at h; dsimp only at h
          by_cases hne : (endPc != blob.codeEnd) = true
          · simp [hne, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
          · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq] at h
            subst h
            have heqPc : endPc = blob.codeEnd := by
              cases hq : endPc == blob.codeEnd
              · simp [bne, hq] at hne
              · exact beq_iff_eq.mp hq
            have hAs := assembleArm64_sound _ choices blob ha'
            have hle := assembleArm64_codeEnd_le_poolStart _ choices blob ha'
            have hrelWf := rewriteRelocDirs_relocs_wf _ _ dirs 0 [] [] dirsRewritten relocs endPc
              rfl (fun _ hm => nomatch hm) hr
            have hrelDirs : Arm64RelocDirsSound choices blob.bytes
                (lookupLabel blob.labels) (lookupPoolAddr blob) dirs relocs 0 := by
              by_cases hemp : relocs.isEmpty = true
              · have hnil : relocs = [] := List.isEmpty_iff.mp hemp
                subst hnil
                simp only [List.isEmpty_nil, ↓reduceIte] at hAs
                exact Arm64RelocDirsSound.of_dirsBytesSound hAs.2.2.2.2.2.1
              · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hAs
                exact rewriteRelocDirs_sound choices _ blob.bytes
                  (lookupLabel blob.labels) (lookupPoolAddr blob)
                  dirs 0 dirsRewritten relocs endPc hr hAs.2.2.2.2.2.1
            have hmeta := arm64RelocDirsSound_reloc_meta hrelDirs
            have hlblNodup : ((blob.labels.map fun (nm, off) =>
                ElfLabel.mk nm off (gset.contains nm)
                  (!gset.contains nm &&
                    LeanQbe.T.PrintAlignCommon.isLocalLabel nm &&
                    !(relocs.foldl
                      (fun (s : Std.HashSet String) (r : ElfReloc) => s.insert r.sym)
                      {}).contains nm)
              ).map (·.name)).Nodup := by
              rw [List.map_map]
              exact hAs.2.2.2.1
            refine ⟨choices, fun h0 => by subst h0; simpa using ha',
              hAs.1, hle, hAs.2.1, hAs.2.2.1, hAs.2.2.2.1, hlblNodup, ?_, hrelDirs, ?_,
              hAs.2.2.2.2.2.2, rfl⟩
            · intro lbl hmem
              obtain ⟨⟨nm, off⟩, hmemB, heq⟩ := List.mem_map.mp hmem
              subst heq
              have hbounds := hAs.2.2.2.2.1 nm off hmemB
              exact ⟨hmemB, lookupLabel_of_nodup_mem hAs.2.2.2.1 hmemB, hbounds.1, hbounds.2⟩
            · intro r hmem
              have ⟨hm4, hlt⟩ := hrelWf r hmem
              have ⟨hadd, hneS⟩ := hmeta r hmem
              exact ⟨hm4, heqPc ▸ hlt, hadd, hneS⟩

/-- General structural soundness of `lowerDirectives`: connects `dirs` directly to emitted bytes,
labels, and relocations via `Arm64RelocDirsSound` (no unconstrained `∃ dirsForAsm`) and proves
all emitted relocations are 4-byte aligned within `[0, lm.blob.codeEnd)` with `addend = 0`. -/
public theorem lowerDirectives_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm) :
    (∃ choices : RelaxChoices,
      (lm.relocs = [] → assembleArm64 dirs choices = .ok lm.blob) ∧
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) dirs lm.relocs 0) ∧
    lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
    lm.blob.codeEnd ≤ lm.blob.poolStart ∧
    lm.blob.codeEnd % 4 = 0 ∧
    (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
    (∀ r ∈ lm.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ lm.blob.codeEnd) ∧
    lm.loopAlign = loopAlign := by
  obtain ⟨choices, hcl, hsz, hle, hce4, hp8, _, _, _, hrelDirs, hrelWf, _, hloop⟩ :=
    lowerDirectives_reloc_sound globals dirs loopAlign bindLocal lm h
  exact ⟨⟨choices, hcl, hrelDirs⟩, hsz, hle, hce4, hp8,
    fun r hr => let ⟨h1, h2, _, _⟩ := hrelWf r hr; ⟨h1, h2⟩, hloop⟩

/-- Closed-module (`lm.relocs = []`) soundness of `lowerDirectives` grounded directly in
`Arm64/AsmV2.Sound.assembleArm64_sound` (`ArmXmlSpec` + `ArmMatchesKraken`), covering BOTH
`loopAlign = false` and `loopAlign = true`. -/
public theorem lowerDirectives_closed_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : RelaxChoices,
      assembleArm64 dirs choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) dirs 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  rcases hs.1 with ⟨choices, hcl, _⟩
  have ha := hcl hno
  have ⟨h1, h2, h3, h4, _, h6, h7⟩ := assembleArm64_sound dirs choices lm.blob ha
  exact ⟨choices, ha, h1, h2, h3, h4, h6, h7⟩

/-- ELF64 input well-formedness for `toElf64Input lm exportSyms?`: targets `EM_AARCH64`, sets
`.text` alignment (`16` when `loopAlign = true`, else `4`/`8` by literal-pool presence), carries
`$x` at `0` (and 8-byte aligned `$d` at `lm.blob.poolStart` when literal pools are non-empty),
and every relocation is 4-byte aligned and strictly within `.text`. -/
public theorem toElf64Input_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .aarch64 ∧ inp.text = lm.blob.bytes ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    inp.textAlign =
      (if loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8) ∧
    (lm.blob.poolEntries ≠ [] →
      8 ≤ inp.textAlign ∧ inp.textAlign % 8 = 0 ∧ lm.blob.poolStart % 8 = 0 ∧
      { name := "$d", textOff := lm.blob.poolStart } ∈ inp.mapSyms) ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  dsimp only [toElf64Input, mkElf64Input, buildMapSyms]
  have hloop : lm.loopAlign = loopAlign := hs.2.2.2.2.2.2
  refine ⟨rfl, rfl, by by_cases hpe : lm.blob.poolEntries.isEmpty <;> simp [hpe],
    by simp [hloop], ?_, ?_⟩
  · intro hne
    have hbe : lm.blob.poolEntries.isEmpty = false := by
      cases hpe : lm.blob.poolEntries with | nil => exact absurd hpe hne | cons _ _ => rfl
    refine ⟨?_, ?_, hs.2.2.2.2.1 hne, by simp [hbe]⟩
    · cases loopAlign <;> simp [hloop, hbe]
    · cases loopAlign <;> simp [hloop, hbe]
  · intro r hr
    have ⟨hm4, hlt⟩ := hs.2.2.2.2.2.1 r hr
    refine ⟨hm4, ?_⟩
    have h1 := hs.2.1
    have h2 := hs.2.2.1
    omega

/-- Every defined symbol in `toElf64Input lm exportSyms?` is marked `STT_FUNC` (`isFunc = true`). -/
public theorem toElf64Input_syms_func (lm : ElfLoweredModule)
    (exportSyms? : Option (List String) := none) :
    ∀ s ∈ (toElf64Input lm exportSyms?).syms, s.isDefined = true → s.isFunc = true := by
  intro s hs hdef
  dsimp only [toElf64Input, mkElf64Input] at hs
  rcases List.mem_append.mp hs with hMem | hMem
  · clear hdef; dsimp only [collectDefinedSyms] at hMem
    suffices hAux : ∀ (isH : String → Bool) (ls : List ElfLabel),
        s ∈ computeDefinedSymsAux lm.blob.codeEnd isH ls → s.isFunc = true from
      hAux _ _ hMem
    intro isH ls hM
    induction ls with
    | nil => cases hM
    | cons lbl rest ih =>
      rcases List.mem_cons.mp hM with rfl | hR; · rfl
      · exact ih hR
  · exfalso
    suffices hAux : ∀ (seen : Std.HashSet String) (acc : List ElfSymDef)
        (rs : List ElfReloc), (∀ a ∈ acc, a.isDefined = false) →
        s ∈ collectExternSymsAux seen acc rs → s.isDefined = false by
      have hf := hAux _ _ _ (fun _ h0 => by cases h0) hMem
      rw [hdef] at hf; cases hf
    intro seen acc rs hacc hM
    induction rs generalizing seen acc with
    | nil => exact hacc s (List.mem_reverse.mp hM)
    | cons r rest ih =>
      change s ∈ (if seen.contains r.sym then collectExternSymsAux seen acc rest
        else collectExternSymsAux (seen.insert r.sym)
          ({ name := r.sym, textOff := 0, isGlobal := true, isDefined := false } :: acc) rest) at hM
      cases hct : seen.contains r.sym
      · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hM
        exact ih _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact hacc a ha') hM
      · simp only [hct, ↓reduceIte] at hM
        exact ih seen acc hacc hM

private theorem hashSet_contains_foldl_relocs (rs : List ElfReloc) (s0 : Std.HashSet String)
    (nm : String) (h : s0.contains nm = true ∨ ∃ r ∈ rs, r.sym = nm) :
    (rs.foldl (fun s r => s.insert r.sym) s0).contains nm = true := by
  induction rs generalizing s0 with
  | nil =>
    rcases h with h0 | ⟨_, hmem, _⟩
    · exact h0
    · cases hmem
  | cons r rest ih =>
    apply ih
    rcases h with h0 | ⟨r', hmem, hsym⟩
    · exact Or.inl (by simp [Std.HashSet.contains_insert, h0])
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl (by simp [Std.HashSet.contains_insert, hsym])
      · exact Or.inr ⟨r', hrest, hsym⟩

private theorem collectDefinedSyms_mem_of_label {codeEnd : Nat} {isH : String → Bool}
    {ls : List ElfLabel} {lbl : ElfLabel} (hmem : lbl ∈ ls) :
    ∃ s ∈ computeDefinedSymsAux codeEnd isH ls,
      s.name = lbl.name ∧ s.textOff = lbl.offset ∧
      s.isGlobal = lbl.isGlobal ∧ s.isDefined = true := by
  induction ls with
  | nil => cases hmem
  | cons x rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
    · obtain ⟨s, hs, h1, h2, h3, h4⟩ := ih hrest
      exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2, h3, h4⟩

private theorem collectExternSymsAux_not_mem_seen (seen : Std.HashSet String)
    (acc : List ElfSymDef) (rs : List ElfReloc) (nm : String)
    (hseen : seen.contains nm = true) (hacc : ∀ a ∈ acc, a.name ≠ nm) :
    ∀ s ∈ collectExternSymsAux seen acc rs, s.name ≠ nm := by
  induction rs generalizing seen acc with
  | nil => intro s hs; exact hacc s (List.mem_reverse.mp hs)
  | cons r rest ih =>
    intro s hs
    change s ∈ (if seen.contains r.sym then collectExternSymsAux seen acc rest
      else collectExternSymsAux (seen.insert r.sym)
        ({ name := r.sym, textOff := 0, isGlobal := true, isDefined := false } :: acc) rest) at hs
    cases hct : seen.contains r.sym
    · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hs
      have hne : r.sym ≠ nm := by
        intro heq; subst heq; rw [hseen] at hct; cases hct
      exact ih (seen.insert r.sym)
        ({ name := r.sym, textOff := 0, isGlobal := true, isDefined := false } :: acc)
        (by simp [Std.HashSet.contains_insert, hseen])
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hne
          · exact hacc a ha') s hs
    · simp only [hct, ↓reduceIte] at hs
      exact ih seen acc hseen hacc s hs

private theorem hashSet_contains_foldl_names (ns : List String) (s0 : Std.HashSet String)
    (nm : String) (h : s0.contains nm = true ∨ nm ∈ ns) :
    (ns.foldl (fun s x => s.insert x) s0).contains nm = true := by
  induction ns generalizing s0 with
  | nil => rcases h with h0 | hm; exact h0; cases hm
  | cons x rest ih =>
    apply ih
    rcases h with h0 | hm
    · exact Or.inl (by simp [Std.HashSet.contains_insert, h0])
    · rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl (by simp [Std.HashSet.contains_insert])
      · exact Or.inr hrest

/-- Every defined label in `lm.blob.labels` (including local block labels `.L*`) that is
referenced by a relocation in `lm.relocs` is emitted as a defined symbol in `.text` (and never
as `SHN_UNDEF` `STB_GLOBAL`). -/
public theorem toElf64Input_defined_reloc_not_undef (globals : List String)
    (dirs : List Directive) (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (exportSyms? : Option (List String) := none)
    {r : ElfReloc} (hr : r ∈ lm.relocs) {off : Nat} (hdef : (r.sym, off) ∈ lm.blob.labels) :
    (∃ s ∈ (toElf64Input lm exportSyms?).syms,
      s.name = r.sym ∧ s.textOff = off ∧ s.isDefined = true) ∧
    (∀ s ∈ (toElf64Input lm exportSyms?).syms, s.name = r.sym → s.isDefined = true) := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind] at h
  cases hp : planLayout loopAlign (if loopAlign then loopAlignHeaderSet dirs else {}) dirs with
  | error _ => simp [hp] at h
  | ok plan =>
    simp only [hp] at h
    cases hg : buildGlobalSet globals plan.labelsMap with
    | error _ => simp [hg] at h
    | ok gset =>
      simp only [hg] at h
      cases hrew : rewriteRelocDirs { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 }
          (fun sym => (!bindLocal && gset.contains sym) || !plan.labelsMap.contains sym)
          0 [] [] dirs with
      | error _ => simp [hrew] at h
      | ok res =>
        rcases res with ⟨dirsRewritten, relocs, endPc⟩
        simp only [hrew] at h
        cases ha : assembleArm64 (if relocs.isEmpty then dirs else dirsRewritten)
            { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 } with
        | error _ => rw [ha] at h; contradiction
        | ok blob =>
          rw [ha] at h; dsimp only at h
          by_cases hne : (endPc != blob.codeEnd) = true
          · simp [hne, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
          · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq] at h
            subst h
            let relSet : Std.HashSet String :=
              relocs.foldl (fun s r => s.insert r.sym) {}
            let lbls : List ElfLabel := blob.labels.map fun (nm, o) =>
              ElfLabel.mk nm o (gset.contains nm)
                (!gset.contains nm &&
                  LeanQbe.T.PrintAlignCommon.isLocalLabel nm &&
                  !relSet.contains nm)
            have hrelMem : relSet.contains r.sym = true :=
              hashSet_contains_foldl_relocs relocs {} r.sym (Or.inr ⟨r, hr, rfl⟩)
            have hlblMem : ElfLabel.mk r.sym off (gset.contains r.sym) false ∈
                lbls.filter (!·.isLocalBlock) := by
              rw [List.mem_filter]
              refine ⟨?_, rfl⟩
              rw [List.mem_map]
              exact ⟨(r.sym, off), hdef, by simp [hrelMem]⟩
            obtain ⟨sd, hsdMem, hsdNm, hsdOff, _, hsdDef⟩ :=
              collectDefinedSyms_mem_of_label hlblMem
            have hsdIn : sd ∈ collectDefinedSyms lbls blob.codeEnd exportSyms? := hsdMem
            have hnmIn :
                r.sym ∈ (collectDefinedSyms lbls blob.codeEnd exportSyms?).map (·.name) := by
              rw [List.mem_map]; exact ⟨sd, hsdIn, hsdNm⟩
            refine ⟨⟨sd, List.mem_append_left _ hsdIn, hsdNm, hsdOff, hsdDef⟩, ?_⟩
            intro s hs hsnm
            dsimp only [toElf64Input, mkElf64Input] at hs
            rcases List.mem_append.mp hs with hL | hR
            · dsimp only [collectDefinedSyms] at hL
              suffices hAux : ∀ (isH : String → Bool) (ls : List ElfLabel),
                  s ∈ computeDefinedSymsAux blob.codeEnd isH ls → s.isDefined = true from
                hAux _ _ hL
              intro isH ls hM
              induction ls with
              | nil => cases hM
              | cons _ _ ih =>
                rcases List.mem_cons.mp hM with rfl | hrest
                · rfl
                · exact ih hrest
            · exfalso
              dsimp only [collectExternSyms] at hR
              have hseen := hashSet_contains_foldl_names _ {} r.sym (Or.inr hnmIn)
              exact collectExternSymsAux_not_mem_seen _ [] relocs r.sym hseen
                (fun _ hm => nomatch hm) s hR hsnm

/-- ELF64 `.rodata` input well-formedness for `toElf64InputRo lm packed exportSyms?` (`P1-10`,
`P2-7`): preserves 16-byte `.text` alignment when `loopAlign = true` (else `4`/`8` by literal-pool
presence), satisfies `isPow2Nat inp.textAlign ∧ inp.textAlign ≤ 64`, keeps every relocation
4-byte aligned in `.text`, and preserves every `.rodata` symbol (including 0-byte definitions) as
a defined `STT_OBJECT` in `.rodata` (never dropped into spurious `SHN_UNDEF`). -/
public theorem toElf64InputRo_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (packed : LeanQbe.T.PackedRodata)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64InputRo lm packed exportSyms?
    inp.mach = .aarch64 ∧ inp.text = lm.blob.bytes ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    inp.textAlign =
      (if loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8) ∧
    (isPow2Nat inp.textAlign = true ∧ inp.textAlign ≤ 64) ∧
    (lm.blob.poolEntries ≠ [] →
      8 ≤ inp.textAlign ∧ inp.textAlign % 8 = 0 ∧ lm.blob.poolStart % 8 = 0 ∧
      { name := "$d", textOff := lm.blob.poolStart } ∈ inp.mapSyms) ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size) ∧
    inp.rodata =
      (if !packed.entries.isEmpty && packed.bytes.isEmpty
       then ByteArray.mk #[0] else packed.bytes) ∧
    inp.rodataAlign = packed.maxAlign ∧
    (∀ e ∈ packed.entries,
      (∃ s ∈ inp.syms,
        s.name = e.name ∧ s.textOff = e.offset ∧ s.size = e.size ∧
        s.isGlobal = e.isGlobal ∧ s.isDefined = true ∧ s.isFunc = false ∧ s.inRodata = true) ∧
      (∀ s ∈ inp.syms, s.name = e.name → s.isDefined = true)) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  dsimp only [toElf64InputRo, mkElf64InputWithRodata, buildMapSyms]
  have hloop : lm.loopAlign = loopAlign := hs.2.2.2.2.2.2
  have hta : (if lm.loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8) =
      (if loopAlign then 16 else if lm.blob.poolEntries.isEmpty then 4 else 8) := by
    simp [hloop]
  refine ⟨rfl, rfl, by by_cases hpe : lm.blob.poolEntries.isEmpty <;> simp [hpe], hta, ?_, ?_, ?_,
    rfl, rfl, ?_⟩
  · rw [hloop]; cases loopAlign <;> cases lm.blob.poolEntries.isEmpty <;> decide
  · intro hne
    have hbe : lm.blob.poolEntries.isEmpty = false := by
      cases hpe : lm.blob.poolEntries with | nil => exact absurd hpe hne | cons _ _ => rfl
    refine ⟨?_, ?_, hs.2.2.2.2.1 hne, by simp [hbe]⟩
    · cases loopAlign <;> simp [hloop, hbe]
    · cases loopAlign <;> simp [hloop, hbe]
  · intro r hr
    have ⟨hm4, hlt⟩ := hs.2.2.2.2.2.1 r hr
    have h1 := hs.2.1
    have h2 := hs.2.2.1
    exact ⟨hm4, by omega⟩
  · intro e he
    let defFnSyms := collectDefinedSyms lm.labels lm.blob.codeEnd exportSyms?
    let roSyms : List ElfSymDef := packed.entries.map fun e =>
      { name := e.name, textOff := e.offset, isGlobal := e.isGlobal, isDefined := true,
        size := e.size, isFunc := false, isHidden := false, inRodata := true }
    let sE : ElfSymDef :=
      { name := e.name, textOff := e.offset, isGlobal := e.isGlobal, isDefined := true,
        size := e.size, isFunc := false, isHidden := false, inRodata := true }
    have hsE_ro : sE ∈ roSyms := List.mem_map.mpr ⟨e, he, rfl⟩
    have hsE_def : sE ∈ defFnSyms ++ roSyms := List.mem_append_right _ hsE_ro
    have hnmIn : e.name ∈ (defFnSyms ++ roSyms).map (·.name) :=
      List.mem_map.mpr ⟨sE, hsE_def, rfl⟩
    refine ⟨⟨sE, List.mem_append_left _ hsE_def, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro s hsMem hnm
    rcases List.mem_append.mp hsMem with hDef | hExt
    · rcases List.mem_append.mp hDef with hFn | hRo
      · dsimp only [defFnSyms, collectDefinedSyms] at hFn
        suffices hAux : ∀ (isH : String → Bool) (ls : List ElfLabel),
            s ∈ computeDefinedSymsAux lm.blob.codeEnd isH ls → s.isDefined = true from
          hAux _ _ hFn
        intro isH ls hM
        induction ls with
        | nil => cases hM
        | cons _ _ ih =>
          rcases List.mem_cons.mp hM with rfl | hrest
          · rfl
          · exact ih hrest
      · obtain ⟨e', _, rfl⟩ := List.mem_map.mp hRo
        rfl
    · exfalso
      dsimp only [collectExternSyms] at hExt
      have hseen := hashSet_contains_foldl_names _ {} e.name (Or.inr hnmIn)
      exact collectExternSymsAux_not_mem_seen _ [] lm.relocs e.name hseen
        (fun _ hm => nomatch hm) s hExt hnm

end LeanQbe.T.Arm64.AsmV2
