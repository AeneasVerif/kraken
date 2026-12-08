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
1. `.p2align 4` function-entry and zero-fallthrough backward-branch loop-header `RelaxChoices`
   padding (`!isLocalLabel` + `PrintAlign.detectNoFallLoopHeaders`).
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

@[expose] public def rewriteRelocDirs (choices : RelaxChoices)
    (isGlobalOrExt : String → Bool) (curPc : Nat)
    (accDirs : List Directive) (accRelocs : List ElfReloc) :
    List Directive → Except String (List Directive × List ElfReloc × Nat)
  | [] => .ok (accDirs.reverse, accRelocs.reverse, curPc)
  | d :: rest =>
    match d with
    | .label l =>
      let pc' := curPc + 4 * choices.padNopsBeforeLabel l
      rewriteRelocDirs choices isGlobalOrExt pc' (.label l :: accDirs) accRelocs rest
    | .instr ⟨.W64, .B (.label sym)⟩ =>
      if sym.isEmpty then .error "B: empty branch target symbol"
      else if isGlobalOrExt sym then
        let r : ElfReloc := { offset := curPc, sym, kind := .aarch64Jump26, addend := 0 }
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .B (.int64 0)⟩ :: accDirs) (r :: accRelocs) rest
      else
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .B (.label sym)⟩ :: accDirs) accRelocs rest
    | .instr ⟨.W64, .BL (.label sym)⟩ =>
      if sym.isEmpty then .error "BL: empty call target symbol"
      else if isGlobalOrExt sym then
        let r : ElfReloc := { offset := curPc, sym, kind := .aarch64Call26, addend := 0 }
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .BL (.int64 0)⟩ :: accDirs) (r :: accRelocs) rest
      else
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .BL (.label sym)⟩ :: accDirs) accRelocs rest
    | .instr ⟨.W64, .ADR dst (.label sym)⟩ =>
      if sym.isEmpty then .error "ADR: empty target symbol"
      else if isGlobalOrExt sym then
        let r : ElfReloc := { offset := curPc, sym, kind := .aarch64AdrPrelLo21, addend := 0 }
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .ADR dst (.int64 0)⟩ :: accDirs) (r :: accRelocs) rest
      else
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .ADR dst (.label sym)⟩ :: accDirs) accRelocs rest
    | .instr ⟨.W64, .ADRP dst (.label sym)⟩ =>
      if sym.isEmpty then .error "ADRP: empty target symbol"
      else
        let r : ElfReloc := { offset := curPc, sym, kind := .aarch64AdrPrelPgHi21, addend := 0 }
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨.W64, .ADRP dst (.int64 0)⟩ :: accDirs) (r :: accRelocs) rest
    | .instr ⟨w, .ADD_e rd rn (.imm ⟨.lo12 (.label sym), .S0⟩)⟩ =>
      if sym.isEmpty then .error "ADD :lo12: empty target symbol"
      else
        let r : ElfReloc := { offset := curPc, sym, kind := .aarch64AddAbsLo12Nc, addend := 0 }
        rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
          (.instr ⟨w, .ADD_e rd rn (.imm ⟨.int64 0, .S0⟩)⟩ :: accDirs) (r :: accRelocs) rest
    | .instr ins =>
      rewriteRelocDirs choices isGlobalOrExt (curPc + 4)
        (.instr ins :: accDirs) accRelocs rest
    | .byteArray _ =>
      .error "ElfLower: .byteArray directive is not supported in AArch64 code stream"
    | .word _ _ =>
      .error "ElfLower: .word directive is not supported in AArch64 code stream"

/-- Lower `dirs` with exported `.globl` names `globals` into an `ElfLoweredModule` via
`Arm64/AsmV2.assembleArm64`. When `loopAlign = true`, non-local function entries and
zero-fallthrough backward-branch loop headers are padded with `.p2align 4` `NOP` words via
`RelaxChoices`. When `bindDefinedGlobalsLocally = true`, intra-module `B`/`BL` calls/jumps to
defined globals resolve directly with zero relocations. -/
@[expose] public def lowerDirectives (globals : List String) (dirs : List Directive)
    (loopAlign : Bool := true) (bindDefinedGlobalsLocally : Bool := false) :
    Except String ElfLoweredModule := do
  let loopHdrs : Std.HashSet String :=
    if loopAlign then
      (LeanQbe.T.Arm64.detectNoFallLoopHeaders dirs).foldl (fun s l => s.insert l) {}
    else {}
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
  pure { blob, labels, relocs, globals }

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
    (if lm.blob.poolEntries.isEmpty then 4 else 8)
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

/-! ## Constructive Soundness Theorems (`<= std3`) -/

private theorem rewriteRelocDirs_pc_le (choices : RelaxChoices)
    (isGlobalOrExt : String → Bool) :
    ∀ (dirs : List Directive) (curPc : Nat)
      (accDirs : List Directive) (accRelocs : List ElfReloc)
      (outDirs : List Directive) (outRelocs : List ElfReloc) (endPc : Nat),
      rewriteRelocDirs choices isGlobalOrExt curPc accDirs accRelocs dirs =
        .ok (outDirs, outRelocs, endPc) →
      curPc ≤ endPc := by
  intro dirs
  induction dirs with
  | nil =>
    intro curPc accDirs accRelocs outDirs outRelocs endPc h
    simp only [rewriteRelocDirs, Except.ok.injEq, Prod.mk.injEq] at h
    omega
  | cons d rest ih =>
    intro curPc accDirs accRelocs outDirs outRelocs endPc h
    cases d with
    | label l =>
      simp only [rewriteRelocDirs] at h
      have := ih _ _ _ outDirs outRelocs endPc h
      omega
    | instr ins =>
      rcases ins with ⟨w, op⟩
      cases op with
      | B tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hExt : isGlobalOrExt sym = true
            · simp only [hExt, ↓reduceIte] at h
              have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
            · simp only [hExt, Bool.false_eq_true, ↓reduceIte] at h
              have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
        | _ =>
          simp only [rewriteRelocDirs] at h
          have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
      | BL tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hExt : isGlobalOrExt sym = true
            · simp only [hExt, ↓reduceIte] at h
              have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
            · simp only [hExt, Bool.false_eq_true, ↓reduceIte] at h
              have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
        | _ =>
          simp only [rewriteRelocDirs] at h
          have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
      | ADR dst tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hExt : isGlobalOrExt sym = true
            · simp only [hExt, ↓reduceIte] at h
              have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
            · simp only [hExt, Bool.false_eq_true, ↓reduceIte] at h
              have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
        | _ =>
          simp only [rewriteRelocDirs] at h
          have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
      | ADRP dst tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
        | _ =>
          simp only [rewriteRelocDirs] at h
          have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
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
                simp only [rewriteRelocDirs] at h
                by_cases hEmpty : sym.isEmpty = true
                · simp [hEmpty] at h
                · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
                  have := ih (curPc + 4) _ _ outDirs outRelocs endPc h; omega
              | S12 =>
                simp only [rewriteRelocDirs] at h
                have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
            | _ =>
              simp only [rewriteRelocDirs] at h
              have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
          | _ =>
            simp only [rewriteRelocDirs] at h
            have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
        | ext _ =>
          simp only [rewriteRelocDirs] at h
          have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
      | _ =>
        simp only [rewriteRelocDirs] at h
        have := ih (curPc + 4) _ accRelocs outDirs outRelocs endPc h; omega
    | byteArray _ => simp [rewriteRelocDirs] at h
    | word _ _ => simp [rewriteRelocDirs] at h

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
    simp only [rewriteRelocDirs, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact hacc r (List.mem_reverse.mp hr)
  | cons d rest ih =>
    intro curPc accDirs accRelocs outDirs outRelocs endPc hpc hacc h r hr
    cases d with
    | label l =>
      simp only [rewriteRelocDirs] at h
      refine ih _ _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
      intro r' hr'
      have ⟨hm, hle⟩ := hacc r' hr'
      exact ⟨hm, by omega⟩
    | instr ins =>
      rcases ins with ⟨w, op⟩
      cases op with
      | B tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hExt : isGlobalOrExt sym = true
            · simp only [hExt, ↓reduceIte] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              rcases List.mem_cons.mp hr' with rfl | hr''
              · exact ⟨hpc, Nat.le_refl _⟩
              · have ⟨hm, hle⟩ := hacc r' hr''; exact ⟨hm, by omega⟩
            · simp only [hExt, Bool.false_eq_true, ↓reduceIte] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
        | _ =>
          simp only [rewriteRelocDirs] at h
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
      | BL tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hExt : isGlobalOrExt sym = true
            · simp only [hExt, ↓reduceIte] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              rcases List.mem_cons.mp hr' with rfl | hr''
              · exact ⟨hpc, Nat.le_refl _⟩
              · have ⟨hm, hle⟩ := hacc r' hr''; exact ⟨hm, by omega⟩
            · simp only [hExt, Bool.false_eq_true, ↓reduceIte] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
        | _ =>
          simp only [rewriteRelocDirs] at h
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
      | ADR dst tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hExt : isGlobalOrExt sym = true
            · simp only [hExt, ↓reduceIte] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              rcases List.mem_cons.mp hr' with rfl | hr''
              · exact ⟨hpc, Nat.le_refl _⟩
              · have ⟨hm, hle⟩ := hacc r' hr''; exact ⟨hm, by omega⟩
            · simp only [hExt, Bool.false_eq_true, ↓reduceIte] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
        | _ =>
          simp only [rewriteRelocDirs] at h
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
      | ADRP dst tgt =>
        cases tgt with
        | label sym =>
          simp only [rewriteRelocDirs] at h
          by_cases hEmpty : sym.isEmpty = true
          · simp [hEmpty] at h
          · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
            refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
            intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr''
            · exact ⟨hpc, Nat.le_refl _⟩
            · have ⟨hm, hle⟩ := hacc r' hr''; exact ⟨hm, by omega⟩
        | _ =>
          simp only [rewriteRelocDirs] at h
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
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
                simp only [rewriteRelocDirs] at h
                by_cases hEmpty : sym.isEmpty = true
                · simp [hEmpty] at h
                · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
                  refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
                  intro r' hr'
                  rcases List.mem_cons.mp hr' with rfl | hr''
                  · exact ⟨hpc, Nat.le_refl _⟩
                  · have ⟨hm, hle⟩ := hacc r' hr''; exact ⟨hm, by omega⟩
              | S12 =>
                simp only [rewriteRelocDirs] at h
                refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
                intro r' hr'
                have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
            | _ =>
              simp only [rewriteRelocDirs] at h
              refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
              intro r' hr'
              have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
          | _ =>
            simp only [rewriteRelocDirs] at h
            refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
            intro r' hr'
            have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
        | ext _ =>
          simp only [rewriteRelocDirs] at h
          refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
          intro r' hr'
          have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
      | _ =>
        simp only [rewriteRelocDirs] at h
        refine ih (curPc + 4) _ _ outDirs outRelocs endPc (by omega) ?_ h r hr
        intro r' hr'
        have ⟨hm, hle⟩ := hacc r' hr'; exact ⟨hm, by omega⟩
    | byteArray _ => simp [rewriteRelocDirs] at h
    | word _ _ => simp [rewriteRelocDirs] at h

private theorem assembleArm64_codeEnd_le_poolStart (dirs : List Directive) (choices : RelaxChoices)
    (blob : Arm64CodeBlob) (h : assembleArm64 dirs choices = .ok blob) :
    blob.codeEnd ≤ blob.poolStart := by
  unfold assembleArm64 at h
  simp only [bind, Except.bind] at h
  cases h1 : pass1Aux choices dirs {} with
  | error _ => simp [h1] at h
  | ok st =>
    simp only [h1] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · simp only [Except.ok.injEq] at h
        subst h
        dsimp only
        split <;> omega

/-- General structural soundness of `lowerDirectives`: exposes the underlying `assembleArm64`
witness (including `assembleArm64_sound` invariants) and proves all emitted relocations are
4-byte aligned and within `[0, lm.blob.codeEnd)` with `lm.blob.codeEnd ≤ lm.blob.bytes.size`. -/
public theorem lowerDirectives_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm) :
    (∃ (dirsForAsm : List Directive) (choices : RelaxChoices),
      (lm.relocs = [] → dirsForAsm = dirs) ∧
      assembleArm64 dirsForAsm choices = .ok lm.blob) ∧
    lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
    lm.blob.codeEnd ≤ lm.blob.poolStart ∧
    lm.blob.codeEnd % 4 = 0 ∧
    (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
    (∀ r ∈ lm.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ lm.blob.codeEnd) := by
  unfold lowerDirectives at h
  simp only [bind, Except.bind] at h
  cases hp : planLayout loopAlign
    (if loopAlign then
      (LeanQbe.T.Arm64.detectNoFallLoopHeaders dirs).foldl (fun s l => s.insert l) {}
     else {}) dirs with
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
        have ha : assembleArm64 (if relocs.isEmpty then dirs else dirsRewritten)
            { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 } = .ok lm.blob ∧
            endPc = lm.blob.codeEnd ∧ relocs = lm.relocs := by
          cases ha' : assembleArm64 (if relocs.isEmpty then dirs else dirsRewritten)
              { padNopsBeforeLabel := fun l => plan.padMap.getD l 0 } with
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
              exact ⟨rfl, heqPc, rfl⟩
        rcases ha with ⟨ha, heqPc, rfl⟩
        have hAs := assembleArm64_sound _ _ lm.blob ha
        have hle := assembleArm64_codeEnd_le_poolStart _ _ lm.blob ha
        have hrel := rewriteRelocDirs_relocs_wf _ _ dirs 0 [] [] dirsRewritten lm.relocs endPc
          rfl (fun _ hm => nomatch hm) hr
        refine ⟨⟨_, _, fun h0 => by simp [h0], ha⟩, hAs.1, hle, hAs.2.1, hAs.2.2.1, ?_⟩
        intro r hmem
        have ⟨hm4, hlt⟩ := hrel r hmem
        exact ⟨hm4, heqPc ▸ hlt⟩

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
  rcases hs.1 with ⟨dirsForAsm, choices, hdir, ha⟩
  rw [hdir hno] at ha
  have ⟨h1, h2, h3, h4, _, h6, h7⟩ := assembleArm64_sound dirs choices lm.blob ha
  exact ⟨choices, ha, h1, h2, h3, h4, h6, h7⟩

/-- ELF64 input well-formedness for `toElf64Input lm exportSyms?`: targets `EM_AARCH64`,
carries `$x` at `0` (and 8-byte aligned `$d` at `lm.blob.poolStart` when literal pools are
non-empty), and every relocation is 4-byte aligned and strictly within `.text`. -/
public theorem toElf64Input_wf (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (exportSyms? : Option (List String) := none) :
    let inp := toElf64Input lm exportSyms?
    inp.mach = .aarch64 ∧ inp.text = lm.blob.bytes ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    (lm.blob.poolEntries ≠ [] → inp.textAlign = 8 ∧ lm.blob.poolStart % 8 = 0 ∧
      { name := "$d", textOff := lm.blob.poolStart } ∈ inp.mapSyms) ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size) := by
  have hs := lowerDirectives_sound globals dirs loopAlign bindLocal lm h
  dsimp only [toElf64Input, mkElf64Input, buildMapSyms]
  refine ⟨rfl, rfl, by by_cases hpe : lm.blob.poolEntries.isEmpty <;> simp [hpe], ?_, ?_⟩
  · intro hne
    have hbe : lm.blob.poolEntries.isEmpty = false := by
      cases hpe : lm.blob.poolEntries with | nil => exact absurd hpe hne | cons _ _ => rfl
    exact ⟨by simp [hbe], hs.2.2.2.2.1 hne, by simp [hbe]⟩
  · intro r hr
    have ⟨hm4, hlt⟩ := hs.2.2.2.2.2 r hr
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
      simp only [computeDefinedSymsAux, List.mem_cons] at hM
      rcases hM with rfl | hR; · rfl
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
      simp only [collectExternSymsAux] at hM
      split at hM
      · exact ih seen acc hacc hM
      · exact ih _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · rfl
          · exact hacc a ha') hM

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
    simp only [collectExternSymsAux] at hs
    split at hs
    · exact ih seen acc hseen hacc s hs
    · rename_i hnot
      have hne : r.sym ≠ nm := by
        intro heq; subst heq; exact hnot hseen
      exact ih (seen.insert r.sym)
        ({ name := r.sym, textOff := 0, isGlobal := true, isDefined := false } :: acc)
        (by simp [Std.HashSet.contains_insert, hseen])
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hne
          · exact hacc a ha') s hs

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
  cases hp : planLayout loopAlign
    (if loopAlign then
      (LeanQbe.T.Arm64.detectNoFallLoopHeaders dirs).foldl (fun s l => s.insert l) {}
     else {}) dirs with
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

end LeanQbe.T.Arm64.AsmV2
