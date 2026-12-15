module

import LeanQbe.T.Examples.Kissat.Proofs.Lib.DimacsDoc
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.CodeBlob
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.DimacsDoc
meta import LeanQbe.T.AsmV2.Elf64Sound
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.CodeBlob
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Kissat Correctness Guarantees PR-KG-3a Regression Suite (`KissatGuarantees3aTest`)

Verifies:
1. Declarative `DimacsDoc` grammar equivalence (`parseDimacs_eq_dimacsDoc`), uniqueness,
   `StandardDimacsDoc` subset soundness, and corner cases (`\r\n`, tabs, comments, EOF comment,
   empty CNF, empty clause, `INT32_MIN`, `-0`, `2^28` bound overflow, clause count mismatch,
   trailing junk, SATLIB `%`).
2. `Elf64Sound` (`serializeElf64_sound`, `serializeElf64_text_exact`, `serializeElf64_no_relocs`,
   `serializeElf64_global_func_sym`, `serializeCodeBlobElf64_sound`) across x86-64 and AArch64
   closed and relocated `ET_REL` objects (with and without `.rodata`).
3. `<= std3` axiom purity and non-`unsafe` status across every public theorem in `DimacsDoc` and
   `Elf64Sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatGuarantees3aTest

open Lean Lean.Meta
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Declarative `DimacsDoc` Equivalence & Corner Cases -/

private theorem check_dimacsDoc_crlf :
    DimacsDoc (asciiBytes "c crlf comment\r\np cnf 2 1\r\n1 -2 0\r\n")
      (CNF.mk #[CNF.Clause.ofLiterals [(1, true), (2, false)]]) :=
  (parseDimacs_eq_dimacsDoc _ _).mp parseDimacs_crlf

private theorem check_dimacsDoc_tabs :
    DimacsDoc (asciiBytes "p\tcnf\t2\t1\n1\t-2\t0\n")
      (CNF.mk #[CNF.Clause.ofLiterals [(1, true), (2, false)]]) :=
  (parseDimacs_eq_dimacsDoc _ _).mp parseDimacs_tabs

private theorem check_dimacsDoc_comments :
    DimacsDoc
      (asciiBytes "c lead\np cnf 2 2\nc mid\n1 c inline\n2 0\nc between\n-1 0\nc end\n")
      (CNF.mk #[
        CNF.Clause.ofLiterals [(1, true), (2, true)],
        CNF.Clause.ofLiterals [(1, false)]
      ]) :=
  (parseDimacs_eq_dimacsDoc _ _).mp parseDimacs_comments

private theorem check_dimacsDoc_comment_eof :
    DimacsDoc (asciiBytes "p cnf 1 1\n1 0\nc trailing without newline")
      (CNF.mk #[CNF.Clause.ofLiterals [(1, true)]]) :=
  (parseDimacs_eq_dimacsDoc _ _).mp parseDimacs_comment_eof

private theorem check_dimacsDoc_empty_cnf :
    DimacsDoc (asciiBytes "p cnf 0 0\n") CNF.empty :=
  (parseDimacs_eq_dimacsDoc _ _).mp parseDimacs_empty_cnf

private theorem check_dimacsDoc_empty_clause :
    DimacsDoc (asciiBytes "p cnf 1 1\n0\n") (CNF.mk #[CNF.Clause.ofLiterals []]) :=
  (parseDimacs_eq_dimacsDoc _ _).mp parseDimacs_empty_clause

private theorem check_dimacsDoc_rejects_int32_min :
    ∀ cnf, ¬DimacsDoc (asciiBytes "p cnf 1 1\n-2147483648 0\n") cnf :=
  not_dimacsDoc_int32_min

private theorem check_dimacsDoc_rejects_neg_zero :
    ∀ cnf, ¬DimacsDoc (asciiBytes "p cnf 1 1\n-0 0\n") cnf := by
  intro cnf h
  have hp := (parseDimacs_eq_dimacsDoc _ _).mpr h
  rw [parseDimacs_neg_zero_reject] at hp
  cases hp

private theorem check_dimacsDoc_rejects_bound_overflow :
    ∀ cnf, ¬DimacsDoc (asciiBytes "p cnf 268435456 0\n") cnf := by
  intro cnf h
  have hp := (parseDimacs_eq_dimacsDoc _ _).mpr h
  rw [parseDimacs_bound_overflow_reject] at hp
  cases hp

private theorem check_dimacsDoc_rejects_nc_mismatch :
    ∀ cnf, ¬DimacsDoc (asciiBytes "p cnf 1 2\n1 0\n") cnf := by
  intro cnf h
  have hp := (parseDimacs_eq_dimacsDoc _ _).mpr h
  rw [parseDimacs_nc_mismatch_reject] at hp
  cases hp

private theorem check_dimacsDoc_rejects_trailing_junk :
    ∀ cnf, ¬DimacsDoc (asciiBytes "p cnf 1 1\n1 0\njunk\n") cnf :=
  not_dimacsDoc_trailing_junk

private theorem check_dimacsDoc_rejects_satlib_percent :
    ∀ cnf, ¬DimacsDoc (asciiBytes "p cnf 1 1\n1 0\n%\n0\n") cnf := by
  intro cnf h
  have hp := (parseDimacs_eq_dimacsDoc _ _).mpr h
  rw [parseDimacs_satlib_percent_reject] at hp
  cases hp

private theorem check_dimacsDoc_unique_inst
    {bs : List UInt8} {c1 c2 : CNF Nat}
    (h1 : DimacsDoc bs c1) (h2 : DimacsDoc bs c2) :
    c1 = c2 :=
  dimacsDoc_unique h1 h2

private theorem check_standard_dimacs_inst
    {bs : List UInt8} {cnf : CNF Nat}
    (h : StandardDimacsDoc bs cnf) :
    parseDimacs bs = some cnf :=
  standardDimacsDoc_sound h

/-! ## 2. `Elf64Sound` Concrete Checks (x86-64 & AArch64, Closed & Relocated) -/

private meta def sampleX64Closed : Elf64Input := {
  mach := .x86_64
  text := ByteArray.mk #[0x90, 0x90, 0x90, 0x90, 0xb8, 0x14, 0x00, 0x00, 0x00, 0xc3]
  textAlign := 16
  syms := [
    { name := "helper", textOff := 0, size := 4,
      isGlobal := false, isDefined := true, isFunc := true },
    { name := "kissat_solve_bytes", textOff := 4, size := 6,
      isGlobal := true, isDefined := true, isFunc := true }
  ]
  relocs := []
}

private meta def sampleArm64Rodata : Elf64Input := {
  mach := .aarch64
  text := ByteArray.mk #[0x80, 0x02, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6]
  textAlign := 16
  rodata := ByteArray.mk #[0x01, 0x02, 0x03, 0x04]
  syms := [
    { name := "kissat_solve_bytes", textOff := 0, size := 8,
      isGlobal := true, isDefined := true, isFunc := true }
  ]
  mapSyms := [{ name := "$x", textOff := 0 }]
  relocs := []
}

private meta def sampleX64Reloc : Elf64Input := {
  mach := .x86_64
  text := ByteArray.mk #[0xe8, 0x00, 0x00, 0x00, 0x00, 0xc3]
  textAlign := 16
  syms := [
    { name := "caller", textOff := 0, size := 6,
      isGlobal := true, isDefined := true, isFunc := true }
  ]
  relocs := [
    { offset := 1, kind := .x86_64Plt32, sym := "ext_callee", addend := -4 }
  ]
}

private theorem check_elf64_sound_types :
    (∀ inp elf, serializeElf64 inp = .ok elf → Nonempty (Elf64SoundWitness inp elf)) ∧
    (∀ inp elf, serializeElf64 inp = .ok elf →
      64 + inp.text.size ≤ elf.size ∧ elf.extract 64 (64 + inp.text.size) = inp.text) ∧
    (∀ inp elf, serializeElf64 inp = .ok elf → inp.relocs = [] →
      ∃ w : Elf64SoundWitness inp elf,
        let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
        w.shdrs[relaIdx]!.shSize = 0) ∧
    (∀ (blob : CodeBlob) (symName : String) (textAlign : Nat) (elf : ByteArray),
      serializeCodeBlobElf64 blob symName textAlign = .ok elf →
      64 + blob.bytes.size ≤ elf.size ∧
      elf.extract 64 (64 + blob.bytes.size) = blob.bytes ∧
      readU16LE elf 16 = 1 ∧
      readU16LE elf 18 = elfMachineCode blob.arch.toElfMach) :=
  ⟨serializeElf64_sound, serializeElf64_text_exact,
   serializeElf64_no_relocs, serializeCodeBlobElf64_sound⟩

private meta def verifyElfBytes (label : String) (inp : Elf64Input) : MetaM Unit := do
  let elf ← match serializeElf64 inp with
    | .ok b => pure b
    | .error e => throwError "{label}: serializeElf64 failed: {e}"
  if elf.size < 64 + inp.text.size then
    throwError "{label}: ELF too short ({elf.size})"
  if elf.extract 64 (64 + inp.text.size) != inp.text then
    throwError "{label}: .text mismatch at offset 64"
  if elf.extract 0 4 != ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46] then
    throwError "{label}: bad ELF magic"
  if readU16LE elf 16 != 1 then
    throwError "{label}: e_type != ET_REL (1)"
  if readU16LE elf 18 != elfMachineCode inp.mach then
    throwError "{label}: e_machine mismatch"
  let shoff := (readU64LE elf 40).toNat
  let shnum := readU16LE elf 60
  let wantShnum := if inp.rodata.isEmpty then 7 else 8
  if shnum != wantShnum then
    throwError "{label}: expected e_shnum={wantShnum}, got {shnum}"
  if shoff % 8 != 0 || shoff + 64 * shnum != elf.size then
    throwError "{label}: inconsistent shoff={shoff}, shnum={shnum}, size={elf.size}"
  -- Check .text shdr (index 1): SHT_PROGBITS (1), SHF_ALLOC | SHF_EXECINSTR (6, W^X)
  let textSh := shoff + 64
  if readU32LE elf (textSh + 4) != 1 || (readU64LE elf (textSh + 8)).toNat != 6 then
    throwError "{label}: .text shdr type/flags invalid (expected PROGBITS, AX)"
  -- Check .note.GNU-stack NX (sh_flags == 0)
  let noteIdx := if inp.rodata.isEmpty then 2 else 3
  let noteSh := shoff + 64 * noteIdx
  if readU32LE elf (noteSh + 4) != 1 || (readU64LE elf (noteSh + 8)).toNat != 0 ||
      (readU64LE elf (noteSh + 32)).toNat != 0 then
    throwError "{label}: .note.GNU-stack is not NX empty PROGBITS"
  -- Check .rela.text sh_size == 24 * relocs.length
  let relaSh := shoff + 64 * (noteIdx + 1)
  if (readU64LE elf (relaSh + 32)).toNat != 24 * inp.relocs.length then
    throwError "{label}: .rela.text sh_size mismatch"

run_meta do
  verifyElfBytes "x64-closed" sampleX64Closed
  verifyElfBytes "arm64-rodata" sampleArm64Rodata
  verifyElfBytes "x64-reloc" sampleX64Reloc

/-! ## 3. `<= std3` Axiom Audit & Non-`unsafe` Check -/

run_meta checkDeclsStd3 [
  ``check_dimacsDoc_crlf,
  ``check_dimacsDoc_tabs,
  ``check_dimacsDoc_comments,
  ``check_dimacsDoc_comment_eof,
  ``check_dimacsDoc_empty_cnf,
  ``check_dimacsDoc_empty_clause,
  ``check_dimacsDoc_rejects_int32_min,
  ``check_dimacsDoc_rejects_neg_zero,
  ``check_dimacsDoc_rejects_bound_overflow,
  ``check_dimacsDoc_rejects_nc_mismatch,
  ``check_dimacsDoc_rejects_trailing_junk,
  ``check_dimacsDoc_rejects_satlib_percent,
  ``check_dimacsDoc_unique_inst,
  ``check_standard_dimacs_inst,
  ``check_elf64_sound_types,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_eq_dimacsDoc,
  ``LeanQbe.T.Examples.Kissat.Spec.dimacsDoc_unique,
  ``LeanQbe.T.Examples.Kissat.Spec.standardDimacsDoc_sound,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_crlf,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_tabs,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_comments,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_comment_eof,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_empty_cnf,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_empty_clause,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_int32_min_reject,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_neg_zero_reject,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_bound_overflow_reject,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_nc_mismatch_reject,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_trailing_junk_reject,
  ``LeanQbe.T.Examples.Kissat.Spec.parseDimacs_satlib_percent_reject,
  ``LeanQbe.T.Examples.Kissat.Spec.not_dimacsDoc_int32_min,
  ``LeanQbe.T.Examples.Kissat.Spec.not_dimacsDoc_trailing_junk,
  ``LeanQbe.T.AsmV2.Elf64Sound.pushEhdr_fields,
  ``LeanQbe.T.AsmV2.Elf64Sound.buildSymTab_sound,
  ``LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_sound,
  ``LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_text_exact,
  ``LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_no_relocs,
  ``LeanQbe.T.AsmV2.Elf64Sound.serializeElf64_global_func_sym,
  ``LeanQbe.T.AsmV2.Elf64Sound.serializeCodeBlobElf64_sound
]

end LeanQbeTest.T.KissatGuarantees3aTest
