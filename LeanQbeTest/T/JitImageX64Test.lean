module

import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.Elf64Read
import LeanQbe.T.Asm.JitImage
import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Amd64.Asm.LowerSound
import LeanQbe.T.Amd64.Asm.Decode
import LeanQbe.T.Amd64.Asm.JitImage
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.ScalarTarg
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Kissat.Plain
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.Elf64Read
meta import LeanQbe.T.Asm.JitImage
meta import LeanQbe.T.Amd64.Asm.Lower
meta import LeanQbe.T.Amd64.Asm.EmitElf
meta import LeanQbe.T.Amd64.Asm.LowerSound
meta import LeanQbe.T.Amd64.Asm.Decode
meta import LeanQbe.T.Amd64.Asm.JitImage
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.ScalarTarg
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.Kissat.Plain

/-!
# SysV x86-64 `JitImage` Gate G-J0 Tests (`JitImageX64Test`)

Verifies Phase J0 deliverables on SysV x86-64:
1. Constructive `<= std3` theorem witnesses composing `ofAmd64_spec`, `ofAmd64_decode_insn`,
   and `ofAmd64_decodeAll`.
2. Negative error-path tests (`ofAmd64` rejecting empty globals, missing globals, and modules
   with unresolved `R_X86_64_PLT32` relocations).
3. Lossless `JitImage.ofObj ∘ emitElf64` == `ofAmd64` roundtrip (exact `.text`, entry offsets,
   FNV-1a `digest`, `lm.relocs = []`, and `decodeAll` roundtrip) across representative
   `LeanQbe.T.programs`, `lratBytesModule` (`lrat_check_bytes`), and `KissatPlain`
   (`plainModule` / `kissat_solve_bytes`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.JitImageX64Test

open Lean Meta
open Kraken.X64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm

/-! ## 1. Constructive Soundness Theorem Witnesses (`<= std3`) -/

/-- Any `JitImage.ofAmd64` image carries a well-formed relocation-free `LoweredModule`,
verified FNV-1a digest, exact `emitText` bytes, per-instruction `decode`, and pure-code
`decodeAll` roundtrip. -/
theorem ofAmd64_sound_bundle (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : JitImage.ofAmd64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      lm.relocs = [] ∧
      img.arch = .x86_64 ∧
      img.text = emitText lm ∧
      img.text.size = lm.codeEnd ∧
      img.verifyDigest = true ∧
      (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) ∧
      (∀ li ∈ lm.insns,
        decode (img.text.data.toList.drop li.offset) =
          some (li.resolved,
            img.text.data.toList.drop (li.offset + (encodeResolved li.resolved).length))) ∧
      (lm.isPureCode = true →
        decodeAll img.text.data.toList = some (lm.insns.map (·.resolved))) := by
  rcases ofAmd64_spec globals dirs loopAlign img h with
    ⟨lm, hl, hwf, hrel, harch, htext, hsz, _, _, hdig, _, hcov⟩
  refine ⟨lm, hl, hrel, harch, htext, hsz, hdig, hcov, ?_, ?_⟩
  · intro li hmem
    rw [htext]
    exact emitText_decode_insn lm hwf li hmem
  · intro hpure
    rw [htext]
    exact emitText_decodeAll lm hwf hpure

/-! ## 2. Helpers & Runtime G-J0 Verification -/

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: unexpected error: {e}"

private meta def expectErr {α : Type} (tag : String) : Except String α → MetaM Unit
  | .error _ => pure ()
  | .ok _ => throwError "{tag}: expected Except.error, got ok"

private meta def verifyModuleJitImage (tag entry : String) (fns : List Fn)
    (useScalar : Bool := false) (checkDecodeAll : Bool := true) : MetaM (Nat × UInt64) := do
  let dirs ←
    if useScalar then
      expectOk s!"compile_{tag}" (Driver.compileFns x64ScalarIsa x64ScalarLegalTarget fns)
    else
      expectOk s!"compile_{tag}" (Driver.compileFns x64Isa x64LegalTarget fns)
  let lm ← expectOk s!"lower_{tag}" (lowerDirectives [entry] dirs true)
  if !lm.relocs.isEmpty then
    throwError "{tag}: expected 0 relocs, got {lm.relocs.length}: {repr lm.relocs}"
  let img ← expectOk s!"ofAmd64_{tag}" (JitImage.ofAmd64 [entry] dirs true)
  if img.arch != .x86_64 then
    throwError "{tag}: wrong arch"
  if img.text != emitText lm then
    throwError "{tag}: img.text != emitText lm"
  if !img.verifyDigest then
    throwError "{tag}: verifyDigest failed"
  let some off := img.entry? entry
    | throwError "{tag}: missing entry '{entry}'"
  if off >= img.text.size then
    throwError "{tag}: entry offset {off} >= text size {img.text.size}"
  if checkDecodeAll then
    if !lm.isPureCode then
      throwError "{tag}: expected isPureCode = true"
    if decodeAll img.text.data.toList != some (lm.insns.map (·.resolved)) then
      throwError "{tag}: decodeAll roundtrip mismatch"
  let objBytes ← expectOk s!"emitElf_{tag}" (emitElf64 lm)
  let parsed ← expectOk s!"readObj_{tag}" (readObj objBytes)
  if parsed.relocCount != 0 || parsed.text != img.text then
    throwError "{tag}: readObj mismatch (relocs={parsed.relocCount})"
  let imgObj ← expectOk s!"ofObj_{tag}" (JitImage.ofObj objBytes)
  if imgObj != img then
    throwError "{tag}: JitImage.ofObj (emitElf64 lm) != JitImage.ofAmd64"
  let reObj ← expectOk s!"toObj_{tag}" img.toObj
  let imgRe ← expectOk s!"ofObj_toObj_{tag}" (JitImage.ofObj reObj)
  if imgRe != img then
    throwError "{tag}: toObj/ofObj roundtrip mismatch"
  pure (img.text.size, img.digest)

private meta def checkErrorPaths : MetaM Unit := do
  let retDir : Directive := .instr (.regular .W64 .W64 .ret)
  expectErr "empty_globals" (JitImage.ofAmd64 [] [.label "f", retDir])
  expectErr "missing_global" (JitImage.ofAmd64 ["missing"] [.label "f", retDir])
  -- External call generates R_X86_64_PLT32 -> rejected by ofAmd64
  let extCall : List Directive := [
    .label "f",
    .instr (.regular .W64 .W64 (.call (.rel (.label "ext_sym")))),
    retDir
  ]
  expectErr "ext_reloc" (JitImage.ofAmd64 ["f"] extCall)
  -- Intra-module call to another exported global generates R_X86_64_PLT32 -> rejected
  let twoGlobals : List Directive := [
    .label "g", retDir,
    .label "f", .instr (.regular .W64 .W64 (.call (.rel (.label "g")))), retDir
  ]
  expectErr "intra_global_reloc" (JitImage.ofAmd64 ["f", "g"] twoGlobals)
  -- Same directives with only ["f"] exported resolves "g" locally -> 0 relocs -> OK!
  let okImg ← expectOk "local_callee_ok" (JitImage.ofAmd64 ["f"] twoGlobals false)
  if okImg.entry? "f" == none || okImg.entry? "g" != none then
    throwError "unexpected entries on local_callee_ok"

private meta def checkAllSuites : MetaM Unit := do
  checkErrorPaths
  for (nm, entry, useScalar) in
      [("sumto", "sumto", false), ("ifelse", "ifelse", false),
       ("evenodd", "evenodd", false), ("bignum_mul4x4", "mul4x4", false),
       ("chacha20", "chacha20Block", true)] do
    let some fs := LeanQbe.T.programs.lookup nm | throwError "missing program {nm}"
    let inl := (Module.optInline { fns := fs }).fns
    let _ ← verifyModuleJitImage nm entry inl useScalar true
  let (lratSz, lratDig) ← verifyModuleJitImage "lratBytes" "lrat_check_bytes"
    LeanQbe.T.Examples.LratBytes.lratBytesModule.fns false true
  let (plainSz, plainDig) ← verifyModuleJitImage "kissatPlain" "kissat_solve_bytes"
    LeanQbe.T.Examples.Kissat.Plain.plainModule.fns false true
  let fmtHex (u : UInt64) : String := String.ofList (Nat.toDigits 16 u.toNat)
  IO.println (s!"OK (JitImageX64Test): error paths + 5 programs + " ++
    s!"lratBytes ({lratSz}B, 0 relocs, digest=0x{fmtHex lratDig}) + " ++
    s!"KissatPlain ({plainSz}B, 0 relocs, digest=0x{fmtHex plainDig}) PASS")

run_meta checkAllSuites

end LeanQbeTest.T.JitImageX64Test
