module

import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.Elf64Read
import LeanQbe.T.Asm.JitImage
import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Arm64.Asm.LowerSound
import LeanQbe.T.Arm64.Asm.Decode
import LeanQbe.T.Arm64.Asm.JitImage
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Kissat.Plain
meta import Lean
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.Elf64Read
meta import LeanQbe.T.Asm.JitImage
meta import LeanQbe.T.Arm64.Asm.Lower
meta import LeanQbe.T.Arm64.Asm.EmitElf
meta import LeanQbe.T.Arm64.Asm.LowerSound
meta import LeanQbe.T.Arm64.Asm.Decode
meta import LeanQbe.T.Arm64.Asm.JitImage
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.Kissat.Plain

/-!
# AAPCS64 AArch64 `JitImage` Gate G-J0 Tests (`JitImageArm64Test`)

Verifies Phase J0 deliverables on AAPCS64 AArch64:
1. Constructive `<= std3` theorem witnesses composing `ofArm64_spec`, `ofArm64_decode_insn`,
   and `ofArm64_pool_sound`.
2. Negative error-path tests (`ofArm64` rejecting empty globals, missing globals, and modules
   with unresolved `R_AARCH64_CALL26` relocations).
3. Lossless `JitImage.ofObj ∘ emitElf64` == `ofArm64` roundtrip (exact `.text` including inline
   literal pools, `$x`/`$d` mapping symbols separated cleanly from `entries`, exact FNV-1a
   `digest`, `lm.relocs = []`, and per-word `Arm64.Asm.decode` roundtrip) across representative
   `LeanQbe.T.programs`, `lratBytesModule` (`lrat_check_bytes`), and `KissatPlain`
   (`plainModule` / `kissat_solve_bytes`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.JitImageArm64Test

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm

/-! ## 1. Constructive Soundness Theorem Witnesses (`<= std3`) -/

/-- Any `JitImage.ofArm64` image carries a well-formed relocation-free `LoweredModule`,
verified FNV-1a digest, exact `emitText` bytes, per-word `decode`, and literal-pool soundness. -/
theorem ofArm64_sound_bundle (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (img : JitImage)
    (h : JitImage.ofArm64 globals dirs loopAlign = .ok img) :
    ∃ lm,
      lowerDirectives globals dirs loopAlign = .ok lm ∧
      lm.relocs = [] ∧
      img.arch = .aarch64 ∧
      img.text = emitText lm ∧
      img.text.size = lm.poolStart + 8 * lm.poolEntries.length ∧
      img.verifyDigest = true ∧
      (∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off ≤ img.text.size) ∧
      (∀ (i : Nat) (hi : i < lm.insns.length),
        decode (Arm64.Asm.readU32LE img.text (4 * i)) = some lm.insns[i].resolved) ∧
      (∀ (i : Nat) (hi : i < lm.insns.length) (slot : Nat),
        lm.insns[i].poolSlot? = some slot →
        ∃ (imm19 : BitVec 19) (_ : slot < lm.poolEntries.length),
          lm.poolStart % 8 = 0 ∧
          (4 * i : Int) + (imm19.signExtend 64).toInt * 4 = (lm.poolStart + 8 * slot : Int) ∧
          Arm64.Asm.readU64LE img.text (lm.poolStart + 8 * slot) = lm.poolEntries[slot]) := by
  rcases ofArm64_spec globals dirs loopAlign img h with
    ⟨lm, hl, hwf, hrel, harch, htext, hsz, _, _, hdig, _, hcov⟩
  refine ⟨lm, hl, hrel, harch, htext, hsz, hdig, hcov, ?_, ?_⟩
  · intro i hi
    rw [htext]
    exact emitText_decode_insn lm hwf i hi
  · intro i hi slot hs
    rw [htext]
    rcases emitText_pool_sound lm hwf i hi slot hs with ⟨imm19, hsl, _, ha, hd, hr⟩
    exact ⟨imm19, hsl, ha, hd, hr⟩

/-! ## 2. Helpers & Runtime G-J0 Verification -/

private meta def r30 : RegOrZr .W64 := .low (.reg .X30) .W64

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: unexpected error: {e}"

private meta def expectErr {α : Type} (tag : String) : Except String α → MetaM Unit
  | .error _ => pure ()
  | .ok _ => throwError "{tag}: expected Except.error, got ok"

private meta def verifyModuleJitImage (tag entry : String) (fns : List Fn) :
    MetaM (Nat × Nat × UInt64) := do
  let dirs ← expectOk s!"compile_{tag}" (Driver.compileFns armIsa armLegalTarget fns)
  let lm ← expectOk s!"lower_{tag}" (lowerDirectives [entry] dirs true)
  if !lm.relocs.isEmpty then
    throwError "{tag}: expected 0 relocs, got {lm.relocs.length}: {repr lm.relocs}"
  let img ← expectOk s!"ofArm64_{tag}" (JitImage.ofArm64 [entry] dirs true)
  if img.arch != .aarch64 then
    throwError "{tag}: wrong arch"
  if img.text != emitText lm then
    throwError "{tag}: img.text != emitText lm"
  if !img.verifyDigest then
    throwError "{tag}: verifyDigest failed"
  let some off := img.entry? entry
    | throwError "{tag}: missing entry '{entry}'"
  if off >= img.text.size then
    throwError "{tag}: entry offset {off} >= text size {img.text.size}"
  for (li, idx) in lm.insns.zip (List.range lm.insns.length) do
    let w := Arm64.Asm.readU32LE img.text (4 * idx)
    if decode w != some li.resolved then
      throwError "{tag}: Arm64 decode mismatch at word {idx}"
  let objBytes ← expectOk s!"emitElf_{tag}" (emitElf64 lm)
  let parsed ← expectOk s!"readObj_{tag}" (readObj objBytes)
  if parsed.relocCount != 0 || parsed.text != img.text then
    throwError "{tag}: readObj mismatch (relocs={parsed.relocCount})"
  if parsed.mapSyms != buildMapSyms lm then
    throwError "{tag}: mapSyms roundtrip mismatch"
  let imgObj ← expectOk s!"ofObj_{tag}" (JitImage.ofObj objBytes)
  if imgObj != img then
    throwError "{tag}: JitImage.ofObj (emitElf64 lm) != JitImage.ofArm64"
  let reObj ← expectOk s!"toObj_{tag}" img.toObj
  let imgRe ← expectOk s!"ofObj_toObj_{tag}" (JitImage.ofObj reObj)
  if imgRe != img then
    throwError "{tag}: toObj/ofObj roundtrip mismatch"
  pure (img.text.size, lm.poolEntries.length, img.digest)

private meta def checkErrorPaths : MetaM Unit := do
  let retDir : Directive := .instr ⟨.W64, .RET r30⟩
  expectErr "empty_globals" (JitImage.ofArm64 [] [.label "f", retDir])
  expectErr "missing_global" (JitImage.ofArm64 ["missing"] [.label "f", retDir])
  let extCall : List Directive := [
    .label "f",
    .instr ⟨.W64, .BL (.label "ext_sym")⟩,
    retDir
  ]
  expectErr "ext_reloc" (JitImage.ofArm64 ["f"] extCall)
  let twoGlobals : List Directive := [
    .label "g", retDir,
    .label "f", .instr ⟨.W64, .BL (.label "g")⟩, retDir
  ]
  expectErr "intra_global_reloc" (JitImage.ofArm64 ["f", "g"] twoGlobals)
  let okImg ← expectOk "local_callee_ok" (JitImage.ofArm64 ["f"] twoGlobals false)
  if okImg.entry? "f" == none || okImg.entry? "g" != none then
    throwError "unexpected entries on local_callee_ok"

private meta def checkAllSuites : MetaM Unit := do
  checkErrorPaths
  for (nm, entry) in
      [("sumto", "sumto"), ("ifelse", "ifelse"), ("evenodd", "evenodd"),
       ("bignum_mul4x4", "mul4x4"), ("chacha20", "chacha20Block")] do
    let some fs := LeanQbe.T.programs.lookup nm | throwError "missing program {nm}"
    let inl := (Module.optInline { fns := fs }).fns
    let _ ← verifyModuleJitImage nm entry inl
  let (lratSz, lratPool, lratDig) ← verifyModuleJitImage "lratBytes" "lrat_check_bytes"
    LeanQbe.T.Examples.LratBytes.lratBytesModule.fns
  let (plainSz, plainPool, plainDig) ← verifyModuleJitImage "kissatPlain" "kissat_solve_bytes"
    LeanQbe.T.Examples.Kissat.Plain.plainModule.fns
  let fmtHex (u : UInt64) : String := String.ofList (Nat.toDigits 16 u.toNat)
  IO.println (s!"OK (JitImageArm64Test): error paths + 5 programs + " ++
    s!"lratBytes ({lratSz}B, {lratPool} pool, 0 relocs, digest=0x{fmtHex lratDig}) + " ++
    s!"KissatPlain ({plainSz}B, {plainPool} pool, 0 relocs, digest=0x{fmtHex plainDig}) PASS")

run_meta checkAllSuites

end LeanQbeTest.T.JitImageArm64Test
