/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
import LeanQbe.T.Examples.LeanKernel.Accel.Det
import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.Lqb0
meta import LeanQbe.T.Examples.LeanKernel.Accel.InterpSpec
meta import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
meta import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert

/-!
# Shared Front Door `S0` Verification Suite (`LkS0AccelTest`)

Arch-isolated (`0` `Amd64`/`Arm64` imports, `<= std3`) end-to-end verification for `LK-S0`:
1. **Architecture-isolation guard**: `0` `Kraken.X64`/`Kraken.AArch64`/`Amd64`/`Arm64` imports.
2. **Offline `.olean.private` `EnvPinned` purity & `0`-axiom audit**: loads `.olean.private` for
   `EvalFuelFree` (verifying `fuelAcc` resolves as `.thmInfo`), traverses the full closure
   (`type`, `value? (allowOpaque := true)`, inductive constructors, mutual blocks) of
   `evalFuelFree`, `runSafeLqb0`, and `fuelAcc`, asserting `0` axioms (`[]`) on `fuelAcc` /
   `sizedBytesLen?` / `decodeMod0` / `encodeMod0`, quot-free `⊆ [propext, Classical.choice]`
   (`<= std3`, `0` non-`Init` axiom/`Classical` refs) on `findFuelAux` / `findFuel` /
   `evalFuelFree` / `runSafeLqb0` (Lean 4.38 `WellFounded.fixF` uses `Classical.choice`), and `0`
   `String`, `Array`, `ByteArray`, `Quot`, `NativeAbi`, `UInt*`, `BitVec`, `Float`, `Char`, or
   `sorryAx` constants!
3. **Full 30-opcode ISA, `"LQBA"` (`0x4142514C`) magic, & 6-register ABI tests** (`progCopyXor` +
   `progAllOps`): `#guard` and kernel `Eq.refl` witnesses for `decodeMod0 (encodeMod0 _)`,
   rejection of legacy `"LQB0"` (`0x3042514C`), `runSafeLqb0`, `evalFuelFree`,
   `evalFuelFree_irrel`, and 0-axiom `evalFuelFree_eq_of_runSafe`.
4. **Adversarial `sfiWrap` OOB / wraparound / depth / malformed trapping tests**: verifies
   `ModuleOk (sfiWrap p)`, idempotence, and `.stuck` under BOTH `runSafeMod0` and `runUnchecked`.
5. **Downstream `SoundInterp` plug-in determinism witness** (`mockModeSInterp`): demonstrates
   Mode-S `sfiWrap` + `runUnchecked` plugs into `refInterp_eq_soundInterp` with zero bisimulation.
6. **`#assert_std3` axiom hygiene guards** on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkS0AccelTest

open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LkS0AccelTest leaked arch imports: {arch.toList}"

/-! ## 2. Offline `.olean.private` `EnvPinned` Purity & `0`-Axiom Audit -/

#eval show Lean.CoreM Unit from do
  if (← Lean.searchPathRef.get).isEmpty then
    (Lean.findSysroot >>= Lean.initSearchPath : IO Unit)
  -- Load `.olean.private` for `EvalFuelFree` (and transitive `InterpSpec`, `Lqb0`, `Init`) so
  -- imported theorem bodies (`fuelAcc`) resolve as full `.thmInfo` terms, never erased stubs.
  let privEnv ← Lean.importModules
    #[{ module := `LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree, importAll := true }]
    {} (loadExts := false) (level := .private)
  let checked := privEnv.checked.get
  match checked.find? ``LeanQbe.T.Examples.LeanKernel.Accel.fuelAcc with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Expected .thmInfo body for Accel.fuelAcc in .olean.private"
  -- Strictly `0` kernel axioms (`[]`) on `fuelAcc` & wire codec in `.olean.private`:
  for nm in
    [ ``LeanQbe.T.Examples.LeanKernel.Accel.fuelAcc
    , ``LeanQbe.T.Examples.LeanKernel.Accel.sizedBytesLen?
    , ``LeanQbe.T.Examples.LeanKernel.Accel.decodeMod0
    , ``LeanQbe.T.Examples.LeanKernel.Accel.encodeMod0 ] do
    let res ← Lean.withEnv privEnv (Lean.collectAxiomsCore nm)
    if !res.unresolved.isEmpty then
      throwError
        "Unexpected unresolved constants in .olean.private for {nm}: {res.unresolved.toList}"
    if !res.axioms.isEmpty then
      throwError "Expected 0 axioms ([]) in .olean.private for {nm}, got {res.axioms.toList}"
  -- Strictly quot-free (`⊆ [propext, Classical.choice]` via `Init`'s `WellFounded.fixF` /
  -- `Nat.bitwise` ONLY) on `findFuel*`, `evalFuelFree`, and `runSafeLqb0` in `.olean.private`:
  let quotFree : List Lean.Name := [``propext, ``Classical.choice]
  for nm in
    [ ``LeanQbe.T.Examples.LeanKernel.Accel.findFuelAux
    , ``LeanQbe.T.Examples.LeanKernel.Accel.findFuel
    , ``LeanQbe.T.Examples.LeanKernel.Accel.evalFuelFree
    , ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0 ] do
    let res ← Lean.withEnv privEnv (Lean.collectAxiomsCore nm)
    if !res.unresolved.isEmpty then
      throwError
        "Unexpected unresolved constants in .olean.private for {nm}: {res.unresolved.toList}"
    let extra := res.axioms.filter (fun a => !quotFree.contains a)
    if !extra.isEmpty then
      throwError
        "Expected quot-free axioms ⊆ {quotFree} for {nm} in .olean.private, got {res.axioms.toList}"
  let roots : List Lean.Name :=
    [ ``LeanQbe.T.Examples.LeanKernel.Accel.evalFuelFree
    , ``LeanQbe.T.Examples.LeanKernel.Accel.runSafeLqb0
    , ``LeanQbe.T.Examples.LeanKernel.Accel.fuelAcc ]
  let mut visited : Lean.NameSet := {}
  let mut queue : List Lean.Name := roots
  while !queue.isEmpty do
    match queue with
    | [] => break
    | nm :: rest =>
      queue := rest
      if visited.contains nm then continue
      visited := visited.insert nm
      let some info := checked.find? nm
        | throwError "EnvPinned .olean.private closure missing constant: {nm}"
      let modName? := privEnv.getModuleIdxFor? nm |>.bind fun i =>
        privEnv.header.moduleNames[i.toNat]?
      let isInit := modName?.any fun m => m == `Init || m.toString.startsWith "Init."
      if info.isUnsafe then
        throwError "EnvPinned closure contains unsafe constant: {nm}"
      if info.isAxiom then
        -- Only `Init`'s `propext` / `Classical.choice` (via `Nat.bitwise`) may appear as axioms;
        -- any `Quot.sound`, `sorryAx`, custom axiom, or non-`Init` stub fails loudly.
        if !isInit || !quotFree.contains nm then
          throwError "EnvPinned closure contains disallowed axiom/stub constant: {nm}"
      match info with
      | .opaqueInfo _ =>
        throwError "EnvPinned closure contains opaque constant: {nm}"
      | .defnInfo v =>
        if v.safety == .partial then
          throwError "EnvPinned closure contains partial def: {nm}"
      | _ => pure ()
      if !isInit && Lean.getOriginalConstKind? privEnv nm == some .opaque then
        throwError "EnvPinned closure contains non-Init opaque constant: {nm}"
      let mut used : Array Lean.Name := info.type.getUsedConstants
      if let some v := info.value? (allowOpaque := true) then
        used := used ++ v.getUsedConstants
      for c in used do
        -- No non-`Init` declaration (e.g. `Accel.*` / `fuelAcc`) may directly reference any axiom
        -- or `Classical.*` constant!
        if !isInit && (quotFree.contains c || c.toString.startsWith "Classical.") then
          throwError "Non-Init EnvPinned decl {nm} directly references {c}"
        if !visited.contains c then queue := c :: queue
      let extra : List Lean.Name := match info with
        | .defnInfo v => v.all
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all
        | _ => []
      for c in extra do
        if !visited.contains c then queue := c :: queue
  let forbiddenPrefixes : List String :=
    [ "String", "Array", "ByteArray", "Quot", "NativeAbi", "LeanQbe.T.Native"
    , "UInt8", "UInt16", "UInt32", "UInt64", "USize", "BitVec", "Float", "Char"
    , "sorryAx" ]
  let pfx := "LeanQbe.T.Examples.LeanKernel.Accel."
  let mut bad : List String := []
  let mut accelTopDecls : List String := []
  for nm in visited.toList do
    let s := nm.toString
    if s.startsWith pfx then
      let tail := (s.drop pfx.length).toString
      if !tail.contains '.' then
        accelTopDecls := tail :: accelTopDecls
    if (s == "Classical" || s.startsWith "Classical.") && nm != ``Classical.choice then
      bad := s :: bad
    for pref in forbiddenPrefixes do
      if s == pref || s.startsWith (pref ++ ".") ||
          (pref == "NativeAbi" && (s.splitOn "NativeAbi").length > 1) then
        bad := s :: bad
  if !bad.isEmpty then
    throwError "EnvPinned closure for evalFuelFree/runSafeLqb0/fuelAcc has forbidden decls: {bad}"
  if accelTopDecls.isEmpty || accelTopDecls.length > 64 then
    throwError "Unexpected EnvPinned top-level Accel decl count: {accelTopDecls.length}"

/-! ## 3. Full 30-Opcode ISA & 6-Register ABI Tests -/

private def progAllOps : FlatMod0 :=
  { outLen := 24
    maxDepth := 2
    fns :=
      [ { numArgs := 6
          numRegs := 27
          code :=
            [ mkLoad opLoad32 6 0            -- r6 := mem32[inPtr] = 0x12345678
            , mkStore opStore32 4 6          -- mem32[scrPtr] := 0x12345678
            , mkLoad opLoad8 26 4            -- r26 := 0x78
            , mkConstLo 7 0xFFFFFFF0
            , mkConstHi 7 0xFFFFFFFF         -- r7 := 0xFFFFFFFFFFFFFFF0 (-16)
            , mkConstLo 8 2                  -- r8 := 2
            , mkBin opAshr 9 7 8             -- r9 := 0xFFFFFFFFFFFFFFFC (-4)
            , mkBin opLshr 10 7 8            -- r10 := 0x3FFFFFFFFFFFFFFC
            , mkBin opCslt 11 7 8            -- r11 := 1 (-16 < 2 signed)
            , mkBin opCult 12 7 8            -- r12 := 0 (unsigned)
            , mkBin opCeq 13 11 12           -- r13 := 0
            , mkConstLo 14 0                 -- r14 := 0
            , mkBin opUdiv 15 6 14           -- r15 := 0 (div by 0)
            , mkBin opUmod 16 6 14           -- r16 := 0x12345678 (mod by 0 = a mod 2^64)
            , mkBin opUdiv 17 6 8            -- r17 := 0x091A2B3C
            , mkBin opUmod 18 6 8            -- r18 := 0
            , mkBin opSub 19 17 15           -- r19 := 0x091A2B3C
            , mkBin opMul 20 19 8            -- r20 := 0x12345678
            , mkBin opBand 21 20 6           -- r21 := 0x12345678
            , mkBin opBor 22 21 11           -- r22 := 0x12345679
            , mkBin opBxor 23 22 11          -- r23 := 0x12345678
            , mkBin opShl 24 11 8            -- r24 := 4
            , mkMov 25 23                    -- r25 := 0x12345678
            , mkStore opStore64 2 9          -- mem64[outPtr + 0] := r9
            , mkConstLo 14 8
            , mkBin opAdd 15 2 14
            , mkStore opStore64 15 10        -- mem64[outPtr + 8] := r10
            , mkBin opAdd 15 15 14
            , mkStore opStore64 15 25        -- mem64[outPtr + 16] := r25
            , mkBin opAdd 24 24 11           -- r24 := 5
            , mkBin opAdd 24 24 12           -- r24 := 5
            , mkBin opAdd 24 24 13           -- r24 := 5
            , mkBin opAdd 24 24 16           -- r24 := 5 + 0x12345678
            , mkBin opAdd 24 24 18           -- r24 := 5 + 0x12345678
            , mkBin opAdd 24 24 26           -- r24 := 0x7D + 0x12345678 = 0x123456F5
            , mkRet 24 ] } ] }

private def allOpsIn : Nat :=
  encodeBytesNat [0x78, 0x56, 0x34, 0x12, 0, 0, 0, 0]

private def allOpsExpectedOut : Nat :=
  encodeBytesNat
    [ 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF
    , 0xFC, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x3F
    , 0x78, 0x56, 0x34, 0x12, 0x00, 0x00, 0x00, 0x00 ]

private theorem hCopyXor6 :
    ∃ e, (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ e)).isOk :=
  ⟨6, rfl⟩

private theorem hCopyXor8 :
    ∃ e, (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ e)).isOk :=
  ⟨8, rfl⟩

private theorem hCopyXorWrap7 :
    ∃ e, (runSafeLqb0 (encodeMod0 (sfiWrap progCopyXor)) sampleInBuf 8 (2 ^ e)).isOk :=
  ⟨7, rfl⟩

private theorem hAllOps6 :
    ∃ e, (runSafeLqb0 (encodeMod0 progAllOps) allOpsIn 16 (2 ^ e)).isOk :=
  ⟨6, rfl⟩

#guard lqb0Magic == 0x4142514C
#guard decodeMod0 (littleEndianWords [0x3042514C, 0] + Nat.shiftLeft 1 128) == none
#guard decodeMod0 (encodeMod0 progCopyXor) == some progCopyXor
#guard decodeMod0 (encodeMod0 (sfiWrap progCopyXor)) == some (sfiWrap progCopyXor)
#guard decodeMod0 (encodeMod0 progAllOps) == some progAllOps
#guard evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXor6 == (4, sampleOutBuf)
#guard evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXor8 == (4, sampleOutBuf)
#guard evalFuelFree (encodeMod0 (sfiWrap progCopyXor)) sampleInBuf 8 hCopyXorWrap7 ==
  (4, sampleOutBuf)
#guard evalFuelFree (encodeMod0 progAllOps) allOpsIn 16 hAllOps6 ==
  (0x123456F5, allOpsExpectedOut)
#guard runUnchecked (sfiWrap progAllOps) allOpsIn 16 (2 ^ 7) ==
  .ok (0x123456F5, allOpsExpectedOut)

/-- Kernel `Eq.refl` roundtrip witness on `progCopyXor` and `sfiWrap progCopyXor`. -/
theorem test_codec_refl :
    decodeMod0 (encodeMod0 progCopyXor) = some progCopyXor ∧
    decodeMod0 (encodeMod0 (sfiWrap progCopyXor)) = some (sfiWrap progCopyXor) :=
  ⟨rfl, rfl⟩

/-- Kernel `Eq.refl` witness for `evalFuelFree` proof irrelevance across distinct witnesses. -/
theorem test_evalFuelFree_irrel_refl :
    evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXor6 =
      evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXor8 :=
  rfl

/-- Concrete `evalFuelFree` agreement witness on `progCopyXor`. -/
theorem test_evalFuelFree_copyXor_eq :
    evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hCopyXor6 = (4, sampleOutBuf) :=
  evalFuelFree_eq_of_runSafe (e := 6) rfl hCopyXor6

/-- Kernel `Eq.refl` witness for full 30-opcode `progAllOps` (`runSafeLqb0` and `runUnchecked`). -/
theorem test_allOps_refl :
    runSafeLqb0 (encodeMod0 progAllOps) allOpsIn 16 (2 ^ 6) =
      .ok (0x123456F5, allOpsExpectedOut) ∧
    runUnchecked (sfiWrap progAllOps) allOpsIn 16 (2 ^ 7) =
      .ok (0x123456F5, allOpsExpectedOut) :=
  ⟨rfl, rfl⟩

/-- Kernel `Eq.refl` witness that `"LQBA"` (`0x4142514C`) is enforced and legacy `"LQB0"`
(`0x3042514C`) is rejected. -/
theorem test_lqba_magic_refl :
    lqb0Magic = 0x4142514C ∧
    decodeMod0 (littleEndianWords [0x3042514C, 0] + Nat.shiftLeft 1 128) = none :=
  ⟨rfl, rfl⟩

/-- Concrete `evalFuelFree` agreement witness on `progAllOps`. -/
theorem test_evalFuelFree_allOps_eq :
    evalFuelFree (encodeMod0 progAllOps) allOpsIn 16 hAllOps6 = (0x123456F5, allOpsExpectedOut) :=
  evalFuelFree_eq_of_runSafe (e := 6) rfl hAllOps6

-- Verify core triggers, `fuelAcc`, & kernel `Eq.refl` witnesses via `.olean.private`-backed
-- `Std3Guard.auditDeclStd3` (`<= std3`, full IR/TC/extern/csimp purity) plus strict kernel-term
-- axiom bounds (`0` axioms `[]` on `fuelAcc`/codec `rfl`, quot-free `⊆ [propext, Classical.choice]`
-- on `evalFuelFree`/`runSafeLqb0` and execution witnesses).
#eval show Lean.CoreM Unit from do
  let std3Decls : List Lean.Name :=
    [ ``evalFuelFree, ``runSafeLqb0, ``fuelAcc, ``evalFuelFree_irrel
    , ``test_codec_refl, ``test_lqba_magic_refl, ``test_evalFuelFree_irrel_refl
    , ``test_allOps_refl, ``test_evalFuelFree_copyXor_eq, ``test_evalFuelFree_allOps_eq ]
  for nm in std3Decls do
    let rep ← LeanQbe.T.Native.Std3Guard.auditDeclStd3 nm
    if !rep.isOk then
      throwError "{rep.formatErrors s!"declaration `{nm}`"}"
  for nm in [``test_lqba_magic_refl] do
    let axs ← Lean.collectAxioms nm
    if !axs.isEmpty then
      throwError "Expected 0 axioms ([]) for {nm}, got {axs.toList}"
  let quotFree : List Lean.Name := [``propext, ``Classical.choice]
  for nm in
    [ ``evalFuelFree, ``runSafeLqb0, ``evalFuelFree_irrel
    , ``test_codec_refl, ``test_evalFuelFree_irrel_refl, ``test_allOps_refl
    , ``test_evalFuelFree_copyXor_eq, ``test_evalFuelFree_allOps_eq ] do
    let axs ← Lean.collectAxioms nm
    let extra := axs.filter (fun a => !quotFree.contains a)
    if !extra.isEmpty then
      throwError "Expected quot-free axioms ⊆ {quotFree} for {nm}, got {axs.toList}"

/-! ## 4. Adversarial `sfiWrap` OOB / Wraparound / Depth / Malformed Trapping Suite -/

private def progOobStraddleLoad64 : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 8
          code :=
            [ mkConstLo 6 4            -- arenaLen = 8, load64 at offset 4 straddles [4, 12)!
            , mkLoad opLoad64 7 6
            , mkRet 7 ] } ] }

private def progInvalidJump : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 6
          code := [mkJmp 999] } ] }

private def progInvalidReg : FlatMod0 :=
  { outLen := 0
    maxDepth := 1
    fns :=
      [ { numArgs := 6
          numRegs := 6
          code := [mkConstLo 99 1, mkRet 0] } ] }

#guard moduleOkBool (sfiWrap progOobLoad) == true
#guard sfiWrap (sfiWrap progOobLoad) == sfiWrap progOobLoad
#guard runSafeMod0 (sfiWrap progOobLoad) (encodeBytesNat [1, 2]) 0 32 == .stuck
#guard runUnchecked (sfiWrap progOobLoad) (encodeBytesNat [1, 2]) 0 32 == .stuck

#guard moduleOkBool (sfiWrap progOobStraddleLoad64) == true
#guard runSafeMod0 (sfiWrap progOobStraddleLoad64) (encodeBytesNat [1, 2, 3, 4]) 4 32 == .stuck
#guard runUnchecked (sfiWrap progOobStraddleLoad64) (encodeBytesNat [1, 2, 3, 4]) 4 32 == .stuck

#guard moduleOkBool (sfiWrap progWraparoundStore) == true
#guard runSafeMod0 (sfiWrap progWraparoundStore) (encodeBytesNat [1, 2]) 8 32 == .stuck
#guard runUnchecked (sfiWrap progWraparoundStore) (encodeBytesNat [1, 2]) 8 32 == .stuck

#guard moduleOkBool (sfiWrap progInfiniteRec) == true
#guard runSafeMod0 (sfiWrap progInfiniteRec) (encodeBytesNat []) 0 64 == .stuck
#guard runUnchecked (sfiWrap progInfiniteRec) (encodeBytesNat []) 0 64 == .stuck

#guard moduleOkBool (sfiWrap progInvalidJump) == true
#guard runUnchecked (sfiWrap progInvalidJump) (encodeBytesNat []) 0 16 == .stuck

#guard moduleOkBool (sfiWrap progInvalidReg) == true
#guard runUnchecked (sfiWrap progInvalidReg) (encodeBytesNat []) 0 16 == .stuck

#guard moduleOkBool (sfiWrap progMalformed) == true
#guard sfiWrap (sfiWrap progMalformed) == sfiWrap progMalformed
#guard runUnchecked (sfiWrap progMalformed) (encodeBytesNat []) 0 16 == .stuck

/-- Kernel `Eq.refl` witnesses for straddling OOB, invalid jump, and invalid register trapping. -/
theorem test_adversarial_trapping_refl :
    ModuleOk (sfiWrap progOobStraddleLoad64) ∧
    runUnchecked (sfiWrap progOobStraddleLoad64) (encodeBytesNat [1, 2, 3, 4]) 4 32 = .stuck ∧
    ModuleOk (sfiWrap progInvalidJump) ∧
    runUnchecked (sfiWrap progInvalidJump) (encodeBytesNat []) 0 16 = .stuck ∧
    ModuleOk (sfiWrap progInvalidReg) ∧
    runUnchecked (sfiWrap progInvalidReg) (encodeBytesNat []) 0 16 = .stuck :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Downstream Mode-S `SoundInterp` Plug-In Determinism Witness -/

/-- Mock Mode-S native backend (`sfiWrap` + raw unchecked execution) proving downstream `CoreVM`
and Option J-A JIT plug into `SoundFuelInterp` / `SoundInterp` with zero lockstep bisimulation! -/
private def mockModeSFuelInterp : SoundFuelInterp where
  run prog inBuf scrLen fuel :=
    match decodeMod0 prog with
    | none => .stuck
    | some m => runUnchecked (sfiWrap m) inBuf scrLen fuel
  reflect prog inBuf scrLen fuel out hrun := by
    cases hd : decodeMod0 prog with
    | none => simp [hd] at hrun
    | some m =>
      simp only [hd] at hrun
      rw [sfiWrap_execUnchecked_eq_safe] at hrun
      have horig := sfiWrap_reflects_ok m inBuf scrLen fuel out hrun
      have hlqb : runSafeLqb0 prog inBuf scrLen fuel = .ok out := by
        unfold runSafeLqb0; rw [hd]; exact horig
      exact runSafeLqb0_complete hlqb
  total prog inBuf scrLen hsafe _ := by
    obtain ⟨out, _, fuel0, hok⟩ := runSafeLqb0_total hsafe
    have h0 := hok fuel0 (Nat.le_refl fuel0)
    unfold runSafeLqb0 at h0
    cases hd : decodeMod0 prog with
    | none => rw [hd] at h0; cases h0
    | some m =>
      rw [hd] at h0
      have hw := sfiWrap_preserves_ok m inBuf scrLen fuel0 out h0
      refine ⟨2 * fuel0, fun fuel hle => ?_⟩
      simp only [sfiWrap_execUnchecked_eq_safe]
      have hmono := runSafeMod0_mono (sfiWrap m) inBuf scrLen hle
      rw [hw] at hmono
      rw [hmono.eq_ok]
      rfl

/-- Zero-boilerplate agreement between `evalFuelFree` and the Mode-S unchecked backend! -/
theorem test_modeS_agrees_with_evalFuelFree (prog inBuf scrLen : Nat)
    (hsafe : CallSafe prog inBuf scrLen) :
    evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
      mockModeSFuelInterp.toInterp.run prog inBuf scrLen hsafe trivial :=
  refInterp_eq_soundInterp mockModeSFuelInterp.toInterp prog inBuf scrLen hsafe trivial

/-- Unconditional fuel-indexed determinism without an external `CallSafe`/`hsingle` witness. -/
theorem test_modeS_fuel_det {prog inBuf scrLen f₁ f₂ : Nat} {out₁ out₂ : Nat × Nat}
    (h₁ : refFuelInterp.run prog inBuf scrLen f₁ = .ok out₁)
    (h₂ : mockModeSFuelInterp.run prog inBuf scrLen f₂ = .ok out₂) :
    out₁ = out₂ :=
  soundFuelInterp_det refFuelInterp mockModeSFuelInterp h₁ h₂

/-- No `SoundFuelInterp` can fabricate `.ok` on a trapping OOB program (`progOobLoad`). -/
theorem test_soundFuelInterp_cannot_ok_trap (I : SoundFuelInterp) (fuel : Nat) (out : Nat × Nat) :
    I.run (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 fuel ≠ .ok out := by
  refine I.not_ok_of_not_safe ?_
  intro hsafe
  have hne := runSafeLqb0_ne_stuck hsafe 32
  exact hne rfl

/-! ## 6. `<= std3` Axiom Hygiene Guards on All Headlines -/

#assert_std3 evalFuelFree
#assert_std3 runSafeLqb0
#assert_std3 fuelAcc
#assert_std3 lkS0FrontDoorCert
#assert_std3 evalFuelFree_irrel
#assert_std3 evalFuelFree_eq_of_runSafe
#assert_std3 sfiWrap_total_safe
#assert_std3 sfiWrap_idempotent
#assert_std3 sfiWrap_preserves_ok
#assert_std3 sfiWrap_reflects_ok
#assert_std3 sfiWrap_wp_iff
#assert_std3 sfiWrap_evalFuelFree_eq
#assert_std3 moduleOk_execUnchecked_eq_safe
#assert_std3 sfiWrap_execUnchecked_eq_safe
#assert_std3 soundOutcome_det
#assert_std3 SoundFuelInterp.sound
#assert_std3 SoundFuelInterp.not_ok_of_not_safe
#assert_std3 soundFuelInterp_det
#assert_std3 soundFuelInterp_ok_eq_evalFuelFree
#assert_std3 refInterp_eq_soundInterp
#assert_std3 evalFuelFree_eq_soundOutcome
#assert_std3 decodeMod0_encodeMod0
#assert_std3 sizedBytesLen?_iff_native
#assert_std3 test_codec_refl
#assert_std3 test_lqba_magic_refl
#assert_std3 test_evalFuelFree_irrel_refl
#assert_std3 test_evalFuelFree_copyXor_eq
#assert_std3 test_allOps_refl
#assert_std3 test_evalFuelFree_allOps_eq
#assert_std3 test_adversarial_trapping_refl
#assert_std3 test_modeS_agrees_with_evalFuelFree
#assert_std3 test_modeS_fuel_det
#assert_std3 test_soundFuelInterp_cannot_ok_trap

end LeanQbeTest.T.LkS0AccelTest
