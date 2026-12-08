/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Xed.Spec
import LeanQbe.T.Examples.Xed.Db
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Xed.Spec
meta import LeanQbe.T.Examples.Xed.Db
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave-2 Soundness Regression Suite: XED `v2026.08.23` Db & ELF64 Bounds

Verifies all Wave-2 P0 Xed/Db fixes and P1-2 ELF64 fixes at `<= std3` (0 `bv_decide`,
0 `native_decide`, 0 `sorry`):
1. **Xed/Db P0-1 (`DF64` `REXW = 1` override):** `#[0x66, 0x48, 0x58]` (`POP RAX`) decodes
   with `EOSZ = 3` and register `"RAX"` (not `"AX"`), whereas `#[0x66, 0x58]` decodes `"AX"`.
2. **Xed/Db P0-2 (`.noop` NT replacement):**
   - `EVAPX()`: accepts `MASK = 0, NF = 0` (`ADC AL, AL` APX EVEX), rejects `MASK = 1` and
     `NF = 0, MASK = 4`, and clears `MASK := 0` on `NF = 1, MASK = 4`.
   - `IMMUNE66()` / `IMMUNE66_LOOP64()`: resets `OSZ := 0`, sets `EOSZ`, and rejects `66 + F3`.
   - `IMMUNE_REXW()` (`IN`): keeps `EOSZ = 2` under `REXW = 1` and `EOSZ = 1` under `66` alone.
   - `REFINING66()` (`MOVUPD`): resets `OSZ := 0` and sets `EOSZ = 2`/`3`.
   - `CR_WIDTH()` (`MOV_CR`): sets `OSZ = 0, EOSZ = 3, DF64 = 1` in 64-bit mode.
3. **Elf64 P1-2 (`r.offset + 4 <= text.size` & bounds):** rejects 1..4B OOB reloc slots, OOB
   `.text` symbols, and OOB mapping symbols, while `serializeElf64_sound` constructively proves
   4B reloc bounds, `.text` symbol bounds, mapping symbol bounds, and `.symtab`/`.strtab`
   `< 2^32` bounds.
4. **Live full 11,018-form XED DB checks** via `run_meta` against `third_party/xed-v2026.08.23`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessW2XedElfTest

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaEnumParser
open LeanQbe.T.Examples.Xed.Spec.MetaParser2
open LeanQbe.T.Examples.Xed.Spec.MetaParser3
open LeanQbe.T.Examples.Xed.Spec.PatParser
open LeanQbe.T.Examples.Xed.Spec.InstParser
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Lower
open LeanQbe.T.Examples.Xed.Db.Semantics
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound

-- ============================================================================
-- 1. Verbatim Wave-2 P0 XED Shard & Constructive `<= std3` Proofs
-- ============================================================================

private def mkBytes (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private def byteTok (b : Nat) : PatTok :=
  let bit (k : Nat) : BitVal := if (b / (2 ^ k)) % 2 == 1 then .b1 else .b0
  .bits [bit 7, bit 6, bit 5, bit 4, bit 3, bit 2, bit 1, bit 0]

private def mkBlock (ic cat ext iset iform : String) (pat : List PatTok)
    (ops : List OpSpec) : InstItem :=
  .block
    { sectionNt := "INSTRUCTIONS"
    , iclass := ic
    , category := cat
    , extension := ext
    , isaSet := some iset
    , cpl := 3
    , attributes := []
    , exceptions := none
    , flags := []
    , uname := none
    , version := 0
    , realOpcode := true
    , disasm := none
    , disasmIntel := none
    , disasmAtt := none
    , forms := [{ pattern := pat, operands := ops, iform := some iform }] }

private def regOp (lhs nt : String) (rwMode : OpRw) : OpSpec :=
  { lhs := lhs, rhs := .nt nt, rw := some rwMode, vis := .expl
  , oc2 := none, xtype := none, txtCvt := none, multiReg := none }

private def immOp (lhs oc2 : String) : OpSpec :=
  { lhs := lhs, rhs := .bare, rw := some .r, vis := .expl
  , oc2 := some oc2, xtype := none, txtCvt := none, multiReg := none }

private def memOp (lhs oc2 : String) (rwMode : OpRw) : OpSpec :=
  { lhs := lhs, rhs := .bare, rw := some rwMode, vis := .expl
  , oc2 := some oc2, xtype := none, txtCvt := none, multiReg := none }

private def w2Macros : List (String × List PatTok) :=
  [ ("mode64", [.guard "MODE" .eq (.num 2 none)])
  , ("norex2_prefix",
        [.guard "REX2" .eq (.num 0 none), .guard "NOREX2" .eq (.num 1 none)])
  , ("norexw_prefix", [.guard "REXW" .eq (.num 0 none)])
  , ("lock_prefix", [.guard "LOCK" .eq (.num 1 none)])
  , ("refining_f3", [.guard "REP" .eq (.num 3 none)])
  , ("osz_refining_prefix",
        [.guard "OSZ" .eq (.num 1 none), .guard "REP" .eq (.num 0 none),
         .guard "LOCK" .eq (.num 0 none)])
  , ("W0", [.guard "REXW" .eq (.num 0 none), .guard "SKIP_OSZ" .eq (.num 0 none)])
  , ("EVV", [.guard "VEXVALID" .eq (.num 2 none)])
  , ("VNP", [.guard "VEX_PREFIX" .eq (.num 0 none)])
  , ("MAP4", [.guard "MAP" .eq (.num 4 none)])
  , ("VL128", [.guard "VL" .eq (.num 0 none)])
  , ("NOEVSR",
        [.guard "VEXDEST3" .eq (.num 1 none), .guard "VEXDEST210" .eq (.num 7 none),
         .guard "VEXDEST4" .eq (.num 0 none)]) ]

private def w2Items : List InstItem :=
  [ -- Verbatim `POP_GPRv_58` (`DF64()`)
    mkBlock "POP" "POP" "BASE" "I86" "POP_GPRv_58"
      [ .bits [.b0, .b1, .b0, .b1, .b1]
      , .capture "SRM" [.wild 'r', .wild 'r', .wild 'r']
      , .guard "REX2" .eq (.num 0 none)
      , .ntCall "DF64" none ]
      [ regOp "REG0" "GPRv_SB" .w ]
    -- Verbatim `RET_NEAR` (`DF64()` + `IMMUNE66_LOOP64()`)
  , mkBlock "RET_NEAR" "RET" "BASE" "I86" "RET_NEAR"
      [ byteTok 0xC3, .ntCall "DF64" none, .ntCall "IMMUNE66_LOOP64" none ]
      []
    -- Verbatim `CMPXCHG8B_LOCK` (`IMMUNE66()`)
  , mkBlock "CMPXCHG8B_LOCK" "SEMAPHORE" "BASE" "PENTIUMREAL" "CMPXCHG8B_MEMq_LOCK"
      [ byteTok 0x0F, byteTok 0xC7
      , .capture "MOD" [.wild 'm', .wild 'm'], .guard "MOD" .neq (.num 3 none)
      , .capture "REG" [.b0, .b0, .b1], .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .macro "mode64", .macro "norexw_prefix"
      , .ntCall "IMMUNE66" none, .ntCall "MODRM" none, .macro "lock_prefix" ]
      [ memOp "MEM0" "q" .rw ]
    -- Verbatim `ADOX` 32b (`IMMUNE66()`)
  , mkBlock "ADOX" "ADOX_ADCX" "ADOX_ADCX" "ADOX_ADCX" "ADOX_GPR32_GPR32"
      [ byteTok 0x0F, byteTok 0x38, byteTok 0xF6
      , .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .capture "REG" [.wild 'r', .wild 'r', .wild 'r']
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .macro "refining_f3", .macro "W0", .ntCall "IMMUNE66" none ]
      [ regOp "REG0" "GPR32_R" .rw, regOp "REG1" "GPR32_B" .r ]
    -- Verbatim `IN` (`IMMUNE_REXW()`)
  , mkBlock "IN" "IO" "BASE" "I86" "IN_OeAX_IMMb"
      [ byteTok 0xE5, .macro "norex2_prefix", .ntCall "UIMM8" none, .ntCall "IMMUNE_REXW" none ]
      [ immOp "IMM0" "b" ]
    -- Verbatim `MOVUPD` (`REFINING66()`)
  , mkBlock "MOVUPD" "DATAXFER" "SSE2" "SSE2" "MOVUPD_XMMpd_XMMpd_0F10"
      [ byteTok 0x0F, byteTok 0x10, .macro "osz_refining_prefix"
      , .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .capture "REG" [.wild 'r', .wild 'r', .wild 'r']
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .ntCall "REFINING66" none ]
      []
    -- Verbatim `MOV_CR` (`CR_WIDTH()`)
  , mkBlock "MOV_CR" "DATAXFER" "BASE" "I86" "MOV_CR"
      [ byteTok 0x0F, byteTok 0x22
      , .capture "MOD" [.wild 'm', .wild 'm']
      , .capture "REG" [.wild 'r', .wild 'r', .wild 'r']
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .ntCall "CR_WIDTH" none, .macro "mode64" ]
      [ regOp "REG1" "GPR64_B" .r ]
    -- Verbatim `ADC_GPR8i8_GPR8i8_APX` (`EVAPX()`)
  , mkBlock "ADC" "BINARY" "APXEVEX" "APX_F" "ADC_GPR8i8_GPR8i8_APX"
      [ .macro "EVV", byteTok 0x10, .macro "VNP", .macro "MAP4"
      , .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .guard "UBIT" .eq (.num 1 none)
      , .capture "REG" [.wild 'r', .wild 'r', .wild 'r']
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .guard "ND" .eq (.num 0 none), .guard "NF" .eq (.num 0 none)
      , .macro "VL128", .macro "mode64", .macro "NOEVSR"
      , .guard "ZEROING" .eq (.num 0 none), .ntCall "EVAPX" none ]
      [ regOp "REG0" "GPR8_B" .rw, regOp "REG1" "GPR8_R" .r ] ]

private def w2DsFields : List String :=
  ["SKIP_OSZ", "NOREX2", "NEED_SIB", "ENC_DELETE"]

private def w2P0ShardDb : LoweredXedDb :=
  lowerInstShard w2Macros w2DsFields w2Items

theorem w2P0ShardDb_wf : XedDb.Wf w2P0ShardDb := checkDbWf_sound (by rfl)

/-- P0-1 (`DF64` + `REXW=1` override): `66 48 58` (`POP RAX`) decodes with `EOSZ = 3` and `"RAX"`
(not `"AX"`), whereas `66 58` (`POP AX`) decodes with `EOSZ = 1` and `"AX"`. -/
theorem p0_1_df64_rexw_override :
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0x48, 0x58]) inst ∧
      inst.iclass = "POP" ∧ inst.len = 3 ∧ inst.env.get "EOSZ" = 3 ∧
      inst.ops.map (·.reg?) = [some "RAX"]) ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0x58]) inst ∧
      inst.iclass = "POP" ∧ inst.len = 2 ∧ inst.env.get "EOSZ" = 1 ∧
      inst.ops.map (·.reg?) = [some "AX"]) ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0xC3]) inst ∧
      inst.iclass = "RET_NEAR" ∧ inst.env.get "OSZ" = 0 ∧ inst.env.get "EOSZ" = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64 (mkBytes [0x66, 0x48, 0x58]) = some _),
      rfl, rfl, rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64 (mkBytes [0x66, 0x58]) = some _),
      rfl, rfl, rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64 (mkBytes [0x66, 0xC3]) = some _),
      rfl, rfl, rfl⟩

/-- P0-2 (`EVAPX`): `ADC` APX EVEX accepts `NF = 0, MASK = 0`, rejects `MASK = 1` and `MASK = 4`
under `NF = 0`, and clears `MASK := 0` when `NF = 1, MASK = 4`. -/
theorem p0_2_evapx_guards_and_nf_mask4 :
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64
        (mkBytes [0x62, 0xF4, 0x7C, 0x08, 0x10, 0xC0]) inst ∧
      inst.iclass = "ADC" ∧ inst.len = 6 ∧
      inst.env.get "EVVSPACE" = 1 ∧ inst.env.get "SCC" = 0 ∧ inst.env.get "BCRC" = 0 ∧
      inst.ops.map (·.reg?) = [some "AL", some "AL"]) ∧
    decodeOne? w2P0ShardDb .long64 (mkBytes [0x62, 0xF4, 0x7C, 0x09, 0x10, 0xC0]) = none ∧
    decodeOne? w2P0ShardDb .long64 (mkBytes [0x62, 0xF4, 0x7C, 0x0C, 0x10, 0xC0]) = none ∧
    (let env1 := ((FieldEnv.empty.set "NF" 1).set "MASK" 4)
     ∃ env', evalPatternNt ByteArray.empty 0 env1 "EVAPX" = some (env', 0) ∧
       env'.get "EVVSPACE" = 1 ∧ env'.get "MASK" = 0 ∧
       env'.get "SCC" = 0 ∧ env'.get "BCRC" = 0) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0x62, 0xF4, 0x7C, 0x08, 0x10, 0xC0]) = some _),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- P0-2 (`IMMUNE66`, `IMMUNE_REXW`, `REFINING66`, `CR_WIDTH`): non-`.noop` semantics in shard. -/
theorem p0_2_prefix_nts_enforced :
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64
        (mkBytes [0xF3, 0x0F, 0x38, 0xF6, 0xC0]) inst ∧
      inst.iclass = "ADOX" ∧ inst.env.get "OSZ" = 0 ∧ inst.env.get "EOSZ" = 2) ∧
    decodeOne? w2P0ShardDb .long64 (mkBytes [0x66, 0xF3, 0x0F, 0x38, 0xF6, 0xC0]) = none ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64
        (mkBytes [0x66, 0xF0, 0x0F, 0xC7, 0x08]) inst ∧
      inst.iclass = "CMPXCHG8B_LOCK" ∧ inst.env.get "OSZ" = 0 ∧ inst.env.get "EOSZ" = 2) ∧
    decodeOne? w2P0ShardDb .long64 (mkBytes [0x66, 0xF3, 0xF0, 0x0F, 0xC7, 0x08]) = none ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64
        (mkBytes [0xF3, 0xF0, 0x0F, 0xC7, 0x08]) inst ∧
      inst.iclass = "CMPXCHG8B_LOCK" ∧ inst.env.get "OSZ" = 0 ∧ inst.env.get "EOSZ" = 2) ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0x48, 0xE5, 0x10]) inst ∧
      inst.iclass = "IN" ∧ inst.env.get "EOSZ" = 2) ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0xE5, 0x10]) inst ∧
      inst.iclass = "IN" ∧ inst.env.get "EOSZ" = 1) ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0x0F, 0x10, 0xC0]) inst ∧
      inst.iclass = "MOVUPD" ∧ inst.env.get "OSZ" = 0 ∧ inst.env.get "EOSZ" = 2) ∧
    (∃ inst, XedDb.Decodes w2P0ShardDb .long64 (mkBytes [0x66, 0x0F, 0x22, 0xC0]) inst ∧
      inst.iclass = "MOV_CR" ∧ inst.env.get "OSZ" = 0 ∧ inst.env.get "EOSZ" = 3 ∧
      inst.env.get "DF64" = 1) := by
  refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0xF3, 0x0F, 0x38, 0xF6, 0xC0]) = some _), rfl, rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0x66, 0xF0, 0x0F, 0xC7, 0x08]) = some _), rfl, rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0xF3, 0xF0, 0x0F, 0xC7, 0x08]) = some _), rfl, rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0x66, 0x48, 0xE5, 0x10]) = some _), rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0x66, 0xE5, 0x10]) = some _), rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0x66, 0x0F, 0x10, 0xC0]) = some _), rfl, rfl, rfl⟩
  · exact ⟨_, decodeOne?_sound
        (rfl : decodeOne? w2P0ShardDb .long64
          (mkBytes [0x66, 0x0F, 0x22, 0xC0]) = some _), rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 2. Elf64 P1-2 Constructive `<= std3` Regression Witnesses
-- ============================================================================

private def badRelocPastEnd : Elf64Input :=
  { mach := .x86_64
    text := mkBytes [0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false, size := 0 }]
    relocs := [{ offset := 1, sym := "f", kind := .x86_64Plt32, addend := -4 }] }

private def badRelocPartial4B : Elf64Input :=
  { mach := .x86_64
    text := mkBytes [0x90, 0x90, 0x90, 0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false, size := 0 }]
    relocs := [{ offset := 1, sym := "f", kind := .x86_64Plt32, addend := -4 }] }

private def badOobTextSym : Elf64Input :=
  { mach := .x86_64
    text := mkBytes [0x90, 0xc3]
    syms := [{ name := "f", textOff := 1, isGlobal := true, isDefined := true,
               size := 2, isFunc := true }] }

private def badOobMapSym : Elf64Input :=
  { mach := .aarch64
    text := mkBytes [0x1f, 0x20, 0x03, 0xd5]
    syms := []
    mapSyms := [{ name := "$x", textOff := 5 }] }

private def okExact4BReloc : Elf64Input :=
  { mach := .x86_64
    text := mkBytes [0x90, 0x90, 0x90, 0x90]
    syms := [{ name := "f", textOff := 0, isGlobal := true, isDefined := false, size := 0 }]
    relocs := [{ offset := 0, sym := "f", kind := .x86_64Plt32, addend := -4 }] }

private theorem rejected_of_sound_absurd {inp : Elf64Input}
    (habs : ∀ elf, serializeElf64 inp = .ok elf → False) :
    (serializeElf64 inp).isOk = false := by
  cases h : serializeElf64 inp with
  | error _ => rfl
  | ok elf => exact False.elim (habs elf h)

/-- Elf64 P1-2 validation + constructive soundness witness (`<= std3`). -/
theorem w2_elf64_p1_2_reloc_and_bounds :
    (serializeElf64 badRelocPastEnd).isOk = false ∧
    (serializeElf64 badRelocPartial4B).isOk = false ∧
    (serializeElf64 badOobTextSym).isOk = false ∧
    (serializeElf64 badOobMapSym).isOk = false ∧
    (∀ elf, serializeElf64 okExact4BReloc = .ok elf →
      ∃ w : Elf64SoundWitness okExact4BReloc elf,
        w.symEntries.size < 4294967296 ∧ w.strtabBytes.size < 4294967296 ∧
        ∀ j (hj : j < okExact4BReloc.relocs.length),
          okExact4BReloc.relocs[j].offset + 4 ≤ okExact4BReloc.text.size) := by
  refine ⟨rejected_of_sound_absurd ?_, rejected_of_sound_absurd ?_,
      by decide, by decide, ?_⟩
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have h4 := (w.rela_entries 0 (by decide)).1
    simp [badRelocPastEnd, mkBytes, ByteArray.size] at h4
  · intro elf h
    obtain ⟨w⟩ := serializeElf64_sound _ elf h
    have h4 := (w.rela_entries 0 (by decide)).1
    simp [badRelocPartial4B, mkBytes, ByteArray.size] at h4
  · intro elf hok
    obtain ⟨w⟩ := serializeElf64_sound okExact4BReloc elf hok
    exact ⟨w, w.symtab_u32_bounds.1, w.symtab_u32_bounds.2,
      fun j hj => (w.rela_entries j hj).1⟩

-- ============================================================================
-- 3. Live Full 11,018-Form XED `v2026.08.23` DB Counterexample Verification
-- ============================================================================

private meta def xedRoot : String := "third_party/xed-v2026.08.23"

private meta def enumFiles : List String :=
  [ "xed-addr-width-enum.txt", "xed-flag-action-enum.txt", "xed-flag-enum.txt"
  , "xed-machine-modes-enum.txt", "xed-operand-action-enum.txt"
  , "xed-operand-visibility-enum.txt", "xed-reg-role.enum.txt", "xed-syntax-enum.txt" ]

private meta def loadFullLoweredDecDb : Lean.MetaM LoweredXedDb := do
  let dgen := s!"{xedRoot}/dgen"
  let compat : CompatMode := { ignoreEncVersion := true }
  let parseFile {α : Type} (lbl path : String) (p : ByteArray → Except String α) :
      Lean.MetaM α := do
    let raw ← IO.FS.readBinFile path
    IO.ofExcept (match p raw with | .ok a => .ok a | .error e => .error s!"{lbl}: {e}")
  let fields ← parseFile "all-fields" s!"{dgen}/all-fields.txt" parseFieldsBytes
  let rawRegs ← parseFile "all-regs" s!"{dgen}/all-registers.txt" parseRegistersBytes
  let rawWidths ← parseFile "all-widths" s!"{dgen}/all-widths.txt" parseWidthsBytes
  let widths ← IO.ofExcept (mergeWidths compat rawWidths)
  let extraWidths ← parseFile "all-ew" s!"{dgen}/all-extra-widths.txt" parseExtraWidthsBytes
  let rawElems ← parseFile "all-elems" s!"{dgen}/all-element-types.txt" parseElemTypesBytes
  let elemTypes ← IO.ofExcept (mergeElemTypes compat rawElems)
  let elemTypeBases ← parseFile "etb" s!"{dgen}/all-element-type-base.txt" parseMetaEnumBytes
  let errorsEnum ← parseFile "errs" s!"{dgen}/all-errors.txt" parseMetaEnumBytes
  let stateMacros ← parseFile "state" s!"{dgen}/all-state.txt" parseStateBytes
  let rawConvs ← parseFile "conv" s!"{dgen}/all-conversion-table.txt" parseConvTablesBytes
  let convTables ← IO.ofExcept (mergeConvTables compat rawConvs)
  let ptrNames ← parseFile "ptr" s!"{dgen}/all-pointer-names.txt" parsePtrNamesBytes
  let chips ← parseFile "chips" s!"{dgen}/all-chip-models.txt" parseChipDeclsBytes
  let cpuid ← parseFile "cpuid" s!"{dgen}/all-cpuid.txt" parseCpuidEntriesBytes
  let maps ← parseFile "maps" s!"{dgen}/all-map-descriptions.txt" parseMapDescsBytes
  let spineItems ← parseFile "spine" s!"{dgen}/all-dec-spine.txt" (parsePatItemsBytes false)
  let some decSpine := (mergeNts (extractNtDefs spineItems)).head?
    | throwError "missing spine NT"
  let decItems ← parseFile "dec-pat" s!"{dgen}/all-dec-patterns.txt" (parsePatItemsBytes false)
  let encDecItems ← parseFile "enc-dec" s!"{dgen}/all-enc-dec-patterns.txt"
    (parsePatItemsBytes false)
  let mut enumPairs : Array (String × MetaEnum) := #[]
  for fname in enumFiles do
    let m ← parseFile fname s!"{xedRoot}/enum/{fname}" parseMetaEnumBytes
    enumPairs := enumPairs.push (fname, m)
  let decInstItems ← parseFile "dec-inst" s!"{dgen}/all-dec-instructions.txt"
    parseInstItemsBytes
  let decUDel := (decInstItems.filterMap fun | .udelete u => some u | .block _ => none).toArray
  let decBlks := (decInstItems.filterMap fun | .block b => some b | .udelete _ => none).toArray
  let fullDb : XedDb :=
    { fields := fields.toArray
    , registers := (mergeRegisters compat rawRegs).toArray
    , widths := widths.toArray
    , extraWidths := extraWidths.toArray
    , elemTypes := elemTypes.toArray
    , elemTypeBases := elemTypeBases
    , errors := errorsEnum
    , enums := enumPairs
    , maps := maps.toArray
    , state := stateMacros.toArray
    , convTables := convTables.toArray
    , ptrNames := ptrNames.toArray
    , chips := chips.toArray
    , cpuid := cpuid.toArray
    , decSpine := decSpine
    , decNts := (mergeNts (extractNtDefs decItems)).toArray
    , encDecNts := (mergeNts (extractNtDefs encDecItems)).toArray
    , encNts := #[], encSeqs := #[]
    , decInsts := decBlks, decUDel := decUDel
    , encInsts := #[], encUDel := #[] }
  IO.ofExcept (lowerDb compat fullDb #[])

private meta def requireLiveSome (db : LoweredXedDb) (tag : String) (bs : List UInt8)
    (expIclass : String) (expLen : Nat) (p : XedDecodedInst → Bool) : Lean.MetaM Unit := do
  match decodeOne? db .long64 (ByteArray.mk bs.toArray) with
  | none => throwError "live XED decode failed (none): {tag}"
  | some inst =>
    if inst.iclass != expIclass || inst.len != expLen || !p inst then
      throwError ("live XED decode mismatch ({tag}): " ++
        s!"iclass={inst.iclass} len={inst.len} iform={inst.iform} " ++
        s!"EOSZ={inst.env.get "EOSZ"} OSZ={inst.env.get "OSZ"}")

private meta def requireLiveNone (db : LoweredXedDb) (tag : String) (bs : List UInt8) :
    Lean.MetaM Unit := do
  match decodeOne? db .long64 (ByteArray.mk bs.toArray) with
  | none => pure ()
  | some inst =>
    throwError "live XED decode should reject ({tag}), got {inst.iclass} ({inst.iform})"

run_meta do
  if (serializeElf64 badRelocPastEnd).isOk then
    throwError "SoundnessW2XedElfTest: badRelocPastEnd unexpectedly accepted"
  if (serializeElf64 badRelocPartial4B).isOk then
    throwError "SoundnessW2XedElfTest: badRelocPartial4B unexpectedly accepted"
  if !(serializeElf64 okExact4BReloc).isOk then
    throwError "SoundnessW2XedElfTest: okExact4BReloc unexpectedly rejected"
  let db ← loadFullLoweredDecDb
  if !checkDbWf db then
    throwError "SoundnessW2XedElfTest: full XED DB checkDbWf failed"
  -- P0-1 (`DF64` + `REXW=1`)
  requireLiveSome db "DF64 66 48 58 (POP RAX)" [0x66, 0x48, 0x58] "POP" 3 fun i =>
    i.env.get "EOSZ" == 3 &&
    (i.ops.filter (·.vis != .supp)).map (·.reg?) == [some "RAX"]
  requireLiveSome db "DF64 66 58 (POP AX)" [0x66, 0x58] "POP" 2 fun i =>
    i.env.get "EOSZ" == 1 &&
    (i.ops.filter (·.vis != .supp)).map (·.reg?) == [some "AX"]
  requireLiveSome db "DF64 66 48 C3 (RET_NEAR)" [0x66, 0x48, 0xC3] "RET_NEAR" 3 fun i =>
    i.env.get "EOSZ" == 3 && i.env.get "OSZ" == 0
  -- P0-2 (`EVAPX` MASK guards)
  requireLiveSome db "EVAPX NF=0 MASK=0 ADC" [0x62, 0xF4, 0x7C, 0x08, 0x10, 0xC0] "ADC" 6 fun i =>
    i.env.get "EVVSPACE" == 1 && i.env.get "SCC" == 0 && i.env.get "BCRC" == 0
  requireLiveNone db "EVAPX NF=0 MASK=1 rejected" [0x62, 0xF4, 0x7C, 0x09, 0x10, 0xC0]
  requireLiveNone db "EVAPX NF=0 MASK=4 rejected" [0x62, 0xF4, 0x7C, 0x0C, 0x10, 0xC0]
  -- P0-2 (`IMMUNE66`, `IMMUNE_REXW`, `REFINING66`, `CR_WIDTH`)
  requireLiveSome db "IMMUNE66 ADOX" [0xF3, 0x0F, 0x38, 0xF6, 0xC0] "ADOX" 5 fun i =>
    i.env.get "OSZ" == 0 && i.env.get "EOSZ" == 2
  requireLiveNone db "IMMUNE66 66 F3 ADOX rejected" [0x66, 0xF3, 0x0F, 0x38, 0xF6, 0xC0]
  requireLiveSome db "IMMUNE66 66 LOCK CMPXCHG8B" [0x66, 0xF0, 0x0F, 0xC7, 0x08]
    "CMPXCHG8B_LOCK" 5 fun i => i.env.get "OSZ" == 0 && i.env.get "EOSZ" == 2
  requireLiveNone db "IMMUNE66 66 F3 LOCK CMPXCHG8B rejected"
    [0x66, 0xF3, 0xF0, 0x0F, 0xC7, 0x08]
  requireLiveSome db "IMMUNE66 F3 LOCK CMPXCHG8B (XRELEASE)" [0xF3, 0xF0, 0x0F, 0xC7, 0x08]
    "CMPXCHG8B_LOCK" 5 fun i => i.env.get "OSZ" == 0 && i.env.get "EOSZ" == 2
  requireLiveSome db "IMMUNE_REXW 66 48 E5 10" [0x66, 0x48, 0xE5, 0x10] "IN" 4 fun i =>
    i.env.get "EOSZ" == 2
  requireLiveSome db "IMMUNE_REXW 66 E5 10" [0x66, 0xE5, 0x10] "IN" 3 fun i =>
    i.env.get "EOSZ" == 1
  requireLiveSome db "REFINING66 MOVUPD" [0x66, 0x0F, 0x10, 0xC0] "MOVUPD" 4 fun i =>
    i.env.get "OSZ" == 0 && i.env.get "EOSZ" == 2
  requireLiveSome db "CR_WIDTH 66 MOV_CR" [0x66, 0x0F, 0x22, 0xC0] "MOV_CR" 4 fun i =>
    i.env.get "OSZ" == 0 && i.env.get "EOSZ" == 3 && i.env.get "DF64" == 1
  IO.println ("OK (SoundnessW2XedElfTest): full 11,018-form XED DB passed all " ++
    "P0-1 (DF64 REXW=1) & P0-2 (EVAPX/IMMUNE66/IMMUNE_REXW/REFINING66/CR_WIDTH) checks!")

#assert_std3 w2P0ShardDb_wf
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``w2P0ShardDb_wf, ``p0_1_df64_rexw_override, ``p0_2_evapx_guards_and_nf_mask4,
  ``p0_2_prefix_nts_enforced, ``w2_elf64_p1_2_reloc_and_bounds]

end LeanQbeTest.T.SoundnessW2XedElfTest
