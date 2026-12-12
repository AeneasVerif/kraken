/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Xed.Spec
import LeanQbe.T.Examples.Xed.Db
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Xed.Spec
meta import LeanQbe.T.Examples.Xed.Db
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Intel XED `v2026.08.23` D1 Constructive & Sharded `T1` Kernel Validation

Pure `<= std3` constructive kernel validation suite (no external oracles, no IO):
1. Constructive theorem witnesses for `InstOpParser`, `InstParser`, `NormSlice`, and `Semantics`.
2. Sharded `T1` kernel `rfl` (`t_kernel_rfl`) proofs of `XedDb.Decodes` and prefix-free
   `decodes_append_tail` across 3 compact `lowerInstShard` shards using verbatim `v2026.08.23`
   patterns:
   - Shard 1: Legacy scalar & REX (`NOP`, `RET_NEAR`, `MOV r64,r64`, `ADD r64,r64`,
     `ADD r64,simm8`, `MOV r64,imm64`).
   - Shard 2: `0F` escape, ModRM/SIB/disp/RIP-rel, branches (`IMUL r64,r64`, `MOVZX r32,r8`,
     `LEA [rsp+rcx*4+0x10]`, `MOV [rip+disp32]`, `JMP rel8`, `CALL_NEAR rel32`, `JZ rel32`).
   - Shard 3: VEX2/VEX3 BMI2 (`SHLX`, `RORX`, `VZEROUPPER`) + `NormSlice` reflection proof.
   - `x64SubsetDb`: 25-form real x86-64 subset discharging full `XedDb.Wf` (`checkDbWf_sound`),
     `S5-18` `BSWAP` (`0F C8+r` / `48 0F C8+r` / `41 0F C8+r`), `PAUSE` (`REP=3` vs `NOP`),
     and `S5-05` 3DNow! post-ModRM (`PI2FW`/`PI2FD`) discrimination.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.XedDbD1KernelTest

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.InstOpParser
open LeanQbe.T.Examples.Xed.Spec.InstParser
open LeanQbe.T.Examples.Xed.Db
open LeanQbe.T.Examples.Xed.Db.Lower
open LeanQbe.T.Examples.Xed.Db.Semantics
open LeanQbe.T.Examples.Xed.Db.NormSlice

-- ============================================================================
-- 1. Constructive `<= std3` Theorem Witnesses
-- ============================================================================

theorem xed_d1_op_spec_roundtrip (o : OpSpec) (h : OpSpecWf o) :
    parseOpSpec (prettyOpSpec o) = .ok o :=
  parseOpSpec_pretty o h

theorem xed_d1_flags_spec_roundtrip (cs : List FlagClause)
    (h : ∀ c ∈ cs, FlagClauseWf c) :
    parseFlagsSpec (prettyFlagsSpec cs) = .ok cs :=
  parseFlagsSpec_pretty cs h

theorem xed_d1_inst_items_roundtrip (items : List InstItem)
    (h : ∀ it ∈ items, InstItemWf it) :
    parseInstItems (prettyInstItems items) = .ok items :=
  parseInstItems_pretty items h

theorem xed_d1_wf_forms_ok {db : LoweredXedDb} (h : checkDbWfStatic db = true) :
    ∀ f ∈ db.decForms.toList,
      f.formId > 0 ∧ f.iclass ≠ "" ∧ f.iform ≠ "" ∧ f.cpl ≤ 3 :=
  checkDbWfStatic_formsOk h

theorem xed_d1_decodes_deterministic {db : LoweredXedDb} (hWf : XedDb.Wf db)
    {mode : XedMode} {bytes : ByteArray} {i₁ i₂ : XedDecodedInst}
    (h₁ : XedDb.Decodes db mode bytes i₁) (h₂ : XedDb.Decodes db mode bytes i₂) :
    i₁ = i₂ :=
  decodes_deterministic hWf h₁ h₂

theorem xed_d1_decodes_append_tail {db : LoweredXedDb} {mode : XedMode}
    {bs tail : ByteArray} {inst : XedDecodedInst}
    (h : XedDb.Decodes db mode bs inst) :
    XedDb.Decodes db mode (bs ++ tail) inst :=
  decodes_append_tail h

theorem xed_d1_decodeOne_sound {db : LoweredXedDb} {mode : XedMode}
    {bytes : ByteArray} {inst : XedDecodedInst}
    (h : decodeOne? db mode bytes = some inst) :
    XedDb.Decodes db mode bytes inst :=
  decodeOne?_sound h

theorem xed_d1_decodeOne_complete {db : LoweredXedDb} (hWf : XedDb.Wf db)
    {mode : XedMode} {bytes : ByteArray} {inst : XedDecodedInst}
    (h : XedDb.Decodes db mode bytes inst) :
    decodeOne? db mode bytes = some inst :=
  decodeOne?_complete hWf h

theorem xed_d1_norm_lines_sound {raw : String} {expected : List InstItem}
    (h : checkNormInstLines raw expected = true)
    (hwf : ∀ it ∈ expected, InstItemWf it) :
    parseInstItems raw = .ok expected :=
  checkNormInstLines_sound h hwf

theorem xed_d1_norm_bytes_sound {raw : ByteArray} {expected : List InstItem}
    (h : checkNormInstBytes raw expected = true)
    (hwf : ∀ it ∈ expected, InstItemWf it) :
    parseInstItemsBytes raw = .ok expected :=
  checkNormInstBytes_sound h hwf

-- ============================================================================
-- 2. Shared Helpers & Minimal Verbatim `all-state.txt` Macro Subset
-- ============================================================================

private def mkBytes (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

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

private def byteTok (b : Nat) : PatTok :=
  let bit (k : Nat) : BitVal := if (b / (2 ^ k)) % 2 == 1 then .b1 else .b0
  .bits [bit 7, bit 6, bit 5, bit 4, bit 3, bit 2, bit 1, bit 0]

private def mod3Tok : List PatTok :=
  [ .capture "MOD" [.b1, .b1]
  , .guard "MOD" .eq (.num 3 none)
  , .capture "REG" [.wild 'r', .wild 'r', .wild 'r']
  , .capture "RM" [.wild 'n', .wild 'n', .wild 'n'] ]

private def modMemTok : List PatTok :=
  [ .capture "MOD" [.wild 'm', .wild 'm']
  , .guard "MOD" .neq (.num 3 none)
  , .capture "REG" [.wild 'r', .wild 'r', .wild 'r']
  , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
  , .ntCall "MODRM" none ]

private def shardMacros : List (String × List PatTok) :=
  [ ("mode64", [.guard "MODE" .eq (.num 2 none)])
  , ("not64", [.guard "MODE" .neq (.num 2 none)])
  , ("norex2_prefix",
        [.guard "REX2" .eq (.num 0 none), .guard "NOREX2" .eq (.num 1 none)])
  , ("not_refining_f3", [.guard "REP" .neq (.num 3 none)])
  , ("norexb_prefix", [.guard "REXB" .eq (.num 0 none)])
  , ("norexb4_prefix", [.guard "REXB4" .eq (.num 0 none)])
  , ("refining_f3", [.guard "REP" .eq (.num 3 none)])
  , ("VV1", [.guard "VEXVALID" .eq (.num 1 none)])
  , ("V0F", [.guard "MAP" .eq (.num 1 none)])
  , ("V0F38", [.guard "MAP" .eq (.num 2 none)])
  , ("V0F3A", [.guard "MAP" .eq (.num 3 none)])
  , ("VNP", [.guard "VEX_PREFIX" .eq (.num 0 none)])
  , ("V66", [.guard "VEX_PREFIX" .eq (.num 1 none)])
  , ("VF2", [.guard "VEX_PREFIX" .eq (.num 2 none)])
  , ("VL128", [.guard "VL" .eq (.num 0 none)])
  , ("W1",
        [.guard "REXW" .eq (.num 1 none), .guard "SKIP_OSZ" .eq (.num 1 none)])
  , ("NOVSR",
        [.guard "VEXDEST3" .eq (.num 1 (some 1)),
         .guard "VEXDEST210" .eq (.num 7 (some 3))]) ]

-- ============================================================================
-- 3. Shard 1 (`t_kernel_rfl`): Legacy Scalar & REX
-- ============================================================================

private def shard1Items : List InstItem :=
  [ mkBlock "NOP" "NOP" "BASE" "I86" "NOP_90"
      [ .bits [.b1, .b0, .b0, .b1, .b0]
      , .capture "SRM" [.b0, .b0, .b0]
      , .guard "SRM" .eq (.num 0 none)
      , .macro "not_refining_f3", .macro "norexb_prefix", .macro "norexb4_prefix" ] []
  , mkBlock "RET_NEAR" "RET" "BASE" "I86" "RET_NEAR"
      [ byteTok 0xC3, .ntCall "DF64" none, .ntCall "IMMUNE66_LOOP64" none ]
      [ { lhs := "REG0", rhs := .reg "XED_REG_STACKPOP", rw := some .rw, vis := .supp
        , oc2 := none, xtype := none, txtCvt := none, multiReg := none }
      , { lhs := "REG1", rhs := .nt "rIP", rw := some .w, vis := .supp
        , oc2 := none, xtype := none, txtCvt := none, multiReg := none } ]
  , mkBlock "MOV" "DATAXFER" "BASE" "I86" "MOV_GPRv_GPRv_89"
      (byteTok 0x89 :: mod3Tok)
      [ regOp "REG0" "GPRv_B" .w, regOp "REG1" "GPRv_R" .r ]
  , mkBlock "ADD" "BINARY" "BASE" "I86" "ADD_GPRv_GPRv_01"
      (byteTok 0x01 :: mod3Tok)
      [ regOp "REG0" "GPRv_B" .rw, regOp "REG1" "GPRv_R" .r ]
  , mkBlock "ADD" "BINARY" "BASE" "I86" "ADD_GPRv_IMMb"
      [ byteTok 0x83, .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .capture "REG" [.b0, .b0, .b0]
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .ntCall "SIMM8" none ]
      [ regOp "REG0" "GPRv_B" .rw, immOp "IMM0" "b" ]
  , mkBlock "MOV" "DATAXFER" "BASE" "I86" "MOV_GPRv_IMMv"
      [ .bits [.b1, .b0, .b1, .b1, .b1]
      , .capture "SRM" [.wild 'r', .wild 'r', .wild 'r']
      , .ntCall "UIMMv" none ]
      [ regOp "REG0" "GPRv_SB" .w, immOp "IMM0" "v" ] ]

private def shardDsFields : List String :=
  ["SKIP_OSZ", "NOREX2", "NEED_SIB", "ENC_DELETE"]

private def shard1Db : LoweredXedDb := lowerInstShard shardMacros shardDsFields shard1Items

theorem t_kernel_rfl_shard1_wf : checkDbWfStatic shard1Db = true := rfl

theorem shard1Db_wf : XedDb.Wf shard1Db := checkDbWf_sound (by rfl)

theorem t_kernel_rfl_nop :
    ∃ inst, XedDb.Decodes shard1Db .long64 (mkBytes [0x90]) inst ∧
      inst.iclass = "NOP" ∧ inst.len = 1 ∧ inst.ops = [] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard1Db .long64 (mkBytes [0x90]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_ret_near :
    ∃ inst, XedDb.Decodes shard1Db .long64 (mkBytes [0xC3]) inst ∧
      inst.iclass = "RET_NEAR" ∧ inst.len = 1 :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard1Db .long64 (mkBytes [0xC3]) = some _), rfl, rfl⟩

theorem t_kernel_rfl_mov_r64_r64 :
    ∃ inst, XedDb.Decodes shard1Db .long64 (mkBytes [0x48, 0x89, 0xD8]) inst ∧
      inst.iclass = "MOV" ∧ inst.len = 3 ∧
      inst.ops.map (·.reg?) = [some "RAX", some "RBX"] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard1Db .long64 (mkBytes [0x48, 0x89, 0xD8]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_add_r64_r64 :
    ∃ inst, XedDb.Decodes shard1Db .long64 (mkBytes [0x48, 0x01, 0xF8]) inst ∧
      inst.iclass = "ADD" ∧ inst.len = 3 ∧
      inst.ops.map (·.reg?) = [some "RAX", some "RDI"] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard1Db .long64 (mkBytes [0x48, 0x01, 0xF8]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_add_r64_simm8 :
    ∃ inst, XedDb.Decodes shard1Db .long64 (mkBytes [0x48, 0x83, 0xC0, 0x01]) inst ∧
      inst.iclass = "ADD" ∧ inst.len = 4 ∧
      inst.ops.map (·.reg?) = [some "RAX", none] ∧
      inst.ops.map (·.imm?) = [none, some 1] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard1Db .long64 (mkBytes [0x48, 0x83, 0xC0, 0x01]) = some _),
    rfl, rfl, rfl, rfl⟩

theorem t_kernel_rfl_mov_r64_imm64 :
    ∃ inst, XedDb.Decodes shard1Db .long64
        (mkBytes [0x48, 0xB8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]) inst ∧
      inst.iclass = "MOV" ∧ inst.len = 10 ∧
      inst.ops.map (·.reg?) = [some "RAX", none] ∧
      inst.ops.map (·.imm?) = [none, some 0x0807060504030201] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard1Db .long64
          (mkBytes [0x48, 0xB8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]) = some _),
    rfl, rfl, rfl, rfl⟩

/-- Prefix-freeness witness: `MOV RAX, RBX` decodes identically with arbitrary trailing `tail`. -/
theorem t_kernel_rfl_mov_append_tail (tail : ByteArray) :
    ∃ inst, XedDb.Decodes shard1Db .long64 (mkBytes [0x48, 0x89, 0xD8] ++ tail) inst ∧
      inst.iclass = "MOV" ∧ inst.len = 3 := by
  obtain ⟨inst, hdec, hic, hlen, _⟩ := t_kernel_rfl_mov_r64_r64
  exact ⟨inst, decodes_append_tail hdec, hic, hlen⟩

-- ============================================================================
-- 4. Shard 2 (`t_kernel_rfl`): 0F Escape, ModRM/SIB/Disp/RIP-Rel, Branches
-- ============================================================================

private def shard2Items : List InstItem :=
  [ mkBlock "IMUL" "BINARY" "BASE" "I86" "IMUL_GPRv_GPRv"
      (byteTok 0x0F :: byteTok 0xAF :: mod3Tok)
      [ regOp "REG0" "GPRv_R" .rw, regOp "REG1" "GPRv_B" .r ]
  , mkBlock "MOVZX" "DATAXFER" "BASE" "I386" "MOVZX_GPRv_GPR8"
      (byteTok 0x0F :: byteTok 0xB6 :: mod3Tok)
      [ regOp "REG0" "GPRv_R" .w, regOp "REG1" "GPR8_B" .r ]
  , mkBlock "LEA" "MISC" "BASE" "I86" "LEA_GPRv_AGEN"
      (byteTok 0x8D :: modMemTok ++ [.ntCall "REMOVE_SEGMENT" none])
      [ regOp "REG0" "GPRv_R" .w
      , { lhs := "AGEN", rhs := .bare, rw := some .r, vis := .expl
        , oc2 := none, xtype := none, txtCvt := none, multiReg := none } ]
  , mkBlock "MOV" "DATAXFER" "BASE" "I86" "MOV_GPRv_MEMv"
      (byteTok 0x8B :: modMemTok)
      [ regOp "REG0" "GPRv_R" .w, memOp "MEM0" "v" .r ]
  , mkBlock "JMP" "UNCOND_BR" "BASE" "I86" "JMP_RELBRb"
      [ byteTok 0xEB, .macro "mode64", .macro "norex2_prefix"
      , .ntCall "FORCE64" none, .ntCall "BRDISP8" none ]
      [ immOp "RELBR" "b" ]
  , mkBlock "CALL_NEAR" "CALL" "BASE" "I86" "CALL_NEAR_RELBRd"
      [ byteTok 0xE8, .macro "mode64", .macro "norex2_prefix"
      , .ntCall "BRDISP32" none, .ntCall "DF64" none, .ntCall "FORCE64" none ]
      [ immOp "RELBR" "d" ]
  , mkBlock "JZ" "COND_BR" "BASE" "I86" "JZ_RELBRd"
      [ byteTok 0x0F, byteTok 0x84, .macro "mode64", .macro "norex2_prefix"
      , .ntCall "FORCE64" none, .ntCall "BRANCH_HINT" none, .ntCall "BRDISP32" none ]
      [ immOp "RELBR" "d" ] ]

private def shard2Db : LoweredXedDb := lowerInstShard shardMacros shardDsFields shard2Items

theorem t_kernel_rfl_shard2_wf : checkDbWfStatic shard2Db = true := rfl

theorem shard2Db_wf : XedDb.Wf shard2Db := checkDbWf_sound (by rfl)

theorem t_kernel_rfl_imul_0f_af :
    ∃ inst, XedDb.Decodes shard2Db .long64 (mkBytes [0x48, 0x0F, 0xAF, 0xC3]) inst ∧
      inst.iclass = "IMUL" ∧ inst.len = 4 ∧
      inst.ops.map (·.reg?) = [some "RAX", some "RBX"] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard2Db .long64 (mkBytes [0x48, 0x0F, 0xAF, 0xC3]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_movzx_0f_b6 :
    ∃ inst, XedDb.Decodes shard2Db .long64 (mkBytes [0x0F, 0xB6, 0xC1]) inst ∧
      inst.iclass = "MOVZX" ∧ inst.len = 3 ∧
      inst.ops.map (·.reg?) = [some "EAX", some "CL"] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard2Db .long64 (mkBytes [0x0F, 0xB6, 0xC1]) = some _),
    rfl, rfl, rfl⟩

/-- `LEA RAX, [RSP + RCX*4 + 0x10]` (`48 8D 44 8C 10`): ModRM + SIB + disp8. -/
theorem t_kernel_rfl_lea_sib_disp8 :
    ∃ inst, XedDb.Decodes shard2Db .long64 (mkBytes [0x48, 0x8D, 0x44, 0x8C, 0x10]) inst ∧
      inst.iclass = "LEA" ∧ inst.len = 5 ∧
      inst.env.get "SIB" = 1 ∧ inst.env.get "SIBSCALE" = 2 ∧
      inst.env.get "SIBINDEX" = 1 ∧ inst.env.get "SIBBASE" = 4 ∧
      inst.env.get "DISP" = 0x10 ∧ inst.env.get "DISP_WIDTH" = 8 :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard2Db .long64 (mkBytes [0x48, 0x8D, 0x44, 0x8C, 0x10]) = some _),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `MOV RAX, [RIP + 0x12345678]` (`48 8B 05 78 56 34 12`): ModRM RIP-relative disp32. -/
theorem t_kernel_rfl_mov_rip_rel32 :
    ∃ inst, XedDb.Decodes shard2Db .long64
        (mkBytes [0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12]) inst ∧
      inst.iclass = "MOV" ∧ inst.len = 7 ∧
      inst.env.get "DISP" = 0x12345678 ∧ inst.env.get "DISP_WIDTH" = 32 :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard2Db .long64
          (mkBytes [0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12]) = some _),
    rfl, rfl, rfl, rfl⟩

theorem t_kernel_rfl_jmp_rel8 :
    ∃ inst, XedDb.Decodes shard2Db .long64 (mkBytes [0xEB, 0x04]) inst ∧
      inst.iclass = "JMP" ∧ inst.len = 2 ∧ inst.ops.map (·.imm?) = [some 4] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard2Db .long64 (mkBytes [0xEB, 0x04]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_call_rel32 :
    ∃ inst, XedDb.Decodes shard2Db .long64 (mkBytes [0xE8, 0x10, 0x00, 0x00, 0x00]) inst ∧
      inst.iclass = "CALL_NEAR" ∧ inst.len = 5 ∧ inst.ops.map (·.imm?) = [some 0x10] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard2Db .long64 (mkBytes [0xE8, 0x10, 0x00, 0x00, 0x00]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_jz_rel32 :
    ∃ inst, XedDb.Decodes shard2Db .long64
        (mkBytes [0x0F, 0x84, 0x20, 0x00, 0x00, 0x00]) inst ∧
      inst.iclass = "JZ" ∧ inst.len = 6 ∧ inst.ops.map (·.imm?) = [some 0x20] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard2Db .long64
          (mkBytes [0x0F, 0x84, 0x20, 0x00, 0x00, 0x00]) = some _),
    rfl, rfl, rfl⟩

-- ============================================================================
-- 5. Shard 3 (`t_kernel_rfl`): VEX2 / VEX3 BMI2 + `NormSlice` Reflection
-- ============================================================================

private def shard3Items : List InstItem :=
  [ mkBlock "SHLX" "BMI2" "BMI2" "BMI2" "SHLX_VGPR64d_VGPR64q_VGPR64q"
      ([ .macro "VV1", byteTok 0xF7, .macro "V0F38", .macro "V66"
       , .macro "W1", .macro "VL128", .macro "mode64" ] ++ mod3Tok)
      [ regOp "REG0" "VGPR64_R" .w, regOp "REG1" "VGPR64_B" .r, regOp "REG2" "VGPR64_N" .r ]
  , mkBlock "RORX" "BMI2" "BMI2" "BMI2" "RORX_VGPR64q_VGPR64q_IMMb"
      ([ .macro "VV1", byteTok 0xF0, .macro "VF2", .macro "V0F3A"
       , .macro "W1", .macro "VL128", .macro "NOVSR", .macro "mode64" ] ++
       mod3Tok ++ [.ntCall "UIMM8" none])
      [ regOp "REG0" "VGPR64_R" .w, regOp "REG1" "VGPR64_B" .r, immOp "IMM0" "b" ]
  , mkBlock "VZEROUPPER" "AVX" "AVX" "AVX" "VZEROUPPER"
      [ .macro "VV1", byteTok 0x77, .macro "VNP", .macro "V0F"
      , .macro "VL128", .macro "NOVSR" ] [] ]

private def shard3Db : LoweredXedDb := lowerInstShard shardMacros shardDsFields shard3Items

theorem t_kernel_rfl_shard3_wf : checkDbWfStatic shard3Db = true := rfl

theorem shard3Db_wf : XedDb.Wf shard3Db := checkDbWf_sound (by rfl)

/-- `SHLX RAX, RBX, RDX` (`C4 E2 E9 F7 C3`): VEX3 map2 V66 W1. -/
theorem t_kernel_rfl_shlx_vex3 :
    ∃ inst, XedDb.Decodes shard3Db .long64 (mkBytes [0xC4, 0xE2, 0xE9, 0xF7, 0xC3]) inst ∧
      inst.iclass = "SHLX" ∧ inst.len = 5 ∧
      inst.ops.map (·.reg?) = [some "RAX", some "RBX", some "RDX"] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard3Db .long64 (mkBytes [0xC4, 0xE2, 0xE9, 0xF7, 0xC3]) = some _),
    rfl, rfl, rfl⟩

/-- `RORX RAX, RBX, 7` (`C4 E3 FB F0 C3 07`): VEX3 map3 VF2 W1 NOVSR + imm8. -/
theorem t_kernel_rfl_rorx_vex3 :
    ∃ inst, XedDb.Decodes shard3Db .long64
        (mkBytes [0xC4, 0xE3, 0xFB, 0xF0, 0xC3, 0x07]) inst ∧
      inst.iclass = "RORX" ∧ inst.len = 6 ∧
      inst.ops.map (·.reg?) = [some "RAX", some "RBX", none] ∧
      inst.ops.map (·.imm?) = [none, none, some 7] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? shard3Db .long64
          (mkBytes [0xC4, 0xE3, 0xFB, 0xF0, 0xC3, 0x07]) = some _),
    rfl, rfl, rfl, rfl⟩

/-- `VZEROUPPER` (`C5 F8 77`): VEX2 map1 VNP VL128 NOVSR. -/
theorem t_kernel_rfl_vzeroupper_vex2 :
    ∃ inst, XedDb.Decodes shard3Db .long64 (mkBytes [0xC5, 0xF8, 0x77]) inst ∧
      inst.iclass = "VZEROUPPER" ∧ inst.len = 3 ∧ inst.ops = [] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? shard3Db .long64 (mkBytes [0xC5, 0xF8, 0x77]) = some _),
    rfl, rfl, rfl⟩

/-- `NormSlice` kernel reflection witness: raw XED slice with `#` comment and `\`
line continuation satisfies `checkNormInstLines` and `parseInstItems` via pure kernel `rfl`. -/
private def rawUdeleteSlice : String :=
  "# c\nUDELETE : \\\nFOO # tail\n"

private def expectedUdeleteItems : List InstItem :=
  [.udelete "FOO"]

theorem t_kernel_rfl_norm_slice_cert :
    checkNormInstLines rawUdeleteSlice expectedUdeleteItems = true := by
  unfold checkNormInstLines Lex.preprocessString Lex.preprocessStringLines
  simp only [rawUdeleteSlice, expectedUdeleteItems, Lex.joinContinuations,
    Lex.endsWithBackslash, Lex.dropLastChar, Lex.trimAscii, Lex.stripHashComment,
    Lex.splitOnChar, List.flatMap]
  rfl

theorem t_kernel_rfl_norm_slice_parse :
    parseInstItems rawUdeleteSlice = .ok expectedUdeleteItems := by
  apply checkNormInstLines_sound t_kernel_rfl_norm_slice_cert
  intro it hit
  simp only [expectedUdeleteItems, List.mem_singleton] at hit
  subst hit
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, trivial⟩, by decide⟩


-- ============================================================================
-- 6. Real x86-64 Subset (`S5-05` `XedDb.Wf` + `S5-18` `BSWAP` + `PI2FW`/`PI2FD`)
-- ============================================================================

private def x64ExtraItems : List InstItem :=
  [ mkBlock "BSWAP" "DATAXFER" "BASE" "I486REAL" "BSWAP_GPRv"
      [ byteTok 0x0F
      , .bits [.b1, .b1, .b0, .b0, .b1]
      , .capture "SRM" [.wild 'r', .wild 'r', .wild 'r'] ]
      [ regOp "REG0" "GPRv_SB" .rw ]
  , mkBlock "PAUSE" "MISC" "PAUSE" "PAUSE" "PAUSE"
      [ .bits [.b1, .b0, .b0, .b1, .b0]
      , .capture "SRM" [.b0, .b0, .b0]
      , .guard "SRM" .eq (.num 0 none)
      , .macro "refining_f3" ] []
  , mkBlock "AND" "LOGICAL" "BASE" "I86" "AND_GPRv_IMMb"
      [ byteTok 0x83, .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .capture "REG" [.b1, .b0, .b0]
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .ntCall "SIMM8" none ]
      [ regOp "REG0" "GPRv_B" .rw, immOp "IMM0" "b" ]
  , mkBlock "SUB" "BINARY" "BASE" "I86" "SUB_GPRv_IMMb"
      [ byteTok 0x83, .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .capture "REG" [.b1, .b0, .b1]
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .ntCall "SIMM8" none ]
      [ regOp "REG0" "GPRv_B" .rw, immOp "IMM0" "b" ]
  , mkBlock "CMP" "BINARY" "BASE" "I86" "CMP_GPRv_IMMb"
      [ byteTok 0x83, .capture "MOD" [.b1, .b1], .guard "MOD" .eq (.num 3 none)
      , .capture "REG" [.b1, .b1, .b1]
      , .capture "RM" [.wild 'n', .wild 'n', .wild 'n']
      , .ntCall "SIMM8" none ]
      [ regOp "REG0" "GPRv_B" .r, immOp "IMM0" "b" ]
  , mkBlock "PI2FW" "3DNOW" "3DNOW" "3DNOW" "PI2FW_MMXq_MEMq"
      (byteTok 0x0F :: byteTok 0x0F :: modMemTok ++ [byteTok 0x0C])
      [ regOp "REG0" "MMX_R" .rw, memOp "MEM0" "q" .r ]
  , mkBlock "PI2FW" "3DNOW" "3DNOW" "3DNOW" "PI2FW_MMXq_MMXq"
      (byteTok 0x0F :: byteTok 0x0F :: mod3Tok ++ [byteTok 0x0C])
      [ regOp "REG0" "MMX_R" .rw, regOp "REG1" "MMX_B" .r ]
  , mkBlock "PI2FD" "3DNOW" "3DNOW" "3DNOW" "PI2FD_MMXq_MEMq"
      (byteTok 0x0F :: byteTok 0x0F :: modMemTok ++ [byteTok 0x0D])
      [ regOp "REG0" "MMX_R" .rw, memOp "MEM0" "q" .r ]
  , mkBlock "PI2FD" "3DNOW" "3DNOW" "3DNOW" "PI2FD_MMXq_MMXq"
      (byteTok 0x0F :: byteTok 0x0F :: mod3Tok ++ [byteTok 0x0D])
      [ regOp "REG0" "MMX_R" .rw, regOp "REG1" "MMX_B" .r ] ]

private def x64SubsetDb : LoweredXedDb :=
  lowerInstShard shardMacros shardDsFields
    (shard1Items ++ shard2Items ++ shard3Items ++ x64ExtraItems)

theorem x64SubsetDb_wf : XedDb.Wf x64SubsetDb := checkDbWf_sound (by rfl)

theorem t_kernel_rfl_x64_subset_det {mode : XedMode} {bytes : ByteArray}
    {i₁ i₂ : XedDecodedInst}
    (h₁ : XedDb.Decodes x64SubsetDb mode bytes i₁)
    (h₂ : XedDb.Decodes x64SubsetDb mode bytes i₂) :
    i₁ = i₂ :=
  decodes_deterministic x64SubsetDb_wf h₁ h₂

theorem t_kernel_rfl_bswap32 :
    ∃ inst, XedDb.Decodes x64SubsetDb .long64 (mkBytes [0x0F, 0xC8]) inst ∧
      inst.iclass = "BSWAP" ∧ inst.len = 2 ∧
      inst.ops.map (·.reg?) = [some "EAX"] :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? x64SubsetDb .long64 (mkBytes [0x0F, 0xC8]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_bswap64 :
    ∃ inst, XedDb.Decodes x64SubsetDb .long64 (mkBytes [0x48, 0x0F, 0xC8]) inst ∧
      inst.iclass = "BSWAP" ∧ inst.len = 3 ∧
      inst.ops.map (·.reg?) = [some "RAX"] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? x64SubsetDb .long64 (mkBytes [0x48, 0x0F, 0xC8]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_bswap_r8 :
    ∃ inst, XedDb.Decodes x64SubsetDb .long64 (mkBytes [0x41, 0x0F, 0xC8]) inst ∧
      inst.iclass = "BSWAP" ∧ inst.len = 3 ∧
      inst.ops.map (·.reg?) = [some "R8D"] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? x64SubsetDb .long64 (mkBytes [0x41, 0x0F, 0xC8]) = some _),
    rfl, rfl, rfl⟩

theorem t_kernel_rfl_pause :
    ∃ inst, XedDb.Decodes x64SubsetDb .long64 (mkBytes [0xF3, 0x90]) inst ∧
      inst.iclass = "PAUSE" ∧ inst.len = 2 :=
  ⟨_, decodeOne?_sound (rfl : decodeOne? x64SubsetDb .long64 (mkBytes [0xF3, 0x90]) = some _),
    rfl, rfl⟩

theorem t_kernel_rfl_pi2fw_mem :
    ∃ inst, XedDb.Decodes x64SubsetDb .long64
        (mkBytes [0x0F, 0x0F, 0x44, 0x24, 0x08, 0x0C]) inst ∧
      inst.iclass = "PI2FW" ∧ inst.len = 6 :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? x64SubsetDb .long64
          (mkBytes [0x0F, 0x0F, 0x44, 0x24, 0x08, 0x0C]) = some _),
    rfl, rfl⟩

theorem t_kernel_rfl_pi2fd_mem :
    ∃ inst, XedDb.Decodes x64SubsetDb .long64
        (mkBytes [0x0F, 0x0F, 0x44, 0x24, 0x08, 0x0D]) inst ∧
      inst.iclass = "PI2FD" ∧ inst.len = 6 :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? x64SubsetDb .long64
          (mkBytes [0x0F, 0x0F, 0x44, 0x24, 0x08, 0x0D]) = some _),
    rfl, rfl⟩

-- ============================================================================
-- 8. Verbatim `XedSubsetText` Block Lowering & `XedCore` -> `XedDb.Decodes` Bridge
-- ============================================================================

private def subsetBridgeBlocks : List (String × String) :=
  [ ("ADD", LeanQbe.T.XedCore.xedJoinLines
      [ "{"
      , "ICLASS    : ADD"
      , "PATTERN   : 0x80 MOD[mm] MOD!=3 REG[0b000] RM[nnn] MODRM() SIMM8() nolock_prefix"
      , "OPERANDS  : MEM0:rw:b IMM0:r:b:i8"
      , "IFORM     : ADD_MEMb_IMMb_80r0"
      , "PATTERN   : 0x80 MOD[0b11] MOD=3 REG[0b000] RM[nnn] SIMM8()"
      , "OPERANDS  : REG0=GPR8_B():rw IMM0:r:b"
      , "IFORM     : ADD_GPR8_IMMb_80r0"
      , "}" ])
  , ("RET_NEAR", LeanQbe.T.XedCore.xedJoinLines
      [ "{"
      , "ICLASS    : RET_NEAR"
      , "PATTERN   : 0xC3 mode64 DF64() IMMUNE66_LOOP64()"
      , "OPERANDS  : REG0=XED_REG_STACKPOP:rw:SUPP REG1=rIP():w:SUPP"
      , "IFORM     : RET_NEAR_64"
      , "}" ]) ]

private def subsetBridgeDb : LoweredXedDb :=
  match lowerXedBlockStrings subsetBridgeBlocks with
  | .ok db => db
  | .error _ => lowerXedFormsDb []

theorem subsetBridgeDb_wf : XedDb.Wf subsetBridgeDb := checkDbWf_sound (by rfl)

theorem t_kernel_rfl_subset_bridge_add :
    ∃ inst, XedDb.Decodes subsetBridgeDb .long64 (mkBytes [0x80, 0xC1, 0x2A]) inst ∧
      inst.iclass = "ADD" ∧ inst.len = 3 ∧
      inst.ops.map (·.reg?) = [some "CL", none] ∧
      inst.ops.map (·.imm?) = [none, some 0x2A] :=
  ⟨_, decodeOne?_sound
        (rfl : decodeOne? subsetBridgeDb .long64 (mkBytes [0x80, 0xC1, 0x2A]) = some _),
    rfl, rfl, rfl, rfl⟩

theorem xed_d1_core_bridge_decodes {db : LoweredXedDb} {formId : Nat}
    {f : LeanQbe.T.XedCore.XedForm} {sp : XedSpace} {mp off₀ len : Nat}
    {env₁ env₂ : FieldEnv} {bytes : ByteArray}
    (hmem : lowerXedForm formId f ∈ db.decForms.toList)
    (hsup : xedFormBridgeSupported f = true)
    (hsp : evalSpinePrefix .long64 bytes = some (sp, mp, env₁, off₀))
    (hm : LeanQbe.T.XedCore.matchFormAt f sp mp env₁ bytes off₀ = some (env₂, len)) :
    ∃ inst : XedDecodedInst,
      XedDb.Decodes db .long64 bytes inst ∧ inst.len = len ∧ inst.iclass = f.iclass := by
  obtain ⟨inst, hd, hl, hi, _⟩ := xedDbDecodes_of_coreMatch_long64 hmem hsup hsp hm
  exact ⟨inst, hd, hl, hi⟩

#assert_std3 xed_d1_op_spec_roundtrip
#assert_std3 xed_d1_flags_spec_roundtrip
#assert_std3 checkFormsDisjoint_sound
#assert_std3 checkDbWf_sound
#assert_std3 xedDbDecodes_of_coreMatch_long64
#assert_std3 subsetBridgeDb_wf
#assert_std3 shard1Db_wf
#assert_std3 shard2Db_wf
#assert_std3 shard3Db_wf
#assert_std3 x64SubsetDb_wf
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``xed_d1_inst_items_roundtrip, ``xed_d1_wf_forms_ok, ``xed_d1_decodes_deterministic,
  ``xed_d1_decodes_append_tail, ``xed_d1_decodeOne_sound, ``xed_d1_decodeOne_complete,
  ``xed_d1_norm_lines_sound, ``xed_d1_norm_bytes_sound, ``t_kernel_rfl_shard1_wf,
  ``shard1Db_wf,
  ``t_kernel_rfl_nop, ``t_kernel_rfl_ret_near, ``t_kernel_rfl_mov_r64_r64,
  ``t_kernel_rfl_add_r64_r64, ``t_kernel_rfl_add_r64_simm8, ``t_kernel_rfl_mov_r64_imm64,
  ``t_kernel_rfl_mov_append_tail, ``t_kernel_rfl_shard2_wf, ``shard2Db_wf,
  ``t_kernel_rfl_imul_0f_af,
  ``t_kernel_rfl_movzx_0f_b6, ``t_kernel_rfl_lea_sib_disp8, ``t_kernel_rfl_mov_rip_rel32,
  ``t_kernel_rfl_jmp_rel8, ``t_kernel_rfl_call_rel32, ``t_kernel_rfl_jz_rel32,
  ``t_kernel_rfl_shard3_wf, ``shard3Db_wf,
  ``t_kernel_rfl_shlx_vex3, ``t_kernel_rfl_rorx_vex3,
  ``t_kernel_rfl_vzeroupper_vex2, ``t_kernel_rfl_norm_slice_cert,
  ``t_kernel_rfl_norm_slice_parse, ``x64SubsetDb_wf, ``t_kernel_rfl_x64_subset_det,
  ``t_kernel_rfl_bswap32, ``t_kernel_rfl_bswap64, ``t_kernel_rfl_bswap_r8,
  ``t_kernel_rfl_pause, ``t_kernel_rfl_pi2fw_mem, ``t_kernel_rfl_pi2fd_mem,
  ``subsetBridgeDb_wf, ``t_kernel_rfl_subset_bridge_add, ``xed_d1_core_bridge_decodes]

end LeanQbeTest.T.XedDbD1KernelTest
