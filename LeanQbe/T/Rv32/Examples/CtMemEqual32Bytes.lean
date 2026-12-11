/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Rv32.Examples.CtMemEqual32Spec
public import LeanQbe.T.Rv32.Compile
public import LeanQbe.T.Rv32.Assemble
public import LeanQbe.T.Rv32.OracleRv32im

/-!
# Kernel-Verified RV32IM Image Certificates (`ctMemEqual32`)

Connects the first-order `TFlat` constant-time module `ctMemEqual32Mod` to the zero-dependency
concrete machine-code literal `ctMemEqual32Bytes` in `CtMemEqual32BytesLiteral.lean` by pure
kernel reduction (`rfl` / `decide`, zero `native_decide`, zero `bv_decide`, strictly `<= std3`):

1. `ctMemEqual32_checkMod` — `checkTFlatModule` RV32IM whitelist + `TFlat.wfCheck` + acyclicity.
2. `ctMemEqual32_compile_ok` — `compileTFlatModule` produces `ctMemEqual32Prog`.
3. `ctMemEqual32_checkImage` & `ctMemEqual32_assemble_ok` — exact byte-for-byte image and
   label-offset table equivalence.
4. `ctMemEqual32_stackBound_eq` — `moduleStackBounds` static stack consumption (`96` bytes).
5. `ctMemEqual32_allStoresFullWord` — every 32-bit word avoids `SB`/`SH` (Bao1x RDW safety).
6. `ctMemEqual32_noFenceI` & `ctMemEqual32_NoFenceI` — `OracleRv32im.noFenceIBool` / `NoFenceI`
   for every 4-byte-aligned load address `baseAddr`.
7. `ctMemEqual32_noDivRem` — every 32-bit word avoids variable-latency RV32M `DIV`/`DIVU`/`REM`/
   `REMU` (Zkt timing-independence hygiene).
8. `ctMemEqual32_usedLabels` — closed internal label references (`usedLabels ⊆ labels`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open LeanQbe.T.Rv32

@[expose] public section

/-! ## Module, Program, Label Table, and Zkt `DIV`/`REM` Checker -/

/-- Single-function `TFlatFn` module for `ctMemEqual32`. -/
def ctMemEqual32Mod : List TFlatFn :=
  [⟨"ctMemEqual32", [i64, i64, i32], [i32], ctMemEqual32Flat⟩]

/-- Compiled RV32IM `Kraken.RISCV.Program` for `ctMemEqual32`. -/
def ctMemEqual32Prog : Kraken.RISCV.Program :=
  (compileTFlatModule ctMemEqual32Mod).getD []

/-- Label-offset table produced by `assembleProg ctMemEqual32Prog`. -/
def ctMemEqual32Entries : List (String × Nat) :=
  [("ctMemEqual32", 0), ("ctMemEqual32_L0", 72), ("ctMemEqual32_L1", 164)]

/-- Check that a 32-bit RV32IM machine word is NOT a variable-latency RV32M `DIV`/`DIVU`/`REM`/
`REMU` instruction (`opcode = 0x33`, `funct7 = 0x01`, `funct3 ∈ {4, 5, 6, 7}`). -/
def wordNotDivRem (w : BitVec 32) : Bool :=
  !((w.extractLsb' 0 7 == 0x33#7) &&
    (w.extractLsb' 25 7 == 0x01#7) &&
    (w.extractLsb' 14 1 == 1#1))

/-- Structural loop checking `wordNotDivRem` on every 4-byte-aligned word `[0, 4*n)` of `img`. -/
def allWordsNoDivRemAux (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => wordNotDivRem (Kraken.RISCV.readU32LE img (4 * k)) && allWordsNoDivRemAux img k

/-- Kernel-decidable Zkt hygiene check: `img` is 4-byte aligned and contains zero `DIV`/`DIVU`/
`REM`/`REMU` instructions. -/
def allWordsNoDivRem (img : ByteArray) : Bool :=
  (img.size % 4 == 0) && allWordsNoDivRemAux img (img.size / 4)

end

public section

/-! ## Kernel-Verified Compilation, Assembly, and Hygiene Certificates -/

theorem ctMemEqual32_checkMod : checkTFlatModule ctMemEqual32Mod = true := rfl

theorem ctMemEqual32_compile_ok :
    compileTFlatModule ctMemEqual32Mod = some ctMemEqual32Prog := rfl

theorem ctMemEqual32_entryOff :
    lookupOffset ctMemEqual32Entries "ctMemEqual32" = some ctMemEqual32EntryOff := rfl

private theorem nat_repr_0_ct : Nat.repr 0 = "0" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_zero.mpr rfl]; rfl

private theorem nat_repr_1_ct : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_one.mpr rfl]; rfl

set_option maxRecDepth 4096 in
private theorem ctMemEqual32Prog_checks :
    checkRv32Image ctMemEqual32Prog ctMemEqual32Bytes ctMemEqual32Entries = true ∧
    checkUsedLabels ctMemEqual32Prog = true := by
  have hprog : ∃ p, compileTFlatModule ctMemEqual32Mod = some p ∧
      checkRv32Image p ctMemEqual32Bytes ctMemEqual32Entries = true ∧
      checkUsedLabels p = true := by
    have hcm : compileTFlatModule ctMemEqual32Mod = some _ := rfl
    refine ⟨_, hcm, ?_, ?_⟩
    · simp only [mkBlockLabel, List.length_singleton, Nat.zero_add,
        nat_repr_0_ct, nat_repr_1_ct]
      decide
    · simp only [mkBlockLabel, List.length_singleton, Nat.zero_add,
        nat_repr_0_ct, nat_repr_1_ct]
      rfl
  obtain ⟨p, hp, hchk, hused⟩ := hprog
  have hpeq : ctMemEqual32Prog = p := by
    dsimp only [ctMemEqual32Prog]
    rw [hp]
    rfl
  rw [hpeq]
  exact ⟨hchk, hused⟩

theorem ctMemEqual32_checkImage :
    checkRv32Image ctMemEqual32Prog ctMemEqual32Bytes ctMemEqual32Entries = true :=
  ctMemEqual32Prog_checks.1

theorem ctMemEqual32_assemble_ok :
    assembleProg ctMemEqual32Prog = some (ctMemEqual32Bytes, ctMemEqual32Entries) :=
  assembleProg_of_checkRv32Image ctMemEqual32_checkImage

theorem ctMemEqual32_stackBound_eq :
    moduleStackBounds ctMemEqual32Mod = [("ctMemEqual32", ctMemEqual32StackBound)] := rfl

set_option maxRecDepth 4096 in
theorem ctMemEqual32_allStoresFullWord : allStoresFullWord ctMemEqual32Bytes = true := rfl

set_option maxRecDepth 4096 in
theorem ctMemEqual32_noFenceI : OracleRv32im.noFenceIBool ctMemEqual32Bytes 0#32 = true := rfl

/-- `OracleRv32im.NoFenceI` holds for `ctMemEqual32Bytes` at every 4-byte-aligned `baseAddr`. -/
theorem ctMemEqual32_NoFenceI (baseAddr : BitVec 32) (halign : baseAddr.toNat % 4 = 0) :
    OracleRv32im.NoFenceI ctMemEqual32Bytes baseAddr := by
  have h0 := (OracleRv32im.noFenceIBool_iff ctMemEqual32Bytes 0#32).mp ctMemEqual32_noFenceI
  intro off hmod hle
  exact h0 off (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega) hle

set_option maxRecDepth 4096 in
theorem ctMemEqual32_noDivRem : allWordsNoDivRem ctMemEqual32Bytes = true := rfl

theorem ctMemEqual32_usedLabels :
    ctMemEqual32Prog.usedLabels ⊆ Kraken.Program.labels ctMemEqual32Prog :=
  checkUsedLabels_sound ctMemEqual32Prog_checks.2

end

/-! ## Strict Axiom Hygiene Checks (`<= std3`, zero `native_decide`, zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_checkMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_checkMod

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_assemble_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_assemble_ok

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_stackBound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_stackBound_eq

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_allStoresFullWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_allStoresFullWord

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_noFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_noFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_NoFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_NoFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_noDivRem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_noDivRem

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_usedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_usedLabels

end LeanQbe.T.Rv32.Examples
