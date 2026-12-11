/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Rv32.Examples.SumArray32Spec
public import LeanQbe.T.Rv32.Compile
public import LeanQbe.T.Rv32.Assemble
public import LeanQbe.T.Rv32.OracleRv32im

/-!
# Kernel-Verified RV32IM Image Certificates (`addMul32`, `sumArray32`)

Connects the first-order `TFlat` benchmark modules (`addMul32Mod`, `sumArray32Mod`) to the
zero-dependency concrete machine-code literals in `CompiledBytesLiteral.lean` by pure kernel
reduction (`rfl` / `decide`, zero `native_decide`, zero `bv_decide`, strictly `<= std3`):

For each benchmark (`addMul32` and `sumArray32`), exports:
1. `*_checkMod` — `checkTFlatModule` RV32IM whitelist + `TFlat.wfCheck` + acyclicity certificate.
2. `*_compile_ok` — `compileTFlatModule` produces `*_Prog`.
3. `*_checkImage` & `*_assemble_ok` — `checkRv32Image` + `assembleProg` exact byte-for-byte image
   and label-offset table equivalence.
4. `*_stackBound` — `moduleStackBounds` static stack consumption certificate (`32` / `64` bytes).
5. `*_allStoresFullWord` — every 32-bit word in the image avoids `SB`/`SH` (Bao1x RDW safety).
6. `*_noFenceI` & `*_NoFenceI` — `OracleRv32im.noFenceIBool` / `NoFenceI` certificate for every
   4-byte-aligned load address `baseAddr`.
7. `*_usedLabels` — closed internal label references (`usedLabels ⊆ labels`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open LeanQbe.T.Rv32

@[expose] public section

/-! ## Benchmark Definitions (`addMul32`, `sumArray32`) -/

/-- Single-function `TFlatFn` module for `addMul32`. -/
def addMul32Mod : List TFlatFn :=
  [⟨"addMul32", [i32, i32, i32], [i32], addMul32Flat⟩]

/-- Compiled RV32IM `Kraken.RISCV.Program` for `addMul32`. -/
def addMul32Prog : Kraken.RISCV.Program :=
  (compileTFlatModule addMul32Mod).getD []

/-- Label-offset table produced by `assembleProg addMul32Prog`. -/
def addMul32Entries : List (String × Nat) :=
  [("addMul32", 0)]

/-- Single-function `TFlatFn` module for `sumArray32`. -/
def sumArray32Mod : List TFlatFn :=
  [⟨"sumArray32", [i32, i32], [i32], sumArray32Flat⟩]

/-- Compiled RV32IM `Kraken.RISCV.Program` for `sumArray32`. -/
def sumArray32Prog : Kraken.RISCV.Program :=
  (compileTFlatModule sumArray32Mod).getD []

/-- Label-offset table produced by `assembleProg sumArray32Prog`. -/
def sumArray32Entries : List (String × Nat) :=
  [("sumArray32", 0), ("sumArray32_L0", 52), ("sumArray32_L1", 92)]

end

public section

/-! ## Benchmark 1 Certificates: `addMul32` -/

theorem addMul32_checkMod : checkTFlatModule addMul32Mod = true := rfl

theorem addMul32_compile_ok : compileTFlatModule addMul32Mod = some addMul32Prog := rfl

theorem addMul32_entryOff : lookupOffset addMul32Entries "addMul32" = some addMul32EntryOff := rfl

theorem addMul32_checkImage :
    checkRv32Image addMul32Prog addMul32Bytes addMul32Entries = true := rfl

theorem addMul32_assemble_ok :
    assembleProg addMul32Prog = some (addMul32Bytes, addMul32Entries) :=
  assembleProg_of_checkRv32Image addMul32_checkImage

theorem addMul32_stackBound :
    moduleStackBounds addMul32Mod = [("addMul32", addMul32StackBound)] := rfl

theorem addMul32_allStoresFullWord : allStoresFullWord addMul32Bytes = true := rfl

theorem addMul32_noFenceI : OracleRv32im.noFenceIBool addMul32Bytes 0#32 = true := rfl

/-- `OracleRv32im.NoFenceI` holds for `addMul32Bytes` at every 4-byte-aligned `baseAddr`. -/
theorem addMul32_NoFenceI (baseAddr : BitVec 32) (halign : baseAddr.toNat % 4 = 0) :
    OracleRv32im.NoFenceI addMul32Bytes baseAddr := by
  have h0 := (OracleRv32im.noFenceIBool_iff addMul32Bytes 0#32).mp addMul32_noFenceI
  intro off hmod hle
  exact h0 off (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega) hle

theorem addMul32_usedLabels : addMul32Prog.usedLabels ⊆ Kraken.Program.labels addMul32Prog :=
  checkUsedLabels_sound rfl

/-! ## Benchmark 2 Certificates: `sumArray32` -/

theorem sumArray32_checkMod : checkTFlatModule sumArray32Mod = true := rfl

theorem sumArray32_compile_ok : compileTFlatModule sumArray32Mod = some sumArray32Prog := rfl

theorem sumArray32_entryOff :
    lookupOffset sumArray32Entries "sumArray32" = some sumArray32EntryOff := rfl

private theorem nat_repr_0 : Nat.repr 0 = "0" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_zero.mpr rfl]; rfl

private theorem nat_repr_1 : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_one.mpr rfl]; rfl

set_option maxRecDepth 2048 in
private theorem sumArray32Prog_checks :
    checkRv32Image sumArray32Prog sumArray32Bytes sumArray32Entries = true ∧
    checkUsedLabels sumArray32Prog = true := by
  have hprog : ∃ p, compileTFlatModule sumArray32Mod = some p ∧
      checkRv32Image p sumArray32Bytes sumArray32Entries = true ∧
      checkUsedLabels p = true := by
    have hcm : compileTFlatModule sumArray32Mod = some _ := rfl
    refine ⟨_, hcm, ?_, ?_⟩
    · simp only [mkBlockLabel, List.length_singleton, Nat.zero_add, nat_repr_0, nat_repr_1]
      decide
    · simp only [mkBlockLabel, List.length_singleton, Nat.zero_add, nat_repr_0, nat_repr_1]
      rfl
  obtain ⟨p, hp, hchk, hused⟩ := hprog
  have hpeq : sumArray32Prog = p := by
    dsimp only [sumArray32Prog]
    rw [hp]
    rfl
  rw [hpeq]
  exact ⟨hchk, hused⟩

theorem sumArray32_checkImage :
    checkRv32Image sumArray32Prog sumArray32Bytes sumArray32Entries = true :=
  sumArray32Prog_checks.1

theorem sumArray32_assemble_ok :
    assembleProg sumArray32Prog = some (sumArray32Bytes, sumArray32Entries) :=
  assembleProg_of_checkRv32Image sumArray32_checkImage

theorem sumArray32_stackBound :
    moduleStackBounds sumArray32Mod = [("sumArray32", sumArray32StackBound)] := rfl

set_option maxRecDepth 2048 in
theorem sumArray32_allStoresFullWord : allStoresFullWord sumArray32Bytes = true := rfl

set_option maxRecDepth 2048 in
theorem sumArray32_noFenceI : OracleRv32im.noFenceIBool sumArray32Bytes 0#32 = true := rfl

/-- `OracleRv32im.NoFenceI` holds for `sumArray32Bytes` at every 4-byte-aligned `baseAddr`. -/
theorem sumArray32_NoFenceI (baseAddr : BitVec 32) (halign : baseAddr.toNat % 4 = 0) :
    OracleRv32im.NoFenceI sumArray32Bytes baseAddr := by
  have h0 := (OracleRv32im.noFenceIBool_iff sumArray32Bytes 0#32).mp sumArray32_noFenceI
  intro off hmod hle
  exact h0 off (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega) hle

theorem sumArray32_usedLabels :
    sumArray32Prog.usedLabels ⊆ Kraken.Program.labels sumArray32Prog :=
  checkUsedLabels_sound sumArray32Prog_checks.2

end

/-! ## Strict Axiom Hygiene Checks (`<= std3`, zero `native_decide`, zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_checkMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_checkMod

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_assemble_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_assemble_ok

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_stackBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_stackBound

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_allStoresFullWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_allStoresFullWord

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_noFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_noFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_NoFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_NoFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_usedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_usedLabels

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_checkMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_checkMod

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_assemble_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_assemble_ok

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_stackBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_stackBound

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_allStoresFullWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_allStoresFullWord

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_noFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_noFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_NoFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_NoFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_usedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_usedLabels

end LeanQbe.T.Rv32.Examples
