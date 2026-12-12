/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeEval
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge32
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge16

/-!
# M1: Complete `qPicoRv32` Decoder ↔ `BioIsa.bioDecode` Equivalence Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.PicoDecodeBridge`)

Unifies the 32-bit (`PicoDecodeBridge32`) and 16-bit RV32C (`PicoDecodeBridge16`) decode
equivalence proofs into full-domain (`∀ m : BitVec 32`) theorems establishing:
1. Exact legality / illegal-instruction agreement (`picoDecode_legality_iff`,
   `picoDecode_isSome_eq_picoIsLegal`).
2. Exact register-file port and instruction-size agreement (`decoded_rs1`, `decoded_rs2`,
   `ren1`, `ren2`, `rd`, `compressed_instr`, `instr_trap` ↔ `BioIsa.Decode.DecodedBioInstr`).
3. Factored 12-class flag and immediate specification (`picoDecode_op_spec`).
4. Exact word-level correspondence between S3's `PicoFastMul.mulKindSpec` and
   `Kraken.RISCV`'s `a * b`, `rvMulh`, `rvMulhsu`, `rvMulhu`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

public section

/-! ## 1. Unified Full-Domain Decode Equivalence Theorems (`<= std3`) -/

/-- Master full-domain decode equivalence for all 32-bit and 16-bit compressed encodings. -/
theorem picoDecode_exact (m : BitVec 32) : PicoDecodeExact m := by
  by_cases h32 : m.extractLsb' 0 2 = 3#2
  · exact picoDecode32_exact m h32
  · exact picoDecode16_exact m h32

/-- Exact illegal-instruction detection equivalence (`CATCH_ILLINSN = 1`, `WITH_PCPI = 1`):
`bioDecode` returns `none` if and only if `qPicoRv32`'s base decoder asserts `instr_trap = 1`
AND `picorv32_pcpi_fast_mul` rejects the expanded instruction (`decodeMulKind = none`). -/
theorem picoDecode_legality_iff (m : BitVec 32) :
    bioDecode (m.extractLsb' 0 16) m = none ↔
      (instrTrapEval (picoDecodeAll m) = 1#1 ∧ decodeMulKind (picoExpandRvc m) = none) := by
  have hex := picoDecode_exact m
  unfold PicoDecodeExact at hex
  cases hd : bioDecode (m.extractLsb' 0 16) m with
  | none =>
    rw [hd] at hex
    exact ⟨fun _ => hex, fun _ => rfl⟩
  | some d =>
    rw [hd] at hex
    rcases hex with ⟨_, hspec⟩
    constructor
    · intro h; cases h
    · intro ⟨htr, hmul⟩
      cases hspec with
      | mul k _ _ _ _ _ _ _ _ _ _ _ hmk =>
        rw [hmul] at hmk; cases hmk
      | lui _ _ _ _ _ htr0 _ _ _ _ _ _
      | auipc _ _ _ _ _ htr0 _ _ _ _ _ _ _ _
      | jalr _ _ _ _ _ _ _ htr0 _ _ _ _ _ _ _ _ _
      | branch _ _ _ _ _ _ _ _ htr0 _ _ _ _ _ _ _ _ _
      | load _ _ _ _ _ _ _ _ htr0 _ _ _ _ _
      | store _ _ _ _ _ _ _ _ htr0 _ _ _ _ _ _ _ _
      | aluImm _ _ _ _ _ _ _ _ htr0 _ _ _ _ _ _ _ _
      | shiftImm _ _ _ _ _ _ _ _ htr0 _ _ _ _ _ _ _ _
      | aluReg _ _ _ _ _ _ _ _ htr0 _ _ _ _ _ _ _ _ _
      | fence _ _ _ htr0 _ _ _ _ _ _ _ _ _ =>
        rw [htr0] at htr; cases htr
      | jal _ _ _ _ _ hjal =>
        have htr0 : instrTrapEval (picoDecodeAll m) = 0#1 := by
          simp [instrTrapEval, hjal]
        rw [htr0] at htr; cases htr

/-- Boolean form of decode legality agreement: `(bioDecode ...).isSome = picoIsLegal m`. -/
theorem picoDecode_isSome_eq_picoIsLegal (m : BitVec 32) :
    (bioDecode (m.extractLsb' 0 16) m).isSome = picoIsLegal m := by
  have hiff := picoDecode_legality_iff m
  unfold picoIsLegal
  cases hd : bioDecode (m.extractLsb' 0 16) m with
  | none =>
    obtain ⟨htr, hmul⟩ := hiff.mp hd
    simp [htr, hmul]
  | some d =>
    have hnot :
      ¬(instrTrapEval (picoDecodeAll m) = 1#1 ∧ decodeMulKind (picoExpandRvc m) = none) := by
      intro h; have := hiff.mpr h; rw [hd] at this; cases this
    cases htr : instrTrapEval (picoDecodeAll m) == 0#1
    · have htr1 : instrTrapEval (picoDecodeAll m) = 1#1 := by
        generalize instrTrapEval (picoDecodeAll m) = b at htr ⊢
        revert b htr; decide
      cases hmk : decodeMulKind (picoExpandRvc m) with
      | none => exact absurd ⟨htr1, hmk⟩ hnot
      | some _ => simp
    · simp

/-- Exact register-file port and size agreement for every legal BIO instruction. -/
theorem picoDecode_ports_eq (m : BitVec 32) {d : DecodedBioInstr}
    (h : bioDecode (m.extractLsb' 0 16) m = some d) :
    PicoPortsMatch (picoDecodeAll m) d := by
  have hex := picoDecode_exact m
  unfold PicoDecodeExact at hex
  rw [h] at hex
  exact hex.1

/-- Factored 12-class flag and immediate specification for every legal BIO instruction. -/
theorem picoDecode_op_spec (m : BitVec 32) {d : DecodedBioInstr}
    (h : bioDecode (m.extractLsb' 0 16) m = some d) :
    PicoOpSpec (picoDecodeAll m) (picoExpandRvc m) d.instr.op := by
  have hex := picoDecode_exact m
  unfold PicoDecodeExact at hex
  rw [h] at hex
  exact hex.2

/-- A legal BIO instruction triggers `instr_trap = 1` (routing to `pcpi_mul`) iff it is one of
the four `Zmmul` instructions (`MUL`, `MULH`, `MULHSU`, `MULHU`). -/
theorem picoDecode_mul_iff (m : BitVec 32) {d : DecodedBioInstr}
    (h : bioDecode (m.extractLsb' 0 16) m = some d) :
    instrTrapEval (picoDecodeAll m) = 1#1 ↔ isMulOp d.instr.op = true := by
  have hp := picoDecode_ports_eq m h
  rw [hp.2.2.2.2.2.2.2]
  cases isMulOp d.instr.op <;> decide

/-! ## 2. S3 `PicoFastMul.mulKindSpec` ↔ `Kraken.RISCV` Arithmetic Bridge -/

/-- Exact word-level equivalence between S3's `PicoFastMul.mulKindSpec` and `Kraken.RISCV`'s
multiply operations (`*`, `rvMulh`, `rvMulhsu`, `rvMulhu`). -/
theorem picoFastMul_mulKindSpec_eq_kraken (k : MulKind) (a b : BitVec 32) :
    mulKindSpec k a b =
      match k with
      | .mul    => a * b
      | .mulh   => rvMulh a b
      | .mulhsu => rvMulhsu a b
      | .mulhu  => rvMulhu a b := by
  cases k with
  | mul    => exact mulKindSpec_mul_eq_bitvec a b
  | mulh   => rfl
  | mulhsu => rfl
  | mulhu  => rfl

/-! ## 3. Non-Vacuity Witnesses (`<= std3`) -/

/-- Concrete witnesses confirming `bioDecode`, `picoIsLegal`, and `decodeMulKind` agree on
representative 32-bit ALU, compressed `C.ADDI`/`C.SLLI`, `MUL`, `FENCE`, and illegal `C.EBREAK`. -/
theorem picoDecode_nonvacuous_witnesses :
    picoIsLegal 0x00150513#32 = true ∧
    (bioDecode ((0x00150513#32).extractLsb' 0 16) 0x00150513#32).isSome = true ∧
    picoIsLegal 0x00000505#32 = true ∧
    picoIsLegal 0x022081b3#32 = true ∧
    decodeMulKind (picoExpandRvc 0x022081b3#32) = some .mul ∧
    picoIsLegal 0x0ff0000f#32 = true ∧
    picoIsLegal 0x00009002#32 = false ∧
    bioDecode ((0x00009002#32).extractLsb' 0 16) 0x00009002#32 = none := by
  decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
