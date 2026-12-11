/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Compile
public import LeanQbe.T.Rv32.Assemble
public import LeanQbe.T.Rv32.OracleRv32im

/-!
# RV32IM Kernel-Verified Image Certificate Kit (`LeanQbe.T.Rv32.ImageCertKit`)

Reusable helpers and `rv32_image_cert!` command macro discharging the full suite of `<= std3`
kernel-reduced compilation, assembly, stack-bound, full-word-store, `NoFenceI`, `allWordsNoDivRem`,
and label-closure certificates for concrete `TFlat` RV32IM modules (`CompiledBytes`,
`CtMemEqual32Bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32

/-- Check that a 32-bit RV32IM machine word is NOT a variable-latency RV32M `DIV`/`DIVU`/`REM`/
`REMU` instruction (`opcode = 0x33`, `funct7 = 0x01`, `funct3 ∈ {4, 5, 6, 7}`). -/
@[expose] public def wordNotDivRem (w : BitVec 32) : Bool :=
  !((w.extractLsb' 0 7 == 0x33#7) &&
    (w.extractLsb' 25 7 == 0x01#7) &&
    (w.extractLsb' 14 1 == 1#1))

/-- Structural loop checking `wordNotDivRem` on every 4-byte-aligned word `[0, 4*n)` of `img`. -/
@[expose] public def allWordsNoDivRemAux (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => wordNotDivRem (Kraken.RISCV.readU32LE img (4 * k)) && allWordsNoDivRemAux img k

/-- Kernel-decidable Zkt hygiene check: `img` is 4-byte aligned and contains zero `DIV`/`DIVU`/
`REM`/`REMU` instructions. -/
@[expose] public def allWordsNoDivRem (img : ByteArray) : Bool :=
  (img.size % 4 == 0) && allWordsNoDivRemAux img (img.size / 4)

public section

theorem nat_repr_0 : Nat.repr 0 = "0" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_zero.mpr rfl]; rfl

theorem nat_repr_1 : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_one.mpr rfl]; rfl

theorem nat_repr_2 : Nat.repr 2 = "2" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_two.mpr rfl]; rfl

theorem nat_repr_3 : Nat.repr 3 = "3" := by
  rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_three.mpr rfl]; rfl

theorem rv32_getD_eq_of_some {mod : List TFlatFn} {p : Kraken.RISCV.Program}
    (h : compileTFlatModule mod = some p) :
    (compileTFlatModule mod).getD [] = p := by
  rw [h]; rfl

/-- Lift `OracleRv32im.noFenceIBool img 0#32 = true` to any 4-byte-aligned `baseAddr`. -/
theorem NoFenceI_of_noFenceIBool_zero {img : ByteArray}
    (h0 : OracleRv32im.noFenceIBool img 0#32 = true)
    (baseAddr : BitVec 32) (halign : baseAddr.toNat % 4 = 0) :
    OracleRv32im.NoFenceI img baseAddr := by
  have h := (OracleRv32im.noFenceIBool_iff img 0#32).mp h0
  intro off hmod hle
  exact h off (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega) hle

syntax "rv32_image_cert!"
    ident ident ident
    ident ident ident ident ident ident ident ident ident ident
    str term:arg term:arg term:arg term:arg term:arg term:arg term:arg : command

end

public meta section

macro_rules
  | `(rv32_image_cert!
        $modId $progId $entriesId
        $checkModId $compileOkId $entryOffId $checkImgId $asmOkId
        $stackBoundId $allStoresId $noFenceIId $noFenceIPropId $usedLabelsId
        $fnName $asTys $rsTys $flatBody $bytes $entryOff $stackBound $entries) =>
    `(@[expose] public def $modId : List LeanQbe.T.TFlatFn :=
        [⟨$fnName, $asTys, $rsTys, $flatBody⟩]
      @[expose] public def $progId : Kraken.RISCV.Program :=
        (LeanQbe.T.Rv32.compileTFlatModule $modId).getD []
      @[expose] public def $entriesId : List (String × Nat) :=
        $entries
      public theorem $checkModId : LeanQbe.T.Rv32.checkTFlatModule $modId = true := rfl
      public theorem $compileOkId :
          LeanQbe.T.Rv32.compileTFlatModule $modId = some $progId := rfl
      public theorem $entryOffId :
          LeanQbe.T.Rv32.lookupOffset $entriesId $fnName = some $entryOff := rfl
      public theorem $checkImgId :
          LeanQbe.T.Rv32.checkRv32Image $progId $bytes $entriesId = true := by
        have hcm : LeanQbe.T.Rv32.compileTFlatModule $modId = some _ := rfl
        rw [show $progId = _ from LeanQbe.T.Rv32.rv32_getD_eq_of_some hcm]
        dsimp only [LeanQbe.T.Rv32.mkBlockLabel, List.length_singleton, Nat.zero_add]
        try rw [LeanQbe.T.Rv32.nat_repr_0]
        try rw [LeanQbe.T.Rv32.nat_repr_1]
        try rw [LeanQbe.T.Rv32.nat_repr_2]
        try rw [LeanQbe.T.Rv32.nat_repr_3]
        decide
      public theorem $asmOkId :
          LeanQbe.T.Rv32.assembleProg $progId = some ($bytes, $entriesId) :=
        LeanQbe.T.Rv32.assembleProg_of_checkRv32Image $checkImgId
      public theorem $stackBoundId :
          LeanQbe.T.Rv32.moduleStackBounds $modId = [($fnName, $stackBound)] := rfl
      public theorem $allStoresId : LeanQbe.T.Rv32.allStoresFullWord $bytes = true := rfl
      public theorem $noFenceIId :
          LeanQbe.T.Rv32.OracleRv32im.noFenceIBool $bytes 0#32 = true := rfl
      public theorem $noFenceIPropId (baseAddr : BitVec 32)
          (halign : baseAddr.toNat % 4 = 0) :
          LeanQbe.T.Rv32.OracleRv32im.NoFenceI $bytes baseAddr :=
        LeanQbe.T.Rv32.NoFenceI_of_noFenceIBool_zero $noFenceIId baseAddr halign
      public theorem $usedLabelsId :
          ($progId).usedLabels ⊆ Kraken.Program.labels $progId :=
        LeanQbe.T.Rv32.compileTFlatModule_usedLabels_subset $checkModId $compileOkId)

end

end LeanQbe.T.Rv32
