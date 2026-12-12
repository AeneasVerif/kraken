/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio-Harvard` Pure Architectural ISA Specification
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
architectural specification for **`TV0Bio-Harvard`** covering the COMPLETE instruction set:
1. **`RV32EC`** (base 32-bit integer ISA over `x0..x15` + 16-bit compressed `RV32C`)
2. **Full `RV32M` (ALL 8 ops):** `MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`, `REMU`
   with exact RISC-V non-trapping division semantics (`x / 0 = -1`, `INT_MIN / -1 = INT_MIN`)
3. **Full `Zbb 1.0` (ALL 18 RV32 ops):**
   - Logical-negate: `ANDN`, `ORN`, `XNOR`
   - Bit counts: `CLZ`, `CTZ`, `CPOP`
   - Integer min/max: `MIN`, `MINU`, `MAX`, `MAXU`
   - Sign/zero extend: `SEXT.B`, `SEXT.H`, `ZEXT.H`
   - Rotate: `ROL`, `ROR`, `RORI`
   - Byte ops: `ORC.B`, `REV8`
4. **`Zifencei`:** `FENCE` and **`FENCE.I`** (semantic architectural no-op that invalidates the
   hardware I-Cache cleanly)
5. **`BIO-Light` (`x20..x25`):** single-cycle GPIO + deterministic `qwait`

Every arithmetic and `Zbb` helper is proved bit-for-bit equal to the canonical **`Kraken.RISCV`**
definition (`rvMulh`, `rvMulhsu`, `rvMulhu`, `rvDiv`, `rvDivu`, `rvRem`, `rvRemu`, `rvClz`,
`rvCtz`, `rvCpop`, `rvOrcB`, `rvRev8`), giving a clean zero-gap bridge to `Kraken.RISCV.byteStep1
.rv32imczbb`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3

@[expose] public section

/-! ## 1. Additional `Zbb 1.0` Operations (Completing All 18 RV32 `Zbb` Ops) -/

/-- `Zbb` `CPOP`: population count of 32-bit word (`0..32`). -/
def cpop32 (x : BitVec 32) : BitVec 32 :=
  Kraken.RISCV.rvCpop x

/-- `Zbb` `ZEXT.H`: zero-extend low 16 bits of `x` to 32 bits. -/
def zextH32 (x : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 16).zeroExtend 32

/-- `Zbb` `MIN`: signed minimum of `a` and `b`. -/
def min32 (a b : BitVec 32) : BitVec 32 :=
  if a.slt b then a else b

/-- `Zbb` `MINU`: unsigned minimum of `a` and `b`. -/
def minu32 (a b : BitVec 32) : BitVec 32 :=
  if a.ult b then a else b

/-- `Zbb` `MAX`: signed maximum of `a` and `b`. -/
def max32 (a b : BitVec 32) : BitVec 32 :=
  if a.slt b then b else a

/-- `Zbb` `MAXU`: unsigned maximum of `a` and `b`. -/
def maxu32 (a b : BitVec 32) : BitVec 32 :=
  if a.ult b then b else a

/-- `Zbb` `ORC.B`: byte-wise OR-combine (`0xFF` if byte != 0, else `0x00`). -/
noncomputable def orcB32 (x : BitVec 32) : BitVec 32 :=
  let b0 : BitVec 8 := if x.extractLsb' 0 8  != 0#8 then 0xFF#8 else 0x00#8
  let b1 : BitVec 8 := if x.extractLsb' 8 8  != 0#8 then 0xFF#8 else 0x00#8
  let b2 : BitVec 8 := if x.extractLsb' 16 8 != 0#8 then 0xFF#8 else 0x00#8
  let b3 : BitVec 8 := if x.extractLsb' 24 8 != 0#8 then 0xFF#8 else 0x00#8
  b3 ++ b2 ++ b1 ++ b0

/-! ## 1b. Ratified `Zba`, `Zbs`, `Zbkb`, `Zbkc`, & `Zicond` Operations -/

/-- `Zba` `SH1ADD`: `(a <<< 1) + b`. -/
def sh1add32 (a b : BitVec 32) : BitVec 32 := (a <<< 1) + b
/-- `Zba` `SH2ADD`: `(a <<< 2) + b`. -/
def sh2add32 (a b : BitVec 32) : BitVec 32 := (a <<< 2) + b
/-- `Zba` `SH3ADD`: `(a <<< 3) + b`. -/
def sh3add32 (a b : BitVec 32) : BitVec 32 := (a <<< 3) + b

/-- `Zbs` `BSET`/`BSETI`: set bit `b[4:0]` of `a`. -/
def bset32 (a b : BitVec 32) : BitVec 32 := a ||| (1#32 <<< (b &&& 31#32).toNat)
/-- `Zbs` `BCLR`/`BCLRI`: clear bit `b[4:0]` of `a`. -/
def bclr32 (a b : BitVec 32) : BitVec 32 := a &&& ~~~(1#32 <<< (b &&& 31#32).toNat)
/-- `Zbs` `BINV`/`BINVI`: invert bit `b[4:0]` of `a`. -/
def binv32 (a b : BitVec 32) : BitVec 32 := a ^^^ (1#32 <<< (b &&& 31#32).toNat)
/-- `Zbs` `BEXT`/`BEXTI`: extract bit `b[4:0]` of `a` as `0` or `1`. -/
def bext32 (a b : BitVec 32) : BitVec 32 := (a >>> (b &&& 31#32).toNat) &&& 1#32

/-- `Zbkb` `BREV8`: bit-reverse each of the 4 bytes in `x`. -/
def brev8_32 (x : BitVec 32) : BitVec 32 :=
  let r3 := Kraken.RISCV.rvBrevByte (x.extractLsb' 24 8)
  let r2 := Kraken.RISCV.rvBrevByte (x.extractLsb' 16 8)
  let r1 := Kraken.RISCV.rvBrevByte (x.extractLsb' 8 8)
  let r0 := Kraken.RISCV.rvBrevByte (x.extractLsb' 0 8)
  r3 ++ r2 ++ r1 ++ r0

/-- `Zbkb` `ZIP`: bit-interleave low/high 16 bits. -/
def zip32 (x : BitVec 32) : BitVec 32 := Kraken.RISCV.rvZip32 x
/-- `Zbkb` `UNZIP`: bit-deinterleave even/odd bits. -/
def unzip32 (x : BitVec 32) : BitVec 32 := Kraken.RISCV.rvUnzip32 x
/-- `Zbkb` `PACK`: `b[15:0] ++ a[15:0]`. -/
def pack32 (a b : BitVec 32) : BitVec 32 := b.extractLsb' 0 16 ++ a.extractLsb' 0 16
/-- `Zbkb` `PACKH`: `0#16 ++ b[7:0] ++ a[7:0]`. -/
def packh32 (a b : BitVec 32) : BitVec 32 := 0#16 ++ (b.extractLsb' 0 8 ++ a.extractLsb' 0 8)

/-- `Zicond` `CZERO.EQZ`: `0` if `b == 0`, else `a`. -/
def czeroEqz32 (a b : BitVec 32) : BitVec 32 := if b == 0#32 then 0#32 else a
/-- `Zicond` `CZERO.NEZ`: `0` if `b != 0`, else `a`. -/
def czeroNez32 (a b : BitVec 32) : BitVec 32 := if b != 0#32 then 0#32 else a

/-- Complete 8-op `RV32M` arithmetic evaluator indexed by 3-bit `funct3` (`0..7`). -/
def rvMulDivEval (f3 : BitVec 3) (a b : BitVec 32) : BitVec 32 :=
  if f3 == 0#3 then a * b
  else if f3 == 1#3 then Kraken.RISCV.rvMulh a b
  else if f3 == 2#3 then Kraken.RISCV.rvMulhsu a b
  else if f3 == 3#3 then Kraken.RISCV.rvMulhu a b
  else if f3 == 4#3 then Kraken.RISCV.rvDiv a b
  else if f3 == 5#3 then Kraken.RISCV.rvDivu a b
  else if f3 == 6#3 then Kraken.RISCV.rvRem a b
  else Kraken.RISCV.rvRemu a b

/-- Extended 10-op `RV32M + Zbkc` evaluator (`isClmul = true`: `f3[1]=0 → CLMUL`,
`f3[1]=1 → CLMULH`). -/
def rvMulDivClmulEval (isClmul : Bool) (f3 : BitVec 3) (a b : BitVec 32) : BitVec 32 :=
  if isClmul then
    if f3.getLsbD 1 then Kraken.RISCV.rvClmulh a b else Kraken.RISCV.rvClmul a b
  else
    rvMulDivEval f3 a b

/-! ## 2. Exact Bit-Level Equivalence to `Kraken.RISCV` Helpers (`<= std3`) -/

private theorem clz32Nat_go_eq (x : BitVec 32) :
    ∀ k : Nat, k ≤ 32 → clz32Nat.go x k = (32 - k) + rvClzAux x k
  | 0, _ => by simp [clz32Nat.go, rvClzAux]
  | k + 1, hk => by
    unfold clz32Nat.go rvClzAux
    cases hb : x.getLsbD k with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clz32Nat_go_eq x k (by omega)]
      omega

theorem clz32_eq_kraken (x : BitVec 32) : clz32 x = Kraken.RISCV.rvClz x := by
  unfold clz32 clz32Nat Kraken.RISCV.rvClz
  rw [clz32Nat_go_eq x 32 (Nat.le_refl 32)]
  simp

private theorem ctz32Nat_go_eq (x : BitVec 32) :
    ∀ k : Nat, k ≤ 32 → ctz32Nat.go x k = (32 - k) + rvCtzAux x (32 - k) k
  | 0, _ => by simp [ctz32Nat.go, rvCtzAux]
  | k + 1, hk => by
    unfold ctz32Nat.go rvCtzAux
    have hidx : 31 - k = 32 - (k + 1) := by omega
    rw [hidx]
    cases hb : x.getLsbD (32 - (k + 1)) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnext : 32 - (k + 1) + 1 = 32 - k := by omega
      rw [hnext, ctz32Nat_go_eq x k (by omega)]
      omega

theorem ctz32_eq_kraken (x : BitVec 32) : ctz32 x = Kraken.RISCV.rvCtz x := by
  unfold ctz32 ctz32Nat Kraken.RISCV.rvCtz
  rw [ctz32Nat_go_eq x 32 (Nat.le_refl 32)]
  simp

private theorem getLsbD_append4 (b3 b2 b1 b0 : BitVec 8) (i : Nat) :
    (b3 ++ b2 ++ b1 ++ b0).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else b3.getLsbD (i - 24) := by
  have h1 : ∀ {m n : Nat} (u : BitVec m) (v : BitVec n) (k : Nat),
      (u ++ v).getLsbD k = if k < n then v.getLsbD k else u.getLsbD (k - n) :=
    fun u v k => BitVec.getLsbD_append
  rw [h1, h1, h1]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
  · by_cases h16 : i < 16
    · have h16' : i - 8 < 8 := by omega
      simp only [h8, h16, h16', ↓reduceIte]
    · by_cases h24 : i < 24
      · have h16' : ¬(i - 8 < 8) := by omega
        have hsub : i - 8 - 8 = i - 16 := by omega
        have h24' : i - 16 < 8 := by omega
        simp only [h8, h16, h24, h16', hsub, h24', ↓reduceIte]
      · have h16' : ¬(i - 8 < 8) := by omega
        have h24' : ¬(i - 8 - 8 < 8) := by omega
        have hsub : i - 8 - 8 - 8 = i - 24 := by omega
        simp only [h8, h16, h24, h16', h24', hsub, ↓reduceIte]

theorem rev8_32_eq_kraken (x : BitVec 32) : rev8_32 x = Kraken.RISCV.rvRev8 x := by
  unfold rev8_32 Kraken.RISCV.rvRev8
  have hAux : Kraken.RISCV.rvRev8Aux x (32 / 8) (32 / 8) =
      ((x.extractLsb' 0 8).zeroExtend 32 <<< 24) |||
      (((x.extractLsb' 8 8).zeroExtend 32 <<< 16) |||
      (((x.extractLsb' 16 8).zeroExtend 32 <<< 8) |||
      (((x.extractLsb' 24 8).zeroExtend 32 <<< 0) ||| 0#32))) := rfl
  rw [hAux]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_append4]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    Bool.or_false]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i < 32 by omega,
        show i - 8 < 8 by omega, show i - 8 < 32 by omega, show 16 + (i - 8) = 8 + i by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i < 32 by omega, show i - 16 < 8 by omega,
          show i - 16 < 32 by omega, show ¬(i - 8 < 8) by omega, show 8 + (i - 16) = i - 8 by omega]
      · simp [h8, h16, h24, show i < 32 by omega, show i - 24 < 8 by omega,
          show i - 24 < 32 by omega, show ¬(i - 16 < 8) by omega, show ¬(i - 8 < 8) by omega]

theorem orcB32_eq_kraken (x : BitVec 32) : orcB32 x = Kraken.RISCV.rvOrcB x := by
  unfold orcB32 Kraken.RISCV.rvOrcB
  have hAux : Kraken.RISCV.rvOrcBAux x (32 / 8) =
      (if (x.extractLsb' 24 8 != 0#8) = true then (0xFF#8).zeroExtend 32 <<< 24 else 0#32) |||
      ((if (x.extractLsb' 16 8 != 0#8) = true then (0xFF#8).zeroExtend 32 <<< 16 else 0#32) |||
      ((if (x.extractLsb' 8 8 != 0#8) = true then (0xFF#8).zeroExtend 32 <<< 8 else 0#32) |||
      ((if (x.extractLsb' 0 8 != 0#8) = true then (0xFF#8).zeroExtend 32 <<< 0 else 0#32) |||
       0#32))) := rfl
  rw [hAux]
  generalize (x.extractLsb' 0 8 != 0#8) = b0
  generalize (x.extractLsb' 8 8 != 0#8) = b1
  generalize (x.extractLsb' 16 8 != 0#8) = b2
  generalize (x.extractLsb' 24 8 != 0#8) = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem sextB32_eq_kraken (x : BitVec 32) :
    sextB32 x = (x.setWidth 8).signExtend 32 := by
  unfold sextB32
  congr 1

theorem sextH32_eq_kraken (x : BitVec 32) :
    sextH32 x = (x.setWidth 16).signExtend 32 := by
  unfold sextH32
  congr 1

theorem zextH32_eq_kraken (x : BitVec 32) :
    zextH32 x = (x.setWidth 16).zeroExtend 32 := by
  unfold zextH32
  congr 1

theorem rol32_eq_kraken (a b : BitVec 32) :
    rol32 a b = a.rotateLeft (b.toNat % 32) := by
  unfold rol32
  have h : (b &&& 31#32).toNat = b.toNat % 32 := by
    have h1 : (31#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 5 - 1) := rfl
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  rw [h]

theorem ror32_eq_kraken (a b : BitVec 32) :
    ror32 a b = a.rotateRight (b.toNat % 32) := by
  unfold ror32
  have h : (b &&& 31#32).toNat = b.toNat % 32 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  rw [h]

private theorem bv32_and31_toNat_eq_mod32 (b : BitVec 32) :
    (b &&& 31#32).toNat = b.toNat % 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5

theorem bset32_eq_kraken (a b : BitVec 32) :
    bset32 a b = a ||| (BitVec.ofNat 32 1 <<< (b.toNat % 32)) := by
  unfold bset32; rw [bv32_and31_toNat_eq_mod32]

theorem bclr32_eq_kraken (a b : BitVec 32) :
    bclr32 a b = a &&& ~~~(BitVec.ofNat 32 1 <<< (b.toNat % 32)) := by
  unfold bclr32; rw [bv32_and31_toNat_eq_mod32]

theorem binv32_eq_kraken (a b : BitVec 32) :
    binv32 a b = a ^^^ (BitVec.ofNat 32 1 <<< (b.toNat % 32)) := by
  unfold binv32; rw [bv32_and31_toNat_eq_mod32]

theorem bext32_eq_kraken (a b : BitVec 32) :
    bext32 a b = (a >>> (b.toNat % 32)) &&& BitVec.ofNat 32 1 := by
  unfold bext32; rw [bv32_and31_toNat_eq_mod32]

theorem brev8_32_eq_kraken (x : BitVec 32) : brev8_32 x = Kraken.RISCV.rvBrev8 x := by
  unfold brev8_32 Kraken.RISCV.rvBrev8
  have hAux : Kraken.RISCV.rvBrev8Aux x (32 / 8) =
      ((Kraken.RISCV.rvBrevByte (x.extractLsb' 24 8)).zeroExtend 32 <<< 24) |||
      (((Kraken.RISCV.rvBrevByte (x.extractLsb' 16 8)).zeroExtend 32 <<< 16) |||
      (((Kraken.RISCV.rvBrevByte (x.extractLsb' 8 8)).zeroExtend 32 <<< 8) |||
      (((Kraken.RISCV.rvBrevByte (x.extractLsb' 0 8)).zeroExtend 32 <<< 0) ||| 0#32))) := rfl
  rw [hAux]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_append4]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, Bool.or_false]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i < 32 by omega,
        show i - 8 < 32 by omega, BitVec.getLsbD_of_ge (w := 8) _ i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i < 32 by omega, show i - 16 < 32 by omega,
          BitVec.getLsbD_of_ge (w := 8) _ i (by omega),
          BitVec.getLsbD_of_ge (w := 8) _ (i - 8) (by omega)]
      · simp [h8, h16, h24, show i < 32 by omega, show i - 24 < 32 by omega,
          BitVec.getLsbD_of_ge (w := 8) _ i (by omega),
          BitVec.getLsbD_of_ge (w := 8) _ (i - 8) (by omega),
          BitVec.getLsbD_of_ge (w := 8) _ (i - 16) (by omega)]

theorem pack32_eq_kraken (a b : BitVec 32) : pack32 a b = Kraken.RISCV.rvPack a b := by
  unfold pack32 Kraken.RISCV.rvPack
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    show 32 / 2 = 16 from rfl]
  by_cases h16 : i < 16
  · simp [h16, hi]
  · simp [h16, hi, show i - 16 < 16 by omega, show i - 16 < 32 by omega]

theorem packh32_eq_kraken (a b : BitVec 32) : packh32 a b = Kraken.RISCV.rvPackh a b := by
  unfold packh32 Kraken.RISCV.rvPackh
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h8 : i < 8
  · simp [h8, hi, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, hi, show i - 8 < 8 by omega, show i - 8 < 32 by omega]
    · simp [h8, h16, hi, show ¬(i - 8 < 8) by omega]

/-! ## 3. Complete `TV0Bio-Harvard` Instruction Decoding & Architectural Step -/

/-- True iff `OP-IMM (0x13)` fields `(f3, f7, rs2)` encode any of the 15 `Zbb + Zbs + Zbkb`
`OP-IMM` instructions (`CLZ`, `CTZ`, `CPOP`, `SEXT.B`, `SEXT.H`, `RORI`, `ORC.B`, `REV8`,
`BSETI`, `BCLRI`, `BINVI`, `BEXTI`, `BREV8`, `ZIP`, `UNZIP`). -/
def isHarvardZbbImm (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5) : Bool :=
  let imm12 : BitVec 12 := f7 ++ rs2
  (f3 == 1#3 && (imm12 == 0x600#12 || imm12 == 0x601#12 || imm12 == 0x602#12 ||
                 imm12 == 0x604#12 || imm12 == 0x605#12 || imm12 == 0x08F#12 ||
                 f7 == 0b0010100#7 || f7 == 0b0100100#7 || f7 == 0b0110100#7)) ||
  (f3 == 5#3 && (f7 == 0b0110000#7 || f7 == 0b0100100#7 ||
                 imm12 == 0x287#12 || imm12 == 0x698#12 ||
                 imm12 == 0x687#12 || imm12 == 0x08F#12))

/-- True iff `OP (0x33)` fields `(f3, f7, rs2)` encode any of the 21 single-cycle `Zbb + Zba + Zbs +
Zbkb + Zicond` `OP` instructions (`ANDN..ZEXT.H`, `SH1ADD..SH3ADD`, `BSET/BCLR/BINV/BEXT`,
`PACK/PACKH`, `CZERO.EQZ/NEZ`). -/
def isHarvardZbbReg (f3 : BitVec 3) (f7 : BitVec 7) (_rs2 : BitVec 5) : Bool :=
  (f7 == 0b0100000#7 && (f3 == 4#3 || f3 == 6#3 || f3 == 7#3)) ||
  (f7 == 0b0000101#7 && (f3 == 4#3 || f3 == 5#3 || f3 == 6#3 || f3 == 7#3)) ||
  (f7 == 0b0110000#7 && (f3 == 1#3 || f3 == 5#3)) ||
  (f7 == 0b0000100#7 && (f3 == 4#3 || f3 == 7#3)) ||
  (f7 == 0b0010000#7 && (f3 == 2#3 || f3 == 4#3 || f3 == 6#3)) ||
  (f7 == 0b0010100#7 && f3 == 1#3) ||
  (f7 == 0b0100100#7 && (f3 == 1#3 || f3 == 5#3)) ||
  (f7 == 0b0110100#7 && f3 == 1#3) ||
  (f7 == 0b0000111#7 && (f3 == 5#3 || f3 == 7#3))

/-- True iff `OP (0x33)` encodes any of the 2 `Zbkc` carryless-multiply instructions (`CLMUL`,
`CLMULH`). -/
def isHarvardClmul (f3 : BitVec 3) (f7 : BitVec 7) : Bool :=
  f7 == 0b0000101#7 && (f3 == 1#3 || f3 == 3#3)

/-- True iff `OP (0x33)` encodes any of the 8 `RV32M` instructions (`MUL*`, `DIV*`, `REM*`). -/
def isHarvardMulDiv (f7 : BitVec 7) : Bool :=
  f7 == 0b0000001#7

/-- Evaluate `Zbb + Zbs + Zbkb` `OP-IMM` instructions. -/
noncomputable def evalHarvardZbbImm (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5)
    (a : BitVec 32) :
    BitVec 32 :=
  let imm12 : BitVec 12 := f7 ++ rs2
  let sh := rs2.zeroExtend 32
  if f3 == 1#3 then
    if imm12 == 0x600#12 then clz32 a
    else if imm12 == 0x601#12 then ctz32 a
    else if imm12 == 0x602#12 then cpop32 a
    else if imm12 == 0x604#12 then sextB32 a
    else if imm12 == 0x605#12 then sextH32 a
    else if imm12 == 0x08F#12 then zip32 a
    else if f7 == 0b0010100#7 then bset32 a sh
    else if f7 == 0b0100100#7 then bclr32 a sh
    else binv32 a sh
  else
    if imm12 == 0x287#12 then orcB32 a
    else if imm12 == 0x698#12 then rev8_32 a
    else if imm12 == 0x687#12 then brev8_32 a
    else if imm12 == 0x08F#12 then unzip32 a
    else if f7 == 0b0100100#7 then bext32 a sh
    else ror32 a sh

/-- Evaluate `Zbb + Zba + Zbs + Zbkb + Zicond` `OP` instructions. -/
noncomputable def evalHarvardZbbReg (f3 : BitVec 3) (f7 : BitVec 7) (a b : BitVec 32) : BitVec 32 :=
  if f7 == 0b0100000#7 then
    if f3 == 7#3 then andn32 a b
    else if f3 == 6#3 then orn32 a b
    else xnor32 a b
  else if f7 == 0b0000101#7 then
    if f3 == 4#3 then min32 a b
    else if f3 == 5#3 then minu32 a b
    else if f3 == 6#3 then max32 a b
    else maxu32 a b
  else if f7 == 0b0110000#7 then
    if f3 == 1#3 then rol32 a b else ror32 a b
  else if f7 == 0b0010000#7 then
    if f3 == 2#3 then sh1add32 a b
    else if f3 == 4#3 then sh2add32 a b
    else sh3add32 a b
  else if f7 == 0b0010100#7 then bset32 a b
  else if f7 == 0b0100100#7 then
    if f3 == 1#3 then bclr32 a b else bext32 a b
  else if f7 == 0b0110100#7 then binv32 a b
  else if f7 == 0b0000111#7 then
    if f3 == 5#3 then czeroEqz32 a b else czeroNez32 a b
  else
    if f3 == 7#3 then packh32 a b else pack32 a b

/-- Multiply/divide/carryless-multiply request bundle emitted by `CoreHarvard` to `FastMulDiv`. -/
structure Tv0HarvardMulDivReq where
  req     : Bool := false
  isClmul : Bool := false
  f3      : BitVec 3 := 0#3
  opA     : BitVec 32 := 0#32
  opB     : BitVec 32 := 0#32
  deriving Repr, BEq, DecidableEq

/-- External side-effect descriptor for one `TV0Bio-Harvard` architectural step:
memory op + I-Cache `FENCE.I` invalidation flag + `RV32M` request bundle. -/
structure HarvardStepEffects where
  memOp    : Tv0MemOp := {}
  fenceI   : Bool := false
  mulDiv   : Tv0HarvardMulDivReq := {}
  isMulDiv : Bool := false
  isDiv    : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Complete single-instruction architectural step for **`TV0Bio-Harvard`** parameterized by an
external `mulDivRes : BitVec 32` (matching `CoreHarvard.lean` 1-to-1, including `qwaitReq` clearing
on every non-`x20` active cycle and on `HALT`). -/
noncomputable def tv0HarvardStepWithMulDiv (st : Tv0ArchState) (instr : BitVec 32)
    (instrValid isComp : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cycleCnt : BitVec 32) (mulDivRes : BitVec 32) :
    Tv0ArchState × HarvardStepEffects :=
  let noEff : HarvardStepEffects := {}
  if st.halted then
    (st, noEff)
  else if !instrValid then
    ({ st with halted := true, qwaitReq := false }, noEff)
  else
    let s0 : Tv0ArchState := { st with qwaitReq := false }
    let opc := instrOpcode instr
    let rd  := instrRd instr
    let f3  := instrFunct3 instr
    let rs1 := instrRs1 instr
    let rs2 := instrRs2 instr
    let f7  := instrFunct7 instr
    let pcNext := st.pc + (if isComp then 2#32 else 4#32)
    let v1 := readRegBio st bioIn cycleCnt rs1
    let v2 := readRegBio st bioIn cycleCnt rs2
    let haltSt : Tv0ArchState := { s0 with halted := true }
    if opc == opcLui then
      if isLegalReg rd then
        ({ writeRegBio s0 rd (immU instr) with pc := pcNext }, noEff)
      else (haltSt, noEff)
    else if opc == opcAuipc then
      if isLegalReg rd then
        ({ writeRegBio s0 rd (st.pc + immU instr) with pc := pcNext }, noEff)
      else (haltSt, noEff)
    else if opc == opcJal then
      let tgt := st.pc + immJ instr
      if isLegalReg rd && !tgt.getLsbD 0 then
        ({ writeRegBio s0 rd pcNext with pc := tgt }, noEff)
      else (haltSt, noEff)
    else if opc == opcJalr then
      let tgt := (v1 + immI instr) &&& 0xFFFFFFFE#32
      if f3 == 0#3 && isLegalReg rd && isLegalReg rs1 then
        ({ writeRegBio s0 rd pcNext with pc := tgt }, noEff)
      else (haltSt, noEff)
    else if opc == opcBranch then
      let tgt := st.pc + immB instr
      if isValidBranchF3 f3 && isLegalReg rs1 && isLegalReg rs2 then
        let taken := (BranchOp.ofBv f3).eval v1 v2
        if taken && tgt.getLsbD 0 then (haltSt, noEff)
        else ({ s0 with pc := if taken then tgt else pcNext }, noEff)
      else (haltSt, noEff)
    else if opc == Tv0Bio.Spec.opcLoad then
      let addr := v1 + immI instr
      if isValidLoadF3 f3 && isLegalReg rd && isLegalReg rs1 && memAligned addr f3 then
        let val := extractLoadData rdata (addr.extractLsb' 0 2) f3
        let mop : Tv0MemOp :=
          { isLoad := true, isStore := false, addr := addr, wdata := 0#32
          , wstrb := 0#4, funct3 := f3 }
        ({ writeRegBio s0 rd val with pc := pcNext }, { noEff with memOp := mop })
      else (haltSt, noEff)
    else if opc == Tv0Bio.Spec.opcStore then
      let addr := v1 + immS instr
      if isValidStoreF3 f3 && isLegalReg rs1 && isLegalReg rs2 && memAligned addr f3 then
        let (wd, ws) := alignStoreData v2 (addr.extractLsb' 0 2) f3
        let mop : Tv0MemOp :=
          { isLoad := false, isStore := true, addr := addr, wdata := wd
          , wstrb := ws, funct3 := f3 }
        ({ s0 with pc := pcNext }, { noEff with memOp := mop })
      else (haltSt, noEff)
    else if opc == opcOpImm then
      if !isLegalReg rd || !isLegalReg rs1 then
        (haltSt, noEff)
      else if isHarvardZbbImm f3 f7 rs2 then
        let res := evalHarvardZbbImm f3 f7 rs2 v1
        ({ writeRegBio s0 rd res with pc := pcNext }, noEff)
      else
        let okShift :=
          (f3 != 1#3 && f3 != 5#3) ||
          (f3 == 1#3 && f7 == 0#7) ||
          (f3 == 5#3 && (f7 == 0#7 || f7 == 0b0100000#7))
        if okShift then
          let aluCode : BitVec 4 :=
            (if f3 == 5#3 && f7.getLsbD 5 then 1#1 else 0#1) ++ f3
          let res := (AluOp.ofBv aluCode).eval v1 (immI instr)
          ({ writeRegBio s0 rd res with pc := pcNext }, noEff)
        else (haltSt, noEff)
    else if opc == opcOp then
      if isHarvardMulDiv f7 || isHarvardClmul f3 f7 then
        if isLegalReg rd && isLegalReg rs1 && isLegalReg rs2 then
          let isClm := isHarvardClmul f3 f7
          let isDiv := (!isClm) && f3.getLsbD 2
          let mreq : Tv0HarvardMulDivReq :=
            { req := true, isClmul := isClm, f3 := f3, opA := v1, opB := v2 }
          ({ writeRegBio s0 rd mulDivRes with pc := pcNext },
           { noEff with mulDiv := mreq, isMulDiv := true, isDiv := isDiv })
        else (haltSt, noEff)
      else if isHarvardZbbReg f3 f7 rs2 then
        if isLegalReg rd && isLegalReg rs1 && isLegalReg rs2 then
          let res := evalHarvardZbbReg f3 f7 v1 v2
          ({ writeRegBio s0 rd res with pc := pcNext }, noEff)
        else (haltSt, noEff)
      else
        let okF7 := (f7 == 0#7) || (f7 == 0b0100000#7 && (f3 == 0#3 || f3 == 5#3))
        if okF7 && isLegalReg rd && isLegalReg rs1 && isLegalReg rs2 then
          let aluCode : BitVec 4 := (if f7.getLsbD 5 then 1#1 else 0#1) ++ f3
          let res := (AluOp.ofBv aluCode).eval v1 v2
          ({ writeRegBio s0 rd res with pc := pcNext }, noEff)
        else (haltSt, noEff)
    else if opc == opcMiscM then
      if f3 == 0#3 then
        ({ s0 with pc := pcNext }, noEff)
      else if f3 == 1#3 then
        ({ s0 with pc := pcNext }, { noEff with fenceI := true })
      else (haltSt, noEff)
    else
      (haltSt, noEff)

/-- Closed architectural step for **`TV0Bio-Harvard`** substituting exact `rvMulDivClmulEval`. -/
noncomputable def tv0HarvardStep (st : Tv0ArchState) (instr : BitVec 32) (instrValid isComp : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cycleCnt : BitVec 32) :
    Tv0ArchState × HarvardStepEffects :=
  let v1 := readRegBio st bioIn cycleCnt (instrRs1 instr)
  let v2 := readRegBio st bioIn cycleCnt (instrRs2 instr)
  let isClm := isHarvardClmul (instrFunct3 instr) (instrFunct7 instr)
  tv0HarvardStepWithMulDiv st instr instrValid isComp rdata bioIn cycleCnt
    (rvMulDivClmulEval isClm (instrFunct3 instr) v1 v2)

/-! ## 4. Core Safety & T6 Constant-Time Noninterference (`<= std3`) -/

theorem tv0HarvardStep_halt_absorbing (st : Tv0ArchState) (instr : BitVec 32)
    (iv ic : Bool) (rd : BitVec 32) (bi : BitVec 8) (cyc : BitVec 32)
    (h : st.halted = true) :
    tv0HarvardStep st instr iv ic rd bi cyc = (st, {}) := by
  unfold tv0HarvardStep tv0HarvardStepWithMulDiv
  simp [h]

private theorem writeRegBio_obs_of_gpr (s : Tv0ArchState) (r : BitVec 5) (v : BitVec 32)
    (hr : isGprIdx r = true) :
    (writeRegBio s r v).halted = s.halted ∧
    (writeRegBio s r v).bioOut = s.bioOut ∧
    (writeRegBio s r v).bioDir = s.bioDir ∧
    (writeRegBio s r v).bioMask = s.bioMask ∧
    (writeRegBio s r v).qwaitReq = s.qwaitReq ∧
    (writeRegBio s r v).qwaitMsk = s.qwaitMsk := by
  unfold writeRegBio
  have hlt16 : r.toNat < 16 := by
    unfold isGprIdx at hr
    simpa [BitVec.ult] using hr
  cases r == 0#5 <;> simp [hlt16]

/-- **T6 Digital Constant-Time Noninterference (Parameterized on `mulDivRes`):**
For any non-branch, non-load/store instruction (`LUI`, `AUIPC`, `OP-IMM`, `OP` including ALL 18
`Zbb` ops and ALL 8 `RV32M` `MUL`/`DIV`/`REM` ops, `FENCE`, `FENCE.I`) writing to a GPR
(`x0..x15`), two states differing arbitrarily in secret GPR values and `mulDivRes` produce
bit-identical `pc'`, `halted'`, `memOp`, `fenceI`, `mulDiv.req`, `mulDiv.f3`, `isMulDiv`, `isDiv`,
and BIO/qwait state! -/
theorem tv0HarvardStepWithMulDiv_ct_noninterference (st₁ st₂ : Tv0ArchState) (instr : BitVec 32)
    (iv ic : Bool) (rd : BitVec 32) (bi : BitVec 8) (cyc md₁ md₂ : BitVec 32)
    (hpc : st₁.pc = st₂.pc) (hh : st₁.halted = st₂.halted)
    (hbo : st₁.bioOut = st₂.bioOut) (hbd : st₁.bioDir = st₂.bioDir)
    (hbm : st₁.bioMask = st₂.bioMask)
    (hqr : st₁.qwaitReq = st₂.qwaitReq) (hqm : st₁.qwaitMsk = st₂.qwaitMsk)
    (hopc : instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
            instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
            instrOpcode instr = opcMiscM)
    (hrdGpr : isGprIdx (instrRd instr) = true) :
    let r₁ := tv0HarvardStepWithMulDiv st₁ instr iv ic rd bi cyc md₁
    let r₂ := tv0HarvardStepWithMulDiv st₂ instr iv ic rd bi cyc md₂
    r₁.1.pc = r₂.1.pc ∧ r₁.1.halted = r₂.1.halted ∧
    r₁.1.bioOut = r₂.1.bioOut ∧ r₁.1.bioDir = r₂.1.bioDir ∧
    r₁.1.bioMask = r₂.1.bioMask ∧ r₁.1.qwaitReq = r₂.1.qwaitReq ∧
    r₁.1.qwaitMsk = r₂.1.qwaitMsk ∧
    r₁.2.memOp = r₂.2.memOp ∧ r₁.2.fenceI = r₂.2.fenceI ∧
    r₁.2.mulDiv.req = r₂.2.mulDiv.req ∧ r₁.2.mulDiv.isClmul = r₂.2.mulDiv.isClmul ∧
    r₁.2.mulDiv.f3 = r₂.2.mulDiv.f3 ∧
    r₁.2.isMulDiv = r₂.2.isMulDiv ∧ r₁.2.isDiv = r₂.2.isDiv := by
  have hWr : ∀ (s₁ s₂ : Tv0ArchState) (v₁ v₂ : BitVec 32) (pc' : BitVec 32)
      (e₁ e₂ : HarvardStepEffects),
      s₁.halted = s₂.halted → s₁.bioOut = s₂.bioOut → s₁.bioDir = s₂.bioDir →
      s₁.bioMask = s₂.bioMask → s₁.qwaitReq = s₂.qwaitReq → s₁.qwaitMsk = s₂.qwaitMsk →
      e₁.memOp = e₂.memOp → e₁.fenceI = e₂.fenceI →
      e₁.mulDiv.req = e₂.mulDiv.req → e₁.mulDiv.isClmul = e₂.mulDiv.isClmul →
      e₁.mulDiv.f3 = e₂.mulDiv.f3 →
      e₁.isMulDiv = e₂.isMulDiv → e₁.isDiv = e₂.isDiv →
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).pc =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).pc ∧
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).halted =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).halted ∧
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).bioOut =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).bioOut ∧
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).bioDir =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).bioDir ∧
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).bioMask =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).bioMask ∧
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).qwaitReq =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).qwaitReq ∧
      ({ writeRegBio s₁ (instrRd instr) v₁ with pc := pc' } : Tv0ArchState).qwaitMsk =
        ({ writeRegBio s₂ (instrRd instr) v₂ with pc := pc' } : Tv0ArchState).qwaitMsk ∧
      e₁.memOp = e₂.memOp ∧ e₁.fenceI = e₂.fenceI ∧
      e₁.mulDiv.req = e₂.mulDiv.req ∧ e₁.mulDiv.isClmul = e₂.mulDiv.isClmul ∧
      e₁.mulDiv.f3 = e₂.mulDiv.f3 ∧
      e₁.isMulDiv = e₂.isMulDiv ∧ e₁.isDiv = e₂.isDiv := by
    intro s₁ s₂ v₁ v₂ pc' e₁ e₂ hh' hbo' hbd' hbm' hqr' hqm' hm hfi hmr hmc hmf him hid
    obtain ⟨h1h, h1o, h1d, h1m, h1qr, h1qm⟩ := writeRegBio_obs_of_gpr s₁ (instrRd instr) v₁ hrdGpr
    obtain ⟨h2h, h2o, h2d, h2m, h2qr, h2qm⟩ := writeRegBio_obs_of_gpr s₂ (instrRd instr) v₂ hrdGpr
    exact ⟨rfl, by rw [h1h, h2h, hh'], by rw [h1o, h2o, hbo'], by rw [h1d, h2d, hbd'],
      by rw [h1m, h2m, hbm'], by rw [h1qr, h2qr, hqr'], by rw [h1qm, h2qm, hqm'],
      hm, hfi, hmr, hmc, hmf, him, hid⟩
  unfold tv0HarvardStepWithMulDiv
  cases h1 : st₁.halted with
  | false =>
    have h2 : st₂.halted = false := by rw [← hh, h1]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    cases iv with
    | false => exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hopc with ho | ho | ho | ho | ho
      · simp only [ho, beq_self_eq_true, ↓reduceIte]
        cases isLegalReg (instrRd instr)
        · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
      · simp only [ho, show (opcAuipc == opcLui) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        cases isLegalReg (instrRd instr)
        · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
      · simp only [ho, show (opcOpImm == opcLui) = false from rfl,
          show (opcOpImm == opcAuipc) = false from rfl,
          show (opcOpImm == opcJal) = false from rfl,
          show (opcOpImm == opcJalr) = false from rfl,
          show (opcOpImm == opcBranch) = false from rfl,
          show (opcOpImm == Tv0Bio.Spec.opcLoad) = false from rfl,
          show (opcOpImm == Tv0Bio.Spec.opcStore) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        split
        · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split
          · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
          · split
            · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
            · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [ho, show (opcOp == opcLui) = false from rfl,
          show (opcOp == opcAuipc) = false from rfl,
          show (opcOp == opcJal) = false from rfl,
          show (opcOp == opcJalr) = false from rfl,
          show (opcOp == opcBranch) = false from rfl,
          show (opcOp == Tv0Bio.Spec.opcLoad) = false from rfl,
          show (opcOp == Tv0Bio.Spec.opcStore) = false from rfl,
          show (opcOp == opcOpImm) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        split
        · split
          · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
          · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split
          · split
            · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
            · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · split
            · rw [hpc]; exact hWr _ _ _ _ _ _ _ rfl hbo hbd hbm rfl hqm rfl rfl rfl rfl rfl rfl rfl
            · exact ⟨hpc, rfl, hbo, hbd, hbm, rfl, hqm, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [ho, show (opcMiscM == opcLui) = false from rfl,
          show (opcMiscM == opcAuipc) = false from rfl,
          show (opcMiscM == opcJal) = false from rfl,
          show (opcMiscM == opcJalr) = false from rfl,
          show (opcMiscM == opcBranch) = false from rfl,
          show (opcMiscM == Tv0Bio.Spec.opcLoad) = false from rfl,
          show (opcMiscM == Tv0Bio.Spec.opcStore) = false from rfl,
          show (opcMiscM == opcOpImm) = false from rfl,
          show (opcMiscM == opcOp) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        cases (instrFunct3 instr == 0#3)
        · cases (instrFunct3 instr == 1#3) <;>
            simp [hpc, hbo, hbd, hbm, hqm]
        · simp [hpc, hbo, hbd, hbm, hqm]
  | true =>
    have h2 : st₂.halted = true := by rw [← hh, h1]
    simp [h1, h2, hpc, hbo, hbd, hbm, hqr, hqm]

/-- Closed-spec T6 constant-time noninterference corollary for `tv0HarvardStep`. -/
theorem tv0HarvardStep_ct_noninterference (st₁ st₂ : Tv0ArchState) (instr : BitVec 32)
    (iv ic : Bool) (rd : BitVec 32) (bi : BitVec 8) (cyc : BitVec 32)
    (hpc : st₁.pc = st₂.pc) (hh : st₁.halted = st₂.halted)
    (hbo : st₁.bioOut = st₂.bioOut) (hbd : st₁.bioDir = st₂.bioDir)
    (hbm : st₁.bioMask = st₂.bioMask)
    (hqr : st₁.qwaitReq = st₂.qwaitReq) (hqm : st₁.qwaitMsk = st₂.qwaitMsk)
    (hopc : instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
            instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
            instrOpcode instr = opcMiscM)
    (hrdGpr : isGprIdx (instrRd instr) = true) :
    let r₁ := tv0HarvardStep st₁ instr iv ic rd bi cyc
    let r₂ := tv0HarvardStep st₂ instr iv ic rd bi cyc
    r₁.1.pc = r₂.1.pc ∧ r₁.1.halted = r₂.1.halted ∧
    r₁.1.bioOut = r₂.1.bioOut ∧ r₁.1.bioDir = r₂.1.bioDir ∧
    r₁.1.bioMask = r₂.1.bioMask ∧ r₁.1.qwaitReq = r₂.1.qwaitReq ∧
    r₁.1.qwaitMsk = r₂.1.qwaitMsk ∧
    r₁.2.memOp = r₂.2.memOp ∧ r₁.2.fenceI = r₂.2.fenceI ∧
    r₁.2.mulDiv.req = r₂.2.mulDiv.req ∧ r₁.2.mulDiv.isClmul = r₂.2.mulDiv.isClmul ∧
    r₁.2.mulDiv.f3 = r₂.2.mulDiv.f3 ∧
    r₁.2.isMulDiv = r₂.2.isMulDiv ∧ r₁.2.isDiv = r₂.2.isDiv :=
  tv0HarvardStepWithMulDiv_ct_noninterference st₁ st₂ instr iv ic rd bi cyc _ _
    hpc hh hbo hbd hbm hqr hqm hopc hrdGpr

#assert_std3 clz32_eq_kraken
#assert_std3 ctz32_eq_kraken
#assert_std3 rev8_32_eq_kraken
#assert_std3 orcB32_eq_kraken
#assert_std3 sextB32_eq_kraken
#assert_std3 sextH32_eq_kraken
#assert_std3 zextH32_eq_kraken
#assert_std3 rol32_eq_kraken
#assert_std3 ror32_eq_kraken
#assert_std3 bset32_eq_kraken
#assert_std3 bclr32_eq_kraken
#assert_std3 binv32_eq_kraken
#assert_std3 bext32_eq_kraken
#assert_std3 brev8_32_eq_kraken
#assert_std3 pack32_eq_kraken
#assert_std3 packh32_eq_kraken
#assert_std3 tv0HarvardStep_halt_absorbing
#assert_std3 tv0HarvardStepWithMulDiv_ct_noninterference
#assert_std3 tv0HarvardStep_ct_noninterference

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
