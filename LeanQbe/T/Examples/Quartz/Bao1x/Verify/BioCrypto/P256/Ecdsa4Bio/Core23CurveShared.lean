/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23PureLift
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Shared Core 2 & 3 Curve Subroutines (`Ecdsa4Bio.Core23CurveShared`)

Verifies `sharedCurveImg` (`0x0518..0x05e4`, 204 B, byte-identical in `p256_4core_c2` and
`p256_4core_c3`):
1. `fe_cneg_p` (`0x0518`, `FAST_CNEG_P`) linked to `P256FieldMath.feCnegP_spec`.
2. `lut8_cneg` (`0x056c`, `O1_LUT8`) O(1) 8-entry table lookup + conditional Y-negate,
   with constant PC trace `lut8CnegPcs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

/-! ## 1. Shared Curve Sub-Image (`0x0518..0x05e4`, Identical in Core 2 & Core 3) -/

/-- Exact 51 words (`204 B`) of `[0x0518, 0x05e4)` shared identically by `c2` and `c3`. -/
noncomputable def sharedCurveWords : List (BitVec 32) := ((c23ImemWords 2).drop 326).take 51
noncomputable def sharedCurveImg : ByteArray := wordsToByteArray sharedCurveWords

theorem sharedCurveWords_length : sharedCurveWords.length = 51 := by
  simp [sharedCurveWords, c23ImemWords_length]

private theorem sharedCurveWords_eq_c3 :
    ((c23ImemWords 3).drop 326).take 51 = sharedCurveWords := by decide +kernel

theorem sharedCurveImg_subimage_c2 :
    SubImageAt (c23Bytes 2) sharedCurveImg 0#32 0x0518#32 :=
  subImageAt_of_wordSlice (w0 := 326) (c23Words_fit 2)
    (by rw [sharedCurveWords_length, c23ImemWords_length]; decide)
    (by rw [sharedCurveWords_length]; rfl)

theorem sharedCurveImg_subimage_c3 :
    SubImageAt (c23Bytes 3) sharedCurveImg 0#32 0x0518#32 :=
  subImageAt_of_wordSlice (w0 := 326) (c23Words_fit 3)
    (by rw [sharedCurveWords_length, c23ImemWords_length]; decide)
    (by rw [sharedCurveWords_length]; exact sharedCurveWords_eq_c3)

/-! ## 2. Pure Arithmetic Specification for `fe_cneg_p` (`FAST_CNEG_P`) -/

/-- Exact 8-limb output of `fe_cneg_p` for input `[x0..x7]` and `flag ∈ {0, 1}`. -/
noncomputable def feCnegPWords (x0 x1 x2 x3 x4 x5 x6 x7 flag : BitVec 32) : List (BitVec 32) :=
  let m := 0#32 - flag
  let o0 := x0 ^^^ m
  let o1 := x1 ^^^ m
  let o2 := x2 ^^^ m
  let o3 := (x3 ^^^ m) + flag
  let c4 : BitVec 32 := if o3.ult flag then 1#32 else 0#32
  let o4 := (x4 ^^^ m) + c4
  let c5 : BitVec 32 := if o4.ult c4 then 1#32 else 0#32
  let o5 := (x5 ^^^ m) + c5
  let c6 : BitVec 32 := if o5.ult c5 then 1#32 else 0#32
  let d6 := c6 + flag
  let o6 := (x6 ^^^ m) + d6
  let c7 : BitVec 32 := if o6.ult d6 then 1#32 else 0#32
  let d7 := flag - c7
  let o7 := (x7 ^^^ m) - d7
  [o0, o1, o2, o3, o4, o5, o6, o7]

private theorem xor_allOnes_toNat (x : BitVec 32) :
    (x ^^^ (0#32 - 1#32)).toNat = 2 ^ 32 - 1 - x.toNat := by
  have h1 : x ^^^ (0#32 - 1#32) = ~~~x := by
    rw [show (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 from by decide, BitVec.xor_allOnes]
  rw [h1, BitVec.toNat_not]

theorem evalWords32_feCnegPWords (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) (neg : Bool)
    (hlt : evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] < p256) :
    evalWords32 (feCnegPWords x0 x1 x2 x3 x4 x5 x6 x7 (if neg then 1#32 else 0#32)) =
      feCnegP (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7]) neg := by
  cases neg
  · dsimp only [feCnegPWords, feCnegP, Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#32 - 0#32 : BitVec 32) = 0#32 := rfl
    simp only [h0, BitVec.xor_zero, BitVec.add_zero, BitVec.sub_zero,
      show ∀ a : BitVec 32, a.ult 0#32 = false from fun a => by simp [BitVec.ult],
      Bool.false_eq_true, ↓reduceIte]
  · simp only [feCnegPWords, feCnegP, ↓reduceIte]
    let m := (0#32 - 1#32 : BitVec 32)
    let y0 := x0 ^^^ m; let y1 := x1 ^^^ m; let y2 := x2 ^^^ m; let y3 := x3 ^^^ m
    let y4 := x4 ^^^ m; let y5 := x5 ^^^ m; let y6 := x6 ^^^ m; let y7 := x7 ^^^ m
    change evalWords32 [y0, y1, y2, y3 + 1#32,
      y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32,
      y5 + if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32,
      y6 + ((if (y5 + if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32).ult
        (if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32) then 1#32 else 0#32) +
          1#32),
      y7 - (1#32 - if (y6 + ((if (y5 + if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32).ult
        (if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32) then 1#32 else 0#32) +
          1#32)).ult
        ((if (y5 + if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32).ult
        (if (y4 + if (y3 + 1#32).ult 1#32 then 1#32 else 0#32).ult
        (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) then 1#32 else 0#32) then 1#32 else 0#32) +
          1#32)
        then 1#32 else 0#32)] = p256 - evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7]
    have hy0 := xor_allOnes_toNat x0; have hy1 := xor_allOnes_toNat x1
    have hy2 := xor_allOnes_toNat x2; have hy3 := xor_allOnes_toNat x3
    have hy4 := xor_allOnes_toNat x4; have hy5 := xor_allOnes_toNat x5
    have hy6 := xor_allOnes_toNat x6; have hy7 := xor_allOnes_toNat x7
    have ⟨h3, hc4⟩ := u32_add_carry_spec 1#32 y3
    rw [BitVec.add_comm] at h3 hc4
    generalize (if (y3 + 1#32).ult 1#32 then 1#32 else 0#32) = c4 at h3 hc4 ⊢
    have ⟨h4, hc5⟩ := u32_add_carry_spec c4 y4
    rw [BitVec.add_comm] at h4 hc5
    generalize (if (y4 + c4).ult c4 then 1#32 else 0#32) = c5 at h4 hc5 ⊢
    have ⟨h5, hc6⟩ := u32_add_carry_spec c5 y5
    rw [BitVec.add_comm] at h5 hc6
    generalize (if (y5 + c5).ult c5 then 1#32 else 0#32) = c6 at h5 hc6 ⊢
    have h1toNat : (1#32 : BitVec 32).toNat = 1 := rfl
    have hd6Nat : (c6 + 1#32).toNat = c6.toNat + 1 := by rw [BitVec.toNat_add, h1toNat]; omega
    have ⟨h6, hc7⟩ := u32_add_carry_spec (c6 + 1#32) y6
    rw [BitVec.add_comm] at h6 hc7
    generalize (if (y6 + (c6 + 1#32)).ult (c6 + 1#32) then 1#32 else 0#32) = c7 at h6 hc7 ⊢
    have hd7Nat : (1#32 - c7).toNat = 1 - c7.toNat := by rw [BitVec.toNat_sub, h1toNat]; omega
    have ⟨h7, hb7⟩ := u32_sub_borrow_spec y7 (1#32 - c7)
    generalize (if y7.ult (1#32 - c7) then 1#32 else 0#32) = b7 at h7 hb7 ⊢
    have hltOut : evalWords32 [y0, y1, y2, y3 + 1#32, y4 + c4, y5 + c5, y6 + (c6 + 1#32),
        y7 - (1#32 - c7)] < 2 ^ 256 := evalWords32_8_lt rfl
    have hP1 : p256 + 1 = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 := by decide
    have hsum : evalWords32 [y0, y1, y2, y3 + 1#32, y4 + c4, y5 + c5, y6 + (c6 + 1#32),
        y7 - (1#32 - c7)] + 2 ^ 256 * (1 - b7.toNat) =
        (2 ^ 256 - 1 - evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7]) + (p256 + 1) := by
      have hxlt : evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] < 2 ^ 256 := evalWords32_8_lt rfl
      rw [hP1]
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero] at hxlt ⊢
      have := x0.isLt; have := x1.isLt; have := x2.isLt; have := x3.isLt
      have := x4.isLt; have := x5.isLt; have := x6.isLt; have := x7.isLt
      rw [h1toNat] at h3
      rw [hd6Nat] at h6
      rw [hd7Nat] at h7
      change y0.toNat = _ at hy0; change y1.toNat = _ at hy1; change y2.toNat = _ at hy2
      change y3.toNat = _ at hy3; change y4.toNat = _ at hy4; change y5.toNat = _ at hy5
      change y6.toNat = _ at hy6; change y7.toNat = _ at hy7
      omega
    have hmod : evalWords32 [y0, y1, y2, y3 + 1#32, y4 + c4, y5 + c5, y6 + (c6 + 1#32),
        y7 - (1#32 - c7)] =
        ((2 ^ 256 - 1 - evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7]) + (p256 + 1)) % 2 ^ 256 := by
      rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltOut]
    exact hmod.trans (feCnegP_bitwise_identity hlt)

/-! ## 3. Decoded Instruction Streams for `fe_cneg_p` & `lut8_cneg` -/

/-- `fe_cneg_p` (`0x0518..0x056a`, 36 straight-line instructions before `ret`). -/
noncomputable def feCnegPBody : List (Nat × Instr) :=
  [ (4, ⟨.SUB .s0 .x0 .a2⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 12⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.ADD .a3 .a3 .a2⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩)
  , (2, ⟨.LW .a5 ⟨.a1, .int64 16⟩⟩), (4, ⟨.SLTU .a4 .a3 .a2⟩), (2, ⟨.XOR .a5 .a5 .s0⟩)
  , (2, ⟨.ADD .a5 .a5 .a4⟩), (2, ⟨.SW .a5 ⟨.a0, .int64 16⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 20⟩⟩), (4, ⟨.SLTU .a4 .a5 .a4⟩), (2, ⟨.XOR .a3 .a3 .s0⟩)
  , (2, ⟨.ADD .a3 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 20⟩⟩)
  , (2, ⟨.LW .a5 ⟨.a1, .int64 24⟩⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩), (2, ⟨.ADD .a4 .a4 .a2⟩)
  , (2, ⟨.XOR .a5 .a5 .s0⟩), (2, ⟨.ADD .a5 .a5 .a4⟩), (2, ⟨.SW .a5 ⟨.a0, .int64 24⟩⟩)
  , (4, ⟨.SLTU .a4 .a5 .a4⟩), (2, ⟨.LW .a3 ⟨.a1, .int64 28⟩⟩), (2, ⟨.SUB .a2 .a2 .a4⟩)
  , (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SUB .a3 .a3 .a2⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 28⟩⟩) ]

/-- `lut8_cneg` init (`0x056c..0x0572`). -/
noncomputable def lut8InitBody : List (Nat × Instr) :=
  [ (2, ⟨.SLLI .a2 .a2 6⟩), (2, ⟨.ADD .a1 .a1 .a2⟩), (2, ⟨.ADDI .a4 .x0 (.int64 2)⟩) ]

/-- `lut8_cneg` 4-word copy loop body (`0x0572..0x0588`). -/
noncomputable def lut8CopyBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 12⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 16)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 16)⟩)
  , (2, ⟨.ADDI .a4 .a4 (.int64 (-1))⟩) ]

theorem feCnegP_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 0)
      (feCnegPBody ++ [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)]) = true := by decide +kernel

private theorem feCnegPRet_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 41)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by decide +kernel

theorem lut8_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 42)
      (lut8InitBody ++ lut8CopyBody ++
       [(2, ⟨.BNE .a4 .x0 (.int64 (-22))⟩),
        (4, ⟨.ANDI .a2 .t2 (.int64 1)⟩),
        (2, ⟨.JAL .x0 (.int64 (-118))⟩)]) = true := by decide +kernel

private theorem lut8Init_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 42) lut8InitBody = true := by
  decide +kernel

private theorem lut8Copy_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 45) lut8CopyBody = true := by
  decide +kernel

private theorem lut8Bne_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 56)
      [(2, ⟨.BNE .a4 .x0 (.int64 (-22))⟩)] = true := by decide +kernel

private theorem lut8Post_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 57)
      [(4, ⟨.ANDI .a2 .t2 (.int64 1)⟩)] = true := by decide +kernel

private theorem lut8Jump_chk :
    checkHalfInsnStream ((wordsToHalfwords sharedCurveWords).drop 59)
      [(2, ⟨.JAL .x0 (.int64 (-118))⟩)] = true := by decide +kernel

/-! ## 4. Exact `byteStepCT` & `CoreIoExec` Specs for `fe_cneg_p` (`0x0518`) -/

/-- Leakage trace of `fe_cneg_p(outPtr, xPtr)` returning to `ra`. -/
noncomputable def feCnegPLeak (outPtr xPtr ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x0518#32 4
  , .fetch 0x051c#32 2, .load xPtr .W32, .fetch 0x051e#32 2, .fetch 0x0520#32 2, .store outPtr .W32
  , .fetch 0x0522#32 2, .load (xPtr + 4#32) .W32, .fetch 0x0524#32 2, .fetch 0x0526#32 2,
    .store (outPtr + 4#32) .W32
  , .fetch 0x0528#32 2, .load (xPtr + 8#32) .W32, .fetch 0x052a#32 2, .fetch 0x052c#32 2,
    .store (outPtr + 8#32) .W32
  , .fetch 0x052e#32 2, .load (xPtr + 12#32) .W32, .fetch 0x0530#32 2, .fetch 0x0532#32 2,
    .fetch 0x0534#32 2, .store (outPtr + 12#32) .W32
  , .fetch 0x0536#32 2, .load (xPtr + 16#32) .W32, .fetch 0x0538#32 4, .fetch 0x053c#32 2,
    .fetch 0x053e#32 2, .fetch 0x0540#32 2, .store (outPtr + 16#32) .W32
  , .fetch 0x0542#32 2, .load (xPtr + 20#32) .W32, .fetch 0x0544#32 4, .fetch 0x0548#32 2,
    .fetch 0x054a#32 2, .fetch 0x054c#32 2, .store (outPtr + 20#32) .W32
  , .fetch 0x054e#32 2, .load (xPtr + 24#32) .W32, .fetch 0x0550#32 4, .fetch 0x0554#32 2,
    .fetch 0x0556#32 2, .fetch 0x0558#32 2, .fetch 0x055a#32 2, .store (outPtr + 24#32) .W32
  , .fetch 0x055c#32 4, .fetch 0x0560#32 2, .load (xPtr + 28#32) .W32, .fetch 0x0562#32 2,
    .fetch 0x0564#32 2, .fetch 0x0566#32 2, .fetch 0x0568#32 2, .store (outPtr + 28#32) .W32
  , .fetch 0x056a#32 2, .jalr ra ]

/-- **`fe_cneg_p` (`0x0518`) Exact CT & Separation Spec (Disjoint `outPtr`, `xPtr`).** -/
theorem feCnegP_ct {outPtr xPtr ra : BitVec 32} {oldWs xs : List (BitVec 32)}
    {neg : Bool} {R : Mem 32 → Prop}
    (hoAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8) (hxLen : xs.length = 8)
    (hxLt : evalWords32 xs < p256)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = outPtr) (ha1 : rf0.get .a1 = xPtr)
    (ha2 : rf0.get .a2 = if neg then 1#32 else 0#32) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ WordsAt xPtr xs ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCurveImg 0x0518#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ res : List (BitVec 32), res.length = 8 ∧
          evalWords32 res = feCnegP (evalWords32 xs) neg ∧
          (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt xPtr xs ⋆ R)) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ feCnegPLeak outPtr xPtr ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0518#32 0⟩, tr0⟩ := by
  match oldWs, xs, holdLen, hxLen with
  | [w0, w1, w2, w3, w4, w5, w6, w7], [x0, x1, x2, x3, x4, x5, x6, x7], _, _ =>
    rw [wordsAt8_unfold, wordsAt8_unfold] at hmem
    have hfit : (0x0518#32 : BitVec 32).toNat + 4 * sharedCurveWords.length ≤ 2 ^ 32 := by
      rw [sharedCurveWords_length]; decide
    have hbodyChk : checkStraightLineBlock Config.rv32imc sharedCurveImg 0x0518#32
        (pcAt 0x0518#32 0) feCnegPBody = true :=
      checkStraightLineBlock_of_halfStream (h0 := 0) hfit (by decide)
        (by simpa only [List.drop_zero] using checkHalfInsnStream_append_left feCnegP_stream_ok)
    have hretFd : fetchDecode Config.rv32imc sharedCurveImg 0x0518#32 (pcAt 0x0518#32 0x52) =
        some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
      fetchDecode_of_halfStream_single (h0 := 41) hfit (by decide) feCnegPRet_chk
    let flag : BitVec 32 := if neg then 1#32 else 0#32
    let m := 0#32 - flag
    let o0 := x0 ^^^ m; let o1 := x1 ^^^ m; let o2 := x2 ^^^ m
    let o3 := (x3 ^^^ m) + flag
    let c4 : BitVec 32 := if o3.ult flag then 1#32 else 0#32
    let o4 := (x4 ^^^ m) + c4
    let c5 : BitVec 32 := if o4.ult c4 then 1#32 else 0#32
    let o5 := (x5 ^^^ m) + c5
    let c6 : BitVec 32 := if o5.ult c5 then 1#32 else 0#32
    let k6 := c6 + flag
    let o6 := (x6 ^^^ m) + k6
    let c7 : BitVec 32 := if o6.ult k6 then 1#32 else 0#32
    let k7 := flag - c7
    let o7 := (x7 ^^^ m) - k7
    have haO : ∀ j, j % 4 = 0 → isAligned .W32 (outPtr + BitVec.ofNat 32 j) = true :=
      fun j hj => isAligned_w32_add hoAl j hj
    have haX : ∀ j, j % 4 = 0 → isAligned .W32 (xPtr + BitVec.ofNat 32 j) = true :=
      fun j hj => isAligned_w32_add hxAl j hj
    have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0518#32 0x52 ∧
        (st.ms.data.dmem =⋆ WordsAt outPtr [o0, o1, o2, o3, o4, o5, o6, o7] ⋆
          WordsAt xPtr [x0, x1, x2, x3, x4, x5, x6, x7] ⋆ R) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ (feCnegPLeak outPtr xPtr ra).take 52) ?_) ?_
    · unfold feCnegPBody
      refine sl_sub (v := m) (by rw [RegFile.get_x0, ha2]) fun r1 hr1 => ?_
      have hx0a : r1.get .a1 + (0 : Int64).toBitVec.setWidth 32 = xPtr := by
        rw [hr1]; rget_simp; rw [ha1, h0Eq]
      refine sl_lw (v := x0) (by rw [hx0a]; ecancel) (by rw [hx0a]; exact hxAl) fun r2 hr2 => ?_
      refine sl_xor (v := o0) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
      have ho0a : r3.get .a0 + (0 : Int64).toBitVec.setWidth 32 = outPtr := by
        rw [hr3, hr2, hr1]; rget_simp; rw [ha0, h0Eq]
      refine sl_sw (old := UInt32.ofBitVec w0) (by rw [ho0a]; ecancel)
        (by rw [ho0a]; exact hoAl) fun d1 hd1 => ?_
      rw [ho0a, show r3.get .a3 = o0 by rw [hr3]; rget_simp] at hd1
      have hx1a : r3.get .a1 + (4 : Int64).toBitVec.setWidth 32 = xPtr + 4#32 := by
        rw [hr3, hr2, hr1]; rget_simp; rw [ha1]; rfl
      refine sl_lw (v := x1) (by rw [hx1a]; ecancel)
        (by rw [hx1a]; exact haX 4 (by decide)) fun r4 hr4 => ?_
      refine sl_xor (v := o1) (by rw [hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r5 hr5 => ?_
      have ho1a : r5.get .a0 + (4 : Int64).toBitVec.setWidth 32 = outPtr + 4#32 := by
        rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
      refine sl_sw (old := UInt32.ofBitVec w1) (by rw [ho1a]; ecancel)
        (by rw [ho1a]; exact haO 4 (by decide)) fun d2 hd2 => ?_
      rw [ho1a, show r5.get .a3 = o1 by rw [hr5]; rget_simp] at hd2
      have hr5k : r5.get .a0 = outPtr ∧ r5.get .a1 = xPtr ∧ r5.get .a2 = flag ∧
          r5.get .s0 = m ∧ r5.get .sp = rf0.get .sp ∧ r5.get .ra = ra := by
        rw [hr5, hr4, hr3, hr2, hr1]; rget_simp
        exact ⟨ha0, ha1, ha2, trivial, trivial, hra⟩
      clear hr1 hr2 hr3 hr4 hr5
      have hx2a : r5.get .a1 + (8 : Int64).toBitVec.setWidth 32 = xPtr + 8#32 := by
        rw [hr5k.2.1]; rfl
      refine sl_lw (v := x2) (by rw [hx2a]; ecancel)
        (by rw [hx2a]; exact haX 8 (by decide)) fun r6 hr6 => ?_
      refine sl_xor (v := o2) (by rw [hr6]; rget_simp; rw [hr5k.2.2.2.1]) fun r7 hr7 => ?_
      have ho2a : r7.get .a0 + (8 : Int64).toBitVec.setWidth 32 = outPtr + 8#32 := by
        rw [hr7, hr6]; rget_simp; rw [hr5k.1]; rfl
      refine sl_sw (old := UInt32.ofBitVec w2) (by rw [ho2a]; ecancel)
        (by rw [ho2a]; exact haO 8 (by decide)) fun d3 hd3 => ?_
      rw [ho2a, show r7.get .a3 = o2 by rw [hr7]; rget_simp] at hd3
      have hx3a : r7.get .a1 + (12 : Int64).toBitVec.setWidth 32 = xPtr + 12#32 := by
        rw [hr7, hr6]; rget_simp; rw [hr5k.2.1]; rfl
      refine sl_lw (v := x3) (by rw [hx3a]; ecancel)
        (by rw [hx3a]; exact haX 12 (by decide)) fun r8 hr8 => ?_
      refine sl_xor (v := x3 ^^^ m)
        (by rw [hr8, hr7, hr6]; rget_simp; rw [hr5k.2.2.2.1]) fun r9 hr9 => ?_
      refine sl_add (v := o3)
        (by rw [hr9, hr8, hr7, hr6]; rget_simp; rw [hr5k.2.2.1]) fun r10 hr10 => ?_
      have ho3a : r10.get .a0 + (12 : Int64).toBitVec.setWidth 32 = outPtr + 12#32 := by
        rw [hr10, hr9, hr8, hr7, hr6]; rget_simp; rw [hr5k.1]; rfl
      refine sl_sw (old := UInt32.ofBitVec w3) (by rw [ho3a]; ecancel)
        (by rw [ho3a]; exact haO 12 (by decide)) fun d4 hd4 => ?_
      rw [ho3a, show r10.get .a3 = o3 by rw [hr10]; rget_simp] at hd4
      have hr10k : r10.get .a0 = outPtr ∧ r10.get .a1 = xPtr ∧ r10.get .a2 = flag ∧
          r10.get .s0 = m ∧ r10.get .a3 = o3 ∧ r10.get .sp = rf0.get .sp ∧ r10.get .ra = ra := by
        rw [hr10, hr9, hr8, hr7, hr6]; rget_simp
        exact ⟨hr5k.1, hr5k.2.1, hr5k.2.2.1, hr5k.2.2.2.1, trivial, hr5k.2.2.2.2.1, hr5k.2.2.2.2.2⟩
      clear hr6 hr7 hr8 hr9 hr10 hr5k
      have hx4a : r10.get .a1 + (16 : Int64).toBitVec.setWidth 32 = xPtr + 16#32 := by
        rw [hr10k.2.1]; rfl
      refine sl_lw (v := x4) (by rw [hx4a]; ecancel)
        (by rw [hx4a]; exact haX 16 (by decide)) fun r11 hr11 => ?_
      refine sl_sltu (v := c4)
        (by rw [hr11]; rget_simp; rw [hr10k.2.2.2.2.1, hr10k.2.2.1]) fun r12 hr12 => ?_
      refine sl_xor (v := x4 ^^^ m)
        (by rw [hr12, hr11]; rget_simp; rw [hr10k.2.2.2.1]) fun r13 hr13 => ?_
      refine sl_add (v := o4) (by rw [hr13, hr12]; rget_simp; rfl) fun r14 hr14 => ?_
      have ho4a : r14.get .a0 + (16 : Int64).toBitVec.setWidth 32 = outPtr + 16#32 := by
        rw [hr14, hr13, hr12, hr11]; rget_simp; rw [hr10k.1]; rfl
      refine sl_sw (old := UInt32.ofBitVec w4) (by rw [ho4a]; ecancel)
        (by rw [ho4a]; exact haO 16 (by decide)) fun d5 hd5 => ?_
      rw [ho4a, show r14.get .a5 = o4 by rw [hr14]; rget_simp] at hd5
      have hx5a : r14.get .a1 + (20 : Int64).toBitVec.setWidth 32 = xPtr + 20#32 := by
        rw [hr14, hr13, hr12, hr11]; rget_simp; rw [hr10k.2.1]; rfl
      refine sl_lw (v := x5) (by rw [hx5a]; ecancel)
        (by rw [hx5a]; exact haX 20 (by decide)) fun r15 hr15 => ?_
      refine sl_sltu (v := c5) (by rw [hr15, hr14, hr13, hr12]; rget_simp; rfl) fun r16 hr16 => ?_
      refine sl_xor (v := x5 ^^^ m)
        (by
          rw [hr16, hr15, hr14, hr13, hr12, hr11]; rget_simp; rw [hr10k.2.2.2.1]) fun r17 hr17 => ?_
      refine sl_add (v := o5) (by rw [hr17, hr16]; rget_simp; rfl) fun r18 hr18 => ?_
      have ho5a : r18.get .a0 + (20 : Int64).toBitVec.setWidth 32 = outPtr + 20#32 := by
        rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11]; rget_simp; rw [hr10k.1]; rfl
      refine sl_sw (old := UInt32.ofBitVec w5) (by rw [ho5a]; ecancel)
        (by rw [ho5a]; exact haO 20 (by decide)) fun d6 hd6 => ?_
      rw [ho5a, show r18.get .a3 = o5 by rw [hr18]; rget_simp] at hd6
      have hr18k : r18.get .a0 = outPtr ∧ r18.get .a1 = xPtr ∧ r18.get .a2 = flag ∧
          r18.get .s0 = m ∧ r18.get .a3 = o5 ∧ r18.get .a4 = c5 ∧
          r18.get .sp = rf0.get .sp ∧ r18.get .ra = ra := by
        rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11]; rget_simp
        exact ⟨hr10k.1, hr10k.2.1, hr10k.2.2.1, hr10k.2.2.2.1, trivial, trivial,
          hr10k.2.2.2.2.2.1, hr10k.2.2.2.2.2.2⟩
      clear hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr10k
      have hx6a : r18.get .a1 + (24 : Int64).toBitVec.setWidth 32 = xPtr + 24#32 := by
        rw [hr18k.2.1]; rfl
      refine sl_lw (v := x6) (by rw [hx6a]; ecancel)
        (by rw [hx6a]; exact haX 24 (by decide)) fun r19 hr19 => ?_
      refine sl_sltu (v := c6)
        (by rw [hr19]; rget_simp; rw [hr18k.2.2.2.2.1, hr18k.2.2.2.2.2.1]) fun r20 hr20 => ?_
      refine sl_add (v := k6) (by rw [hr20, hr19]; rget_simp; rw [hr18k.2.2.1]) fun r21 hr21 => ?_
      refine sl_xor (v := x6 ^^^ m)
        (by rw [hr21, hr20, hr19]; rget_simp; rw [hr18k.2.2.2.1]) fun r22 hr22 => ?_
      refine sl_add (v := o6) (by rw [hr22, hr21]; rget_simp; rfl) fun r23 hr23 => ?_
      have ho6a : r23.get .a0 + (24 : Int64).toBitVec.setWidth 32 = outPtr + 24#32 := by
        rw [hr23, hr22, hr21, hr20, hr19]; rget_simp; rw [hr18k.1]; rfl
      refine sl_sw (old := UInt32.ofBitVec w6) (by rw [ho6a]; ecancel)
        (by rw [ho6a]; exact haO 24 (by decide)) fun d7 hd7 => ?_
      rw [ho6a, show r23.get .a5 = o6 by rw [hr23]; rget_simp] at hd7
      refine sl_sltu (v := c7) (by rw [hr23, hr22, hr21]; rget_simp; rfl) fun r24 hr24 => ?_
      have hx7a : r24.get .a1 + (28 : Int64).toBitVec.setWidth 32 = xPtr + 28#32 := by
        rw [hr24, hr23, hr22, hr21, hr20, hr19]; rget_simp; rw [hr18k.2.1]; rfl
      refine sl_lw (v := x7) (by rw [hx7a]; ecancel)
        (by rw [hx7a]; exact haX 28 (by decide)) fun r25 hr25 => ?_
      refine sl_sub (v := k7)
        (by
          rw [hr25, hr24, hr23, hr22, hr21, hr20,
            hr19]; rget_simp; rw [hr18k.2.2.1]) fun r26 hr26 => ?_
      refine sl_xor (v := x7 ^^^ m)
        (by
          rw [hr26, hr25, hr24, hr23, hr22, hr21, hr20,
            hr19]; rget_simp; rw [hr18k.2.2.2.1]) fun r27 hr27 => ?_
      refine sl_sub (v := o7) (by rw [hr27, hr26]; rget_simp; rfl) fun r28 hr28 => ?_
      have ho7a : r28.get .a0 + (28 : Int64).toBitVec.setWidth 32 = outPtr + 28#32 := by
        rw [hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20,
          hr19]; rget_simp; rw [hr18k.1]; rfl
      refine sl_sw (old := UInt32.ofBitVec w7) (by rw [ho7a]; ecancel)
        (by rw [ho7a]; exact haO 28 (by decide)) fun d8 hd8 => ?_
      rw [ho7a, show r28.get .a3 = o7 by rw [hr28]; rget_simp] at hd8
      refine execStraightLineCT_nil ⟨rfl, ?_,
        (by
          rw [hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20,
            hr19]; rget_simp; exact hr18k.1),
        (by
          rw [hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20,
            hr19]; rget_simp; exact hr18k.2.2.2.2.2.2.1),
        (by
          rw [hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20,
            hr19]; rget_simp; exact hr18k.2.2.2.2.2.2.2), ?_⟩
      · rw [wordsAt8_unfold, wordsAt8_unfold]; ecancel
      · rw [hx0a, ho0a, hx1a, ho1a, hx2a, ho2a, hx3a, ho3a, hx4a, ho4a, hx5a, ho5a, hx6a, ho6a,
            hx7a, ho7a]
        simp only [feCnegPLeak, List.take, List.append_assoc, List.cons_append, List.nil_append]
        rfl
    · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ha0F, hspF, hraF, htrF⟩
      exact byteStepCT_jr_done hretFd hraF hraEven
        ⟨rfl, ⟨[o0, o1, o2, o3, o4, o5, o6, o7], rfl,
          evalWords32_feCnegPWords x0 x1 x2 x3 x4 x5 x6 x7 neg hxLt, hdF⟩, ha0F, hspF, hraF, by
            dsimp only at htrF ⊢; rw [htrF]
            simp only [feCnegPLeak, List.take, List.append_assoc, List.cons_append, List.nil_append]
            rfl⟩

/-! ## 5. Exact `byteStepCT` & `CoreIoExec` Specs for `lut8_cneg` (`0x056c`) -/

/-- Leakage trace of 1 iteration of `lut8CopyBody` + `bnez`. -/
noncomputable def lut8CopyLeak (o x : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [ .fetch 0x0572#32 2, .load x .W32, .fetch 0x0574#32 2, .store o .W32
  , .fetch 0x0576#32 2, .load (x + 4#32) .W32, .fetch 0x0578#32 2, .store (o + 4#32) .W32
  , .fetch 0x057a#32 2, .load (x + 8#32) .W32, .fetch 0x057c#32 2, .store (o + 8#32) .W32
  , .fetch 0x057e#32 2, .load (x + 12#32) .W32, .fetch 0x0580#32 2, .store (o + 12#32) .W32
  , .fetch 0x0582#32 2, .fetch 0x0584#32 2, .fetch 0x0586#32 2, .fetch 0x0588#32 2, .branch taken ]

/-- Full leakage trace of `lut8_cneg(dst64, tbl512, idx, t2)` returning to `ra`. -/
noncomputable def lut8CnegLeak (dst tbl : BitVec 32) (idx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  let entry := tbl + BitVec.ofNat 32 (64 * idx)
  [ .fetch 0x056c#32 2, .fetch 0x056e#32 2, .fetch 0x0570#32 2 ] ++
  lut8CopyLeak dst entry true ++
  lut8CopyLeak (dst + 16#32) (entry + 16#32) false ++
  [ .fetch 0x058a#32 4, .fetch 0x058e#32 2, .jump ] ++
  feCnegPLeak (dst + 32#32) (entry + 32#32) ra

private theorem lut8CopyIter_ct {o x : BitVec 32} {cnt : Nat}
    {w0 w1 w2 w3 v0 v1 v2 v3 : BitVec 32} {R : Mem 32 → Prop}
    (hoAl : isAligned .W32 o = true) (hxAl : isAligned .W32 x = true)
    (hcnt : cnt = 1 ∨ cnt = 2)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = o) (ha1 : rf0.get .a1 = x) (ha4 : rf0.get .a4 = BitVec.ofNat 32 cnt)
    (hmem : dm0 =⋆
      Eq ((UInt32.ofBitVec w0).At o) ⋆ Eq ((UInt32.ofBitVec w1).At (o + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (o + 8#32)) ⋆ Eq ((UInt32.ofBitVec w3).At (o + 12#32)) ⋆
      Eq ((UInt32.ofBitVec v0).At x) ⋆ Eq ((UInt32.ofBitVec v1).At (x + 4#32)) ⋆
      Eq ((UInt32.ofBitVec v2).At (x + 8#32)) ⋆ Eq ((UInt32.ofBitVec v3).At (x + 12#32)) ⋆ R) :
    let taken := decide (cnt - 1 ≠ 0)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCurveImg 0x0518#32)
      (fun st =>
        st.ms.pc = (if taken then pcAt 0x0518#32 0x5a else pcAt 0x0518#32 0x72) ∧
        (st.ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec v0).At o) ⋆ Eq ((UInt32.ofBitVec v1).At (o + 4#32)) ⋆
          Eq ((UInt32.ofBitVec v2).At (o + 8#32)) ⋆ Eq ((UInt32.ofBitVec v3).At (o + 12#32)) ⋆
          Eq ((UInt32.ofBitVec v0).At x) ⋆ Eq ((UInt32.ofBitVec v1).At (x + 4#32)) ⋆
          Eq ((UInt32.ofBitVec v2).At (x + 8#32)) ⋆ Eq ((UInt32.ofBitVec v3).At (x + 12#32)) ⋆ R) ∧
        st.ms.data.regs.get .a0 = o + 16#32 ∧ st.ms.data.regs.get .a1 = x + 16#32 ∧
        st.ms.data.regs.get .a4 = BitVec.ofNat 32 (cnt - 1) ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = rf0.get .ra ∧
        st.leak = tr0 ++ lut8CopyLeak o x taken)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0518#32 0x5a⟩, tr0⟩ := by
  have hfit : (0x0518#32 : BitVec 32).toNat + 4 * sharedCurveWords.length ≤ 2 ^ 32 := by
    rw [sharedCurveWords_length]; decide
  have hbodyChk : checkStraightLineBlock Config.rv32imc sharedCurveImg 0x0518#32
      (pcAt 0x0518#32 0x5a) lut8CopyBody = true :=
    checkStraightLineBlock_of_halfStream (h0 := 45) hfit (by decide) lut8Copy_chk
  have hbneFd : fetchDecode Config.rv32imc sharedCurveImg 0x0518#32 (pcAt 0x0518#32 0x70) =
      some (2, ⟨.BNE .a4 .x0 (.int64 (-22))⟩) :=
    fetchDecode_of_halfStream_single (h0 := 56) hfit (by decide) lut8Bne_chk
  have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0518#32 0x70 ∧
      (st.ms.data.dmem =⋆
        Eq ((UInt32.ofBitVec v0).At o) ⋆ Eq ((UInt32.ofBitVec v1).At (o + 4#32)) ⋆
        Eq ((UInt32.ofBitVec v2).At (o + 8#32)) ⋆ Eq ((UInt32.ofBitVec v3).At (o + 12#32)) ⋆
        Eq ((UInt32.ofBitVec v0).At x) ⋆ Eq ((UInt32.ofBitVec v1).At (x + 4#32)) ⋆
        Eq ((UInt32.ofBitVec v2).At (x + 8#32)) ⋆ Eq ((UInt32.ofBitVec v3).At (x + 12#32)) ⋆ R) ∧
      st.ms.data.regs.get .a0 = o + 16#32 ∧ st.ms.data.regs.get .a1 = x + 16#32 ∧
      st.ms.data.regs.get .a4 = BitVec.ofNat 32 (cnt - 1) ∧
      st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
      st.ms.data.regs.get .ra = rf0.get .ra ∧
      st.leak = tr0 ++ (lut8CopyLeak o x true).take 19) ?_) ?_
  · unfold lut8CopyBody
    have hx0 : rf0.get .a1 + (0 : Int64).toBitVec.setWidth 32 = x := by rw [ha1, h0Eq]
    refine sl_lw (v := v0) (by rw [hx0]; ecancel) (by rw [hx0]; exact hxAl) fun r1 hr1 => ?_
    have ho0 : r1.get .a0 + (0 : Int64).toBitVec.setWidth 32 = o := by
      rw [hr1]; rget_simp; rw [ha0,
      h0Eq]
    refine sl_sw (old := UInt32.ofBitVec w0) (by rw [ho0]; ecancel)
      (by rw [ho0]; exact hoAl) fun d1 hd1 => ?_
    rw [ho0, show r1.get .a3 = v0 by rw [hr1]; rget_simp] at hd1
    have hx1 : r1.get .a1 + (4 : Int64).toBitVec.setWidth 32 = x + 4#32 := by
      rw [hr1]; rget_simp; rw [ha1]; rfl
    refine sl_lw (v := v1) (by rw [hx1]; ecancel)
      (by rw [hx1]; exact isAligned_w32_add hxAl 4 (by decide)) fun r2 hr2 => ?_
    have ho1 : r2.get .a0 + (4 : Int64).toBitVec.setWidth 32 = o + 4#32 := by
      rw [hr2, hr1]; rget_simp; rw [ha0]; rfl
    refine sl_sw (old := UInt32.ofBitVec w1) (by rw [ho1]; ecancel)
      (by rw [ho1]; exact isAligned_w32_add hoAl 4 (by decide)) fun d2 hd2 => ?_
    rw [ho1, show r2.get .a3 = v1 by rw [hr2]; rget_simp] at hd2
    have hx2 : r2.get .a1 + (8 : Int64).toBitVec.setWidth 32 = x + 8#32 := by
      rw [hr2, hr1]; rget_simp; rw [ha1]; rfl
    refine sl_lw (v := v2) (by rw [hx2]; ecancel)
      (by rw [hx2]; exact isAligned_w32_add hxAl 8 (by decide)) fun r3 hr3 => ?_
    have ho2 : r3.get .a0 + (8 : Int64).toBitVec.setWidth 32 = o + 8#32 := by
      rw [hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
    refine sl_sw (old := UInt32.ofBitVec w2) (by rw [ho2]; ecancel)
      (by rw [ho2]; exact isAligned_w32_add hoAl 8 (by decide)) fun d3 hd3 => ?_
    rw [ho2, show r3.get .a3 = v2 by rw [hr3]; rget_simp] at hd3
    have hx3 : r3.get .a1 + (12 : Int64).toBitVec.setWidth 32 = x + 12#32 := by
      rw [hr3, hr2, hr1]; rget_simp; rw [ha1]; rfl
    refine sl_lw (v := v3) (by rw [hx3]; ecancel)
      (by rw [hx3]; exact isAligned_w32_add hxAl 12 (by decide)) fun r4 hr4 => ?_
    have ho3 : r4.get .a0 + (12 : Int64).toBitVec.setWidth 32 = o + 12#32 := by
      rw [hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl
    refine sl_sw (old := UInt32.ofBitVec w3) (by rw [ho3]; ecancel)
      (by rw [ho3]; exact isAligned_w32_add hoAl 12 (by decide)) fun d4 hd4 => ?_
    rw [ho3, show r4.get .a3 = v3 by rw [hr4]; rget_simp] at hd4
    refine sl_addi (v := o + 16#32)
      (by rw [hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl) fun r5 hr5 => ?_
    refine sl_addi (v := x + 16#32)
      (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha1]; rfl) fun r6 hr6 => ?_
    have hdec : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (cnt - 1) := by
      rcases hcnt with rfl | rfl <;> decide
    refine sl_addi (v := BitVec.ofNat 32 (cnt - 1))
      (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha4]; exact hdec) fun r7 hr7 => ?_
    refine execStraightLineCT_nil ⟨rfl, (by ecancel),
      (by rw [hr7, hr6, hr5]; rget_simp),
      (by rw [hr7, hr6]; rget_simp),
      (by rw [hr7]; rget_simp),
      (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
      (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
      (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp), ?_⟩
    rw [hx0, ho0, hx1, ho1, hx2, ho2, hx3, ho3]
    simp only [lut8CopyLeak, List.take, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ha0F, ha1F, ha4F, ht2F, hspF, hraF, htrF⟩
    refine byteStepCT_bne_step hbneFd (tgtOff := 0x5a) (by decide) (by decide) ?_
    have htk : (dF.regs.get .a4 != dF.regs.get .x0) = decide (cnt - 1 ≠ 0) := by
      rw [ha4F, RegFile.get_x0]; rcases hcnt with rfl | rfl <;> decide
    dsimp only; rw [htk]
    refine .done _ ⟨rfl, hdF, ha0F, ha1F, ha4F, ht2F, hspF, hraF, ?_⟩
    dsimp only at htrF ⊢; rw [htrF]
    rcases hcnt with rfl | rfl <;>
      (simp only [lut8CopyLeak, List.take, List.append_assoc, List.cons_append,
        List.nil_append]; rfl)

/-- **`lut8_cneg` (`0x056c`) Exact CT & Separation Spec:**
Copies `tbl[idx].x` to `dst` and writes `feCnegP tbl[idx].y (t2.getLsbD 0)` to `dst + 32`. -/
theorem lut8Cneg_ct {dst tbl ra negMask : BitVec 32} {idx : Nat}
    {oldX oldY tx ty : List (BitVec 32)} {R : Mem 32 → Prop}
    (hdAl : isAligned .W32 dst = true) (htAl : isAligned .W32 tbl = true)
    (hraEven : ra.getLsbD 0 = false) (hidx : idx < 8)
    (hoX : oldX.length = 8) (hoY : oldY.length = 8)
    (htX : tx.length = 8) (htY : ty.length = 8)
    (htyLt : evalWords32 ty < p256)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = dst) (ha1 : rf0.get .a1 = tbl)
    (ha2 : rf0.get .a2 = BitVec.ofNat 32 idx) (ht2 : rf0.get .t2 = negMask)
    (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt dst oldX ⋆ WordsAt (dst + 32#32) oldY ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) tx ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ty ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCurveImg 0x0518#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ resY : List (BitVec 32), resY.length = 8 ∧
          evalWords32 resY = feCnegP (evalWords32 ty) (negMask.getLsbD 0) ∧
          (st.ms.data.dmem =⋆ WordsAt dst tx ⋆ WordsAt (dst + 32#32) resY ⋆
            WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) tx ⋆
            WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ty ⋆ R)) ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ lut8CnegLeak dst tbl idx ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0518#32 0x54⟩, tr0⟩ := by
  match oldX, tx, hoX, htX with
  | [ox0, ox1, ox2, ox3, ox4, ox5, ox6, ox7], [tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7], _, _ =>
    let entry := tbl + BitVec.ofNat 32 (64 * idx)
    change dm0 =⋆ WordsAt dst [ox0, ox1, ox2, ox3, ox4, ox5, ox6, ox7] ⋆
      WordsAt (dst + 32#32) oldY ⋆
      WordsAt entry [tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7] ⋆ WordsAt (entry + 32#32) ty ⋆
        R at hmem
    have hfit : (0x0518#32 : BitVec 32).toNat + 4 * sharedCurveWords.length ≤ 2 ^ 32 := by
      rw [sharedCurveWords_length]; decide
    have hinitChk : checkStraightLineBlock Config.rv32imc sharedCurveImg 0x0518#32
        (pcAt 0x0518#32 0x54) lut8InitBody = true :=
      checkStraightLineBlock_of_halfStream (h0 := 42) hfit (by decide) lut8Init_chk
    have hpostChk : checkStraightLineBlock Config.rv32imc sharedCurveImg 0x0518#32
        (pcAt 0x0518#32 0x72) [(4, ⟨.ANDI .a2 .t2 (.int64 1)⟩)] = true :=
      checkStraightLineBlock_of_halfStream (h0 := 57) hfit (by decide) lut8Post_chk
    have hjFd : fetchDecode Config.rv32imc sharedCurveImg 0x0518#32 (pcAt 0x0518#32 0x76) =
        some (2, ⟨.JAL .x0 (.int64 (-118))⟩) :=
      fetchDecode_of_halfStream_single (h0 := 59) hfit (by decide) lut8Jump_chk
    have hsh6 : BitVec.ofNat 32 idx <<< 6 = BitVec.ofNat 32 (64 * idx) := by
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have heAl : isAligned .W32 entry = true := isAligned_w32_add htAl (64 * idx) (by omega)
    have hAdd20 : ∀ p : BitVec 32, p + 16#32 + 4#32 = p + 20#32 := fun p =>
      by rw [BitVec.add_assoc]; rfl
    have hAdd24 : ∀ p : BitVec 32, p + 16#32 + 8#32 = p + 24#32 := fun p =>
      by rw [BitVec.add_assoc]; rfl
    have hAdd28 : ∀ p : BitVec 32, p + 16#32 + 12#32 = p + 28#32 := fun p =>
      by rw [BitVec.add_assoc]; rfl
    have hAdd32 : ∀ p : BitVec 32, p + 16#32 + 16#32 = p + 32#32 := fun p =>
      by rw [BitVec.add_assoc]; rfl
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hinitChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0518#32 0x5a ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .a1 = entry ∧
        st.ms.data.regs.get .a4 = 2#32 ∧ st.ms.data.regs.get .t2 = negMask ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ [.fetch 0x056c#32 2, .fetch 0x056e#32 2, .fetch 0x0570#32 2]) ?_) ?_
    · unfold lut8InitBody
      refine sl_slli (by decide) (v := BitVec.ofNat 32 (64 * idx))
        (by rw [ha2]; exact hsh6) fun r1 hr1 => ?_
      refine sl_add (v := entry) (by rw [hr1]; rget_simp; rw [ha1]) fun r2 hr2 => ?_
      refine sl_addi (v := 2#32) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr3, hr2, hr1]; rget_simp; exact ha0),
        (by rw [hr3, hr2]; rget_simp),
        (by rw [hr3]; rget_simp),
        (by rw [hr3, hr2, hr1]; rget_simp; exact ht2),
        (by rw [hr3, hr2, hr1]; rget_simp),
        (by rw [hr3, hr2, hr1]; rget_simp; exact hra),
        by simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hdm1, ha0_1, ha1_1, ha4_1, ht2_1, hsp_1, hra_1,
        htr1⟩
      subst hdm1
      rw [wordsAt8_unfold, wordsAt8_unfold] at hmem
      refine eventually_trans _ _ _ _
        (lut8CopyIter_ct hdAl heAl (Or.inr rfl) rf1 dm1 cs1 tr1 ha0_1 ha1_1 ha4_1
          (R := Eq ((UInt32.ofBitVec ox4).At (dst + 16#32)) ⋆
            Eq ((UInt32.ofBitVec ox5).At (dst + 20#32)) ⋆
            Eq ((UInt32.ofBitVec ox6).At (dst + 24#32)) ⋆
              Eq ((UInt32.ofBitVec ox7).At (dst + 28#32)) ⋆
            Eq (([] : List UInt8).At (dst + 32#32)) ⋆
            Eq ((UInt32.ofBitVec tx4).At (entry + 16#32)) ⋆
              Eq ((UInt32.ofBitVec tx5).At (entry + 20#32)) ⋆
            Eq ((UInt32.ofBitVec tx6).At (entry + 24#32)) ⋆
              Eq ((UInt32.ofBitVec tx7).At (entry + 28#32)) ⋆
            Eq (([] : List UInt8).At (entry + 32#32)) ⋆
            WordsAt (dst + 32#32) oldY ⋆ WordsAt (entry + 32#32) ty ⋆ R)
          (by ecancel)) ?_
      rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨hpc2, hmem2, ha0_2, ha1_2, ha4_2, ht2_2, hsp_2, hra_2,
        htr2⟩
      dsimp only at hpc2 hmem2 ha0_2 ha1_2 ha4_2 ht2_2 hsp_2 hra_2 htr2
      subst hpc2
      refine eventually_trans _ _ _ _
        (lut8CopyIter_ct (isAligned_w32_add hdAl 16 (by decide))
          (isAligned_w32_add heAl 16 (by decide)) (Or.inl rfl) rf2 dm2 cs2 tr2
          ha0_2 ha1_2 ha4_2
          (R := Eq ((UInt32.ofBitVec tx0).At dst) ⋆ Eq ((UInt32.ofBitVec tx1).At (dst + 4#32)) ⋆
            Eq ((UInt32.ofBitVec tx2).At (dst + 8#32)) ⋆
              Eq ((UInt32.ofBitVec tx3).At (dst + 12#32)) ⋆
            Eq (([] : List UInt8).At (dst + 32#32)) ⋆
            Eq ((UInt32.ofBitVec tx0).At entry) ⋆ Eq ((UInt32.ofBitVec tx1).At (entry + 4#32)) ⋆
            Eq ((UInt32.ofBitVec tx2).At (entry + 8#32)) ⋆
              Eq ((UInt32.ofBitVec tx3).At (entry + 12#32)) ⋆
            Eq (([] : List UInt8).At (entry + 32#32)) ⋆
            WordsAt (dst + 32#32) oldY ⋆ WordsAt (entry + 32#32) ty ⋆ R)
          (by
            rw [hAdd20 dst, hAdd24 dst, hAdd28 dst, hAdd20 entry, hAdd24 entry,
              hAdd28 entry]; ecancel)) ?_
      rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩ ⟨hpc3, hmem3, ha0_3, ha1_3, _, ht2_3, hsp_3, hra_3, htr3⟩
      dsimp only at hpc3 hmem3 ha0_3 ha1_3 ht2_3 hsp_3 hra_3 htr3
      subst hpc3
      rw [hAdd32 dst] at ha0_3
      rw [hAdd32 entry] at ha1_3
      have hdm3 : dm3 =⋆ WordsAt (dst + 32#32) oldY ⋆ WordsAt (entry + 32#32) ty ⋆
          (WordsAt dst [tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7] ⋆
            WordsAt entry [tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7] ⋆ R) := by
        rw [wordsAt8_unfold, wordsAt8_unfold]
        rw [hAdd20 dst, hAdd24 dst, hAdd28 dst, hAdd20 entry, hAdd24 entry, hAdd28 entry] at hmem3
        ecancel
      have handi : negMask &&& (1 : Int64).toBitVec.setWidth 32 =
          if negMask.getLsbD 0 then 1#32 else 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl]
        cases i with
        | zero => cases negMask.getLsbD 0 <;> decide
        | succ k =>
          have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
            simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
            rw [Nat.div_eq_of_lt (by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
              omega)]
            rfl
          rw [h1, Bool.and_false]
          cases negMask.getLsbD 0
          · simp [BitVec.getLsbD_zero]
          · exact h1.symm
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpostChk
        (Q := fun st =>
          st.ms.pc = pcAt 0x0518#32 0x76 ∧ st.ms.data.dmem = dm3 ∧
          st.ms.data.regs.get .a0 = dst + 32#32 ∧ st.ms.data.regs.get .a1 = entry + 32#32 ∧
          st.ms.data.regs.get .a2 = (if negMask.getLsbD 0 then 1#32 else 0#32) ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
          st.leak = tr3 ++ [.fetch 0x058a#32 4]) ?_) ?_
      · refine sl_andi (v := if negMask.getLsbD 0 then 1#32 else 0#32)
          (by rw [ht2_3, ht2_2, ht2_1]; exact handi) fun r4 hr4 => ?_
        refine execStraightLineCT_nil ⟨rfl, rfl,
          (by rw [hr4]; rget_simp; exact ha0_3),
          (by rw [hr4]; rget_simp; exact ha1_3),
          (by rw [hr4]; rget_simp),
          (by rw [hr4]; rget_simp; rw [hsp_3, hsp_2, hsp_1]),
          (by rw [hr4]; rget_simp; rw [hra_3, hra_2, hra_1]), rfl⟩
      · rintro ⟨⟨⟨rf4, dm4, cs4⟩, pc4⟩, tr4⟩ ⟨rfl, hdm4, ha0_4, ha1_4, ha2_4, hsp_4, hra_4, htr4⟩
        subst hdm4
        refine byteStepCT_jal_step hjFd (tgtOff := 0) (by decide) (by decide) ?_
        rw [RegFile.set_x0]
        refine eventually_trans _ _ _ _
          (feCnegP_ct (isAligned_w32_add hdAl 32 (by decide))
            (isAligned_w32_add heAl 32 (by decide)) hraEven hoY htY htyLt
            rf4 dm4 cs4 _ ha0_4 ha1_4 ha2_4 hra_4 hdm3) ?_
        rintro stF ⟨hpcF, ⟨resY, hrl, hre, hrm⟩, _, hspF, hraF, htrF⟩
        refine .done _ ⟨hpcF, ⟨resY, hrl, hre, by
          change stF.ms.data.dmem =⋆ WordsAt dst [tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7] ⋆
            WordsAt (dst + 32#32) resY ⋆
            WordsAt entry [tx0, tx1, tx2, tx3, tx4, tx5, tx6, tx7] ⋆
            WordsAt (entry + 32#32) ty ⋆ R
          ecancel⟩, hsp_4 ▸ hspF, hraF, ?_⟩
        dsimp only at htrF htr4 htr3 htr2 htr1 ⊢
        rw [htrF, htr4, htr3, htr2, htr1]
        simp only [lut8CnegLeak, entry, List.append_assoc, List.cons_append, List.nil_append]
        rfl

/-- Constant PC trace of `lut8_cneg` (independent of `idx`, `negMask`, and table values!). -/
noncomputable def lut8CnegPcs : List (BitVec 32) :=
  fetchPcsOfLeak (lut8CnegLeak 0#32 0#32 0 0#32)

theorem fetchPcsOfLeak_lut8CnegLeak (dst tbl : BitVec 32) (idx : Nat) (ra : BitVec 32) :
    fetchPcsOfLeak (lut8CnegLeak dst tbl idx ra) = lut8CnegPcs := by
  simp only [lut8CnegPcs, lut8CnegLeak, lut8CopyLeak, feCnegPLeak, fetchPcsOfLeak,
    List.cons_append, List.nil_append]

theorem lut8CnegLeak_fetchPure (dst tbl : BitVec 32) (idx : Nat) (ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (lut8CnegLeak dst tbl idx ra),
      BioFetchPureAt sharedCurveImg 0x0518#32 pc := by
  have hfit : (0x0518#32 : BitVec 32).toNat + 4 * sharedCurveWords.length ≤ 2 ^ 32 := by
    rw [sharedCurveWords_length]; decide
  have h1 := bioFetchPureAt_of_halfStream (h0 := 0) hfit (by decide)
    (by simpa only [List.drop_zero] using feCnegP_stream_ok)
  have h2 := bioFetchPureAt_of_halfStream (h0 := 42) hfit (by decide) lut8_stream_ok
  intro pc hm
  simp only [lut8CnegLeak, fetchPcsOfLeak_append, List.mem_append] at hm
  rcases hm with (((hI | hC1) | hC2) | hP) | hF
  · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl <;> exact h2 _ (by decide)
  · simp only [lut8CopyLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hC1
    rcases hC1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact h2 _ (by decide)
  · simp only [lut8CopyLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hC2
    rcases hC2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact h2 _ (by decide)
  · simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> exact h2 _ (by decide)
  · simp only [feCnegPLeak, fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact h1 _ (by decide)

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `lut8_cneg` (`0x056c`).** -/
theorem lut8Cneg_io {cid : CoreId} {img : ByteArray} {dst tbl ra negMask : BitVec 32} {idx : Nat}
    {oldX oldY tx ty : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hsub : SubImageAt img sharedCurveImg 0#32 0x0518#32)
    (hrel₀ : BioKrakenRelScratch cid img 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x0518#32 0x54)
    (hdAl : isAligned .W32 dst = true) (htAl : isAligned .W32 tbl = true)
    (hraEven : ra.getLsbD 0 = false) (hidx : idx < 8)
    (hoX : oldX.length = 8) (hoY : oldY.length = 8)
    (htX : tx.length = 8) (htY : ty.length = 8)
    (htyLt : evalWords32 ty < p256)
    (ha0 : ks₀.data.regs.get .a0 = dst) (ha1 : ks₀.data.regs.get .a1 = tbl)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 idx) (ht2 : ks₀.data.regs.get .t2 = negMask)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt dst oldX ⋆ WordsAt (dst + 32#32) oldY ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) tx ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ty ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (resY : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = lut8CnegPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] lut8CnegPcs) ∧
      BioKrakenRelScratch cid img 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      resY.length = 8 ∧
      evalWords32 resY = feCnegP (evalWords32 ty) (negMask.getLsbD 0) ∧
      (ks'.data.dmem =⋆ WordsAt dst tx ⋆ WordsAt (dst + 32#32) resY ⋆
        WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) tx ⋆
        WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ty ⋆ R) ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hev := lut8Cneg_ct hdAl htAl hraEven hidx hoX hoY htX htY htyLt
    ks₀.data.regs ks₀.data.dmem ks₀.data.csrs [] ha0 ha1 ha2 ht2 hra hmem
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x0518#32 0x54⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ resY : List (BitVec 32), resY.length = 8 ∧
      evalWords32 resY = feCnegP (evalWords32 ty) (negMask.getLsbD 0) ∧
      (ms.data.dmem =⋆ WordsAt dst tx ⋆ WordsAt (dst + 32#32) resY ⋆
        WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) tx ⋆
        WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ty ⋆ R)) ∧
    ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧
    ms.data.regs.get .ra = ra ∧
    L = lut8CnegLeak dst tbl idx ra
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCurveImg 0x0518#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt sharedCurveImg 0x0518#32 pc) ∧ P st.ms L)
      ⟨ks₀, []⟩ :=
    eventually_trans _ _ _ _ hev fun st h => .done _
      ⟨lut8CnegLeak dst tbl idx ra, h.2.2.2.2, lut8CnegLeak_fetchPure dst tbl idx ra,
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl⟩⟩
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', ⟨resY, hrl, hre, hrm⟩, hsp', hra', rfl⟩,
    hdom', hoff'⟩ := coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [fetchPcsOfLeak_lut8CnegLeak] at hExec
  exact ⟨core', shared', ks', resY, hExec, hrel', hpc', hrl, hre, hrm, hsp', hra', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
