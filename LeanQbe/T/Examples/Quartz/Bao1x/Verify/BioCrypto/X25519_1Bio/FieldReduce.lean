/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Shared 512-to-256 Bit Field Reduction `.Lreduce512` (`X25519_1Bio.FieldReduce`)

Kernel-verified machine-code specification over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for `.Lreduce512` (`0x0cb0`), shared by `fe_mul` and `fe_sqr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private Helpers & Arithmetic Lemmas -/

private theorem i64_38_w32 : (38 : Int64).toBitVec.setWidth 32 = 38#32 := rfl
private theorem i64_48_w32 : (48 : Int64).toBitVec.setWidth 32 = 48#32 := rfl

private theorem readWords_8_eq (im : Imem) (b : BitVec 32) :
    readWords im b 8 =
      [im.readWord (b.extractLsb' 2 10), im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10), im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10), im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10), im.readWord ((b + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem readWords_12_eq (im : Imem) (b : BitVec 32) :
    readWords im b 12 =
      [im.readWord (b.extractLsb' 2 10), im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10), im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10), im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10), im.readWord ((b + 28#32).extractLsb' 2 10),
       im.readWord ((b + 32#32).extractLsb' 2 10), im.readWord ((b + 36#32).extractLsb' 2 10),
       im.readWord ((b + 40#32).extractLsb' 2 10), im.readWord ((b + 44#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]
  rfl

private theorem red_top_arith (t7 t15 : BitVec 32) :
    let pLo := t15 * 38#32
    let pHi := Kraken.RISCV.rvMulhu t15 38#32
    let a4 := t7 + pLo
    let c0 : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
    let top := ((pHi + c0) <<< 1) + a4.ushiftRight 31
    let a2 := (a4 <<< 1).ushiftRight 1
    let cInit := top * 19#32
    top.toNat ≤ 77 ∧ cInit.toNat = 19 * top.toNat ∧ a2.toNat < 2 ^ 31 ∧
    a2.toNat + 2 ^ 31 * top.toNat = t7.toNat + 38 * t15.toNat := by
  intro pLo pHi a4 c0 top a2 cInit
  have hmul : pLo.toNat + 2 ^ 32 * pHi.toNat = t15.toNat * 38 := by
    have := bv32_mul_mulhu_eq t15 38#32
    rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at this
    exact this
  have hc0 : a4.toNat + 2 ^ 32 * c0.toNat = t7.toNat + pLo.toNat := by
    rw [show c0.toNat = if a4.ult pLo then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq t7 pLo
  have ht15 := t15.isLt
  have ha4Lt := a4.isLt
  have hsr := bv32_srli31_toNat a4
  have hst : a2.toNat = a4.toNat % 2 ^ 31 := bv32_strip_top_toNat a4
  have hc0Le : c0.toNat ≤ 1 := by
    rw [show c0.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hhi : (pHi + c0).toNat = pHi.toNat + c0.toNat := by
    rw [BitVec.toNat_add]
    omega
  have htop : top.toNat = 2 * (pHi + c0).toNat + a4.toNat / 2 ^ 31 := by
    dsimp only [top]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsr]
    omega
  have htopLe : top.toNat ≤ 77 := by omega
  have hcInit : cInit.toNat = 19 * top.toNat := by
    simp only [cInit, BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  omega

private theorem red_combine_arith
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 t12 t13 t14 t15 : Nat)
    (o0 o1 o2 o3 o4 o5 o6 o7 a2 top cInit k1 k2 k3 k4 k5 k6 k7 : Nat)
    (hcInit : cInit = 19 * top) (htop : a2 + 2 ^ 31 * top = w7 + 38 * t15)
    (h0 : o0 + 2 ^ 32 * k1 = w0 + 38 * w8 + cInit)
    (h1 : o1 + 2 ^ 32 * k2 = w1 + 38 * w9 + k1)
    (h2 : o2 + 2 ^ 32 * k3 = w2 + 38 * w10 + k2)
    (h3 : o3 + 2 ^ 32 * k4 = w3 + 38 * w11 + k3)
    (h4 : o4 + 2 ^ 32 * k5 = w4 + 38 * t12 + k4)
    (h5 : o5 + 2 ^ 32 * k6 = w5 + 38 * t13 + k5)
    (h6 : o6 + 2 ^ 32 * k7 = w6 + 38 * t14 + k6)
    (h7 : o7 = a2 + k7) :
    (o0 + 2 ^ 32 *
      (o1 + 2 ^ 32 *
        (o2 + 2 ^ 32 * (o3 + 2 ^ 32 * (o4 + 2 ^ 32 * (o5 + 2 ^ 32 * (o6 + 2 ^ 32 * o7))))))) +
      top * (2 ^ 255 - 19) =
    (w0 + 2 ^ 32 *
      (w1 + 2 ^ 32 *
        (w2 + 2 ^ 32 * (w3 + 2 ^ 32 * (w4 + 2 ^ 32 * (w5 + 2 ^ 32 * (w6 + 2 ^ 32 * w7))))))) +
      38 * (w8 + 2 ^ 32 *
        (w9 + 2 ^ 32 *
          (w10 + 2 ^ 32 *
            (w11 + 2 ^ 32 * (t12 + 2 ^ 32 * (t13 + 2 ^ 32 * (t14 + 2 ^ 32 * t15))))))) := by
  omega

private theorem red_full_mod (lo hi out top : Nat) (h : out + top * p25519 = lo + 38 * hi) :
    out % p25519 = (lo + 2 ^ 256 * hi) % p25519 := by
  rw [show 2 ^ 256 = 2 * p25519 + 38 by decide, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p25519]
  rw [show lo + (2 * (hi * p25519) + 38 * hi) = out + (top + 2 * hi) * p25519 by
    rw [Nat.add_mul, Nat.mul_assoc]; omega, Nat.add_mul_mod_self_right]

private theorem red_step_arith (lo hi cin : BitVec 32) :
    let a5 := hi * 38#32 + cin
    let out := lo + a5
    let cout := (if a5.ult cin then 1#32 else 0#32) + Kraken.RISCV.rvMulhu hi 38#32 +
      (if out.ult a5 then 1#32 else 0#32)
    cout.toNat ≤ 39 ∧ out.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  intro a5 out cout
  have hmul : (hi * 38#32).toNat + 2 ^ 32 * (Kraken.RISCV.rvMulhu hi 38#32).toNat = hi.toNat * 38 :=
    by
    have := bv32_mul_mulhu_eq hi 38#32
    rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at this
    exact this
  have hhiLt := hi.isLt
  let b1 : BitVec 32 := if a5.ult cin then 1#32 else 0#32
  let b2 : BitVec 32 := if out.ult a5 then 1#32 else 0#32
  have hc1 : a5.toNat + 2 ^ 32 * b1.toNat = (hi * 38#32).toNat + cin.toNat := by
    rw [show b1.toNat = if a5.ult cin then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq (hi * 38#32) cin
  have hc2 : out.toNat + 2 ^ 32 * b2.toNat = lo.toNat + a5.toNat := by
    rw [show b2.toNat = if out.ult a5 then 1 else 0 from ite_bv1_toNat _]
    exact bv32_add_carry_eq lo a5
  have h1 : b1.toNat ≤ 1 := by
    rw [show b1.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have h2 : b2.toNat ≤ 1 := by
    rw [show b2.toNat = _ from ite_bv1_toNat _]
    split <;> omega
  have hcout : cout.toNat = b1.toNat + (Kraken.RISCV.rvMulhu hi 38#32).toNat + b2.toNat := by
    change (b1 + Kraken.RISCV.rvMulhu hi 38#32 + b2).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  omega

/-! ## Decoded Straight-Line Blocks for `.Lreduce512` (`0x0cb0..0x0dac`) -/

private noncomputable def redTop1Ops : List (Nat × MiniOp × Nat) :=
  [(3248, .imm .addi .x8 .x0 38, 4), (3252, .bin .mul .x15 .x5 .x8, 4),
   (3256, .bin .mulhu .x5 .x5 .x8, 4), (3260, .lw .x14 .x2 28, 2),
   (3262, .bin .add .x14 .x14 .x15, 2), (3264, .bin .sltu .x7 .x14 .x15, 4),
   (3268, .bin .add .x5 .x5 .x7, 2), (3270, .imm .slli .x5 .x5 1, 2)]

private noncomputable def redTop2Ops : List (Nat × MiniOp × Nat) :=
  [(3272, .imm .srli .x13 .x14 31, 4), (3276, .imm .slli .x14 .x14 1, 2),
   (3278, .imm .addi .x15 .x0 19, 2), (3280, .bin .add .x5 .x5 .x13, 2),
   (3282, .imm .srli .x14 .x14 1, 2), (3284, .bin .mul .x5 .x5 .x15, 4),
   (3288, .bin .add .x12 .x0 .x14, 2)]

private noncomputable def redMemOps (isA : Bool) (pc offLo offHi : Nat) :
    List (Nat × MiniOp × Nat) :=
  if isA then
    [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .lw .x14 .x2 (Int64.ofNat offLo), 2),
     (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
     (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
     (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
     (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
     (pc + 28, .sw .x14 .x10 (Int64.ofNat offLo), 2)]
  else
    [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
     (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 (Int64.ofNat offLo), 2),
     (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
     (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 (Int64.ofNat offLo), 2),
     (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
     (pc + 28, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redRegOps (pc offLo : Nat) (hiReg : Kraken.RISCV.Reg) :
    List (Nat × MiniOp × Nat) :=
  [(pc, .lw .x14 .x2 (Int64.ofNat offLo), 2), (pc + 2, .bin .mul .x15 hiReg .x8, 4),
   (pc + 6, .bin .mulhu .x9 hiReg .x8, 4), (pc + 10, .bin .add .x15 .x15 .x5, 2),
   (pc + 12, .bin .add .x14 .x14 .x15, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
   (pc + 18, .bin .sltu .x15 .x14 .x15, 4), (pc + 22, .bin .add .x5 .x5 .x9, 2),
   (pc + 24, .bin .add .x5 .x5 .x15, 2), (pc + 26, .sw .x14 .x10 (Int64.ofNat offLo), 2)]

private noncomputable def redEpiOps : List (Nat × MiniOp × Nat) :=
  [(3494, .bin .add .x12 .x12 .x5, 2), (3496, .sw .x12 .x10 28, 2),
   (3498, .imm .addi .x2 .x2 48, 2)]

private theorem redTop1_dec : decodeSLBlock 0xcb0 8 = some redTop1Ops := by decide
private theorem redTop2_dec : decodeSLBlock 0xcc8 7 = some redTop2Ops := by decide
private theorem redS0_dec : decodeSLBlock 0xcda 11 = some (redMemOps false 3290 0 32) := by decide
private theorem redS1_dec : decodeSLBlock 0xcf8 11 = some (redMemOps true 3320 4 36) := by decide
private theorem redS2_dec : decodeSLBlock 0xd16 11 = some (redMemOps false 3350 8 40) := by decide
private theorem redS3_dec : decodeSLBlock 0xd34 11 = some (redMemOps true 3380 12 44) := by decide
private theorem redS4_dec : decodeSLBlock 0xd52 10 = some (redRegOps 3410 16 .x3) := by decide
private theorem redS5_dec : decodeSLBlock 0xd6e 10 = some (redRegOps 3438 20 .x27) := by decide
private theorem redS6_dec : decodeSLBlock 0xd8a 10 = some (redRegOps 3466 24 .x6) := by decide
private theorem redEpi_dec : decodeSLBlock 0xda6 3 = some redEpiOps := by decide

@[expose] public section

def reduce512PCs : List (BitVec 32) :=
  [0x0cb0#32, 0x0cb4#32, 0x0cb8#32, 0x0cbc#32, 0x0cbe#32, 0x0cc0#32, 0x0cc4#32, 0x0cc6#32,
   0x0cc8#32, 0x0ccc#32, 0x0cce#32, 0x0cd0#32, 0x0cd2#32, 0x0cd4#32, 0x0cd8#32,
   0x0cda#32, 0x0cdc#32, 0x0ce0#32, 0x0ce4#32, 0x0ce6#32, 0x0ce8#32, 0x0cec#32, 0x0cee#32,
   0x0cf0#32, 0x0cf4#32, 0x0cf6#32,
   0x0cf8#32, 0x0cfa#32, 0x0cfc#32, 0x0d00#32, 0x0d04#32, 0x0d06#32, 0x0d08#32, 0x0d0c#32,
   0x0d10#32, 0x0d12#32, 0x0d14#32,
   0x0d16#32, 0x0d18#32, 0x0d1c#32, 0x0d20#32, 0x0d22#32, 0x0d24#32, 0x0d28#32, 0x0d2a#32,
   0x0d2c#32, 0x0d30#32, 0x0d32#32,
   0x0d34#32, 0x0d36#32, 0x0d38#32, 0x0d3c#32, 0x0d40#32, 0x0d42#32, 0x0d44#32, 0x0d48#32,
   0x0d4c#32, 0x0d4e#32, 0x0d50#32,
   0x0d52#32, 0x0d54#32, 0x0d58#32, 0x0d5c#32, 0x0d5e#32, 0x0d60#32, 0x0d64#32, 0x0d68#32,
   0x0d6a#32, 0x0d6c#32,
   0x0d6e#32, 0x0d70#32, 0x0d74#32, 0x0d78#32, 0x0d7a#32, 0x0d7c#32, 0x0d80#32, 0x0d84#32,
   0x0d86#32, 0x0d88#32,
   0x0d8a#32, 0x0d8c#32, 0x0d90#32, 0x0d94#32, 0x0d96#32, 0x0d98#32, 0x0d9c#32, 0x0da0#32,
   0x0da2#32, 0x0da4#32,
   0x0da6#32, 0x0da8#32, 0x0daa#32, 0x0dac#32]

end

/-! ## Unified Per-Step Execution Helpers -/

private theorem red_step_mem (isA : Bool) {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13}
    {pc offLo offHi : Nat} {pcNext : BitVec 32}
    (hdec : decodeSLBlock pc 11 = some (redMemOps isA pc offLo offHi))
    (hpcN : BitVec.ofNat 32 pc + 30#32 = pcNext)
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hoffHi : (Int64.ofNat offHi).toBitVec.setWidth 32 = BitVec.ofNat 32 offHi)
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : isLocalWordAddr (sp + BitVec.ofNat 32 offLo))
    (hspHi : isLocalWordAddr (sp + BitVec.ofNat 32 offHi))
    (hout : isStackAddr (out + BitVec.ofNat 32 offLo)) :
    let lo := im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    let hi := im0.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)
    ∃ x7' x9' x13' x14' x15' o cout,
      let im' := im0.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      BioExecPCs ((redMemOps isA pc offLo offHi).map fun t => BitVec.ofNat 32 t.1)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨pcNext, ⟨x1, sp, t12, x4, cout, t14, x7', 38#32, x9', out, x11, a2, x13', x14', x15'⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      cout.toNat ≤ 39 ∧ o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  cases isA <;> (
    simp only [redMemOps, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
        gm, t13, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    obtain ⟨hex, hld, hfr, _,
      _⟩ := bioExecPCs_of_slBlock 11 pc _ cIn shIn hdec hload rfl rfl rfl (by
      sl_dsimp [cIn, shIn]
      rw [hoffLo, hoffHi]
      first
        | exact ⟨hspHi, hspLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, hout, trivial⟩
        | exact ⟨hspHi, trivial, trivial, hspLo, trivial, trivial, trivial, hout, trivial, trivial,
            trivial, trivial⟩)
    sl_dsimp [cIn, shIn] at hex hld hfr
    simp only [v4_get0, v4_set0, hoffLo, hoffHi] at hex hld hfr
    have hpcEq : BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 +
        2#32 + 2#32 + 2#32 = pcNext ∧
        BitVec.ofNat 32 pc + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
        2#32 + 2#32 = pcNext :=
      ⟨by simp only [bv32_add_assoc_const]; exact hpcN,
       by simp only [bv32_add_assoc_const]
          exact hpcN⟩
    try rw [hpcEq.1] at hex
    try rw [hpcEq.2] at hex
    have har := red_step_arith (im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10))
      (im0.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)) cin
    exact ⟨_, _, _, _, _, _, _, hex, hld, ⟨rfl, hfr⟩, har.1, har.2⟩)

private theorem red_step_reg {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13}
    {pc offLo : Nat} {hiReg : Kraken.RISCV.Reg} {hiVal pcNext : BitVec 32}
    (hdec : decodeSLBlock pc 10 = some (redRegOps pc offLo hiReg))
    (hpcN : BitVec.ofNat 32 pc + 28#32 = pcNext)
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hhiReg : (hiReg = .x3 ∧ hiVal = t12) ∨ (hiReg = .x27 ∧ hiVal = t13) ∨
      (hiReg = .x6 ∧ hiVal = t14))
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hspLo : isLocalWordAddr (sp + BitVec.ofNat 32 offLo))
    (hout : isStackAddr (out + BitVec.ofNat 32 offLo)) :
    let lo := im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    ∃ x7' x9' x13' x14' x15' o cout,
      let im' := im0.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      BioExecPCs ((redRegOps pc offLo hiReg).map fun t => BitVec.ofNat 32 t.1)
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨pcNext, ⟨x1, sp, t12, x4, cout, t14, x7', 38#32, x9', out, x11, a2, x13', x14', x15'⟩,
          gm, t13, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      cout.toNat ≤ 39 ∧
      o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hiVal.toNat + cin.toNat := by
  rcases hhiReg with ⟨rfl, hval⟩ | ⟨rfl, hval⟩ | ⟨rfl, hval⟩ <;> (
    rw [hval]
    let cIn : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
        gm, t13, false, none⟩
    let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
    obtain ⟨hex, hld, hfr, _, _⟩ := bioExecPCs_of_slBlock 10 pc _ cIn shIn hdec hload rfl rfl rfl
      (by
        sl_dsimp [cIn, shIn, redRegOps]
        rw [hoffLo]
        exact ⟨hspLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hout,
          trivial⟩)
    sl_dsimp [cIn, shIn, redRegOps] at hex hld hfr
    simp only [v4_get0, v4_set0, hoffLo] at hex hld hfr
    have hpcEq : BitVec.ofNat 32 pc + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 +
        2#32 + 2#32 = pcNext := by
          simp only [bv32_add_assoc_const]
          exact hpcN
    rw [hpcEq] at hex
    have har := red_step_arith (im0.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10))
      hiVal cin
    rw [hval] at har
    exact ⟨_, _, _, _, _, _, _, hex, hld, ⟨rfl, hfr⟩, har.1, har.2⟩)

/-! ## Public Specification of `.Lreduce512` (`0x0cb0`) -/

@[expose] public section

/--
Machine-code specification of `.Lreduce512` (`0x0cb0`), shared by `fe_mul` and `fe_sqr`:
reduces any 16-word 512-bit value (`t[0..11]` at `0..44(sp)` and `t[12..15]` in `gp, x27, t1, t0`)
modulo `p25519 = 2^255 - 19` into `0..28(out)` (disjoint from `[sp, sp+48)`), restores `sp += 48`,
and returns to `ra`.
-/
theorem reduce512_spec {c : BioCoreState} {sh : BioSharedState} {sp out : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0cb0#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F10 ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F10 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat) :
    ∃ c' sh',
      BioExecPCs reduce512PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp + 48#32 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (out.toNat / 4) (out.toNat / 4 + 8) ∧
      let T16 := readWords (sh.imems.get 0) sp 12 ++
        [c.regs.X3, c.eventMask, c.regs.X6, c.regs.X5]
      limbs32Val (readWords (sh'.imems.get 0) out 8) % p25519 = limbs32Val T16 % p25519 := by
  rcases c with ⟨pc0, ⟨x1, x2, t12, x4, t15, t14, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm,
    t13, tr, pw⟩
  rcases sh with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc hsp ha0
  subst tr pw pc0 x2 x10
  have hspPre : ∀ k : Nat, (hk : k < 48 := by decide) → (hka : k % 4 = 0 := by rfl) →
      isLocalWordAddr (sp + BitVec.ofNat 32 k) := fun k hk hka => by
    have := addr_add_toNat (a := sp) (k := k) (by omega)
    exact ⟨by omega, by omega⟩
  have hoPre : ∀ k : Nat, (hk : k < 32 := by decide) → (hka : k % 4 = 0 := by rfl) →
      isStackAddr (out + BitVec.ofNat 32 k) := fun k hk hka => by
    have := addr_add_toNat (a := out) (k := k) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hwoIdx : ∀ k : Nat, (hk : k < 32 := by decide) → (hka : k % 4 = 0 := by rfl) →
      ((out + BitVec.ofNat 32 k).extractLsb' 2 10).toNat = out.toNat / 4 + k / 4 := fun k hk hka =>
        by
    have := addr_add_toNat (a := out) (k := k) (by omega)
    rw [addr_wordIdx_toNat (by omega), this]
    omega
  have hspIdx : ∀ m : Nat, (hm : m < 48 := by decide) → (hma : m % 4 = 0 := by rfl) →
      ((sp + BitVec.ofNat 32 m).extractLsb' 2 10).toNat = sp.toNat / 4 + m / 4 := fun m hm hma => by
    have := addr_add_toNat (a := sp) (k := m) (by omega)
    rw [addr_wordIdx_toNat (by omega), this]
    omega
  have hagStep : ∀ (im : Imem) (k : Nat) (v : BitVec 32), (hk : k < 32 := by decide) →
      (hka : k % 4 = 0 := by rfl) →
      imemAgreeOutside im (im.writeWord ((out + BitVec.ofNat 32 k).extractLsb' 2 10) v)
        (out.toNat / 4) (out.toNat / 4 + 8) := fun _ k _ hk hka =>
    imemAgreeOutside_writeWord (by rw [hwoIdx k hk hka]; omega) (by rw [hwoIdx k hk hka]; omega) _
  have hspRead : ∀ {im : Imem}, imemAgreeOutside im0 im (out.toNat / 4) (out.toNat / 4 + 8) →
      ∀ m : Nat, (hm : m < 48 := by decide) → (hma : m % 4 = 0 := by rfl) →
      im.readWord ((sp + BitVec.ofNat 32 m).extractLsb' 2 10) =
        im0.readWord ((sp + BitVec.ofNat 32 m).extractLsb' 2 10) := fun hag m hm hma =>
    hag _ (by rw [hspIdx m hm hma]; omega)
  have hdisjOut : ∀ {k1 k2 : Nat}, (hk1 : k1 < 32 := by decide) → (hk2 : k2 < 32 := by decide) →
      (ha1 : k1 % 4 = 0 := by rfl) → (ha2 : k2 % 4 = 0 := by rfl) → (hne : k1 ≠ k2 := by decide) →
      (out + BitVec.ofNat 32 k2).extractLsb' 2 10 ≠ (out + BitVec.ofNat 32 k1).extractLsb' 2 10 :=
    fun hk1 hk2 ha1 ha2 hne heq => by
      have := congrArg BitVec.toNat heq
      rw [hwoIdx _ hk1 ha1, hwoIdx _ hk2 ha2] at this
      omega
  -- Top fold (8 + 7 insns)
  let cIn : BioCoreState :=
    ⟨0x0cb0#32, ⟨x1, sp, t12, x4, t15, t14, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
      gm, t13, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hexT1, hldT1, hfrT1, _, _⟩ := bioExecPCs_of_slBlock 8 0x0cb0 redTop1Ops cIn shIn
    redTop1_dec hload rfl rfl rfl (by
      sl_dsimp [cIn, shIn, redTop1Ops]
      rw [i64_28_w32]
      exact ⟨trivial, trivial, trivial, hspPre 28, trivial, trivial, trivial, trivial, trivial⟩)
  sl_dsimp [cIn, shIn, redTop1Ops] at hexT1 hldT1 hfrT1
  simp only [v4_get0, i64_38_w32, i64_28_w32, i64_1_nat, BitVec.zero_add] at hexT1 hldT1 hfrT1
  rw [show ((0x0cb0#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) =
    0x0cc8#32 from rfl] at hexT1
  let w7 := im0.readWord ((sp + 28#32).extractLsb' 2 10)
  let pLo := t15 * 38#32
  let pHi := Kraken.RISCV.rvMulhu t15 38#32
  let a4 := w7 + pLo
  let c0b : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
  let cT1 : BioCoreState :=
    ⟨0x0cc8#32,
      ⟨x1, sp, t12, x4, (pHi + c0b) <<< 1, t14, c0b, 38#32, x9, out, x11, x12, x13, a4, pLo⟩,
      gm, t13, false, none⟩
  obtain ⟨hexT2, hldT2, hfrT2, _, _⟩ := bioExecPCs_of_slBlock 7 0x0cc8 redTop2Ops cT1 shIn
    redTop2_dec hldT1 rfl rfl rfl (by repeat constructor)
  sl_dsimp [cT1, shIn, redTop2Ops] at hexT2 hldT2 hfrT2
  simp only [i64_31_nat, i64_1_nat, i64_19_w32, BitVec.zero_add] at hexT2 hldT2 hfrT2
  rw [show ((0x0cc8#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32) =
    0x0cda#32 from rfl] at hexT2
  -- Chain the 7 reduction steps
  obtain ⟨_, _, _, _, _, o0, k1, hexS0, hldS0, hfrS0, _, hs0A⟩ :=
    red_step_mem false (offLo := 0) (offHi := 32) (pcNext := 0x0cf8#32) redS0_dec rfl rfl rfl
      hldT2 (hspPre 0) (hspPre 32) (hoPre 0)
  have hag0 := hagStep im0 0 o0
  obtain ⟨_, _, _, _, _, o1, k2, hexS1, hldS1, hfrS1, _, hs1A⟩ :=
    red_step_mem true (offLo := 4) (offHi := 36) (pcNext := 0x0d16#32) redS1_dec rfl rfl rfl
      hldS0 (hspPre 4) (hspPre 36) (hoPre 4)
  rw [hspRead hag0 4, hspRead hag0 36] at hs1A
  have hag1 := hag0.trans (hagStep _ 4 o1)
  obtain ⟨_, _, _, _, _, o2, k3, hexS2, hldS2, hfrS2, _, hs2A⟩ :=
    red_step_mem false (offLo := 8) (offHi := 40) (pcNext := 0x0d34#32) redS2_dec rfl rfl rfl
      hldS1 (hspPre 8) (hspPre 40) (hoPre 8)
  rw [hspRead hag1 8, hspRead hag1 40] at hs2A
  have hag2 := hag1.trans (hagStep _ 8 o2)
  obtain ⟨_, _, _, _, _, o3, k4, hexS3, hldS3, hfrS3, _, hs3A⟩ :=
    red_step_mem true (offLo := 12) (offHi := 44) (pcNext := 0x0d52#32) redS3_dec rfl rfl rfl
      hldS2 (hspPre 12) (hspPre 44) (hoPre 12)
  rw [hspRead hag2 12, hspRead hag2 44] at hs3A
  have hag3 := hag2.trans (hagStep _ 12 o3)
  obtain ⟨_, _, _, _, _, o4, k5, hexS4, hldS4, hfrS4, _, hs4A⟩ :=
    red_step_reg (offLo := 16) (hiReg := .x3) (hiVal := t12) (pcNext := 0x0d6e#32) redS4_dec rfl
      rfl (Or.inl ⟨rfl, rfl⟩) hldS3 (hspPre 16) (hoPre 16)
  rw [hspRead hag3 16] at hs4A
  have hag4 := hag3.trans (hagStep _ 16 o4)
  obtain ⟨_, _, _, _, _, o5, k6, hexS5, hldS5, hfrS5, _, hs5A⟩ :=
    red_step_reg (offLo := 20) (hiReg := .x27) (hiVal := t13) (pcNext := 0x0d8a#32) redS5_dec rfl
      rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) hldS4 (hspPre 20) (hoPre 20)
  rw [hspRead hag4 20] at hs5A
  have hag5 := hag4.trans (hagStep _ 20 o5)
  -- Epilogue (3 insns + ret)
  obtain ⟨x7s, x9s, x13s, x14s, x15s, o6, k7, hexS6, hldS6, hfrS6, hk7Le, hs6A⟩ :=
    red_step_reg (offLo := 24) (hiReg := .x6) (hiVal := t14) (pcNext := 0x0da6#32) redS6_dec rfl
      rfl (Or.inr (Or.inr ⟨rfl, rfl⟩)) hldS5 (hspPre 24) (hoPre 24)
  rw [hspRead hag5 24] at hs6A
  have hag6 := hag5.trans (hagStep _ 24 o6)
  let cEpi : BioCoreState :=
    ⟨0x0da6#32, ⟨x1, sp, t12, x4, k7, t14, x7s, 38#32, x9s, out, x11,
      (a4 <<< 1).ushiftRight 1, x13s, x14s, x15s⟩, gm, t13, false, none⟩
  let im6 := ((((((im0.writeWord ((out + 0#32).extractLsb' 2 10) o0).writeWord
      ((out + 4#32).extractLsb' 2 10) o1).writeWord
      ((out + 8#32).extractLsb' 2 10) o2).writeWord
      ((out + 12#32).extractLsb' 2 10) o3).writeWord
      ((out + 16#32).extractLsb' 2 10) o4).writeWord
      ((out + 20#32).extractLsb' 2 10) o5).writeWord
      ((out + 24#32).extractLsb' 2 10) o6
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ := bioExecPCs_of_slBlock 3 0x0da6 redEpiOps cEpi
    ⟨fs, gp, ev, fe, ⟨im6, im1, im2, im3⟩, emem, flt, irq⟩
    redEpi_dec hldS6 rfl rfl rfl (by
      sl_dsimp [cEpi, redEpiOps]
      rw [i64_28_w32]
      exact ⟨trivial, hoPre 28, trivial, trivial⟩)
  sl_dsimp [cEpi, redEpiOps] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_28_w32, i64_48_w32] at hexEpi hldEpi hfrEpi
  rw [show ((0x0da6#32 : BitVec 32) + 2#32 + 2#32 + 2#32) = 0x0dac#32 from rfl] at hexEpi
  have hexAll :=
    (((((((((hexT1.trans hexT2).trans hexS0).trans hexS1).trans hexS2).trans hexS3).trans
      hexS4).trans hexS5).trans hexS6).trans hexEpi).trans
      (bioExecPCs_ret0 0x0dac hldEpi rfl rfl rfl)
  rw [show ((((((((([0x0cb0#32, 0x0cb4#32, 0x0cb8#32, 0x0cbc#32, 0x0cbe#32, 0x0cc0#32, 0x0cc4#32,
    0x0cc6#32] ++ [0x0cc8#32, 0x0ccc#32, 0x0cce#32, 0x0cd0#32, 0x0cd2#32, 0x0cd4#32, 0x0cd8#32]) ++
    (redMemOps false 3290 0 32).map fun t => BitVec.ofNat 32 t.1) ++
    (redMemOps true 3320 4 36).map fun t => BitVec.ofNat 32 t.1) ++
    (redMemOps false 3350 8 40).map fun t => BitVec.ofNat 32 t.1) ++
    (redMemOps true 3380 12 44).map fun t => BitVec.ofNat 32 t.1) ++
    (redRegOps 3410 16 .x3).map fun t => BitVec.ofNat 32 t.1) ++
    (redRegOps 3438 20 .x27).map fun t => BitVec.ofNat 32 t.1) ++
    (redRegOps 3466 24 .x6).map fun t => BitVec.ofNat 32 t.1) ++
    [0x0da6#32, 0x0da8#32, 0x0daa#32]) ++ [0x0dac#32] = reduce512PCs from rfl] at hexAll
  refine ⟨_, _, hexAll, hldEpi,
    ⟨rfl, (((((((hfrT1.trans hfrT2).trans hfrS0.2).trans hfrS1.2).trans hfrS2.2).trans
      hfrS3.2).trans hfrS4.2).trans hfrS5.2).trans (hfrS6.2.trans hfrEpi)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag6.trans (hagStep _ 28 _), ?_⟩
  dsimp only [v4_get0]
  rw [readWords_8_eq, readWords_12_eq]
  let o7 := (a4 <<< 1).ushiftRight 1 + k7
  let imF := im6.writeWord ((out + 28#32).extractLsb' 2 10) o7
  have hOutList :
      [imF.readWord (out.extractLsb' 2 10), imF.readWord ((out + 4#32).extractLsb' 2 10),
       imF.readWord ((out + 8#32).extractLsb' 2 10), imF.readWord ((out + 12#32).extractLsb' 2 10),
       imF.readWord ((out + 16#32).extractLsb' 2 10), imF.readWord ((out + 20#32).extractLsb' 2 10),
       imF.readWord ((out + 24#32).extractLsb' 2 10),
         imF.readWord ((out + 28#32).extractLsb' 2 10)] =
      [o0, o1, o2, o3, o4, o5, o6, o7] := by
    simp only [imF, im6, WordMem.readWord_writeWord_same, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show out.extractLsb' 2 10 = (out + 0#32).extractLsb' 2 10 by simp]
      repeat rw [WordMem.readWord_writeWord_ne _ hdisjOut]
      exact WordMem.readWord_writeWord_same _ _ _
    all_goals
      repeat rw [WordMem.readWord_writeWord_ne _ hdisjOut]
      exact WordMem.readWord_writeWord_same _ _ _
  change limbs32Val
      [imF.readWord (out.extractLsb' 2 10), imF.readWord ((out + 4#32).extractLsb' 2 10),
       imF.readWord ((out + 8#32).extractLsb' 2 10), imF.readWord ((out + 12#32).extractLsb' 2 10),
       imF.readWord ((out + 16#32).extractLsb' 2 10), imF.readWord ((out + 20#32).extractLsb' 2 10),
       imF.readWord ((out + 24#32).extractLsb' 2 10),
         imF.readWord ((out + 28#32).extractLsb' 2 10)] %
      p25519 = _
  rw [hOutList]
  have htopA := red_top_arith w7 t15
  have ho7Nat : o7.toNat = ((a4 <<< 1).ushiftRight 1).toNat + k7.toNat := by
    have : ((a4 <<< 1).ushiftRight 1).toNat < 2 ^ 31 := htopA.2.2.1
    dsimp only [o7]
    rw [BitVec.toNat_add]
    omega
  let r (k : BitVec 32) := im0.readWord ((sp + k).extractLsb' 2 10)
  have hT16 :
      limbs32Val ([im0.readWord (sp.extractLsb' 2 10), r 4#32, r 8#32, r 12#32, r 16#32, r 20#32,
          r 24#32, r 28#32, r 32#32, r 36#32, r 40#32, r 44#32] ++ [t12, t13, t14, t15]) =
        limbs32Val [im0.readWord (sp.extractLsb' 2 10), r 4#32, r 8#32, r 12#32, r 16#32, r 20#32,
          r 24#32, r 28#32] +
        2 ^ 256 * limbs32Val [r 32#32, r 36#32, r 40#32, r 44#32, t12, t13, t14, t15] := by
    rw [show [im0.readWord (sp.extractLsb' 2 10), r 4#32, r 8#32, r 12#32, r 16#32, r 20#32,
          r 24#32, r 28#32, r 32#32, r 36#32, r 40#32, r 44#32] ++ [t12, t13, t14, t15] =
        [im0.readWord (sp.extractLsb' 2 10), r 4#32, r 8#32, r 12#32, r 16#32, r 20#32, r 24#32,
          r 28#32] ++ [r 32#32, r 36#32, r 40#32, r 44#32, t12, t13, t14, t15] from rfl,
      limbs32Val_append]
    rfl
  rw [hT16]
  refine red_full_mod _ _ _ (((pHi + c0b) <<< 1 + a4.ushiftRight 31).toNat) ?_
  rw [show p25519 = 2 ^ 255 - 19 from rfl]
  simp only [limbs32Val, Nat.mul_zero, Nat.add_zero]
  rw [BitVec.add_zero] at hs0A
  exact red_combine_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    htopA.2.1 htopA.2.2.2 hs0A hs1A hs2A hs3A hs4A hs5A hs6A ho7Nat

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
