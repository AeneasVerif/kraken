/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23MixedStep
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Core 2 Mod-N Montgomery Multiplier & `CoreIoExec` Lifts (`Ecdsa4Bio.Core2ModNMul`)

Verifies `mn2_mac_loop` (`0x06a0`) and `fe_mul_mod_n` (`0x06fc`) in `c2ModNImg`, linking
directly to `P256FieldMath.feMulModN_spec` (`ordMontMul`), and lifts all Core-2 mod-N
subroutines (`csub_n0`, `cneg_n`, `add_mod_n`, `fe_mul_mod_n`) into `SeqCore.CoreIoExec`.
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

/-! ## 1. Pure MAC & CIOS Arithmetic Bridges to `P256FieldMath.feMulModN` -/

/-- Single 32-bit MAC limb: `(lo, hi) = ti + s * bi + cIn`. -/
noncomputable def macLimb (s bi ti cIn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := s * bi
  let hi := rvMulhu s bi
  let t1 := ti + lo
  let k1 : BitVec 32 := if t1.ult lo then 1#32 else 0#32
  let t2 := t1 + cIn
  let k2 : BitVec 32 := if t2.ult cIn then 1#32 else 0#32
  (t2, hi + k1 + k2)

private theorem rvMulhu_mul_spec (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
    omega
  unfold rvMulhu
  simp only [BitVec.toNat_mul, BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hprod,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32)]
  omega

theorem macLimb_spec (s bi ti cIn : BitVec 32) :
    (macLimb s bi ti cIn).1.toNat + 2 ^ 32 * (macLimb s bi ti cIn).2.toNat =
      ti.toNat + s.toNat * bi.toNat + cIn.toNat := by
  dsimp only [macLimb]
  have hmul := rvMulhu_mul_spec s bi
  have ⟨h1, hk1⟩ := u32_add_carry_spec (s * bi) ti
  rw [BitVec.add_comm] at h1 hk1
  have ⟨h2, hk2⟩ := u32_add_carry_spec cIn (ti + s * bi)
  rw [BitVec.add_comm] at h2 hk2
  generalize (if (ti + s * bi).ult (s * bi) then 1#32 else 0#32) = k1 at h1 hk1 ⊢
  generalize (if (ti + s * bi + cIn).ult cIn then 1#32 else 0#32) = k2 at h2 hk2 ⊢
  have hs := s.isLt; have hb := bi.isLt; have ht := ti.isLt; have hc := cIn.isLt
  have hprod : s.toNat * bi.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega)
    (by omega)
  have hhiLt : (rvMulhu s bi).toNat + k1.toNat + k2.toNat < 2 ^ 32 := by omega
  have hadd1 : (rvMulhu s bi + k1).toNat = (rvMulhu s bi).toNat + k1.toNat := by
    rw [BitVec.toNat_add]; omega
  have hadd2 : (rvMulhu s bi + k1 + k2).toNat = (rvMulhu s bi).toNat + k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, hadd1]; omega
  rw [hadd2]; omega

/-- Multi-limb MAC `T + s * B + cIn` returning `(outLimbs, carryOut)`. -/
noncomputable def macWords (s : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32) × BitVec 32
  | ti :: tr, bi :: br, c =>
    let (o, c') := macLimb s bi ti c
    let (or_, cf) := macWords s tr br c'
    (o :: or_, cf)
  | _, _, c => ([], c)

theorem macWords_spec (s : BitVec 32) (n : Nat) :
    ∀ (ts bs : List (BitVec 32)) (c : BitVec 32),
      ts.length = n → bs.length = n →
      (macWords s ts bs c).1.length = n ∧
      evalWords32 (macWords s ts bs c).1 + 2 ^ (32 * n) * (macWords s ts bs c).2.toNat =
        evalWords32 ts + s.toNat * evalWords32 bs + c.toNat := by
  induction n with
  | zero =>
    intro ts bs c ht hb
    cases ts with | cons _ _ => simp at ht | nil =>
    cases bs with | cons _ _ => simp at hb | nil =>
    simp only [macWords, evalWords32_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul, Nat.zero_add]
    exact ⟨trivial, trivial⟩
  | succ k ih =>
    intro ts bs c ht hb
    cases ts with | nil => simp at ht | cons ti tr =>
    cases bs with | nil => simp at hb | cons bi br =>
    have htr : tr.length = k := by simp at ht; omega
    have hbr : br.length = k := by simp at hb; omega
    have h1 := macLimb_spec s bi ti c
    have ⟨hlen, heval⟩ := ih tr br (macLimb s bi ti c).2 htr hbr
    simp only [macWords, List.length_cons, evalWords32_cons]
    refine ⟨by omega, ?_⟩
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    grind

/-! ## 2. Instruction Streams for `mn2_mac_loop` (`0x06a0`) & `fe_mul_mod_n` (`0x06fc`) -/

noncomputable def mn2Half1Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a2, .int64 0⟩⟩), (4, ⟨.MUL .a4 .s0 .a3⟩), (4, ⟨.MULHU .a5 .s0 .a3⟩)
  , (4, ⟨.LW .gp ⟨.s1, .int64 0⟩⟩), (2, ⟨.ADD .gp .gp .a4⟩), (4, ⟨.SLTU .tp .gp .a4⟩)
  , (2, ⟨.ADD .gp .gp .t0⟩), (4, ⟨.SLTU .a3 .gp .t0⟩), (4, ⟨.SW .gp ⟨.a0, .int64 0⟩⟩)
  , (4, ⟨.ADD .t0 .a5 .tp⟩), (2, ⟨.ADD .t0 .t0 .a3⟩), (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩) ]

noncomputable def mn2Half2Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a2, .int64 4⟩⟩), (4, ⟨.MUL .a4 .s0 .a3⟩), (4, ⟨.MULHU .a5 .s0 .a3⟩)
  , (4, ⟨.LW .gp ⟨.s1, .int64 4⟩⟩), (2, ⟨.ADD .gp .gp .a4⟩), (4, ⟨.SLTU .tp .gp .a4⟩)
  , (2, ⟨.ADD .gp .gp .t0⟩), (4, ⟨.SLTU .a3 .gp .t0⟩), (4, ⟨.SW .gp ⟨.a0, .int64 4⟩⟩)
  , (4, ⟨.ADD .t0 .a5 .tp⟩), (2, ⟨.ADD .t0 .t0 .a3⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 8)⟩), (2, ⟨.ADDI .s1 .s1 (.int64 8)⟩)
  , (2, ⟨.ADDI .a2 .a2 (.int64 8)⟩), (2, ⟨.ADDI .x27 .x27 (.int64 (-1))⟩) ]

noncomputable def mn2PreBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-48))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 36⟩⟩)
  , (2, ⟨.SW .a0 ⟨.sp, .int64 40⟩⟩), (2, ⟨.SW .a2 ⟨.sp, .int64 44⟩⟩)
  , (2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .a5 .x0 (.int64 9)⟩) ]

noncomputable def mn2ZeroBody : List (Nat × Instr) :=
  [ (4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩), (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩)
  , (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩) ]

noncomputable def mn2Outer1Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .s0 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a2 ⟨.sp, .int64 44⟩⟩)
  , (2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADD .s1 .x0 .sp⟩)
  , (2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x27 .x0 (.int64 8)⟩) ]

noncomputable def mn2Outer2Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .gp ⟨.sp, .int64 32⟩⟩), (2, ⟨.ADD .gp .gp .t0⟩), (4, ⟨.SLTU .t2 .gp .t0⟩)
  , (2, ⟨.SW .gp ⟨.sp, .int64 32⟩⟩), (2, ⟨.LW .a3 ⟨.sp, .int64 0⟩⟩)
  , (4, ⟨.LUI .a4 (.int64 974860)⟩), (4, ⟨.ADDI .a4 .a4 (.int64 (-945))⟩)
  , (4, ⟨.MUL .s0 .a3 .a4⟩), (2, ⟨.LUI .a2 (.int64 1)⟩), (4, ⟨.ADDI .a2 .a2 (.int64 (-1392))⟩)
  , (2, ⟨.LW .a3 ⟨.a2, .int64 0⟩⟩), (4, ⟨.MUL .a4 .s0 .a3⟩), (4, ⟨.MULHU .t0 .s0 .a3⟩)
  , (2, ⟨.LW .gp ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADD .gp .gp .a4⟩), (4, ⟨.SLTU .tp .gp .a4⟩)
  , (2, ⟨.ADD .t0 .t0 .tp⟩), (2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.ADDI .s1 .sp (.int64 4)⟩)
  , (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (2, ⟨.ADDI .x27 .x0 (.int64 7)⟩) ]

noncomputable def mn2Outer3Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .gp ⟨.sp, .int64 32⟩⟩), (2, ⟨.ADD .gp .gp .t0⟩), (4, ⟨.SLTU .a3 .gp .t0⟩)
  , (2, ⟨.SW .gp ⟨.sp, .int64 28⟩⟩), (2, ⟨.ADD .t2 .t2 .a3⟩), (2, ⟨.SW .t2 ⟨.sp, .int64 32⟩⟩)
  , (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩), (2, ⟨.ADDI .x26 .x26 (.int64 (-1))⟩) ]

noncomputable def mn2CopyInitBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a0 ⟨.sp, .int64 40⟩⟩), (2, ⟨.ADD .a1 .x0 .sp⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩) ]

noncomputable def mn2CopyBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩) ]

noncomputable def mn2EpilBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 36⟩⟩), (2, ⟨.LW .a0 ⟨.sp, .int64 40⟩⟩)
  , (2, ⟨.LW .a1 ⟨.sp, .int64 32⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 48)⟩) ]

theorem c2ModNMul_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop 94)
      (mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body ++
       [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩)] ++
       mn2PreBody ++ mn2ZeroBody ++
       [(2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩), (2, ⟨.ADDI .x26 .x0 (.int64 8)⟩)] ++
       mn2Outer1Body ++ [(2, ⟨.JAL .ra (.int64 (-128))⟩)] ++
       mn2Outer2Body ++ [(2, ⟨.JAL .ra (.int64 (-188))⟩)] ++
       mn2Outer3Body ++ [(4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩)] ++
       mn2CopyInitBody ++ mn2CopyBody ++ [(2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩)] ++
       mn2EpilBody ++ [(2, ⟨.JAL .x0 (.int64 (-356))⟩)]) = true := by decide +kernel

private theorem c2ModNMul_slice {h0 : Nat} {pre mid post : List (Nat × Instr)}
    (hall : checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop 94) (pre ++ mid ++
      post) = true)
    (hh0 : 94 + pre.foldl (fun acc p => acc + p.1 / 2) 0 = h0) :
    checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop h0) mid = true := by
  have hr := checkHalfInsnStream_append_right (b1 := pre) (b2 := mid ++ post)
    (by simpa [List.append_assoc] using hall)
  rw [List.drop_drop, hh0] at hr
  exact checkHalfInsnStream_append_left hr

/-! ## 3. `mn2_mac_loop` (`0x06a0`) CT Spec (Both `n = 8` In-Place & `n = 7` Shifted!) -/

private theorem bv32_add_neg1_succ'' (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
      BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

private theorem bv32_ofNat_ne_zero''' {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2] at this; omega

/-- Constant PC trace of `mn2_mac_loop` for `n` limbs (`1 ≤ n ≤ 8`). -/
noncomputable def mn2MacPcs : Nat → List (BitVec 32)
  | 0 => []
  | 1 =>
    [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
    , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32, 0x06c6#32, 0x06fa#32 ]
  | 2 =>
    [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
    , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32, 0x06c6#32
    , 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
    , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
    , 0x06f0#32, 0x06f2#32, 0x06f4#32, 0x06f6#32, 0x06fa#32 ]
  | k + 3 =>
    [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
    , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32, 0x06c6#32
    , 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
    , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
    , 0x06f0#32, 0x06f2#32, 0x06f4#32, 0x06f6#32 ] ++ mn2MacPcs (k + 1)

/-- Single 11-insn MAC step helper for `mn2Half1Body` (offset 0) & `mn2Half2Body` (offset 4). -/
private theorem mn2Step_sl {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off : Nat} {tr : LeakTrace 32} {imm : Int64}
    {dst srcT bPtr s bi ti oldW cIn : BitVec 32} {F Rb : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (ha0 : rf.get .a0 = dst) (hs1 : rf.get .s1 = srcT) (ha2 : rf.get .a2 = bPtr)
    (hs0 : rf.get .s0 = s) (ht0 : rf.get .t0 = cIn)
    (hbM : dm =⋆ Eq ((UInt32.ofBitVec bi).At (bPtr + imm.toBitVec.setWidth 32)) ⋆ Rb)
    (htM : ∃ Rt, dm =⋆ Eq ((UInt32.ofBitVec ti).At (srcT + imm.toBitVec.setWidth 32)) ⋆ Rt)
    (hoM : dm =⋆ Eq ((UInt32.ofBitVec oldW).At (dst + imm.toBitVec.setWidth 32)) ⋆ F)
    (hbAl : isAligned .W32 (bPtr + imm.toBitVec.setWidth 32) = true)
    (htAl : isAligned .W32 (srcT + imm.toBitVec.setWidth 32) = true)
    (hoAl : isAligned .W32 (dst + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ (rf' : RegFile 32) (dm' : Mem 32),
      (dm' =⋆ Eq ((UInt32.ofBitVec (macLimb s bi ti cIn).1).At (dst + imm.toBitVec.setWidth 32)) ⋆
        F) →
      rf'.get .t0 = (macLimb s bi ti cIn).2 →
      (∀ r, r ∈ [Reg.a0, .s1, .a2, .s0, .x27, .x26, .a1, .t2, .sp, .ra] → rf'.get r = rf.get r) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm', csrs⟩, pcAt base (off + 36)⟩,
          tr ++
          [ .fetch (base + BitVec.ofNat 32 off) 2, .load (bPtr + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 2)) 4, .fetch (base + BitVec.ofNat 32 (off + 6)) 4
          , .fetch (base + BitVec.ofNat 32 (off + 10)) 4,
            .load (srcT + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 14)) 2,
            .fetch (base + BitVec.ofNat 32 (off + 16)) 4
          , .fetch (base + BitVec.ofNat 32 (off + 20)) 2,
            .fetch (base + BitVec.ofNat 32 (off + 22)) 4
          , .fetch (base + BitVec.ofNat 32 (off + 26)) 4,
            .store (dst + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 30)) 4,
            .fetch (base + BitVec.ofNat 32 (off + 34)) 2 ]⟩
        rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ([ (2, ⟨.LW .a3 ⟨.a2, .int64 imm⟩⟩), (4, ⟨.MUL .a4 .s0 .a3⟩), (4, ⟨.MULHU .a5 .s0 .a3⟩)
       , (4, ⟨.LW .gp ⟨.s1, .int64 imm⟩⟩), (2, ⟨.ADD .gp .gp .a4⟩), (4, ⟨.SLTU .tp .gp .a4⟩)
       , (2, ⟨.ADD .gp .gp .t0⟩), (4, ⟨.SLTU .a3 .gp .t0⟩), (4, ⟨.SW .gp ⟨.a0, .int64 imm⟩⟩)
       , (4, ⟨.ADD .t0 .a5 .tp⟩), (2, ⟨.ADD .t0 .t0 .a3⟩) ] ++ rest) Q := by
  obtain ⟨Rt, htMem⟩ := htM
  let lo := s * bi; let hi := rvMulhu s bi
  let t1 := ti + lo; let k1 : BitVec 32 := if t1.ult lo then 1#32 else 0#32
  let t2 := t1 + cIn; let k2 : BitVec 32 := if t2.ult cIn then 1#32 else 0#32
  refine sl_lw (v := bi) (by rw [ha2]; exact hbM) (by rw [ha2]; exact hbAl) fun r1 hr1 => ?_
  refine sl_mul (v := lo) (by rw [hr1]; rget_simp; rw [hs0]) fun r2 hr2 => ?_
  refine sl_mulhu (v := hi) (by rw [hr2, hr1]; rget_simp; rw [hs0]) fun r3 hr3 => ?_
  have hs1_3 : r3.get .s1 + imm.toBitVec.setWidth 32 = srcT + imm.toBitVec.setWidth 32 := by
    rw [hr3, hr2, hr1]; rget_simp; rw [hs1]
  refine sl_lw (v := ti) (by rw [hs1_3]; exact htMem) (by rw [hs1_3]; exact htAl) fun r4 hr4 => ?_
  refine sl_add (v := t1) (by rw [hr4, hr3, hr2]; rget_simp; rfl) fun r5 hr5 => ?_
  refine sl_sltu (v := k1) (by rw [hr5, hr4, hr3, hr2]; rget_simp; rfl) fun r6 hr6 => ?_
  refine sl_add (v := t2) (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r7 hr7 =>
    ?_
  refine sl_sltu (v := k2)
    (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r8 hr8 => ?_
  have ha0_8 : r8.get .a0 + imm.toBitVec.setWidth 32 = dst + imm.toBitVec.setWidth 32 := by
    rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]
  refine sl_sw (old := UInt32.ofBitVec oldW) (R := F) (by rw [ha0_8]; exact hoM)
    (by rw [ha0_8]; exact hoAl) fun d1 hd1 => ?_
  rw [ha0_8, show r8.get .gp = t2 by rw [hr8, hr7]; rget_simp] at hd1
  refine sl_add (v := hi + k1) (by rw [hr8, hr7, hr6, hr5, hr4, hr3]; rget_simp) fun r9 hr9 => ?_
  refine sl_add (v := hi + k1 + k2) (by rw [hr9, hr8]; rget_simp) fun r10 hr10 => ?_
  have h1 : rf.get .a2 + imm.toBitVec.setWidth 32 = bPtr + imm.toBitVec.setWidth 32 := by rw [ha2]
  have hpcEq : off + 2 + 4 + 4 + 4 + 2 + 4 + 2 + 4 + 4 + 4 + 2 = off + 36 := by omega
  have hlk : (((((((((((tr ++ [.fetch (base + BitVec.ofNat 32 off) 2,
        .load (rf.get .a2 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4)) 4,
          .load (r3.get .s1 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4)) 2]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4 + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4 + 2 + 4)) 2]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4 + 2 + 4 + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4 + 2 + 4 + 2 + 4)) 4,
          .store (r8.get .a0 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4 + 2 + 4 + 2 + 4 + 4)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 4 + 4 + 4 + 2 + 4 + 2 + 4 + 4 + 4)) 2]) =
      tr ++
      [ .fetch (base + BitVec.ofNat 32 off) 2, .load (bPtr + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 2)) 4, .fetch (base + BitVec.ofNat 32 (off + 6)) 4
      , .fetch (base + BitVec.ofNat 32 (off + 10)) 4, .load (srcT + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 14)) 2, .fetch (base + BitVec.ofNat 32 (off + 16)) 4
      , .fetch (base + BitVec.ofNat 32 (off + 20)) 2, .fetch (base + BitVec.ofNat 32 (off + 22)) 4
      , .fetch (base + BitVec.ofNat 32 (off + 26)) 4, .store (dst + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 30)) 4,
        .fetch (base + BitVec.ofNat 32 (off + 34)) 2 ] := by
    rw [h1, hs1_3, ha0_8]
    simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
  rw [hpcEq, hlk]
  refine hk r10 d1 hd1 (by rw [hr10]; rget_simp; rfl) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp)

/-- **`mn2_mac_loop` (`0x06a0`) In-Place Mode (`dst = srcT`, `n = 8`, for `T += a[i] * B`).** -/
theorem mn2MacLoop_inplace8_ct {p bPtr s cIn ra : BitVec 32} {ts bs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hpAl : isAligned .W32 p = true) (hbAl : isAligned .W32 bPtr = true)
    (hraEv : ra.getLsbD 0 = false) (htL : ts.length = 8) (hbL : bs.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = p) (hs1 : rf0.get .s1 = p) (ha2 : rf0.get .a2 = bPtr)
    (hs0 : rf0.get .s0 = s) (ht0 : rf0.get .t0 = cIn) (hx27 : rf0.get .x27 = 8#32)
    (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt p ts ⋆ WordsAt bPtr bs ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt p (macWords s ts bs cIn).1 ⋆ WordsAt bPtr bs ⋆ R) ∧
        st.ms.data.regs.get .t0 = (macWords s ts bs cIn).2 ∧
        st.ms.data.regs.get .x26 = rf0.get .x26 ∧
        st.ms.data.regs.get .a1 = rf0.get .a1 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2MacPcs 8)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]; decide
  have h1Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0xbc) mn2Half1Body = true :=
    checkStraightLineBlock_of_halfStream (h0 := 94) hfit (by decide)
      (c2ModNMul_slice (pre := []) (mid := mn2Half1Body)
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hbeqFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0xe2) =
      some (4, ⟨.BEQ .x27 .x0 (.int64 52)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 113) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body) (mid := [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have h2Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0xe6) mn2Half2Body = true :=
    checkStraightLineBlock_of_halfStream (h0 := 115) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)])
        (mid := mn2Half2Body)
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hbneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x112) =
      some (4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩) :=
    fetchDecode_of_halfStream_single (h0 := 137) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body)
        (mid := [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hretFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x116) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 139) hfit (by decide)
      (c2ModNMul_slice
        (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body ++
          [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩)])
        (mid := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hstep2 : ∀ (k : Nat), k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 →
      ∀ {p bPtr s cIn ra : BitVec 32} {t0 t1 b0 b1 : BitVec 32} {tr br : List (BitVec 32)}
        {R : Mem 32 → Prop},
      isAligned .W32 p = true → isAligned .W32 bPtr = true →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = p → rf0.get .s1 = p → rf0.get .a2 = bPtr →
      rf0.get .s0 = s → rf0.get .t0 = cIn → rf0.get .x27 = BitVec.ofNat 32 (k + 2) →
      rf0.get .ra = ra →
      (dm0 =⋆ Eq ((UInt32.ofBitVec t0).At p) ⋆ Eq ((UInt32.ofBitVec t1).At (p + 4#32)) ⋆
        WordsAt (p + 8#32) tr ⋆
        Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
        WordsAt (bPtr + 8#32) br ⋆ R) →
      let p0 := macLimb s b0 t0 cIn
      let p1 := macLimb s b1 t1 p0.2
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = (if k = 0 then pcAt 0x05e4#32 0x116 else pcAt 0x05e4#32 0xbc) ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At p) ⋆
            Eq ((UInt32.ofBitVec p1.1).At (p + 4#32)) ⋆ WordsAt (p + 8#32) tr ⋆
            Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
            WordsAt (bPtr + 8#32) br ⋆ R) ∧
          st.ms.data.regs.get .a0 = p + 8#32 ∧ st.ms.data.regs.get .s1 = p + 8#32 ∧
          st.ms.data.regs.get .a2 = bPtr + 8#32 ∧ st.ms.data.regs.get .s0 = s ∧
          st.ms.data.regs.get .t0 = p1.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
          st.ms.data.regs.get .x26 = rf0.get .x26 ∧ st.ms.data.regs.get .a1 = rf0.get .a1 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
            [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
            , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32, 0x06c6#32
            , 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
            , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
            , 0x06f0#32, 0x06f2#32, 0x06f4#32, 0x06f6#32 ])
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ := by
    intro k hk p bPtr s cIn ra t0 t1 b0 b1 tr br R hpAl hbAl rf0 dm0 csrs0 tr0
      ha0 hs1 ha2 hs0 ht0 hx27 hra hmem
    obtain ⟨p0, hp0⟩ : ∃ x, macLimb s b0 t0 cIn = x := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ x, macLimb s b1 t1 p0.2 = x := ⟨_, rfl⟩
    have h0Eq : ∀ q : BitVec 32, q + (0 : Int64).toBitVec.setWidth 32 = q := fun q => by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    -- Half 1 (`0x06a0..0x06c6`)
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h1Chk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0xe2 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At p) ⋆
          Eq ((UInt32.ofBitVec t1).At (p + 4#32)) ⋆ WordsAt (p + 8#32) tr ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
          WordsAt (bPtr + 8#32) br ⋆ R) ∧
        st.ms.data.regs.get .a0 = p ∧ st.ms.data.regs.get .s1 = p ∧
        st.ms.data.regs.get .a2 = bPtr ∧ st.ms.data.regs.get .s0 = s ∧
        st.ms.data.regs.get .t0 = p0.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 (k + 1) ∧
        st.ms.data.regs.get .x26 = rf0.get .x26 ∧ st.ms.data.regs.get .a1 = rf0.get .a1 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
          [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
          , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32 ]) ?_) ?_
    · unfold mn2Half1Body
      refine mn2Step_sl (imm := 0) ha0 hs1 ha2 hs0 ht0
        (by rw [h0Eq]; ecancel) ⟨_, by rw [h0Eq]; ecancel⟩
        (F := Eq ((UInt32.ofBitVec t1).At (p + 4#32)) ⋆ WordsAt (p + 8#32) tr ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
          WordsAt (bPtr + 8#32) br ⋆ R) (by rw [h0Eq]; ecancel)
        (by rw [h0Eq]; exact hbAl) (by rw [h0Eq]; exact hpAl) (by rw [h0Eq]; exact hpAl)
        fun r1 d1 hd1 ht0_1 hpr1 => ?_
      rw [h0Eq, hp0] at hd1; rw [hp0] at ht0_1
      refine sl_addi (v := BitVec.ofNat 32 (k + 1))
        (by rw [hpr1 .x27 (by simp), hx27]; exact bv32_add_neg1_succ'' (k + 1)) fun r2 hr2 => ?_
      refine execStraightLineCT_nil ⟨rfl, (by ecancel),
        (by rw [hr2]; rget_simp; rw [hpr1 .a0 (by simp), ha0]),
        (by rw [hr2]; rget_simp; rw [hpr1 .s1 (by simp), hs1]),
        (by rw [hr2]; rget_simp; rw [hpr1 .a2 (by simp), ha2]),
        (by rw [hr2]; rget_simp; rw [hpr1 .s0 (by simp), hs0]),
        (by rw [hr2]; rget_simp; exact ht0_1), (by rw [hr2]; rget_simp),
        (by rw [hr2]; rget_simp; exact hpr1 .x26 (by simp)),
        (by rw [hr2]; rget_simp; exact hpr1 .a1 (by simp)),
        (by rw [hr2]; rget_simp; exact hpr1 .sp (by simp)),
        (by rw [hr2]; rget_simp; rw [hpr1 .ra (by simp), hra]),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨rfl, hdm1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, hx26_1, ha1_1, hsp_1, hra_1, htr1⟩
      refine byteStepCT_beq_step hbeqFd (tgtOff := 0x116) (by decide) (by decide) ?_
      have hntk : (rf1.get .x27 == rf1.get .x0) = false := by
        rw [hx27_1, RegFile.get_x0]; rcases hk with rfl | rfl | rfl | rfl <;> decide
      dsimp only; rw [hntk]
      -- Half 2 (`0x06ca..0x06f6`)
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h2Chk
        (Q := fun st =>
          st.ms.pc = pcAt 0x05e4#32 0x112 ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At p) ⋆
            Eq ((UInt32.ofBitVec p1.1).At (p + 4#32)) ⋆ WordsAt (p + 8#32) tr ⋆
            Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
            WordsAt (bPtr + 8#32) br ⋆ R) ∧
          st.ms.data.regs.get .a0 = p + 8#32 ∧ st.ms.data.regs.get .s1 = p + 8#32 ∧
          st.ms.data.regs.get .a2 = bPtr + 8#32 ∧ st.ms.data.regs.get .s0 = s ∧
          st.ms.data.regs.get .t0 = p1.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
          st.ms.data.regs.get .x26 = rf0.get .x26 ∧ st.ms.data.regs.get .a1 = rf0.get .a1 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr1 ++
            [ 0x06c6#32, 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
            , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
            , 0x06f0#32, 0x06f2#32, 0x06f4#32 ]) ?_) ?_
      · unfold mn2Half2Body
        refine mn2Step_sl (imm := 4) ha0_1 hs1_1 ha2_1 hs0_1 ht0_1
          (by rw [h4Eq]; ecancel) ⟨_, by rw [h4Eq]; ecancel⟩
          (F := Eq ((UInt32.ofBitVec p0.1).At p) ⋆ WordsAt (p + 8#32) tr ⋆
            Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
            WordsAt (bPtr + 8#32) br ⋆ R) (by rw [h4Eq]; ecancel)
          (by rw [h4Eq]; exact isAligned_w32_add hbAl 4 (by decide))
          (by rw [h4Eq]; exact isAligned_w32_add hpAl 4 (by decide))
          (by rw [h4Eq]; exact isAligned_w32_add hpAl 4 (by decide))
          fun r3 d2 hd2 ht0_2 hpr3 => ?_
        rw [h4Eq, hp1] at hd2; rw [hp1] at ht0_2
        refine sl_addi (v := p + 8#32) (by rw [hpr3 .a0 (by simp), ha0_1]; rfl) fun r4 hr4 => ?_
        refine sl_addi (v := p + 8#32)
          (by rw [hr4]; rget_simp; rw [hpr3 .s1 (by simp), hs1_1]; rfl) fun r5 hr5 => ?_
        refine sl_addi (v := bPtr + 8#32)
          (by rw [hr5, hr4]; rget_simp; rw [hpr3 .a2 (by simp), ha2_1]; rfl) fun r6 hr6 => ?_
        refine sl_addi (v := BitVec.ofNat 32 k)
          (by rw [hr6, hr5, hr4]; rget_simp; rw [hpr3 .x27 (by simp), hx27_1]
              exact bv32_add_neg1_succ'' k) fun r7 hr7 => ?_
        refine execStraightLineCT_nil ⟨rfl, (by ecancel),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp),
          (by rw [hr7, hr6, hr5]; rget_simp),
          (by rw [hr7, hr6]; rget_simp),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .s0 (by simp), hs0_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact ht0_2), (by rw [hr7]; rget_simp),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .x26 (by simp), hx26_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .a1 (by simp), ha1_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .sp (by simp), hsp_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .ra (by simp), hra_1]),
          by repeat rw [fetchPcsOfLeak_append]
             simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
      · rintro ⟨⟨dF, pcF⟩, trF⟩
          ⟨rfl, hdF, ha0F, hs1F, ha2F, hs0F, ht0F, hx27F, hx26F, ha1F, hspF, hraF, htrF⟩
        refine byteStepCT_bne_step hbneFd (tgtOff := 0xbc) (by decide) (by decide) ?_
        have htk : (dF.regs.get .x27 != dF.regs.get .x0) = !decide (k = 0) := by
          rw [hx27F, RegFile.get_x0]; rcases hk with rfl | rfl | rfl | rfl <;> decide
        dsimp only; rw [htk]
        refine .done _ ⟨by rcases hk with rfl | rfl | rfl | rfl <;> rfl,
          by simpa [hp0, hp1] using hdF, ha0F, hs1F, ha2F, hs0F,
          by simpa [hp0, hp1] using ht0F, hx27F, hx26F, ha1F, hspF, hraF, ?_⟩
        dsimp only at htrF htr1 ⊢
        rw [fetchPcsOfLeak_append, htrF, htr1]
        simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]
        rfl
  -- Chain `hstep2` 4 times (`8 -> 6 -> 4 -> 2 -> 0`)
  match ts, bs, htL, hbL with
  | [t0, t1, t2, t3, t4, t5, t6, t7], [b0, b1, b2, b3, b4, b5, b6, b7], _, _ =>
    obtain ⟨m0, hm0⟩ : ∃ x, macLimb s b0 t0 cIn = x := ⟨_, rfl⟩
    obtain ⟨m1, hm1⟩ : ∃ x, macLimb s b1 t1 m0.2 = x := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ x, macLimb s b2 t2 m1.2 = x := ⟨_, rfl⟩
    obtain ⟨m3, hm3⟩ : ∃ x, macLimb s b3 t3 m2.2 = x := ⟨_, rfl⟩
    obtain ⟨m4, hm4⟩ : ∃ x, macLimb s b4 t4 m3.2 = x := ⟨_, rfl⟩
    obtain ⟨m5, hm5⟩ : ∃ x, macLimb s b5 t5 m4.2 = x := ⟨_, rfl⟩
    obtain ⟨m6, hm6⟩ : ∃ x, macLimb s b6 t6 m5.2 = x := ⟨_, rfl⟩
    obtain ⟨m7, hm7⟩ : ∃ x, macLimb s b7 t7 m6.2 = x := ⟨_, rfl⟩
    have hU2 : ∀ (q w0 w1 : BitVec 32) (ws : List (BitVec 32)), WordsAt q (w0 :: w1 :: ws) =
        Eq ((UInt32.ofBitVec w0).At q) ⋆ Eq ((UInt32.ofBitVec w1).At (q + 4#32)) ⋆
          WordsAt (q + 8#32) ws := fun q w0 w1 ws => by
      simp only [WordsAt, BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl]
      ecancel
    rw [hU2 p, hU2 bPtr] at hmem
    refine eventually_trans _ _ _ _
      (hstep2 6 (Or.inr (Or.inr (Or.inr rfl))) (t0 := t0) (t1 := t1) (b0 := b0) (b1 := b1)
        (tr := [t2, t3, t4, t5, t6, t7]) (br := [b2, b3, b4, b5, b6, b7]) (R := R)
        hpAl hbAl rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27 hra (by ecancel)) ?_
    rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
      ⟨rfl, hd1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, hx26_1, ha1_1, hsp_1, hra_1, htr1⟩
    rw [hm0, hm1] at hd1 ht0_1
    dsimp only at ha0_1 hs1_1 ha2_1 hs0_1 hx27_1 hx26_1 ha1_1 hsp_1 hra_1 htr1
    rw [hU2 (p + 8#32), hU2 (bPtr + 8#32)] at hd1
    refine eventually_trans _ _ _ _
      (hstep2 4 (Or.inr (Or.inr (Or.inl rfl))) (t0 := t2) (t1 := t3) (b0 := b2) (b1 := b3)
        (tr := [t4, t5, t6, t7]) (br := [b4, b5, b6, b7])
        (R := Eq ((UInt32.ofBitVec m0.1).At p) ⋆ Eq ((UInt32.ofBitVec m1.1).At (p + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆ R)
        (isAligned_w32_add hpAl 8 (by decide)) (isAligned_w32_add hbAl 8 (by decide))
        rf1 dm1 cs1 tr1 ha0_1 hs1_1 ha2_1 hs0_1 ht0_1 hx27_1 hra_1 (by ecancel)) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩
      ⟨rfl, hd2, ha0_2, hs1_2, ha2_2, hs0_2, ht0_2, hx27_2, hx26_2, ha1_2, hsp_2, hra_2, htr2⟩
    rw [hm2, hm3] at hd2 ht0_2
    dsimp only at ha0_2 hs1_2 ha2_2 hs0_2 hx27_2 hx26_2 ha1_2 hsp_2 hra_2 htr2
    rw [hU2 (p + 8#32 + 8#32), hU2 (bPtr + 8#32 + 8#32)] at hd2
    refine eventually_trans _ _ _ _
      (hstep2 2 (Or.inr (Or.inl rfl)) (t0 := t4) (t1 := t5) (b0 := b4) (b1 := b5)
        (tr := [t6, t7]) (br := [b6, b7])
        (R := Eq ((UInt32.ofBitVec m2.1).At (p + 8#32)) ⋆
          Eq ((UInt32.ofBitVec m3.1).At (p + 8#32 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b2).At (bPtr + 8#32)) ⋆
            Eq ((UInt32.ofBitVec b3).At (bPtr + 8#32 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0.1).At p) ⋆ Eq ((UInt32.ofBitVec m1.1).At (p + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆ R)
        (isAligned_w32_add (isAligned_w32_add hpAl 8 (by decide)) 8 (by decide))
        (isAligned_w32_add (isAligned_w32_add hbAl 8 (by decide)) 8 (by decide))
        rf2 dm2 cs2 tr2 ha0_2 hs1_2 ha2_2 hs0_2 ht0_2 hx27_2 hra_2 (by ecancel)) ?_
    rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩
      ⟨rfl, hd3, ha0_3, hs1_3, ha2_3, hs0_3, ht0_3, hx27_3, hx26_3, ha1_3, hsp_3, hra_3, htr3⟩
    rw [hm4, hm5] at hd3 ht0_3
    dsimp only at ha0_3 hs1_3 ha2_3 hs0_3 hx27_3 hx26_3 ha1_3 hsp_3 hra_3 htr3
    rw [hU2 (p + 8#32 + 8#32 + 8#32), hU2 (bPtr + 8#32 + 8#32 + 8#32)] at hd3
    refine eventually_trans _ _ _ _
      (hstep2 0 (Or.inl rfl) (t0 := t6) (t1 := t7) (b0 := b6) (b1 := b7) (tr := []) (br := [])
        (R := Eq ((UInt32.ofBitVec m4.1).At (p + 8#32 + 8#32)) ⋆
          Eq ((UInt32.ofBitVec m5.1).At (p + 8#32 + 8#32 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b4).At (bPtr + 8#32 + 8#32)) ⋆
          Eq ((UInt32.ofBitVec b5).At (bPtr + 8#32 + 8#32 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec m2.1).At (p + 8#32)) ⋆
            Eq ((UInt32.ofBitVec m3.1).At (p + 8#32 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b2).At (bPtr + 8#32)) ⋆
            Eq ((UInt32.ofBitVec b3).At (bPtr + 8#32 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0.1).At p) ⋆ Eq ((UInt32.ofBitVec m1.1).At (p + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆ R)
        (isAligned_w32_add (isAligned_w32_add (isAligned_w32_add hpAl 8 (by decide)) 8
          (by decide)) 8 (by decide))
        (isAligned_w32_add (isAligned_w32_add (isAligned_w32_add hbAl 8 (by decide)) 8
          (by decide)) 8 (by decide))
        rf3 dm3 cs3 tr3 ha0_3 hs1_3 ha2_3 hs0_3 ht0_3 hx27_3 hra_3 (by ecancel)) ?_
    rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, _, _, _, _, ht0F, _, hx26F, ha1F, hspF, hraF, htrF⟩
    rw [hm6, hm7] at hdF ht0F
    dsimp only at hx26F ha1F hspF hraF htrF
    have hmw : macWords s [t0, t1, t2, t3, t4, t5, t6, t7] [b0, b1, b2, b3, b4, b5, b6, b7] cIn =
        ([m0.1, m1.1, m2.1, m3.1, m4.1, m5.1, m6.1, m7.1], m7.2) := by
      simp only [macWords, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    exact byteStepCT_jr_done hretFd hraF hraEv
      ⟨rfl, by rw [hmw]; rw [hU2, hU2, hU2, hU2, hU2, hU2, hU2, hU2]; ecancel,
        by rw [hmw]; exact ht0F,
        hx26_1 ▸ hx26_2 ▸ hx26_3 ▸ hx26F, ha1_1 ▸ ha1_2 ▸ ha1_3 ▸ ha1F,
        hsp_1 ▸ hsp_2 ▸ hsp_3 ▸ hspF, hraF,
        by dsimp only; rw [fetchPcsOfLeak_append, htrF, htr3, htr2, htr1]
           simp only [fetchPcsOfLeak, mn2MacPcs, List.append_assoc, List.cons_append,
             List.nil_append]; rfl⟩

/-- **`mn2_mac_loop` (`0x06a0`) Shifted-by-1 Mode (`srcT = dst + 4`, `n = 7`, for `T >> 32 += m *
N`).** -/
theorem mn2MacLoop_shift7_ct {p bPtr s cIn ra old0 : BitVec 32} {ts bs : List (BitVec 32)}
    {R : Mem 32 → Prop}
    (hpAl : isAligned .W32 p = true) (hbAl : isAligned .W32 bPtr = true)
    (hraEv : ra.getLsbD 0 = false) (htL : ts.length = 7) (hbL : bs.length = 7)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = p) (hs1 : rf0.get .s1 = p + 4#32) (ha2 : rf0.get .a2 = bPtr)
    (hs0 : rf0.get .s0 = s) (ht0 : rf0.get .t0 = cIn) (hx27 : rf0.get .x27 = 7#32)
    (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ Eq ((UInt32.ofBitVec old0).At p) ⋆ WordsAt (p + 4#32) ts ⋆ WordsAt bPtr bs ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt p (macWords s ts bs cIn).1 ⋆
          Eq ((UInt32.ofBitVec (ts.getD 6 0#32)).At (p + 28#32)) ⋆ WordsAt bPtr bs ⋆ R) ∧
        st.ms.data.regs.get .t0 = (macWords s ts bs cIn).2 ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧
        st.ms.data.regs.get .x26 = rf0.get .x26 ∧
        st.ms.data.regs.get .a1 = rf0.get .a1 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2MacPcs 7)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]; decide
  have h1Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0xbc) mn2Half1Body = true :=
    checkStraightLineBlock_of_halfStream (h0 := 94) hfit (by decide)
      (c2ModNMul_slice (pre := []) (mid := mn2Half1Body)
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hbeqFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0xe2) =
      some (4, ⟨.BEQ .x27 .x0 (.int64 52)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 113) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body) (mid := [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have h2Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0xe6) mn2Half2Body = true :=
    checkStraightLineBlock_of_halfStream (h0 := 115) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)])
        (mid := mn2Half2Body)
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hbneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x112) =
      some (4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩) :=
    fetchDecode_of_halfStream_single (h0 := 137) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body)
        (mid := [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have hretFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x116) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 139) hfit (by decide)
      (c2ModNMul_slice
        (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body ++
          [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩)])
        (mid := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))
  have h0Eq : ∀ q : BitVec 32, q + (0 : Int64).toBitVec.setWidth 32 = q := fun q => by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hstep2S : ∀ (k : Nat), k = 1 ∨ k = 3 ∨ k = 5 →
      ∀ {q bq s cIn w0 t0 t1 b0 b1 : BitVec 32} {F : Mem 32 → Prop},
      isAligned .W32 q = true → isAligned .W32 bq = true →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = q → rf0.get .s1 = q + 4#32 → rf0.get .a2 = bq →
      rf0.get .s0 = s → rf0.get .t0 = cIn → rf0.get .x27 = BitVec.ofNat 32 (k + 2) →
      (dm0 =⋆ Eq ((UInt32.ofBitVec w0).At q) ⋆ Eq ((UInt32.ofBitVec t0).At (q + 4#32)) ⋆
        Eq ((UInt32.ofBitVec t1).At (q + 8#32)) ⋆
        Eq ((UInt32.ofBitVec b0).At bq) ⋆ Eq ((UInt32.ofBitVec b1).At (bq + 4#32)) ⋆ F) →
      let p0 := macLimb s b0 t0 cIn
      let p1 := macLimb s b1 t1 p0.2
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = pcAt 0x05e4#32 0xbc ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At q) ⋆
            Eq ((UInt32.ofBitVec p1.1).At (q + 4#32)) ⋆ Eq ((UInt32.ofBitVec t1).At (q + 8#32)) ⋆
            Eq ((UInt32.ofBitVec b0).At bq) ⋆ Eq ((UInt32.ofBitVec b1).At (bq + 4#32)) ⋆ F) ∧
          st.ms.data.regs.get .a0 = q + 8#32 ∧ st.ms.data.regs.get .s1 = q + 8#32 + 4#32 ∧
          st.ms.data.regs.get .a2 = bq + 8#32 ∧ st.ms.data.regs.get .s0 = s ∧
          st.ms.data.regs.get .t0 = p1.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
          st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
          st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = rf0.get .ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
            [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
            , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32, 0x06c6#32
            , 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
            , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
            , 0x06f0#32, 0x06f2#32, 0x06f4#32, 0x06f6#32 ])
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ := by
    intro k hk q bq s cIn w0 t0 t1 b0 b1 F hqAl hbqAl rf0 dm0 csrs0 tr0
      ha0 hs1 ha2 hs0 ht0 hx27 hmem
    obtain ⟨p0, hp0⟩ : ∃ x, macLimb s b0 t0 cIn = x := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ x, macLimb s b1 t1 p0.2 = x := ⟨_, rfl⟩
    have hq8 : q + 4#32 + 4#32 = q + 8#32 := by rw [BitVec.add_assoc]; rfl
    have hq12 : q + 4#32 + 8#32 = q + 8#32 + 4#32 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h1Chk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0xe2 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At q) ⋆
          Eq ((UInt32.ofBitVec t0).At (q + 4#32)) ⋆ Eq ((UInt32.ofBitVec t1).At (q + 8#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bq) ⋆ Eq ((UInt32.ofBitVec b1).At (bq + 4#32)) ⋆ F) ∧
        st.ms.data.regs.get .a0 = q ∧ st.ms.data.regs.get .s1 = q + 4#32 ∧
        st.ms.data.regs.get .a2 = bq ∧ st.ms.data.regs.get .s0 = s ∧
        st.ms.data.regs.get .t0 = p0.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 (k + 1) ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
        st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = rf0.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
          [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
          , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32 ]) ?_) ?_
    · unfold mn2Half1Body
      refine mn2Step_sl (imm := 0) ha0 hs1 ha2 hs0 ht0
        (by rw [h0Eq]; ecancel) ⟨_, by rw [h0Eq]; ecancel⟩
        (F := Eq ((UInt32.ofBitVec t0).At (q + 4#32)) ⋆ Eq ((UInt32.ofBitVec t1).At (q + 8#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bq) ⋆ Eq ((UInt32.ofBitVec b1).At (bq + 4#32)) ⋆ F)
        (by rw [h0Eq]; ecancel)
        (by rw [h0Eq]; exact hbqAl) (by rw [h0Eq]; exact isAligned_w32_add hqAl 4 (by decide))
        (by rw [h0Eq]; exact hqAl) fun r1 d1 hd1 ht0_1 hpr1 => ?_
      rw [h0Eq, hp0] at hd1; rw [hp0] at ht0_1
      refine sl_addi (v := BitVec.ofNat 32 (k + 1))
        (by rw [hpr1 .x27 (by simp), hx27]; exact bv32_add_neg1_succ'' (k + 1)) fun r2 hr2 => ?_
      refine execStraightLineCT_nil ⟨rfl, (by ecancel),
        (by rw [hr2]; rget_simp; rw [hpr1 .a0 (by simp), ha0]),
        (by rw [hr2]; rget_simp; rw [hpr1 .s1 (by simp), hs1]),
        (by rw [hr2]; rget_simp; rw [hpr1 .a2 (by simp), ha2]),
        (by rw [hr2]; rget_simp; rw [hpr1 .s0 (by simp), hs0]),
        (by rw [hr2]; rget_simp; exact ht0_1), (by rw [hr2]; rget_simp),
        (by rw [hr2]; rget_simp; exact hpr1 .t2 (by simp)),
        (by rw [hr2]; rget_simp; exact hpr1 .x26 (by simp)),
        (by rw [hr2]; rget_simp; exact hpr1 .a1 (by simp)),
        (by rw [hr2]; rget_simp; exact hpr1 .sp (by simp)),
        (by rw [hr2]; rget_simp; exact hpr1 .ra (by simp)),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨rfl, hdm1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, ht2_1, hx26_1, ha1_1, hsp_1, hra_1,
          htr1⟩
      refine byteStepCT_beq_step hbeqFd (tgtOff := 0x116) (by decide) (by decide) ?_
      have hntk : (rf1.get .x27 == rf1.get .x0) = false := by
        rw [hx27_1, RegFile.get_x0]; rcases hk with rfl | rfl | rfl <;> decide
      dsimp only; rw [hntk]
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h2Chk
        (Q := fun st =>
          st.ms.pc = pcAt 0x05e4#32 0x112 ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At q) ⋆
            Eq ((UInt32.ofBitVec p1.1).At (q + 4#32)) ⋆ Eq ((UInt32.ofBitVec t1).At (q + 8#32)) ⋆
            Eq ((UInt32.ofBitVec b0).At bq) ⋆ Eq ((UInt32.ofBitVec b1).At (bq + 4#32)) ⋆ F) ∧
          st.ms.data.regs.get .a0 = q + 8#32 ∧ st.ms.data.regs.get .s1 = q + 8#32 + 4#32 ∧
          st.ms.data.regs.get .a2 = bq + 8#32 ∧ st.ms.data.regs.get .s0 = s ∧
          st.ms.data.regs.get .t0 = p1.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
          st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
          st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = rf0.get .ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr1 ++
            [ 0x06c6#32, 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
            , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
            , 0x06f0#32, 0x06f2#32, 0x06f4#32 ]) ?_) ?_
      · unfold mn2Half2Body
        refine mn2Step_sl (imm := 4) ha0_1 hs1_1 ha2_1 hs0_1 ht0_1
          (by rw [h4Eq]; ecancel) ⟨_, by rw [h4Eq, hq8]; ecancel⟩
          (F := Eq ((UInt32.ofBitVec p0.1).At q) ⋆ Eq ((UInt32.ofBitVec t1).At (q + 8#32)) ⋆
            Eq ((UInt32.ofBitVec b0).At bq) ⋆ Eq ((UInt32.ofBitVec b1).At (bq + 4#32)) ⋆ F)
          (by rw [h4Eq]; ecancel)
          (by rw [h4Eq]; exact isAligned_w32_add hbqAl 4 (by decide))
          (by rw [h4Eq, hq8]; exact isAligned_w32_add hqAl 8 (by decide))
          (by rw [h4Eq]; exact isAligned_w32_add hqAl 4 (by decide))
          fun r3 d2 hd2 ht0_2 hpr3 => ?_
        rw [h4Eq, hp1] at hd2; rw [hp1] at ht0_2
        refine sl_addi (v := q + 8#32) (by rw [hpr3 .a0 (by simp), ha0_1]; rfl) fun r4 hr4 => ?_
        refine sl_addi (v := q + 8#32 + 4#32)
          (by rw [hr4]; rget_simp; rw [hpr3 .s1 (by simp), hs1_1]; exact hq12) fun r5 hr5 => ?_
        refine sl_addi (v := bq + 8#32)
          (by rw [hr5, hr4]; rget_simp; rw [hpr3 .a2 (by simp), ha2_1]; rfl) fun r6 hr6 => ?_
        refine sl_addi (v := BitVec.ofNat 32 k)
          (by rw [hr6, hr5, hr4]; rget_simp; rw [hpr3 .x27 (by simp), hx27_1]
              exact bv32_add_neg1_succ'' k) fun r7 hr7 => ?_
        refine execStraightLineCT_nil ⟨rfl, (by ecancel),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp),
          (by rw [hr7, hr6, hr5]; rget_simp),
          (by rw [hr7, hr6]; rget_simp),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .s0 (by simp), hs0_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact ht0_2), (by rw [hr7]; rget_simp),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .t2 (by simp), ht2_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .x26 (by simp), hx26_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .a1 (by simp), ha1_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .sp (by simp), hsp_1]),
          (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .ra (by simp), hra_1]),
          by repeat rw [fetchPcsOfLeak_append]
             simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
      · rintro ⟨⟨dF, pcF⟩, trF⟩
          ⟨rfl, hdF, ha0F, hs1F, ha2F, hs0F, ht0F, hx27F, ht2F, hx26F, ha1F, hspF, hraF, htrF⟩
        refine byteStepCT_bne_step hbneFd (tgtOff := 0xbc) (by decide) (by decide) ?_
        have htk : (dF.regs.get .x27 != dF.regs.get .x0) = true := by
          rw [hx27F, RegFile.get_x0]; rcases hk with rfl | rfl | rfl <;> decide
        dsimp only; rw [htk]
        refine .done _ ⟨rfl, by simpa [hp0, hp1] using hdF, ha0F, hs1F, ha2F, hs0F,
          by simpa [hp0, hp1] using ht0F, hx27F, ht2F, hx26F, ha1F, hspF, hraF, ?_⟩
        dsimp only at htrF htr1 ⊢
        rw [fetchPcsOfLeak_append, htrF, htr1]
        simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]
        rfl
  -- Now chain 3 pairs (`7 -> 5 -> 3 -> 1`) + final 1-limb mid-exit!
  match ts, bs, htL, hbL with
  | [t0, t1, t2, t3, t4, t5, t6], [b0, b1, b2, b3, b4, b5, b6], _, _ =>
    obtain ⟨m0, hm0⟩ : ∃ x, macLimb s b0 t0 cIn = x := ⟨_, rfl⟩
    obtain ⟨m1, hm1⟩ : ∃ x, macLimb s b1 t1 m0.2 = x := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ x, macLimb s b2 t2 m1.2 = x := ⟨_, rfl⟩
    obtain ⟨m3, hm3⟩ : ∃ x, macLimb s b3 t3 m2.2 = x := ⟨_, rfl⟩
    obtain ⟨m4, hm4⟩ : ∃ x, macLimb s b4 t4 m3.2 = x := ⟨_, rfl⟩
    obtain ⟨m5, hm5⟩ : ∃ x, macLimb s b5 t5 m4.2 = x := ⟨_, rfl⟩
    obtain ⟨m6, hm6⟩ : ∃ x, macLimb s b6 t6 m5.2 = x := ⟨_, rfl⟩
    have hW7 : ∀ (q w0 w1 w2 w3 w4 w5 w6 : BitVec 32), WordsAt q [w0, w1, w2, w3, w4, w5, w6] =
        Eq ((UInt32.ofBitVec w0).At q) ⋆ Eq ((UInt32.ofBitVec w1).At (q + 4#32)) ⋆
        Eq ((UInt32.ofBitVec w2).At (q + 8#32)) ⋆ Eq ((UInt32.ofBitVec w3).At (q + 12#32)) ⋆
        Eq ((UInt32.ofBitVec w4).At (q + 16#32)) ⋆ Eq ((UInt32.ofBitVec w5).At (q + 20#32)) ⋆
        Eq ((UInt32.ofBitVec w6).At (q + 24#32)) ⋆ Eq (([] : List UInt8).At (q + 28#32)) := by
      intro q w0 w1 w2 w3 w4 w5 w6
      simp only [WordsAt]
      rw [BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
          BitVec.add_assoc, show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl,
          BitVec.add_assoc, show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl,
          BitVec.add_assoc, show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
          BitVec.add_assoc, show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
          BitVec.add_assoc, show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl]
      ac_rfl
    rw [hW7, hW7] at hmem
    have h12 : ∀ q : BitVec 32, q + 4#32 + 8#32 = q + 12#32 := fun q =>
      by rw [BitVec.add_assoc]; rfl
    have h16 : ∀ q : BitVec 32, q + 4#32 + 12#32 = q + 16#32 := fun q =>
      by rw [BitVec.add_assoc]; rfl
    have h20 : ∀ q : BitVec 32, q + 4#32 + 16#32 = q + 20#32 := fun q =>
      by rw [BitVec.add_assoc]; rfl
    have h24 : ∀ q : BitVec 32, q + 4#32 + 20#32 = q + 24#32 := fun q =>
      by rw [BitVec.add_assoc]; rfl
    have h28 : ∀ q : BitVec 32, q + 4#32 + 24#32 = q + 28#32 := fun q =>
      by rw [BitVec.add_assoc]; rfl
    have h32 : ∀ q : BitVec 32, q + 4#32 + 28#32 = q + 32#32 := fun q =>
      by rw [BitVec.add_assoc]; rfl
    rw [show p + 4#32 + 4#32 = p + 8#32 by rw [BitVec.add_assoc]; rfl,
        h12 p, h16 p, h20 p, h24 p, h28 p, h32 p] at hmem
    refine eventually_trans _ _ _ _
      (hstep2S 5 (Or.inr (Or.inr rfl)) (w0 := old0) (t0 := t0) (t1 := t1) (b0 := b0) (b1 := b1)
        (F := Eq ((UInt32.ofBitVec t2).At (p + 12#32)) ⋆ Eq ((UInt32.ofBitVec t3).At (p + 16#32)) ⋆
          Eq ((UInt32.ofBitVec t4).At (p + 20#32)) ⋆ Eq ((UInt32.ofBitVec t5).At (p + 24#32)) ⋆
          Eq ((UInt32.ofBitVec t6).At (p + 28#32)) ⋆ Eq (([] : List UInt8).At (p + 32#32)) ⋆
          Eq ((UInt32.ofBitVec b2).At (bPtr + 8#32)) ⋆ Eq ((UInt32.ofBitVec b3).At (bPtr + 12#32)) ⋆
          Eq ((UInt32.ofBitVec b4).At (bPtr + 16#32)) ⋆
            Eq ((UInt32.ofBitVec b5).At (bPtr + 20#32)) ⋆
          Eq ((UInt32.ofBitVec b6).At (bPtr + 24#32)) ⋆ Eq (([] : List UInt8).At (bPtr + 28#32)) ⋆
            R)
        hpAl hbAl rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27
        ((congrFun (by ac_rfl) dm0).mp hmem)) ?_
    rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
      ⟨rfl, hd1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, ht2_1, hx26_1, ha1_1, hsp_1, hra_1,
        htr1⟩
    rw [hm0, hm1] at hd1 ht0_1
    dsimp only at hd1 ha0_1 hs1_1 ha2_1 hs0_1 ht0_1 hx27_1 ht2_1 hx26_1 ha1_1 hsp_1 hra_1 htr1
    have hp8_4 : p + 8#32 + 4#32 = p + 12#32 := by rw [BitVec.add_assoc]; rfl
    have hp8_8 : p + 8#32 + 8#32 = p + 16#32 := by rw [BitVec.add_assoc]; rfl
    have hb8_4 : bPtr + 8#32 + 4#32 = bPtr + 12#32 := by rw [BitVec.add_assoc]; rfl
    have hb8_8 : bPtr + 8#32 + 8#32 = bPtr + 16#32 := by rw [BitVec.add_assoc]; rfl
    refine eventually_trans _ _ _ _
      (hstep2S 3 (Or.inr (Or.inl rfl)) (w0 := t1) (t0 := t2) (t1 := t3) (b0 := b2) (b1 := b3)
        (F := Eq ((UInt32.ofBitVec m0.1).At p) ⋆ Eq ((UInt32.ofBitVec m1.1).At (p + 4#32)) ⋆
          Eq ((UInt32.ofBitVec t4).At (p + 20#32)) ⋆ Eq ((UInt32.ofBitVec t5).At (p + 24#32)) ⋆
          Eq ((UInt32.ofBitVec t6).At (p + 28#32)) ⋆ Eq (([] : List UInt8).At (p + 32#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b4).At (bPtr + 16#32)) ⋆
            Eq ((UInt32.ofBitVec b5).At (bPtr + 20#32)) ⋆
          Eq ((UInt32.ofBitVec b6).At (bPtr + 24#32)) ⋆ Eq (([] : List UInt8).At (bPtr + 28#32)) ⋆
            R)
        (isAligned_w32_add hpAl 8 (by decide)) (isAligned_w32_add hbAl 8 (by decide))
        rf1 dm1 cs1 tr1 ha0_1 hs1_1 ha2_1 hs0_1 ht0_1 hx27_1
        (by rw [hp8_4, hp8_8, hb8_4]; exact (congrFun (by ac_rfl) dm1).mp hd1)) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩
      ⟨rfl, hd2, ha0_2, hs1_2, ha2_2, hs0_2, ht0_2, hx27_2, ht2_2, hx26_2, ha1_2, hsp_2, hra_2,
        htr2⟩
    rw [hm2, hm3] at hd2 ht0_2
    dsimp only at hd2 ha0_2 hs1_2 ha2_2 hs0_2 ht0_2 hx27_2 ht2_2 hx26_2 ha1_2 hsp_2 hra_2 htr2
    rw [hp8_8] at ha0_2 hs1_2; rw [hb8_8] at ha2_2
    have hp16_4 : p + 16#32 + 4#32 = p + 20#32 := by rw [BitVec.add_assoc]; rfl
    have hp16_8 : p + 16#32 + 8#32 = p + 24#32 := by rw [BitVec.add_assoc]; rfl
    have hb16_4 : bPtr + 16#32 + 4#32 = bPtr + 20#32 := by rw [BitVec.add_assoc]; rfl
    have hb16_8 : bPtr + 16#32 + 8#32 = bPtr + 24#32 := by rw [BitVec.add_assoc]; rfl
    refine eventually_trans _ _ _ _
      (hstep2S 1 (Or.inl rfl) (w0 := t3) (t0 := t4) (t1 := t5) (b0 := b4) (b1 := b5)
        (F := Eq ((UInt32.ofBitVec m0.1).At p) ⋆ Eq ((UInt32.ofBitVec m1.1).At (p + 4#32)) ⋆
          Eq ((UInt32.ofBitVec m2.1).At (p + 8#32)) ⋆ Eq ((UInt32.ofBitVec m3.1).At (p + 12#32)) ⋆
          Eq ((UInt32.ofBitVec t6).At (p + 28#32)) ⋆ Eq (([] : List UInt8).At (p + 32#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b2).At (bPtr + 8#32)) ⋆ Eq ((UInt32.ofBitVec b3).At (bPtr + 12#32)) ⋆
          Eq ((UInt32.ofBitVec b6).At (bPtr + 24#32)) ⋆ Eq (([] : List UInt8).At (bPtr + 28#32)) ⋆
            R)
        (isAligned_w32_add hpAl 16 (by decide)) (isAligned_w32_add hbAl 16 (by decide))
        rf2 dm2 cs2 tr2 ha0_2 hs1_2 ha2_2 hs0_2 ht0_2 hx27_2
        (by rw [hp8_4, hp8_8, hb8_4] at hd2; rw [hp16_4, hp16_8, hb16_4]
            exact (congrFun (by ac_rfl) dm2).mp hd2)) ?_
    rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩
      ⟨rfl, hd3, ha0_3, hs1_3, ha2_3, hs0_3, ht0_3, hx27_3, ht2_3, hx26_3, ha1_3, hsp_3, hra_3,
        htr3⟩
    rw [hm4, hm5] at hd3 ht0_3
    dsimp only at hd3 ha0_3 hs1_3 ha2_3 hs0_3 ht0_3 hx27_3 ht2_3 hx26_3 ha1_3 hsp_3 hra_3 htr3
    rw [hp16_8] at ha0_3 hs1_3; rw [hb16_8] at ha2_3
    have hp24_4 : p + 24#32 + 4#32 = p + 28#32 := by rw [BitVec.add_assoc]; rfl
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h1Chk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0xe2 ∧
        (st.ms.data.dmem =⋆ WordsAt p [m0.1, m1.1, m2.1, m3.1, m4.1, m5.1, m6.1] ⋆
          Eq ((UInt32.ofBitVec t6).At (p + 28#32)) ⋆
          WordsAt bPtr [b0, b1, b2, b3, b4, b5, b6] ⋆ R) ∧
        st.ms.data.regs.get .t0 = m6.2 ∧ st.ms.data.regs.get .x27 = 0#32 ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
        st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr3 ++
          [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
          , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32 ]) ?_) ?_
    · unfold mn2Half1Body
      rw [hp16_4, hp16_8, hb16_4] at hd3
      refine mn2Step_sl (imm := 0) (oldW := t5) ha0_3 hs1_3 ha2_3 hs0_3 ht0_3
        (by rw [h0Eq]; ecancel) ⟨_, by rw [h0Eq, hp24_4]; ecancel⟩
        (F := Eq ((UInt32.ofBitVec m0.1).At p) ⋆ Eq ((UInt32.ofBitVec m1.1).At (p + 4#32)) ⋆
          Eq ((UInt32.ofBitVec m2.1).At (p + 8#32)) ⋆ Eq ((UInt32.ofBitVec m3.1).At (p + 12#32)) ⋆
          Eq ((UInt32.ofBitVec m4.1).At (p + 16#32)) ⋆ Eq ((UInt32.ofBitVec m5.1).At (p + 20#32)) ⋆
          Eq ((UInt32.ofBitVec t6).At (p + 28#32)) ⋆ Eq (([] : List UInt8).At (p + 32#32)) ⋆
          Eq ((UInt32.ofBitVec b0).At bPtr) ⋆ Eq ((UInt32.ofBitVec b1).At (bPtr + 4#32)) ⋆
          Eq ((UInt32.ofBitVec b2).At (bPtr + 8#32)) ⋆ Eq ((UInt32.ofBitVec b3).At (bPtr + 12#32)) ⋆
          Eq ((UInt32.ofBitVec b4).At (bPtr + 16#32)) ⋆
            Eq ((UInt32.ofBitVec b5).At (bPtr + 20#32)) ⋆
          Eq ((UInt32.ofBitVec b6).At (bPtr + 24#32)) ⋆ Eq (([] : List UInt8).At (bPtr + 28#32)) ⋆
            R)
        (by rw [h0Eq]; exact (congrFun (by ac_rfl) dm3).mp hd3)
        (by rw [h0Eq]; exact isAligned_w32_add hbAl 24 (by decide))
        (by rw [h0Eq, hp24_4]; exact isAligned_w32_add hpAl 28 (by decide))
        (by rw [h0Eq]; exact isAligned_w32_add hpAl 24 (by decide))
        fun r4 d4 hd4 ht0_4 hpr4 => ?_
      rw [h0Eq, hm6] at hd4; rw [hm6] at ht0_4
      refine sl_addi (v := 0#32)
        (by rw [hpr4 .x27 (by simp), hx27_3]; exact bv32_add_neg1_succ'' 0) fun r5 hr5 => ?_
      refine execStraightLineCT_nil ⟨rfl, ?_,
        (by rw [hr5]; rget_simp; exact ht0_4), (by rw [hr5]; rget_simp),
        (by rw [hr5]; rget_simp; rw [hpr4 .t2 (by simp), ht2_3, ht2_2, ht2_1]),
        (by rw [hr5]; rget_simp; rw [hpr4 .x26 (by simp), hx26_3, hx26_2, hx26_1]),
        (by rw [hr5]; rget_simp; rw [hpr4 .a1 (by simp), ha1_3, ha1_2, ha1_1]),
        (by rw [hr5]; rget_simp; rw [hpr4 .sp (by simp), hsp_3, hsp_2, hsp_1]),
        (by rw [hr5]; rget_simp; rw [hpr4 .ra (by simp), hra_3, hra_2, hra_1, hra]),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
      dsimp only
      rw [hW7, hW7]
      have hEmp : ([] : List UInt8).At (p + 28#32) = ([] : List UInt8).At (p + 32#32) := by
        apply Std.ExtHashMap.ext_getElem?
        intro k
        rw [get?_At [] (p + 28#32) k (by simp), get?_At [] (p + 32#32) k (by simp)]
        rfl
      rw [hEmp]
      exact (congrFun (by ac_rfl) d4).mp hd4
    · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ht0F, hx27F, ht2F, hx26F, ha1F, hspF, hraF, htrF⟩
      refine byteStepCT_beq_step hbeqFd (tgtOff := 0x116) (by decide) (by decide) ?_
      have htk : (dF.regs.get .x27 == dF.regs.get .x0) = true := by rw [hx27F, RegFile.get_x0]; rfl
      dsimp only; rw [htk]
      have hmw : macWords s [t0, t1, t2, t3, t4, t5, t6] [b0, b1, b2, b3, b4, b5, b6] cIn =
          ([m0.1, m1.1, m2.1, m3.1, m4.1, m5.1, m6.1], m6.2) := by
        simp only [macWords, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
      exact byteStepCT_jr_done hretFd hraF hraEv
        ⟨rfl, by rw [hmw]; exact hdF, by rw [hmw]; exact ht0F,
          ht2F, hx26F, ha1F, hspF, hraF,
          by dsimp only at htrF htr3 htr2 htr1 ⊢
             rw [fetchPcsOfLeak_append, fetchPcsOfLeak_append, htrF, htr3, htr2, htr1]
             simp only [fetchPcsOfLeak, mn2MacPcs, List.append_assoc, List.cons_append,
               List.nil_append]; rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
