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

private abbrev u32 (v a : BitVec 32) : Mem 32 → Prop := Eq ((UInt32.ofBitVec v).At a)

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
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
    omega
  unfold rvMulhu
  simp only [BitVec.toNat_mul, BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hprod,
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
  have hs := s.isLt
  have hb := bi.isLt
  have ht := ti.isLt
  have hc := cIn.isLt
  have hprod : s.toNat * bi.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hadd1 : (rvMulhu s bi + k1).toNat = (rvMulhu s bi).toNat + k1.toNat := by
    rw [BitVec.toNat_add]
    omega
  have hadd2 : (rvMulhu s bi + k1 + k2).toNat = (rvMulhu s bi).toNat + k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, hadd1]
    omega
  rw [hadd2]
  omega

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
    cases ts with
    | cons _ _ => simp at ht
    | nil =>
      cases bs with
      | cons _ _ => simp at hb
      | nil => simp [macWords, evalWords32_nil]
  | succ k ih =>
    intro ts bs c ht hb
    cases ts with
    | nil => simp at ht
    | cons ti tr =>
      cases bs with
      | nil => simp at hb
      | cons bi br =>
        have h1 := macLimb_spec s bi ti c
        have ⟨hlen, heval⟩ :=
          ih tr br (macLimb s bi ti c).2 (by simp at ht; omega) (by simp at hb; omega)
        simp only [macWords, List.length_cons, evalWords32_cons]
        refine ⟨by omega, ?_⟩
        rw [show 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm], Nat.mul_assoc]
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

private theorem mn2Mac_chks :
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0xbc) mn2Half1Body = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0xe2) =
      some (4, ⟨.BEQ .x27 .x0 (.int64 52)⟩) ∧
    checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0xe6) mn2Half2Body = true ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x112) =
      some (4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩) ∧
    fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x116) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]
    decide
  exact ⟨checkStraightLineBlock_of_halfStream (h0 := 94) hfit (by decide)
      (c2ModNMul_slice (pre := []) (mid := mn2Half1Body)
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    fetchDecode_of_halfStream_single (h0 := 113) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body) (mid := [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    checkStraightLineBlock_of_halfStream (h0 := 115) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)])
        (mid := mn2Half2Body)
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    fetchDecode_of_halfStream_single (h0 := 137) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body)
        (mid := [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide)),
    fetchDecode_of_halfStream_single (h0 := 139) hfit (by decide)
      (c2ModNMul_slice (pre := mn2Half1Body ++ [(4, ⟨.BEQ .x27 .x0 (.int64 52)⟩)] ++ mn2Half2Body ++
        [(4, ⟨.BNE .x27 .x0 (.int64 (-86))⟩)]) (mid := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)])
        (by simpa [List.append_assoc] using c2ModNMul_stream_ok) (by decide))⟩

/-! ## 3. `mn2_mac_loop` (`0x06a0`) CT Spec (Both `n = 8` In-Place & `n = 7` Shifted!) -/

private theorem bv32_add_neg1_succ'' (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
    BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

private noncomputable def mn2H1Pcs : List (BitVec 32) :=
  [ 0x06a0#32, 0x06a2#32, 0x06a6#32, 0x06aa#32, 0x06ae#32, 0x06b0#32
  , 0x06b4#32, 0x06b6#32, 0x06ba#32, 0x06be#32, 0x06c2#32, 0x06c4#32 ]

private noncomputable def mn2H2Pcs : List (BitVec 32) :=
  [ 0x06c6#32, 0x06ca#32, 0x06cc#32, 0x06d0#32, 0x06d4#32, 0x06d8#32, 0x06da#32
  , 0x06de#32, 0x06e0#32, 0x06e4#32, 0x06e8#32, 0x06ec#32, 0x06ee#32
  , 0x06f0#32, 0x06f2#32, 0x06f4#32 ]

private noncomputable def mn2PairPcs : List (BitVec 32) :=
  mn2H1Pcs ++ mn2H2Pcs ++ [0x06f6#32]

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
    (hbM : dm =⋆ u32 bi (bPtr + imm.toBitVec.setWidth 32) ⋆ Rb)
    (htM : ∃ Rt, dm =⋆ u32 ti (srcT + imm.toBitVec.setWidth 32) ⋆ Rt)
    (hoM : dm =⋆ u32 oldW (dst + imm.toBitVec.setWidth 32) ⋆ F)
    (hbAl : isAligned .W32 (bPtr + imm.toBitVec.setWidth 32) = true)
    (htAl : isAligned .W32 (srcT + imm.toBitVec.setWidth 32) = true)
    (hoAl : isAligned .W32 (dst + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ (rf' : RegFile 32) (dm' : Mem 32),
      (dm' =⋆ u32 (macLimb s bi ti cIn).1 (dst + imm.toBitVec.setWidth 32) ⋆ F) →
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
  let lo := s * bi
  let hi := rvMulhu s bi
  let t1 := ti + lo
  let k1 : BitVec 32 := if t1.ult lo then 1#32 else 0#32
  let t2 := t1 + cIn
  let k2 : BitVec 32 := if t2.ult cIn then 1#32 else 0#32
  refine sl_lw (v := bi) (by rw [ha2]; exact hbM) (by rw [ha2]; exact hbAl) fun r1 hr1 => ?_
  rw [ha2]
  refine sl_mul (v := lo) (by rw [hr1]; rget_simp; rw [hs0]) fun r2 hr2 => ?_
  refine sl_mulhu (v := hi) (by rw [hr2, hr1]; rget_simp; rw [hs0]) fun r3 hr3 => ?_
  have hs1_3 : r3.get .s1 = srcT := by
    rw [hr3, hr2, hr1]
    rget_simp
    exact hs1
  refine sl_lw (v := ti) (by rw [hs1_3]; exact htMem) (by rw [hs1_3]; exact htAl) fun r4 hr4 => ?_
  rw [hs1_3]
  refine sl_add (v := t1) (by rw [hr4, hr3, hr2]; rget_simp; rfl) fun r5 hr5 => ?_
  refine sl_sltu (v := k1) (by rw [hr5, hr4, hr3, hr2]; rget_simp; rfl) fun r6 hr6 => ?_
  refine sl_add (v :=
    t2) (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r7 hr7 => ?_
  refine sl_sltu (v := k2) (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ht0])
    fun r8 hr8 => ?_
  have ha0_8 : r8.get .a0 = dst := by
    rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
    rget_simp
    exact ha0
  refine sl_sw (old := UInt32.ofBitVec oldW) (R := F) (by rw [ha0_8]; exact hoM)
    (by rw [ha0_8]; exact hoAl) fun d1 hd1 => ?_
  rw [ha0_8, show r8.get .gp = t2 by rw [hr8, hr7]; rget_simp] at hd1
  rw [ha0_8]
  refine sl_add (v := hi + k1) (by rw [hr8, hr7, hr6, hr5, hr4, hr3]; rget_simp) fun r9 hr9 => ?_
  refine sl_add (v := hi + k1 + k2) (by rw [hr9, hr8]; rget_simp) fun r10 hr10 => ?_
  simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
  refine hk r10 d1 hd1 (by rw [hr10]; rget_simp; rfl) fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
     rget_simp)

private theorem mn2H1_ct {k : Nat} (hk : k < 8)
    {dst srcT bPtr s bi ti oldW cIn : BitVec 32} {F Rb : Mem 32 → Prop}
    (hdstAl : isAligned .W32 dst = true) (hsrcAl : isAligned .W32 srcT = true)
    (hbAl : isAligned .W32 bPtr = true)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = dst) (hs1 : rf0.get .s1 = srcT) (ha2 : rf0.get .a2 = bPtr)
    (hs0 : rf0.get .s0 = s) (ht0 : rf0.get .t0 = cIn) (hx27 : rf0.get .x27 =
      BitVec.ofNat 32 (k + 1))
    (hbM : dm0 =⋆ u32 bi bPtr ⋆ Rb) (htM : ∃ Rt, dm0 =⋆ u32 ti srcT ⋆ Rt)
    (hoM : dm0 =⋆ u32 oldW dst ⋆ F) :
    let p0 := macLimb s bi ti cIn
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = (if k = 0 then pcAt 0x05e4#32 0x116 else pcAt 0x05e4#32 0xe6) ∧
        (st.ms.data.dmem =⋆ u32 p0.1 dst ⋆ F) ∧
        st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .s1 = srcT ∧
        st.ms.data.regs.get .a2 = bPtr ∧ st.ms.data.regs.get .s0 = s ∧
        st.ms.data.regs.get .t0 = p0.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
        st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = rf0.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2H1Pcs ++ [0x06c6#32])
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ := by
  obtain ⟨h1Chk, hbeqFd, _⟩ := mn2Mac_chks
  obtain ⟨p0, hp0⟩ : ∃ x, macLimb s bi ti cIn = x := ⟨_, rfl⟩
  have h0Eq : ∀ q : BitVec 32, q + (0 : Int64).toBitVec.setWidth 32 = q := BitVec.add_zero
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h1Chk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0xe2 ∧ (st.ms.data.dmem =⋆ u32 p0.1 dst ⋆ F) ∧
      st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .s1 = srcT ∧
      st.ms.data.regs.get .a2 = bPtr ∧ st.ms.data.regs.get .s0 = s ∧
      st.ms.data.regs.get .t0 = p0.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
      st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
      st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
      st.ms.data.regs.get .ra = rf0.get .ra ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2H1Pcs) ?_) ?_
  · unfold mn2Half1Body
    refine mn2Step_sl (imm := 0) ha0 hs1 ha2 hs0 ht0
      (by rw [h0Eq]; exact hbM) (by rw [h0Eq]; exact htM) (by rw [h0Eq]; exact hoM)
      (by rw [h0Eq]; exact hbAl) (by rw [h0Eq]; exact hsrcAl) (by rw [h0Eq]; exact hdstAl)
      fun r1 d1 hd1 ht0_1 hpr1 => ?_
    rw [h0Eq, hp0] at hd1
    rw [hp0] at ht0_1
    refine sl_addi (v := BitVec.ofNat 32 k)
      (by rw [hpr1 .x27 (by simp), hx27]; exact bv32_add_neg1_succ'' k) fun r2 hr2 => ?_
    refine execStraightLineCT_nil ⟨rfl, hd1,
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
      by
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, mn2H1Pcs, List.append_assoc, List.cons_append, List.nil_append]
        rfl⟩
  · rintro ⟨⟨d1, _⟩, tr1⟩
      ⟨rfl, hd1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, ht2_1, hx26_1, ha1_1, hsp_1, hra_1,
        htr1⟩
    refine byteStepCT_beq_step hbeqFd (tgtOff := 0x116) (by decide) (by decide) ?_
    dsimp only
    have hbeq : (d1.regs.get .x27 == d1.regs.get .x0) = decide (k = 0) := by
      rw [hx27_1, RegFile.get_x0]
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
    rw [hbeq]
    refine .done _ ⟨by cases hk0 : decide (k = 0) <;> simp_all,
      by simpa [hp0] using hd1, ha0_1, hs1_1, ha2_1, hs0_1, by simpa [hp0] using ht0_1,
      hx27_1, ht2_1, hx26_1, ha1_1, hsp_1, hra_1,
      by
        rw [fetchPcsOfLeak_append, htr1]
        simp only [fetchPcsOfLeak, List.append_assoc]
        rfl⟩

private theorem mn2H2_ct {k : Nat} (hk : k < 8)
    {dst srcT bPtr s bi ti oldW cIn : BitVec 32} {F Rb : Mem 32 → Prop}
    (hdstAl : isAligned .W32 dst = true) (hsrcAl : isAligned .W32 srcT = true)
    (hbAl : isAligned .W32 bPtr = true)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = dst) (hs1 : rf0.get .s1 = srcT) (ha2 : rf0.get .a2 = bPtr)
    (hs0 : rf0.get .s0 = s) (ht0 : rf0.get .t0 = cIn) (hx27 : rf0.get .x27 =
      BitVec.ofNat 32 (k + 1))
    (hbM : dm0 =⋆ u32 bi (bPtr + 4#32) ⋆ Rb) (htM : ∃ Rt, dm0 =⋆ u32 ti (srcT + 4#32) ⋆ Rt)
    (hoM : dm0 =⋆ u32 oldW (dst + 4#32) ⋆ F) :
    let p1 := macLimb s bi ti cIn
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = (if k = 0 then pcAt 0x05e4#32 0x116 else pcAt 0x05e4#32 0xbc) ∧
        (st.ms.data.dmem =⋆ u32 p1.1 (dst + 4#32) ⋆ F) ∧
        st.ms.data.regs.get .a0 = dst + 8#32 ∧ st.ms.data.regs.get .s1 = srcT + 8#32 ∧
        st.ms.data.regs.get .a2 = bPtr + 8#32 ∧ st.ms.data.regs.get .s0 = s ∧
        st.ms.data.regs.get .t0 = p1.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
        st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = rf0.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2H2Pcs.tail ++ [0x06f6#32])
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xe6⟩, tr0⟩ := by
  obtain ⟨_, _, h2Chk, hbneFd, _⟩ := mn2Mac_chks
  obtain ⟨p1, hp1⟩ : ∃ x, macLimb s bi ti cIn = x := ⟨_, rfl⟩
  have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) h2Chk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x112 ∧ (st.ms.data.dmem =⋆ u32 p1.1 (dst + 4#32) ⋆ F) ∧
      st.ms.data.regs.get .a0 = dst + 8#32 ∧ st.ms.data.regs.get .s1 = srcT + 8#32 ∧
      st.ms.data.regs.get .a2 = bPtr + 8#32 ∧ st.ms.data.regs.get .s0 = s ∧
      st.ms.data.regs.get .t0 = p1.2 ∧ st.ms.data.regs.get .x27 = BitVec.ofNat 32 k ∧
      st.ms.data.regs.get .t2 = rf0.get .t2 ∧ st.ms.data.regs.get .x26 = rf0.get .x26 ∧
      st.ms.data.regs.get .a1 = rf0.get .a1 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
      st.ms.data.regs.get .ra = rf0.get .ra ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2H2Pcs.tail) ?_) ?_
  · unfold mn2Half2Body
    refine mn2Step_sl (imm := 4) ha0 hs1 ha2 hs0 ht0
      (by rw [h4Eq]; exact hbM) (by rw [h4Eq]; exact htM) (by rw [h4Eq]; exact hoM)
      (by rw [h4Eq]; exact isAligned_w32_add hbAl 4 (by decide))
      (by rw [h4Eq]; exact isAligned_w32_add hsrcAl 4 (by decide))
      (by rw [h4Eq]; exact isAligned_w32_add hdstAl 4 (by decide))
      fun r3 d2 hd2 ht0_2 hpr3 => ?_
    rw [h4Eq, hp1] at hd2
    rw [hp1] at ht0_2
    refine sl_addi (v := dst + 8#32) (by rw [hpr3 .a0 (by simp), ha0]; rfl) fun r4 hr4 => ?_
    refine sl_addi (v := srcT + 8#32)
      (by rw [hr4]; rget_simp; rw [hpr3 .s1 (by simp), hs1]; rfl) fun r5 hr5 => ?_
    refine sl_addi (v := bPtr + 8#32)
      (by rw [hr5, hr4]; rget_simp; rw [hpr3 .a2 (by simp), ha2]; rfl) fun r6 hr6 => ?_
    refine sl_addi (v := BitVec.ofNat 32 k)
      (by rw [hr6, hr5, hr4]; rget_simp; rw [hpr3 .x27 (by simp), hx27]
          exact bv32_add_neg1_succ'' k) fun r7 hr7 => ?_
    refine execStraightLineCT_nil ⟨rfl, hd2,
      (by rw [hr7, hr6, hr5, hr4]; rget_simp), (by rw [hr7, hr6, hr5]; rget_simp),
      (by rw [hr7, hr6]; rget_simp),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; rw [hpr3 .s0 (by simp), hs0]),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact ht0_2), (by rw [hr7]; rget_simp),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact hpr3 .t2 (by simp)),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact hpr3 .x26 (by simp)),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact hpr3 .a1 (by simp)),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact hpr3 .sp (by simp)),
      (by rw [hr7, hr6, hr5, hr4]; rget_simp; exact hpr3 .ra (by simp)),
      by
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, mn2H2Pcs, List.tail_cons, List.append_assoc,
          List.cons_append, List.nil_append]
        rfl⟩
  · rintro ⟨⟨dF, _⟩, trF⟩
      ⟨rfl, hdF, ha0F, hs1F, ha2F, hs0F, ht0F, hx27F, ht2F, hx26F, ha1F, hspF, hraF, htrF⟩
    refine byteStepCT_bne_step hbneFd (tgtOff := 0xbc) (by decide) (by decide) ?_
    dsimp only
    have hbne : (dF.regs.get .x27 != dF.regs.get .x0) = !decide (k = 0) := by
      rw [hx27F, RegFile.get_x0]
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
    rw [hbne]
    refine .done _ ⟨by cases hk0 : decide (k = 0) <;> simp_all,
      by simpa [hp1] using hdF, ha0F, hs1F, ha2F, hs0F, by simpa [hp1] using ht0F,
      hx27F, ht2F, hx26F, ha1F, hspF, hraF,
      by
        rw [fetchPcsOfLeak_append, htrF]
        simp only [fetchPcsOfLeak, List.append_assoc]
        rfl⟩

private theorem wordsAt_cons2 (q w0 w1 : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt q (w0 :: w1 :: ws) = u32 w0 q ⋆ u32 w1 (q + 4#32) ⋆ WordsAt (q + 8#32) ws := by
  simp only [WordsAt, u32, BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl]
  ac_rfl

private theorem mn2PairPcs_eq :
    mn2H1Pcs ++ [0x06c6#32] ++ mn2H2Pcs.tail ++ [0x06f6#32] = mn2PairPcs := rfl

private theorem mn2MacPcs_step2 (m : Nat) :
    mn2MacPcs (2 * (m + 2)) = mn2PairPcs ++ mn2MacPcs (2 * (m + 1)) := by
  rw [show 2 * (m + 2) = (2 * m + 1) + 3 by omega, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  rfl

private theorem mn2MacPcs_step2_odd (m : Nat) :
    mn2MacPcs (2 * (m + 1) + 1) = mn2PairPcs ++ mn2MacPcs (2 * m + 1) := by
  rw [show 2 * (m + 1) + 1 = (2 * m) + 3 by omega]
  rfl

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
  obtain ⟨_, _, _, _, hretFd⟩ := mn2Mac_chks
  suffices hloop : ∀ (m : Nat), m < 4 →
      ∀ {p bPtr s cIn : BitVec 32} {ts bs : List (BitVec 32)} {R : Mem 32 → Prop},
      isAligned .W32 p = true → isAligned .W32 bPtr = true →
      ts.length = 2 * (m + 1) → bs.length = 2 * (m + 1) →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = p → rf0.get .s1 = p → rf0.get .a2 = bPtr →
      rf0.get .s0 = s → rf0.get .t0 = cIn → rf0.get .x27 = BitVec.ofNat 32 (2 * (m + 1)) →
      rf0.get .ra = ra →
      (dm0 =⋆ WordsAt p ts ⋆ WordsAt bPtr bs ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          (st.ms.data.dmem =⋆ WordsAt p (macWords s ts bs cIn).1 ⋆ WordsAt bPtr bs ⋆ R) ∧
          st.ms.data.regs.get .t0 = (macWords s ts bs cIn).2 ∧
          st.ms.data.regs.get .x26 = rf0.get .x26 ∧
          st.ms.data.regs.get .a1 = rf0.get .a1 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2MacPcs (2 * (m + 1)))
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ from
    hloop 3 (by decide) hpAl hbAl htL hbL rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27 hra hmem
  intro m
  induction m with
  | zero =>
    intro _ p bPtr s cIn ts bs R hpAl hbAl htL hbL rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27
      hra hmem
    match ts, bs, htL, hbL with
    | [t0, t1], [b0, b1], _, _ =>
      rw [wordsAt_cons2, wordsAt_cons2] at hmem
      refine eventually_trans _ _ _ _
        (mn2H1_ct (k := 1) (by decide) hpAl hpAl hbAl rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27
          (Rb := _) (by ecancel) ⟨_, by ecancel⟩
          (F := u32 t1 (p + 4#32) ⋆ WordsAt (p + 8#32) [] ⋆ u32 b0 bPtr ⋆ u32 b1 (bPtr + 4#32) ⋆
            WordsAt (bPtr + 8#32) [] ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨hpc1, hd1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, _, hx26_1, ha1_1, hsp_1, hra_1,
          htr1⟩
      dsimp only at hpc1
      subst hpc1
      refine eventually_trans _ _ _ _
        (mn2H2_ct (k := 0) (by decide) hpAl hpAl hbAl rf1 dm1 cs1 tr1 ha0_1 hs1_1 ha2_1 hs0_1 ht0_1
          hx27_1 (Rb := _) (by ecancel) ⟨_, by ecancel⟩
          (F := u32 (macLimb s b0 t0 cIn).1 p ⋆ WordsAt (p + 8#32) [] ⋆ u32 b0 bPtr ⋆
            u32 b1 (bPtr + 4#32) ⋆ WordsAt (bPtr + 8#32) [] ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨d2, _⟩, tr2⟩
        ⟨hpc2, hd2, _, _, _, _, ht0_2, _, _, hx26_2, ha1_2, hsp_2, hra_2, htr2⟩
      dsimp only at hpc2
      subst hpc2
      exact byteStepCT_jr_done hretFd (hra_2.trans (hra_1.trans hra)) hraEv
        ⟨rfl, by simp only [macWords, wordsAt_cons2]; ecancel, ht0_2,
          hx26_2.trans hx26_1, ha1_2.trans ha1_1, hsp_2.trans hsp_1, hra_2.trans (hra_1.trans hra),
          by
            rw [fetchPcsOfLeak_append, htr2, htr1]
            simp only [fetchPcsOfLeak, mn2MacPcs, mn2H1Pcs, mn2H2Pcs, List.tail_cons,
              List.append_assoc, List.cons_append, List.nil_append]
            rfl⟩
  | succ m ih =>
    intro hm p bPtr s cIn ts bs R hpAl hbAl htL hbL rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27
      hra hmem
    match ts, bs, htL, hbL with
    | t0 :: t1 :: tr, b0 :: b1 :: br, htL, hbL =>
      have htrL : tr.length = 2 * (m + 1) := by
        simp at htL
        omega
      have hbrL : br.length = 2 * (m + 1) := by
        simp at hbL
        omega
      rw [wordsAt_cons2, wordsAt_cons2] at hmem
      refine eventually_trans _ _ _ _
        (mn2H1_ct (k := 2 * m + 3) (by omega) hpAl hpAl hbAl rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0
          (by simpa [show 2 * (m + 1 + 1) = (2 * m + 3) + 1 by omega] using hx27)
          (Rb := _) (by ecancel) ⟨_, by ecancel⟩
          (F := u32 t1 (p + 4#32) ⋆ WordsAt (p + 8#32) tr ⋆ u32 b0 bPtr ⋆ u32 b1 (bPtr + 4#32) ⋆
            WordsAt (bPtr + 8#32) br ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨hpc1, hd1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, _, hx26_1, ha1_1, hsp_1, hra_1,
          htr1⟩
      dsimp only at hpc1
      subst hpc1
      refine eventually_trans _ _ _ _
        (mn2H2_ct (k := 2 * (m + 1)) (by omega) hpAl hpAl hbAl rf1 dm1 cs1 tr1 ha0_1 hs1_1 ha2_1
          hs0_1 ht0_1 (by simpa [show 2 * m + 3 = 2 * (m + 1) + 1 by omega] using hx27_1)
          (Rb := _) (by ecancel) ⟨_, by ecancel⟩
          (F := u32 (macLimb s b0 t0 cIn).1 p ⋆ WordsAt (p + 8#32) tr ⋆ u32 b0 bPtr ⋆
            u32 b1 (bPtr + 4#32) ⋆ WordsAt (bPtr + 8#32) br ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩
        ⟨hpc2, hd2, ha0_2, hs1_2, ha2_2, hs0_2, ht0_2, hx27_2, _, hx26_2, ha1_2, hsp_2, hra_2,
          htr2⟩
      rw [show (if 2 * (m + 1) = 0 then pcAt 0x05e4#32 0x116 else pcAt 0x05e4#32 0xbc) =
        pcAt 0x05e4#32 0xbc by rw [ite_eq_right (by omega)]] at hpc2
      subst hpc2
      refine eventually_trans _ _ _ _
        (ih (by omega) (isAligned_w32_add hpAl 8 (by decide))
          (isAligned_w32_add hbAl 8 (by decide)) htrL hbrL rf2 dm2 cs2 tr2 ha0_2 hs1_2 ha2_2 hs0_2
          ht0_2 hx27_2 (hra_2.trans (hra_1.trans hra))
          (R := u32 (macLimb s b0 t0 cIn).1 p ⋆
            u32 (macLimb s b1 t1 (macLimb s b0 t0 cIn).2).1 (p + 4#32) ⋆
            u32 b0 bPtr ⋆ u32 b1 (bPtr + 4#32) ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨hpcF, hdF, ht0F, hx26F, ha1F, hspF, hraF, htrF⟩
      refine .done _ ⟨hpcF, by simp only [macWords, wordsAt_cons2]; ecancel, ht0F,
        hx26F.trans (hx26_2.trans hx26_1), ha1F.trans (ha1_2.trans ha1_1),
        hspF.trans (hsp_2.trans hsp_1), hraF,
        by
          rw [htrF, htr2, htr1, mn2MacPcs_step2, ← mn2PairPcs_eq]
          simp only [List.append_assoc]⟩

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
  obtain ⟨_, _, _, _, hretFd⟩ := mn2Mac_chks
  have hEmp : ∀ a b : BitVec 32, ([] : List UInt8).At a = ([] : List UInt8).At b := fun a b => by
    apply Std.ExtHashMap.ext_getElem?
    intro k
    rw [get?_At [] a k (by simp), get?_At [] b k (by simp)]
    rfl
  suffices hloop : ∀ (m : Nat), m < 4 →
      ∀ {p bPtr s cIn old0 : BitVec 32} {ts bs : List (BitVec 32)} {R : Mem 32 → Prop},
      isAligned .W32 p = true → isAligned .W32 bPtr = true →
      ts.length = 2 * m + 1 → bs.length = 2 * m + 1 →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = p → rf0.get .s1 = p + 4#32 → rf0.get .a2 = bPtr →
      rf0.get .s0 = s → rf0.get .t0 = cIn → rf0.get .x27 = BitVec.ofNat 32 (2 * m + 1) →
      rf0.get .ra = ra →
      (dm0 =⋆ u32 old0 p ⋆ WordsAt (p + 4#32) ts ⋆ WordsAt bPtr bs ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          (st.ms.data.dmem =⋆ WordsAt p (macWords s ts bs cIn).1 ⋆
            u32 (ts.getD (2 * m) 0#32) (p + BitVec.ofNat 32 (4 * (2 * m + 1))) ⋆
            WordsAt bPtr bs ⋆ R) ∧
          st.ms.data.regs.get .t0 = (macWords s ts bs cIn).2 ∧
          st.ms.data.regs.get .t2 = rf0.get .t2 ∧
          st.ms.data.regs.get .x26 = rf0.get .x26 ∧
          st.ms.data.regs.get .a1 = rf0.get .a1 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ mn2MacPcs (2 * m + 1))
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0xbc⟩, tr0⟩ from
    hloop 3 (by decide) hpAl hbAl htL hbL rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27 hra hmem
  intro m
  induction m with
  | zero =>
    intro _ p bPtr s cIn old0 ts bs R hpAl hbAl htL hbL rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0
      hx27 hra hmem
    match ts, bs, htL, hbL with
    | [t0], [b0], _, _ =>
      simp only [WordsAt, BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl] at hmem
      refine eventually_trans _ _ _ _
        (mn2H1_ct (k := 0) (by decide) hpAl (isAligned_w32_add hpAl 4 (by decide)) hbAl
          rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0 hx27
          (Rb := _) (by ecancel) ⟨_, by ecancel⟩
          (F := u32 t0 (p + 4#32) ⋆ Eq (([] : List UInt8).At (p + 8#32)) ⋆ u32 b0 bPtr ⋆
            Eq (([] : List UInt8).At (bPtr + 4#32)) ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨d1, _⟩, tr1⟩
        ⟨hpc1, hd1, _, _, _, _, ht0_1, _, ht2_1, hx26_1, ha1_1, hsp_1, hra_1, htr1⟩
      dsimp only at hpc1
      subst hpc1
      exact byteStepCT_jr_done hretFd (hra_1.trans hra) hraEv
        ⟨rfl, by
          simp only [macWords, WordsAt, u32, List.getD, Nat.mul_zero, Nat.zero_add, Nat.mul_one,
            List.getElem?_cons_zero, Option.getD]
          rw [hEmp (p + 4#32) (p + 8#32)]
          ecancel,
          ht0_1, ht2_1, hx26_1, ha1_1, hsp_1, hra_1.trans hra,
          by
            rw [fetchPcsOfLeak_append, htr1]
            simp only [fetchPcsOfLeak, mn2MacPcs, mn2H1Pcs, List.append_assoc,
              List.cons_append, List.nil_append]
            rfl⟩
  | succ m ih =>
    intro hm p bPtr s cIn old0 ts bs R hpAl hbAl htL hbL rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0
      hx27 hra hmem
    match ts, bs, htL, hbL with
    | t0 :: t1 :: tr, b0 :: b1 :: br, htL, hbL =>
      have htrL : tr.length = 2 * m + 1 := by
        simp at htL
        omega
      have hbrL : br.length = 2 * m + 1 := by
        simp at hbL
        omega
      rw [wordsAt_cons2, wordsAt_cons2] at hmem
      have hq8 : p + 4#32 + 4#32 = p + 8#32 := by
        rw [BitVec.add_assoc]
        rfl
      have hq12 : p + 4#32 + 8#32 = p + 8#32 + 4#32 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]
        rfl
      rw [hq8, hq12] at hmem
      refine eventually_trans _ _ _ _
        (mn2H1_ct (k := 2 * m + 2) (by omega) hpAl (isAligned_w32_add hpAl 4 (by decide)) hbAl
          rf0 dm0 csrs0 tr0 ha0 hs1 ha2 hs0 ht0
          (by simpa [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega] using hx27)
          (Rb := _) (by ecancel) ⟨_, by ecancel⟩
          (F := u32 t0 (p + 4#32) ⋆ u32 t1 (p + 8#32) ⋆ WordsAt (p + 8#32 + 4#32) tr ⋆
            u32 b0 bPtr ⋆ u32 b1 (bPtr + 4#32) ⋆ WordsAt (bPtr + 8#32) br ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨hpc1, hd1, ha0_1, hs1_1, ha2_1, hs0_1, ht0_1, hx27_1, ht2_1, hx26_1, ha1_1, hsp_1, hra_1,
          htr1⟩
      dsimp only at hpc1
      subst hpc1
      refine eventually_trans _ _ _ _
        (mn2H2_ct (k := 2 * m + 1) (by omega) hpAl (isAligned_w32_add hpAl 4 (by decide)) hbAl
          rf1 dm1 cs1 tr1 ha0_1 hs1_1 ha2_1 hs0_1 ht0_1
          (by simpa [show 2 * m + 2 = (2 * m + 1) + 1 by omega] using hx27_1)
          (Rb := _) (by ecancel) ⟨_, by rw [hq8]; ecancel⟩
          (F := u32 (macLimb s b0 t0 cIn).1 p ⋆ u32 t1 (p + 8#32) ⋆ WordsAt (p + 8#32 + 4#32) tr ⋆
            u32 b0 bPtr ⋆ u32 b1 (bPtr + 4#32) ⋆ WordsAt (bPtr + 8#32) br ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩
        ⟨hpc2, hd2, ha0_2, hs1_2, ha2_2, hs0_2, ht0_2, hx27_2, ht2_2, hx26_2, ha1_2, hsp_2, hra_2,
          htr2⟩
      dsimp only at hpc2
      subst hpc2
      refine eventually_trans _ _ _ _
        (ih (by omega) (isAligned_w32_add hpAl 8 (by decide))
          (isAligned_w32_add hbAl 8 (by decide)) htrL hbrL rf2 dm2 cs2 tr2 ha0_2
          (by rw [hs1_2, hq12]) ha2_2 hs0_2 ht0_2 hx27_2 (hra_2.trans (hra_1.trans hra))
          (old0 := t1)
          (R := u32 (macLimb s b0 t0 cIn).1 p ⋆
            u32 (macLimb s b1 t1 (macLimb s b0 t0 cIn).2).1 (p + 4#32) ⋆
            u32 b0 bPtr ⋆ u32 b1 (bPtr + 4#32) ⋆ R) (by ecancel)) ?_
      rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨hpcF, hdF, ht0F, ht2F, hx26F, ha1F, hspF, hraF, htrF⟩
      have hOff : p + 8#32 + BitVec.ofNat 32 (4 * (2 * m + 1)) =
          p + BitVec.ofNat 32 (4 * (2 * (m + 1) + 1)) := by
        rw [BitVec.add_assoc, show (8#32 : BitVec 32) = BitVec.ofNat 32 8 from rfl,
          ← BitVec.ofNat_add, show 8 + 4 * (2 * m + 1) = 4 * (2 * (m + 1) + 1) by omega]
      have hGetD : (t0 :: t1 :: tr).getD (2 * (m + 1)) 0#32 = tr.getD (2 * m) 0#32 := by
        rw [show 2 * (m + 1) = (2 * m) + 2 by omega]
        rfl
      have hmw1 : (macWords s (t0 :: t1 :: tr) (b0 :: b1 :: br) cIn).1 =
          (macLimb s b0 t0 cIn).1 :: (macLimb s b1 t1 (macLimb s b0 t0 cIn).2).1 ::
          (macWords s tr br (macLimb s b1 t1 (macLimb s b0 t0 cIn).2).2).1 := rfl
      refine .done _ ⟨hpcF, by
        rw [hmw1, wordsAt_cons2, wordsAt_cons2, hGetD]
        rw [hOff] at hdF
        ecancel,
        ht0F, ht2F.trans (ht2_2.trans ht2_1), hx26F.trans (hx26_2.trans hx26_1),
        ha1F.trans (ha1_2.trans ha1_1), hspF.trans (hsp_2.trans hsp_1), hraF,
        by
          rw [htrF, htr2, htr1, mn2MacPcs_step2_odd, ← mn2PairPcs_eq]
          simp only [List.append_assoc]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
