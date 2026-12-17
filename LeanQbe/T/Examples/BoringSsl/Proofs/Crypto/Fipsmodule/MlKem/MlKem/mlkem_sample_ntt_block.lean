/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `mlkem_sample_ntt_block`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private def sampleStepFn (blk : List UInt8) (acc : Poly × Nat) (j : Nat) : Poly × Nat :=
  if acc.2 >= mlkemN then acc
  else
    let off := 3 * j
    let b0 := (blk.getD off 0).toNat
    let b1 := (blk.getD (off + 1) 0).toNat
    let b2 := (blk.getD (off + 2) 0).toNat
    let d1 := b0 + 256 * (b1 % 16)
    let d2 := (b1 / 16) + 16 * b2
    let (p1, n1) := if d1 < mlkemQ then (acc.1.set acc.2 d1, acc.2 + 1) else acc
    if d2 < mlkemQ && n1 < mlkemN then (p1.set n1 d2, n1 + 1) else (p1, n1)

private def sampleBlockPrefix (out0 : Poly) (pos0 : Nat) (blk : List UInt8) (k : Nat) :
    Poly × Nat :=
  (List.range k).foldl (sampleStepFn blk) (out0, pos0)

private theorem sampleBlockPrefix_full (out0 : Poly) (pos0 : Nat) (blk : List UInt8) :
    sampleBlockPrefix out0 pos0 blk 56 = sampleNTTBlockStep out0 pos0 blk := rfl

private theorem sampleBlockPrefix_step (out0 : Poly) (pos0 : Nat) (blk : List UInt8) (k : Nat) :
    sampleBlockPrefix out0 pos0 blk (k + 1) =
      sampleStepFn blk (sampleBlockPrefix out0 pos0 blk k) k := by
  unfold sampleBlockPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sampleBlockPrefix_done_freeze (out0 : Poly) (pos0 : Nat) (blk : List UInt8) :
    ∀ k ≤ 56, (sampleBlockPrefix out0 pos0 blk k).2 ≥ mlkemN →
      sampleNTTBlockStep out0 pos0 blk = sampleBlockPrefix out0 pos0 blk k := by
  intro k hk hge
  have hgo : ∀ d, k + d ≤ 56 →
      sampleBlockPrefix out0 pos0 blk (k + d) = sampleBlockPrefix out0 pos0 blk k := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [show k + (d + 1) = (k + d) + 1 by omega, sampleBlockPrefix_step, ih (by omega)]
      unfold sampleStepFn; simp [hge]
  have h56 := hgo (56 - k) (by omega)
  rw [Nat.add_sub_cancel' hk] at h56
  exact h56

private theorem bv32_zext16_sshiftRight (v : BitVec 16) (k : Nat) :
    (BitVec.setWidth 32 v).sshiftRight k = BitVec.setWidth 32 v >>> k := by
  have hmsb : (BitVec.setWidth 32 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hv := v.isLt
    have hlt : (BitVec.setWidth 32 v).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]

private theorem sample_bv_pair (b0 b1 b2 : UInt8) :
    BitVec.setWidth 16
      (BitVec.setWidth 32 (BitVec.setWidth 16 b0.toBitVec) |||
        ((BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec) &&& (15 : BitVec 32)) <<<
          ((8 : BitVec 32).toNat % 32))) =
      BitVec.ofNat 16 (b0.toNat + 256 * (b1.toNat % 16)) ∧
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b1.toBitVec)).sshiftRight ((4 :
        BitVec 32).toNat % 32) |||
        (BitVec.setWidth 32 (BitVec.setWidth 16 b2.toBitVec) <<< ((4 : BitVec 32).toNat % 32))) =
      BitVec.ofNat 16 (b1.toNat / 16 + 16 * b2.toNat) := by
  have hsh8 : (8 : BitVec 32).toNat % 32 = 8 := by decide
  have hsh4 : (4 : BitVec 32).toNat % 32 = 4 := by decide
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  rw [bv32_zext16_sshiftRight, hsh8, hsh4]
  have h8 : ∀ (x : UInt8) (j : Nat), x.toBitVec.getLsbD j =
      (decide (j < 8) && decide ((x.toNat / 2 ^ j) % 2 = 1)) := fun x j => by
    by_cases hj : j < 8
    · simp [hj, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, UInt8.toNat_toBitVec]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show (15 : BitVec 32) = BitVec.ofNat 32 15 from rfl]
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
      show k < 32 by omega, show k - 8 < 32 by omega,
      show k - 8 < 16 by omega, h8, Nat.testBit_eq_decide_div_mod_eq]
    have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp; first | omega | (constructor <;> omega))
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      show k < 32 by omega,
      show k - 4 < 32 by omega, show k - 4 < 16 by omega, h8, Nat.testBit_eq_decide_div_mod_eq]
    have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (apply Bool.eq_iff_iff.mpr; simp; first | omega | (constructor <;> omega))

private theorem sampleBlockPrefix_len_pos (out0 : Poly) (pos0 : Nat) (blk : List UInt8)
    (hL : out0.length = mlkemN) (hp : pos0 ≤ mlkemN) :
    ∀ k, (sampleBlockPrefix out0 pos0 blk k).1.length = mlkemN ∧
      (sampleBlockPrefix out0 pos0 blk k).2 ≤ mlkemN
  | 0 => ⟨hL, hp⟩
  | k + 1 => by
    rw [sampleBlockPrefix_step]
    have ih := sampleBlockPrefix_len_pos out0 pos0 blk hL hp k
    unfold sampleStepFn; dsimp only
    split
    · exact ih
    · split <;> split <;> simp_all [Bool.and_eq_true] <;> omega

/-- WP soundness proof for `mlkem_sample_ntt_block` against `mlkemSampleNttBlockSpec`. -/
public theorem mlkem_sample_ntt_block_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemSampleNttBlockSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_sample_ntt_block_body xs m Q X := by
  rintro ⟨outPtr, pos0, blkPtr, ⟨⟩⟩ m Q X ⟨out0, blk, R, hout0B, hpos0Le, hblkL, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_sample_ntt_block_body
  dsimp only
  have hq : mlkemQ = 3329 := rfl
  have hn : mlkemN = 256 := rfl
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (pos, i, ()) ml =>
    i.toNat ≤ 168 ∧ i.toNat % 3 = 0 ∧
    pos.toNat = (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).2 ∧
    (ScalarMem outPtr (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1 ⋆
      Eq (blk.At blkPtr) ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => 168 - i.toNat) (fun J hJ => ?_)
    (fun J (pos, i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (pos0, 0#64, ()) m ⟨Nat.zero_le _, rfl, rfl, hm0⟩
  · rcases hI with ⟨hile, hmod3, hposEq, hml⟩
    dsimp only [Blocks.get]
    have hlp := sampleBlockPrefix_len_pos out0 pos0.toNat blk hout0B.1 hpos0Le (i.toNat / 3)
    have hposLe : pos.toNat ≤ 256 := by omega
    -- Short-circuit loop condition `i < 168 && pos < 256`
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hltI : i < 168#64
    · have hiLt : i.toNat < 168 := hltI
      have hci : BitVec.ult i (168 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases hltP : pos < 256#64
      · have hpLt : pos.toNat < 256 := hltP
        have hcp : BitVec.ult pos (256 : BitVec 64) = true := by simp [BitVec.ult, hpLt]
        refine mlkem_wp_jnz (fun _ => ?_)
          (fun hf => by dsimp only [Arg.val] at hf; rw [hcp] at hf; cases hf)
        -- Load 3 bytes from blkPtr + i, i+1, i+2
        have hkLt : i.toNat / 3 < 56 := by omega
        have h3k : 3 * (i.toNat / 3) = i.toNat := by omega
        have hiAdd : ∀ d : Nat, d ≤ 2 → BitVec.ofNat 64 (i.toNat + d) = i + BitVec.ofNat 64 d :=
          fun d hd => by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i.toNat + d < 2 ^ 64)]
        have hld0 := load_byte_off_ro ro blkPtr blk 168 i.toNat
          (ScalarMem outPtr (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1 ⋆ R) ml
          hblkL hiLt (by decide) (by fperm hml)
        have hld1 := load_byte_off_ro ro blkPtr blk 168 (i.toNat + 1)
          (ScalarMem outPtr (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1 ⋆ R) ml
          hblkL (by omega) (by decide) (by fperm hml)
        have hld2 := load_byte_off_ro ro blkPtr blk 168 (i.toNat + 2)
          (ScalarMem outPtr (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1 ⋆ R) ml
          hblkL (by omega) (by decide) (by fperm hml)
        rw [show BitVec.ofNat 64 i.toNat = i by simp] at hld0
        rw [hiAdd 1 (by decide)] at hld1; rw [hiAdd 2 (by decide)] at hld2
        let b0 := blk[i.toNat]'(by omega)
        let b1 := blk[i.toNat + 1]'(by omega)
        let b2 := blk[i.toNat + 2]'(by omega)
        let d1 := b0.toNat + 256 * (b1.toNat % 16)
        let d2 := b1.toNat / 16 + 16 * b2.toNat
        have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
        have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
        have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
        have hd1Lt : d1 < 4096 := by dsimp only [d1]; omega
        have hd2Lt : d2 < 4096 := by dsimp only [d2]; omega
        have hbv := sample_bv_pair b0 b1 b2
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
          exact hp) ?_)
        refine mlkem_wp_load hld0 ?_
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
          exact hp) ?_)
        refine mlkem_wp_load hld1 ?_
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
          exact hp) ?_)
        refine mlkem_wp_load hld2 ?_
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
          exact hp) ?_)
        -- Join group 1: if (d1 < 3329) { out->c[pos] = d1; pos = pos + 1; }
        let cur0 := (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1
        let st1 := if d1 < mlkemQ then (cur0.set pos.toNat d1, pos.toNat + 1) else (cur0, pos.toNat)
        let Inv1 : Tup Val [i64] → Mem 64 → Prop := fun (p1, ()) m1 =>
          p1.toNat = st1.2 ∧ (ScalarMem outPtr st1.1 ⋆ Eq (blk.At blkPtr) ⋆ R) m1
        refine wpRoInd_group1 (ts := [i64]) Inv1 (fun J1 hJ1 => ?_) (fun _ xs1 m1 hI1 => ?_)
        · repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2,
              liftCmp, CmpOp.evalBits, i16, i32, i64]; exact hp) ?_)
          have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) = 3329#32 := by
            decide
          have hd1Bv : BitVec.setWidth 32 (BitVec.ofNat 16 d1) = BitVec.ofNat 32 d1 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 16)]
          have hcmp1 : BitVec.slt (BitVec.ofNat 32 d1) 3329#32 = decide (d1 < mlkemQ) := by
            rw [BitVec.slt, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
              show (3329#32 : BitVec 32).toInt = 3329 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 32), hq]
            apply Bool.eq_iff_iff.mpr; simp; omega
          by_cases hd1Q : d1 < mlkemQ
          · refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by
              dsimp only [Arg.val] at hf; rw [hbv.1, h3329, hd1Bv, hcmp1] at hf
              simp [hd1Q] at hf)
            have hpm2 : pos * (2 : BitVec 64) = BitVec.ofNat 64 (2 * pos.toNat) := by
              have h2n : (2 : BitVec 64).toNat = 2 := rfl
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : pos.toNat * 2 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 2 * pos.toNat < 2 ^ 64), Nat.mul_comm]
            obtain ⟨hst1, hm1⟩ := store_scalar_at (f := cur0) pos.toNat d1
              (by rw [hlp.1]; omega) (R := Eq (blk.At blkPtr) ⋆ R) (by fperm hml)
            repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
              exact hp) ?_)
            refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hpm2]; exact hst1) ?_
            dsimp only [Arg.val]; rw [hpm2, hbv.1]
            repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
              exact hp) ?_)
            dsimp only [wpRoInd, vals, Arg.val]
            have hp1 : (pos + (1 : BitVec 64)).toNat = pos.toNat + 1 := by
              have h1n : (1 : BitVec 64).toNat = 1 := rfl
              rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
            refine hJ1 (pos + (1 : BitVec 64), ()) _ ⟨by rw [hp1]; simp [st1, hd1Q], ?_⟩
            simp only [st1, hd1Q, ↓reduceIte]; fperm hm1
          · refine mlkem_wp_jnz (fun ht => by
              dsimp only [Arg.val] at ht; rw [hbv.1, h3329, hd1Bv, hcmp1] at ht
              simp [hd1Q] at ht) (fun _ => ?_)
            dsimp only [wpRoInd, vals, Arg.val]
            refine hJ1 (pos, ()) ml ⟨by simp [st1, hd1Q], by
              simp only [st1, hd1Q, ↓reduceIte]; exact hml⟩
        · rcases xs1 with ⟨p1, ⟨⟩⟩; rcases hI1 with ⟨hp1Eq, hm1⟩
          -- Join group 2: if (d2 < 3329 && p1 < 256) { out->c[p1] = d2; p1 = p1 + 1; }
          let st2 := if d2 < mlkemQ && st1.2 < mlkemN then (st1.1.set st1.2 d2, st1.2 + 1) else st1
          let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (p2, ()) m2 =>
            p2.toNat = st2.2 ∧ (ScalarMem outPtr st2.1 ⋆ Eq (blk.At blkPtr) ⋆ R) m2
          refine wpRoInd_group1 (ts := [i64]) Inv2 (fun J2 hJ2 => ?_) (fun _ xs2 m2 hI2 => ?_)
          · repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2,
                liftCmp, CmpOp.evalBits, i16, i32, i64]; exact hp) ?_)
            have h3329 : BitVec.setWidth 32 (BitVec.setWidth 16 (3329 : BitVec 32)) = 3329#32 := by
              decide
            have hd2Bv : BitVec.setWidth 32 (BitVec.ofNat 16 d2) = BitVec.ofNat 32 d2 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : d2 < 2 ^ 16)]
            have hcmp2 : BitVec.slt (BitVec.ofNat 32 d2) 3329#32 = decide (d2 < mlkemQ) := by
              rw [BitVec.slt, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
                show (3329#32 : BitVec 32).toInt = 3329 from rfl, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : d2 < 2 ^ 32), hq]
              apply Bool.eq_iff_iff.mpr; simp; omega
            by_cases hd2Q : d2 < mlkemQ
            · refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by
                dsimp only [Arg.val] at hf; rw [hbv.2, h3329, hd2Bv, hcmp2] at hf
                simp [hd2Q] at hf)
              refine mlkem_wp_let_of (fun P hp => by
                dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
                exact hp) ?_
              by_cases hp1Lt : p1.toNat < 256
              · have hcp1 : BitVec.ult p1 (256 : BitVec 64) = true := by simp [BitVec.ult, hp1Lt]
                refine mlkem_wp_jnz (fun _ => ?_)
                  (fun hf => by dsimp only [Arg.val] at hf; rw [hcp1] at hf; cases hf)
                have hp1m2 : p1 * (2 : BitVec 64) = BitVec.ofNat 64 (2 * p1.toNat) := by
                  have h2n : (2 : BitVec 64).toNat = 2 := rfl
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : p1.toNat * 2 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : 2 * p1.toNat < 2 ^ 64), Nat.mul_comm]
                have hst1L : st1.1.length = mlkemN := by
                  dsimp only [st1]; split <;> simp [cur0, hlp.1]
                obtain ⟨hst2, hm2⟩ := store_scalar_at (f := st1.1) p1.toNat d2
                  (by rw [hst1L]; omega) (R := Eq (blk.At blkPtr) ⋆ R) (by fperm hm1)
                repeat (refine mlkem_wp_let_of (fun P hp => by
                  dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32,
                    i64]
                  exact hp) ?_)
                refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hp1m2]; exact hst2) ?_
                dsimp only [Arg.val]; rw [hp1m2, hbv.2]
                repeat (refine mlkem_wp_let_of (fun P hp => by
                  dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
                  exact hp) ?_)
                dsimp only [wpRoInd, vals, Arg.val]
                have hp2 : (p1 + (1 : BitVec 64)).toNat = p1.toNat + 1 := by
                  have h1n : (1 : BitVec 64).toNat = 1 := rfl
                  rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
                refine hJ2 (p1 + (1 : BitVec 64), ()) _
                  ⟨by rw [hp2, hp1Eq]; simp [st2, hd2Q, show st1.2 < mlkemN by omega], ?_⟩
                simp only [st2, hd2Q, decide_true, show st1.2 < mlkemN by omega, Bool.and_self,
                  ↓reduceIte]
                rw [← hp1Eq]; fperm hm2
              · have hcp1 : BitVec.ult p1 (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
                refine mlkem_wp_jnz (fun ht => by
                  dsimp only [Arg.val] at ht; rw [hcp1] at ht; cases ht) (fun _ => ?_)
                dsimp only [wpRoInd, vals, Arg.val]
                refine hJ2 (p1, ()) m1 ⟨by simp [st2, show ¬ (st1.2 < mlkemN) by omega, hp1Eq], ?_⟩
                simp only [st2, show ¬ (st1.2 < mlkemN) by omega, decide_false, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte]; exact hm1
            · refine mlkem_wp_jnz (fun ht => by
                dsimp only [Arg.val] at ht; rw [hbv.2, h3329, hd2Bv, hcmp2] at ht
                simp [hd2Q] at ht) (fun _ => ?_)
              dsimp only [wpRoInd, vals, Arg.val]
              refine hJ2 (p1, ()) m1 ⟨by simp [st2, hd2Q, hp1Eq], ?_⟩
              simp only [st2, hd2Q, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact hm1
          · rcases xs2 with ⟨p2, ⟨⟩⟩; rcases hI2 with ⟨hp2Eq, hm2⟩
            repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
              exact hp) ?_)
            dsimp only [wpRoInd, vals, Arg.val]
            have hi3ToNat : (i + (3 : BitVec 64)).toNat = i.toNat + 3 := by
              have h3n : (3 : BitVec 64).toNat = 3 := rfl
              rw [BitVec.toNat_add, h3n, Nat.mod_eq_of_lt (by omega)]
            have hstepEq : sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3 + 1) = st2 := by
              rw [sampleBlockPrefix_step]
              unfold sampleStepFn
              have hnotGe : ¬ ((sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).2 ≥ mlkemN) :=
                by
                omega
              simp only [hnotGe, ↓reduceIte, h3k]
              have hb0G : blk.getD i.toNat 0 = b0 := by
                simp [b0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by omega : i.toNat < blk.length)]
              have hb1G : blk.getD (i.toNat + 1) 0 = b1 := by
                simp [b1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by omega : i.toNat + 1 < blk.length)]
              have hb2G : blk.getD (i.toNat + 2) 0 = b2 := by
                simp [b2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by omega : i.toNat + 2 < blk.length)]
              simp only [hb0G, hb1G, hb2G]
              have hst1Eq : (if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ then
                  ((sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1.set
                    (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).2
                    (b0.toNat + 256 * (b1.toNat % 16)),
                    (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).2 + 1)
                  else sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)) = st1 := by
                dsimp only [st1, cur0, d1]
                by_cases h1 : b0.toNat + 256 * (b1.toNat % 16) < mlkemQ
                · simp [h1, hposEq]
                · simp [h1, hposEq]
              dsimp only [st2, d2]; rw [hst1Eq]
            refine ih (p2, i + (3 : BitVec 64), ()) m2 (by dsimp only; rw [hi3ToNat]; omega)
              ⟨by rw [hi3ToNat]; omega, by rw [hi3ToNat]; omega, ?_, ?_⟩
            · rw [hi3ToNat, show (i.toNat + 3) / 3 = i.toNat / 3 + 1 by omega, hstepEq]; exact hp2Eq
            · rw [hi3ToNat, show (i.toNat + 3) / 3 = i.toNat / 3 + 1 by omega, hstepEq]; exact hm2
      · -- Exit because pos == 256
        have hpEq : pos.toNat = 256 := bv_eq_of_le_not_lt hposLe hltP
        have hcp : BitVec.ult pos (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
        refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcp] at ht; cases ht)
          (fun _ => ?_)
        dsimp only [wpRoInd, vals, Arg.val]
        have hfr := sampleBlockPrefix_done_freeze out0 pos0.toNat blk (i.toNat / 3) (by omega)
          (by omega)
        generalize hres : sampleNTTBlockStep out0 pos0.toNat blk = res at hQ hfr
        rcases res with ⟨out1, pos1⟩
        dsimp only at hQ
        have hposBv : pos = BitVec.ofNat 64 pos1 := by
          have : pos.toNat = pos1 := by rw [hposEq, ← hfr]
          rw [← this]; simp
        have hml1 : (ScalarMem outPtr out1 ⋆ Eq (blk.At blkPtr) ⋆ R) ml := by
          have : (sampleBlockPrefix out0 pos0.toNat blk (i.toNat / 3)).1 = out1 := by rw [← hfr]
          rwa [this] at hml
        rw [hposBv]; exact hQ ml hml1
    · -- Exit because i == 168
      have hiEq : i.toNat = 168 := bv_eq_of_le_not_lt hile hltI
      have hci : BitVec.ult i (168 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      rw [hiEq, show (168 : Nat) / 3 = 56 from rfl, sampleBlockPrefix_full] at hposEq hml
      generalize hres : sampleNTTBlockStep out0 pos0.toNat blk = res at hQ hposEq hml
      rcases res with ⟨out1, pos1⟩
      dsimp only at hQ hposEq hml
      have hposBv : pos = BitVec.ofNat 64 pos1 := by rw [← hposEq]; simp
      rw [hposBv]; exact hQ ml hml

#assert_std3 mlkem_sample_ntt_block_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
