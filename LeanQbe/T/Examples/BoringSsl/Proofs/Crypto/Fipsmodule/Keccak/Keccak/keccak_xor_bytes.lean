/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `keccak_xor_bytes`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem bv64_pos_lane_shift (pos : Nat) (hpos : pos < 200) :
    (BitVec.ofNat 64 pos >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)) *
        (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (pos / 8)) ∧
    (BitVec.setWidth 64 (BitVec.setWidth 32
      ((BitVec.ofNat 64 pos &&& (7 : BitVec 64)) <<<
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)))).toNat % 64 =
      (pos % 8) * 8 := by
  have hs3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := rfl
  rw [hs3]
  have h1 : BitVec.ofNat 64 pos >>> 3 = BitVec.ofNat 64 (pos / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pos / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  have h2 : BitVec.ofNat 64 (pos / 8) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (pos / 8)) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pos / 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (pos / 8) < 2 ^ 64), Nat.mul_comm]
  have hand : BitVec.ofNat 64 pos &&& (7 : BitVec 64) = BitVec.ofNat 64 (pos % 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      show ((7 : BitVec 64)).toNat = 7 from rfl,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), show (7 : Nat) = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : pos % 8 < 2 ^ 64)]
  have hsh : BitVec.ofNat 64 (pos % 8) <<< 3 = BitVec.ofNat 64 ((pos % 8) * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pos % 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 64)]
    omega
  refine ⟨by rw [h1, h2], ?_⟩
  rw [hand, hsh, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 64)]

/-- WP soundness proof for `keccak_xor_bytes` against `keccakXorBytesSpec`. -/
public theorem keccak_xor_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, keccakXorBytesSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_xor_bytes_body xs m Q X := by
  rintro ⟨stPtr, off, inPtr, n, ⟨⟩⟩ m Q X ⟨st, inBs, R, hstL, hinL, hfit, hm, hread, hQ⟩
  unfold Func.wpRoInd keccak_xor_bytes_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ n.toNat ∧
    (array64 stPtr (keccakXorBytes st off.toNat (inBs.take i.toNat)) ⋆ R) ml ∧
    (m.inter ro.mem = ∅ → ml.inter ro.mem = ∅)
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hInv ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by
      show (array64 stPtr (keccakXorBytes st off.toNat (inBs.take 0)) ⋆ R) m
      rw [List.take_zero, keccakXorBytes_nil]; exact hm, id⟩
  · rcases hInv with ⟨hile, hml, hdisj⟩
    by_cases hlt : i < n
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hcmp : BitVec.ult i n = true := by simp [BitVec.ult, hiLt]
      have hposLt : off.toNat + i.toNat < 200 := by omega
      have hposEq : off + i = BitVec.ofNat 64 (off.toNat + i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : off.toNat + i.toNat < 2 ^ 64)]
      have hcurL : (keccakXorBytes st off.toNat (inBs.take i.toNat)).length = 25 := by
        rw [keccakXorBytes_length, hstL]
      have hlaneLt : (off.toNat + i.toNat) / 8 < 25 := by omega
      have hldSt := load_array64_at ro ((off.toNat + i.toNat) / 8)
        (by rw [hcurL]; exact hlaneLt) hml
      have hldIn : loadVal (roLoadMem ro.mem ml) i8 (inPtr + i) =
          some (inBs[i.toNat]'(by omega)).toBitVec := by
        have hbr : BytesReadable ro ml inPtr inBs := by
          rcases hread with hram | ⟨hd0, hro⟩
          · rcases sep_iff.mp hml with ⟨m1, mR, hu, hd, _, hR⟩
            rcases hram mR hR with ⟨R', hsub⟩
            rcases sep_iff.mp hsub with ⟨_, mR2, hu2, hd2, rfl, _⟩
            refine Or.inl ⟨Eq (m1.union mR2), ?_⟩
            have htot : (Eq (inBs.At inPtr) ⋆ (Eq m1 ⋆ Eq mR2)) ml := by
              have h1 : (Eq m1 ⋆ (Eq (inBs.At inPtr) ⋆ Eq mR2)) ml :=
                sep_iff.mpr ⟨m1, mR, hu, hd, rfl, sep_iff.mpr ⟨_, _, hu2, hd2, rfl, rfl⟩⟩
              fperm h1
            rcases sep_iff.mp htot with ⟨_, mr, hu', hd', rfl, hm12⟩
            rcases sep_iff.mp hm12 with ⟨_, _, hu12, _, rfl, rfl⟩
            exact sep_iff.mpr ⟨_, _, hu', hd', rfl, hu12⟩
          · exact Or.inr ⟨hdisj hd0, hro⟩
        have hlb := load_byte_bytesReadable ro ml inPtr inBs i.toNat (by omega)
          (by have := n.isLt; omega) hbr
        simpa [BitVec.ofNat_toNat] using hlb
      obtain ⟨hmul8, hshift⟩ := bv64_pos_lane_shift (off.toNat + i.toNat) hposLt
      dsimp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, i64]
      refine ⟨fun _ => ?_, fun hf => (by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at hf; cases hf)⟩
      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
      rw [hposEq, hmul8]
      refine ⟨_, hldSt, _, hldIn, ?_⟩
      let cur := keccakXorBytes st off.toNat (inBs.take i.toNat)
      let b : UInt8 := inBs[i.toNat]'(by omega)
      let newVal := cur[(off.toNat + i.toNat) / 8]'(by rw [hcurL]; exact hlaneLt) ^^^
        (BitVec.setWidth 64 b.toBitVec <<< ((off.toNat + i.toNat) % 8 * 8))
      obtain ⟨hst, hml'⟩ := store_array64_at ((off.toNat + i.toNat) / 8) newVal
        (by rw [hcurL]; exact hlaneLt) hml
      rw [hshift]
      refine ⟨hst, ?_⟩
      have hset_eq : cur.set ((off.toNat + i.toNat) / 8) newVal =
          keccakXorBytes st off.toNat (inBs.take (i.toNat + 1)) := by
        rw [List.take_succ_eq_append_getElem (by omega : i.toNat < inBs.length),
          keccakXorBytes_snoc, List.length_take_of_le (by omega)]
        simp only [keccakXorByteAt, cur, newVal, b]
        congr 1
        have hgetD : cur.getD ((off.toNat + i.toNat) / 8) 0#64 =
            cur[(off.toNat + i.toNat) / 8]'(by rw [hcurL]; exact hlaneLt) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcurL]; exact hlaneLt)]
          rfl
        have hbv : BitVec.setWidth 64 b.toBitVec = BitVec.ofNat 64 b.toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
        rw [hgetD, hbv]
      rw [hset_eq] at hml'
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      refine ih (i + 1#64, ()) _ hdec ⟨hi1Le, ?_, fun hd =>
        storeMem_inter_eq_empty_of_disjoint (hdisj hd) hst⟩
      simpa [hi1Eq] using hml'
    · have hiEq := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i n = false := by simp [BitVec.ult]; omega
      dsimp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, i64]
      refine ⟨fun ht => (by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at ht; cases ht),
        fun _ => ?_⟩
      rw [hiEq, ← hinL, List.take_length] at hml
      exact hQ ml hml hdisj

#assert_std3 keccak_xor_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
