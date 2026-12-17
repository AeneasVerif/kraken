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
# FrameCalc V2.9 Functional Proof for `keccak_read_bytes`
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem bv64_read_lane_shift (pos : Nat) (hpos : pos < 200) :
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

/-- WP soundness proof for `keccak_read_bytes` against `keccakReadBytesSpec`. -/
public theorem keccak_read_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, keccakReadBytesSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_read_bytes_body xs m Q X := by
  rintro ⟨stPtr, off, outPtr, n, ⟨⟩⟩ m Q X ⟨st, R, hstL, hfit, hm, hQ⟩
  have hm' : (region outPtr n.toNat ⋆ (array64 stPtr st ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hm' with ⟨_, m2, hu, hd, ⟨bs0, hbs0L, rfl⟩, hR2⟩
  have hm0 : (Eq (bs0.At outPtr) ⋆ (array64 stPtr st ⋆ R)) m :=
    sep_iff.mpr ⟨bs0.At outPtr, m2, hu, hd, rfl, hR2⟩
  unfold Func.wpRoInd keccak_read_bytes_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ n.toNat ∧
    (Eq ((keccakReadBytes st off.toNat i.toNat ++ bs0.drop i.toNat).At outPtr) ⋆
      (array64 stPtr st ⋆ R)) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hInv ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by simpa [keccakReadBytes] using hm0⟩
  · rcases hInv with ⟨hile, hml⟩
    by_cases hlt : i < n
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hcmp : BitVec.ult i n = true := by simp [BitVec.ult, hiLt]
      have hposLt : off.toNat + i.toNat < 200 := by omega
      have hposEq : off + i = BitVec.ofNat 64 (off.toNat + i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : off.toNat + i.toNat < 2 ^ 64)]
      have hlaneLt : (off.toNat + i.toNat) / 8 < 25 := by omega
      have hldSt := load_array64_at ro ((off.toNat + i.toNat) / 8)
        (by rw [hstL]; exact hlaneLt) (by fperm hml)
      obtain ⟨hmul8, hshift⟩ := bv64_read_lane_shift (off.toNat + i.toNat) hposLt
      dsimp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, i64]
      refine ⟨fun _ => ?_, fun hf => (by
        simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at hf; cases hf)⟩
      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
      rw [hposEq, hmul8]
      refine ⟨_, hldSt, ?_⟩
      rw [hshift]
      let bvByte : BitVec 8 := BitVec.setWidth 8
        ((st[(off.toNat + i.toNat) / 8]'(by rw [hstL]; exact hlaneLt) >>>
          ((off.toNat + i.toNat) % 8 * 8)) &&& (255 : BitVec 64))
      have hcurL : (keccakReadBytes st off.toNat i.toNat ++ bs0.drop i.toNat).length = n.toNat := by
        rw [List.length_append, keccakReadBytes_length, List.length_drop, hbs0L]; omega
      obtain ⟨hst, hml'⟩ := store_byte_off outPtr
        (keccakReadBytes st off.toNat i.toNat ++ bs0.drop i.toNat) n.toNat i.toNat bvByte
        (array64 stPtr st ⋆ R) ml hcurL hiLt n.isLt hml
      have hof : BitVec.ofNat 64 i.toNat = i := by simp
      rw [hof] at hst hml'
      refine ⟨hst, ?_⟩
      have hbyteEq : UInt8.ofNat bvByte.toNat =
          UInt8.ofNat (((st.getD ((off.toNat + i.toNat) / 8) 0#64 >>>
            ((off.toNat + i.toNat) % 8 * 8)) &&& 0xff#64).toNat) := by
        have hgetD : st.getD ((off.toNat + i.toNat) / 8) 0#64 =
            st[(off.toNat + i.toNat) / 8]'(by rw [hstL]; exact hlaneLt) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hstL]; exact hlaneLt)]
          rfl
        rw [hgetD]
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        dsimp only [bvByte]
        simp [BitVec.toNat_setWidth]
      have hset : (keccakReadBytes st off.toNat i.toNat ++ bs0.drop i.toNat).set i.toNat
            (UInt8.ofNat bvByte.toNat) =
          keccakReadBytes st off.toNat (i.toNat + 1) ++ bs0.drop (i.toNat + 1) := by
        rw [List.set_append_right _ _ (by rw [keccakReadBytes_length]; exact Nat.le_refl _),
          keccakReadBytes_length, Nat.sub_self,
          List.drop_eq_getElem_cons (by omega : i.toNat < bs0.length),
          List.set_cons_zero, keccakReadBytes_append, List.append_assoc]
        congr 1
        simp only [keccakReadBytes, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
          Nat.add_zero, List.singleton_append]
        rw [hbyteEq]
      rw [hset] at hml'
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      exact ih (i + 1#64, ()) _ hdec ⟨hi1Le, by rw [hi1Eq]; exact hml'⟩
    · have hiEq := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i n = false := by simp [BitVec.ult]; omega
      dsimp only [Blocks.get, wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, i64]
      refine ⟨fun ht => (by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at ht; cases ht),
        fun _ => ?_⟩
      rw [hiEq, ← hbs0L, List.drop_length, List.append_nil, hbs0L] at hml
      exact hQ ml (by fperm hml)

#assert_std3 keccak_read_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
