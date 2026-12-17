/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_u64x4_to_u8`

Proves `ecdsa_u64x4_to_u8_wp` against `ecdsaU64x4ToU8Spec ro` via `ecdsa_store_u64_le`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_u64x4_to_u8`. -/
public theorem ecdsa_u64x4_to_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hStore : Γ.Has "ecdsa_store_u64_le" ecdsaStoreU64LeSpec) :
    ∀ a m Q X, ecdsaU64x4ToU8Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_u64x4_to_u8_body a m Q X := by
  rintro ⟨out32, in4, ⟨⟩⟩ m Q X ⟨xs, R, hlen, hm0, hfr, hQ⟩
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  let xs : List (BitVec 64) := [x0, x1, x2, x3]
  have hxsL : xs.length = 4 := rfl
  let target := bytes64 xs
  have htL : target.length = 32 := by simp [target, xs, bytes64_length]
  unfold Func.wpRoInd ecdsa_u64x4_to_u8_body
  refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => 4 - i)
    (Inv := fun i ml => i ≤ 4 ∧
      (Eq ((target.take (8 * i)).At out32) ⋆
        region (out32 + BitVec.ofNat 64 (8 * i)) (32 - 8 * i) ⋆ R) ml ∧
      EcdsaFrameReadable ro ml R in4 target)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]
      refine hJ 0 m ⟨Nat.zero_le 4, ?_, hfr⟩
      simp only [Nat.mul_zero, List.take_zero, Nat.sub_zero, BitVec.add_zero]
      rw [← eq_nil_At]; fperm hm0)
    (hbody := fun J i ml ⟨hi, hml, hfrl⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i64]
      by_cases hilt : i < 4
      · have hUlt : (BitVec.ofNat 64 i).ult 4#64 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]; exact hilt
        refine ⟨fun _ => ?_, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
        have hmul8 : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
        rw [hmul8]
        have hbAll : BytesReadable ro ml in4 target :=
          ecdsaFrameReadable_to_bytesReadable (by fperm hml) hfrl
        have hld : loadVal (roLoadMem ro.mem ml) i64 (in4 + BitVec.ofNat 64 (8 * i)) =
            some (xs[i]'(by omega)) :=
          load_u64_of_bytesReadable hbAll (i := i) (by omega) (by simp [xs])
        refine ⟨xs[i]'(by omega), hld, ?_⟩
        have hsp : (region (out32 + BitVec.ofNat 64 (8 * i)) 8 ⋆
            region (out32 + BitVec.ofNat 64 (8 * i) + 8#64) (32 - 8 * (i + 1)) ⋆
            Eq ((target.take (8 * i)).At out32) ⋆ R) ml := by
          have hsub : 32 - 8 * i = 8 + (32 - 8 * (i + 1)) := by omega
          have hr : (region (out32 + BitVec.ofNat 64 (8 * i)) (8 + (32 - 8 * (i + 1))) ⋆
              (Eq ((target.take (8 * i)).At out32) ⋆ R)) ml := by rw [← hsub]; fperm hml
          have hs := region_split_sep (a := 8) (b := 32 - 8 * (i + 1)) (by omega) hr
          fperm hs
        obtain ⟨mRest, hmlRest, hmRestPred⟩ := sep_exists_split (by fperm hsp :
          ((region (out32 + BitVec.ofNat 64 (8 * i) + 8#64) (32 - 8 * (i + 1)) ⋆
            Eq ((target.take (8 * i)).At out32) ⋆ R) ⋆
            region (out32 + BitVec.ofNat 64 (8 * i)) 8) ml)
        have hspEq : (region (out32 + BitVec.ofNat 64 (8 * i)) 8 ⋆ Eq mRest) ml := by fperm hmlRest
        have hroPres : ∀ m',
            (Eq ((Int.toBytes 8 (xs[i]'(by omega)).toInt).At (out32 + BitVec.ofNat 64 (8 * i))) ⋆
              Eq mRest) m' →
            EcdsaFrameReadable ro m' R in4 target := by
          intro m' hm'
          rcases hfrl with hram | ⟨hdisj, R_ro, hro⟩
          · exact Or.inl hram
          · right; refine ⟨?_, R_ro, hro⟩
            obtain ⟨b1, hb1l, hb1m⟩ := sep_region_to_bytes
              (a := out32 + BitVec.ofNat 64 (8 * i)) (n := 8) hspEq
            obtain ⟨m1, m2, hu1, _, hm1, hm2⟩ := sep_iff.mp hm'
            obtain ⟨n1, n2, hu2, _, hn1, hn2⟩ := sep_iff.mp hb1m
            subst hm1; subst hm2; subst hn1; subst hn2; rw [← hu1]
            apply Std.ExtHashMap.ext_getElem?; intro k
            have hd : (ml.inter ro.mem)[k]? = none := by rw [hdisj]; simp
            rw [← hu2] at hd
            simp at hd ⊢
            intro hk hroK
            apply hd _ hroK
            rcases hk with hnew | hrest
            · left
              have hlen1 : (Int.toBytes 8 (xs[i]'(by omega)).toInt).length = 8 :=
                Int.toBytes_length 8 _
              have h1 := (mem_At_iff _ _ _).mp hnew
              rcases h1 with ⟨j, hj, rfl⟩
              exact (mem_At_iff _ _ _).mpr ⟨j, by rw [Int.toBytes_length] at hj; omega, rfl⟩
            · exact Or.inr hrest
        refine ⟨fun _ m' =>
            (Eq ((Int.toBytes 8 (xs[i]'(by omega)).toInt).At (out32 + BitVec.ofNat 64 (8 * i))) ⋆
              region (out32 + BitVec.ofNat 64 (8 * i) + 8#64) (32 - 8 * (i + 1)) ⋆
              Eq ((target.take (8 * i)).At out32) ⋆ R) m' ∧
            EcdsaFrameReadable ro m' R in4 target, X,
          hStore _ _ _ _ ⟨Eq mRest, hspEq, fun m' hm' =>
            ⟨by have h := sep_subst_eq_l (by fperm hm' : (Eq mRest ⋆ _) m') hmRestPred; fperm h,
             hroPres m' hm'⟩⟩,
          fun ⟨⟩ m1 ⟨hm1, hfr1⟩ => ?_, fun _ _ _ _ hx => hx⟩
        have hadd1 : BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        rw [hadd1]
        refine ih (i + 1) m1 (by omega) ⟨by omega, ?_, hfr1⟩
        have hcat : target.take (8 * (i + 1)) =
            target.take (8 * i) ++ Int.toBytes 8 (xs[i]'(by omega)).toInt := by
          have htake : target.take (8 * (i + 1)) =
              target.take (8 * i) ++ (target.drop (8 * i)).take 8 := by
            rw [show 8 * (i + 1) = 8 * i + 8 by omega]
            have h1 := List.take_append_drop (8 * i) (target.take (8 * i + 8))
            rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take,
              show 8 * i + 8 - 8 * i = 8 by omega] at h1
            exact h1.symm
          rw [htake]; exact congrArg (target.take (8 * i) ++ ·) (by
            have hdrop8 : ∀ a b : List UInt8, a.length = 8 → (a ++ b).drop 8 = b :=
              fun a b ha => by
                rw [List.drop_append, ha, Nat.sub_self, List.drop_zero,
                  List.drop_of_length_le (by omega), List.nil_append]
            have htake8 : ∀ a b : List UInt8, a.length = 8 → (a ++ b).take 8 = a :=
              fun a b ha => by rw [← ha, List.take_left]
            have hl0 := Int.toBytes_length 8 x0.toInt
            have hl1 := Int.toBytes_length 8 x1.toInt
            have hl2 := Int.toBytes_length 8 x2.toInt
            have hl3 := Int.toBytes_length 8 x3.toInt
            match i, hilt with
            | 0, _ =>
              simp only [target, xs, bytes64, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.getElem_cons_zero, Nat.mul_zero, List.drop_zero]
              exact htake8 _ _ hl0
            | 1, _ =>
              simp only [target, xs, bytes64, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.getElem_cons_succ, List.getElem_cons_zero, Nat.mul_one]
              rw [hdrop8 _ _ hl0, htake8 _ _ hl1]
            | 2, _ =>
              simp only [target, xs, bytes64, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [show (8 * 2 : Nat) = 8 + 8 by rfl, ← List.drop_drop,
                hdrop8 _ _ hl0, hdrop8 _ _ hl1, htake8 _ _ hl2]
            | 3, _ =>
              simp only [target, xs, bytes64, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [show (8 * 3 : Nat) = 8 + (8 + 8) by rfl, ← List.drop_drop, ← List.drop_drop,
                hdrop8 _ _ hl0, hdrop8 _ _ hl1, hdrop8 _ _ hl2,
                List.take_of_length_le (by omega)])
        have hlenPre : (target.take (8 * i)).length = 8 * i := List.length_take_of_le (by omega)
        have hfit : (target.take (8 * i)).length +
            (Int.toBytes 8 (xs[i]'(by omega)).toInt).length ≤ 2 ^ 64 := by
          rw [hlenPre, Int.toBytes_length]; omega
        have haddr : out32 + BitVec.ofNat 64 (8 * i) + 8#64 =
            out32 + BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * (i + 1) < 2 ^ 64)]; omega
        rw [hcat, Mem.At_append_sep _ _ out32 hfit, hlenPre, ← haddr]; fperm hm1
      · have hieq : i = 4 := by omega
        subst hieq
        have hUltF : (BitVec.ofNat 64 4).ult 4#64 = false := by decide
        refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
        simp only [show 8 * 4 = 32 from rfl, Nat.sub_self, region_zero,
          show (32 : Nat) = target.length from htL.symm, List.take_length] at hml
        exact hQ ml (by fperm hml))

#assert_std3 ecdsa_u64x4_to_u8_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
