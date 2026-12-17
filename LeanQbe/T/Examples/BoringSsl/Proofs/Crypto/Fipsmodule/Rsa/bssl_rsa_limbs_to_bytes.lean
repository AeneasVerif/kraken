/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_rsa_limbs_to_bytes`

Proves `bssl_rsa_limbs_to_bytes_wp` against `bsslRsaLimbsToBytesSpec`: encodes `k` little-endian
`64`-bit limbs into `out_len` big-endian bytes matching `Ref.RsaPss.limbsToBeBytes`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem limbsToBeBytes_length (outLen : Nat) (limbs : List UInt64) :
    (limbsToBeBytes outLen limbs).length = outLen := by
  simp [limbsToBeBytes]

private theorem limbsToBeBytes_take_succ (outLen : Nat) (limbs : List UInt64) (i : Nat)
    (hi : i < outLen) :
    (limbsToBeBytes outLen limbs).take (i + 1) =
      (limbsToBeBytes outLen limbs).take i ++ [(limbsToBeBytes outLen limbs)[i]'(by
        rw [limbsToBeBytes_length]; exact hi)] := by
  rw [List.take_succ_eq_append_getElem (by rw [limbsToBeBytes_length]; exact hi)]

private theorem limbsToBeBytes_getElem (outLen : Nat) (limbs : List UInt64) (i : Nat)
    (hi : i < outLen) :
    (limbsToBeBytes outLen limbs)[i]'(by rw [limbsToBeBytes_length]; exact hi) =
      let rev := outLen - 1 - i
      let w := limbs.getD (rev / 8) 0
      UInt8.ofNat ((w >>> UInt64.ofNat ((rev % 8) * 8)).toNat % 256) := by
  simp [limbsToBeBytes]

private theorem bvLimbsToU64_getD_lt (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length) :
    (bvLimbsToU64 xs).getD i 0 = UInt64.ofBitVec (xs[i]'hi) := by
  simp [bvLimbsToU64, List.getD, hi]

private theorem bvLimbsToU64_getD_ge (xs : List (BitVec 64)) (i : Nat) (hge : xs.length ≤ i) :
    (bvLimbsToU64 xs).getD i 0 = 0 := by
  have hlt : ¬ i < (bvLimbsToU64 xs).length := by rw [bvLimbsToU64_length]; omega
  simp [List.getD, hlt]

private theorem byte_trunc_u64 (w : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    UInt8.ofBitVec (BitVec.setWidth 8 ((w >>> sh) &&& 255#64)) =
      UInt8.ofNat ((UInt64.ofBitVec w >>> UInt64.ofNat sh).toNat % 256) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  have hshU : (UInt64.ofNat sh).toNat % 64 = sh := by
    change (sh % 2 ^ 64) % 64 = sh
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hsh (by decide)), Nat.mod_eq_of_lt hsh]
  change (BitVec.setWidth 8 ((w >>> sh) &&& 255#64)).toNat =
    ((UInt64.ofBitVec w >>> UInt64.ofNat sh).toNat % 256) % 256
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_mod]
  change (w >>> sh).toNat % 256 = (w.toNat >>> ((UInt64.ofNat sh).toNat % 64)) % 256
  rw [hshU, BitVec.toNat_ushiftRight]

/-- FrameCalc V2.9 WP proof for `bssl_rsa_limbs_to_bytes`. -/
public theorem bssl_rsa_limbs_to_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaLimbsToBytesSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_limbs_to_bytes_body a m Q X := by
  rintro ⟨outPtr, outLen, inPtr, k, ⟨⟩⟩ m Q X ⟨inLimbs, R, hinL, houtLe, hkLe, hm, hrIn, hQ⟩
  unfold Func.wpRoInd bssl_rsa_limbs_to_bytes_body
  have hmaxB : rsaMaxBytes = 512 := rfl
  have hmaxL : rsaMaxLimbs = 64 := rfl
  obtain ⟨initBs, hinitL, hmInit⟩ := region_to_eq_At hm
  let inU := bvLimbsToU64 inLimbs
  let target := limbsToBeBytes outLen.toNat inU
  have htLen : target.length = outLen.toNat := limbsToBeBytes_length outLen.toNat inU
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) ml =>
    idx.toNat ≤ outLen.toNat ∧
    (Eq ((target.take idx.toNat ++ initBs.drop idx.toNat).At outPtr) ⋆ R) ml
  refine rsa_wpRoInd_loop_inv Inv (fun (idx, ()) _ => outLen.toNat - idx.toNat)
    (fun J hJ => hJ (0#64, ()) m ⟨Nat.zero_le _, by simpa using hmInit⟩)
    (fun J (idx, ()) ml ⟨hile, hml⟩ ih => ?_)
  by_cases hlt : idx.toNat < outLen.toNat
  · let revN := outLen.toNat - 1 - idx.toNat
    have hrevEq : (outLen - (1 : BitVec 64) - idx).toNat = revN := by
      have h1 : (1 : BitVec 64) ≤ outLen := by rw [BitVec.le_def]; change 1 ≤ outLen.toNat; omega
      have hs1 : (outLen - (1 : BitVec 64)).toNat = outLen.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le h1]; rfl
      have h2 : idx ≤ outLen - (1 : BitVec 64) := by rw [BitVec.le_def, hs1]; omega
      rw [BitVec.toNat_sub_of_le h2, hs1]
    have hlimbIdx : ((outLen - (1 : BitVec 64) - idx) >>>
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).toNat = revN / 8 := by
      have hs3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := by decide
      rw [hs3, BitVec.toNat_ushiftRight, hrevEq, Nat.shiftRight_eq_div_pow]
    have hshift : (((outLen - (1 : BitVec 64) - idx) &&& (7 : BitVec 64)) <<<
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).toNat = (revN % 8) * 8 := by
      have hs3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := by decide
      have hand : ((outLen - (1 : BitVec 64) - idx) &&& (7 : BitVec 64)).toNat = revN % 8 := by
        rw [BitVec.toNat_and, hrevEq, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      rw [hs3, BitVec.toNat_shiftLeft, hand, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : revN % 8 * 2 ^ 3 < 2 ^ 64)]
    have hshMod : (((outLen - (1 : BitVec 64) - idx) &&& (7 : BitVec 64)) <<<
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).toNat % 64 = (revN % 8) * 8 := by
      rw [hshift, Nat.mod_eq_of_lt (by omega)]
    let cur := target.take idx.toNat ++ initBs.drop idx.toNat
    have hcurLen : cur.length = outLen.toNat := by
      simp only [cur, List.length_append, List.length_take_of_le (by rw [htLen]; omega),
        List.length_drop, hinitL]; omega
    let bWant := target[idx.toNat]'(by omega)
    have hcurSet : cur.set idx.toNat bWant =
        target.take (idx.toNat + 1) ++ initBs.drop (idx.toNat + 1) := by
      dsimp only [cur]
      rw [limbsToBeBytes_take_succ outLen.toNat inU idx.toNat hlt]
      have hpref : (target.take idx.toNat).length = idx.toNat :=
        List.length_take_of_le (by omega)
      rw [List.set_append_right _ _ (by omega), hpref, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : idx.toNat < initBs.length),
        List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : outLen.toNat - (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        outLen.toNat - idx.toNat := by rw [hidx1]; omega
    let wVal : BitVec 64 := if h : revN / 8 < k.toNat then inLimbs[revN / 8]'(by omega) else 0#64
    have hbEq : UInt8.ofBitVec (BitVec.setWidth 8 ((wVal >>> ((revN % 8) * 8)) &&& 255#64)) =
        bWant := by
      rw [byte_trunc_u64 wVal ((revN % 8) * 8) (by omega)]
      dsimp only [bWant, target]
      rw [limbsToBeBytes_getElem outLen.toNat inU idx.toNat hlt]
      change UInt8.ofNat ((UInt64.ofBitVec wVal >>> UInt64.ofNat ((revN % 8) * 8)).toNat % 256) =
        UInt8.ofNat ((inU.getD (revN / 8) 0 >>> UInt64.ofNat ((revN % 8) * 8)).toNat % 256)
      have hwU : UInt64.ofBitVec wVal = inU.getD (revN / 8) 0 := by
        dsimp only [wVal]
        by_cases hlk : revN / 8 < k.toNat
        · rw [dite_eq_left hlk, bvLimbsToU64_getD_lt inLimbs (revN / 8) (by omega)]
        · rw [dite_eq_right hlk, bvLimbsToU64_getD_ge inLimbs (revN / 8) (by omega)]; rfl
      rw [hwU]
    have hidxOfNat : BitVec.ofNat 64 idx.toNat = idx :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt idx.isLt])
    obtain ⟨hst, hml'⟩ := store_byte_off outPtr cur outLen.toNat idx.toNat bWant.toBitVec R ml
      hcurLen hlt (by omega) hml
    have hml'Eq : (Eq ((cur.set idx.toNat bWant).At outPtr) ⋆ R)
        (Mem.storeInt ml (outPtr + idx) 1 bWant.toBitVec.toInt) := by
      have hstEq : storeMem ml i8 (outPtr + BitVec.ofNat 64 idx.toNat) bWant.toBitVec =
          Mem.storeInt ml (outPtr + idx) 1 bWant.toBitVec.toInt := by
        rw [hidxOfNat]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i8]
        rw [BitVec.setWidth_eq]
      have hu8 : UInt8.ofNat bWant.toBitVec.toNat = bWant := by
        apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        simp [UInt8.toNat_toBitVec]
      rw [hstEq, hu8] at hml'; exact hml'
    dsimp only [Blocks.get]
    by_cases hlk : revN / 8 < k.toNat
    · have hwEq : wVal = inLimbs[revN / 8]'(by omega) := dite_eq_left hlk
      let limbBv := (outLen - (1 : BitVec 64) - idx) >>>
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)
      have hmul : limbBv * 8#64 = BitVec.ofNat 64 (8 * (revN / 8)) := by
        rw [bv64_mul8_eq_ofNat limbBv (by rw [hlimbIdx]; omega), hlimbIdx]
      have hldIn : loadVal (roLoadMem ro.mem ml) i64 (inPtr + limbBv * 8#64) =
          some (inLimbs[revN / 8]'(by omega)) := by
        rw [hmul]; exact load_u64_frame_ro (revN / 8) (by omega) hml hrIn
      have hbyteBv : BitVec.setWidth 8
          ((inLimbs[revN / 8]'(by omega) >>>
            ((((outLen - (1 : BitVec 64) - idx) &&& (7 : BitVec 64)) <<<
              ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).toNat % 64)) &&& 255#64) =
          bWant.toBitVec := by
        rw [hshMod, ← hwEq, ← hbEq]
      sym => fsteps_nogrp; tactic =>
        refine ⟨inLimbs[revN / 8]'(by omega), hldIn, ?_⟩
        sym =>
          fsteps_nogrp
          tactic => exact hdec
          tactic =>
            refine ⟨by rw [hidx1]; omega, ?_⟩
            rw [hidx1, ← hcurSet]
            rw [← hbyteBv] at hml'Eq
            exact hml'Eq
    · have hwEq : wVal = 0#64 := dite_eq_right hlk
      have hbyteBv : BitVec.setWidth 8
          (((0 : BitVec 64) >>>
            ((((outLen - (1 : BitVec 64) - idx) &&& (7 : BitVec 64)) <<<
              ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)).toNat % 64)) &&& 255#64) =
          bWant.toBitVec := by
        rw [hshMod, show (0 : BitVec 64) = wVal from hwEq.symm, ← hbEq]
      sym =>
        fsteps_nogrp
        tactic => exact hdec
        tactic =>
          refine ⟨by rw [hidx1]; omega, ?_⟩
          rw [hidx1, ← hcurSet]
          rw [← hbyteBv] at hml'Eq
          exact hml'Eq
  · have hidxEq : idx.toNat = outLen.toNat := by omega
    rw [hidxEq, ← htLen, List.take_length, htLen, ← hinitL, List.drop_length,
      List.append_nil] at hml
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hml

#assert_std3 bssl_rsa_limbs_to_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
