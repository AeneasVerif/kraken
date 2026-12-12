/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_nat_of_bytes` (`Runtime.Proofs.Ffi.lcnf_ffi_nat_of_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem cell_i8_0_eq (a : BitVec 64) : cell (t := i8) a 0#8 = bytes a [(0 : UInt8)] := rfl
private theorem cell_i8_1_eq (a : BitVec 64) : cell (t := i8) a 1#8 = bytes a [(1 : UInt8)] := rfl

private theorem bv64_or_byte_shift {a k b : Nat} (hk : k < 8) (ha : a < 2 ^ (8 * k))
    (hb : b < 256) :
    (BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k))) =
      BitVec.ofNat 64 (a + 2 ^ (8 * k) * b) := by
  have ha64 : a < 2 ^ 64 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hsum64 : a + 2 ^ (8 * k) * b < 2 ^ 64 := by
    have hmul : 2 ^ (8 * k) * b ≤ 2 ^ (8 * k) * 255 := Nat.mul_le_mul_left _ (by omega)
    have hpow : 2 ^ (8 * (k + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : 2 ^ (8 * k) * 256 = 2 ^ (8 * (k + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
    omega
  have hsh : (8#64 * BitVec.ofNat 64 k).toNat = 8 * k := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 by decide, show k % 2 ^ 64 = k by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hand : (BitVec.ofNat 64 a &&&
      (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k))) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rw [show (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k)) =
        BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k).toNat from rfl,
      BitVec.getLsbD_shiftLeft, hsh]
    by_cases hi8 : i < 8 * k
    · have hnot : ¬ (8 * k ≤ i) := by omega
      simp [hnot]
    · have haBit : (BitVec.ofNat 64 a).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        have hlt : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
        simp [hi, Nat.testBit_lt_two_pow hlt]
      simp [haBit]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  have hmul64 : 2 ^ (8 * k) * b < 2 ^ 64 := by omega
  rw [BitVec.toNat_add,
    show (BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k)) =
      BitVec.ofNat 64 b <<< (8#64 * BitVec.ofNat 64 k).toNat from rfl,
    BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.shiftLeft_eq,
    Nat.mul_comm b (2 ^ (8 * k)), Nat.mod_eq_of_lt hmul64, Nat.mod_eq_of_lt hsum64]

private theorem bv64_or_sentinel_shift {a k : Nat} (hk : k ≤ 7) (ha : a < 2 ^ (8 * k)) :
    (BitVec.ofNat 64 a ||| (1#64 <<< (8#64 * BitVec.ofNat 64 k))) =
      BitVec.ofNat 64 (2 ^ (8 * k) + a) := by
  have h := bv64_or_byte_shift (a := a) (k := k) (b := 1) (by omega) ha (by decide)
  simpa [Nat.mul_one, Nat.add_comm] using h

private theorem bv64_shl1_or1_boxNat {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n <<< 1#64) ||| 1#64) = boxNat n := by
  have hand : ((BitVec.ofNat 64 n <<< 1#64) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rw [show (BitVec.ofNat 64 n <<< 1#64) =
        BitVec.ofNat 64 n <<< (1#64 : BitVec 64).toNat from rfl, BitVec.getLsbD_shiftLeft,
      show (1#64 : BitVec 64).toNat = 1 from rfl]
    cases i with
    | zero => simp
    | succ j =>
      have h1lt : 1 < 2 ^ (j + 1) :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have htb : Nat.testBit 1 (j + 1) = false := Nat.testBit_lt_two_pow h1lt
      simp only [BitVec.getLsbD_ofNat, htb, Bool.and_false]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (BitVec.ofNat 64 n <<< 1#64) =
      BitVec.ofNat 64 n <<< (1#64 : BitVec 64).toNat from rfl,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 2 + 1 < 2 ^ 64)]
  unfold boxNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64)]
  omega

private theorem limbsVal_lt_pow_of_last_zero :
    ∀ (xs : List (BitVec 64)), xs ≠ [] → xs.getLast! = 0#64 →
      limbsVal xs < 2 ^ (64 * (xs.length - 1))
  | [], hne, _ => absurd rfl hne
  | [x], _, hlast => by
    have hx : x = 0#64 := by simpa [List.getLast!] using hlast
    simp [hx, limbsVal]
  | x :: y :: ys, _, hlast => by
    have hne1 : x :: y :: ys ≠ [] := by simp
    have hne' : y :: ys ≠ [] := by simp
    have hlast' : (y :: ys).getLast! = 0#64 := by
      rw [list_getLast!_eq_getLast _ hne1, List.getLast_cons hne'] at hlast
      rwa [list_getLast!_eq_getLast _ hne']
    have ih := limbsVal_lt_pow_of_last_zero (y :: ys) hne' hlast'
    have hx := x.isLt
    have hpow : 2 ^ (64 * ((x :: y :: ys).length - 1)) =
        2 ^ 64 * 2 ^ (64 * ((y :: ys).length - 1)) := by
      have heq : 64 * ((x :: y :: ys).length - 1) = 64 + 64 * ((y :: ys).length - 1) := by
        simp; omega
      rw [heq, Nat.pow_add]
    rw [limbsVal_cons, hpow]
    omega

private theorem mkMpzNatObj_canon_of_natOfBytesS {p : BitVec 64} {srcData : List UInt8}
    {limbs : List (BitVec 64)}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0)
    (hge8 : 8 ≤ srcData.length) (hlenMax : srcData.length ≤ ffiNatMaxBytes)
    (hlimbsLen : limbs.length = natSLimbCount srcData.length)
    (hval : limbsVal limbs = natOfBytesS srcData) :
    RtMpzNatCanon (mkMpzNatObj p limbs) (natOfBytesS srcData) ∧
      MpzCanon (mkMpzNatObj p limbs) := by
  have hn1 : 1 ≤ limbs.length := by rw [hlimbsLen]; unfold natSLimbCount; omega
  have hne : limbs ≠ [] := fun h => by simp [h] at hn1
  have hnMax : limbs.length ≤ ffiMpzMaxLimbs := by
    rw [hlimbsLen]; unfold natSLimbCount ffiNatMaxBytes ffiMpzMaxLimbs at *; omega
  have hlast : limbs.getLast! ≠ 0#64 := by
    intro hz
    have hlt := limbsVal_lt_pow_of_last_zero limbs hne hz
    have hlb : 2 ^ (64 * (limbs.length - 1)) ≤ natOfBytesS srcData := by
      have hpow : 64 * (limbs.length - 1) ≤ 8 * srcData.length := by
        rw [hlimbsLen]; unfold natSLimbCount; omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow) (natOfBytesS_bounds srcData).1
    rw [hval] at hlt
    omega
  have htb : (mkMpzNatObj p limbs).totalBytes = 16 + 8 * limbs.length := by
    simp [LcnfObj.totalBytes, mkMpzNatObj, mpzTag, arrayTag, sarrayTag, stringTag]
  have hwf : (mkMpzNatObj p limbs).Wf := by
    refine ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide,
      by dsimp [mkMpzNatObj]; decide, by simp [mkMpzNatObj, mpzTag], ?_, ?_, ?_, ?_⟩
    · rw [htb]; unfold rtMinObjBytes; omega
    · rw [htb]; unfold rtMaxObjBytes ffiMpzMaxLimbs at *; omega
    · rw [htb]; omega
    · simp only [mkMpzNatObj, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte]
      unfold ffiMpzMaxLimbs at *
      exact ⟨trivial, hnMax, by omega⟩
  have hge63 : 2 ^ 63 ≤ natOfBytesS srcData := natOfBytesS_ge_2p63 hge8
  refine ⟨⟨hwf, rfl, rfl, rfl, hn1, hnMax, hlast, hval, hge63⟩,
    ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, by dsimp [mkMpzNatObj]; decide,
      rfl, rfl, rfl, by dsimp [mkMpzNatObj]; omega, ?_⟩⟩
  dsimp [mkMpzNatObj]
  unfold ffiMpzMaxLimbs at hnMax
  omega

private theorem ffi_sep_assoc_r (A B C : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_cast hm (by ac_rfl)

private theorem ffi_alloc_split_2cells {p : BitVec 64} {n : Nat} {RT Rest : Mem 64 → Prop}
    {m1 : Mem 64} (hn : 16 + n ≤ 2 ^ 64) (hm1 : (RT ⋆ region p (16 + n) ⋆ Rest) m1) :
    ∃ w0 w1 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ region (p + 16#64) n ⋆ RT ⋆ Rest) m1 := by
  framecalc

private theorem ffi_copy_pre {p : BitVec 64} {n : Nat} {w0 w1 : BitVec 64}
    {srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ (region (p + 16#64) n ⋆
      (RT ⋆ (bytes srcPtr srcData ⋆ R))))) m) :
    (bytes srcPtr srcData ⋆ region (p + 16#64) n ⋆
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ RT ⋆ R)) m := by
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_pad_init_mem {p len : BitVec 64} {totalB : Nat}
    {srcData : List UInt8} {hdr metaW : BitVec 64} {srcPtr : BitVec 64}
    {RT R : Mem 64 → Prop} {m : Mem 64}
    (hlen : srcData.length = len.toNat)
    (h1 : (len + 1#64).toNat = len.toNat + 1)
    (hm : (cell (t := i8) (p + 16#64 + len) 1#8 ⋆
      (region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
        (bytes (p + 16#64) srcData ⋆ (cell64 p hdr ⋆ (cell64 (p + 8#64) metaW ⋆
          (RT ⋆ (bytes srcPtr srcData ⋆ R))))))) m) :
    (bytes (p + 16#64) (srcData ++ [1] ++ List.replicate ((len + 1#64).toNat - len.toNat - 1) 0) ⋆
      region (p + 16#64 + (len + 1#64)) (totalB - (len + 1#64).toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  have hlenBv : BitVec.ofNat 64 srcData.length = len := by rw [hlen]; bv_omega
  rw [h1, show len.toNat + 1 - len.toNat - 1 = 0 by omega, List.replicate_zero, List.append_nil]
  rw [← hlenBv] at hm
  framecalc [-FC.cell_i8_eq_bytes, cell_i8_1_eq, ← FC.bytes_append_imp,
    -FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_pad_pop_byte_init {p len : BitVec 64} {totalB : Nat} {bs : List UInt8}
    {hdr metaW srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hlt : len.toNat < totalB) (htot : totalB ≤ 2 ^ 64)
    (hm : (bytes srcPtr srcData ⋆ bytes (p + 16#64) bs ⋆
      region (p + 16#64 + len) (totalB - len.toNat) ⋆
      (cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ R)) m) :
    ∃ b0 : BitVec 8,
      (cell (t := i8) (p + 16#64 + len) b0 ⋆
        region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
        bytes (p + 16#64) bs ⋆ cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆
        RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  framecalc [-FC.cell64_eq_bytes]

private theorem ffi_pad_pop_byte {p pad : BitVec 64} {totalB : Nat} {bs : List UInt8}
    {hdr metaW srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hlt : pad.toNat < totalB) (htot : totalB ≤ 2 ^ 64)
    (hm : (bytes (p + 16#64) bs ⋆ region (p + 16#64 + pad) (totalB - pad.toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m) :
    ∃ b0 : BitVec 8,
      (cell (t := i8) (p + 16#64 + pad) b0 ⋆
        region (p + 16#64 + (pad + 1)) (totalB - pad.toNat - 1) ⋆
        bytes (p + 16#64) bs ⋆ cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆
        RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  framecalc [-FC.cell64_eq_bytes]

private theorem ffi_pad_step_mem {p pad : BitVec 64} {totalB : Nat} {bs : List UInt8}
    {hdr metaW srcPtr : BitVec 64} {srcData : List UInt8} {RT R : Mem 64 → Prop} {m : Mem 64}
    (hbsLen : bs.length = pad.toNat)
    (hpad1 : (pad + 1 : BitVec 64).toNat = pad.toNat + 1)
    (hm : (cell (t := i8) (p + 16#64 + pad) 0#8 ⋆
      (region (p + 16#64 + (pad + 1)) (totalB - pad.toNat - 1) ⋆
        (bytes (p + 16#64) bs ⋆ (cell64 p hdr ⋆ (cell64 (p + 8#64) metaW ⋆
          (RT ⋆ (bytes srcPtr srcData ⋆ R))))))) m) :
    (bytes (p + 16#64) (bs ++ [0]) ⋆
      region (p + 16#64 + (pad + 1#64)) (totalB - (pad + 1#64).toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m := by
  have hpadBv : BitVec.ofNat 64 bs.length = pad := by rw [hbsLen]; bv_omega
  rw [← hpadBv] at hm
  change (bytes (p + 16#64) (bs ++ [0]) ⋆
      region (p + 16#64 + (pad + 1)) (totalB - (pad + 1 : BitVec 64).toNat) ⋆
      cell64 p hdr ⋆ cell64 (p + 8#64) metaW ⋆ RT ⋆ bytes srcPtr srcData ⋆ R) m
  rw [hpad1]
  framecalc [-FC.cell_i8_eq_bytes, cell_i8_0_eq, ← FC.bytes_append_imp,
    -FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_mpz_mem_fold {p srcPtr : BitVec 64} {limbs : List (BitVec 64)}
    {fullBs srcData : List UInt8} {k : Nat} {metaW : BitVec 64}
    {RT R : Mem 64 → Prop} {m : Mem 64}
    (harr : bytes (p + 16#64) fullBs = array64 (p + 16#64) limbs)
    (hmeta : metaW = (BitVec.ofNat 64 k ||| (BitVec.ofNat 64 k <<< 32)))
    (hk : limbs.length = k)
    (hm : (bytes (p + 16#64) fullBs ⋆ Std.ExtHashMap.emp ⋆
      cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
      RT ⋆ bytes srcPtr srcData ⋆ R) m) :
    (RT ⋆
      (cell64 p mpzHeaderWord ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 limbs.length ||| (BitVec.ofNat 64 limbs.length <<< 32)) ⋆
        array64 (p + 16#64) limbs) ⋆
      bytes srcPtr srcData ⋆ R) m := by
  subst hmeta; rw [← hk, harr] at hm
  framecalc [-FC.cell64_eq_bytes, -FC.region_open]

private theorem ffi_nat_of_bytes_small_wp (Γ : Env)
    {rt srcPtr len : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {srcData : List UInt8} {RT R : Mem 64 → Prop}
    (hlen : srcData.length = len.toNat) (hle7 : len.toNat ≤ 7)
    (hm : (RT ⋆ bytes srcPtr srcData ⋆ R) m)
    (hPost : Q (boxNat (natOfBytesS srcData), ()) m) :
    Func.wp Γ lcnf_ffi_nat_of_bytes_body (rt, srcPtr, len, ()) m Q X := by
  dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    all_goals ftactic =>
      first
        | (exfalso; c0_grind)
        | (refine rt_wp_while_state
             (proj := fun k : Nat => (BitVec.ofNat 64 (bytesToNatLE (srcData.take k)),
               BitVec.ofNat 64 k, ()))
             (μ := fun k : Nat => len.toNat - k)
             (Inv := fun k m' => m' = m ∧ k ≤ len.toNat)
             ?_ ?_
           · intro L hL
             exact hL 0 m ⟨rfl, Nat.zero_le _⟩
           · intro L k m' ⟨hmEq, hkLe⟩ ih
             rcases hmEq with rfl
             dsimp only [Blocks.get_here]
             by_cases hltNat : k < len.toNat
             · have hltSrc : k < srcData.length := by omega
               have hkbv : (BitVec.ofNat 64 k).toNat = k := by
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
               sym =>
                 fsteps
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (simp +zetaDelta only [fc_ofInt_ofBytes_take1_eq srcData k hltSrc]
                        have htake : srcData.take (k + 1) = srcData.take k ++ [srcData[k]] := by
                          rw [List.take_add_one, List.getElem?_eq_getElem hltSrc,
                            Option.toList_some]
                        have hbytesSum : bytesToNatLE (srcData.take (k + 1)) =
                            bytesToNatLE (srcData.take k) + 2 ^ (8 * k) * srcData[k].toNat := by
                          rw [htake, bytesToNatLE_append, List.length_take_of_le (by omega),
                            bytesToNatLE_cons, bytesToNatLE_nil, Nat.mul_zero, Nat.add_zero]
                        have hvLt : bytesToNatLE (srcData.take k) < 2 ^ (8 * k) := by
                          have := bytesToNatLE_lt (srcData.take k)
                          rwa [List.length_take_of_le (by omega)] at this
                        rw [bv8_zext_setWidth64]
                        have h8k' : (8 * BitVec.ofNat 64 k : BitVec 64).toNat = 8 * k := by
                          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, hkbv,
                            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
                        have hshEqk : (BitVec.ofNat 64 srcData[k].toNat <<<
                            ((8 * BitVec.ofNat 64 k : BitVec 64).toNat % 64)) =
                            (BitVec.ofNat 64 srcData[k].toNat <<<
                              (8#64 * BitVec.ofNat 64 k)) := by
                          rw [BitVec.shiftLeft_eq',
                            show (8#64 * BitVec.ofNat 64 k).toNat = 8 * k from h8k',
                            h8k', Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
                        rw [hshEqk, bv64_or_byte_shift (by omega) hvLt srcData[k].toNat_lt,
                          ← hbytesSum,
                          show (BitVec.ofNat 64 k + 1 : BitVec 64) =
                            BitVec.ofNat 64 (k + 1) by bv_omega]
                        exact ih (k + 1) _ (by omega) ⟨rfl, by omega⟩)
             · have hkEq : k = len.toNat := by omega
               subst hkEq
               have hkbv : (BitVec.ofNat 64 len.toNat).toNat = len.toNat := by
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
               sym =>
                 fsteps
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (rw [← hlen, List.take_length]
                        have h8len : (8 * len : BitVec 64).toNat % 64 = 8 * srcData.length := by
                          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, ← hlen,
                            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 64)]
                        have hor := bv64_or_sentinel_shift (a := bytesToNatLE srcData)
                          (k := srcData.length) (by omega) (bytesToNatLE_lt srcData)
                        have hshEq : (1 : BitVec 64) <<< (8 * srcData.length) =
                            1#64 <<< (8#64 * BitVec.ofNat 64 srcData.length) := by
                          rw [BitVec.shiftLeft_eq']
                          congr 1
                          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : srcData.length < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 2 ^ 64)]
                        rw [h8len, hshEq, hor]
                        change Q (((BitVec.ofNat 64 (natOfBytesS srcData) <<< 1#64) |||
                          1#64), ()) m'
                        rw [bv64_shl1_or1_boxNat (natOfBytesS_lt_2p63 (by omega))]
                        exact hPost))

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_of_bytes`. -/
public theorem lcnf_ffi_nat_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiNatOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    exact ffi_nat_of_bytes_small_wp Γ hlen hle7 hm hPost
  · dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
    change LeanQbe.T.wp _ _ _ _ _
    rw [ite_eq_right hle7] at hPost
    have hgt7 : 7 < len.toNat := Nat.lt_of_not_le hle7
    have hnlimbsEq := ffi_nat_nlimbs_bv len
    by_cases hvalid : len.toNat ≤ ffiNatMaxBytes ∧ natSAllocBytes len.toNat ≤ st.rem
    · rw [ite_eq_left hvalid] at hPost
      have hszEq : natSAllocBytes len.toNat = 16 + 8 * natSLimbCount len.toNat := by
        unfold natSAllocBytes; rw [ite_eq_right hle7]
      have hszLt : natSAllocBytes len.toNat < rtMaxObjBytes := by
        rw [hszEq]; unfold natSLimbCount rtMaxObjBytes ffiNatMaxBytes at *; omega
      have hszLo : rtMinObjBytes ≤ natSAllocBytes len.toNat := by
        rw [hszEq]; unfold natSLimbCount rtMinObjBytes; omega
      have hszAlign : align8 (natSAllocBytes len.toNat) = natSAllocBytes len.toNat := by
        rw [hszEq]; unfold align8; omega
      have hszBv := ffi_nat_sz_bv len hvalid.1 hgt7
      have hszDiv : natSAllocBytes len.toNat = 16 + 8 * (len.toNat / 8 + 1) := by
        unfold natSAllocBytes natSLimbCount; rw [ite_eq_right hle7]
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (exfalso
               have := st.curLeEnd; have := ffi_sub_rem st
               unfold ffiNatMaxBytes at *
               c0_grind)
            | (refine wp_call_of_spec _ _ (hAlloc _ _ _ _ ?_)
               dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
               rw [show (16 + 8 * (len >>> (OfNat.ofNat 3 : Nat) + 1) : BitVec 64) =
                   BitVec.ofNat 64 (natSAllocBytes len.toNat) from hszBv,
                 BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by unfold rtMaxObjBytes at hszLt; omega), hszAlign]
               refine ⟨st, bytes srcPtr srcData ⋆ R,
                 by unfold rtMaxObjBytes at hszLt; omega, hszLo, hszLt, Or.inr hvalid.2,
                 ffi_sep_assoc_r _ _ _ hm, fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
               have hrem16 : natSAllocBytes len.toNat - 16 = 8 * natSLimbCount len.toNat := by
                 rw [hszEq]; omega
               have hm1' : ∃ w0 w1 : BitVec 64,
                   (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
                     region (p + 16#64) (8 * natSLimbCount len.toNat) ⋆
                     rtC0Inv rt st' ⋆ (bytes srcPtr srcData ⋆ R)) m1 :=
                 ffi_alloc_split_2cells (by unfold natSLimbCount ffiNatMaxBytes at *; omega)
                   (by rw [← hszEq]; exact hm1)
               obtain ⟨w0, w1, hm1'⟩ := hm1'; clear hm1
               let metaW : BitVec 64 := BitVec.ofNat 64 (natSLimbCount len.toNat) |||
                 (BitVec.ofNat 64 (natSLimbCount len.toNat) <<< 32)
               have hsh : ((len >>> (OfNat.ofNat 3 : Nat) + 1 : BitVec 64) <<<
                   (BitVec.signExtend 64 32#32)) =
                   (BitVec.ofNat 64 (natSLimbCount len.toNat) <<< 32) := by
                 rw [hnlimbsEq, BitVec.shiftLeft_eq']; rfl
               have hhdr : mpzHeaderWord = 18014398509481984001#64 := rfl
               sym =>
                 fsteps
                 ftactic =>
                   refine wp_call_of_spec _ _ (hCopy _ _ _ _ ?_)
                   dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
                   refine ⟨srcData, 8 * natSLimbCount len.toNat, _, hlen,
                     by unfold natSLimbCount; omega,
                     by unfold natSLimbCount ffiNatMaxBytes at *; omega,
                     ffi_copy_pre ‹_›, fun m4 hm4 => ?_⟩
                   clear hm1'
                   let totalB : Nat := 8 * natSLimbCount len.toNat
                   have htotalB64 : totalB < 2 ^ 64 := by
                     dsimp only [totalB]; unfold natSLimbCount ffiNatMaxBytes at *; omega
                   have htbNat : (BitVec.ofNat 64 totalB).toNat = totalB := by
                     rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotalB64]
                   have htotalBv : 8 * ((len >>> (OfNat.ofNat 3 : Nat)) + 1) =
                       BitVec.ofNat 64 totalB := by
                     dsimp only [totalB]; rw [hnlimbsEq]; bv_omega
                   have hlenBv : BitVec.ofNat 64 srcData.length = len := by bv_omega
                   have hremSent : 0 < totalB - len.toNat := by
                     dsimp only [totalB]; unfold natSLimbCount; omega
                   have hmetaEq : (len >>> 3 + 1#64 ||| (len >>> 3 + 1#64) <<< 32) = metaW := by
                     dsimp only [metaW]
                     rw [show (1#64 : BitVec 64) = 1 from rfl, hnlimbsEq]
                   rw [← hhdr, hmetaEq] at hm4
                   have hm4' : ∃ b0 : BitVec 8,
                       (cell (t := i8) (p + 16#64 + len) b0 ⋆
                         region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
                         bytes (p + 16#64) srcData ⋆ cell64 p mpzHeaderWord ⋆
                         cell64 (p + 8#64) metaW ⋆ rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) m4 :=
                     ffi_pad_pop_byte_init (by omega)
                       (by dsimp only [totalB] at htotalB64; omega) hm4
                   obtain ⟨b0, hm4'⟩ := hm4'; clear hm4
                   sym =>
                     fsteps_nogrp
                     ftactic =>
                       rw [htotalBv]
                       refine rt_wp_while_state1
                         (proj := fun pad : BitVec 64 => pad)
                         (μ := fun pad : BitVec 64 => totalB - pad.toNat)
                         (Inv := fun pad mL =>
                           len.toNat + 1 ≤ pad.toNat ∧ pad.toNat ≤ totalB ∧
                           (bytes (p + 16#64) (srcData ++ [1] ++
                               List.replicate (pad.toNat - len.toNat - 1) 0) ⋆
                             region (p + 16#64 + pad) (totalB - pad.toNat) ⋆
                             cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
                             rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) mL)
                         ?_ ?_
                     · ftactic =>
                         intro L hL
                         have hlen1 : (len + 1#64).toNat = len.toNat + 1 := by
                           rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                             Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at *; omega)]
                         refine hL (len + 1#64) _
                           ⟨by omega, by dsimp only [totalB]; unfold natSLimbCount; omega, ?_⟩
                         exact ffi_pad_init_mem hlen hlen1 ‹_›
                     · ftactic =>
                         intro L pad mL ⟨hpadLo, hpadHi, hmL⟩ ih
                         by_cases hcLt : pad.toNat < totalB
                         · have hpad1 : (pad + 1 : BitVec 64).toNat = pad.toNat + 1 := by
                             rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                               Nat.mod_eq_of_lt (by omega)]
                           have hmL0 : ∃ b0 : BitVec 8,
                               (cell (t := i8) (p + 16#64 + pad) b0 ⋆
                                 region (p + 16#64 + (pad + 1)) (totalB - pad.toNat - 1) ⋆
                                 bytes (p + 16#64) (srcData ++ [1] ++
                                   List.replicate (pad.toNat - len.toNat - 1) 0) ⋆
                                 cell64 p mpzHeaderWord ⋆ cell64 (p + 8#64) metaW ⋆
                                 rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) mL :=
                             ffi_pad_pop_byte hcLt (by dsimp only [totalB] at htotalB64; omega) hmL
                           obtain ⟨b0, hmL0⟩ := hmL0; clear hmL
                           sym =>
                             fsteps
                             · ftactic => rw [hpad1]; omega
                             · ftactic =>
                                 have hrepSucc :
                                     srcData ++ [1] ++
                                       List.replicate (pad.toNat - len.toNat - 1) (0 : UInt8) ++
                                       [0] =
                                     srcData ++ [1] ++
                                       List.replicate ((pad + 1).toNat - len.toNat - 1) 0 := by
                                   rw [hpad1, show pad.toNat + 1 - len.toNat - 1 =
                                       (pad.toNat - len.toNat - 1) + 1 by omega,
                                     List.replicate_succ', ← List.append_assoc]
                                 refine ⟨by omega, by omega, ?_⟩
                                 rw [← hrepSucc]
                                 exact ffi_pad_step_mem (by simp [hlen]; omega) hpad1 ‹_›
                         · have hpadEq : pad.toNat = totalB := by omega
                           sym =>
                             fsteps
                             · ftactic =>
                                 have hrem0 : totalB - pad.toNat = 0 := by omega
                                 rw [hrem0, region_zero] at hmL
                                 let fullBs := srcData ++ [1] ++
                                   List.replicate (totalB - len.toNat - 1) (0 : UInt8)
                                 have hfullLen : fullBs.length = 8 * natSLimbCount len.toNat := by
                                   simp [fullBs, totalB, hlen]; unfold natSLimbCount; omega
                                 obtain ⟨hll, _, hvalL, harrL⟩ :=
                                   bytes_eq_array64_of_len_mul8 (a := p + 16#64)
                                     (k := natSLimbCount len.toNat) hfullLen
                                     (by dsimp only [totalB] at htotalB64; omega)
                                 let limbs := bytesToLimbs64 (natSLimbCount len.toNat) fullBs
                                 have hvalS : limbsVal limbs = natOfBytesS srcData := by
                                   dsimp only [limbs]; rw [hvalL]
                                   dsimp only [fullBs]
                                   rw [bytesToNatLE_append, bytesToNatLE_replicate_zero,
                                     Nat.mul_zero, Nat.add_zero]
                                   exact (natOfBytesS_eq_bytesToNatLE_snoc srcData).symm
                                 have hcanons := mkMpzNatObj_canon_of_natOfBytesS hp0 hp8
                                   (by omega) (by rw [hlen]; exact hvalid.1)
                                   (by rw [hlen]; exact hll) hvalS
                                 have hevenP : (p &&& 1#64) = 0#64 := bv64_and1_zero_of_mod8 hp8
                                 refine hPost p st' (mkMpzNatObj p limbs) mL hp0 hp8 hevenP hpr
                                   hremLe hremLo rfl hcanons.1 hcanons.2 ?_
                                 rw [lcnfObjMem_mkMpzNatObj]
                                 rw [hpadEq] at hmL
                                 exact ffi_mpz_mem_fold harrL rfl hll hmL)
    · rw [ite_eq_right hvalid] at hPost
      by_cases hcap : len.toNat ≤ ffiNatMaxBytes
      · have hszDiv : natSAllocBytes len.toNat = 16 + 8 * (len.toNat / 8 + 1) := by
          unfold natSAllocBytes natSLimbCount; rw [ite_eq_right hle7]
        sym =>
          fsteps
          all_goals ftactic =>
            first
              | exact hPost
              | (exfalso
                 have := st.curLeEnd; have := ffi_sub_rem st
                 unfold ffiNatMaxBytes at *
                 c0_grind)
      · sym =>
          fsteps
          all_goals ftactic =>
            first
              | exact hPost
              | (exfalso; unfold ffiNatMaxBytes at hcap; c0_grind)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
