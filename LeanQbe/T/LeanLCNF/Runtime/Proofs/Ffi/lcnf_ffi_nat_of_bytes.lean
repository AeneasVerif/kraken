/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_of_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_nat_of_bytes` (`Runtime.Proofs.Ffi.lcnf_ffi_nat_of_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "ffi2_steps" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsteps))
local macro "ffi2_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

private theorem cell_i8_0_eq (a : BitVec 64) : cell (t := i8) a 0#8 = bytes a [(0 : UInt8)] := rfl
private theorem cell_i8_1_eq (a : BitVec 64) : cell (t := i8) a 1#8 = bytes a [(1 : UInt8)] := rfl

@[local c0_load] private theorem ffi_c0_load_bytes_bv {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i) = some (BitVec.ofNat 8 (bs[i.toNat]'hi).toNat) :=
  r2_load_bytes_bv h hi hlen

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
    ⟨hp0, hp8, by dsimp [mkMpzNatObj]; decide, rfl, rfl, rfl, rfl,
      by dsimp [mkMpzNatObj]; omega, ?_⟩⟩
  dsimp [mkMpzNatObj]
  unfold ffiMpzMaxLimbs at hnMax
  omega

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_of_bytes`. -/
public theorem lcnf_ffi_nat_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiNatOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_of_bytes_body]
  by_cases hle7 : len.toNat ≤ 7
  · rw [ite_eq_left hle7] at hPost
    ffi2_steps
    refine wp_while_state
      (proj := fun k : Nat => (BitVec.ofNat 64 (bytesToNatLE (srcData.take k)),
        BitVec.ofNat 64 k, ()))
      (μ := fun k : Nat => len.toNat - k)
      (Inv := fun k m' => m' = m ∧ k ≤ len.toNat)
      ?_ ?_
    · intro L hL
      exact hL 0 m ⟨rfl, Nat.zero_le _⟩
    · intro L k m' ⟨hmEq, hkLe⟩ ih
      rcases hmEq with rfl
      ffi2_steps
      · have hltNat : k < len.toNat := by
          have hc : (BitVec.ofNat 64 k).toNat < len.toNat := by assumption
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
        have hltSrc : k < srcData.length := by omega
        have hmBytes : m' =*> bytes srcPtr srcData := by framecalc
        have hload := r2_load_bytes_bv hmBytes.choose_spec
          (i := BitVec.ofNat 64 k)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hltSrc)
          (by omega)
        ffi2_steps
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        have htake : srcData.take (k + 1) = srcData.take k ++ [srcData[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hltSrc, Option.toList_some]
        have hbytesSum : bytesToNatLE (srcData.take (k + 1)) =
            bytesToNatLE (srcData.take k) + 2 ^ (8 * k) * srcData[k].toNat := by
          rw [htake, bytesToNatLE_append, List.length_take_of_le (by omega), bytesToNatLE_cons,
            bytesToNatLE_nil, Nat.mul_zero, Nat.add_zero]
        have hvLt : bytesToNatLE (srcData.take k) < 2 ^ (8 * k) := by
          have := bytesToNatLE_lt (srcData.take k)
          rwa [List.length_take_of_le (by omega)] at this
        have hset64 : ((BitVec.ofNat 8 srcData[k].toNat).setWidth 64) =
            BitVec.ofNat 64 srcData[k].toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt srcData[k].toNat_lt,
            Nat.mod_eq_of_lt (Nat.lt_trans srcData[k].toNat_lt (by decide))]
        rw [hset64]
        have hshEqk : (BitVec.ofNat 64 srcData[k].toNat <<< ((8 * BitVec.ofNat 64 k).toNat % 64)) =
            (BitVec.ofNat 64 srcData[k].toNat <<< (8 * BitVec.ofNat 64 k)) := by
          have h8k' : (8 * BitVec.ofNat 64 k).toNat = 8 * k := by
            rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64)]
          rw [show (BitVec.ofNat 64 srcData[k].toNat <<< (8 * BitVec.ofNat 64 k)) =
              BitVec.ofNat 64 srcData[k].toNat <<< (8 * BitVec.ofNat 64 k).toNat from rfl,
            h8k', Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
        have hor : (BitVec.ofNat 64 (bytesToNatLE (srcData.take k)) |||
            (BitVec.ofNat 64 srcData[k].toNat <<< ((8 * BitVec.ofNat 64 k).toNat % 64))) =
            BitVec.ofNat 64 (bytesToNatLE (srcData.take (k + 1))) := by
          rw [hshEqk, hbytesSum]
          exact bv64_or_byte_shift (by omega) hvLt srcData[k].toNat_lt
        have hadd1 : BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          change (k % 2 ^ 64 + 1) % 2 ^ 64 = (k + 1) % 2 ^ 64
          rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
        rw [hor, hadd1]
        exact ih (k + 1) m' (by omega) ⟨rfl, by omega⟩
      · have hkEq : k = len.toNat := by
          have hc : ¬ (BitVec.ofNat 64 k).toNat < len.toNat := by assumption
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
          omega
        subst hkEq
        rw [← hlen, List.take_length]
        have h8len : (8 * len).toNat % 64 = 8 * srcData.length := by
          rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, ← hlen,
            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 64)]
        have hor := bv64_or_sentinel_shift (a := bytesToNatLE srcData) (k := srcData.length)
          (by omega) (bytesToNatLE_lt srcData)
        have hshEq : (1 : BitVec 64) <<< (8 * srcData.length) =
            1#64 <<< (8#64 * BitVec.ofNat 64 srcData.length) := by
          rw [show 1#64 <<< (8#64 * BitVec.ofNat 64 srcData.length) =
              1#64 <<< (8#64 * BitVec.ofNat 64 srcData.length).toNat from rfl]
          congr 1
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : srcData.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * srcData.length < 2 ^ 64)]
        rw [h8len, hshEq, hor]
        change Q (((BitVec.ofNat 64 (natOfBytesS srcData) <<< 1#64) ||| 1#64), ()) m'
        rw [bv64_shl1_or1_boxNat (natOfBytesS_lt_2p63 (by omega))]
        exact hPost
  · rw [ite_eq_right hle7] at hPost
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
      ffi2_steps
      · exfalso; unfold ffiNatMaxBytes at hvalid
        have hc : 268435431 < len.toNat := by assumption
        omega
      · exfalso
        have hc : st.hdr.s_end.toNat < st.hdr.s_cur.toNat := by assumption
        have := st.curLeEnd; omega
      · exfalso; try rw [ffi_sub_rem st] at *
        try rw [ffi_nat_sz_rhs_eq len hvalid.1 hgt7] at *
        omega
      · ffi2_call hAlloc
        dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
        rw [show (16 + 8 * (len >>> (OfNat.ofNat 3 : Nat) + 1) : BitVec 64) =
            BitVec.ofNat 64 (natSAllocBytes len.toNat) from hszBv,
          BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold rtMaxObjBytes at hszLt; omega), hszAlign]
        refine ⟨st, bytes srcPtr srcData ⋆ R,
          by unfold rtMaxObjBytes at hszLt; omega, hszLo, hszLt, Or.inr hvalid.2,
          by framecalc, fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
        have hrem16 : natSAllocBytes len.toNat - 16 = 8 * natSLimbCount len.toNat := by
          rw [hszEq]; omega
        have hge16 : 16 ≤ natSAllocBytes len.toNat := by rw [hszEq]; omega
        have hfit16 : natSAllocBytes len.toNat ≤ 2 ^ 64 := by
          unfold rtMaxObjBytes at hszLt; omega
        have hm1' : ∃ w0 w1 : BitVec 64,
            (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
              region (p + 16#64) (8 * natSLimbCount len.toNat) ⋆
              rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) m1 := by
          rw [← hrem16]; framecalc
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
            ffi2_call hCopy
            dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
            refine ⟨srcData, 8 * natSLimbCount len.toNat, _, hlen,
              by unfold natSLimbCount; omega,
              by unfold natSLimbCount ffiNatMaxBytes at *; omega,
              by framecalc [-FC.cell64_eq_bytes, -FC.region_open], fun m4 hm4 => ?_⟩
            clear hm1'
            let totalB : Nat := 8 * natSLimbCount len.toNat
            have htotalB64 : totalB < 2 ^ 64 := by
              dsimp only [totalB]; unfold natSLimbCount ffiNatMaxBytes at *; omega
            have htbNat : (BitVec.ofNat 64 totalB).toNat = totalB := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotalB64]
            have htotalBv : 8 * ((len >>> (OfNat.ofNat 3 : Nat)) + 1) =
                BitVec.ofNat 64 totalB := by
              apply BitVec.eq_of_toNat_eq; dsimp only [totalB]
              have hnl : natSLimbCount len.toNat < 2 ^ 64 := by
                unfold natSLimbCount ffiNatMaxBytes at *; omega
              rw [hnlimbsEq]
              simp only [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
            have hlenBv : BitVec.ofNat 64 srcData.length = len := by
              rw [hlen]; apply BitVec.eq_of_toNat_eq; simp
            have hremSent : 0 < totalB - len.toNat := by
              dsimp only [totalB]; unfold natSLimbCount; omega
            have hm4' : ∃ b0 : BitVec 8,
                (cell (t := i8) (p + 16#64 + len) b0 ⋆
                  region (p + 16#64 + (len + 1#64)) (totalB - len.toNat - 1) ⋆
                  bytes (p + 16#64) srcData ⋆ cell64 p mpzHeaderWord ⋆
                  cell64 (p + 8#64) metaW ⋆ rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) m4 := by
              framecalc [-FC.cell64_eq_bytes]
            obtain ⟨b0, hm4'⟩ := hm4'; clear hm4
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [htotalBv]
                refine wp_while_state1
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
                  rw [hlen1, show len.toNat + 1 - len.toNat - 1 = 0 by omega,
                    List.replicate_zero, List.append_nil]
                  framecalc [-FC.cell_i8_eq_bytes, cell_i8_1_eq, ← FC.bytes_append_imp,
                    -FC.cell64_eq_bytes, -FC.region_open]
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
                          rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R) mL := by
                      framecalc [-FC.cell64_eq_bytes]
                    obtain ⟨b0, hmL0⟩ := hmL0; clear hmL
                    sym =>
                      fsteps
                      · ftactic => rw [hpad1]; omega
                      · ftactic =>
                          have hrepSucc :
                              srcData ++ [1] ++
                                List.replicate (pad.toNat - len.toNat - 1) (0 : UInt8) ++ [0] =
                              srcData ++ [1] ++
                                List.replicate ((pad + 1).toNat - len.toNat - 1) 0 := by
                            rw [hpad1, show pad.toNat + 1 - len.toNat - 1 =
                                (pad.toNat - len.toNat - 1) + 1 by omega,
                              List.replicate_succ', ← List.append_assoc]
                          refine ⟨by omega, by omega, ?_⟩
                          rw [← hrepSucc]
                          framecalc [-FC.cell_i8_eq_bytes, cell_i8_0_eq, ← FC.bytes_append_imp,
                            -FC.cell64_eq_bytes, -FC.region_open]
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
                          have hcanons := mkMpzNatObj_canon_of_natOfBytesS hp0 hp8 (by omega)
                            (by rw [hlen]; exact hvalid.1) (by rw [hlen]; exact hll) hvalS
                          have hevenP : (p &&& 1#64) = 0#64 := bv64_and1_zero_of_mod8 hp8
                          refine hPost p st' (mkMpzNatObj p limbs) mL hp0 hp8 hevenP hpr
                            hremLe hremLo rfl hcanons.1 hcanons.2 ?_
                          rw [lcnfObjMem_mkMpzNatObj, show BitVec.ofNat 64 limbs.length =
                              BitVec.ofNat 64 (natSLimbCount len.toNat) from by rw [hll], ← harrL]
                          framecalc [-FC.cell64_eq_bytes, -FC.region_open]
    · rw [ite_eq_right hvalid] at hPost
      by_cases hcap : len.toNat ≤ ffiNatMaxBytes
      · have hszBv := ffi_nat_sz_bv len hcap hgt7
        ffi2_steps <;> first
          | exact hPost
          | (exfalso; unfold ffiNatMaxBytes at hcap
             have hc : 268435431 < len.toNat := by assumption
             omega)
          | (exfalso
             have hc : st.hdr.s_end.toNat < st.hdr.s_cur.toNat := by assumption
             have := st.curLeEnd; omega)
          | (exfalso
             try rw [ffi_sub_rem st] at *
             try rw [ffi_nat_sz_rhs_eq len hcap hgt7] at *
             exact hvalid ⟨hcap, by omega⟩)
      · ffi2_steps <;> first
          | exact hPost
          | (exfalso; unfold ffiNatMaxBytes at hcap
             have hc : ¬ 268435431 < len.toNat := by assumption
             omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
