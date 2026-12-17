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
# FrameCalc V2.9 WP Proof of `bssl_rsa_verify_raw`

Proves `bssl_rsa_verify_raw_wp` against `bsslRsaVerifyRawSpec ro`: composes
`bssl_rsa_check_public_key`, `bssl_rsa_bytes_to_limbs`, `bssl_rsa_limbs_ge`,
`bssl_rsa_mod_exp_pub`, and `bssl_rsa_limbs_to_bytes` over stack `u64 limbs[64]` (`512` B),
refining RFC 8017 §5.2.2 `Ref.RsaPss.rsaVerifyRaw` via `Proofs.Ref.RsaPss.montModExp_eq_pow_mod`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem evalLimbs_lt_pow64 : ∀ (xs : List UInt64), evalLimbs xs < 2 ^ (64 * xs.length)
  | [] => by simp [evalLimbs]
  | x :: xs => by
    have ih := evalLimbs_lt_pow64 xs
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    simp only [evalLimbs, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2 ^ 64)]
    have h1 : evalLimbs xs + 1 ≤ 2 ^ (64 * xs.length) := ih
    have h2 : 2 ^ 64 * (evalLimbs xs + 1) ≤ 2 ^ 64 * 2 ^ (64 * xs.length) :=
      Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

private theorem evalLimbs_append (xs ys : List UInt64) :
    evalLimbs (xs ++ ys) = evalLimbs xs + 2 ^ (64 * xs.length) * evalLimbs ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x rest ih =>
    simp only [List.cons_append, evalLimbs, List.length_cons]
    rw [ih, Nat.mul_succ, Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ 64) (2 ^ (64 * rest.length)), Nat.add_assoc]

private theorem evalLimbs_byte_at : ∀ (xs : List UInt64) (rev : Nat),
    (evalLimbs xs / 256 ^ rev) % 256 =
      ((xs.getD (rev / 8) 0) >>> UInt64.ofNat ((rev % 8) * 8)).toNat % 256
  | [], rev => by
    simp only [evalLimbs, Nat.zero_div, Nat.zero_mod, List.getD, List.getElem?_nil,
      Option.getD_none, UInt64.toNat_shiftRight, show (0 : UInt64).toNat = 0 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.zero_div, Nat.zero_mod]
  | x :: rest, rev => by
    by_cases h8 : rev < 8
    · have hdiv0 : rev / 8 = 0 := Nat.div_eq_of_lt h8
      have hmod : rev % 8 = rev := Nat.mod_eq_of_lt h8
      have hpow256 : 256 ^ rev = 2 ^ (rev * 8) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_comm]
      have h64 : 2 ^ 64 = 256 ^ rev * (256 * 2 ^ (64 - rev * 8 - 8)) := by
        rw [hpow256, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add,
          show rev * 8 + (8 + (64 - rev * 8 - 8)) = 64 by omega]
      have hsh : (UInt64.ofNat (rev * 8)).toNat % 64 = rev * 8 := by
        change ((rev * 8) % 2 ^ 64) % 64 = rev * 8
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [evalLimbs, hdiv0, hmod, List.getD, List.getElem?_cons_zero, Option.getD_some,
        UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow, ← hpow256]
      rw [h64, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 256)),
        Nat.mul_assoc, Nat.mul_add_mod]
    · have hge : 8 ≤ rev := Nat.le_of_not_lt h8
      have hsub : rev = 8 + (rev - 8) := by omega
      have hdivS : rev / 8 = (rev - 8) / 8 + 1 := by omega
      have hmodS : rev % 8 = (rev - 8) % 8 := by omega
      have h256_8 : 256 ^ 8 = 2 ^ 64 := by decide
      have hxLt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      have hev : (x.toNat + 2 ^ 64 * evalLimbs rest) / 256 ^ rev =
          evalLimbs rest / 256 ^ (rev - 8) := by
        conv => lhs; rw [hsub, Nat.pow_add, h256_8, ← Nat.div_div_eq_div_mul,
          Nat.add_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hxLt,
          Nat.add_zero]
      simp only [evalLimbs, hev, hdivS, hmodS, List.getD, List.getElem?_cons_succ]
      exact evalLimbs_byte_at rest (rev - 8)

private theorem limbsToBeBytes_eq_i2osp (outLen : Nat) (xs : List UInt64) :
    limbsToBeBytes outLen xs = i2osp outLen (evalLimbs xs) := by
  dsimp only [limbsToBeBytes, i2osp]
  apply List.map_congr_left
  intro i _
  rw [evalLimbs_byte_at xs (outLen - 1 - i)]

private theorem os2ip_append (xs ys : List UInt8) :
    os2ip (xs ++ ys) = os2ip xs * 256 ^ ys.length + os2ip ys := by
  have hgen : ∀ (ys : List UInt8) (acc : Nat),
      ys.foldl (fun a b => a * 256 + b.toNat) acc =
        acc * 256 ^ ys.length + ys.foldl (fun a b => a * 256 + b.toNat) 0 := by
    intro ys; induction ys with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
      rw [ih (acc * 256 + y.toNat), ih y.toNat, Nat.add_mul, Nat.pow_succ', Nat.mul_assoc,
        Nat.add_assoc]
  dsimp only [os2ip]; rw [List.foldl_append]; exact hgen ys _

private theorem os2ip_lt_pow256 : ∀ (bs : List UInt8), os2ip bs < 256 ^ bs.length
  | [] => by simp [os2ip]
  | b :: rest => by
    have h1 := os2ip_append [b] rest
    simp only [List.singleton_append] at h1
    rw [h1, List.length_cons, Nat.pow_succ']
    have hb : os2ip [b] = b.toNat := by simp [os2ip]
    have hblt : b.toNat < 256 := b.toNat_lt
    have hr := os2ip_lt_pow256 rest
    have hmul : (b.toNat + 1) * 256 ^ rest.length ≤ 256 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ hblt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [hb]; omega

private theorem os2ip_byte_at (bs : List UInt8) (rev : Nat) :
    (os2ip bs / 256 ^ rev) % 256 =
      if rev < bs.length then (bs.getD (bs.length - 1 - rev) 0).toNat else 0 := by
  by_cases hlt : rev < bs.length
  · rw [ite_eq_left hlt]
    let pre := bs.take (bs.length - 1 - rev)
    let b := bs[bs.length - 1 - rev]'(by omega)
    let suf := bs.drop (bs.length - rev)
    have hsp : bs = pre ++ (b :: suf) := by
      dsimp only [pre, b, suf]
      have heq : bs.length - rev = bs.length - 1 - rev + 1 := by omega
      rw [heq, ← List.drop_eq_getElem_cons (by omega : bs.length - 1 - rev < bs.length),
        List.take_append_drop]
    have hsufL : suf.length = rev := by simp [suf]; omega
    have h1 := os2ip_append pre (b :: suf)
    have h2 := os2ip_append [b] suf
    simp only [List.singleton_append, os2ip, List.foldl_cons, List.foldl_nil, Nat.zero_mul,
      Nat.zero_add] at h2
    have hos : os2ip bs = (os2ip pre * 256 + b.toNat) * 256 ^ rev + os2ip suf := by
      rw [hsp, h1, List.length_cons, hsufL, Nat.pow_succ', ← Nat.mul_assoc]
      have h2' : os2ip (b :: suf) = b.toNat * 256 ^ rev + os2ip suf := by
        simpa [os2ip, hsufL] using h2
      rw [h2', Nat.add_mul, Nat.add_assoc]
    have hsufLt : os2ip suf < 256 ^ rev := hsufL ▸ os2ip_lt_pow256 suf
    rw [hos, Nat.mul_comm _ (256 ^ rev), Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 256)),
      Nat.div_eq_of_lt hsufLt, Nat.add_zero, Nat.mul_comm _ 256, Nat.mul_add_mod,
      Nat.mod_eq_of_lt b.toNat_lt]
    simp [b, List.getD, show bs.length - 1 - rev < bs.length by omega]
  · rw [ite_eq_right hlt]
    have hpow : 256 ^ bs.length ≤ 256 ^ rev :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (os2ip_lt_pow256 bs) hpow)]

private theorem nat_eq_of_base256 : ∀ (n a b : Nat), a < 256 ^ n → b < 256 ^ n →
    (∀ i < n, (a / 256 ^ i) % 256 = (b / 256 ^ i) % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, hdig => by
    have h0 := hdig 0 (Nat.zero_lt_succ _)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : a / 256 = b / 256 := by
      apply nat_eq_of_base256 n (a / 256) (b / 256)
      · rw [Nat.pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
      · rw [Nat.pow_succ'] at hb; exact Nat.div_lt_of_lt_mul hb
      · intro i hi
        have := hdig (i + 1) (Nat.succ_lt_succ hi)
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have da := Nat.div_add_mod a 256
    have db := Nat.div_add_mod b 256
    omega

private theorem foldl_u64_byte_at (bs : List UInt8) (j : Nat) :
    ∀ (m : Nat) (_hm : m ≤ 8) (bo : Nat) (_hbo : bo < 8),
      (((List.range m).foldl (fun acc byteOff =>
        let rev := j * 8 + byteOff
        if rev < bs.length then
          let b := bs.getD (bs.length - 1 - rev) 0
          acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
        else acc) 0) >>> UInt64.ofNat (bo * 8)).toNat % 256 =
      if bo < m ∧ j * 8 + bo < bs.length then
        (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toNat
      else 0 := by
  intro m hm bo hbo
  have hsh : (UInt64.ofNat (bo * 8)).toNat % 64 = bo * 8 := by
    change ((bo * 8) % 2 ^ 64) % 64 = bo * 8
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbit : ∀ (k : Nat) (hk : k < 8),
      (((List.range m).foldl (fun acc byteOff =>
        let rev := j * 8 + byteOff
        if rev < bs.length then
          let b := bs.getD (bs.length - 1 - rev) 0
          acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
        else acc) 0).toBitVec.getLsbD (bo * 8 + k)) =
      (decide (bo < m ∧ j * 8 + bo < bs.length) &&
       (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toBitVec.getLsbD k) := by
    induction m with
    | zero => intro k _; simp
    | succ o ih =>
      intro k hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hlt : j * 8 + o < bs.length
      · rw [ite_eq_left hlt]
        have hsho : (UInt64.ofNat (o * 8)).toNat % 64 = o * 8 := by
          change ((o * 8) % 2 ^ 64) % 64 = o * 8
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        change (((List.range o).foldl _ (0 : UInt64)).toBitVec |||
            (BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat <<<
              ((UInt64.ofNat (o * 8)).toNat % 64))).getLsbD (bo * 8 + k) = _
        rw [hsho, BitVec.getLsbD_or, ih (by omega) k hk, BitVec.getLsbD_shiftLeft]
        by_cases heq : bo = o
        · subst heq
          have h1 : bo * 8 ≤ bo * 8 + k := by omega
          have h2 : bo * 8 + k - bo * 8 = k := by omega
          have hu8 : (BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toNat).getLsbD k =
              (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toBitVec.getLsbD k := by
            rw [BitVec.getLsbD_ofNat, BitVec.getLsbD]
            simp only [show k < 64 by omega, decide_true, Bool.true_and, UInt8.toNat_toBitVec]
          have hnlt : ¬ (bo * 8 + k < bo * 8) := by omega
          have hlt64 : bo * 8 + k < 64 := by omega
          simp only [h2, hnlt, hlt64, hu8, hlt, Nat.lt_irrefl, Nat.lt_succ_self, decide_true,
            decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or,
            and_self, false_and]
        · have htf : (decide (o * 8 ≤ bo * 8 + k) &&
              (BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat).getLsbD
                (bo * 8 + k - o * 8)) = false := by
            by_cases hle : o * 8 ≤ bo * 8 + k
            · simp only [hle, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
              have hge8 : 8 ≤ bo * 8 + k - o * 8 := by omega
              have hlt2 : (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat <
                  2 ^ (bo * 8 + k - o * 8) :=
                Nat.lt_of_lt_of_le (bs.getD _ 0).toNat_lt (Nat.pow_le_pow_right (by decide) hge8)
              have htb : (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat.testBit
                  (bo * 8 + k - o * 8) = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt2]; rfl
              rw [htb]; simp
            · simp [hle]
          have hltEq : (bo < o + 1) ↔ (bo < o) := by omega
          have hlt64 : bo * 8 + k < 64 := by omega
          have hdec : (!decide (bo * 8 + k < o * 8)) = decide (o * 8 ≤ bo * 8 + k) := by
            by_cases h : o * 8 ≤ bo * 8 + k <;>
              simp [h, show bo * 8 + k < o * 8 ↔ ¬ (o * 8 ≤ bo * 8 + k) by omega]
          simp only [hlt64, decide_true, Bool.true_and, hdec, htf, Bool.or_false, hltEq]
      · rw [ite_eq_right hlt, ih (by omega) k hk]
        by_cases heq : bo = o
        · subst heq; simp [hlt]
        · have hltEq : (bo < o + 1) ↔ (bo < o) := by omega
          simp [hltEq]
  let lhsU := ((List.range m).foldl (fun acc byteOff =>
    let rev := j * 8 + byteOff
    if rev < bs.length then
      let b := bs.getD (bs.length - 1 - rev) 0
      acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
    else acc) 0) >>> UInt64.ofNat (bo * 8)
  have hbvEq : BitVec.setWidth 8 lhsU.toBitVec =
      if bo < m ∧ j * 8 + bo < bs.length then
        (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toBitVec
      else 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth]
    have hshLsb : lhsU.toBitVec.getLsbD k =
        ((List.range m).foldl (fun acc byteOff =>
          let rev := j * 8 + byteOff
          if rev < bs.length then
            let b := bs.getD (bs.length - 1 - rev) 0
            acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
          else acc) 0).toBitVec.getLsbD (bo * 8 + k) := by
      dsimp only [lhsU]
      change (((List.range m).foldl _ (0 : UInt64)).toBitVec >>>
        ((UInt64.ofNat (bo * 8)).toNat % 64)).getLsbD k = _
      rw [hsh, BitVec.getLsbD_ushiftRight, Nat.add_comm]
    rw [hshLsb, hbit k hk]
    simp only [hk, decide_true, Bool.true_and]
    by_cases hcond : bo < m ∧ j * 8 + bo < bs.length
    · simp [hcond]
    · simp [hcond]
  have hnat := congrArg BitVec.toNat hbvEq
  rw [BitVec.toNat_setWidth, show 2 ^ 8 = 256 from rfl] at hnat
  change lhsU.toBitVec.toNat % 256 = _
  rw [hnat]
  by_cases hcond : bo < m ∧ j * 8 + bo < bs.length
  · rw [ite_eq_left hcond, ite_eq_left hcond]; rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]; rfl

private theorem evalLimbs_beBytesToLimbs (k : Nat) (bs : List UInt8) (hle : bs.length ≤ 8 * k) :
    evalLimbs (beBytesToLimbs k bs) = os2ip bs := by
  have hlen : (beBytesToLimbs k bs).length = k := by simp [beBytesToLimbs]
  have hpowEq : 256 ^ (8 * k) = 2 ^ (64 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.mul_assoc]
  apply nat_eq_of_base256 (8 * k)
  · rw [hpowEq]
    have hlt := evalLimbs_lt_pow64 (beBytesToLimbs k bs)
    rwa [hlen] at hlt
  · exact Nat.lt_of_lt_of_le (os2ip_lt_pow256 bs) (Nat.pow_le_pow_right (by decide) hle)
  · intro rev hrev
    rw [evalLimbs_byte_at, os2ip_byte_at]
    have hj : rev / 8 < k := by omega
    have hget : (beBytesToLimbs k bs).getD (rev / 8) 0 =
        (List.range 8).foldl (fun acc byteOff =>
          let r := (rev / 8) * 8 + byteOff
          if r < bs.length then
            let b := bs.getD (bs.length - 1 - r) 0
            acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
          else acc) 0 := by
      simp [beBytesToLimbs, List.getD, hj]
    rw [hget, foldl_u64_byte_at bs (rev / 8) 8 (Nat.le_refl _) (rev % 8) (Nat.mod_lt _ (by decide))]
    have hrec : rev / 8 * 8 + rev % 8 = rev := by omega
    have hlt8 : rev % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [hrec]; simp [hlt8]

private theorem rsaPubKeyValid_of_structValid (nLimbs : List (BitVec 64)) (e : BitVec 64)
    (nBits nLimbsCnt : BitVec 32)
    (hv : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true) :
    rsaPubKeyValid (rsaPubKeyOfStruct nLimbs e nBits) = true := by
  unfold rsaPubKeyStructValid at hv
  dsimp only at hv
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  have hmaxL : rsaMaxLimbs = 64 := rfl
  by_cases h1 : (decide (nBits.toNat < rsaMinBits) || decide (nBits.toNat > rsaMaxBits)) = true
  · rw [ite_eq_left h1] at hv; cases hv
  rw [ite_eq_right h1] at hv
  have hnbLo : 2048 ≤ nBits.toNat := by simp [hminB] at h1; omega
  have hnbHi : nBits.toNat ≤ 4096 := by simp [hmaxB] at h1; omega
  let expLimbs := (nBits.toNat + 63) / 64
  have hexpPos : 32 ≤ expLimbs ∧ expLimbs ≤ 64 := by dsimp only [expLimbs]; omega
  by_cases h2 : (nLimbsCnt.toNat != expLimbs) = true
  · rw [ite_eq_left h2] at hv; cases hv
  rw [ite_eq_right h2] at hv
  by_cases h3 : (nLimbs.length != rsaMaxLimbs) = true
  · rw [ite_eq_left h3] at hv; cases hv
  rw [ite_eq_right h3] at hv
  have hnLen : nLimbs.length = 64 := by simp [hmaxL] at h3; exact h3
  by_cases h4 : ((nLimbs.getD 0 0#64 &&& 1#64) == 0#64) = true
  · rw [ite_eq_left h4] at hv; cases hv
  rw [ite_eq_right h4] at hv
  by_cases h5 : (decide (e.toNat < 3) || ((e &&& 1#64) == 0#64) ||
      decide (e.toNat > rsaMaxPublicExp)) = true
  · rw [ite_eq_left h5] at hv; cases hv
  rw [ite_eq_right h5] at hv
  let topBit := (nBits.toNat - 1) % 64
  let topLimb := nLimbs.getD (expLimbs - 1) 0#64
  by_cases h6 : (((topLimb >>> topBit) &&& 1#64) == 0#64) = true
  · rw [ite_eq_left h6] at hv; cases hv
  rw [ite_eq_right h6] at hv
  by_cases h7 : (decide (topBit < 63) && ((topLimb >>> (topBit + 1)) != 0#64)) = true
  · rw [ite_eq_left h7] at hv; cases hv
  -- Extract numeric bounds on n, e, nBits:
  let nTake := bvLimbsToU64 (nLimbs.take expLimbs)
  have hnTakeL : nTake.length = expLimbs := by
    rw [bvLimbsToU64_length, List.length_take_of_le (by omega)]
  have hodd0 : (nTake.getD 0 0).toNat % 2 = 1 := by
    have h0 : nTake.getD 0 0 = UInt64.ofBitVec (nLimbs.getD 0 0#64) := by
      simp [nTake, bvLimbsToU64, List.getD, show 0 < expLimbs by omega,
        show 0 < nLimbs.length by omega]
    rw [h0]
    have hne : (nLimbs.getD 0 0#64 &&& 1#64) ≠ 0#64 := by simpa using h4
    have hmod : (nLimbs.getD 0 0#64 &&& 1#64).toNat = (nLimbs.getD 0 0#64).toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    have hnz : (nLimbs.getD 0 0#64).toNat % 2 ≠ 0 := fun hz =>
      hne (BitVec.eq_of_toNat_eq (by rw [hmod, hz]; rfl))
    change (nLimbs.getD 0 0#64).toNat % 2 = 1; omega
  have hoddN : evalLimbs nTake % 2 = 1 := by
    cases hnEq : nTake with
    | nil => rw [hnEq] at hnTakeL; simp at hnTakeL; omega
    | cons x rest =>
      rw [hnEq] at hodd0; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hodd0
      simp only [evalLimbs, show (2 ^ 64 : Nat) = 2 * 2 ^ 63 by decide,
        Nat.mul_assoc, Nat.add_mul_mod_self_left, hodd0]
  have htopGe : 2 ^ topBit ≤ topLimb.toNat := by
    have hne : ((topLimb >>> topBit) &&& 1#64) ≠ 0#64 := by simpa using h6
    have hmod : ((topLimb >>> topBit) &&& 1#64).toNat = (topLimb.toNat / 2 ^ topBit) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    have hpos : 0 < topLimb.toNat / 2 ^ topBit := by
      have hnz : (topLimb.toNat / 2 ^ topBit) % 2 ≠ 0 := fun hz =>
        hne (BitVec.eq_of_toNat_eq (by rw [hmod, hz]; rfl))
      exact Nat.pos_of_ne_zero fun h0 => hnz (by rw [h0])
    have hdm := Nat.div_add_mod topLimb.toNat (2 ^ topBit)
    have hmul : 2 ^ topBit * 1 ≤ 2 ^ topBit * (topLimb.toNat / 2 ^ topBit) :=
      Nat.mul_le_mul_left _ hpos
    rw [Nat.mul_one] at hmul; omega
  have htopLt : topLimb.toNat < 2 ^ (topBit + 1) := by
    by_cases hlt63 : topBit < 63
    · have hsh0 : topLimb >>> (topBit + 1) = 0#64 := by
        simp [hlt63] at h7; exact h7
      have hdiv0 : topLimb.toNat / 2 ^ (topBit + 1) = 0 := by
        have := congrArg BitVec.toNat hsh0
        rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      have := Nat.div_add_mod topLimb.toNat (2 ^ (topBit + 1))
      have hm := Nat.mod_lt topLimb.toNat (Nat.pow_pos (n := topBit + 1) (by decide : 0 < 2))
      rw [hdiv0, Nat.mul_zero, Nat.zero_add] at this; omega
    · have h63 : topBit = 63 := by dsimp only [topBit]; omega
      rw [h63]; exact topLimb.isLt
  have hnSplit : nTake = nTake.take (expLimbs - 1) ++ [UInt64.ofBitVec topLimb] := by
    have hlast : nTake[expLimbs - 1]'(by omega) = UInt64.ofBitVec topLimb := by
      simp [nTake, bvLimbsToU64, topLimb, show expLimbs - 1 < nLimbs.length by omega]
    have h1 := List.take_succ_eq_append_getElem (l := nTake) (i := expLimbs - 1) (by omega)
    have htakeAll : nTake.take (expLimbs - 1 + 1) = nTake := by
      rw [show expLimbs - 1 + 1 = nTake.length by omega, List.take_length]
    rw [htakeAll, hlast] at h1
    exact h1
  have hpowBit : 64 * (expLimbs - 1) + topBit = nBits.toNat - 1 := by
    dsimp only [expLimbs, topBit]; omega
  have hlowLt : evalLimbs (nTake.take (expLimbs - 1)) < 2 ^ (64 * (expLimbs - 1)) := by
    have h := evalLimbs_lt_pow64 (nTake.take (expLimbs - 1))
    rwa [List.length_take_of_le (by omega)] at h
  have hevEq : evalLimbs nTake =
      evalLimbs (nTake.take (expLimbs - 1)) + 2 ^ (64 * (expLimbs - 1)) * topLimb.toNat := by
    conv => lhs; rw [hnSplit]
    rw [evalLimbs_append, List.length_take_of_le (by omega)]
    simp [evalLimbs]
  have hnGe : 2 ^ (nBits.toNat - 1) ≤ evalLimbs nTake := by
    rw [hevEq, ← hpowBit, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ (64 * (expLimbs - 1))) htopGe
    omega
  have hnLt : evalLimbs nTake < 2 ^ nBits.toNat := by
    rw [hevEq, show nBits.toNat = 64 * (expLimbs - 1) + (topBit + 1) by omega, Nat.pow_add]
    have hmul : 2 ^ (64 * (expLimbs - 1)) * (topLimb.toNat + 1) ≤
        2 ^ (64 * (expLimbs - 1)) * 2 ^ (topBit + 1) := Nat.mul_le_mul_left _ htopLt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have heGe : 3 ≤ e.toNat := by simp at h5; omega
  have heLe : e.toNat ≤ rsaMaxPublicExp := by simp at h5; omega
  have heOdd : e.toNat % 2 = 1 := by
    have hne : (e &&& 1#64) ≠ 0#64 := by simp at h5; exact h5.1.2
    have hmod : (e &&& 1#64).toNat = e.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    have hnz : e.toNat % 2 ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by rw [hmod, hz]; rfl))
    omega
  unfold rsaPubKeyValid rsaPubKeyOfStruct
  have hnbLo' : rsaMinBits ≤ nBits.toNat := hnbLo
  have hnbHi' : nBits.toNat ≤ rsaMaxBits := hnbHi
  dsimp only [nTake, expLimbs] at hnGe hnLt hoddN
  simp only [hnbLo', hnbHi', hnGe, hnLt, hoddN, heGe, heLe, heOdd, decide_true, Bool.and_self]

private theorem verify_raw_mont_bridge (nLimbs : List (BitVec 64)) (e : BitVec 64)
    (nBits : BitVec 32) (sigBs : List UInt8)
    (hpubValid : rsaPubKeyValid (rsaPubKeyOfStruct nLimbs e nBits) = true)
    (hnL : nLimbs.length = rsaMaxLimbs)
    (hsigEqMb : sigBs.length = (nBits.toNat + 7) / 8)
    (hsLt : os2ip sigBs < evalLimbs (bvLimbsToU64 (nLimbs.take ((nBits.toNat + 63) / 64)))) :
    let kNat := (nBits.toNat + 63) / 64
    let modBytes := (nBits.toNat + 7) / 8
    let nTakeU := bvLimbsToU64 (nLimbs.take kNat)
    let sigLimbsU := beBytesToLimbs kNat sigBs
    ∃ outLimbsU,
      montModExp sigLimbsU nTakeU (UInt64.ofBitVec e) = some outLimbsU ∧
      outLimbsU.length = kNat ∧
      rsaVerifyRaw (rsaPubKeyOfStruct nLimbs e nBits) sigBs =
        some (limbsToBeBytes modBytes outLimbsU) := by
  let kNat := (nBits.toNat + 63) / 64
  let modBytes := (nBits.toNat + 7) / 8
  let nTakeU := bvLimbsToU64 (nLimbs.take kNat)
  let sigLimbsU := beBytesToLimbs kNat sigBs
  have hmaxL : rsaMaxLimbs = 64 := rfl
  have hmaxE : rsaMaxPublicExp = 0xffffffff := rfl
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  have hpv := hpubValid
  unfold rsaPubKeyValid rsaPubKeyOfStruct at hpv
  simp only [Bool.and_eq_true, decide_eq_true_eq, hmaxE, hminB, hmaxB] at hpv
  have hnbLo : 2048 ≤ nBits.toNat := hpv.1.1.1.1.1.1.1
  have hnbHi : nBits.toNat ≤ 4096 := hpv.1.1.1.1.1.1.2
  have hkRange : 32 ≤ kNat ∧ kNat ≤ 64 := by dsimp only [kNat]; omega
  have hnTakeL : nTakeU.length = kNat := by
    rw [bvLimbsToU64_length, List.length_take_of_le (by omega)]
  have h2pow : 1 < 2 ^ (nBits.toNat - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (nBits.toNat - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hnGt1 : 1 < evalLimbs nTakeU := by
    have hge2 : 2 ^ (nBits.toNat - 1) ≤ evalLimbs nTakeU := hpv.1.1.1.1.1.2
    omega
  have hoddN : evalLimbs nTakeU % 2 = 1 := hpv.1.1.1.2
  have hodd0 : (nTakeU.getD 0 0).toNat % 2 = 1 := by
    cases hnEq : nTakeU with
    | nil => rw [hnEq] at hnTakeL; simp at hnTakeL; omega
    | cons x rest =>
      rw [hnEq] at hoddN
      simp only [evalLimbs, show (2 ^ 64 : Nat) = 2 * 2 ^ 63 by decide,
        Nat.mul_assoc, Nat.add_mul_mod_self_left] at hoddN
      simpa using hoddN
  have hsLt' : os2ip sigBs < evalLimbs nTakeU := hsLt
  have hevSig : evalLimbs sigLimbsU = os2ip sigBs :=
    evalLimbs_beBytesToLimbs kNat sigBs (by rw [hsigEqMb]; dsimp only [kNat]; omega)
  obtain ⟨outLimbsU, hmontEq, houtLenU, houtVal⟩ :=
    montModExp_eq_pow_mod sigLimbsU nTakeU (UInt64.ofBitVec e)
      (by omega) (by rw [hnTakeL]; simp [sigLimbsU, beBytesToLimbs])
      hnGt1 hodd0 hpv.1.1.2 hpv.1.2 hpv.2 (by rw [hevSig]; exact hsLt')
  refine ⟨outLimbsU, hmontEq, houtLenU.trans hnTakeL, ?_⟩
  have hEmEq : limbsToBeBytes modBytes outLimbsU =
      i2osp modBytes (rsaModExp (os2ip sigBs) e.toNat (evalLimbs nTakeU)) := by
    rw [limbsToBeBytes_eq_i2osp, houtVal, hevSig,
      rsaModExp_eq_pow_mod (os2ip sigBs) e.toNat (evalLimbs nTakeU) hnGt1]
    rfl
  unfold rsaVerifyRaw
  rw [hpubValid]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold rsaPubKeyOfStruct; dsimp only
  have hlenEq : (sigBs.length != (nBits.toNat + 7) / 8) = false := by
    rw [hsigEqMb]; exact bne_self_eq_false _
  rw [hlenEq]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (if os2ip sigBs ≥ evalLimbs nTakeU then none
    else some (i2osp modBytes (rsaModExp (os2ip sigBs) e.toNat (evalLimbs nTakeU)))) = _
  rw [ite_eq_right (by omega : ¬ (os2ip sigBs ≥ evalLimbs nTakeU)), hEmEq]

/-- FrameCalc V2.9 WP proof for `bssl_rsa_verify_raw`. -/
public theorem bssl_rsa_verify_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hChk : Γ.Has "bssl_rsa_check_public_key" bsslRsaCheckPublicKeySpec)
    (hB2L : Γ.Has "bssl_rsa_bytes_to_limbs" (bsslRsaBytesToLimbsSpec ro))
    (hGe : Γ.Has "bssl_rsa_limbs_ge" bsslRsaLimbsGeSpec)
    (hExp : Γ.Has "bssl_rsa_mod_exp_pub" bsslRsaModExpPubSpec)
    (hL2B : Γ.Has "bssl_rsa_limbs_to_bytes" bsslRsaLimbsToBytesSpec) :
    ∀ a m Q X, bsslRsaVerifyRawSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_verify_raw_body a m Q X := by
  rintro ⟨pubPtr, outEmPtr, emCap, sigPtr, sigLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_rsa_verify_raw_body
  dsimp only [bsslRsaVerifyRawSpec] at hspec
  by_cases hptr0 : pubPtr = 0#64 ∨ outEmPtr = 0#64 ∨ sigPtr = 0#64
  · rw [ite_eq_left hptr0] at hspec
    by_cases hp0 : pubPtr = 0#64
    · subst hp0; sym => fsteps_nogrp
    · by_cases ho0 : outEmPtr = 0#64
      · subst ho0; sym => fsteps_nogrp
      · have hs0 : sigPtr = 0#64 := by
          rcases hptr0 with h | h | h
          · exact absurd h hp0
          · exact absurd h ho0
          · exact h
        subst hs0; sym => fsteps_nogrp
  · rw [ite_eq_right hptr0] at hspec
    have hpubNe : pubPtr ≠ 0#64 := fun h => hptr0 (Or.inl h)
    have houtNe : outEmPtr ≠ 0#64 := fun h => hptr0 (Or.inr (Or.inl h))
    have hsigNe : sigPtr ≠ 0#64 := fun h => hptr0 (Or.inr (Or.inr h))
    rcases hspec with ⟨nLimbs, e, nBits, nLimbsCnt, sigBs, R,
      hnL, hsigL, hNull, hmOut, hPubR, hsigRead, hBody⟩
    have hmPub : ∃ Rpub, (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ Rpub) m := by
      rcases sep_iff.mp hmOut with ⟨mO, mR, hu, hd, _, hR⟩
      obtain ⟨R', hmP⟩ := hPubR mR hR
      exact ⟨R' ⋆ Eq mO, by
        have h1 : (Eq mO ⋆ (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ R')) m :=
          sep_iff.mpr ⟨mO, mR, hu, hd, rfl, hmP⟩
        fperm h1⟩
    obtain ⟨Rpub, hmPubM⟩ := hmPub
    have hldBits : loadVal (roLoadMem ro.mem m) i32 (pubPtr + 520#64) = some nBits := by
      dsimp only [BsslRsaPubKeyMem] at hmPubM; exact load_cell32_ro (by fperm hmPubM)
    have hldCnt : loadVal (roLoadMem ro.mem m) i32 (pubPtr + 524#64) = some nLimbsCnt := by
      dsimp only [BsslRsaPubKeyMem] at hmPubM; exact load_cell32_ro (by fperm hmPubM)
    have hldE : loadVal (roLoadMem ro.mem m) i64 (pubPtr + 512#64) = some e := by
      dsimp only [BsslRsaPubKeyMem] at hmPubM; exact load_cell64_ro (by fperm hmPubM)
    sym => fsteps_nogrp; tactic =>
      refine rsa_wpRoInd_call_has (hint := .auto) hChk
        (fun r m1 => r.1 = (if rsaPubKeyStructValid nLimbs e nBits nLimbsCnt then 1#32 else 0#32) ∧
          m = m1)
        (by
          dsimp only [bsslRsaCheckPublicKeySpec, vals, Arg.val]
          rw [ite_eq_right hpubNe]
          exact ⟨nLimbs, e, nBits, nLimbsCnt, Rpub, hnL, hmPubM, ⟨rfl, rfl⟩⟩)
        fun ⟨rc, ⟨⟩⟩ m1 ⟨hrc, hm1⟩ => by
          subst hrc; cases hm1
          cases hv : rsaPubKeyStructValid nLimbs e nBits nLimbsCnt with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [hv, Bool.not_false, Bool.true_or, ↓reduceIte] at hBody
            sym => fsteps_nogrp
          | true =>
            simp only [↓reduceIte]
            have hpubValid : rsaPubKeyValid (rsaPubKeyOfStruct nLimbs e nBits) = true :=
              rsaPubKeyValid_of_structValid nLimbs e nBits nLimbsCnt hv
            have hnbRange : 2048 ≤ nBits.toNat ∧ nBits.toNat ≤ 4096 := by
              unfold rsaPubKeyValid rsaPubKeyOfStruct at hpubValid
              have hminB : rsaMinBits = 2048 := rfl
              have hmaxB : rsaMaxBits = 4096 := rfl
              simp only [Bool.and_eq_true, decide_eq_true_eq, hminB, hmaxB] at hpubValid
              exact ⟨hpubValid.1.1.1.1.1.1.1, hpubValid.1.1.1.1.1.1.2⟩
            have hcntEq : nLimbsCnt.toNat = (nBits.toNat + 63) / 64 := by
              unfold rsaPubKeyStructValid at hv; dsimp only at hv
              have h1 : (decide (nBits.toNat < rsaMinBits) ||
                  decide (nBits.toNat > rsaMaxBits)) = false := by
                have hminB : rsaMinBits = 2048 := rfl
                have hmaxB : rsaMaxBits = 4096 := rfl
                simp [hminB, hmaxB]; omega
              rw [h1] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
              by_cases hc : (nLimbsCnt.toNat != (nBits.toNat + 63) / 64) = true
              · rw [ite_eq_left hc] at hv; cases hv
              · simpa using hc
            let modBytes : Nat := (nBits.toNat + 7) / 8
            let kNat : Nat := (nBits.toNat + 63) / 64
            have hmbRange : 256 ≤ modBytes ∧ modBytes ≤ 512 := by dsimp only [modBytes]; omega
            have hkRange : 32 ≤ kNat ∧ kNat ≤ 64 := by dsimp only [kNat]; omega
            have hmodBv : (BitVec.setWidth 64
                ((nBits + (7 : BitVec 32)) >>> ((3 : BitVec 32).toNat % 32))).toNat = modBytes := by
              have h3 : (3 : BitVec 32).toNat % 32 = 3 := rfl
              have hadd : (nBits + (7 : BitVec 32)).toNat = nBits.toNat + 7 := by
                rw [BitVec.toNat_add, show (7 : BitVec 32).toNat = 7 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rw [h3, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hadd,
                Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hkBv : (BitVec.setWidth 64 nLimbsCnt).toNat = kNat := by
              rw [BitVec.toNat_setWidth, hcntEq, Nat.mod_eq_of_lt (by omega)]
            sym => fsteps_nogrp; tactic =>
              refine ⟨nBits, hldBits, ?_⟩
              by_cases hsigNeMb : sigLen.toNat ≠ modBytes
              · by_cases hcapBad : emCap.toNat < modBytes
                · have hcb : emCap.toNat < (nBits.toNat + 7) / 8 := hcapBad
                  simp only [hv, hcb, Bool.not_true, Bool.false_or, decide_true,
                    ↓reduceIte] at hBody
                  have hneBv : sigLen ≠ BitVec.setWidth 64
                      ((nBits + (7 : BitVec 32)) >>> ((3 : BitVec 32).toNat % 32)) :=
                    fun h => hsigNeMb (by rw [h, hmodBv])
                  sym => fsteps_nogrp
                · have hcb : ¬ (emCap.toNat < (nBits.toNat + 7) / 8) := hcapBad
                  simp only [hv, hcb, Bool.not_true, Bool.false_or, decide_false,
                    Bool.false_eq_true, ↓reduceIte] at hBody
                  have hrawNone : rsaVerifyRaw (rsaPubKeyOfStruct nLimbs e nBits) sigBs = none := by
                    unfold rsaVerifyRaw
                    rw [hpubValid]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    unfold rsaPubKeyOfStruct; dsimp only
                    have hne : (sigBs.length != (nBits.toNat + 7) / 8) = true := by
                      rw [hsigL]; exact bne_iff_ne.mpr hsigNeMb
                    simp only [hne, ↓reduceIte]
                  rw [hrawNone] at hBody; dsimp only at hBody
                  have hneBv : sigLen ≠ BitVec.setWidth 64
                      ((nBits + (7 : BitVec 32)) >>> ((3 : BitVec 32).toNat % 32)) :=
                    fun h => hsigNeMb (by rw [h, hmodBv])
                  sym => fsteps_nogrp
              · have hsigEqMb : sigLen.toNat = modBytes := Classical.not_not.mp hsigNeMb
                have hsigEqBv : sigLen = BitVec.setWidth 64
                    ((nBits + (7 : BitVec 32)) >>> ((3 : BitVec 32).toNat % 32)) :=
                  BitVec.eq_of_toNat_eq (by rw [hsigEqMb, hmodBv])
                by_cases hcapBad : emCap.toNat < modBytes
                · have hcb : emCap.toNat < (nBits.toNat + 7) / 8 := hcapBad
                  simp only [hv, hcb, Bool.not_true, Bool.false_or, decide_true,
                    ↓reduceIte] at hBody
                  sym => fsteps_nogrp
                · have hcb : ¬ (emCap.toNat < (nBits.toNat + 7) / 8) := hcapBad
                  simp only [hv, hcb, Bool.not_true, Bool.false_or, decide_false,
                    Bool.false_eq_true, ↓reduceIte] at hBody
                  sym => fsteps_nogrp; tactic =>
                    refine ⟨nLimbsCnt, hldCnt, ?_⟩
                    sym => fsteps_nogrp; tactic =>
                      rename_i lPtr lBs _ hlL hdisjL m2 hm2 _ _
                      have hm2Eq : (Eq (lBs.At lPtr) ⋆ Eq m) m2 := by
                        rw [bytes_eq_eq_At] at hm2; fperm hm2
                      refine wpRoInd_zero_init_loop (by decide) hlL hm2Eq fun m3 hm3 hdisj3fn => ?_
                      have hm3Reg : (region lPtr 512 ⋆ Eq m) m3 :=
                        eq_At_to_region_sep (List.length_replicate ..) hm3
                      have hsp512 : region lPtr 512 =
                          (region lPtr (8 * kNat) ⋆
                            region (lPtr + BitVec.ofNat 64 (8 * kNat)) (512 - 8 * kNat)) := by
                        have h := region_split (a := lPtr) (n1 := 8 * kNat) (n2 := 512 - 8 * kNat)
                          (by omega)
                        rwa [show 8 * kNat + (512 - 8 * kNat) = 512 by omega] at h
                      rw [hsp512] at hm3Reg
                      have hlPtrNe : lPtr ≠ 0#64 := by
                        intro hp0; subst hp0
                        rw [bytes_eq_eq_At] at hm2
                        rcases sep_iff.mp hm2 with ⟨_, mL, _, hd, rfl, hL⟩
                        have hmemL : (0#64 : BitVec 64) ∈ mL := by
                          rw [← hL, mem_At_iff]; exact ⟨0, by omega, by simp⟩
                        rcases hNull with h0m | h0ro
                        · have hi : (0#64 : BitVec 64) ∈ m.inter mL := by
                            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0m, hmemL⟩
                          rw [hd] at hi; exact absurd hi (by simp)
                        · have hi : (0#64 : BitVec 64) ∈ mL.inter ro.mem := by
                            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmemL, h0ro⟩
                          rw [← hL] at hi; rw [hdisjL] at hi; exact absurd hi (by simp)
                      let Rl := region (lPtr + BitVec.ofNat 64 (8 * kNat)) (512 - 8 * kNat) ⋆ Eq m
                      have hsigRead3 : RsaFrameBytesReadable ro m3 Rl sigPtr sigBs := by
                        rcases hsigRead with ⟨R', hm'⟩ | ⟨hdisjM, Rro, hro⟩
                        · left
                          intro mr hmr
                          rcases sep_iff.mp hmr with ⟨mRest, _, hu, hd, _, rfl⟩
                          have h1 : (Eq mRest ⋆ (Eq (sigBs.At sigPtr) ⋆ R')) mr :=
                            sep_iff.mpr ⟨mRest, m, hu, hd, rfl, hm'⟩
                          exact ⟨R' ⋆ Eq mRest, by fperm h1⟩
                        · right
                          have hdisj2 : m2.inter ro.mem = ∅ := by
                            rw [bytes_eq_eq_At] at hm2
                            rcases sep_iff.mp hm2 with ⟨_, _, hu, _, rfl, rfl⟩
                            apply ExtHashMap.ext_getElem?; intro x
                            rw [ExtHashMap.getElem?_empty]
                            cases hx : (m2.inter ro.mem)[x]? with
                            | none => rfl
                            | some _ =>
                              have hxm := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hx]; rfl)
                              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ← hu,
                                ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hxm
                              rcases hxm with ⟨hm_x | hl_x, hro_x⟩
                              · have hi : x ∈ m.inter ro.mem := by
                                  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                                  exact ⟨hm_x, hro_x⟩
                                rw [hdisjM] at hi; exact absurd hi (by simp)
                              · have hi : x ∈ (lBs.At lPtr).inter ro.mem := by
                                  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                                  exact ⟨hl_x, hro_x⟩
                                rw [hdisjL] at hi; exact absurd hi (by simp)
                          exact ⟨hdisj3fn hdisj2, Rro, hro⟩
                      have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) =
                          0#64 := by decide
                      let sigLimbsU := beBytesToLimbs kNat sigBs
                      let sigLimbsBv := u64LimbsToBv sigLimbsU
                      have hsigLimbsL : sigLimbsBv.length = kNat := by
                        simp [sigLimbsBv, sigLimbsU, u64LimbsToBv_length, beBytesToLimbs]
                      sym => fsteps_nogrp; tactic =>
                        refine rsa_wpRoInd_call_has (hint := .auto) hB2L
                          (fun r m4 => r.1 = 1#32 ∧ (array64 lPtr sigLimbsBv ⋆ Rl) m4)
                          (by
                            dsimp only [bsslRsaBytesToLimbsSpec, vals, Arg.val, lift2]
                            rw [h0m, BitVec.add_zero]
                            have hnoBad : ¬ (lPtr = 0#64 ∨ BitVec.setWidth 64 nLimbsCnt = 0#64 ∨
                                (BitVec.setWidth 64 nLimbsCnt).toNat > rsaMaxLimbs ∨
                                sigLen.toNat > 8 * (BitVec.setWidth 64 nLimbsCnt).toNat ∨
                                (sigLen ≠ 0#64 ∧ sigPtr = 0#64)) := by
                              have hmaxL : rsaMaxLimbs = 64 := rfl
                              intro h; rcases h with h | h | h | h | h
                              · exact hlPtrNe h
                              · have := congrArg BitVec.toNat h; rw [hkBv] at this
                                change kNat = 0 at this; omega
                              · rw [hkBv, hmaxL] at h; omega
                              · rw [hkBv, hsigEqMb] at h; dsimp only [modBytes, kNat] at h; omega
                              · exact hsigNe h.2
                            rw [ite_eq_right hnoBad, hkBv]
                            exact ⟨sigBs, Rl, hsigL, by dsimp only [Rl]; fperm hm3Reg, hsigRead3,
                              fun _ h => ⟨rfl, h⟩⟩)
                          fun ⟨rc4, ⟨⟩⟩ m4 ⟨hrc4, hm4⟩ => by
                            subst hrc4
                            let nTakeBv := nLimbs.take kNat
                            let nTakeU := bvLimbsToU64 nTakeBv
                            have hnTakeBvL : nTakeBv.length = kNat :=
                              List.length_take_of_le
                                (by rw [hnL]; have : rsaMaxLimbs = 64 := rfl; omega)
                            have hrSig4 : Limbs64Readable m4 lPtr sigLimbsBv := ⟨Rl, hm4⟩
                            have hrN4 : Limbs64Readable m4 pubPtr nTakeBv := by
                              rcases sep_iff.mp (by dsimp only [Rl] at hm4; fperm hm4 :
                                ((array64 lPtr sigLimbsBv ⋆
                                  region (lPtr + BitVec.ofNat 64 (8 * kNat)) (512 - 8 * kNat)) ⋆
                                  Eq m) m4) with ⟨mL, _, hu, hd, _, rfl⟩
                              have h1 : (Eq mL ⋆
                                  (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt pubPtr ⋆ Rpub)) m4 :=
                                sep_iff.mpr ⟨mL, m, hu, hd, rfl, hmPubM⟩
                              dsimp only [BsslRsaPubKeyMem] at h1
                              have hspN : nLimbs = nTakeBv ++ nLimbs.drop kNat :=
                                (List.take_append_drop kNat nLimbs).symm
                              rw [hspN, array64_append] at h1
                              exact ⟨_, by fperm h1⟩
                            have hgeIff : limbsGe sigLimbsU nTakeU =
                                decide (os2ip sigBs ≥ evalLimbs nTakeU) := by
                              have hev : evalLimbs sigLimbsU = os2ip sigBs :=
                                evalLimbs_beBytesToLimbs kNat sigBs
                                  (by rw [hsigL, hsigEqMb]; dsimp only [modBytes, kNat]; omega)
                              by_cases h : limbsGe sigLimbsU nTakeU = true
                              · have hge := (limbsGe_iff sigLimbsU nTakeU).mp h
                                rw [hev] at hge; simp [h, hge]
                              · have hlt : ¬ (os2ip sigBs ≥ evalLimbs nTakeU) := fun hge =>
                                  h ((limbsGe_iff sigLimbsU nTakeU).mpr (hev.symm ▸ hge))
                                simp [Bool.eq_false_iff.mpr h, hlt]
                            have hrec4 : (Eq m ⋆ region lPtr 512) m4 := by
                              have h1 := array64_to_region sigLimbsBv lPtr Rl m4
                                (by rw [hsigLimbsL]; omega) hm4
                              rw [hsigLimbsL] at h1; rw [hsp512]; dsimp only [Rl] at h1; fperm h1
                            sym => fsteps_nogrp; tactic =>
                              refine rsa_wpRoInd_call_has (hint := .auto) hGe
                                (fun r m5 => r.1 = (if limbsGe sigLimbsU nTakeU then 1#32 else 0#32)
                                  ∧ m4 = m5)
                                (by
                                  dsimp only [bsslRsaLimbsGeSpec, vals, Arg.val, lift2]
                                  rw [h0m, BitVec.add_zero, BitVec.add_zero, hkBv]
                                  refine ⟨sigLimbsBv, nTakeBv, hsigLimbsL, hnTakeBvL,
                                    by have : rsaMaxLimbs = 64 := rfl; omega, hrSig4, hrN4, ?_⟩
                                  rw [bvLimbsToU64_u64LimbsToBv]; exact ⟨rfl, rfl⟩)
                                fun ⟨rc5, ⟨⟩⟩ m5 ⟨hrc5, hm5⟩ => by
                                  subst hrc5; cases hm5
                                  cases hge : limbsGe sigLimbsU nTakeU with
                                  | true =>
                                    simp only [↓reduceIte]
                                    have hsGe : os2ip sigBs ≥ evalLimbs nTakeU := by
                                      rw [hge] at hgeIff; exact of_decide_eq_true hgeIff.symm
                                    have hrawNone :
                                        rsaVerifyRaw (rsaPubKeyOfStruct nLimbs e nBits) sigBs =
                                          none := by
                                      unfold rsaVerifyRaw
                                      rw [hpubValid]
                                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                      unfold rsaPubKeyOfStruct; dsimp only
                                      have hlenEq : (sigBs.length != (nBits.toNat + 7) / 8) =
                                          false := by
                                        rw [hsigL, hsigEqMb]; exact bne_self_eq_false _
                                      rw [hlenEq]; simp only [Bool.false_eq_true, ↓reduceIte]
                                      change (if os2ip sigBs ≥ evalLimbs nTakeU then none else _) =
                                        none
                                      rw [ite_eq_left hsGe]
                                    rw [hrawNone] at hBody
                                    sym => fsteps_nogrp; tactic =>
                                      refine ⟨m, hrec4, ?_⟩
                                      sym => fsteps_nogrp; tactic => exact hBody
                                  | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte]
                                    have hsLt : os2ip sigBs < evalLimbs nTakeU := by
                                      rw [hge] at hgeIff
                                      have hng : ¬ (os2ip sigBs ≥ evalLimbs nTakeU) :=
                                        of_decide_eq_false hgeIff.symm
                                      omega
                                    obtain ⟨outLimbsU, hmontEq, houtLenU, hrawSome⟩ :=
                                      verify_raw_mont_bridge nLimbs e nBits sigBs hpubValid hnL
                                        (by rw [hsigL, hsigEqMb]) hsLt
                                    have hldE4 : loadVal (roLoadMem ro.mem m4) i64
                                        (pubPtr + 512#64) = some e := by
                                      rcases sep_iff.mp (by dsimp only [Rl] at hm4; fperm hm4 :
                                        ((array64 lPtr sigLimbsBv ⋆
                                          region (lPtr + BitVec.ofNat 64 (8 * kNat))
                                            (512 - 8 * kNat)) ⋆ Eq m) m4) with
                                        ⟨mL, _, hu, hd, _, rfl⟩
                                      have h1 : (Eq mL ⋆ (BsslRsaPubKeyMem nLimbs e nBits
                                          nLimbsCnt pubPtr ⋆ Rpub)) m4 :=
                                        sep_iff.mpr ⟨mL, m, hu, hd, rfl, hmPubM⟩
                                      dsimp only [BsslRsaPubKeyMem] at h1
                                      exact load_cell64_ro (by fperm h1)
                                    have hrN_Rl : FrameLimbs64Readable Rl pubPtr nTakeBv := by
                                      intro mr hmr
                                      rcases sep_iff.mp hmr with ⟨mL, _, hu, hd, _, rfl⟩
                                      have h1 : (Eq mL ⋆ (BsslRsaPubKeyMem nLimbs e nBits
                                          nLimbsCnt pubPtr ⋆ Rpub)) mr :=
                                        sep_iff.mpr ⟨mL, m, hu, hd, rfl, hmPubM⟩
                                      dsimp only [BsslRsaPubKeyMem] at h1
                                      have hspN : nLimbs = nTakeBv ++ nLimbs.drop kNat :=
                                        (List.take_append_drop kNat nLimbs).symm
                                      rw [hspN, array64_append] at h1
                                      exact ⟨_, by fperm h1⟩
                                    have hm4Reg : (region lPtr (8 * kNat) ⋆ Rl) m4 := by
                                      have h := array64_to_region sigLimbsBv lPtr Rl m4
                                        (by rw [hsigLimbsL]; omega) hm4
                                      rwa [hsigLimbsL] at h
                                    sym => fsteps_nogrp; tactic =>
                                      refine ⟨e, hldE4, ?_⟩
                                      refine rsa_wpRoInd_call_has (hint := .auto) hExp
                                        (fun r m6 => r.1 = 1#32 ∧
                                          (array64 lPtr (u64LimbsToBv outLimbsU) ⋆ Rl) m6)
                                        (by
                                          dsimp only [bsslRsaModExpPubSpec, vals, Arg.val, lift2]
                                          rw [h0m]; simp only [BitVec.add_zero]
                                          have hnoBad : ¬ (lPtr = 0#64 ∨ lPtr = 0#64 ∨
                                              pubPtr = 0#64 ∨
                                              (BitVec.setWidth 64 nLimbsCnt).toNat < 32 ∨
                                              (BitVec.setWidth 64 nLimbsCnt).toNat >
                                                rsaMaxLimbs) := by
                                            have hmaxL : rsaMaxLimbs = 64 := rfl
                                            intro h; rcases h with h | h | h | h | h
                                            · exact hlPtrNe h
                                            · exact hlPtrNe h
                                            · exact hpubNe h
                                            · rw [hkBv] at h; omega
                                            · rw [hkBv, hmaxL] at h; omega
                                          rw [ite_eq_right hnoBad, hkBv]
                                          refine ⟨sigLimbsBv, nTakeBv, Rl, hsigLimbsL, hnTakeBvL,
                                            hrSig4, hm4Reg, hrN_Rl, ?_⟩
                                          rw [bvLimbsToU64_u64LimbsToBv, hmontEq]
                                          exact fun _ h => ⟨trivial, h⟩)
                                        fun ⟨rc6, ⟨⟩⟩ m6 ⟨hrc6, hm6⟩ => by
                                          subst hrc6
                                          rw [hrawSome] at hBody
                                          -- Split region outEmPtr emCap into modBytes + rest:
                                          have hEmLen : (limbsToBeBytes modBytes outLimbsU).length =
                                              modBytes := by simp [limbsToBeBytes]
                                          have hspCap : region outEmPtr emCap.toNat =
                                              (region outEmPtr modBytes ⋆
                                                region (outEmPtr + BitVec.ofNat 64 modBytes)
                                                  (emCap.toNat - modBytes)) := by
                                            have h := region_split (a := outEmPtr) (n1 := modBytes)
                                              (n2 := emCap.toNat - modBytes)
                                              (by have := emCap.isLt; omega)
                                            rwa [show modBytes + (emCap.toNat - modBytes) =
                                              emCap.toNat by omega] at h
                                          have hm6Split : (region outEmPtr modBytes ⋆
                                              (region (outEmPtr + BitVec.ofNat 64 modBytes)
                                                (emCap.toNat - modBytes) ⋆
                                               array64 lPtr (u64LimbsToBv outLimbsU) ⋆
                                               region (lPtr + BitVec.ofNat 64 (8 * kNat))
                                                 (512 - 8 * kNat) ⋆ R)) m6 := by
                                            rcases sep_iff.mp (by
                                              dsimp only [Rl] at hm6; fperm hm6 :
                                              ((array64 lPtr (u64LimbsToBv outLimbsU) ⋆
                                                region (lPtr + BitVec.ofNat 64 (8 * kNat))
                                                  (512 - 8 * kNat)) ⋆ Eq m) m6) with
                                              ⟨mL, _, hu, hd, hmL, rfl⟩
                                            rw [hspCap] at hmOut
                                            have h1 : ((array64 lPtr (u64LimbsToBv outLimbsU) ⋆
                                                region (lPtr + BitVec.ofNat 64 (8 * kNat))
                                                  (512 - 8 * kNat)) ⋆
                                                ((region outEmPtr modBytes ⋆
                                                  region (outEmPtr + BitVec.ofNat 64 modBytes)
                                                    (emCap.toNat - modBytes)) ⋆ R)) m6 :=
                                              sep_iff.mpr ⟨mL, m, hu, hd, hmL, hmOut⟩
                                            fperm h1
                                          let R7 := region (outEmPtr + BitVec.ofNat 64 modBytes)
                                            (emCap.toNat - modBytes) ⋆
                                            array64 lPtr (u64LimbsToBv outLimbsU) ⋆
                                            region (lPtr + BitVec.ofNat 64 (8 * kNat))
                                              (512 - 8 * kNat) ⋆ R
                                          have houtBvL :
                                              (u64LimbsToBv outLimbsU).length = kNat := by
                                            rw [u64LimbsToBv_length, houtLenU]
                                          sym => fsteps_nogrp; tactic =>
                                            refine rsa_wpRoInd_call_has (hint := .auto) hL2B
                                              (fun _ m7 => (Eq ((limbsToBeBytes modBytes
                                                outLimbsU).At outEmPtr) ⋆ R7) m7)
                                              (by
                                                dsimp only [bsslRsaLimbsToBytesSpec, vals, Arg.val,
                                                  lift2]
                                                rw [h0m, BitVec.add_zero, hmodBv, hkBv]
                                                refine ⟨u64LimbsToBv outLimbsU, R7, houtBvL,
                                                  by have : rsaMaxBytes = 512 := rfl; omega,
                                                  by have : rsaMaxLimbs = 64 := rfl; omega,
                                                  hm6Split, ?_, fun _ h => by
                                                    rw [bvLimbsToU64_u64LimbsToBv] at h; exact h⟩
                                                intro mr hmr
                                                exact ⟨_, by dsimp only [R7] at hmr; fperm hmr⟩)
                                              fun _ m7 hm7 => by
                                                let emBs := limbsToBeBytes modBytes outLimbsU
                                                let Pout : Mem 64 → Prop :=
                                                  Eq (emBs.At outEmPtr) ⋆
                                                  region (outEmPtr + BitVec.ofNat 64 emBs.length)
                                                    (emCap.toNat - emBs.length) ⋆ R
                                                have hm7L : (region lPtr 512 ⋆ Pout) m7 := by
                                                  dsimp only [Pout, emBs]
                                                  rw [hEmLen]
                                                  have h1 := array64_to_region
                                                    (u64LimbsToBv outLimbsU) lPtr
                                                    (Eq (emBs.At outEmPtr) ⋆
                                                     region (outEmPtr + BitVec.ofNat 64 modBytes)
                                                       (emCap.toNat - modBytes) ⋆
                                                     region (lPtr + BitVec.ofNat 64 (8 * kNat))
                                                       (512 - 8 * kNat) ⋆ R) m7
                                                    (by rw [houtBvL]; omega)
                                                    (by dsimp only [R7] at hm7; fperm hm7)
                                                  rw [houtBvL] at h1; rw [hsp512]; fperm h1
                                                rcases sep_iff.mp
                                                  (by fperm hm7L : (Pout ⋆ region lPtr 512) m7)
                                                  with ⟨mOut, mL, huO, hdO, hmO, hL512⟩
                                                have hrec7 : (Eq mOut ⋆ region lPtr 512) m7 :=
                                                  sep_iff.mpr ⟨mOut, mL, huO, hdO, rfl, hL512⟩
                                                sym => fsteps_nogrp; tactic =>
                                                  refine ⟨mOut, hrec7, ?_⟩
                                                  sym => fsteps_nogrp; tactic => exact hmO

#assert_std3 bssl_rsa_verify_raw_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
