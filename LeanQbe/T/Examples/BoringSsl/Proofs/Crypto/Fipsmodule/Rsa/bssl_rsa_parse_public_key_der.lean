/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Logic.Bytes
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_parse_public_key_der`

Proves `bssl_rsa_parse_public_key_der_wp` against `bsslRsaParsePublicKeyDerSpec ro`: parses strict
DER `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }`, computes exact
`n_bits`, `n_limbs`, big-endian `e`, populates `BSSL_RSA_PUBKEY`, validates via
`bssl_rsa_check_public_key`, and scrubs `out_pub` on validation failure, matching
`Ref.RsaPss.parseRsaPublicKeyDer`.
-/

set_option autoImplicit false
-- preflight: allow-maxhb: DER RSAPublicKey TLV parsing and modulus/exponent validation WP proof
set_option maxHeartbeats 800000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem parseDerUintBytes_slice {bs val rest : List UInt8}
    (h : parseDerUintBytes bs = some (val, rest)) :
    val.length + rest.length ≤ bs.length ∧
    val = (bs.drop (bs.length - rest.length - val.length)).take val.length ∧
    rest = bs.drop (bs.length - rest.length) := by
  unfold parseDerUintBytes at h
  cases hd : derGetTlv bs 0x02 with
  | none => rw [hd] at h; cases h
  | some p =>
    rcases p with ⟨raw, rem⟩
    rw [hd] at h
    obtain ⟨_, hSum, hRawEq, hRemEq⟩ := derGetTlv_some_slice hd
    let hdr := bs.length - (raw.length + rem.length)
    cases hraw : raw with
    | nil => rw [hraw] at h; cases h
    | cons b0 tail =>
      cases htail : tail with
      | nil =>
        rw [hraw, htail] at h; dsimp only at h
        by_cases hneg : ((b0 &&& 0x80) != 0) = true
        · rw [ite_eq_left hneg] at h; cases h
        · rw [ite_eq_right hneg] at h
          rcases Option.some.inj h with ⟨rfl, rfl⟩
          rw [hraw, htail] at hSum hRawEq hRemEq
          refine ⟨by omega, ?_, ?_⟩
          · rw [show bs.length - rest.length - [b0].length =
              bs.length - ([b0].length + rest.length) by omega]; exact hRawEq
          · rw [show bs.length - rest.length =
              bs.length - ([b0].length + rest.length) + [b0].length by omega]; exact hRemEq
      | cons b1 restT =>
        rw [hraw, htail] at h; dsimp only at h
        by_cases hneg : ((b0 &&& 0x80) != 0) = true
        · rw [ite_eq_left hneg] at h; cases h
        · rw [ite_eq_right hneg] at h
          by_cases hz0 : (b0 == 0x00) = true
          · rw [ite_eq_left hz0] at h
            by_cases hlow : ((b1 &&& 0x80) == 0) = true
            · rw [ite_eq_left hlow] at h; cases h
            · rw [ite_eq_right hlow] at h
              rcases Option.some.inj h with ⟨rfl, rfl⟩
              rw [hraw, htail] at hSum hRawEq hRemEq
              have hlenR : (b0 :: b1 :: restT).length = (b1 :: restT).length + 1 := rfl
              refine ⟨by omega, ?_, ?_⟩
              · have hoff : bs.length - rest.length - (b1 :: restT).length =
                    bs.length - ((b0 :: b1 :: restT).length + rest.length) + 1 := by omega
                rw [hoff, ← List.drop_drop]
                have h1 := congrArg (List.drop 1) hRawEq
                rw [List.drop_succ_cons, List.drop_zero, List.drop_take] at h1
                simpa [hlenR] using h1
              · rw [show bs.length - rest.length =
                  bs.length - ((b0 :: b1 :: restT).length + rest.length) +
                    (b0 :: b1 :: restT).length by omega]
                exact hRemEq
          · rw [ite_eq_right hz0] at h
            rcases Option.some.inj h with ⟨rfl, rfl⟩
            rw [hraw, htail] at hSum hRawEq hRemEq
            refine ⟨by omega, ?_, ?_⟩
            · rw [show bs.length - rest.length - (b0 :: b1 :: restT).length =
                bs.length - ((b0 :: b1 :: restT).length + rest.length) by omega]; exact hRawEq
            · rw [show bs.length - rest.length =
                bs.length - ((b0 :: b1 :: restT).length + rest.length) +
                  (b0 :: b1 :: restT).length by omega]; exact hRemEq

private theorem u8BitLen_step_ashr :
    ∀ x : BitVec 8, x ≠ 0#8 →
      u8BitLen (UInt8.ofBitVec x) =
        1 + u8BitLen (UInt8.ofBitVec (BitVec.setWidth 8
          (BitVec.sshiftRight (BitVec.setWidth 32 x) 1))) ∧
      (BitVec.setWidth 8 (BitVec.sshiftRight (BitVec.setWidth 32 x) 1)).toNat < x.toNat := by
  decide

private theorem u8BitLen_bounds (b : UInt8) (hb : b ≠ 0) :
    1 ≤ u8BitLen b ∧ u8BitLen b ≤ 8 ∧
    2 ^ (u8BitLen b - 1) ≤ b.toNat ∧ b.toNat < 2 ^ u8BitLen b := by
  have h : ∀ x : BitVec 8, x ≠ 0#8 →
      1 ≤ u8BitLen (UInt8.ofBitVec x) ∧ u8BitLen (UInt8.ofBitVec x) ≤ 8 ∧
      2 ^ (u8BitLen (UInt8.ofBitVec x) - 1) ≤ x.toNat ∧ x.toNat < 2 ^ u8BitLen (UInt8.ofBitVec x) :=
    by decide
  exact h b.toBitVec (fun hx => hb (UInt8.toBitVec_inj.mp hx))

private theorem u8BitLen_zero_eq : u8BitLen (UInt8.ofBitVec 0#8) = 0 := rfl

private theorem os2ip_append_pk (xs ys : List UInt8) :
    os2ip (xs ++ ys) = os2ip xs * 256 ^ ys.length + os2ip ys := by
  have hgen : ∀ (ys : List UInt8) (acc : Nat),
      ys.foldl (fun a b => a * 256 + b.toNat) acc =
        acc * 256 ^ ys.length + ys.foldl (fun a b => a * 256 + b.toNat) 0 := by
    intro ys; induction ys with
    | nil => intro _; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
      rw [ih (acc * 256 + y.toNat), ih y.toNat, Nat.add_mul, Nat.pow_succ', Nat.mul_assoc,
        Nat.add_assoc]
  dsimp only [os2ip]; rw [List.foldl_append]; exact hgen ys _

private theorem os2ip_lt_pow256_pk : ∀ (bs : List UInt8), os2ip bs < 256 ^ bs.length
  | [] => by simp [os2ip]
  | b :: rest => by
    have h1 := os2ip_append_pk [b] rest
    simp only [List.singleton_append] at h1
    rw [h1, List.length_cons, Nat.pow_succ']
    have hb : os2ip [b] = b.toNat := by simp [os2ip]
    have hmul : (b.toNat + 1) * 256 ^ rest.length ≤ 256 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ b.toNat_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := os2ip_lt_pow256_pk rest
    rw [hb]; omega

private theorem os2ip_cons_bit_bounds (top : UInt8) (tail : List UInt8) (htop : top ≠ 0) :
    let nBits := tail.length * 8 + u8BitLen top
    2 ^ (nBits - 1) ≤ os2ip (top :: tail) ∧ os2ip (top :: tail) < 2 ^ nBits := by
  obtain ⟨hbl1, _, hlo, hhi⟩ := u8BitLen_bounds top htop
  have h1 := os2ip_append_pk [top] tail
  simp only [List.singleton_append, show os2ip [top] = top.toNat from by simp [os2ip]] at h1
  have htLt := os2ip_lt_pow256_pk tail
  have h256 : 256 ^ tail.length = 2 ^ (tail.length * 8) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_comm]
  rw [h1, h256]
  have hsub : tail.length * 8 + u8BitLen top - 1 = (u8BitLen top - 1) + tail.length * 8 := by omega
  constructor
  · rw [hsub, Nat.pow_add]
    have hm := Nat.mul_le_mul_right (2 ^ (tail.length * 8)) hlo
    omega
  · rw [Nat.add_comm (tail.length * 8), Nat.pow_add]
    have hm : (top.toNat + 1) * 2 ^ (tail.length * 8) ≤
        2 ^ u8BitLen top * 2 ^ (tail.length * 8) := Nat.mul_le_mul_right _ hhi
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

private theorem evalLimbs_lt_pow64_pk : ∀ (xs : List UInt64), evalLimbs xs < 2 ^ (64 * xs.length)
  | [] => by simp [evalLimbs]
  | x :: xs => by
    have ih := evalLimbs_lt_pow64_pk xs
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    simp only [evalLimbs, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2 ^ 64)]
    have h2 : 2 ^ 64 * (evalLimbs xs + 1) ≤ 2 ^ 64 * 2 ^ (64 * xs.length) :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add, Nat.mul_one] at h2; omega

private theorem evalLimbs_append_pk (xs ys : List UInt64) :
    evalLimbs (xs ++ ys) = evalLimbs xs + 2 ^ (64 * xs.length) * evalLimbs ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x rest ih =>
    simp only [List.cons_append, evalLimbs, List.length_cons]
    rw [ih, Nat.mul_succ, Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ 64) (2 ^ (64 * rest.length)), Nat.add_assoc]

private theorem evalLimbs_byte_at_pk : ∀ (xs : List UInt64) (rev : Nat),
    (evalLimbs xs / 256 ^ rev) % 256 =
      ((xs.getD (rev / 8) 0) >>> UInt64.ofNat ((rev % 8) * 8)).toNat % 256
  | [], _ => by
    simp only [evalLimbs, Nat.zero_div, Nat.zero_mod, List.getD, List.getElem?_nil,
      Option.getD_none, UInt64.toNat_shiftRight, show (0 : UInt64).toNat = 0 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.zero_div, Nat.zero_mod]
  | x :: rest, rev => by
    by_cases h8 : rev < 8
    · have hpow256 : 256 ^ rev = 2 ^ (rev * 8) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_comm]
      have h64 : 2 ^ 64 = 256 ^ rev * (256 * 2 ^ (64 - rev * 8 - 8)) := by
        rw [hpow256, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add,
          show rev * 8 + (8 + (64 - rev * 8 - 8)) = 64 by omega]
      have hsh : (UInt64.ofNat (rev * 8)).toNat % 64 = rev * 8 := by
        change ((rev * 8) % 2 ^ 64) % 64 = rev * 8
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [evalLimbs, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, List.getD,
        List.getElem?_cons_zero, Option.getD_some, UInt64.toNat_shiftRight, hsh,
        Nat.shiftRight_eq_div_pow, ← hpow256]
      rw [h64, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 256)),
        Nat.mul_assoc, Nat.mul_add_mod]
    · have hsub : rev = 8 + (rev - 8) := by omega
      have hdivS : rev / 8 = (rev - 8) / 8 + 1 := by omega
      have hmodS : rev % 8 = (rev - 8) % 8 := by omega
      have h256_8 : 256 ^ 8 = 2 ^ 64 := by decide
      have hxLt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      have hev : (x.toNat + 2 ^ 64 * evalLimbs rest) / 256 ^ rev =
          evalLimbs rest / 256 ^ (rev - 8) := by
        conv => lhs; rw [hsub, Nat.pow_add, h256_8, ← Nat.div_div_eq_div_mul,
          Nat.add_comm, Nat.mul_add_div (by decide : 0 < 2 ^ 64),
          Nat.div_eq_of_lt hxLt, Nat.add_zero]
      simp only [evalLimbs, hev, hdivS, hmodS, List.getD, List.getElem?_cons_succ]
      exact evalLimbs_byte_at_pk rest (rev - 8)

private theorem os2ip_byte_at_pk (bs : List UInt8) (rev : Nat) :
    (os2ip bs / 256 ^ rev) % 256 =
      if rev < bs.length then (bs.getD (bs.length - 1 - rev) 0).toNat else 0 := by
  by_cases hlt : rev < bs.length
  · rw [ite_eq_left hlt]
    let pre := bs.take (bs.length - 1 - rev)
    let b := bs[bs.length - 1 - rev]'(by omega)
    let suf := bs.drop (bs.length - rev)
    have hsp : bs = pre ++ (b :: suf) := by
      dsimp only [pre, b, suf]
      rw [show bs.length - rev = bs.length - 1 - rev + 1 by omega,
        ← List.drop_eq_getElem_cons (by omega : bs.length - 1 - rev < bs.length),
        List.take_append_drop]
    have hsufL : suf.length = rev := by simp [suf]; omega
    have h1 := os2ip_append_pk pre (b :: suf)
    have h2 := os2ip_append_pk [b] suf
    simp only [List.singleton_append, show os2ip [b] = b.toNat from by simp [os2ip], hsufL] at h2
    have hos : os2ip bs = (os2ip pre * 256 + b.toNat) * 256 ^ rev + os2ip suf := by
      rw [hsp, h1, List.length_cons, hsufL, Nat.pow_succ', ← Nat.mul_assoc, h2, Nat.add_mul,
        Nat.add_assoc]
    have hsufLt : os2ip suf < 256 ^ rev := hsufL ▸ os2ip_lt_pow256_pk suf
    rw [hos, Nat.mul_comm _ (256 ^ rev), Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 256)),
      Nat.div_eq_of_lt hsufLt, Nat.add_zero, Nat.mul_comm _ 256, Nat.mul_add_mod,
      Nat.mod_eq_of_lt b.toNat_lt]
    simp [b, List.getD, show bs.length - 1 - rev < bs.length by omega]
  · rw [ite_eq_right hlt]
    have hpow : 256 ^ bs.length ≤ 256 ^ rev :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (os2ip_lt_pow256_pk bs) hpow)]

private theorem nat_eq_of_base256_pk : ∀ (n a b : Nat), a < 256 ^ n → b < 256 ^ n →
    (∀ i < n, (a / 256 ^ i) % 256 = (b / 256 ^ i) % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, hdig => by
    have h0 := hdig 0 (Nat.zero_lt_succ _); simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : a / 256 = b / 256 := by
      apply nat_eq_of_base256_pk n (a / 256) (b / 256)
      · rw [Nat.pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
      · rw [Nat.pow_succ'] at hb; exact Nat.div_lt_of_lt_mul hb
      · intro i hi; have := hdig (i + 1) (Nat.succ_lt_succ hi)
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have := Nat.div_add_mod a 256; have := Nat.div_add_mod b 256; omega

private theorem foldl_u64_byte_at_pk (bs : List UInt8) (j : Nat) :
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
  have hbit : ∀ (k : Nat) (_hk : k < 8),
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
          have hu8 : (BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toNat).getLsbD k =
              (bs.getD (bs.length - 1 - (j * 8 + bo)) 0).toBitVec.getLsbD k := by
            rw [BitVec.getLsbD_ofNat, BitVec.getLsbD]
            simp only [show k < 64 by omega, decide_true, Bool.true_and, UInt8.toNat_toBitVec]
          simp only [show bo * 8 + k - bo * 8 = k by omega, show ¬ (bo * 8 + k < bo * 8) by omega,
            show bo * 8 + k < 64 by omega, hu8, hlt, Nat.lt_irrefl, Nat.lt_succ_self, decide_true,
            decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or,
            and_self, false_and]
        · have htf : (!decide (bo * 8 + k < o * 8) &&
              (BitVec.ofNat 64 (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat).getLsbD
                (bo * 8 + k - o * 8)) = false := by
            by_cases hle : o * 8 ≤ bo * 8 + k
            · simp only [show ¬ (bo * 8 + k < o * 8) by omega, decide_false, Bool.not_false,
                Bool.true_and, BitVec.getLsbD_ofNat]
              have hlt2 : (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat <
                  2 ^ (bo * 8 + k - o * 8) :=
                Nat.lt_of_lt_of_le (bs.getD _ 0).toNat_lt
                  (Nat.pow_le_pow_right (by decide) (by omega))
              have htb : (bs.getD (bs.length - 1 - (j * 8 + o)) 0).toNat.testBit
                  (bo * 8 + k - o * 8) = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt2]; rfl
              rw [htb]; simp
            · simp [show bo * 8 + k < o * 8 by omega]
          have hltEq : (bo < o + 1) ↔ (bo < o) := by omega
          simp only [show bo * 8 + k < 64 by omega, decide_true, Bool.true_and, htf,
            Bool.or_false, hltEq]
      · rw [ite_eq_right hlt, ih (by omega) k hk]
        by_cases heq : bo = o
        · subst heq; simp [hlt]
        · simp [show (bo < o + 1) ↔ (bo < o) by omega]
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
    by_cases hcond : bo < m ∧ j * 8 + bo < bs.length <;> simp [hcond]
  have hnat := congrArg BitVec.toNat hbvEq
  rw [BitVec.toNat_setWidth, show 2 ^ 8 = 256 from rfl] at hnat
  change lhsU.toBitVec.toNat % 256 = _
  rw [hnat]
  by_cases hcond : bo < m ∧ j * 8 + bo < bs.length
  · rw [ite_eq_left hcond, ite_eq_left hcond]; rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]; rfl

private theorem evalLimbs_beBytesToLimbs_pk (k : Nat) (bs : List UInt8) (hle : bs.length ≤ 8 * k) :
    evalLimbs (beBytesToLimbs k bs) = os2ip bs := by
  have hlen : (beBytesToLimbs k bs).length = k := by simp [beBytesToLimbs]
  have hpowEq : 256 ^ (8 * k) = 2 ^ (64 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.mul_assoc]
  apply nat_eq_of_base256_pk (8 * k)
  · rw [hpowEq]; have hlt := evalLimbs_lt_pow64_pk (beBytesToLimbs k bs); rwa [hlen] at hlt
  · exact Nat.lt_of_lt_of_le (os2ip_lt_pow256_pk bs) (Nat.pow_le_pow_right (by decide) hle)
  · intro rev hrev
    rw [evalLimbs_byte_at_pk, os2ip_byte_at_pk]
    have hj : rev / 8 < k := by omega
    have hget : (beBytesToLimbs k bs).getD (rev / 8) 0 =
        (List.range 8).foldl (fun acc byteOff =>
          let r := (rev / 8) * 8 + byteOff
          if r < bs.length then
            let b := bs.getD (bs.length - 1 - r) 0
            acc ||| (UInt64.ofNat b.toNat <<< UInt64.ofNat (byteOff * 8))
          else acc) 0 := by simp [beBytesToLimbs, List.getD, hj]
    rw [hget, foldl_u64_byte_at_pk bs (rev / 8) 8 (Nat.le_refl _) (rev % 8)
      (Nat.mod_lt _ (by decide))]
    have hrec : rev / 8 * 8 + rev % 8 = rev := by omega
    have hlt8 : rev % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [hrec]; simp [hlt8]

private theorem pkder_structValid_iff (top : UInt8) (tail eBytes : List UInt8) (htop : top ≠ 0)
    (hnRange : 2048 ≤ tail.length * 8 + u8BitLen top ∧ tail.length * 8 + u8BitLen top ≤ 4096)
    (heLen : 1 ≤ eBytes.length ∧ eBytes.length ≤ 4) :
    let nBytes := top :: tail
    let nBitsN := tail.length * 8 + u8BitLen top
    let nLimbsN := (nBitsN + 63) / 64
    let nLimbsFull := u64LimbsToBv (beBytesToLimbs nLimbsN nBytes) ++
      List.replicate (64 - nLimbsN) 0#64
    let eNum : BitVec 64 := BitVec.ofNat 64 (os2ip eBytes)
    let nBitsBv : BitVec 32 := BitVec.ofNat 32 nBitsN
    let nLimbsBv : BitVec 32 := BitVec.ofNat 32 nLimbsN
    let pub : RsaPubKey := { n := os2ip nBytes, e := os2ip eBytes, nBits := nBitsN }
    nLimbsFull.length = rsaMaxLimbs ∧
    rsaPubKeyOfStruct nLimbsFull eNum nBitsBv = pub ∧
    rsaPubKeyStructValid nLimbsFull eNum nBitsBv nLimbsBv = rsaPubKeyValid pub := by
  intro nBytes nBitsN nLimbsN nLimbsFull eNum nBitsBv nLimbsBv pub
  have hmaxL : rsaMaxLimbs = 64 := rfl
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  have hmaxE : rsaMaxPublicExp = 0xffffffff := rfl
  have hkRange : 32 ≤ nLimbsN ∧ nLimbsN ≤ 64 := by dsimp only [nLimbsN]; omega
  have hbl := u8BitLen_bounds top htop
  have hnBytesLe : nBytes.length ≤ 8 * nLimbsN := by
    dsimp only [nBytes, nLimbsN, nBitsN]; simp; omega
  have hb2lL : (beBytesToLimbs nLimbsN nBytes).length = nLimbsN := by simp [beBytesToLimbs]
  have hfullL : nLimbsFull.length = 64 := by
    simp [nLimbsFull, u64LimbsToBv_length, hb2lL]; omega
  have heLt32 : os2ip eBytes < 2 ^ 32 := by
    have h1 := os2ip_lt_pow256_pk eBytes
    have h2 : 256 ^ eBytes.length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) heLen.2
    have h3 : 256 ^ 4 = 2 ^ 32 := by decide
    omega
  have heToNat : eNum.toNat = os2ip eBytes := by
    dsimp only [eNum]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnbToNat : nBitsBv.toNat = nBitsN := by
    dsimp only [nBitsBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnlToNat : nLimbsBv.toNat = nLimbsN := by
    dsimp only [nLimbsBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htake : nLimbsFull.take nLimbsN = u64LimbsToBv (beBytesToLimbs nLimbsN nBytes) := by
    dsimp only [nLimbsFull]
    rw [List.take_left' (by rw [u64LimbsToBv_length, hb2lL])]
  have hev : evalLimbs (bvLimbsToU64 (nLimbsFull.take nLimbsN)) = os2ip nBytes := by
    rw [htake, bvLimbsToU64_u64LimbsToBv]
    exact evalLimbs_beBytesToLimbs_pk nLimbsN nBytes hnBytesLe
  have hproj : rsaPubKeyOfStruct nLimbsFull eNum nBitsBv = pub := by
    unfold rsaPubKeyOfStruct; dsimp only; rw [hnbToNat, heToNat]
    change RsaPubKey.mk (evalLimbs (bvLimbsToU64 (nLimbsFull.take nLimbsN)))
      (os2ip eBytes) nBitsN = pub
    rw [hev]
  refine ⟨hfullL, hproj, ?_⟩
  obtain ⟨hnLo, hnHi⟩ := os2ip_cons_bit_bounds top tail htop
  change 2 ^ (nBitsN - 1) ≤ os2ip nBytes at hnLo
  change os2ip nBytes < 2 ^ nBitsN at hnHi
  -- Compute topLimb bounds from hnLo, hnHi:
  let topBit := (nBitsN - 1) % 64
  let nTakeU := beBytesToLimbs nLimbsN nBytes
  have hnTakeL : nTakeU.length = nLimbsN := hb2lL
  let topLimb := nLimbsFull.getD (nLimbsN - 1) 0#64
  have htopLimbEq : topLimb = (nTakeU[nLimbsN - 1]'(by omega)).toBitVec := by
    dsimp only [topLimb, nLimbsFull, nTakeU]
    have hlt : nLimbsN - 1 < (u64LimbsToBv (beBytesToLimbs nLimbsN nBytes)).length := by
      rw [u64LimbsToBv_length, hb2lL]; omega
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_append]; omega), Option.getD_some,
      List.getElem_append_left hlt]
    simp [u64LimbsToBv]
  have hnSplit : nTakeU = nTakeU.take (nLimbsN - 1) ++ [nTakeU[nLimbsN - 1]'(by omega)] := by
    have h1 := List.take_succ_eq_append_getElem (l := nTakeU) (i := nLimbsN - 1) (by omega)
    rwa [show nLimbsN - 1 + 1 = nTakeU.length by omega, List.take_length] at h1
  have hlowLt : evalLimbs (nTakeU.take (nLimbsN - 1)) < 2 ^ (64 * (nLimbsN - 1)) := by
    have h := evalLimbs_lt_pow64_pk (nTakeU.take (nLimbsN - 1))
    rwa [List.length_take_of_le (by omega)] at h
  have hevSplit : os2ip nBytes = evalLimbs (nTakeU.take (nLimbsN - 1)) +
      2 ^ (64 * (nLimbsN - 1)) * topLimb.toNat := by
    rw [← evalLimbs_beBytesToLimbs_pk nLimbsN nBytes hnBytesLe]
    conv => lhs; rw [show beBytesToLimbs nLimbsN nBytes = nTakeU from rfl, hnSplit]
    rw [evalLimbs_append_pk, List.length_take_of_le (by omega), htopLimbEq]
    simp [evalLimbs]
  have hpowBit : 64 * (nLimbsN - 1) + topBit = nBitsN - 1 := by
    dsimp only [nLimbsN, topBit]; omega
  have htopGe : 2 ^ topBit ≤ topLimb.toNat := by
    by_cases hge : 2 ^ topBit ≤ topLimb.toNat
    · exact hge
    · exfalso; have hlt : topLimb.toNat < 2 ^ topBit := Nat.lt_of_not_le hge
      have h1 : 2 ^ (64 * (nLimbsN - 1)) * (topLimb.toNat + 1) ≤
          2 ^ (64 * (nLimbsN - 1)) * 2 ^ topBit := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add, hpowBit] at h1
      omega
  have htopLt : topLimb.toNat < 2 ^ (topBit + 1) := by
    by_cases hlt : topLimb.toNat < 2 ^ (topBit + 1)
    · exact hlt
    · exfalso; have hge : 2 ^ (topBit + 1) ≤ topLimb.toNat := Nat.le_of_not_lt hlt
      have h1 : 2 ^ (64 * (nLimbsN - 1)) * 2 ^ (topBit + 1) ≤
          2 ^ (64 * (nLimbsN - 1)) * topLimb.toNat := Nat.mul_le_mul_left _ hge
      rw [← Nat.pow_add, show 64 * (nLimbsN - 1) + (topBit + 1) = nBitsN by omega] at h1
      omega
  have htopBitSet : (((topLimb >>> topBit) &&& 1#64) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro hz
    have hmod : ((topLimb >>> topBit) &&& 1#64).toNat = (topLimb.toNat / 2 ^ topBit) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.pow_one]
    have hdiv1 : topLimb.toNat / 2 ^ topBit = 1 := by
      have hpos : 0 < 2 ^ topBit := Nat.pow_pos (by decide)
      have hloD : 1 ≤ topLimb.toNat / 2 ^ topBit := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hhiD : topLimb.toNat / 2 ^ topBit < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.pow_succ] at htopLt; omega)
      omega
    have h0 := congrArg BitVec.toNat hz
    rw [hmod, hdiv1] at h0; cases h0
  have htopAbove0 : (decide (topBit < 63) && ((topLimb >>> (topBit + 1)) != 0#64)) = false := by
    by_cases h63 : topBit < 63
    · have hsh0 : topLimb >>> (topBit + 1) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt htopLt]; rfl
      simp [h63, hsh0]
    · simp [h63]
  have hdrop0 : (nLimbsFull.drop nLimbsN).all (· == 0#64) = true := by
    dsimp only [nLimbsFull]
    rw [List.drop_left' (by rw [u64LimbsToBv_length, hb2lL])]
    simp
  have hoddEq : ((nLimbsFull.getD 0 0#64 &&& 1#64) == 0#64) = !decide (os2ip nBytes % 2 = 1) := by
    have hl0 : nLimbsFull.getD 0 0#64 = (nTakeU.getD 0 0).toBitVec := by
      dsimp only [nLimbsFull, nTakeU]
      have hlt : 0 < (u64LimbsToBv (beBytesToLimbs nLimbsN nBytes)).length := by
        rw [u64LimbsToBv_length, hb2lL]; omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_append]; omega), Option.getD_some,
        List.getElem_append_left hlt]
      simp [u64LimbsToBv, List.getD, show 0 < (beBytesToLimbs nLimbsN nBytes).length by omega]
    have hmod2 : os2ip nBytes % 2 = (nLimbsFull.getD 0 0#64).toNat % 2 := by
      rw [← evalLimbs_beBytesToLimbs_pk nLimbsN nBytes hnBytesLe, hl0]
      change evalLimbs nTakeU % 2 = _
      cases hn : nTakeU with
      | nil => have : nTakeU.length = nLimbsN := hb2lL; rw [hn] at this; simp at this; omega
      | cons x rest =>
        simp only [evalLimbs, List.getD, List.getElem?_cons_zero, Option.getD_some,
          show (2 ^ 64 : Nat) = 2 * 2 ^ 63 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
        rfl
    have hand1 : (nLimbsFull.getD 0 0#64 &&& 1#64).toNat = (nLimbsFull.getD 0 0#64).toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    by_cases ho : os2ip nBytes % 2 = 1
    · rw [ho]; simp only [decide_true, Bool.not_true, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [hand1, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
    · simp only [ho, decide_false, Bool.not_false, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; rw [hand1]; change _ = 0; omega
  have heOddEq : ((eNum &&& 1#64) == 0#64) = !decide (os2ip eBytes % 2 = 1) := by
    have hand1 : (eNum &&& 1#64).toNat = os2ip eBytes % 2 := by
      rw [BitVec.toNat_and, heToNat, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
    by_cases ho : os2ip eBytes % 2 = 1
    · rw [ho]; simp only [decide_true, Bool.not_true, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      rw [hand1, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
    · simp only [ho, decide_false, Bool.not_false, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; rw [hand1]; change _ = 0; omega
  unfold rsaPubKeyStructValid rsaPubKeyValid; dsimp only [pub]
  rw [hnbToNat, hnlToNat, heToNat, hfullL, hoddEq, heOddEq]
  have hc1 : (decide (nBitsN < rsaMinBits) || decide (nBitsN > rsaMaxBits)) = false := by
    simp [hminB, hmaxB]; omega
  have hc2 : (decide (os2ip eBytes > rsaMaxPublicExp)) = false := by simp [hmaxE]; omega
  have hnbOk1 : rsaMinBits ≤ nBitsN := by omega
  have hnbOk2 : nBitsN ≤ rsaMaxBits := by omega
  have heOkHi : os2ip eBytes ≤ rsaMaxPublicExp := by omega
  rw [hc1, hc2, htopBitSet, htopAbove0, hdrop0]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false,
    show decide (rsaMinBits ≤ nBitsN) = true from decide_eq_true hnbOk1,
    show decide (nBitsN ≤ rsaMaxBits) = true from decide_eq_true hnbOk2,
    show decide (2 ^ (nBitsN - 1) ≤ os2ip nBytes) = true from decide_eq_true hnLo,
    show decide (os2ip nBytes < 2 ^ nBitsN) = true from decide_eq_true hnHi,
    show decide (os2ip eBytes ≤ rsaMaxPublicExp) = true from decide_eq_true heOkHi,
    Bool.true_and, Bool.and_true]
  by_cases hnOdd : os2ip nBytes % 2 = 1 <;>
    by_cases he3 : 3 ≤ os2ip eBytes <;>
    by_cases heOdd : os2ip eBytes % 2 = 1 <;>
    simp [hnOdd, he3, heOdd, hmaxL, nLimbsN, show os2ip eBytes < 3 ↔ ¬ (3 ≤ os2ip eBytes) by omega]

private theorem replicate_add_u8 (a b : Nat) (x : UInt8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem zero_bytes_to_array64 : ∀ (n : Nat) (p : BitVec 64),
    8 * n ≤ 2 ^ 64 →
      Eq ((List.replicate (8 * n) (0 : UInt8)).At p) = array64 p (List.replicate n 0#64)
  | 0, p, _ => by
    funext m; rw [Nat.mul_zero, List.replicate_zero, List.replicate_zero]; dsimp only [array64]
    rw [← region_zero (a := p)]
    exact propext ⟨fun h => ⟨[], rfl, h.symm⟩, fun ⟨bs, h0, hm⟩ =>
      hm.symm ▸ congrArg (·.At p) (List.eq_nil_of_length_eq_zero h0).symm⟩
  | n + 1, p, hfit => by
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, replicate_add_u8,
      Mem.At_append_sep _ _ p (by simp; omega), List.length_replicate,
      List.replicate_succ, array64.eq_def]
    rw [zero_bytes_to_array64 n (p + 8#64) (by omega)]
    congr 1

private theorem zero528_split_pubkey (outPubPtr : BitVec 64) (k : Nat) (hk : k ≤ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ R) m) :
    (region outPubPtr (8 * k) ⋆
     array64 (outPubPtr + BitVec.ofNat 64 (8 * k)) (List.replicate (64 - k) 0#64) ⋆
     cell64 (outPubPtr + 512#64) 0#64 ⋆
     cell (t := i32) (outPubPtr + 520#64) 0#32 ⋆
     cell (t := i32) (outPubPtr + 524#64) 0#32 ⋆ R) m := by
  have h528 : (528 : Nat) = 8 * k + (8 * (64 - k) + (8 + (4 + 4))) := by omega
  rw [h528, replicate_add_u8, replicate_add_u8, replicate_add_u8, replicate_add_u8] at hm
  rw [Mem.At_append_sep _ _ outPubPtr (by simp; omega), List.length_replicate] at hm
  rw [Mem.At_append_sep _ _ _ (by simp; omega), List.length_replicate, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 8 * k + 8 * (64 - k) = 512 by omega] at hm
  rw [Mem.At_append_sep _ _ _ (by simp), List.length_replicate, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 512 + 8 = 520 by omega] at hm
  rw [Mem.At_append_sep _ _ _ (by simp), List.length_replicate, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 520 + 4 = 524 by omega] at hm
  have h8 : Eq ((List.replicate 8 (0 : UInt8)).At (outPubPtr + 512#64)) =
      cell64 (outPubPtr + 512#64) 0#64 := by
    rw [cell64_eq_cell]; dsimp only [cell, toBits, Ty.bytes, Ty.size, i64]
    rw [BitVec.setWidth_eq]
    have h0 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by decide
    rw [h0]
  have h4a : Eq ((List.replicate 4 (0 : UInt8)).At (outPubPtr + 520#64)) =
      cell (t := i32) (outPubPtr + 520#64) 0#32 := by
    dsimp only [cell, toBits, Ty.bytes, Ty.size, i32]; rw [BitVec.setWidth_eq]
    have h0 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) := by decide
    rw [h0]
  have h4b : Eq ((List.replicate 4 (0 : UInt8)).At (outPubPtr + 524#64)) =
      cell (t := i32) (outPubPtr + 524#64) 0#32 := by
    dsimp only [cell, toBits, Ty.bytes, Ty.size, i32]; rw [BitVec.setWidth_eq]
    have h0 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) := by decide
    rw [h0]
  rw [zero_bytes_to_array64 (64 - k) _ (by omega), h8, h4a, h4b] at hm
  have hr := eq_At_to_region_sep (p := outPubPtr) (n := 8 * k) List.length_replicate (by fperm hm)
  fperm hr

private theorem pubkey_mem_to_region528 {nLimbs : List (BitVec 64)} {e : BitVec 64}
    {nBits nLimbsCnt : BitVec 32} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hnL : nLimbs.length = 64)
    (hm : (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt p ⋆ R) m) :
    (region p 528 ⋆ R) m := by
  dsimp only [BsslRsaPubKeyMem] at hm
  have h1 := array64_to_region nLimbs p _ m (by rw [hnL]; decide) (by fperm hm)
  rw [hnL] at h1
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ e) ▸ h))
    (by fperm h1 : (cell64 (p + 512#64) e ⋆ _) m)
  have h3 := sep_mono (fun _ h => cell_to_region (b := 4) h)
    (by fperm h2 : (cell (t := i32) (p + 520#64) nBits ⋆ _) m)
  have h4 := sep_mono (fun _ h => cell_to_region (b := 4) h)
    (by fperm h3 : (cell (t := i32) (p + 524#64) nLimbsCnt ⋆ _) m)
  have h528 : region p 528 = (region p 512 ⋆ region (p + 512#64) 8 ⋆
      region (p + 520#64) 4 ⋆ region (p + 524#64) 4) := by
    have s1 := region_split (a := p) (n1 := 512) (n2 := 16) (by decide)
    have s2 := region_split (a := p + 512#64) (n1 := 8) (n2 := 8) (by decide)
    have s3 := region_split (a := p + 520#64) (n1 := 4) (n2 := 4) (by decide)
    rw [show p + 512#64 + 8#64 = p + 520#64 by rw [BitVec.add_assoc]; rfl] at s2
    rw [show p + 520#64 + 4#64 = p + 524#64 by rw [BitVec.add_assoc]; rfl] at s3
    rw [show (528 : Nat) = 512 + 16 from rfl, s1, show (16 : Nat) = 8 + 8 from rfl, s2,
      show (8 : Nat) = 4 + 4 from rfl, s3]
    funext x; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h528]; fperm h4

private theorem pkder_ptr_add_ne_zero (p : BitVec 64) (off len : Nat)
    (hp : p ≠ 0#64) (hof : off ≤ len) (hfit : p.toNat + len < 2 ^ 64) :
    p + BitVec.ofNat 64 off ≠ 0#64 ∧ (p + BitVec.ofNat 64 off).toNat + (len - off) < 2 ^ 64 := by
  have hpPos : 0 < p.toNat := by
    have : p.toNat ≠ 0 := fun h => hp (BitVec.eq_of_toNat_eq h); omega
  have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => ?_, by rw [hadd]; omega⟩
  have := congrArg BitVec.toNat h; rw [hadd] at this; change p.toNat + off = 0 at this; omega

private theorem pkder_frame_extend {ro : RoState} {m m1 : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hdisj : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅)
    (hr : X509FrameBytesReadable ro m R p bs) :
    X509FrameBytesReadable ro m1 (P ⋆ R) p bs := by
  rcases hr with hram | ⟨hd, Rro, hro⟩
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨mA, mB, hu, hdj, _, hR⟩
    obtain ⟨R', hmB⟩ := hram mB hR
    exact ⟨R' ⋆ Eq mA, by
      have h1 : (Eq mA ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨mA, mB, hu, hdj, rfl, hmB⟩
      fperm h1⟩
  · exact Or.inr ⟨hdisj hd, Rro, hro⟩

private theorem pkder_frame_slice {ro : RoState} {m m' : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} {off len : Nat}
    (hdisj : m.inter ro.mem = ∅ → m'.inter ro.mem = ∅)
    (hr : X509FrameBytesReadable ro m R p bs)
    (hle : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    X509FrameBytesReadable ro m' R (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  rcases hr with hram | ⟨hd, Rro, hro⟩
  · left; intro mr hmr
    exact ram_slice (hram mr hmr) hle hfit
  · exact Or.inr ⟨hdisj hd, ram_slice ⟨Rro, hro⟩ hle hfit⟩

private theorem list_slice_compose (bs : List UInt8) (o1 l1 o2 l2 : Nat) (h : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

private theorem pkder_frame_of_der {ro : RoState} {m m9 : Mem 64} {R : Mem 64 → Prop} {mR : Mem 64}
    {derPtr : BitVec 64} {derBs : List UInt8} {off len : Nat}
    (hR : R mR) (hdisj : m.inter ro.mem = ∅ → m9.inter ro.mem = ∅)
    (hrDer : RsaFrameBytesReadable ro m R derPtr derBs)
    (hle : off + len ≤ derBs.length) (hfit : derBs.length ≤ 2 ^ 64) :
    X509FrameBytesReadable ro m9 (Eq mR) (derPtr + BitVec.ofNat 64 off)
      ((derBs.drop off).take len) := by
  rcases hrDer with hram | ⟨hd, Rro, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ ram_slice (hram mR hR) hle hfit
  · exact Or.inr ⟨hdisj hd, ram_slice ⟨Rro, hro⟩ hle hfit⟩

private theorem pkder_populate_and_check_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty}
    {Q : Post rs} {X : XPost}
    (hB2L : Γ.Has "bssl_rsa_bytes_to_limbs" (bsslRsaBytesToLimbsSpec ro))
    (hChk : Γ.Has "bssl_rsa_check_public_key" bsslRsaCheckPublicKeySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {outPubPtr nPtr ePtr seqPtr topPtr : BitVec 64} {eNum : BitVec 64}
    {nBitsBv nLimbsBv : BitVec 32} {topByte : UInt8} {nTail eBytes : List UInt8}
    {nCbs eCbs seq2Cbs topCbs' : CBS} {mR m9 : Mem 64} {doneE : Cont [i32]}
    (ho0 : outPubPtr ≠ 0#64) (htop0 : topByte ≠ 0) (hnDataNe : nCbs.data ≠ 0#64)
    (hnRange : 2048 ≤ nTail.length * 8 + u8BitLen topByte ∧
      nTail.length * 8 + u8BitLen topByte ≤ 4096)
    (heRange : 1 ≤ eBytes.length ∧ eBytes.length ≤ 4)
    (hnCbsLen : nCbs.len = BitVec.ofNat 64 (topByte :: nTail).length)
    (hnbEq : nBitsBv.toNat = nTail.length * 8 + u8BitLen topByte)
    (hnlEq : nLimbsBv.toNat = (nTail.length * 8 + u8BitLen topByte + 63) / 64)
    (heNumEq : eNum.toNat = os2ip eBytes)
    (hm9 : (Eq (seq2Cbs.At seqPtr) ⋆ Eq (eCbs.At ePtr) ⋆ Eq (nCbs.At nPtr) ⋆
      Eq (topCbs'.At topPtr) ⋆ Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) m9)
    (hfbN9 : X509FrameBytesReadable ro m9 (Eq mR) nCbs.data (topByte :: nTail))
    (hOk : ∀ m11 nLimbsFull, nLimbsFull.length = rsaMaxLimbs →
      rsaPubKeyStructValid nLimbsFull eNum nBitsBv nLimbsBv = true →
      rsaPubKeyOfStruct nLimbsFull eNum nBitsBv =
        RsaPubKey.mk (os2ip (topByte :: nTail)) (os2ip eBytes)
          (nTail.length * 8 + u8BitLen topByte) →
      rsaPubKeyValid (RsaPubKey.mk (os2ip (topByte :: nTail)) (os2ip eBytes)
        (nTail.length * 8 + u8BitLen topByte)) = true →
      (BsslRsaPubKeyMem nLimbsFull eNum nBitsBv nLimbsBv outPubPtr ⋆ Eq mR ⋆
        region ePtr 16 ⋆ region nPtr 16 ⋆ region seqPtr 16 ⋆ region topPtr 16) m11 →
      doneE (1#32, ()) m11)
    (hBad : ∀ m13,
      rsaPubKeyValid (RsaPubKey.mk (os2ip (topByte :: nTail)) (os2ip eBytes)
        (nTail.length * 8 + u8BitLen topByte)) = false →
      (region outPubPtr 528 ⋆ Eq mR ⋆ region ePtr 16 ⋆ region nPtr 16 ⋆
        region seqPtr 16 ⋆ region topPtr 16) m13 →
      doneE (0#32, ()) m13) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun a0 =>
       .let_ { code := .mul i64, args := (Arg.var a0.1, Arg.imm (8 : BitVec 64), ()) } fun a1 =>
       .let_ { code := .add i64, args := (Arg.var outPubPtr, Arg.var a1.1, ()) } fun a2 =>
       .let_ { code := .zext 32 64, args := (Arg.var nLimbsBv, ()) } fun a3 =>
       .load i64 (Arg.var nPtr) fun ldD =>
       .let_ { code := .add i64, args := (Arg.var nPtr, Arg.imm (8 : BitVec 64), ()) } fun a4 =>
       .load i64 (Arg.var a4.1) fun ldL =>
       .call (as := [i64, i64, i64, i64]) (bs := [i32]) "bssl_rsa_bytes_to_limbs"
         (Arg.var a2.1, Arg.var a3.1, Arg.var ldD, Arg.var ldL, ()) fun rB =>
       .let_ { code := .cmp .ne i32 .bool rfl,
               args := (Arg.var rB.1, Arg.imm (0 : BitVec 32), ()) } fun cB =>
       .jnz (Arg.var cB.1)
         (.let_ { code := .add i64, args := (Arg.var outPubPtr, Arg.imm (512 : BitVec 64), ()) }
            fun b1 =>
          .store (t := i64) (Arg.var eNum) (Arg.var b1.1)
            (.let_ { code := .add i64, args := (Arg.var outPubPtr, Arg.imm (520 : BitVec 64), ()) }
               fun b2 =>
             .store (t := i32) (Arg.var nBitsBv) (Arg.var b2.1)
               (.let_ { code := .add i64,
                        args := (Arg.var outPubPtr, Arg.imm (524 : BitVec 64), ()) } fun b3 =>
                .store (t := i32) (Arg.var nLimbsBv) (Arg.var b3.1)
                  (.call (as := [i64]) (bs := [i32]) "bssl_rsa_check_public_key"
                    (Arg.var outPubPtr, ()) fun rC =>
                   .let_ { code := .cmp .ne i32 .bool rfl,
                           args := (Arg.var rC.1, Arg.imm (0 : BitVec 32), ()) } fun cC =>
                   .jnz (Arg.var cC.1) (.jump doneE (Arg.imm (1 : BitVec 32), ()))
                     (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
                       (Arg.var outPubPtr, Arg.imm (528 : BitVec 64), ()) fun _ =>
                       .jump doneE (Arg.imm (0 : BitVec 32), ()))))))
         (.jump doneE (Arg.imm (0 : BitVec 32), ()))) m9 := by
  let nBytes := topByte :: nTail
  let nBitsN := nTail.length * 8 + u8BitLen topByte
  let nLimbsN := (nBitsN + 63) / 64
  have hbl := u8BitLen_bounds topByte htop0
  have hnlRange : 32 ≤ nLimbsN ∧ nLimbsN ≤ 64 := by dsimp only [nLimbsN]; omega
  have hnLe512 : (topByte :: nTail).length ≤ 512 := by simp; omega
  have hnLenBv : nCbs.len.toNat = nBytes.length := by
    rw [hnCbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm9Sp := zero528_split_pubkey outPubPtr nLimbsN hnlRange.2 (by fperm hm9)
  let Rb2l := array64 (outPubPtr + BitVec.ofNat 64 (8 * nLimbsN))
      (List.replicate (64 - nLimbsN) 0#64) ⋆
    cell64 (outPubPtr + 512#64) 0#64 ⋆
    cell (t := i32) (outPubPtr + 520#64) 0#32 ⋆
    cell (t := i32) (outPubPtr + 524#64) 0#32 ⋆
    Eq (seq2Cbs.At seqPtr) ⋆ Eq (eCbs.At ePtr) ⋆
    Eq (nCbs.At nPtr) ⋆ Eq (topCbs'.At topPtr) ⋆ Eq mR
  have hfbN_b2l : RsaFrameBytesReadable ro m9 Rb2l nCbs.data nBytes :=
    pkder_frame_extend (P := array64 (outPubPtr + BitVec.ofNat 64 (8 * nLimbsN))
        (List.replicate (64 - nLimbsN) 0#64) ⋆
      cell64 (outPubPtr + 512#64) 0#64 ⋆
      cell (t := i32) (outPubPtr + 520#64) 0#32 ⋆
      cell (t := i32) (outPubPtr + 524#64) 0#32 ⋆
      Eq (seq2Cbs.At seqPtr) ⋆ Eq (eCbs.At ePtr) ⋆
      Eq (nCbs.At nPtr) ⋆ Eq (topCbs'.At topPtr)) (fun hd => hd) hfbN9
  have hk64 : (BitVec.setWidth 64 nLimbsBv).toNat = nLimbsN := by
    rw [BitVec.toNat_setWidth, hnlEq, Nat.mod_eq_of_lt (by omega)]
  have h0m : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  have hldND : loadVal (roLoadMem ro.mem m9) i64 nPtr = some nCbs.data :=
    load_cbs_data_ro (p := nPtr) (by fperm hm9)
  have hldNL : loadVal (roLoadMem ro.mem m9) i64 (nPtr + 8#64) = some nCbs.len :=
    load_cbs_len_ro (p := nPtr) (by fperm hm9)
  sym => fsteps_nogrp; tactic =>
    refine ⟨nCbs.data, hldND, ?_⟩
    sym => fsteps_nogrp; tactic =>
      refine ⟨nCbs.len, hldNL, ?_⟩
      refine rsa_wpRoInd_call_has (hint := .auto) hB2L
        (fun r m10 => r.1 = 1#32 ∧
          (array64 outPubPtr (u64LimbsToBv (beBytesToLimbs nLimbsN nBytes)) ⋆ Rb2l) m10)
        (by
          dsimp only [bsslRsaBytesToLimbsSpec, vals, Arg.val, lift2]
          rw [h0m, BitVec.add_zero]
          have hnoBadB : ¬ (outPubPtr = 0#64 ∨ BitVec.setWidth 64 nLimbsBv = 0#64 ∨
              (BitVec.setWidth 64 nLimbsBv).toNat > rsaMaxLimbs ∨
              nCbs.len.toNat > 8 * (BitVec.setWidth 64 nLimbsBv).toNat ∨
              (nCbs.len ≠ 0#64 ∧ nCbs.data = 0#64)) := by
            have h64 : rsaMaxLimbs = 64 := rfl
            intro h; rcases h with h | h | h | h | h
            · exact ho0 h
            · have := congrArg BitVec.toNat h; rw [hk64] at this; change nLimbsN = 0 at this; omega
            · rw [hk64, h64] at h; omega
            · rw [hk64, hnLenBv] at h; dsimp only [nBytes, nLimbsN, nBitsN] at h; simp at h; omega
            · exact hnDataNe h.2
          rw [ite_eq_right hnoBadB, hk64, hnLenBv]
          exact ⟨nBytes, Rb2l, rfl, by dsimp only [Rb2l]; fperm hm9Sp, hfbN_b2l,
            fun _ h => ⟨rfl, h⟩⟩)
        fun ⟨rcB, ⟨⟩⟩ m10 ⟨hrcB, hm10⟩ => by
          subst hrcB
          let nLimbsFull := u64LimbsToBv (beBytesToLimbs nLimbsN nBytes) ++
            List.replicate (64 - nLimbsN) 0#64
          have hm10Arr : (array64 outPubPtr nLimbsFull ⋆
              cell64 (outPubPtr + 512#64) 0#64 ⋆
              cell (t := i32) (outPubPtr + 520#64) 0#32 ⋆
              cell (t := i32) (outPubPtr + 524#64) 0#32 ⋆
              Eq (seq2Cbs.At seqPtr) ⋆ Eq (eCbs.At ePtr) ⋆ Eq (nCbs.At nPtr) ⋆
              Eq (topCbs'.At topPtr) ⋆ Eq mR) m10 := by
            dsimp only [nLimbsFull]
            rw [array64_append, u64LimbsToBv_length,
              show (beBytesToLimbs nLimbsN nBytes).length = nLimbsN by simp [beBytesToLimbs]]
            dsimp only [Rb2l] at hm10; fperm hm10
          clear hm10
          sym => fsteps_nogrp; tactic =>
            rename_i m11 hm11
            let Rchk := Eq (seq2Cbs.At seqPtr) ⋆ Eq (eCbs.At ePtr) ⋆ Eq (nCbs.At nPtr) ⋆
              Eq (topCbs'.At topPtr) ⋆ Eq mR
            have hm11Pub : (BsslRsaPubKeyMem nLimbsFull eNum nBitsBv nLimbsBv outPubPtr ⋆
                Rchk) m11 := by dsimp only [BsslRsaPubKeyMem, Rchk]; fperm hm11
            have heNumBv : eNum = BitVec.ofNat 64 (os2ip eBytes) := by
              apply BitVec.eq_of_toNat_eq
              have hlt32 : os2ip eBytes < 2 ^ 32 := by
                have h1 := os2ip_lt_pow256_pk eBytes
                have h2 : 256 ^ eBytes.length ≤ 256 ^ 4 :=
                  Nat.pow_le_pow_right (by decide) heRange.2
                have h3 : 256 ^ 4 = 2 ^ 32 := by decide
                omega
              rw [heNumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hnbBvEq : nBitsBv = BitVec.ofNat 32 nBitsN := by
              apply BitVec.eq_of_toNat_eq
              rw [hnbEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hnlBvEq : nLimbsBv = BitVec.ofNat 32 nLimbsN := by
              apply BitVec.eq_of_toNat_eq
              rw [hnlEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨hfullL, hproj, hvalEq⟩ := pkder_structValid_iff topByte nTail eBytes htop0
              hnRange heRange
            rw [← heNumBv, ← hnbBvEq] at hproj
            rw [← heNumBv, ← hnbBvEq, ← hnlBvEq] at hvalEq
            refine rsa_wpRoInd_call_has (hint := .auto) hChk
              (fun r m12 => r.1 = (if rsaPubKeyStructValid nLimbsFull eNum nBitsBv nLimbsBv
                then 1#32 else 0#32) ∧ m11 = m12)
              (by
                dsimp only [bsslRsaCheckPublicKeySpec, vals, Arg.val]
                rw [ite_eq_right ho0]
                exact ⟨nLimbsFull, eNum, nBitsBv, nLimbsBv, Rchk, hfullL, hm11Pub, ⟨rfl, rfl⟩⟩)
              fun ⟨rcC, ⟨⟩⟩ m12 ⟨hrcC, hm12⟩ => by
                subst hrcC; cases hm12
                cases hv : rsaPubKeyStructValid nLimbsFull eNum nBitsBv nLimbsBv with
                | true =>
                  simp only [↓reduceIte]
                  sym => fsteps_nogrp; tactic =>
                    have h1 := cbs_At_to_region (p := seqPtr)
                      (by dsimp only [Rchk] at hm11Pub; fperm hm11Pub)
                    have h2 := cbs_At_to_region (p := ePtr) (by fperm h1)
                    have h3 := cbs_At_to_region (p := nPtr) (by fperm h2)
                    have h4 := cbs_At_to_region (p := topPtr) (by fperm h3)
                    exact hOk m11 nLimbsFull hfullL hv hproj (by rw [← hvalEq, hv]) (by fperm h4)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hvalF : rsaPubKeyValid (RsaPubKey.mk (os2ip nBytes) (os2ip eBytes) nBitsN) =
                      false := by rw [← hvalEq, hv]
                  have hm11Reg := pubkey_mem_to_region528 hfullL hm11Pub
                  sym => fsteps_nogrp; tactic =>
                    refine rsa_wpRoInd_call_has (hint := .auto) hZero
                      (fun _ m13 => (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Rchk) m13)
                      (by
                        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                        rw [show (528 : BitVec 64).toNat = 528 from rfl]
                        exact ⟨Rchk, hm11Reg, fun _ h => h⟩)
                      fun _ m13 hm13 => by
                        have h1 := cbs_At_to_region (p := seqPtr)
                          (by dsimp only [Rchk] at hm13; fperm hm13)
                        have h2 := cbs_At_to_region (p := ePtr) (by fperm h1)
                        have h3 := cbs_At_to_region (p := nPtr) (by fperm h2)
                        have h4 := cbs_At_to_region (p := topPtr) (by fperm h3)
                        have h5 := eq_At_to_region_sep (p := outPubPtr) (n := 528)
                          List.length_replicate (by fperm h4)
                        sym => fsteps_nogrp; tactic => exact hBad m13 hvalF (by fperm h5)

private theorem pkder_same_dom_preserves {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ a, a ∈ m1 ↔ a ∈ m2) :
    (m1.inter ro.mem = ∅ → m2.inter ro.mem = ∅) ∧
    (x509NullReserved ro m1 → x509NullReserved ro m2) := by
  constructor
  · intro hd; apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.getElem?_empty]
    cases hk : (m2.inter ro.mem)[k]? with
    | none => rfl
    | some _ =>
      have hm := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hm
      have h1 : k ∈ m1.inter ro.mem := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨(hdom k).mpr hm.1, hm.2⟩
      rw [hd] at h1; exact absurd h1 (by simp)
  · intro hn; rcases hn with h0m | h0ro
    · exact Or.inl ((hdom 0#64).mp h0m)
    · exact Or.inr h0ro

private theorem pkder_bitlen_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {topByte : UInt8} {m0 : Mem 64}
    {kExit : Tup Val [i32, i8] → Expr Val Cont rs}
    (htop : topByte ≠ 0)
    (hExit : ∀ tb : BitVec 32, tb.toNat = u8BitLen topByte →
      wpRoInd ro Γ Ψ Q X (kExit (tb, 0#8, ())) m0) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i32, i8]])
        (fun Js => .cons (fun p =>
          .let_ { code := .zext 8 32, args := (Arg.var p.2.1, ()) } fun p1 =>
          .let_ { code := .cmp .ne i32 .bool rfl,
                  args := (Arg.var p1.1, Arg.imm (0 : BitVec 32), ()) } fun p2 =>
          .jnz (Arg.var p2.1)
            (.let_ { code := .add i32, args := (Arg.var p.1, Arg.imm (1 : BitVec 32), ()) }
               fun q1 =>
             .let_ { code := .zext 8 32, args := (Arg.var p.2.1, ()) } fun q2 =>
             .let_ { code := .ashr i32, args := (Arg.var q2.1, Arg.imm (1 : BitVec 32), ()) }
               fun q3 =>
             .let_ { code := .trunc 32 8, args := (Arg.var q3.1, ()) } fun q4 =>
             .jump Js.1 (Arg.var q1.1, Arg.var q4.1, ()))
            (kExit p)) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 32), Arg.var topByte.toBitVec, ()))) m0 := by
  have hbl := u8BitLen_bounds topByte htop
  let Inv : Tup Val [i32, i8] → Mem 64 → Prop := fun (tb, tmp, ()) ml =>
    tb.toNat + u8BitLen (UInt8.ofBitVec tmp) = u8BitLen topByte ∧ m0 = ml
  refine rsa_wpRoInd_loop_inv Inv (fun (_, tmp, ()) _ => tmp.toNat)
    (fun J hJ => hJ (0#32, topByte.toBitVec, ()) m0 ⟨by simp, rfl⟩)
    (fun J (tb, tmp, ()) ml ⟨hsum, hml⟩ ih => ?_)
  cases hml
  by_cases hz : tmp = 0#8
  · subst hz
    have htb : tb.toNat = u8BitLen topByte := by
      rw [u8BitLen_zero_eq, Nat.add_zero] at hsum; exact hsum
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hExit tb htb
  · have hne32 : BitVec.setWidth 32 tmp ≠ 0#32 := (bv8_zext32_ne_zero tmp).mpr hz
    obtain ⟨hstep, hdec⟩ := u8BitLen_step_ashr tmp hz
    have htb1 : (tb + (1 : BitVec 32)).toNat = tb.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      tactic => rw [show (1 : BitVec 32).toNat % 32 = 1 from rfl]; exact hdec
      tactic => rw [show (1 : BitVec 32).toNat % 32 = 1 from rfl]; exact ⟨by rw [htb1]; omega, rfl⟩

private theorem pkder_parse_e_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {eValPtr : BitVec 64} {eCbs : CBS} {eBytes : List UInt8}
    {R_e : Mem 64 → Prop} {m0 : Mem 64} {kExit : Tup Val [i64, i64] → Expr Val Cont rs}
    (heLen : 1 ≤ eBytes.length ∧ eBytes.length ≤ 4)
    (heCbsLen : eCbs.len = BitVec.ofNat 64 eBytes.length)
    (hm0 : (Eq (eCbs.At eValPtr) ⋆ R_e) m0) (hrE : BytesReadable ro m0 eCbs.data eBytes)
    (hExit : ∀ eNum : BitVec 64, eNum.toNat = os2ip eBytes →
      wpRoInd ro Γ Ψ Q X (kExit (eNum, BitVec.ofNat 64 eBytes.length, ())) m0) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => .cons (fun p =>
          .let_ { code := .add i64, args := (Arg.var eValPtr, Arg.imm (8 : BitVec 64), ()) }
            fun p1 =>
          .load i64 (Arg.var p1.1) fun ldL =>
          .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p.2.1, Arg.var ldL, ()) }
            fun p2 =>
          .jnz (Arg.var p2.1)
            (.let_ { code := .sext 32 64, args := (Arg.imm (8 : BitVec 32), ()) } fun q1 =>
             .let_ { code := .shl i64, args := (Arg.var p.1, Arg.var q1.1, ()) } fun q2 =>
             .load i64 (Arg.var eValPtr) fun ldD =>
             .let_ { code := .add i64, args := (Arg.var ldD, Arg.var p.2.1, ()) } fun q3 =>
             .load i8 (Arg.var q3.1) fun ldB =>
             .let_ { code := .zext 8 64, args := (Arg.var ldB, ()) } fun q4 =>
             .let_ { code := .or i64, args := (Arg.var q2.1, Arg.var q4.1, ()) } fun q5 =>
             .let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun q6 =>
             .let_ { code := .add i64, args := (Arg.var p.2.1, Arg.var q6.1, ()) } fun q7 =>
             .jump Js.1 (Arg.var q5.1, Arg.var q7.1, ()))
            (kExit p)) .nil)
        (fun Js => .jump Js.1 (Arg.imm (0 : BitVec 64), Arg.imm (0 : BitVec 64), ()))) m0 := by
  have heLenNat : eCbs.len.toNat = eBytes.length := by
    rw [heCbsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (acc, i, ()) ml =>
    i.toNat ≤ eBytes.length ∧ acc.toNat = os2ip (eBytes.take i.toNat) ∧ m0 = ml
  refine rsa_wpRoInd_loop_inv Inv (fun (_, i, ()) _ => eBytes.length - i.toNat)
    (fun J hJ => hJ (0#64, 0#64, ()) m0 ⟨Nat.zero_le _, rfl, rfl⟩)
    (fun J (acc, i, ()) ml ⟨hile, hacc, hml⟩ ih => ?_)
  cases hml
  by_cases hlt : i.toNat < eBytes.length
  · have hiOfNat : BitVec.ofNat 64 i.toNat = i :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
    have hldB : loadVal (roLoadMem ro.mem m0) i8 (eCbs.data + i) =
        some (eBytes[i.toNat]'hlt).toBitVec := by
      have h := load_byte_of_bytesReadable hrE hlt (by omega)
      rwa [hiOfNat] at h
    have haccLt : acc.toNat < 2 ^ 56 := by
      have h1 := os2ip_lt_pow256_pk (eBytes.take i.toNat)
      rw [List.length_take_of_le hile] at h1
      have h2 : 256 ^ i.toNat ≤ 256 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 256 ^ 3 < 2 ^ 56 := by decide
      omega
    have hstep : ((acc <<< 8) ||| BitVec.setWidth 64 (eBytes[i.toNat]'hlt).toBitVec).toNat =
        os2ip (eBytes.take (i.toNat + 1)) := by
      have htakeS : os2ip (eBytes.take (i.toNat + 1)) =
          os2ip (eBytes.take i.toNat) * 256 + (eBytes[i.toNat]'hlt).toNat := by
        rw [List.take_succ_eq_append_getElem hlt, os2ip_append_pk]
        simp [os2ip]
      rw [htakeS, ← hacc, BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_zext_toNat (by decide),
        Nat.shiftLeft_eq]
      have hshLt : acc.toNat * 2 ^ 8 < 2 ^ 64 := by
        have hp : 2 ^ 56 * 2 ^ 8 = 2 ^ 64 := by decide
        exact hp ▸ Nat.mul_lt_mul_of_pos_right haccLt (by decide)
      rw [Nat.mod_eq_of_lt hshLt, show acc.toNat * 2 ^ 8 = acc.toNat <<< 8 from
        (Nat.shiftLeft_eq _ 8).symm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega :
          (eBytes[i.toNat]'hlt).toBitVec.toNat < 2 ^ 8), Nat.shiftLeft_eq]
      rfl
    have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : eBytes.length - (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        eBytes.length - i.toNat := by rw [hi1]; omega
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      refine ⟨(eBytes[i.toNat]'hlt).toBitVec, hldB, ?_⟩
      sym =>
        fsteps_nogrp
        tactic => exact hdec
        tactic => exact ⟨by rw [hi1]; omega, by rw [hi1]; exact hstep, rfl⟩
  · have hiEq : i.toNat = eBytes.length := by omega
    have hiBv : i = BitVec.ofNat 64 eBytes.length :=
      BitVec.eq_of_toNat_eq (by rw [hiEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hiEq, List.take_length] at hacc
    subst hiBv
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic => exact hExit acc hacc

private theorem pkder_dom_top_init {topPtr outPubPtr : BitVec 64} {v0 v1 : BitVec 64}
    {topCbs : CBS} {mR m2 m3 : Mem 64}
    (htopCells : (cell64 topPtr v0 ⋆ cell64 (topPtr + 8#64) v1 ⋆
      Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) m2)
    (hm3 : (cell64 topPtr topCbs.data ⋆ (cell64 (topPtr + 8#64) topCbs.len ⋆
      (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR))) m3) :
    ∀ a, a ∈ m2 ↔ a ∈ m3 := by
  have h3c : (Eq (topCbs.At topPtr) ⋆
      (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR)) m3 := by
    rw [cbs_At_eq_sep (p := topPtr)]; fperm hm3
  have h2r : (region topPtr 16 ⋆
      (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR)) m2 := by
    have h1 := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h))
      (by fperm htopCells : (cell64 topPtr _ ⋆ _) m2)
    have h2 := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h))
      (by fperm h1 : (cell64 (topPtr + 8#64) _ ⋆ _) m2)
    have hr16 := region_split (a := topPtr) (n1 := 8) (n2 := 8) (by decide)
    rw [show (16 : Nat) = 8 + 8 from rfl, hr16]; fperm h2
  exact sep_same_dom (fun _ _ ha hb => cbs_region_same_dom ha hb)
    (fun _ _ ha hb k => by
      rcases sep_iff.mp ha with ⟨_, _, hu1, _, rfl, rfl⟩
      rcases sep_iff.mp hb with ⟨_, _, hu2, _, rfl, rfl⟩
      rw [← hu1, ← hu2]) h2r h3c

private theorem pkder_dom_uint_call {p1 p2 : BitVec 64} {c1 c1' c2' : CBS}
    {R : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hRdom : ∀ a b, R a → R b → ∀ k, k ∈ a ↔ k ∈ b)
    (hm1 : ((Eq (c1.At p1) ⋆ region p2 16) ⋆ R) m1)
    (hm2 : ((Eq (c1'.At p1) ⋆ Eq (c2'.At p2)) ⋆ R) m2) :
    ∀ a, a ∈ m1 ↔ a ∈ m2 :=
  sep_same_dom
    (fun _ _ ha hb => same_dom_sep_2 (fun _ _ a1 a2 => cbs_At_same_dom a1 a2)
      (fun _ _ b1 b2 => cbs_region_same_dom b1 b2) _ _ ha hb)
    hRdom hm1 hm2

private theorem pkder_dom_ruint1 {ePtr topPtr outPubPtr : BitVec 64} {topCbs' : CBS} {mR : Mem 64} :
    ∀ a b, (region ePtr 16 ⋆ Eq (topCbs'.At topPtr) ⋆
        Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) a →
      (region ePtr 16 ⋆ Eq (topCbs'.At topPtr) ⋆
        Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) b →
      ∀ k, k ∈ a ↔ k ∈ b := by
  intro _ _ ha hb k
  rcases sep_iff.mp ha with ⟨mA, _, hu1, _, hA, rfl⟩
  rcases sep_iff.mp hb with ⟨mA2, _, hu2, _, hA2, rfl⟩
  rcases sep_iff.mp hA with ⟨mA1, _, hu3, _, hA1, rfl⟩
  rcases sep_iff.mp hA2 with ⟨mA21, _, hu4, _, hA21, rfl⟩
  rcases sep_iff.mp hA1 with ⟨mE1, _, hu5, _, hE1, rfl⟩
  rcases sep_iff.mp hA21 with ⟨mE2, _, hu6, _, hE2, rfl⟩
  rw [← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6]
  simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, region_same_dom hE1 hE2 k]

private theorem pkder_dom_ruint2 {nPtr topPtr outPubPtr : BitVec 64} {nCbs topCbs' : CBS}
    {mR : Mem 64} :
    ∀ a b, (Eq (nCbs.At nPtr) ⋆ Eq (topCbs'.At topPtr) ⋆
        Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) a →
      (Eq (nCbs.At nPtr) ⋆ Eq (topCbs'.At topPtr) ⋆
        Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) b →
      ∀ k, k ∈ a ↔ k ∈ b := by
  intro _ _ ha hb k
  rcases sep_iff.mp ha with ⟨mA, _, hu1, _, hA, rfl⟩
  rcases sep_iff.mp hb with ⟨mA2, _, hu2, _, hA2, rfl⟩
  rcases sep_iff.mp hA with ⟨mA1, _, hu3, _, hA1, rfl⟩
  rcases sep_iff.mp hA2 with ⟨mA21, _, hu4, _, hA21, rfl⟩
  rcases sep_iff.mp hA1 with ⟨_, _, hu5, _, rfl, rfl⟩
  rcases sep_iff.mp hA21 with ⟨_, _, hu6, _, rfl, rfl⟩
  rw [← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6]

private theorem pkder_extract_ne_readable {ro : RoState} {R P : Mem 64 → Prop}
    {m m9 mR : Mem 64} {derPtr : BitVec 64} {derBs seqBs nBytes seq1Bs eBytes : List UInt8}
    (hSome : derGetTlv derBs 0x30 = some (seqBs, []))
    (hSum0 : derBs.length - (seqBs.length + 0) + seqBs.length + 0 = derBs.length)
    (hsum1 : nBytes.length + seq1Bs.length ≤ seqBs.length)
    (hnSlice : nBytes = (seqBs.drop (seqBs.length - seq1Bs.length - nBytes.length)).take
      nBytes.length)
    (hseq1Slice : seq1Bs = seqBs.drop (seqBs.length - seq1Bs.length))
    (hsum2 : eBytes.length ≤ seq1Bs.length) (hderLen : derBs.length ≤ 2 ^ 64)
    (heSlice : eBytes = (seq1Bs.drop (seq1Bs.length - eBytes.length)).take eBytes.length)
    (hR : R mR) (hdisjAll : m.inter ro.mem = ∅ → m9.inter ro.mem = ∅)
    (hrDer : RsaFrameBytesReadable ro m R derPtr derBs)
    (hm9 : (P ⋆ Eq mR) m9) :
    let hdr0 := derBs.length - (seqBs.length + 0)
    let seqData := derPtr + BitVec.ofNat 64 hdr0
    let hdrN := seqBs.length - seq1Bs.length - nBytes.length
    let nData := seqData + BitVec.ofNat 64 hdrN
    let seq1Data := seqData + BitVec.ofNat 64 (seqBs.length - seq1Bs.length)
    let hdrE := seq1Bs.length - 0 - eBytes.length
    let eData := seq1Data + BitVec.ofNat 64 hdrE
    X509FrameBytesReadable ro m9 (Eq mR) nData nBytes ∧
    BytesReadable ro m9 nData nBytes ∧
    BytesReadable ro m9 eData eBytes := by
  dsimp only
  let hdr0 := derBs.length - (seqBs.length + 0)
  let hdrN := seqBs.length - seq1Bs.length - nBytes.length
  let hdrE := seq1Bs.length - 0 - eBytes.length
  have hseqEq : seqBs = (derBs.drop hdr0).take seqBs.length := (derGetTlv_some_slice hSome).2.2.1
  have hnEqDer : nBytes = (derBs.drop (hdr0 + hdrN)).take nBytes.length := by
    have h1 := list_slice_compose derBs hdr0 seqBs.length hdrN nBytes.length (by omega)
    rw [← hseqEq] at h1; exact hnSlice.trans h1
  have hfbN9 : X509FrameBytesReadable ro m9 (Eq mR)
      (derPtr + BitVec.ofNat 64 hdr0 + BitVec.ofNat 64 hdrN) nBytes := by
    have h := pkder_frame_of_der (off := hdr0 + hdrN) (len := nBytes.length)
      hR hdisjAll hrDer (by omega) (by omega)
    rw [← hnEqDer, BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h
  have hseq1Der : seq1Bs =
      (derBs.drop (hdr0 + (seqBs.length - seq1Bs.length))).take seq1Bs.length := by
    have h1 := list_slice_compose derBs hdr0 seqBs.length (seqBs.length - seq1Bs.length)
      seq1Bs.length (by omega)
    rw [← hseqEq, List.take_of_length_le (by rw [List.length_drop]; omega)] at h1
    exact hseq1Slice.trans h1
  have heEqDer : eBytes =
      (derBs.drop (hdr0 + (seqBs.length - seq1Bs.length) + hdrE)).take eBytes.length := by
    have h1 := list_slice_compose derBs (hdr0 + (seqBs.length - seq1Bs.length)) seq1Bs.length hdrE
      eBytes.length (by omega)
    rw [← hseq1Der] at h1
    have heSlice' : eBytes = (seq1Bs.drop hdrE).take eBytes.length := by
      simpa [hdrE] using heSlice
    exact heSlice'.trans h1
  have hfbE9 : X509FrameBytesReadable ro m9 (Eq mR)
      (derPtr + BitVec.ofNat 64 hdr0 + BitVec.ofNat 64 (seqBs.length - seq1Bs.length) +
        BitVec.ofNat 64 hdrE) eBytes := by
    have h := pkder_frame_of_der (off := hdr0 + (seqBs.length - seq1Bs.length) + hdrE)
      (len := eBytes.length) hR hdisjAll hrDer (by omega) (by omega)
    rw [← heEqDer, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at h
    exact h
  exact ⟨hfbN9, bytesReadable_of_frame hm9 hfbN9, bytesReadable_of_frame hm9 hfbE9⟩

private theorem pkder_n_bitlen_arith (topByte : UInt8) (nTail : List UInt8) (topBits : BitVec 32)
    (htop0 : topByte ≠ 0) (hnLe512 : (topByte :: nTail).length ≤ 512)
    (htbEq : topBits.toNat = u8BitLen topByte) :
    let nBitsN := nTail.length * 8 + u8BitLen topByte
    let nBitsBv := BitVec.setWidth 32
      ((BitVec.ofNat 64 (topByte :: nTail).length - (1 : BitVec 64)) <<<
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)) + topBits
    nBitsBv.toNat = nBitsN ∧
    (2048 ≤ nBitsN ∧ nBitsN ≤ 4096 →
      ((nBitsBv + (63 : BitVec 32)) >>> ((6 : BitVec 32).toNat % 32)).toNat =
        (nBitsN + 63) / 64) := by
  have hbl := u8BitLen_bounds topByte htop0
  have hnLenBv : (BitVec.ofNat 64 (topByte :: nTail).length).toNat = (topByte :: nTail).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := by decide
  have hle1 : (1 : BitVec 64) ≤ BitVec.ofNat 64 (topByte :: nTail).length := by
    rw [BitVec.le_def, hnLenBv]; change 1 ≤ (topByte :: nTail).length; simp
  have hsub1 : (BitVec.ofNat 64 (topByte :: nTail).length - (1 : BitVec 64)).toNat =
      nTail.length := by
    rw [BitVec.toNat_sub_of_le hle1, hnLenBv, show (1 : BitVec 64).toNat = 1 from rfl]; simp
  have hnTailLe : nTail.length ≤ 511 := by simp at hnLe512; omega
  have hnbEq : (BitVec.setWidth 32
      ((BitVec.ofNat 64 (topByte :: nTail).length - (1 : BitVec 64)) <<<
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)) + topBits).toNat =
      nTail.length * 8 + u8BitLen topByte := by
    rw [hs3, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, hsub1,
      Nat.shiftLeft_eq, htbEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hnbEq, fun hnbRange => ?_⟩
  have hs6 : (6 : BitVec 32).toNat % 32 = 6 := rfl
  have hadd63 : (BitVec.setWidth 32 ((BitVec.ofNat 64 (topByte :: nTail).length -
      (1 : BitVec 64)) <<< ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)) +
      topBits + (63 : BitVec 32)).toNat = nTail.length * 8 + u8BitLen topByte + 63 := by
    rw [BitVec.toNat_add, hnbEq, show (63 : BitVec 32).toNat = 63 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [hs6, BitVec.toNat_ushiftRight, hadd63, Nat.shiftRight_eq_div_pow]

private theorem pkder_parse_spec_none_nb {derBs seqBs seq1Bs nTail eBytes : List UInt8}
    {topByte : UInt8}
    (hSome : derGetTlv derBs 0x30 = some (seqBs, []))
    (hp1 : parseDerUintBytes seqBs = some (topByte :: nTail, seq1Bs))
    (hp2 : parseDerUintBytes seq1Bs = some (eBytes, []))
    (hnLe512 : (topByte :: nTail).length ≤ 512) (htop0 : topByte ≠ 0)
    (hnbBad : nTail.length * 8 + u8BitLen topByte < 2048 ∨
      4096 < nTail.length * 8 + u8BitLen topByte) :
    parseRsaPublicKeyDer derBs = none := by
  unfold parseRsaPublicKeyDer rsaPubKeyValid
  simp only [hSome, hp1, hp2]
  have hminB : rsaMinBits = 2048 := rfl
  have hmaxB : rsaMaxBits = 4096 := rfl
  have hmaxBy : rsaMaxBytes = 512 := rfl
  have hnLe512' : ¬ (nTail.length + 1 > 512) := by simp at hnLe512; omega
  simp only [show (topByte == 0) = false from beq_eq_false_iff_ne.mpr htop0, hmaxBy,
    List.length_cons, hnLe512', decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases heB : (eBytes.isEmpty || decide (eBytes.length > 4)) = true
  · simp [heB]
  · rw [ite_eq_right heB]; simp only [hminB, hmaxB, Nat.add_sub_cancel]
    rcases hnbBad with h | h <;> simp [show
      ¬ (2048 ≤ nTail.length * 8 + u8BitLen topByte ∧
        nTail.length * 8 + u8BitLen topByte ≤ 4096) by omega]

private theorem pkder_parse_spec_none_e {derBs seqBs seq1Bs nTail eBytes : List UInt8}
    {topByte : UInt8}
    (hSome : derGetTlv derBs 0x30 = some (seqBs, []))
    (hp1 : parseDerUintBytes seqBs = some (topByte :: nTail, seq1Bs))
    (hp2 : parseDerUintBytes seq1Bs = some (eBytes, []))
    (hnLe512 : (topByte :: nTail).length ≤ 512) (htop0 : topByte ≠ 0)
    (heBad : eBytes.length = 0 ∨ 4 < eBytes.length) :
    parseRsaPublicKeyDer derBs = none := by
  unfold parseRsaPublicKeyDer; simp only [hSome, hp1, hp2]
  have hmaxBy : rsaMaxBytes = 512 := rfl
  have heT : (eBytes.isEmpty || decide (eBytes.length > 4)) = true := by
    rcases heBad with h | h
    · rw [List.eq_nil_of_length_eq_zero h]; rfl
    · simp [h]
  have hnLe512' : ¬ (nTail.length + 1 > 512) := by simp at hnLe512; omega
  simp [show (topByte == 0) = false from beq_eq_false_iff_ne.mpr htop0, hmaxBy, hnLe512', heT]

private theorem pkder_parse_spec_valid {derBs seqBs seq1Bs nTail eBytes : List UInt8}
    {topByte : UInt8}
    (hSome : derGetTlv derBs 0x30 = some (seqBs, []))
    (hp1 : parseDerUintBytes seqBs = some (topByte :: nTail, seq1Bs))
    (hp2 : parseDerUintBytes seq1Bs = some (eBytes, []))
    (hnLe512 : (topByte :: nTail).length ≤ 512) (htop0 : topByte ≠ 0)
    (heRange : 1 ≤ eBytes.length ∧ eBytes.length ≤ 4) :
    parseRsaPublicKeyDer derBs =
      let pub : RsaPubKey :=
        { n := os2ip (topByte :: nTail), e := os2ip eBytes,
          nBits := nTail.length * 8 + u8BitLen topByte }
      if rsaPubKeyValid pub then some pub else none := by
  unfold parseRsaPublicKeyDer; simp only [hSome, hp1, hp2]
  have hmaxBy : rsaMaxBytes = 512 := rfl
  have heOk : (eBytes.isEmpty || decide (eBytes.length > 4)) = false := by
    cases he : eBytes with
    | nil => rw [he] at heRange; simp at heRange
    | cons _ _ => rw [he] at heRange; simp at heRange ⊢; omega
  have hnLe512' : ¬ (nTail.length + 1 > 512) := by simp at hnLe512; omega
  simp only [show (topByte == 0) = false from beq_eq_false_iff_ne.mpr htop0, hmaxBy,
    List.length_cons, hnLe512', Nat.add_sub_cancel, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, heOk]

/-- FrameCalc V2.9 WP proof for `bssl_rsa_parse_public_key_der`. -/
public theorem bssl_rsa_parse_public_key_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hUint : Γ.Has "bssl_rsa_parse_der_uint_bytes" (bsslRsaParseDerUintBytesSpec ro))
    (hB2L : Γ.Has "bssl_rsa_bytes_to_limbs" (bsslRsaBytesToLimbsSpec ro))
    (hChk : Γ.Has "bssl_rsa_check_public_key" bsslRsaCheckPublicKeySpec) :
    ∀ a m Q X, bsslRsaParsePublicKeyDerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_parse_public_key_der_body a m Q X := by
  rintro ⟨derPtr, derLen, outPubPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_rsa_parse_public_key_der_body
  dsimp only [bsslRsaParsePublicKeyDerSpec] at hspec
  by_cases hd0 : derPtr = 0#64
  · subst hd0; rw [ite_eq_left (Or.inl rfl)] at hspec; sym => fsteps_nogrp
  by_cases ho0 : outPubPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec; sym => fsteps_nogrp
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hd0 h; exact ho0 h)] at hspec
  rcases hspec with ⟨derBs, R, hderL, hderFit, hNull, hmOut, hrDer, hMatch⟩
  have h528 : bsslRsaPubKeyBytes = 528 := rfl
  rw [h528] at hmOut hMatch
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hmOut : (R ⋆ region outPubPtr 528) m)
  sym => fsteps_nogrp; tactic =>
    -- 1. bssl_memzero_u8(out_pub, 528)
    refine rsa_wpRoInd_call_has (hint := .auto) hZero
      (fun _ m1 => (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) m1)
      (by
        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
        rw [show (528 : BitVec 64).toNat = 528 from rfl]
        exact ⟨Eq mR, by fperm hmSplit, fun _ h => h⟩)
      fun _ m1 hm1 => by
        have hdom1 : ∀ a, a ∈ m ↔ a ∈ m1 :=
          sep_eq_same_dom (fun _ _ h1 h2 => bytes_region_same_dom List.length_replicate h1 h2)
            (by fperm hmSplit) hm1
        obtain ⟨hDisj1, hNull1fn⟩ := pkder_same_dom_preserves hdom1
        have hNull1 : x509NullReserved ro m1 := hNull1fn hNull
        have hfb1 : X509FrameBytesReadable ro m1 (Eq mR) derPtr derBs := by
          rcases hrDer with hram | ⟨hd, Rro, hro⟩
          · exact Or.inl fun mr hmr => hmr ▸ hram mR hR
          · exact Or.inr ⟨hDisj1 hd, Rro, hro⟩
        -- 2. Stack allocate CBS top, initialize to {derPtr, derLen}, and CBS seq
        refine wpRoInd_sa_cbs_zero hm1 fun topPtr m2 hm2 hDisj2 hNull2 doneT hdoneT => ?_
        obtain ⟨hNull2', htopNe⟩ := hNull2 hNull1
        obtain ⟨v0, v1, hm2c⟩ := region_to_array64 2 topPtr _ m2 (by decide) hm2
        have htopCells : (cell64 topPtr (v0[0]'(by simp [v1])) ⋆
            cell64 (topPtr + 8#64) (v0[1]'(by simp [v1])) ⋆
            Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) m2 := by
          rcases v0 with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at v1; done)
          simp only [array64, sep_emp] at hm2c; fperm hm2c
        clear hm2 hm2c
        let topCbs : CBS := ⟨derPtr, derLen⟩
        sym => fstep; fstep; fstep; tactic =>
          rename_i m3 hm3
          have hdom3 : ∀ a, a ∈ m2 ↔ a ∈ m3 := pkder_dom_top_init (topCbs := topCbs) htopCells hm3
          obtain ⟨hDisj3, hNull3fn⟩ := pkder_same_dom_preserves hdom3
          have hNull3 : x509NullReserved ro m3 := hNull3fn hNull2'
          have hm3c : (Eq (topCbs.At topPtr) ⋆
              Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) m3 := by
            rw [cbs_At_eq_sep (p := topPtr)]; fperm hm3
          refine wpRoInd_sa_cbs_zero hm3c fun seqPtr m4 hm4 hDisj4 hNull4 doneS hdoneS => ?_
          obtain ⟨hNull4', hseqNe⟩ := hNull4 hNull3
          have hfailS : ∀ (m_f : Mem 64),
              parseRsaPublicKeyDer derBs = none →
              (region outPubPtr 528 ⋆ Eq mR ⋆ region seqPtr 16 ⋆ region topPtr 16) m_f →
              doneS (0#32, ()) m_f := fun m_f hpNone hmf => by
            rw [hpNone] at hMatch
            exact hdoneS (0#32, ()) m_f (region outPubPtr 528 ⋆ Eq mR ⋆ region topPtr 16)
              (by fperm hmf) fun mS hmS =>
                hdoneT (0#32, ()) mS (region outPubPtr 528 ⋆ Eq mR) (by fperm hmS)
                  fun mT hmT => by
                    sym => fsteps_nogrp; tactic =>
                      exact sep_mono_r (fun _ heq => heq ▸ hR) hmT
          have hTag30 :
              UInt8.ofBitVec (Arg.var (t := i8) (BitVec.setWidth 8 (48 : BitVec 32))).val =
                0x30 := rfl
          have hfb4 : X509FrameBytesReadable ro m4
              (Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR) derPtr derBs :=
            pkder_frame_extend (fun hd => hDisj4 (hDisj3 (hDisj2 hd))) hfb1
          sym => fstep; tactic =>
            -- 3. bssl_der_get_tlv(&top, 0x30, &seq)
            refine wpRoInd_call_der_get_tlv hDer htopNe hseqNe hd0 hderL (by fperm hm4) hfb4
              (fun hNone => by
                rw [hTag30] at hNone
                have hpNone : parseRsaPublicKeyDer derBs = none := by
                  unfold parseRsaPublicKeyDer; rw [hNone]
                sym => fsteps_nogrp; tactic =>
                  have h1 := cbs_At_to_region (p := topPtr) (by fperm hm4)
                  have h2 := eq_At_to_region_sep (p := outPubPtr) (n := 528) List.length_replicate
                    (by fperm h1)
                  exact hfailS m4 hpNone (by fperm h2))
              (fun seqBs rest0 m5 hSome _ hSum0 _ _ hm5 hdom5 _ hfbSeq => ?_)
            rw [hTag30] at hSome
            obtain ⟨hDisj5, hNull5fn⟩ := pkder_same_dom_preserves hdom5
            have hNull5 : x509NullReserved ro m5 := hNull5fn hNull4'
            cases hrest0 : rest0 with
            | cons r0 rs0 =>
              have hlenNe : BitVec.ofNat 64 rest0.length ≠ 0#64 := by
                intro h; have := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)] at this
                rw [hrest0] at this; simp at this
              have hpNone : parseRsaPublicKeyDer derBs = none := by
                unfold parseRsaPublicKeyDer; rw [hSome, hrest0]
              sym => fsteps_nogrp; tactic =>
                have h1 := cbs_At_to_region (p := topPtr) (by fperm hm5)
                have h2 := cbs_At_to_region (p := seqPtr) (by fperm h1)
                have h3 := eq_At_to_region_sep (p := outPubPtr) (n := 528) List.length_replicate
                  (by fperm h2)
                exact hfailS m5 hpNone (by fperm h3)
            | nil =>
              rw [hrest0] at hSum0 hm5 hfbSeq
              have hlen0 : BitVec.ofNat 64 ([] : List UInt8).length = 0#64 := rfl
              let hdr0 := derBs.length - (seqBs.length + 0)
              obtain ⟨hseqDataNe, hseqFit⟩ := pkder_ptr_add_ne_zero derPtr hdr0 derBs.length hd0
                (by omega) hderFit
              rw [show derBs.length - hdr0 = seqBs.length by omega] at hseqFit
              let seqCbs : CBS := ⟨derPtr + BitVec.ofNat 64 hdr0, BitVec.ofNat 64 seqBs.length⟩
              let topCbs' : CBS := ⟨derPtr + BitVec.ofNat 64 hdr0 + BitVec.ofNat 64 seqBs.length,
                0#64⟩
              sym => fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
                -- 4. Stack allocate CBS n_val, e_val
                refine wpRoInd_sa_cbs_zero hm5 fun nPtr m6 hm6 hDisj6 hNull6 doneN hdoneN => ?_
                obtain ⟨hNull6', hnPtrNe⟩ := hNull6 hNull5
                refine wpRoInd_sa_cbs_zero hm6 fun ePtr m7 hm7 hDisj7 hNull7 doneE hdoneE => ?_
                obtain ⟨hNull7', hePtrNe⟩ := hNull7 hNull6'
                have hfailE : ∀ (m_f : Mem 64), parseRsaPublicKeyDer derBs = none →
                    (region outPubPtr 528 ⋆ Eq mR ⋆ region ePtr 16 ⋆ region nPtr 16 ⋆
                      region seqPtr 16 ⋆ region topPtr 16) m_f →
                    doneE (0#32, ()) m_f := fun m_f hpNone hmf =>
                  hdoneE (0#32, ()) m_f
                    (region outPubPtr 528 ⋆ Eq mR ⋆ region nPtr 16 ⋆ region seqPtr 16 ⋆
                      region topPtr 16) (by fperm hmf) fun mE hmE =>
                    hdoneN (0#32, ()) mE
                      (region outPubPtr 528 ⋆ Eq mR ⋆ region seqPtr 16 ⋆ region topPtr 16)
                      (by fperm hmE) fun mN hmN => hfailS mN hpNone (by fperm hmN)
                let Ruint1 := region ePtr 16 ⋆ Eq (topCbs'.At topPtr) ⋆
                  Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR
                have hfb7 : RsaFrameBytesReadable ro m7 Ruint1 seqCbs.data seqBs := by
                  have h1 := pkder_frame_extend (P := region ePtr 16 ⋆ Eq (topCbs'.At topPtr))
                    (fun hd => hDisj7 (hDisj6 hd)) hfbSeq
                  exact by rcases h1 with hram | hro
                           · left; intro mr hmr
                             exact hram mr (by dsimp only [Ruint1] at hmr; fperm hmr)
                           · exact Or.inr hro
                -- 5. bssl_rsa_parse_der_uint_bytes(&seq, &n_val)
                refine rsa_wpRoInd_call_has (hint := .auto) hUint
                  (fun r m8 =>
                    match parseDerUintBytes seqBs with
                    | none => r.1 = 0#32 ∧ (region seqPtr 16 ⋆ region nPtr 16 ⋆ Ruint1) m8
                    | some (nBytes, seq1Bs) =>
                      let hdrN := seqBs.length - seq1Bs.length - nBytes.length
                      let nCbs : CBS := ⟨seqCbs.data + BitVec.ofNat 64 hdrN,
                        BitVec.ofNat 64 nBytes.length⟩
                      let seq1Cbs : CBS := ⟨seqCbs.data + BitVec.ofNat 64
                        (seqBs.length - seq1Bs.length), BitVec.ofNat 64 seq1Bs.length⟩
                      r.1 = 1#32 ∧ (Eq (seq1Cbs.At seqPtr) ⋆ Eq (nCbs.At nPtr) ⋆ Ruint1) m8 ∧
                      (∀ a, a ∈ m7 ↔ a ∈ m8))
                  (by
                    dsimp only [bsslRsaParseDerUintBytesSpec, vals, Arg.val]
                    rw [ite_eq_right (by intro h; rcases h with h | h; exact hseqNe h
                                         exact hnPtrNe h)]
                    refine ⟨seqCbs, seqBs, Ruint1, ⟨rfl, by omega⟩, hseqDataNe, hNull7',
                      by dsimp only [Ruint1, topCbs', seqCbs]; fperm hm7, hfb7, ?_⟩
                    cases hp1 : parseDerUintBytes seqBs with
                    | none => exact fun _ h => ⟨rfl, h⟩
                    | some p1 =>
                      rcases p1 with ⟨nBytes, seq1Bs⟩
                      intro m8 hm8
                      exact ⟨rfl, hm8, pkder_dom_uint_call (c1 := seqCbs) (R := Ruint1)
                        pkder_dom_ruint1 (by dsimp only [Ruint1, topCbs', seqCbs]; fperm hm7)
                        hm8⟩)
                  fun ⟨rc1, ⟨⟩⟩ m8 hpost1 => by
                    cases hp1 : parseDerUintBytes seqBs with
                    | none =>
                      rw [hp1] at hpost1; rcases hpost1 with ⟨rfl, hm8⟩
                      have hpNone : parseRsaPublicKeyDer derBs = none := by
                        unfold parseRsaPublicKeyDer; simp only [hSome, hrest0, hp1]
                      sym => fsteps_nogrp; tactic =>
                        have h1 := cbs_At_to_region (p := topPtr)
                          (by dsimp only [Ruint1] at hm8; fperm hm8)
                        have h2 := eq_At_to_region_sep (p := outPubPtr) (n := 528)
                          List.length_replicate (by fperm h1)
                        exact hfailE m8 hpNone (by fperm h2)
                    | some p1 =>
                      rcases p1 with ⟨nBytes, seq1Bs⟩
                      rw [hp1] at hpost1; rcases hpost1 with ⟨rfl, hm8, hdom78⟩
                      obtain ⟨hDisj8, hNull8fn⟩ := pkder_same_dom_preserves hdom78
                      have hNull8 : x509NullReserved ro m8 := hNull8fn hNull7'
                      obtain ⟨hsum1, hnSlice, hseq1Slice⟩ := parseDerUintBytes_slice hp1
                      let hdrN := seqBs.length - seq1Bs.length - nBytes.length
                      let nCbs : CBS := ⟨seqCbs.data + BitVec.ofNat 64 hdrN,
                        BitVec.ofNat 64 nBytes.length⟩
                      let seq1Cbs : CBS := ⟨seqCbs.data + BitVec.ofNat 64
                        (seqBs.length - seq1Bs.length), BitVec.ofNat 64 seq1Bs.length⟩
                      obtain ⟨hnDataNe, hnFit⟩ := pkder_ptr_add_ne_zero seqCbs.data hdrN
                        seqBs.length hseqDataNe (by omega) hseqFit
                      obtain ⟨hseq1DataNe, hseq1Fit⟩ := pkder_ptr_add_ne_zero seqCbs.data
                        (seqBs.length - seq1Bs.length) seqBs.length hseqDataNe (by omega) hseqFit
                      rw [show seqBs.length - (seqBs.length - seq1Bs.length) = seq1Bs.length by
                        omega] at hseq1Fit
                      let Ruint2 := Eq (nCbs.At nPtr) ⋆ Eq (topCbs'.At topPtr) ⋆
                        Eq ((List.replicate 528 (0 : UInt8)).At outPubPtr) ⋆ Eq mR
                      have hfb8 : RsaFrameBytesReadable ro m8 Ruint2 seq1Cbs.data seq1Bs := by
                        have hs := pkder_frame_slice (off := seqBs.length - seq1Bs.length)
                          (len := seq1Bs.length) (fun hd => hDisj8 (hDisj7 (hDisj6 hd))) hfbSeq
                          (by omega) (by omega)
                        rw [List.take_of_length_le (by rw [List.length_drop]; omega),
                          ← hseq1Slice] at hs
                        have he := pkder_frame_extend
                          (P := Eq (nCbs.At nPtr) ⋆ Eq (topCbs'.At topPtr)) (fun hd => hd) hs
                        exact by rcases he with hram | hro
                                 · left; intro mr hmr
                                   exact hram mr (by dsimp only [Ruint2] at hmr; fperm hmr)
                                 · exact Or.inr hro
                      sym => fsteps_nogrp; tactic =>
                        -- 6. bssl_rsa_parse_der_uint_bytes(&seq, &e_val)
                        refine rsa_wpRoInd_call_has (hint := .auto) hUint
                          (fun r m9 =>
                            match parseDerUintBytes seq1Bs with
                            | none => r.1 = 0#32 ∧ (region seqPtr 16 ⋆ region ePtr 16 ⋆ Ruint2) m9
                            | some (eBytes, rest2) =>
                              let hdrE := seq1Bs.length - rest2.length - eBytes.length
                              let eCbs : CBS := ⟨seq1Cbs.data + BitVec.ofNat 64 hdrE,
                                BitVec.ofNat 64 eBytes.length⟩
                              let seq2Cbs : CBS := ⟨seq1Cbs.data + BitVec.ofNat 64
                                (seq1Bs.length - rest2.length), BitVec.ofNat 64 rest2.length⟩
                              r.1 = 1#32 ∧
                              (Eq (seq2Cbs.At seqPtr) ⋆ Eq (eCbs.At ePtr) ⋆ Ruint2) m9 ∧
                              (∀ a, a ∈ m8 ↔ a ∈ m9))
                          (by
                            dsimp only [bsslRsaParseDerUintBytesSpec, vals, Arg.val]
                            rw [ite_eq_right (by intro h; rcases h with h | h; exact hseqNe h
                                                 exact hePtrNe h)]
                            refine ⟨seq1Cbs, seq1Bs, Ruint2, ⟨rfl, by omega⟩, hseq1DataNe, hNull8,
                              by dsimp only [Ruint2, Ruint1] at hm8 ⊢; fperm hm8, hfb8, ?_⟩
                            cases hp2 : parseDerUintBytes seq1Bs with
                            | none => exact fun _ h => ⟨rfl, h⟩
                            | some p2 =>
                              rcases p2 with ⟨eBytes, rest2⟩
                              intro m9 hm9
                              exact ⟨rfl, hm9, pkder_dom_uint_call (c1 := seq1Cbs) (R := Ruint2)
                                pkder_dom_ruint2
                                (by dsimp only [Ruint2, Ruint1] at hm8 ⊢; fperm hm8) hm9⟩)
                          fun ⟨rc2, ⟨⟩⟩ m9 hpost2 => by
                            cases hp2 : parseDerUintBytes seq1Bs with
                            | none =>
                              rw [hp2] at hpost2; rcases hpost2 with ⟨rfl, hm9⟩
                              have hpNone : parseRsaPublicKeyDer derBs = none := by
                                unfold parseRsaPublicKeyDer; simp only [hSome, hrest0, hp1, hp2]
                              sym => fsteps_nogrp; tactic =>
                                have h1 := cbs_At_to_region (p := nPtr)
                                  (by dsimp only [Ruint2] at hm9; fperm hm9)
                                have h2 := cbs_At_to_region (p := topPtr) (by fperm h1)
                                have h3 := eq_At_to_region_sep (p := outPubPtr) (n := 528)
                                  List.length_replicate (by fperm h2)
                                exact hfailE m9 hpNone (by fperm h3)
                            | some p2 =>
                              rcases p2 with ⟨eBytes, rest2⟩
                              rw [hp2] at hpost2; rcases hpost2 with ⟨rfl, hm9, hdom89⟩
                              dsimp only [Ruint2] at hm9
                              obtain ⟨hDisj9, _⟩ := pkder_same_dom_preserves hdom89
                              obtain ⟨hsum2, heSlice, _⟩ := parseDerUintBytes_slice hp2
                              let hdrE := seq1Bs.length - rest2.length - eBytes.length
                              let eCbs : CBS := ⟨seq1Cbs.data + BitVec.ofNat 64 hdrE,
                                BitVec.ofNat 64 eBytes.length⟩
                              let seq2Cbs : CBS := ⟨seq1Cbs.data + BitVec.ofNat 64
                                (seq1Bs.length - rest2.length), BitVec.ofNat 64 rest2.length⟩
                              have hfail9 : parseRsaPublicKeyDer derBs = none →
                                  doneE (0#32, ()) m9 := fun hpNone => by
                                have h1 := cbs_At_to_region (p := seqPtr) (by fperm hm9)
                                have h2 := cbs_At_to_region (p := ePtr) (by fperm h1)
                                have h3 := cbs_At_to_region (p := nPtr) (by fperm h2)
                                have h4 := cbs_At_to_region (p := topPtr) (by fperm h3)
                                have h5 := eq_At_to_region_sep (p := outPubPtr) (n := 528)
                                  List.length_replicate (by fperm h4)
                                exact hfailE m9 hpNone (by fperm h5)
                              cases hrest2 : rest2 with
                              | cons r2 rs2 =>
                                have hlenNe : BitVec.ofNat 64 rest2.length ≠ 0#64 := by
                                  intro h; have := congrArg BitVec.toNat h
                                  rw [BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : rest2.length < 2 ^ 64)] at this
                                  rw [hrest2] at this; simp at this
                                have hpNone : parseRsaPublicKeyDer derBs = none := by
                                  unfold parseRsaPublicKeyDer
                                  simp only [hSome, hrest0, hp1, hp2, hrest2]
                                sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                              | nil =>
                                have hlen02 : BitVec.ofNat 64 rest2.length = 0#64 := by
                                  rw [hrest2]; rfl
                                have hdisjAll : m.inter ro.mem = ∅ → m9.inter ro.mem = ∅ :=
                                  fun hd => hDisj9 (hDisj8 (hDisj7 (hDisj6 (hDisj5 (hDisj4 (hDisj3
                                    (hDisj2 (hDisj1 hd))))))))
                                obtain ⟨hfbN9, hrN9, hrE9⟩ := pkder_extract_ne_readable
                                  (by rwa [hrest0] at hSome) (by simpa [hrest0] using hSum0) hsum1
                                  hnSlice hseq1Slice (by rw [hrest2] at hsum2; simpa using hsum2)
                                  (by omega)
                                  (by rw [hrest2] at heSlice; simpa using heSlice) hR hdisjAll
                                  hrDer (by fperm hm9 : (_ ⋆ Eq mR) m9)
                                change X509FrameBytesReadable ro m9 (Eq mR) nCbs.data nBytes
                                  at hfbN9
                                change BytesReadable ro m9 nCbs.data nBytes at hrN9
                                have hrE9' : BytesReadable ro m9 eCbs.data eBytes := by
                                  dsimp only [eCbs, hdrE, seq1Cbs]; rw [hrest2]; exact hrE9
                                cases hnBs : nBytes with
                                | nil =>
                                  have hpNone : parseRsaPublicKeyDer derBs = none := by
                                    unfold parseRsaPublicKeyDer
                                    simp only [hSome, hrest0, hp1, hp2, hrest2, hnBs]
                                  have hn0 : BitVec.ofNat 64 nBytes.length = 0#64 := by
                                    rw [hnBs]; rfl
                                  sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                | cons topByte nTail =>
                                  have hnPos : 0 < nBytes.length := by rw [hnBs]; simp
                                  have hnLenBv : (BitVec.ofNat 64 nBytes.length).toNat =
                                      nBytes.length := by
                                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                  have hnNe0 : BitVec.ofNat 64 nBytes.length ≠ 0#64 := fun h => by
                                    have := congrArg BitVec.toNat h; rw [hnLenBv] at this
                                    change nBytes.length = 0 at this; omega
                                  by_cases hnGt512 : 512 < nBytes.length
                                  · have hpNone : parseRsaPublicKeyDer derBs = none := by
                                      unfold parseRsaPublicKeyDer
                                      simp only [hSome, hrest0, hp1, hp2, hrest2, hnBs]
                                      have : rsaMaxBytes = 512 := rfl
                                      rw [hnBs] at hnGt512
                                      have hgt' : 512 < nTail.length + 1 := by
                                        simp at hnGt512; omega
                                      simp [this, hgt']
                                    sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                  · have hnLe512 : nBytes.length ≤ 512 := by omega
                                    have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by
                                      decide
                                    have hldTop : loadVal (roLoadMem ro.mem m9) i8
                                        (nCbs.data + 0#64) = some topByte.toBitVec := by
                                      have h := load_byte_of_bytesReadable hrN9 hnPos (by omega)
                                      simpa [hnBs] using h
                                    sym => fsteps_nogrp; tactic =>
                                      refine ⟨topByte.toBitVec, by rwa [hsext0], ?_⟩
                                      by_cases htop0 : topByte = 0
                                      · subst htop0
                                        have hpNone : parseRsaPublicKeyDer derBs = none := by
                                          unfold parseRsaPublicKeyDer
                                          simp only [hSome, hrest0, hp1, hp2, hrest2, hnBs]; simp
                                        sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                      · have htopNe32 : BitVec.setWidth 32 topByte.toBitVec ≠
                                            0#32 := (bv8_zext32_ne_zero _).mpr fun h =>
                                              htop0 (UInt8.toBitVec_inj.mp h)
                                        sym => fsteps_nogrp; tactic =>
                                          refine pkder_bitlen_loop_wp htop0 fun topBits htbEq => ?_
                                          let nBitsN := nTail.length * 8 + u8BitLen topByte
                                          obtain ⟨hnbEq, hnlEqFn⟩ := pkder_n_bitlen_arith topByte
                                            nTail topBits htop0 (by rwa [← hnBs]) htbEq
                                          rw [← hnBs] at hnbEq hnlEqFn
                                          by_cases hnbBad : nBitsN < 2048 ∨ 4096 < nBitsN
                                          · have hpNone := pkder_parse_spec_none_nb
                                              (by rwa [hrest0] at hSome) (by rwa [hnBs] at hp1)
                                              (by rwa [hrest2] at hp2) (by rwa [← hnBs]) htop0
                                              hnbBad
                                            rcases hnbBad with hlo | hhi
                                            · sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                            · sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                          · have hnbRange : 2048 ≤ nBitsN ∧ nBitsN ≤ 4096 :=
                                              by omega
                                            have heLenBv : (BitVec.ofNat 64 eBytes.length).toNat =
                                                eBytes.length := by
                                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                            by_cases heBad : eBytes.length = 0 ∨ 4 < eBytes.length
                                            · have hpNone := pkder_parse_spec_none_e
                                                (by rwa [hrest0] at hSome) (by rwa [hnBs] at hp1)
                                                (by rwa [hrest2] at hp2) (by rwa [← hnBs]) htop0
                                                heBad
                                              rcases heBad with he0 | heGt4
                                              · have heBv0 : BitVec.ofNat 64 eBytes.length = 0#64 :=
                                                  by rw [he0]
                                                sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                              · have heNe0 : BitVec.ofNat 64 eBytes.length ≠ 0#64 :=
                                                  fun h => by
                                                    have := congrArg BitVec.toNat h
                                                    rw [heLenBv] at this
                                                    change eBytes.length = 0 at this; omega
                                                sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                                            · have heRange : 1 ≤ eBytes.length ∧ eBytes.length ≤ 4
                                                := by omega
                                              have heNe0 : BitVec.ofNat 64 eBytes.length ≠ 0#64 :=
                                                fun h => by
                                                  have := congrArg BitVec.toNat h
                                                  rw [heLenBv] at this
                                                  change eBytes.length = 0 at this; omega
                                              let nLimbsN := (nBitsN + 63) / 64
                                              let nBitsBv := BitVec.setWidth 32
                                                ((BitVec.ofNat 64 nBytes.length -
                                                  (1 : BitVec 64)) <<<
                                                  ((BitVec.signExtend 64 (3 : BitVec 32)).toNat %
                                                    64)) + topBits
                                              let nLimbsBv := (nBitsBv + (63 : BitVec 32)) >>>
                                                ((6 : BitVec 32).toNat % 32)
                                              have hnlEq : nLimbsBv.toNat = nLimbsN :=
                                                hnlEqFn hnbRange
                                              have hparseForm := pkder_parse_spec_valid
                                                (by rwa [hrest0] at hSome) (by rwa [hnBs] at hp1)
                                                (by rwa [hrest2] at hp2) (by rwa [← hnBs]) htop0
                                                heRange
                                              sym => fsteps_nogrp; tactic =>
                                                refine pkder_parse_e_loop_wp heRange rfl
                                                  (by fperm hm9) hrE9' fun eNum heNumEq => ?_
                                                exact pkder_populate_and_check_wp (nCbs := nCbs)
                                                  hB2L hChk hZero
                                                  ho0 htop0 hnDataNe hnbRange heRange
                                                  (by simp only [nCbs, hnBs]) hnbEq hnlEq
                                                  heNumEq (by fperm hm9)
                                                  (by rw [← hnBs]; exact hfbN9)
                                                  (fun m11 nLimbsFull hfullL hv hproj hvalT
                                                      hm11 => by
                                                    rw [hparseForm] at hMatch; dsimp only at hMatch
                                                    rw [hvalT] at hMatch
                                                    simp only [↓reduceIte] at hMatch
                                                    let Ppub := BsslRsaPubKeyMem nLimbsFull eNum
                                                      nBitsBv nLimbsBv outPubPtr
                                                    exact hdoneE (1#32, ()) m11
                                                      (Ppub ⋆ Eq mR ⋆ region nPtr 16 ⋆
                                                        region seqPtr 16 ⋆ region topPtr 16)
                                                      (by dsimp only [Ppub, nBitsBv, nLimbsBv, nCbs]
                                                            at hm11 ⊢; fperm hm11)
                                                      fun mE hmE => hdoneN (1#32, ()) mE
                                                        (Ppub ⋆ Eq mR ⋆ region seqPtr 16 ⋆
                                                          region topPtr 16)
                                                        (by fperm hmE) fun mN hmN =>
                                                        hdoneS (1#32, ()) mN
                                                          (Ppub ⋆ Eq mR ⋆ region topPtr 16)
                                                          (by fperm hmN) fun mS hmS =>
                                                          hdoneT (1#32, ()) mS (Ppub ⋆ Eq mR)
                                                            (by fperm hmS) fun mT hmT => by
                                                              sym => fsteps_nogrp; tactic =>
                                                                exact hMatch mT nLimbsFull eNum
                                                                  nBitsBv nLimbsBv hfullL hv hproj
                                                                  (sep_mono_r (fun _ heq =>
                                                                    heq ▸ hR) hmT))
                                                  fun m13 hvalF hm13 =>
                                                    hfailE m13 (by
                                                      rw [hparseForm]; dsimp only
                                                      rw [hvalF]; rfl) hm13

#assert_std3 bssl_rsa_parse_public_key_der_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
