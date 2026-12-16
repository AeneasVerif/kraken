/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `cw_gen_keypair` (`Proofs.Ssl.HandshakeClient.cw_gen_keypair`)

Proves `cw_gen_keypair` against `cwGenKeypairSpec` for both NIST P-256 (`0x0017`, with SEC1
uncompressed `0x04` check & scalar clamp fallback) and X25519 (`X25519_public_from_private`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem clientBeBytesToNat_foldl (bs : List UInt8) (acc : Nat) :
    bs.foldl (fun a b => a * 256 + b.toNat) acc =
      acc * 256 ^ bs.length + bs.foldl (fun a b => a * 256 + b.toNat) 0 := by
  induction bs generalizing acc with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 256 + b.toNat), ih b.toNat]
    have hpow : 256 ^ (tl.length + 1) = 256 * 256 ^ tl.length := by rw [Nat.pow_succ]; omega
    rw [hpow, Nat.add_mul, Nat.mul_assoc]; omega

private theorem clientBeBytesToNat_eq_bigEndian32 (bs : List UInt8) :
    clientBeBytesToNat bs = P256Ecc.bigEndian32 bs := by
  unfold clientBeBytesToNat P256Ecc.bigEndian32
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.foldl_cons, List.reverse_cons, Nat.zero_mul, Nat.zero_add]
    rw [clientBeBytesToNat_foldl tl b.toNat, ih, littleEndian_append]
    simp [littleEndian, List.length_reverse]; rw [Nat.add_comm]
    congr 1; rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide, Nat.mul_comm]

private theorem clientNatToBEBytes_eq_decodeBytesAux_rev (n : Nat) :
    ∀ k : Nat, clientNatToBEBytes n k = (decodeBytesAux n k).reverse
  | 0 => rfl
  | k + 1 => by
    simp only [clientNatToBEBytes, decodeBytesAux, List.reverse_cons]
    rw [clientNatToBEBytes_eq_decodeBytesAux_rev (n / 256) k]

private theorem p256KeygenSec1Pure_eq_spec (sBs : List UInt8) :
    p256KeygenSec1Pure sBs = P256Ecc.p256KeygenSec1Spec sBs := by
  unfold p256KeygenSec1Pure P256Ecc.p256KeygenSec1Spec
  by_cases hL : sBs.length = 32
  · simp only [hL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rw [clientBeBytesToNat_eq_bigEndian32]
    unfold P256Ecc.p256ScalarMulChecked P256Ecc.sec1EncodeUncompressed P256Ecc.encodeBE32
    have hOn : P256Ecc.p256OnCurveB P256Ecc.Gx P256Ecc.Gy = true := by decide
    have hVal : P256Ecc.p256ScalarValid (P256Ecc.bigEndian32 sBs) =
        decide (1 ≤ P256Ecc.bigEndian32 sBs ∧ P256Ecc.bigEndian32 sBs < P256Ecc.n256) := by
      unfold P256Ecc.p256ScalarValid; simp
    rw [hOn, Bool.and_true, hVal]
    by_cases hd : 1 ≤ P256Ecc.bigEndian32 sBs ∧ P256Ecc.bigEndian32 sBs < P256Ecc.n256
    · simp only [hd]
      change (if (P256Ecc.jacScalarMul (P256Ecc.bigEndian32 sBs)
            (P256Ecc.JacPt.ofAff (.pt P256Ecc.Gx P256Ecc.Gy))).Z ≠ 0 then _ else none) =
        match (if (P256Ecc.jacScalarMul (P256Ecc.bigEndian32 sBs)
            (P256Ecc.JacPt.ofAff (.pt P256Ecc.Gx P256Ecc.Gy))).Z != 0 then
          some (P256Ecc.jacToAffPair (P256Ecc.jacScalarMul (P256Ecc.bigEndian32 sBs)
            (P256Ecc.JacPt.ofAff (.pt P256Ecc.Gx P256Ecc.Gy)))) else none) with
        | some (ox, oy) =>
          some (0x04 :: (decodeBytesAux ox 32).reverse ++ (decodeBytesAux oy 32).reverse)
        | none => none
      by_cases hz : (P256Ecc.jacScalarMul (P256Ecc.bigEndian32 sBs)
          (P256Ecc.JacPt.ofAff (.pt P256Ecc.Gx P256Ecc.Gy))).Z = 0
      · simp [hz]
      · simp only [hz, not_false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
        rw [clientNatToBEBytes_eq_decodeBytesAux_rev _ 32,
          clientNatToBEBytes_eq_decodeBytesAux_rev _ 32]; rfl
    · simp [hd]
  · simp [hL]

private theorem c0ArrFromBytes_replicate_zero_65 :
    c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 (List.replicate 65 0) = c0ArrZero 65 := by
  decide

private theorem littleEndian_base9 : littleEndian (9 :: List.replicate 31 0) = 9 := by
  decide

private theorem hs_focus_priv_pubP (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_public_p256).At (hsPtr + 2464#64)) ⋆
      (Eq ((hs.toBytes.drop 2529).At (hsPtr + 2464#64 + 65#64)) ⋆
        Eq (((hs.toBytes.drop 2136).take 328).At (hsPtr + 2104#64 + 32#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m := by
  have h1 := hs_sub_focus hsPtr hs 2104 32 (c0ArrToByteList hs.ecdhe_private) R m (by decide)
    (SSL_HANDSHAKE.slice_ecdhe_private hs) hm
  have hdropL : (hs.toBytes.drop 2136).length = 616 := by
    rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]
  have h2 := sep_slice_focus (hsPtr + 2104#64 + 32#64) (hs.toBytes.drop 2136) 616 328 65
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R) m hdropL (by decide) (by decide) (by fperm h1)
  have haddr1 : hsPtr + 2104#64 + 32#64 + BitVec.ofNat 64 328 = hsPtr + 2464#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hslP : ((hs.toBytes.drop 2136).drop 328).take 65 = c0ArrToByteList hs.ecdhe_public_p256 := by
    rw [List.drop_drop]; exact SSL_HANDSHAKE.slice_ecdhe_public_p256 hs
  have hdrop2 : (hs.toBytes.drop 2136).drop (328 + 65) = hs.toBytes.drop 2529 := by
    rw [List.drop_drop]
  rw [haddr1, hslP, hdrop2] at h2
  fperm h2

private theorem hs_unfocus_priv_pubP (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (pubBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hpubL : pubBs.length = 65)
    (hm : (Eq (pubBs.At (hsPtr + 2464#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      (Eq ((hs.toBytes.drop 2529).At (hsPtr + 2464#64 + 65#64)) ⋆
        Eq (((hs.toBytes.drop 2136).take 328).At (hsPtr + 2104#64 + 32#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m) :
    let pubP := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pubBs
    (Eq ((hs.set_ecdhe_public_p256 pubP).At hsPtr) ⋆ R) m := by
  intro pubP
  have hdropL : (hs.toBytes.drop 2136).length = 616 := by
    rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]
  have haddr1 : hsPtr + 2104#64 + 32#64 + BitVec.ofNat 64 328 = hsPtr + 2464#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hdrop2 : (hs.toBytes.drop 2136).drop (328 + 65) = hs.toBytes.drop 2529 := by
    rw [List.drop_drop]
  have hu2 := slice_unfocus (hsPtr + 2104#64 + 32#64) (hs.toBytes.drop 2136) pubBs 616 328 65
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R) m hdropL hpubL (by decide) (by decide)
    (by rw [haddr1, hdrop2]; fperm hm)
  have hmidL : ((hs.toBytes.drop 2136).take 328 ++ pubBs ++
      (hs.toBytes.drop 2136).drop (328 + 65)).length = 616 :=
    slice_update_len _ pubBs 616 328 65 hdropL hpubL (by decide)
  have hu1 := slice_unfocus hsPtr hs.toBytes
    (c0ArrToByteList hs.ecdhe_private ++ ((hs.toBytes.drop 2136).take 328 ++ pubBs ++
      (hs.toBytes.drop 2136).drop (328 + 65))) 2752 2104 648 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by rw [List.length_append, c0ArrToByteList_length, hmidL])
    (by decide) (by decide) (by
      have hdrop0 : hs.toBytes.drop (2104 + 648) = [] :=
        List.drop_eq_nil_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
      have hsp := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private)
        ((hs.toBytes.drop 2136).take 328 ++ pubBs ++ (hs.toBytes.drop 2136).drop (328 + 65))
        (hsPtr + 2104#64) (by rw [c0ArrToByteList_length, hmidL]; decide)
      rw [c0ArrToByteList_length] at hsp
      rw [hdrop0, list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep, hsp]; fperm hu2)
  have heq : hs.toBytes.take 2104 ++
      (c0ArrToByteList hs.ecdhe_private ++ ((hs.toBytes.drop 2136).take 328 ++ pubBs ++
        (hs.toBytes.drop 2136).drop (328 + 65))) ++ hs.toBytes.drop (2104 + 648) =
      (hs.set_ecdhe_public_p256 pubP).toBytes := by
    rw [← SSL_HANDSHAKE.set_ecdhe_public_p256_toBytes hs pubP]
    have hpubEq : c0ArrToBytes (c0ScalarToBytes 1 8) pubP = pubBs :=
      c0ArrToByteList_fromBytes 65 pubBs hpubL
    rw [hpubEq, List.drop_drop,
      show hs.toBytes.drop (2104 + 648) = [] from
        List.drop_eq_nil_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; decide),
      List.append_nil,
      show c0ArrToByteList hs.ecdhe_private = (hs.toBytes.drop 2104).take 32 from
        (SSL_HANDSHAKE.slice_ecdhe_private hs).symm]
    have hpre : hs.toBytes.take 2464 = hs.toBytes.take 2104 ++
        ((hs.toBytes.drop 2104).take 32 ++ (hs.toBytes.drop 2136).take 328) := by
      have h1 : hs.toBytes.take 2464 = hs.toBytes.take 2104 ++ (hs.toBytes.drop 2104).take 360 := by
        have := List.take_append_drop 2104 (hs.toBytes.take 2464)
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at this
        exact this.symm
      have h2 : (hs.toBytes.drop 2104).take 360 =
          (hs.toBytes.drop 2104).take 32 ++ (hs.toBytes.drop 2136).take 328 := by
        have := List.take_append_drop 32 ((hs.toBytes.drop 2104).take 360)
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop] at this
        exact this.symm
      rw [h1, h2]
    rw [hpre]; simp only [List.append_assoc]
  rwa [heq] at hu1

private theorem hs_focus_priv_pubX (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_public).At (hsPtr + 2136#64)) ⋆
      (Eq ((hs.toBytes.drop 2168).At (hsPtr + 2104#64 + 64#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m := by
  have h1 := sep_slice_focus hsPtr hs.toBytes 2752 2104 64 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  have h64 : (hs.toBytes.drop 2104).take 64 =
      c0ArrToByteList hs.ecdhe_private ++ c0ArrToByteList hs.ecdhe_public := by
    have := (List.take_append_drop 32 ((hs.toBytes.drop 2104).take 64)).symm
    rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take, List.drop_drop,
      SSL_HANDSHAKE.slice_ecdhe_private hs, SSL_HANDSHAKE.slice_ecdhe_public hs] at this
    exact this
  rw [h64, Mem.At_append_sep _ _ (hsPtr + 2104#64)
    (by rw [c0ArrToByteList_length, c0ArrToByteList_length]; decide),
    c0ArrToByteList_length, show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by
      rw [BitVec.add_assoc]; rfl] at h1
  fperm h1

private theorem hs_unfocus_priv_pubX (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (pubBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hpubL : pubBs.length = 32)
    (hm : (Eq (pubBs.At (hsPtr + 2136#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      (Eq ((hs.toBytes.drop 2168).At (hsPtr + 2104#64 + 64#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m) :
    let pubX := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pubBs
    (Eq ((hs.set_ecdhe_public pubX).At hsPtr) ⋆ R) m := by
  intro pubX
  have hsp := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private) pubBs (hsPtr + 2104#64)
    (by rw [c0ArrToByteList_length, hpubL]; decide)
  rw [c0ArrToByteList_length,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu := slice_unfocus hsPtr hs.toBytes (c0ArrToByteList hs.ecdhe_private ++ pubBs)
    2752 2104 64 R m (SSL_HANDSHAKE.toBytes_length hs)
    (by rw [List.length_append, c0ArrToByteList_length, hpubL]) (by decide) (by decide)
    (by rw [hsp]; fperm hm)
  have heq : hs.toBytes.take 2104 ++ (c0ArrToByteList hs.ecdhe_private ++ pubBs) ++
      hs.toBytes.drop (2104 + 64) = (hs.set_ecdhe_public pubX).toBytes := by
    rw [← SSL_HANDSHAKE.set_ecdhe_public_toBytes hs pubX]
    have hpubEq : c0ArrToBytes (c0ScalarToBytes 1 8) pubX = pubBs :=
      c0ArrToByteList_fromBytes 32 pubBs hpubL
    rw [hpubEq, show c0ArrToByteList hs.ecdhe_private =
      (hs.toBytes.drop 2104).take 32 from (SSL_HANDSHAKE.slice_ecdhe_private hs).symm]
    have hpre : hs.toBytes.take 2136 = hs.toBytes.take 2104 ++ (hs.toBytes.drop 2104).take 32 := by
      have := (List.take_append_drop 2104 (hs.toBytes.take 2136)).symm
      rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at this; exact this
    rw [hpre]; simp only [List.append_assoc]
  rwa [heq] at hu

private theorem bv8_zext32_and_trunc8 (x y : BitVec 8) :
    (BitVec.setWidth 32 x &&& BitVec.setWidth 32 y).setWidth 8 = x &&& y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv8_zext32_or_trunc8 (x y : BitVec 8) :
    (BitVec.setWidth 32 x ||| BitVec.setWidth 32 y).setWidth 8 = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem hs_clamp_priv_toBytes (hs : SSL_HANDSHAKE) :
    let hs1 := hs.set_ecdhe_private (p256ClampPrivate hs.ecdhe_private)
    let b0 := hs.ecdhe_private.get 0 &&& 0x7f#8
    let b31 := hs.ecdhe_private.get 31 ||| 1#8
    let m1 := hs.toBytes.take 2104 ++ Int.toBytes 1 b0.toInt ++ hs.toBytes.drop 2105
    m1.take 2135 ++ Int.toBytes 1 b31.toInt ++ m1.drop 2136 = hs1.toBytes := by
  intro hs1 b0 b31 m1
  have hlen : hs.toBytes.length = 2752 := SSL_HANDSHAKE.toBytes_length hs
  have hm1L : m1.length = 2752 := by
    simp [m1, List.length_take_of_le (by omega : 2104 ≤ hs.toBytes.length),
      Int.toBytes_length, List.length_drop, hlen]
  have h1 : hs1.toBytes = hs.toBytes.take 2104 ++
      c0ArrToByteList (p256ClampPrivate hs.ecdhe_private) ++ hs.toBytes.drop 2136 :=
    (SSL_HANDSHAKE.set_ecdhe_private_toBytes hs _).symm
  have hcl : c0ArrToByteList (p256ClampPrivate hs.ecdhe_private) =
      Int.toBytes 1 b0.toInt ++ ((hs.toBytes.drop 2105).take 30) ++ Int.toBytes 1 b31.toInt := by
    have hpriv : (hs.toBytes.drop 2104).take 32 = c0ArrToByteList hs.ecdhe_private :=
      SSL_HANDSHAKE.slice_ecdhe_private hs
    have hset : ∀ {n : Nat} (a : C0Arr (BitVec 8) n) (idx : Nat) (v : BitVec 8),
        idx < n → c0ArrToByteList (a.set idx v) =
          (c0ArrToByteList a).set idx (UInt8.ofNat v.toNat) := fun {n} a idx v hi => by
      have hc0 : ∀ (l : List (BitVec 8)), l.flatMap (c0ScalarToBytes 1 8) =
          l.map (fun x => UInt8.ofNat x.toNat) := fun l => by
        induction l with
        | nil => rfl
        | cons x tl ih =>
          simp only [List.flatMap_cons, List.map_cons, c0ScalarToBytes, toBytes_1_bv8,
            List.singleton_append, ih]
      simp only [c0ArrToByteList, c0ArrToBytes, C0Arr.set, hc0, List.map_set]
    rw [p256ClampPrivate, hset _ 31 _ (by decide), hset _ 0 _ (by decide)]
    rw [← hpriv]
    have h32L : ((hs.toBytes.drop 2104).take 32).length = 32 :=
      List.length_take_of_le (by rw [List.length_drop, hlen]; decide)
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [List.length_set, h32L])]
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega)]
    have htk0 : ((hs.toBytes.drop 2104).take 32).take 0 = [] := rfl
    have hdr1 : ((hs.toBytes.drop 2104).take 32).drop 1 = (hs.toBytes.drop 2105).take 31 := by
      rw [List.drop_take, List.drop_drop]
    have htk31L : ((hs.toBytes.drop 2105).take 31).length = 31 :=
      List.length_take_of_le (by rw [List.length_drop, hlen]; decide)
    rw [htk0, List.nil_append, hdr1, List.take_succ_cons, List.take_take,
      Nat.min_eq_left (by decide), List.drop_succ_cons,
      List.drop_eq_nil_of_le (by omega : ((hs.toBytes.drop 2105).take 31).length ≤ 31),
      toBytes_1_bv8, toBytes_1_bv8]
    simp [b0, b31]
  rw [h1, hcl]
  have hm1tk : m1.take 2135 = hs.toBytes.take 2104 ++ Int.toBytes 1 b0.toInt ++
      (hs.toBytes.drop 2105).take 30 := by
    dsimp only [m1]
    have hpreL : (hs.toBytes.take 2104 ++ Int.toBytes 1 b0.toInt).length = 2105 := by
      rw [List.length_append, List.length_take_of_le (by omega), Int.toBytes_length]
    rw [List.take_append, List.take_of_length_le (by omega), hpreL]
  have hm1dr : m1.drop 2136 = hs.toBytes.drop 2136 := by
    dsimp only [m1]
    have hpreL : (hs.toBytes.take 2104 ++ Int.toBytes 1 b0.toInt).length = 2105 := by
      rw [List.length_append, List.length_take_of_le (by omega), Int.toBytes_length]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpreL,
      List.drop_drop]
  rw [hm1tk, hm1dr]; simp only [List.append_assoc]

/-- Canonical WP proof for `cw_gen_keypair` against `cwGenKeypairSpec`. -/
public theorem cw_gen_keypair_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hP256 : Γ.Has "p256_keygen_sec1" P256Ecc.p256KeygenSec1Spec_wp)
    (hX25519 : Γ.Has "X25519_public_from_private" X25519.x25519PubFromPrivSpec_wp) :
    ∀ a m Q X, cwGenKeypairSpec a m Q X →
      Func.wpRoInd ro Γ Ψ cw_gen_keypair_body a m Q X := by
  rintro ⟨hsPtr, grp, ⟨⟩⟩ m Q X ⟨hs, R, hm, hQ⟩
  unfold Func.wpRoInd cw_gen_keypair_body
  by_cases hgrp : grp = 0x0017#16
  · rw [ite_eq_left hgrp] at hQ; subst hgrp
    have hf1 := hs_focus_priv_pubP hsPtr hs R m hm
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call
          (vs := (hsPtr + 2104#64, 32#64, hsPtr + 2464#64, 65#64, ()))
          (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (hP256 _ m _ _ ⟨c0ArrToByteList hs.ecdhe_private, c0ArrToByteList hs.ecdhe_public_p256,
            _, by rw [c0ArrToByteList_length]; decide, by rw [c0ArrToByteList_length]; decide,
            by fperm hf1, by rw [c0ArrToByteList_length],
            by rw [c0ArrToByteList_length],
            fun rc1 outBs1 m1 hout1L hrc1 hrc1_1 hrc1_0 _ hm1 => ?_⟩)
        have hlen1 : outBs1.length = 65 := hout1L.trans (c0ArrToByteList_length _)
        let pubP1 := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 outBs1
        have hm1' : (Eq ((hs.set_ecdhe_public_p256 pubP1).At hsPtr) ⋆ R) m1 :=
          hs_unfocus_priv_pubP hsPtr hs outBs1 R m1 hlen1 (by fperm hm1)
        clear hm1 hf1
        rcases hrc1 with rfl | rfl
        · have hSpec1None : p256KeygenSec1Pure (c0ArrToByteList hs.ecdhe_private) = none := by
            rw [p256KeygenSec1Pure_eq_spec]
            exact (hrc1_0 rfl (c0ArrToByteList_length _)).1
          let hs1 := hs.set_ecdhe_public_p256 pubP1
          have hprivEq : hs1.ecdhe_private = hs.ecdhe_private := rfl
          have hclampBytes := hs_clamp_priv_toBytes hs1
          have hpriv0 : (hs1.toBytes.drop 2104).take 1 =
              Int.toBytes 1 (hs1.ecdhe_private.get 0).toInt := by
            have hp := SSL_HANDSHAKE.slice_ecdhe_private hs1
            have h0 : ((hs1.toBytes.drop 2104).take 32).take 1 =
                (c0ArrToByteList hs1.ecdhe_private).take 1 := congrArg (List.take 1) hp
            rw [List.take_take, Nat.min_eq_left (by decide)] at h0
            rw [h0]
            have hL : hs1.ecdhe_private.toList.length = 32 := hs1.ecdhe_private.length_toList
            rcases hxs : hs1.ecdhe_private.toList with _ | ⟨x0, tl⟩
            · simp [hxs] at hL
            · have hx : hs1.ecdhe_private.get 0 = x0 := by simp [C0Arr.get, hxs]
              simp [c0ArrToByteList, c0ArrToBytes, hxs, c0ScalarToBytes, hx]
          have hpriv31 : (hs1.toBytes.drop 2135).take 1 =
              Int.toBytes 1 (hs1.ecdhe_private.get 31).toInt := by
            have hp := SSL_HANDSHAKE.slice_ecdhe_private hs1
            have h31 : ((hs1.toBytes.drop 2104).take 32).drop 31 =
                (c0ArrToByteList hs1.ecdhe_private).drop 31 := congrArg (List.drop 31) hp
            rw [List.drop_take, List.drop_drop] at h31
            rw [h31]
            have hc0 : c0ArrToByteList hs1.ecdhe_private =
                hs1.ecdhe_private.toList.map (fun x => UInt8.ofNat x.toNat) := by
              simp only [c0ArrToByteList, c0ArrToBytes]
              induction hs1.ecdhe_private.toList with
              | nil => rfl
              | cons x tl ih =>
                simp only [List.flatMap_cons, List.map_cons, c0ScalarToBytes, toBytes_1_bv8,
                  List.singleton_append, ih]
            rw [hc0, List.drop_eq_getElem_cons (by simp [hs1.ecdhe_private.length_toList]),
              List.drop_eq_nil_of_le (by simp [hs1.ecdhe_private.length_toList]),
              List.getElem_map, toBytes_1_bv8]
            have h31lt : 31 < hs1.ecdhe_private.toList.length := by
              simp [hs1.ecdhe_private.length_toList]
            have hx : hs1.ecdhe_private.get 31 = hs1.ecdhe_private.toList[31]'h31lt := by
              simp [C0Arr.get, List.getElem?_eq_getElem h31lt]
            rw [hx]
          sym =>
            fsteps; ftactic =>
              rename_i pk1 hpk1_eq _ _ _ _ pk2 hpk2_eq _ hm2
              let hsCl := hs1.set_ecdhe_private (p256ClampPrivate hs1.ecdhe_private)
              have hpk2_eq' : pk2 = hsCl.toBytes := by
                let bsM1 := hs1.toBytes.take 2104 ++
                  Int.toBytes 1 (hs1.ecdhe_private.get 0 &&& 0x7f#8).toInt ++
                  hs1.toBytes.drop 2105
                have hAnd : ((BitVec.setWidth 32 (hs1.ecdhe_private.get 0) &&& 127#32).setWidth 8) =
                    hs1.ecdhe_private.get 0 &&& 0x7f#8 :=
                  bv8_zext32_and_trunc8 _ 0x7f#8
                have hOr : ((BitVec.setWidth 32 (hs1.ecdhe_private.get 31) ||| 1#32).setWidth 8) =
                    hs1.ecdhe_private.get 31 ||| 1#8 :=
                  bv8_zext32_or_trunc8 _ 1#8
                have hld0 : BitVec.ofInt 8 (Int.ofBytes ((hs1.toBytes.drop 2104).take 1)) =
                    hs1.ecdhe_private.get 0 := by
                  rw [hpriv0, BitVec.ofInt_ofBytes_toBytes 8 1 rfl]
                have hld31 : BitVec.ofInt 8 (Int.ofBytes ((bsM1.drop 2135).take 1)) =
                    hs1.ecdhe_private.get 31 := by
                  have hpreL : (hs1.toBytes.take 2104 ++
                      Int.toBytes 1 (hs1.ecdhe_private.get 0 &&& 0x7f#8).toInt).length = 2105 := by
                    rw [List.length_append, List.length_take_of_le
                      (by rw [SSL_HANDSHAKE.toBytes_length]; decide), Int.toBytes_length]
                  dsimp only [bsM1]
                  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                    hpreL, List.drop_drop, hpriv31, BitVec.ofInt_ofBytes_toBytes 8 1 rfl]
                have hpk1_bs : pk1 = bsM1 := by
                  rw [hpk1_eq]; dsimp only [bsM1, hs1]
                  simp (config := { zetaDelta := true }) only [hld0, hAnd]
                have h1 : pk2 = bsM1.take 2135 ++
                    Int.toBytes 1 (hs1.ecdhe_private.get 31 ||| 1#8).toInt ++ bsM1.drop 2136 := by
                  rw [hpk2_eq]
                  simp (config := { zetaDelta := true }) only [hpk1_bs, hld31, hOr]
                exact h1.trans hclampBytes
              have hm2' : (Eq (hsCl.At hsPtr) ⋆ R) _ := hpk2_eq' ▸ hm2
              have hf2 := hs_focus_priv_pubP hsPtr hsCl R _ hm2'
              refine FC.Head.head_wpRoInd_call
                (vs := (hsPtr + 2104#64, 32#64, hsPtr + 2464#64, 65#64, ()))
                (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
                (hP256 _ _ _ _ ⟨c0ArrToByteList hsCl.ecdhe_private,
                  c0ArrToByteList hsCl.ecdhe_public_p256, _,
                  by rw [c0ArrToByteList_length]; decide, by rw [c0ArrToByteList_length]; decide,
                  by fperm hf2, by rw [c0ArrToByteList_length],
                  by rw [c0ArrToByteList_length],
                  fun rc2 outBs2 m3 hout2L hrc2 hrc2_1 hrc2_0 _ hm3 => ?_⟩)
              have hlen2 : outBs2.length = 65 := hout2L.trans (c0ArrToByteList_length _)
              let pubP2 := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 outBs2
              have hm3' : (Eq ((hsCl.set_ecdhe_public_p256 pubP2).At hsPtr) ⋆ R) m3 :=
                hs_unfocus_priv_pubP hsPtr hsCl outBs2 R m3 hlen2 (by fperm hm3)
              have hHsFinal : hsCl.set_ecdhe_public_p256 pubP2 =
                  (hs.set_ecdhe_private (p256ClampPrivate hs.ecdhe_private)).set_ecdhe_public_p256
                    pubP2 := rfl
              rw [hHsFinal] at hm3'
              clear hm3 hf2 hm2'
              rcases hrc2 with rfl | rfl
              · have h2 := hrc2_0 rfl (c0ArrToByteList_length _)
                have hSpec2None :
                    p256KeygenSec1Pure (c0ArrToByteList (p256ClampPrivate hs.ecdhe_private)) =
                      none := by
                  rw [p256KeygenSec1Pure_eq_spec]; exact h2.1
                have hPubZero : pubP2 = c0ArrZero 65 := by
                  dsimp only [pubP2]; rw [h2.2]; exact c0ArrFromBytes_replicate_zero_65
                have hPure : cwGenKeypairP256Pure hs.ecdhe_private =
                    (0#32, p256ClampPrivate hs.ecdhe_private, c0ArrZero 65) := by
                  unfold cwGenKeypairP256Pure; rw [hSpec1None]; dsimp only; rw [hSpec2None]
                rw [hPure] at hQ; dsimp only at hQ; rw [hPubZero] at hm3'
                sym => fsteps; tactic => exact hm3'
              · have hSpec2Some :
                    p256KeygenSec1Pure (c0ArrToByteList (p256ClampPrivate hs.ecdhe_private)) =
                      some outBs2 := by
                  rw [p256KeygenSec1Pure_eq_spec]; exact (hrc2_1.mp rfl).2
                have hPure : cwGenKeypairP256Pure hs.ecdhe_private =
                    (1#32, p256ClampPrivate hs.ecdhe_private, pubP2) := by
                  unfold cwGenKeypairP256Pure; rw [hSpec1None]; dsimp only; rw [hSpec2Some]
                rw [hPure] at hQ; dsimp only at hQ
                sym => fsteps; tactic => exact hm3'
        · have hSpec1Some :
              p256KeygenSec1Pure (c0ArrToByteList hs.ecdhe_private) = some outBs1 := by
            rw [p256KeygenSec1Pure_eq_spec]; exact (hrc1_1.mp rfl).2
          have hPure : cwGenKeypairP256Pure hs.ecdhe_private =
              (1#32, hs.ecdhe_private, pubP1) := by
            unfold cwGenKeypairP256Pure; rw [hSpec1Some]
          rw [hPure] at hQ; dsimp only at hQ
          have hSetEq : (hs.set_ecdhe_private hs.ecdhe_private).set_ecdhe_public_p256 pubP1 =
              hs.set_ecdhe_public_p256 pubP1 := by
            cases hs; rfl
          sym => fsteps; tactic => rw [hSetEq]; exact hm1'
  · rw [ite_eq_right hgrp] at hQ
    have hgrp32 : BitVec.setWidth 32 grp ≠ 23#32 := fun h => hgrp (by
      apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
      rwa [bv_zext_toNat (by decide : 16 ≤ 32)] at this)
    have hfX := hs_focus_priv_pubX hsPtr hs R m hm
    obtain ⟨ss, hssL, hvalS, hssEq⟩ := Curve25519.eq_At_to_array64_littleEndian 4 (by decide)
      (c0ArrToByteList_length hs.ecdhe_private) (p := hsPtr + 2104#64)
    obtain ⟨out0, hout0L, _, hout0Eq⟩ := Curve25519.eq_At_to_array64_littleEndian 4 (by decide)
      (c0ArrToByteList_length hs.ecdhe_public) (p := hsPtr + 2136#64)
    rw [hssEq, hout0Eq] at hfX
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2136#64, hsPtr + 2104#64, ()))
          (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (hX25519 _ m _ _ ⟨ss, out0, _, hssL, hout0L, by fperm hfX,
            fun rs m1 hrsL hvalR _ hm1 => ?_⟩)
        have hAtRs : array64 (hsPtr + 2136#64) rs = Eq ((bytes64 rs).At (hsPtr + 2136#64)) :=
          Curve25519.array64_eq_bytes_pred (hsPtr + 2136#64) rs (by omega)
        have hOutL : (bytes64 rs).length = 32 := by rw [bytes64_length, hrsL]
        have hOutEq : bytes64 rs = x25519PubFromPrivPure (c0ArrToByteList hs.ecdhe_private) := by
          apply encodeBytes_injective; unfold encodeBytes
          rw [hOutL, x25519PubFromPrivPure, X25519.x25519Spec_length,
            LeanQbe.T.Examples.Native.Curve25519Limbs.littleEndian_bytes64, hvalR, hvalS]
          unfold X25519.x25519Spec
          rw [X25519.littleEndian_encodeUCoordinate, littleEndian_base9,
            Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
        rw [hAtRs, ← hssEq] at hm1
        have hm1' : (Eq ((hs.set_ecdhe_public
            (cwGenKeypairX25519Pure hs.ecdhe_private)).At hsPtr) ⋆ R) m1 := by
          have h1 := hs_unfocus_priv_pubX hsPtr hs (bytes64 rs) R m1 hOutL (by fperm hm1)
          rwa [hOutEq] at h1
        clear hm1 hfX
        sym => fsteps; tactic => exact hm1'

#assert_std3 cw_gen_keypair_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
