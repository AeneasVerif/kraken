/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `srv_compute_ecdhe`
(`Proofs.Ssl.Tls13Server.srv_compute_ecdhe`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem p256ScalarMulChecked_eq_srv (d x y : Nat) :
    P256Ecc.p256ScalarMulChecked d x y = srvP256ScalarMulChecked d x y := by
  unfold P256Ecc.p256ScalarMulChecked srvP256ScalarMulChecked
    P256Ecc.p256ScalarValid P256Ecc.p256OnCurveB P256Ecc.jacScalarMul P256Ecc.JacPt.ofAff
  by_cases h : 1 ≤ d ∧ d < P256Ecc.n256 ∧ x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
      P256Ecc.fpSqr y =
        P256Ecc.fpAdd
          (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x) (P256Ecc.fpMul P256Ecc.a256 x))
          P256Ecc.b256
  · simp [h]
  · simp [h]; intro h1 h2 h3 h4 h5; exact absurd ⟨h1, h2, h3, h4, h5⟩ h

private theorem p256KeygenSec1Spec_eq_srv (s : List UInt8) :
    P256Ecc.p256KeygenSec1Spec s = srvP256KeygenSec1 s := by
  unfold P256Ecc.p256KeygenSec1Spec srvP256KeygenSec1 P256Ecc.bigEndian32
    P256Ecc.sec1EncodeUncompressed P256Ecc.encodeBE32
  rw [p256ScalarMulChecked_eq_srv]
  rfl

private theorem p256EcdhSec1Spec_eq_srv (s peer : List UInt8) :
    P256Ecc.p256EcdhSec1Spec s peer = srvP256EcdhSec1 s peer := by
  unfold P256Ecc.p256EcdhSec1Spec srvP256EcdhSec1 P256Ecc.sec1DecodeUncompressed
    P256Ecc.bigEndian32 P256Ecc.encodeBE32
  by_cases hs : (s.length == 32) = true
  · by_cases hp : (peer.length == 65 && peer[0]? == some 0x04) = true
    · have hp1 : (peer.length == 65) = true := (Bool.and_eq_true _ _).mp hp |>.1
      have hp2 : (peer[0]? == some 0x04) = true := (Bool.and_eq_true _ _).mp hp |>.2
      simp only [hs, hp1, hp2, Bool.and_self, ↓reduceIte]
      rw [← p256ScalarMulChecked_eq_srv]
      by_cases hon : P256Ecc.p256OnCurveB
          (Native.littleEndian (peer.tail.take 32).reverse)
          (Native.littleEndian (peer.drop 33).reverse) = true
      · simp [hon]; rfl
      · have honF : P256Ecc.p256OnCurveB
            (Native.littleEndian (peer.tail.take 32).reverse)
            (Native.littleEndian (peer.drop 33).reverse) = false := Bool.eq_false_iff.mpr hon
        simp [honF, P256Ecc.p256ScalarMulChecked]
    · have hpF : (peer.length == 65 && peer[0]? == some 0x04) = false := Bool.eq_false_iff.mpr hp
      simp [hs, hpF]
  · have hsF : (s.length == 32) = false := Bool.eq_false_iff.mpr hs
    simp [hsF]

private theorem c0ArrFromBytes_zero (n : Nat) :
    c0ArrFromBytes (c0ScalarFromBytes 8) 1 n (List.replicate n 0) = c0ArrZero n := by
  rw [← c0ArrToByteList_zero n, c0ArrFromBytes_toByteList]

private theorem srvX25519Ecdh_eq_spec {priv peer : List UInt8}
    (h1 : priv.length = 32) (h2 : peer.length = 32) :
    srvX25519Ecdh priv peer = X25519.x25519EcdhSpec priv peer := by
  unfold srvX25519Ecdh X25519.x25519EcdhSpec X25519.x25519AllZero
  simp [h1, h2]

private theorem encodeUCoordinate_zero_eq :
    X25519.encodeUCoordinate 0 = List.replicate 32 0 := by
  decide

private theorem list_take_split (l : List UInt8) (a b : Nat) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  have h := (List.take_append_drop a (l.take (a + b))).symm
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left] at h
  exact h

private theorem hs_focus_priv_pubP (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_public_p256).At (hsPtr + 2464#64)) ⋆
      (Eq ((hs.toBytes.drop 2529).At (hsPtr + 2529#64)) ⋆
        Eq (((hs.toBytes.drop 2136).take 328).At (hsPtr + 2136#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m := by
  have h1 := sep_slice_focus hsPtr hs.toBytes 2752 2104 32 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_ecdhe_private hs,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at h1
  have hdropL : (hs.toBytes.drop 2136).length = 616 := by
    rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]
  have h2 := sep_slice_focus (hsPtr + 2136#64) (hs.toBytes.drop 2136) 616 328 65
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R) m hdropL (by decide) (by decide) (by fperm h1)
  have hslP : ((hs.toBytes.drop 2136).drop 328).take 65 = c0ArrToByteList hs.ecdhe_public_p256 := by
    rw [List.drop_drop]; exact SSL_HANDSHAKE.slice_ecdhe_public_p256 hs
  rw [hslP, List.drop_drop,
    show hsPtr + 2136#64 + BitVec.ofNat 64 328 = hsPtr + 2464#64 by rw [BitVec.add_assoc]; rfl,
    show hsPtr + 2464#64 + BitVec.ofNat 64 65 = hsPtr + 2529#64 by rw [BitVec.add_assoc]; rfl] at h2
  fperm h2

private theorem hs_unfocus_priv_pubP (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (pubBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hpubL : pubBs.length = 65)
    (hm : (Eq (pubBs.At (hsPtr + 2464#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      (Eq ((hs.toBytes.drop 2529).At (hsPtr + 2529#64)) ⋆
        Eq (((hs.toBytes.drop 2136).take 328).At (hsPtr + 2136#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m) :
    let pubP := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pubBs
    (Eq ((hs.set_ecdhe_public_p256 pubP).At hsPtr) ⋆ R) m := by
  intro pubP
  have hpre : hs.toBytes.take 2464 =
      hs.toBytes.take 2104 ++ (c0ArrToByteList hs.ecdhe_private ++
        (hs.toBytes.drop 2136).take 328) := by
    rw [show (2464 : Nat) = 2104 + 360 from rfl, list_take_split,
      show (360 : Nat) = 32 + 328 from rfl, list_take_split, List.drop_drop,
      SSL_HANDSHAKE.slice_ecdhe_private hs]; rfl
  have h1 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private)
    ((hs.toBytes.drop 2136).take 328) (hsPtr + 2104#64)
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  rw [c0ArrToByteList_length,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 := Mem.At_append_sep (hs.toBytes.take 2104)
    (c0ArrToByteList hs.ecdhe_private ++ (hs.toBytes.drop 2136).take 328) hsPtr
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  rw [List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; decide), ← hpre] at h2
  have hm1 : (Eq (pubBs.At (hsPtr + 2464#64)) ⋆
      (Eq ((hs.toBytes.drop (2464 + 65)).At (hsPtr + 2464#64 + 65#64)) ⋆
      (Eq ((hs.toBytes.take 2464).At hsPtr) ⋆ R))) m := by
    rw [show hsPtr + 2464#64 + 65#64 = hsPtr + 2529#64 by rw [BitVec.add_assoc]; rfl, h2, h1]
    fperm hm
  have hpubEq : c0ArrToBytes (c0ScalarToBytes 1 8) pubP = pubBs :=
    c0ArrToByteList_fromBytes 65 pubBs hpubL
  exact sep_slice_repack hsPtr hs.toBytes pubBs (hs.set_ecdhe_public_p256 pubP).toBytes
    2752 2464 65 R m (SSL_HANDSHAKE.toBytes_length hs) hpubL (by decide) (by decide)
    (by rw [← SSL_HANDSHAKE.set_ecdhe_public_p256_toBytes, hpubEq]) hm1

private theorem hs_focus_p256_ecdh (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((c0ArrToByteList hs.peer_ecdhe_p256).At (hsPtr + 2529#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_shared).At (hsPtr + 2168#64)) ⋆
      (Eq ((hs.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
        Eq (((hs.toBytes.drop 2200).take 329).At (hsPtr + 2200#64)) ⋆
        Eq (((hs.toBytes.drop 2136).take 32).At (hsPtr + 2136#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m := by
  have h1 := sep_slice_focus hsPtr hs.toBytes 2752 2104 96 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  have h96 : (hs.toBytes.drop 2104).take 96 =
      c0ArrToByteList hs.ecdhe_private ++
        ((hs.toBytes.drop 2136).take 32 ++ c0ArrToByteList hs.ecdhe_shared) := by
    rw [show (96 : Nat) = 32 + 64 from rfl, list_take_split, List.drop_drop,
      show (64 : Nat) = 32 + 32 from rfl, list_take_split, List.drop_drop,
      SSL_HANDSHAKE.slice_ecdhe_private hs, SSL_HANDSHAKE.slice_ecdhe_shared hs]; rfl
  have ha1 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private)
    ((hs.toBytes.drop 2136).take 32 ++ c0ArrToByteList hs.ecdhe_shared) (hsPtr + 2104#64)
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  have ha2 := Mem.At_append_sep ((hs.toBytes.drop 2136).take 32)
    (c0ArrToByteList hs.ecdhe_shared) (hsPtr + 2136#64)
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  rw [c0ArrToByteList_length,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at ha1
  rw [List.length_take_of_le (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; decide),
    show hsPtr + 2136#64 + 32#64 = hsPtr + 2168#64 by rw [BitVec.add_assoc]; rfl] at ha2
  rw [h96, ha1, ha2,
    show hsPtr + 2104#64 + 96#64 = hsPtr + 2200#64 by rw [BitVec.add_assoc]; rfl] at h1
  have hdropL : (hs.toBytes.drop 2200).length = 552 := by
    rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]
  have h2 := sep_slice_focus (hsPtr + 2200#64) (hs.toBytes.drop 2200) 552 329 65
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq (((hs.toBytes.drop 2136).take 32).At (hsPtr + 2136#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_shared).At (hsPtr + 2168#64)) ⋆
      Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R) m hdropL (by decide) (by decide) (by fperm h1)
  have hslPeer : ((hs.toBytes.drop 2200).drop 329).take 65 =
      c0ArrToByteList hs.peer_ecdhe_p256 := by
    rw [List.drop_drop]; exact SSL_HANDSHAKE.slice_peer_ecdhe_p256 hs
  rw [hslPeer, List.drop_drop,
    show hsPtr + 2200#64 + BitVec.ofNat 64 329 = hsPtr + 2529#64 by rw [BitVec.add_assoc]; rfl,
    show hsPtr + 2529#64 + BitVec.ofNat 64 65 = hsPtr + 2594#64 by rw [BitVec.add_assoc]; rfl] at h2
  fperm h2

private theorem hs_unfocus_p256_ecdh (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (shBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hshL : shBs.length = 32)
    (hm : (Eq (shBs.At (hsPtr + 2168#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((c0ArrToByteList hs.peer_ecdhe_p256).At (hsPtr + 2529#64)) ⋆
      (Eq ((hs.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
        Eq (((hs.toBytes.drop 2200).take 329).At (hsPtr + 2200#64)) ⋆
        Eq (((hs.toBytes.drop 2136).take 32).At (hsPtr + 2136#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m) :
    let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 shBs
    (Eq ((hs.set_ecdhe_shared shArr).At hsPtr) ⋆ R) m := by
  intro shArr
  have hpre : hs.toBytes.take 2168 =
      hs.toBytes.take 2104 ++
        (c0ArrToByteList hs.ecdhe_private ++ (hs.toBytes.drop 2136).take 32) := by
    rw [show (2168 : Nat) = 2104 + 64 from rfl, list_take_split,
      show (64 : Nat) = 32 + 32 from rfl, list_take_split, List.drop_drop,
      SSL_HANDSHAKE.slice_ecdhe_private hs]; rfl
  have hsuf : hs.toBytes.drop 2200 =
      (hs.toBytes.drop 2200).take 329 ++
        (c0ArrToByteList hs.peer_ecdhe_p256 ++ hs.toBytes.drop 2594) := by
    have h1 := (List.take_append_drop 329 (hs.toBytes.drop 2200)).symm
    have h2 := (List.take_append_drop 65 (hs.toBytes.drop 2529)).symm
    rw [List.drop_drop] at h1 h2
    rw [SSL_HANDSHAKE.slice_peer_ecdhe_p256 hs] at h2
    conv => lhs; rw [h1, show (2200 + 329 : Nat) = 2529 from rfl, h2]
    rfl
  have haP1 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private)
    ((hs.toBytes.drop 2136).take 32) (hsPtr + 2104#64)
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  rw [c0ArrToByteList_length,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at haP1
  have haP2 := Mem.At_append_sep (hs.toBytes.take 2104)
    (c0ArrToByteList hs.ecdhe_private ++ (hs.toBytes.drop 2136).take 32) hsPtr
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  rw [List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; decide), ← hpre] at haP2
  have haS1 := Mem.At_append_sep (c0ArrToByteList hs.peer_ecdhe_p256)
    (hs.toBytes.drop 2594) (hsPtr + 2529#64)
    (by simp [c0ArrToByteList_length, List.length_drop, SSL_HANDSHAKE.toBytes_length])
  rw [c0ArrToByteList_length,
    show hsPtr + 2529#64 + 65#64 = hsPtr + 2594#64 by rw [BitVec.add_assoc]; rfl] at haS1
  have haS2 := Mem.At_append_sep ((hs.toBytes.drop 2200).take 329)
    (c0ArrToByteList hs.peer_ecdhe_p256 ++ hs.toBytes.drop 2594) (hsPtr + 2200#64)
    (by simp [c0ArrToByteList_length, List.length_take, List.length_drop,
      SSL_HANDSHAKE.toBytes_length])
  rw [List.length_take_of_le (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; decide),
    show hsPtr + 2200#64 + BitVec.ofNat 64 329 = hsPtr + 2529#64 by rw [BitVec.add_assoc]; rfl,
    ← hsuf] at haS2
  have hm1 : (Eq (shBs.At (hsPtr + 2168#64)) ⋆
      (Eq ((hs.toBytes.drop (2168 + 32)).At (hsPtr + 2168#64 + 32#64)) ⋆
      (Eq ((hs.toBytes.take 2168).At hsPtr) ⋆ R))) m := by
    rw [show hsPtr + 2168#64 + 32#64 = hsPtr + 2200#64 by rw [BitVec.add_assoc]; rfl,
      haP2, haP1, haS2, haS1]
    fperm hm
  have hshEq : c0ArrToBytes (c0ScalarToBytes 1 8) shArr = shBs :=
    c0ArrToByteList_fromBytes 32 shBs hshL
  exact sep_slice_repack hsPtr hs.toBytes shBs (hs.set_ecdhe_shared shArr).toBytes
    2752 2168 32 R m (SSL_HANDSHAKE.toBytes_length hs) hshL (by decide) (by decide)
    (by rw [← SSL_HANDSHAKE.set_ecdhe_shared_toBytes, hshEq]) hm1

private theorem hs_focus_x25519 (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_public).At (hsPtr + 2136#64)) ⋆
      Eq ((c0ArrToByteList hs.ecdhe_shared).At (hsPtr + 2168#64)) ⋆
      Eq ((c0ArrToByteList hs.peer_pubkey).At (hsPtr + 2200#64)) ⋆
      (Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m := by
  have h1 := sep_slice_focus hsPtr hs.toBytes 2752 2104 128 R m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  have h128 : (hs.toBytes.drop 2104).take 128 =
      c0ArrToByteList hs.ecdhe_private ++
        (c0ArrToByteList hs.ecdhe_public ++
          (c0ArrToByteList hs.ecdhe_shared ++ c0ArrToByteList hs.peer_pubkey)) := by
    rw [show (128 : Nat) = 32 + 96 from rfl, list_take_split, List.drop_drop,
      show (96 : Nat) = 32 + 64 from rfl, list_take_split, List.drop_drop,
      show (64 : Nat) = 32 + 32 from rfl, list_take_split, List.drop_drop,
      SSL_HANDSHAKE.slice_ecdhe_private hs, SSL_HANDSHAKE.slice_ecdhe_public hs,
      SSL_HANDSHAKE.slice_ecdhe_shared hs, SSL_HANDSHAKE.slice_peer_pubkey hs]; rfl
  have ha1 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private)
    (c0ArrToByteList hs.ecdhe_public ++
      (c0ArrToByteList hs.ecdhe_shared ++ c0ArrToByteList hs.peer_pubkey)) (hsPtr + 2104#64)
    (by simp [c0ArrToByteList_length])
  have ha2 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_public)
    (c0ArrToByteList hs.ecdhe_shared ++ c0ArrToByteList hs.peer_pubkey) (hsPtr + 2136#64)
    (by simp [c0ArrToByteList_length])
  have ha3 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_shared)
    (c0ArrToByteList hs.peer_pubkey) (hsPtr + 2168#64) (by simp [c0ArrToByteList_length])
  rw [c0ArrToByteList_length,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at ha1
  rw [c0ArrToByteList_length,
    show hsPtr + 2136#64 + 32#64 = hsPtr + 2168#64 by rw [BitVec.add_assoc]; rfl] at ha2
  rw [c0ArrToByteList_length,
    show hsPtr + 2168#64 + 32#64 = hsPtr + 2200#64 by rw [BitVec.add_assoc]; rfl] at ha3
  rw [h128, ha1, ha2, ha3,
    show hsPtr + 2104#64 + 128#64 = hsPtr + 2232#64 by rw [BitVec.add_assoc]; rfl] at h1
  fperm h1

private theorem hs_unfocus_x25519 (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (pubBs shBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hpubL : pubBs.length = 32) (hshL : shBs.length = 32)
    (hm : (Eq ((c0ArrToByteList hs.ecdhe_private).At (hsPtr + 2104#64)) ⋆
      Eq (pubBs.At (hsPtr + 2136#64)) ⋆
      Eq (shBs.At (hsPtr + 2168#64)) ⋆
      Eq ((c0ArrToByteList hs.peer_pubkey).At (hsPtr + 2200#64)) ⋆
      (Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
        Eq ((hs.toBytes.take 2104).At hsPtr) ⋆ R)) m) :
    let pubX := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pubBs
    let shX := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 shBs
    (Eq (((hs.set_ecdhe_public pubX).set_ecdhe_shared shX).At hsPtr) ⋆ R) m := by
  intro pubX shX
  have ha1 := Mem.At_append_sep (c0ArrToByteList hs.ecdhe_private)
    (pubBs ++ (shBs ++ c0ArrToByteList hs.peer_pubkey)) (hsPtr + 2104#64)
    (by simp [c0ArrToByteList_length, hpubL, hshL])
  have ha2 := Mem.At_append_sep pubBs (shBs ++ c0ArrToByteList hs.peer_pubkey) (hsPtr + 2136#64)
    (by simp [c0ArrToByteList_length, hpubL, hshL])
  have ha3 := Mem.At_append_sep shBs (c0ArrToByteList hs.peer_pubkey) (hsPtr + 2168#64)
    (by simp [c0ArrToByteList_length, hshL])
  rw [c0ArrToByteList_length,
    show hsPtr + 2104#64 + 32#64 = hsPtr + 2136#64 by rw [BitVec.add_assoc]; rfl] at ha1
  rw [hpubL, show hsPtr + 2136#64 + 32#64 = hsPtr + 2168#64 by rw [BitVec.add_assoc]; rfl] at ha2
  rw [hshL, show hsPtr + 2168#64 + 32#64 = hsPtr + 2200#64 by rw [BitVec.add_assoc]; rfl] at ha3
  have hmid : (hs.toBytes.take 2104 ++
      (c0ArrToByteList hs.ecdhe_private ++ (pubBs ++ (shBs ++ c0ArrToByteList hs.peer_pubkey))) ++
      hs.toBytes.drop 2232) = ((hs.set_ecdhe_public pubX).set_ecdhe_shared shX).toBytes := by
    have hhs1 := (SSL_HANDSHAKE.set_ecdhe_public_toBytes hs pubX).symm
    have hhs2 := (SSL_HANDSHAKE.set_ecdhe_shared_toBytes (hs.set_ecdhe_public pubX) shX).symm
    have hpubEq : c0ArrToBytes (c0ScalarToBytes 1 8) pubX = pubBs :=
      c0ArrToByteList_fromBytes 32 pubBs hpubL
    have hshEq : c0ArrToBytes (c0ScalarToBytes 1 8) shX = shBs :=
      c0ArrToByteList_fromBytes 32 shBs hshL
    rw [hpubEq] at hhs1; rw [hshEq] at hhs2
    have htk2168 : (hs.set_ecdhe_public pubX).toBytes.take 2168 =
        hs.toBytes.take 2104 ++ c0ArrToByteList hs.ecdhe_private ++ pubBs := by
      rw [hhs1]
      have hl1 : (hs.toBytes.take 2136).length = 2136 :=
        List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
      have hl2 : (hs.toBytes.take 2136 ++ pubBs).length = 2168 := by
        rw [List.length_append, hl1, hpubL]
      rw [List.take_append, List.take_of_length_le (by omega), hl2, Nat.sub_self, List.take_zero,
        List.append_nil, show (2136 : Nat) = 2104 + 32 from rfl, list_take_split,
        SSL_HANDSHAKE.slice_ecdhe_private hs]; rfl
    have hdr2200 : (hs.set_ecdhe_public pubX).toBytes.drop 2200 =
        c0ArrToByteList hs.peer_pubkey ++ hs.toBytes.drop 2232 := by
      rw [hhs1]
      have hl1 : (hs.toBytes.take 2136).length = 2136 :=
        List.length_take_of_le (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
      have hl2 : (hs.toBytes.take 2136 ++ pubBs).length = 2168 := by
        rw [List.length_append, hl1, hpubL]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl2, List.drop_drop,
        show 2168 + (2200 - 2168) = 2200 from rfl]
      have hsp := (List.take_append_drop 32 (hs.toBytes.drop 2200)).symm
      rw [SSL_HANDSHAKE.slice_peer_pubkey hs, List.drop_drop] at hsp; exact hsp
    rw [hhs2, htk2168, hdr2200]; simp only [List.append_assoc]
  exact sep_slice_repack hsPtr hs.toBytes
    (c0ArrToByteList hs.ecdhe_private ++ (pubBs ++ (shBs ++ c0ArrToByteList hs.peer_pubkey)))
    ((hs.set_ecdhe_public pubX).set_ecdhe_shared shX).toBytes
    2752 2104 128 R m (SSL_HANDSHAKE.toBytes_length hs)
    (by simp [c0ArrToByteList_length, hpubL, hshL]) (by decide) (by decide) hmid
    (by
      rw [show hsPtr + 2104#64 + 128#64 = hsPtr + 2232#64 by rw [BitVec.add_assoc]; rfl,
        ha1, ha2, ha3]
      fperm hm)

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
    rw [p256ClampPrivate, hset _ 31 _ (by decide), hset _ 0 _ (by decide), ← hpriv]
    have h32L : ((hs.toBytes.drop 2104).take 32).length = 32 :=
      List.length_take_of_le (by rw [List.length_drop, hlen]; decide)
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [List.length_set, h32L]),
      List.set_eq_take_append_cons_drop, ite_eq_left (by omega)]
    have hdr1 : ((hs.toBytes.drop 2104).take 32).drop 1 = (hs.toBytes.drop 2105).take 31 := by
      rw [List.drop_take, List.drop_drop]
    have htk31L : ((hs.toBytes.drop 2105).take 31).length = 31 :=
      List.length_take_of_le (by rw [List.length_drop, hlen]; decide)
    rw [List.take_zero, List.nil_append, hdr1, List.take_succ_cons, List.take_take,
      Nat.min_eq_left (by decide), List.drop_succ_cons,
      List.drop_eq_nil_of_le (by omega : ((hs.toBytes.drop 2105).take 31).length ≤ 31),
      toBytes_1_bv8, toBytes_1_bv8]
    simp [b0, b31]
  have hpreL : (hs.toBytes.take 2104 ++ Int.toBytes 1 b0.toInt).length = 2105 := by
    rw [List.length_append, List.length_take_of_le (by omega), Int.toBytes_length]
  have hm1tk : m1.take 2135 = hs.toBytes.take 2104 ++ Int.toBytes 1 b0.toInt ++
      (hs.toBytes.drop 2105).take 30 := by
    dsimp only [m1]; rw [List.take_append, List.take_of_length_le (by omega), hpreL]
  have hm1dr : m1.drop 2136 = hs.toBytes.drop 2136 := by
    dsimp only [m1]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpreL, List.drop_drop]
  rw [h1, hcl, hm1tk, hm1dr]; simp only [List.append_assoc]

private theorem hs_priv_byte0 (hs : SSL_HANDSHAKE) :
    (hs.toBytes.drop 2104).take 1 = Int.toBytes 1 (hs.ecdhe_private.get 0).toInt := by
  have h0 : ((hs.toBytes.drop 2104).take 32).take 1 =
      (c0ArrToByteList hs.ecdhe_private).take 1 := congrArg (List.take 1)
    (SSL_HANDSHAKE.slice_ecdhe_private hs)
  rw [List.take_take, Nat.min_eq_left (by decide)] at h0; rw [h0]
  have hL : hs.ecdhe_private.toList.length = 32 := hs.ecdhe_private.length_toList
  rcases hxs : hs.ecdhe_private.toList with _ | ⟨x0, tl⟩
  · simp [hxs] at hL
  · have hx : hs.ecdhe_private.get 0 = x0 := by simp [C0Arr.get, hxs]
    simp [c0ArrToByteList, c0ArrToBytes, hxs, c0ScalarToBytes, hx]

private theorem hs_priv_byte31 (hs : SSL_HANDSHAKE) :
    (hs.toBytes.drop 2135).take 1 = Int.toBytes 1 (hs.ecdhe_private.get 31).toInt := by
  have h31 : ((hs.toBytes.drop 2104).take 32).drop 31 =
      (c0ArrToByteList hs.ecdhe_private).drop 31 := congrArg (List.drop 31)
    (SSL_HANDSHAKE.slice_ecdhe_private hs)
  rw [List.drop_take, List.drop_drop] at h31; rw [h31]
  have hc0 : c0ArrToByteList hs.ecdhe_private =
      hs.ecdhe_private.toList.map (fun x => UInt8.ofNat x.toNat) := by
    simp only [c0ArrToByteList, c0ArrToBytes]
    induction hs.ecdhe_private.toList with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.flatMap_cons, List.map_cons, c0ScalarToBytes, toBytes_1_bv8,
        List.singleton_append, ih]
  rw [hc0, List.drop_eq_getElem_cons (by simp [hs.ecdhe_private.length_toList]),
    List.drop_eq_nil_of_le (by simp [hs.ecdhe_private.length_toList]),
    List.getElem_map, toBytes_1_bv8]
  have h31lt : 31 < hs.ecdhe_private.toList.length := by simp [hs.ecdhe_private.length_toList]
  have hx : hs.ecdhe_private.get 31 = hs.ecdhe_private.toList[31]'h31lt := by
    simp [C0Arr.get, List.getElem?_eq_getElem h31lt]
  rw [hx]

public theorem srv_compute_ecdhe_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hP256Kg : Γ.Has "p256_keygen_sec1" P256Ecc.p256KeygenSec1Spec_wp)
    (hP256Ecdh : Γ.Has "p256_ecdh_sec1" P256Ecc.p256EcdhSec1Spec_wp)
    (hX25519Pub : Γ.Has "X25519_public_from_private" X25519.x25519PubFromPrivSpec_wp)
    (hX25519 : Γ.Has "X25519" X25519.x25519EcdhSpec_wp) :
    ∀ xs m Q X, srvComputeEcdheSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ srv_compute_ecdhe_body xs m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, R, hm, hQ⟩
  unfold Func.wpRoInd srv_compute_ecdhe_body
  by_cases hgrp : hs.selected_group = 0x0017#16
  · rw [srvComputeEcdhePure, ite_eq_left hgrp] at hQ
    sym =>
      fsteps
      ftactic =>
        have hf1 := hs_focus_priv_pubP hsPtr hs R m hm
        refine FC.Head.head_wpRoInd_call
          (vs := (hsPtr + 2104#64, 32#64, hsPtr + 2464#64, 65#64, ()))
          (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (hP256Kg _ m _ _ ⟨c0ArrToByteList hs.ecdhe_private, c0ArrToByteList hs.ecdhe_public_p256,
            _, by rw [c0ArrToByteList_length]; decide, by rw [c0ArrToByteList_length]; decide,
            by fperm hf1, by rw [c0ArrToByteList_length], by rw [c0ArrToByteList_length],
            fun rc1 outBs1 m1 hout1L hrc1 hrc1_1 hrc1_0 _ hm1 => ?_⟩)
        have hlen1 : outBs1.length = 65 := hout1L.trans (c0ArrToByteList_length _)
        let pubP1 := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 outBs1
        have hm1' : (Eq ((hs.set_ecdhe_public_p256 pubP1).At hsPtr) ⋆ R) m1 :=
          hs_unfocus_priv_pubP hsPtr hs outBs1 R m1 hlen1 (by fperm hm1)
        clear hm1 hf1
        rcases hrc1 with rfl | rfl
        · have hKg1None : srvP256KeygenSec1 (c0ArrToByteList hs.ecdhe_private) = none := by
            rw [← p256KeygenSec1Spec_eq_srv]
            exact (hrc1_0 rfl (c0ArrToByteList_length _)).1
          let hs1 := hs.set_ecdhe_public_p256 pubP1
          have hclampBytes := hs_clamp_priv_toBytes hs1
          have hpriv0 := hs_priv_byte0 hs1
          have hpriv31 := hs_priv_byte31 hs1
          sym =>
            fsteps
            ftactic =>
              rename_i pk1 hpk1_eq _ _ _ _ pk2 hpk2_eq _ hm2
              let hsCl := hs1.set_ecdhe_private (p256ClampPrivate hs1.ecdhe_private)
              have hpk2_eq' : pk2 = hsCl.toBytes := by
                let bsM1 := hs1.toBytes.take 2104 ++
                  Int.toBytes 1 (hs1.ecdhe_private.get 0 &&& 0x7f#8).toInt ++
                  hs1.toBytes.drop 2105
                have hAnd : (BitVec.setWidth 32 (hs1.ecdhe_private.get 0) &&& 127#32).setWidth 8 =
                    hs1.ecdhe_private.get 0 &&& 0x7f#8 := bv8_zext32_and_trunc8 _ 0x7f#8
                have hOr : (BitVec.setWidth 32 (hs1.ecdhe_private.get 31) ||| 1#32).setWidth 8 =
                    hs1.ecdhe_private.get 31 ||| 1#8 := bv8_zext32_or_trunc8 _ 1#8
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
                (hP256Kg _ _ _ _ ⟨c0ArrToByteList hsCl.ecdhe_private,
                  c0ArrToByteList hsCl.ecdhe_public_p256, _,
                  by rw [c0ArrToByteList_length]; decide, by rw [c0ArrToByteList_length]; decide,
                  by fperm hf2, by rw [c0ArrToByteList_length], by rw [c0ArrToByteList_length],
                  fun rc2 outBs2 m3 hout2L hrc2 hrc2_1 hrc2_0 _ hm3 => ?_⟩)
              have hlen2 : outBs2.length = 65 := hout2L.trans (c0ArrToByteList_length _)
              let pubP2 := c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 outBs2
              have hm3' : (Eq ((hsCl.set_ecdhe_public_p256 pubP2).At hsPtr) ⋆ R) m3 :=
                hs_unfocus_priv_pubP hsPtr hsCl outBs2 R m3 hlen2 (by fperm hm3)
              have hHsCl : hsCl.set_ecdhe_public_p256 pubP2 =
                  (hs.set_ecdhe_private (p256ClampPrivate hs.ecdhe_private)).set_ecdhe_public_p256
                    pubP2 := rfl
              rw [hHsCl] at hm3'
              clear hm3 hf2 hm2'
              rcases hrc2 with rfl | rfl
              · obtain ⟨hKg2None, hOut2Zero⟩ := hrc2_0 rfl (c0ArrToByteList_length _)
                have hKg2Srv : srvP256KeygenSec1
                    (c0ArrToByteList (p256ClampPrivate hs.ecdhe_private)) = none := by
                  rw [← p256KeygenSec1Spec_eq_srv]; exact hKg2None
                have hPub2Zero : pubP2 = c0ArrZero 65 := by
                  dsimp only [pubP2]; rw [hOut2Zero]; exact c0ArrFromBytes_zero 65
                rw [hPub2Zero] at hm3'
                sym =>
                  fsteps
                  tactic =>
                    dsimp only at hQ
                    rw [hKg1None] at hQ; dsimp only at hQ
                    rw [hKg2Srv] at hQ; dsimp only at hQ
                    exact hQ m3 hm3'
              · have hKg2Srv : srvP256KeygenSec1
                    (c0ArrToByteList (p256ClampPrivate hs.ecdhe_private)) = some outBs2 := by
                  rw [← p256KeygenSec1Spec_eq_srv]; exact (hrc2_1.mp rfl).2
                sym =>
                  fsteps
                  ftactic =>
                    let hsCur :=
                      (hs.set_ecdhe_private
                        (p256ClampPrivate hs.ecdhe_private)).set_ecdhe_public_p256 pubP2
                    have hf := hs_focus_p256_ecdh hsPtr hsCur R m3 hm3'
                    refine FC.Head.head_wpRoInd_call
                      (vs := (hsPtr + 2104#64, 32#64, hsPtr + 2529#64, 65#64,
                        hsPtr + 2168#64, 32#64, ()))
                      (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
                      (hP256Ecdh _ m3 _ _ ⟨c0ArrToByteList hsCur.ecdhe_private,
                        c0ArrToByteList hsCur.peer_ecdhe_p256,
                        c0ArrToByteList hsCur.ecdhe_shared, _,
                        by rw [c0ArrToByteList_length]; decide,
                        by rw [c0ArrToByteList_length]; decide,
                        by rw [c0ArrToByteList_length]; decide, by fperm hf,
                        by rw [c0ArrToByteList_length], by rw [c0ArrToByteList_length],
                        by rw [c0ArrToByteList_length],
                        fun rc outBs m4 houtL hrc hrc_1 hrc_0 _ hm4 => ?_⟩)
                    have hlen : outBs.length = 32 := houtL.trans (c0ArrToByteList_length _)
                    let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 outBs
                    have hm4' : (Eq ((hsCur.set_ecdhe_shared shArr).At hsPtr) ⋆ R) m4 :=
                      hs_unfocus_p256_ecdh hsPtr hsCur outBs R m4 hlen (by fperm hm4)
                    clear hm4 hf
                    rcases hrc with rfl | rfl
                    · obtain ⟨hEcNone, hOutZero⟩ := hrc_0 rfl (c0ArrToByteList_length _)
                      have hEcSrv : srvP256EcdhSec1
                          (c0ArrToByteList (p256ClampPrivate hs.ecdhe_private))
                          (c0ArrToByteList hs.peer_ecdhe_p256) = none := by
                        rw [← p256EcdhSec1Spec_eq_srv]; exact hEcNone
                      have hShZero : shArr = c0ArrZero 32 := by
                        dsimp only [shArr]; rw [hOutZero]; exact c0ArrFromBytes_zero 32
                      rw [hShZero] at hm4'
                      sym =>
                        fsteps
                        tactic =>
                          dsimp only at hQ
                          rw [hKg1None] at hQ; dsimp only at hQ
                          rw [hKg2Srv] at hQ; dsimp only at hQ
                          rw [hEcSrv] at hQ; dsimp only at hQ
                          exact hQ m4 hm4'
                    · have hEcSrv : srvP256EcdhSec1
                          (c0ArrToByteList (p256ClampPrivate hs.ecdhe_private))
                          (c0ArrToByteList hs.peer_ecdhe_p256) = some outBs := by
                        rw [← p256EcdhSec1Spec_eq_srv]; exact (hrc_1.mp rfl).2
                      sym =>
                        fsteps
                        tactic =>
                          dsimp only at hQ
                          rw [hKg1None] at hQ; dsimp only at hQ
                          rw [hKg2Srv] at hQ; dsimp only at hQ
                          rw [hEcSrv] at hQ; dsimp only at hQ
                          exact hQ m4 hm4'
        · have hKg1Srv : srvP256KeygenSec1 (c0ArrToByteList hs.ecdhe_private) = some outBs1 := by
            rw [← p256KeygenSec1Spec_eq_srv]; exact (hrc1_1.mp rfl).2
          have hSetEq : (hs.set_ecdhe_private hs.ecdhe_private).set_ecdhe_public_p256 pubP1 =
              hs.set_ecdhe_public_p256 pubP1 := by cases hs; rfl
          have hm1'' : (Eq (((hs.set_ecdhe_private hs.ecdhe_private).set_ecdhe_public_p256
              pubP1).At hsPtr) ⋆ R) m1 := by rw [hSetEq]; exact hm1'
          sym =>
            fsteps
            ftactic =>
              let hsCur := (hs.set_ecdhe_private hs.ecdhe_private).set_ecdhe_public_p256 pubP1
              have hf := hs_focus_p256_ecdh hsPtr hsCur R m1 hm1''
              refine FC.Head.head_wpRoInd_call
                (vs := (hsPtr + 2104#64, 32#64, hsPtr + 2529#64, 65#64, hsPtr + 2168#64, 32#64, ()))
                (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
                (hP256Ecdh _ m1 _ _ ⟨c0ArrToByteList hsCur.ecdhe_private,
                  c0ArrToByteList hsCur.peer_ecdhe_p256, c0ArrToByteList hsCur.ecdhe_shared, _,
                  by rw [c0ArrToByteList_length]; decide, by rw [c0ArrToByteList_length]; decide,
                  by rw [c0ArrToByteList_length]; decide, by fperm hf,
                  by rw [c0ArrToByteList_length], by rw [c0ArrToByteList_length],
                  by rw [c0ArrToByteList_length],
                  fun rc outBs m2 houtL hrc hrc_1 hrc_0 _ hm2 => ?_⟩)
              have hlen : outBs.length = 32 := houtL.trans (c0ArrToByteList_length _)
              let shArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 outBs
              have hm2' : (Eq ((hsCur.set_ecdhe_shared shArr).At hsPtr) ⋆ R) m2 :=
                hs_unfocus_p256_ecdh hsPtr hsCur outBs R m2 hlen (by fperm hm2)
              clear hm2 hf
              rcases hrc with rfl | rfl
              · obtain ⟨hEcNone, hOutZero⟩ := hrc_0 rfl (c0ArrToByteList_length _)
                have hEcSrv : srvP256EcdhSec1 (c0ArrToByteList hs.ecdhe_private)
                    (c0ArrToByteList hs.peer_ecdhe_p256) = none := by
                  rw [← p256EcdhSec1Spec_eq_srv]; exact hEcNone
                have hShZero : shArr = c0ArrZero 32 := by
                  dsimp only [shArr]; rw [hOutZero]; exact c0ArrFromBytes_zero 32
                rw [hShZero] at hm2'
                sym =>
                  fsteps
                  tactic =>
                    dsimp only at hQ
                    rw [hKg1Srv] at hQ; dsimp only at hQ
                    rw [hEcSrv] at hQ; dsimp only at hQ
                    exact hQ m2 hm2'
              · have hEcSrv : srvP256EcdhSec1 (c0ArrToByteList hs.ecdhe_private)
                    (c0ArrToByteList hs.peer_ecdhe_p256) = some outBs := by
                  rw [← p256EcdhSec1Spec_eq_srv]; exact (hrc_1.mp rfl).2
                sym =>
                  fsteps
                  tactic =>
                    dsimp only at hQ
                    rw [hKg1Srv] at hQ; dsimp only at hQ
                    rw [hEcSrv] at hQ; dsimp only at hQ
                    exact hQ m2 hm2'
  · rw [srvComputeEcdhePure, ite_eq_right hgrp] at hQ
    have hgrp32 : BitVec.setWidth 32 hs.selected_group ≠ 23#32 := fun h => hgrp (by
      apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
      rwa [bv_zext_toNat (by decide : 16 ≤ 32)] at this)
    sym =>
      fsteps
      ftactic =>
        have hfX := hs_focus_x25519 hsPtr hs R m hm
        obtain ⟨ss, hssL, hvalS, hssEq⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide)
            (c0ArrToByteList_length hs.ecdhe_private) (p := hsPtr + 2104#64)
        obtain ⟨pub0, hpub0L, _, hpub0Eq⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide)
            (c0ArrToByteList_length hs.ecdhe_public) (p := hsPtr + 2136#64)
        obtain ⟨sh0, hsh0L, _, hsh0Eq⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide)
            (c0ArrToByteList_length hs.ecdhe_shared) (p := hsPtr + 2168#64)
        obtain ⟨peer0, hpeer0L, hvalP, hpeer0Eq⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide)
            (c0ArrToByteList_length hs.peer_pubkey) (p := hsPtr + 2200#64)
        rw [hssEq, hpub0Eq, hsh0Eq, hpeer0Eq] at hfX
        refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2136#64, hsPtr + 2104#64, ()))
          (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (hX25519Pub _ m _ _ ⟨ss, pub0, _, hssL, hpub0L, by fperm hfX,
            fun pubWs m1 hpubWL hpubVal _ hm1 => ?_⟩)
        sym =>
          fsteps
          ftactic =>
            refine FC.Head.head_wpRoInd_call
              (vs := (hsPtr + 2168#64, hsPtr + 2104#64, hsPtr + 2200#64, ()))
              (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
              (hX25519 _ m1 _ _ ⟨ss, peer0, sh0, _, hssL, hpeer0L, hsh0L, by fperm hm1,
                fun rc shWs m2 hshWL hshVal _ hrc hrc1 hrc0 hm2 => ?_⟩)
            let pubBs := bytes64 pubWs
            let shBs := bytes64 shWs
            have hpubBsL : pubBs.length = 32 := by rw [bytes64_length, hpubWL]
            have hshBsL : shBs.length = 32 := by rw [bytes64_length, hshWL]
            have hpubBsAt : array64 (hsPtr + 2136#64) pubWs = Eq (pubBs.At (hsPtr + 2136#64)) :=
              Curve25519.array64_eq_bytes_pred (hsPtr + 2136#64) pubWs (by omega)
            have hshBsAt : array64 (hsPtr + 2168#64) shWs = Eq (shBs.At (hsPtr + 2168#64)) :=
              Curve25519.array64_eq_bytes_pred (hsPtr + 2168#64) shWs (by omega)
            rw [hpubBsAt, hshBsAt, ← hssEq, ← hpeer0Eq] at hm2
            have hpubEq : pubBs = srvX25519PubFromPriv (c0ArrToByteList hs.ecdhe_private) := by
              apply Native.encodeBytes_injective; unfold Native.encodeBytes
              rw [hpubBsL, srvX25519PubFromPriv, X25519.encodeUCoordinate_length,
                FiatCrypto.Kit.littleEndian_bytes64, hpubVal, hvalS,
                X25519.littleEndian_encodeUCoordinate, Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
            have hshEq : shBs = X25519.x25519Spec (c0ArrToByteList hs.ecdhe_private)
                (c0ArrToByteList hs.peer_pubkey) := by
              apply Native.encodeBytes_injective; unfold Native.encodeBytes
              rw [hshBsL, X25519.x25519Spec_length, FiatCrypto.Kit.littleEndian_bytes64, hshVal,
                hvalS, hvalP, X25519.x25519Spec, X25519.littleEndian_encodeUCoordinate,
                Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
            let pubX := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pubBs
            let shX := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 shBs
            have hm2' : (Eq (((hs.set_ecdhe_public pubX).set_ecdhe_shared shX).At hsPtr) ⋆ R) m2 :=
              hs_unfocus_x25519 hsPtr hs pubBs shBs R m2 hpubBsL hshBsL (by fperm hm2)
            clear hm2 hm1 hfX
            have hNatEq : limbsVal shWs = X25519.x25519Nat
                (Native.littleEndian (c0ArrToByteList hs.ecdhe_private))
                (Native.littleEndian (c0ArrToByteList hs.peer_pubkey)) := by
              rw [hshVal, hvalS, hvalP]
            have hEcdhBridge := srvX25519Ecdh_eq_spec
              (c0ArrToByteList_length hs.ecdhe_private) (c0ArrToByteList_length hs.peer_pubkey)
            have hpubXEq : pubX = c0ArrFromBytes (c0ScalarFromBytes 8) 1 32
                (srvX25519PubFromPriv (c0ArrToByteList hs.ecdhe_private)) := by
              dsimp only [pubX]; rw [hpubEq]
            rcases hrc with rfl | rfl
            · have hNat0 : X25519.x25519Nat
                  (Native.littleEndian (c0ArrToByteList hs.ecdhe_private))
                  (Native.littleEndian (c0ArrToByteList hs.peer_pubkey)) = 0 :=
                hNatEq.symm.trans (hrc0.mp rfl)
              have hSrvNone : srvX25519Ecdh (c0ArrToByteList hs.ecdhe_private)
                  (c0ArrToByteList hs.peer_pubkey) = none := by
                rw [hEcdhBridge, X25519.x25519EcdhSpec_eq_none_iff]; exact hNat0
              have hShZero : shX = c0ArrZero 32 := by
                dsimp only [shX]
                rw [hshEq, X25519.x25519Spec, hNat0, encodeUCoordinate_zero_eq]
                exact c0ArrFromBytes_zero 32
              rw [hpubXEq, hShZero] at hm2'
              sym =>
                fsteps
                tactic =>
                  dsimp only at hQ; rw [hSrvNone] at hQ; dsimp only at hQ
                  exact hQ m2 hm2'
            · have hNatNe : X25519.x25519Nat
                  (Native.littleEndian (c0ArrToByteList hs.ecdhe_private))
                  (Native.littleEndian (c0ArrToByteList hs.peer_pubkey)) ≠ 0 := by
                rw [← hNatEq]; exact hrc1.mp rfl
              have hSrvSome : srvX25519Ecdh (c0ArrToByteList hs.ecdhe_private)
                  (c0ArrToByteList hs.peer_pubkey) = some shBs := by
                rw [hEcdhBridge, hshEq, X25519.x25519EcdhSpec_eq_some_iff]; exact hNatNe
              rw [hpubXEq] at hm2'
              sym =>
                fsteps
                tactic =>
                  dsimp only at hQ; rw [hSrvSome] at hQ; dsimp only at hQ
                  exact hQ m2 hm2'

#assert_std3 srv_compute_ecdhe_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
