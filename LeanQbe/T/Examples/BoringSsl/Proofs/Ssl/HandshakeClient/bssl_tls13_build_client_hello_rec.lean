/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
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
# WP Soundness Proof for `bssl_tls13_build_client_hello_rec`

Proves exact byte-for-byte ClientHello record construction against
`bsslTls13BuildClientHelloRecSpec ro` (Audit `#122`): CH1 `0x0301` vs CH2 `0x0303`,
`sess_id == null && sid_len > 0` guard, X25519 + P-256, SNI/ALPN/cookie extensions,
and canonical `bssl_transcript_update` composition.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure Length, Metadata, & Memory-Domain Helpers -/

private theorem buildChMsg_len (hs : SSL_HANDSHAKE) (sid pub : List UInt8)
    (hsni : hs.sni_len.toNat ≤ 64) (halpn : hs.alpn_len.toNat ≤ 32)
    (hck : hs.hrr_cookie_len.toNat ≤ 126)
    (hpub : (if chRecGroup hs = 0x0017#16 then 65 else 32) ≤ pub.length) :
    let ksPub := if chRecGroup hs = 0x0017#16 then 65 else 32
    let sniExt := if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
    let alpnExt := if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
    let ckExt := if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0
    (buildClientHelloMsgBytes hs sid pub).length =
      4 + (47 + sid.length + (35 + ksPub + sniExt + alpnExt + ckExt)) := by
  unfold buildClientHelloMsgBytes; dsimp only
  have hksL : (pub.take (if chRecGroup hs = 0x0017#16 then 65 else 32)).length =
      if chRecGroup hs = 0x0017#16 then 65 else 32 := List.length_take_of_le hpub
  have h1 : (if hs.sni_len ≠ 0#8 then
      encodeU16BE 0 ++ encodeU16BE (5 + hs.sni_len.toNat) ++ encodeU16BE (3 + hs.sni_len.toNat) ++
        [0] ++ encodeU16BE hs.sni_len.toNat ++ (c0ArrToByteList hs.sni).take hs.sni_len.toNat
      else []).length = if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0 := by
    split <;> simp [encodeU16BE, c0ArrToByteList_length]; omega
  have h2 : (if hs.alpn_len ≠ 0#8 then
      encodeU16BE 16 ++ encodeU16BE (2 + hs.alpn_len.toNat) ++ encodeU16BE hs.alpn_len.toNat ++
        (c0ArrToByteList hs.alpn).take hs.alpn_len.toNat
      else []).length = if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0 := by
    split <;> simp [encodeU16BE, c0ArrToByteList_length]; omega
  have h3 : (if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      encodeU16BE 44 ++ encodeU16BE (2 + hs.hrr_cookie_len.toNat) ++
        encodeU16BE hs.hrr_cookie_len.toNat ++
        (c0ArrToByteList hs.hrr_cookie).take hs.hrr_cookie_len.toNat
      else []).length = if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
        6 + hs.hrr_cookie_len.toNat else 0 := by
    split <;> simp [encodeU16BE, c0ArrToByteList_length]; omega
  simp only [List.length_append]
  rw [h1, h2, h3, hksL]
  simp only [c0ArrToByteList_length, encodeU16BE, encodeU24BE, List.length_cons, List.length_nil]
  omega

private theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  constructor
  · intro h k hka hkb
    have hk := congrArg (·[k]?) h
    have h1 : (a.inter b)[k]? = a[k]? := by
      change (a ∩ b)[k]? = a[k]?; simp [Std.ExtHashMap.getElem?_inter, hkb]
    rw [h1, Std.ExtHashMap.getElem?_empty] at hk
    have := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hka; simp [hk] at this
  · intro h
    apply Std.ExtHashMap.ext_getElem?; intro k
    change (a ∩ b)[k]? = (∅ : Mem 64)[k]?
    rw [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_empty]
    by_cases hkb : k ∈ b
    · simp only [hkb, ↓reduceIte]
      exact Std.ExtHashMap.getElem?_eq_none (fun hka => h k hka hkb)
    · simp [hkb]

private theorem mem_At_inter_empty_of_same_len {ro : RoState} {p : BitVec 64}
    {bs1 bs2 : List UInt8} (hL : bs1.length = bs2.length)
    (h1 : (bs1.At p).inter ro.mem = ∅) : (bs2.At p).inter ro.mem = ∅ := by
  rw [mem_inter_empty_iff] at h1 ⊢
  intro k hk2; exact h1 k (by simpa [mem_At_iff, hL] using hk2)

private theorem sep_inter_empty_preserve {ro : RoState} {p1 p2 : BitVec 64}
    {a1 a2 b1 b2 : List UInt8} {mR m m' : Mem 64}
    (ha : a1.length = a2.length) (hb : b1.length = b2.length)
    (hd : m.inter ro.mem = ∅)
    (hm : (Eq (a1.At p1) ⋆ Eq (b1.At p2) ⋆ Eq mR) m)
    (hm' : (Eq (a2.At p1) ⋆ Eq (b2.At p2) ⋆ Eq mR) m') :
    m'.inter ro.mem = ∅ := by
  have hunion : ∀ {x y : Mem 64}, (x.union y).inter ro.mem = ∅ ↔
      x.inter ro.mem = ∅ ∧ y.inter ro.mem = ∅ := fun {x y} => by
    simp only [mem_inter_empty_iff]
    have hmem : ∀ {k}, k ∈ x.union y ↔ k ∈ x ∨ k ∈ y := fun {k} => by
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    exact ⟨fun h => ⟨fun k hx => h k (hmem.mpr (Or.inl hx)),
        fun k hy => h k (hmem.mpr (Or.inr hy))⟩,
      fun ⟨hx, hy⟩ k hxy => (hmem.mp hxy).elim (hx k) (hy k)⟩
  obtain ⟨m12, _, hu, _, h12, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu12, _, rfl, rfl⟩ := sep_iff.mp h12
  rw [← hu, hunion, ← hu12, hunion] at hd
  obtain ⟨m12', _, hu', _, h12', rfl⟩ := sep_iff.mp hm'
  obtain ⟨_, _, hu12', _, rfl, rfl⟩ := sep_iff.mp h12'
  rw [← hu', hunion, ← hu12', hunion]
  exact ⟨⟨mem_At_inter_empty_of_same_len ha hd.1.1,
    mem_At_inter_empty_of_same_len hb hd.1.2⟩, hd.2⟩

private theorem hsKp_fields (hs : SSL_HANDSHAKE) (sidBs : List UInt8)
    (priv' : C0Arr (BitVec 8) 32) (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65) :
    let h := chBuildHsPreTr hs sidBs priv' pubX pubP
    h.selected_group = chRecGroup hs ∧ h.hrr_received = hs.hrr_received ∧
    h.hrr_had_cookie = hs.hrr_had_cookie ∧ h.hrr_cookie_len = hs.hrr_cookie_len ∧
    h.hrr_cookie = hs.hrr_cookie ∧ h.sni_len = hs.sni_len ∧ h.sni = hs.sni ∧
    h.alpn_len = hs.alpn_len ∧ h.alpn = hs.alpn ∧ h.client_random = hs.client_random ∧
    h.transcript = hs.transcript ∧
    (hs.hrr_received ≠ 0#8 → h.legacy_session_id = hs.legacy_session_id ∧
      h.legacy_session_id_len = hs.legacy_session_id_len) ∧
    (chRecGroup hs = 0x0017#16 → h.ecdhe_public_p256 = pubP) ∧
    (chRecGroup hs ≠ 0x0017#16 → h.ecdhe_public = pubX) := by
  unfold chBuildHsPreTr
  by_cases h1 : hs.hrr_received = 0#8 <;> by_cases h2 : sidBs.isEmpty <;>
    by_cases h3 : chRecGroup hs = 0x0017#16 <;>
    simp [h1, h2, h3, SSL_HANDSHAKE.set_legacy_session_id_len,
      SSL_HANDSHAKE.set_legacy_session_id, SSL_HANDSHAKE.set_selected_group,
      SSL_HANDSHAKE.set_ecdhe_private, SSL_HANDSHAKE.set_ecdhe_public,
      SSL_HANDSHAKE.set_ecdhe_public_p256]

private theorem ch_calc_lens {effSidLen ksPub sniExt alpnExt ckExt : Nat}
    (he : effSidLen ≤ 32) (hk : ksPub ≤ 65) (hs : sniExt ≤ 73)
    (ha : alpnExt ≤ 38) (hc : ckExt ≤ 132) :
    let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
    let bodyLen := 47 + effSidLen + extsLen
    let msgLen := 4 + bodyLen
    ((7 : BitVec 64) + 10 + 8 + (10 + BitVec.ofNat 64 ksPub) +
      BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt + BitVec.ofNat 64 ckExt =
      BitVec.ofNat 64 extsLen) ∧
    ((2 : BitVec 64) + 32 + 1 + BitVec.ofNat 64 effSidLen + 2 + 6 + 2 + 2 +
      BitVec.ofNat 64 extsLen = BitVec.ofNat 64 bodyLen) ∧
    ((4 : BitVec 64) + BitVec.ofNat 64 bodyLen = BitVec.ofNat 64 msgLen) ∧
    ((5#64 + BitVec.ofNat 64 msgLen).toNat = 5 + msgLen) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : ksPub < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sniExt < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : alpnExt < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ckExt < 2 ^ 64)]; omega
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : effSidLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 35 + ksPub + sniExt + alpnExt + ckExt < 2 ^ 64)]; omega
  · exact bv64_ofNat_add_eq (a := 4) (b := 47 + effSidLen + (35 + ksPub + sniExt + alpnExt + ckExt))
      (by omega)
  · rw [bv64_ofNat_add_eq (a := 5) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ch_exact_rec_eq (hs hsKp : SSL_HANDSHAKE)
    (effSid pub extSni extAlpn extCookie : List UInt8)
    (verLo : UInt8) (grp : BitVec 16) (ksPub sniExt alpnExt ckExt : Nat)
    (hGrp : chRecGroup hsKp = grp) (hHrr : hsKp.hrr_received = hs.hrr_received)
    (hVer : verLo = if hs.hrr_received ≠ 0#8 then 0x03 else 0x01)
    (hKs : ksPub = if grp = 0x0017#16 then 65 else 32)
    (hPubL : ksPub ≤ pub.length) (hRand : hsKp.client_random = hs.client_random)
    (hSni : extSni = if hsKp.sni_len ≠ 0#8 then
        encodeU16BE 0x0000 ++ encodeU16BE (5 + hsKp.sni_len.toNat) ++
        encodeU16BE (3 + hsKp.sni_len.toNat) ++ [0] ++ encodeU16BE hsKp.sni_len.toNat ++
        (c0ArrToByteList hsKp.sni).take hsKp.sni_len.toNat else [])
    (hAlpn : extAlpn = if hsKp.alpn_len ≠ 0#8 then
        encodeU16BE 0x0010 ++ encodeU16BE (2 + hsKp.alpn_len.toNat) ++
        encodeU16BE hsKp.alpn_len.toNat ++ (c0ArrToByteList hsKp.alpn).take hsKp.alpn_len.toNat
        else [])
    (hCk : extCookie = if hsKp.hrr_received ≠ 0#8 ∧ hsKp.hrr_had_cookie ≠ 0#8 then
        encodeU16BE 0x002c ++ encodeU16BE (2 + hsKp.hrr_cookie_len.toNat) ++
        encodeU16BE hsKp.hrr_cookie_len.toNat ++
        (c0ArrToByteList hsKp.hrr_cookie).take hsKp.hrr_cookie_len.toNat else [])
    (hSniL : extSni.length = sniExt) (hAlpnL : extAlpn.length = alpnExt)
    (hCkL : extCookie.length = ckExt) :
    let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
    let bodyLen := 47 + effSid.length + extsLen
    let msgLen := 4 + bodyLen
    (([22, 0x03, verLo] ++ encodeU16BE msgLen ++ [1] ++ encodeU24BE bodyLen ++
      [0x03, 0x03] ++ c0ArrToByteList hs.client_random ++ [UInt8.ofNat effSid.length] ++ effSid ++
      (encodeU16BE 6 ++ encodeU16BE 0x1302 ++ encodeU16BE 0x1301 ++ encodeU16BE 0x1303 ++
       [1, 0] ++ encodeU16BE extsLen ++
       encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304 ++
       encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++
         encodeU16BE 0x001d ++ encodeU16BE 0x0017 ++
       encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE 0x0807 ++
       encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPub) ++ encodeU16BE (4 + ksPub) ++
         encodeU16BE grp.toNat ++ encodeU16BE ksPub) ++
      pub.take ksPub ++ extSni ++ extAlpn ++ extCookie) =
      buildClientHelloRecBytes hsKp effSid pub) := by
  dsimp only; unfold buildClientHelloRecBytes buildClientHelloMsgBytes; dsimp only
  rw [← hSni, ← hAlpn, ← hCk, hGrp, hHrr, ← hVer, ← hKs, hRand]
  have hExtsL : (encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304 ++
      (encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++
        encodeU16BE 0x001d ++ encodeU16BE 0x0017) ++
      (encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE 0x0807) ++
      (encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPub) ++ encodeU16BE (4 + ksPub) ++
        encodeU16BE grp.toNat ++ encodeU16BE ksPub ++ pub.take ksPub) ++
      extSni ++ extAlpn ++ extCookie).length = 35 + ksPub + sniExt + alpnExt + ckExt := by
    simp only [List.length_append, hSniL, hAlpnL, hCkL, List.length_take_of_le hPubL,
      encodeU16BE, List.length_cons, List.length_nil]; omega
  have hBodyL : ([0x03, 0x03] ++ c0ArrToByteList hs.client_random ++
      [UInt8.ofNat effSid.length] ++ effSid ++
      (encodeU16BE 6 ++ encodeU16BE 0x1302 ++ encodeU16BE 0x1301 ++ encodeU16BE 0x1303) ++
      [1, 0] ++ encodeU16BE (35 + ksPub + sniExt + alpnExt + ckExt) ++
      (encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304 ++
       (encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++
         encodeU16BE 0x001d ++ encodeU16BE 0x0017) ++
       (encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE 0x0807) ++
       (encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPub) ++ encodeU16BE (4 + ksPub) ++
         encodeU16BE grp.toNat ++ encodeU16BE ksPub ++ pub.take ksPub) ++
       extSni ++ extAlpn ++ extCookie)).length =
      47 + effSid.length + (35 + ksPub + sniExt + alpnExt + ckExt) := by
    simp only [List.length_append, List.length_cons, List.length_nil, encodeU16BE,
      c0ArrToByteList_length, List.length_take_of_le hPubL, hSniL, hAlpnL, hCkL]; omega
  have hMsgL : ([1] ++ encodeU24BE (47 + effSid.length + (35 + ksPub + sniExt + alpnExt + ckExt)) ++
      ([0x03, 0x03] ++ c0ArrToByteList hs.client_random ++ [UInt8.ofNat effSid.length] ++ effSid ++
       (encodeU16BE 6 ++ encodeU16BE 0x1302 ++ encodeU16BE 0x1301 ++ encodeU16BE 0x1303) ++
       [1, 0] ++ encodeU16BE (35 + ksPub + sniExt + alpnExt + ckExt) ++
       (encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304 ++
        (encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++
          encodeU16BE 0x001d ++ encodeU16BE 0x0017) ++
        (encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE 0x0807) ++
        (encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPub) ++ encodeU16BE (4 + ksPub) ++
          encodeU16BE grp.toNat ++ encodeU16BE ksPub ++ pub.take ksPub) ++
        extSni ++ extAlpn ++ extCookie))).length =
      4 + (47 + effSid.length + (35 + ksPub + sniExt + alpnExt + ckExt)) := by
    rw [List.length_append, List.length_append, hBodyL]
    simp only [encodeU24BE, List.length_cons, List.length_nil]
  rw [hExtsL, hBodyL, hMsgL]; simp only [List.append_assoc]

/-! ## 2. Append-Accumulator Byte-Exact Writing Combinators -/

private theorem ch_let_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w : Nat} {a b : Arg Val (.bits w)}
    {k : Tup Val [.bits w] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k (Arg.val a + Arg.val b, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w, .bits w], code := .add (.bits w), args := (a, b, ()) } k) m := hk

private theorem ch_let_trunc {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w1 w2 : Nat} {a : Arg Val (.bits w1)}
    {k : Tup Val [.bits w2] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k ((Arg.val a).setWidth w2, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w1], code := .trunc w1 w2, args := (a, ()) } k) m := hk

private theorem ch_let_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w1 w2 : Nat} {a : Arg Val (.bits w1)}
    {k : Tup Val [.bits w2] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k ((Arg.val a).signExtend w2, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w1], code := .sext w1 w2, args := (a, ()) } k) m := hk

private theorem ch_let_zext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w1 w2 : Nat} {a : Arg Val (.bits w1)}
    {k : Tup Val [.bits w2] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k ((Arg.val a).setWidth w2, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w1], code := .zext w1 w2, args := (a, ()) } k) m := hk

private theorem wpRoInd_acc_u8 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outPtr : BitVec 64} {cap : Nat} {acc : List UInt8}
    {a_v : Arg Val i8} {a_ptr : Arg Val i64} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hm : (Eq (acc.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ⋆
      F) m)
    (hfit : acc.length + 1 ≤ cap) (hmax : cap < 2 ^ 64)
    (haddr : Arg.val a_ptr = outPtr + BitVec.ofNat 64 acc.length)
    (hk : ∀ m', (Eq ((acc ++ [UInt8.ofNat (Arg.val a_v).toNat]).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (acc.length + 1)) (cap - (acc.length + 1)) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i8) a_v a_ptr k) m := by
  have hsp := region_split_at (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) 1
    (by omega) (by omega)
  have hm1 : (region (outPtr + BitVec.ofNat 64 acc.length) 1 ⋆
      (region (outPtr + BitVec.ofNat 64 acc.length + 1#64) (cap - (acc.length + 1)) ⋆
        Eq (acc.At outPtr) ⋆ F)) m := by
    rw [hsp, show cap - acc.length - 1 = cap - (acc.length + 1) by omega] at hm; fperm hm
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm1
  obtain ⟨hst, hm2⟩ := store_byte_off (outPtr + BitVec.ofNat 64 acc.length) bs 1 0 (Arg.val a_v)
    _ m hbsL (by decide) (by decide) hm0
  rw [BitVec.add_zero] at hst hm2; rw [← haddr] at hst; refine ⟨hst, ?_⟩
  have hbs1 : bs.set 0 (UInt8.ofNat (Arg.val a_v).toNat) = [UInt8.ofNat (Arg.val a_v).toNat] := by
    rcases bs with _ | ⟨b, _ | _⟩ <;> try (simp at hbsL)
    rfl
  rw [hbs1] at hm2
  have hcat := Mem.At_append_sep acc [UInt8.ofNat (Arg.val a_v).toNat] outPtr (by simp; omega)
  exact hk _ (by
    rw [haddr, hcat, ← bv64_ofNat_add_eq (by omega : acc.length + 1 < 2 ^ 64), ← BitVec.add_assoc]
    fperm hm2)

private theorem wpRoInd_acc_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outPtr : BitVec 64} {cap : Nat} {acc : List UInt8}
    {a_ptr : Arg Val i64} {a_v : Arg Val i16} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hW : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec)
    (hm : (Eq (acc.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ⋆
      F) m)
    (hfit : acc.length + 2 ≤ cap) (hmax : cap < 2 ^ 64)
    (haddr : Arg.val a_ptr = outPtr + BitVec.ofNat 64 acc.length)
    (hk : ∀ m', (Eq ((acc ++ encodeU16BE (Arg.val a_v).toNat).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (acc.length + 2)) (cap - (acc.length + 2)) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "cw_write_u16_be" (as := [i64, i16]) (bs := []) (a_ptr, a_v, ()) k) m := by
  have hsp := region_split_at (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) 2
    (by omega) (by omega)
  have hm1 : (region (outPtr + BitVec.ofNat 64 acc.length) 2 ⋆
      (region (outPtr + BitVec.ofNat 64 acc.length + 2#64) (cap - (acc.length + 2)) ⋆
        Eq (acc.At outPtr) ⋆ F)) m := by
    rw [hsp, show cap - acc.length - 2 = cap - (acc.length + 2) by omega] at hm; fperm hm
  refine FC.Head.head_wpRoInd_call (vs := (outPtr + BitVec.ofNat 64 acc.length, Arg.val a_v, ()))
    (by simp [vals, haddr]) (hW _ m _ _ ⟨_, hm1, fun m' hm' => hk m' (by
      have hcat := Mem.At_append_sep acc (encodeU16BE (Arg.val a_v).toNat) outPtr
        (by simp [encodeU16BE]; omega)
      rw [hcat, ← bv64_ofNat_add_eq (by omega : acc.length + 2 < 2 ^ 64), ← BitVec.add_assoc]
      fperm hm')⟩)

private theorem wpRoInd_acc_u24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outPtr : BitVec 64} {cap : Nat} {acc : List UInt8}
    {a_ptr a_v : Arg Val i64} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hW : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec)
    (hm : (Eq (acc.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ⋆
      F) m)
    (hfit : acc.length + 3 ≤ cap) (hmax : cap < 2 ^ 64)
    (haddr : Arg.val a_ptr = outPtr + BitVec.ofNat 64 acc.length)
    (hk : ∀ m', (Eq ((acc ++ encodeU24BE (Arg.val a_v).toNat).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (acc.length + 3)) (cap - (acc.length + 3)) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "cw_write_u24_be" (as := [i64, i64]) (bs := []) (a_ptr, a_v, ()) k) m := by
  have hsp := region_split_at (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) 3
    (by omega) (by omega)
  have hm1 : (region (outPtr + BitVec.ofNat 64 acc.length) 3 ⋆
      (region (outPtr + BitVec.ofNat 64 acc.length + 3#64) (cap - (acc.length + 3)) ⋆
        Eq (acc.At outPtr) ⋆ F)) m := by
    rw [hsp, show cap - acc.length - 3 = cap - (acc.length + 3) by omega] at hm; fperm hm
  refine FC.Head.head_wpRoInd_call (vs := (outPtr + BitVec.ofNat 64 acc.length, Arg.val a_v, ()))
    (by simp [vals, haddr]) (hW _ m _ _ ⟨_, hm1, fun m' hm' => hk m' (by
      have hcat := Mem.At_append_sep acc (encodeU24BE (Arg.val a_v).toNat) outPtr
        (by simp [encodeU24BE]; omega)
      rw [hcat, ← bv64_ofNat_add_eq (by omega : acc.length + 3 < 2 ^ 64), ← BitVec.add_assoc]
      fperm hm')⟩)

private theorem wpRoInd_acc_copy_hs {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outPtr hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {cap srcOff n : Nat} {acc : List UInt8} {a_dst a_src a_n : Arg Val i64}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hM : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hm : (Eq (acc.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ⋆
      Eq (hs.At hsPtr) ⋆ F) m)
    (hfit : acc.length + n ≤ cap) (hmax : cap < 2 ^ 64) (hsFit : srcOff + n ≤ 2752)
    (hdst : Arg.val a_dst = outPtr + BitVec.ofNat 64 acc.length)
    (hsrc : Arg.val a_src = hsPtr + BitVec.ofNat 64 srcOff)
    (hn : Arg.val a_n = BitVec.ofNat 64 n)
    (hk : ∀ m', (Eq ((acc ++ (hs.toBytes.drop srcOff).take n).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (acc.length + n)) (cap - (acc.length + n)) ⋆
      Eq (hs.At hsPtr) ⋆ F) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (a_dst, a_src, a_n, ()) k) m := by
  let mid := (hs.toBytes.drop srcOff).take n
  have hml : mid.length = n :=
    List.length_take_of_le (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; omega)
  have hnt : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp := region_split_at (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) n
    (by omega) (by omega)
  have hm1 : (region (outPtr + BitVec.ofNat 64 acc.length) n ⋆
      (Eq (hs.At hsPtr) ⋆
        (region (outPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 n) (cap - (acc.length + n)) ⋆
        Eq (acc.At outPtr) ⋆ F))) m := by
    rw [hsp, show cap - acc.length - n = cap - (acc.length + n) by omega] at hm; fperm hm
  have hRead : ∀ mr, (Eq (hs.At hsPtr) ⋆
      (region (outPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 n) (cap - (acc.length + n)) ⋆
      Eq (acc.At outPtr) ⋆ F)) mr →
      ∃ R', (Eq (mid.At (hsPtr + BitVec.ofNat 64 srcOff)) ⋆ R') mr := fun mr hmr =>
    ⟨_, sep_slice_focus hsPtr hs.toBytes 2752 srcOff n _ mr
      (SSL_HANDSHAKE.toBytes_length hs) hsFit (by decide) hmr⟩
  refine FC.Head.head_wpRoInd_call
    (vs := (outPtr + BitVec.ofNat 64 acc.length, hsPtr + BitVec.ofNat 64 srcOff,
      BitVec.ofNat 64 n, ()))
    (by simp [vals, hdst, hsrc, hn])
    (hM _ m _ _ (Or.inr (Or.inr ⟨mid, _, hml.trans hnt.symm, by rw [hnt]; exact hm1,
      Or.inl hRead, fun m' hm' => hk m' (by
        have hcat := Mem.At_append_sep acc mid outPtr (by rw [hml]; omega)
        rw [hcat, ← bv64_ofNat_add_eq (by omega : acc.length + n < 2 ^ 64), ← BitVec.add_assoc]
        fperm hm')⟩)))

private theorem wpRoInd_acc_copy_disj {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outPtr srcPtr : BitVec 64} {cap n : Nat}
    {acc srcBs : List UInt8} {a_dst a_src a_n : Arg Val i64} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hM : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hm : (Eq (acc.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ⋆
      F) m)
    (hRead : BytesReadableDisj ro F m srcPtr srcBs)
    (hfit : acc.length + n ≤ cap) (hmax : cap < 2 ^ 64) (hSL : srcBs.length = n)
    (hdst : Arg.val a_dst = outPtr + BitVec.ofNat 64 acc.length)
    (hsrc : Arg.val a_src = srcPtr) (hn : Arg.val a_n = BitVec.ofNat 64 n)
    (hk : ∀ m', (Eq ((acc ++ srcBs).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (acc.length + n)) (cap - (acc.length + n)) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (a_dst, a_src, a_n, ()) k) m := by
  have hnt : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp := region_split_at (outPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) n
    (by omega) (by omega)
  have hm1 : (region (outPtr + BitVec.ofNat 64 acc.length) n ⋆
      ((region (outPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 n) (cap - (acc.length + n)) ⋆
        Eq (acc.At outPtr)) ⋆ F)) m := by
    rw [hsp, show cap - acc.length - n = cap - (acc.length + n) by omega] at hm; fperm hm
  have hReadCall := bytesReadableDisj_frame_l ro
    (region (outPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 n) (cap - (acc.length + n)) ⋆
      Eq (acc.At outPtr)) F m srcPtr srcBs hRead
  refine FC.Head.head_wpRoInd_call
    (vs := (outPtr + BitVec.ofNat 64 acc.length, srcPtr, BitVec.ofNat 64 n, ()))
    (by simp [vals, hdst, hsrc, hn])
    (hM _ m _ _ (Or.inr (Or.inr ⟨srcBs, _, hSL.trans hnt.symm, by rw [hnt]; exact hm1,
      bytesReadableDisj_to_memcpy ro _ m srcPtr srcBs hReadCall, fun m' hm' => hk m' (by
        have hcat := Mem.At_append_sep acc srcBs outPtr (by rw [hSL]; omega)
        rw [hcat, ← bv64_ofNat_add_eq (by omega : acc.length + n < 2 ^ 64), ← BitVec.add_assoc]
        fperm hm')⟩)))

/-! ## 3. Canonical Transcript-Update Call Helper -/

private theorem wpRoInd_tr_upd_ch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr outPtr : BitVec 64} {hsM : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {hdrBs msgBs trBuf : List UInt8} {a_tr a_msg a_len : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hTrStruct : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hsM.transcript.buffer
      (hsM.transcript.At (hsPtr + 48#64)))
    (hTrWf : TrBufWf hsM.transcript bt trBuf)
    (hhdrL : hdrBs.length = 5) (hmsgPos : 0 < msgBs.length) (hmsgLt : msgBs.length < 65536)
    (hStream : ∀ h, bt.err = false → bt.md? = some h →
      m.inter ro.mem = ∅ ∧ bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h)
    (htr : Arg.val a_tr = hsPtr + 48#64) (hmsg : Arg.val a_msg = outPtr + 5#64)
    (hlen : Arg.val a_len = BitVec.ofNat 64 msgBs.length)
    (hm : (Eq (hsM.At hsPtr) ⋆ TrBufMem hsM.transcript trBuf ⋆
      Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R) m)
    (hkErr : bt.err = true → wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkOvf : bt.err = false → bt.md?.isNone → bt.bufferCap - bt.buffer.length < msgBs.length →
      ∀ (tr' : SSL_TRANSCRIPT) m',
        TranscriptStructMem ro (hsPtr + 48#64) { bt with err := true } none
          hsM.transcript.buffer (tr'.At (hsPtr + 48#64)) →
        tr'.buffer = hsM.transcript.buffer →
        (Eq ((hsM.set_transcript tr').At hsPtr) ⋆ TrBufMem tr' trBuf ⋆
          Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R) m' →
        wpRoInd ro Γ Ψ Q X (k (0#32, ())) m')
    (hkOk : bt.err = false → ¬ (bt.md?.isNone ∧ bt.bufferCap - bt.buffer.length < msgBs.length) →
      let bt' := (bt.update msgBs).2
      ∀ (tr' : SSL_TRANSCRIPT) (trBuf' : List UInt8) m',
        TranscriptStructMem ro (hsPtr + 48#64) bt' cid?
          hsM.transcript.buffer (tr'.At (hsPtr + 48#64)) →
        tr'.buffer = hsM.transcript.buffer →
        TrBufWf tr' bt' trBuf' →
        (bt.md?.isNone →
          trBuf'.take (bt.buffer.length + msgBs.length) = trBuf.take bt.buffer.length ++ msgBs) →
        (bt.md?.isSome → trBuf' = trBuf) →
        (Eq ((hsM.set_transcript tr').At hsPtr) ⋆ TrBufMem tr' trBuf' ⋆
          Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R) m' →
        wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_transcript_update" (as := [i64, i64, i64]) (bs := [i32])
      (a_tr, a_msg, a_len, ()) k) m := by
  have hTrF := hs_sub_focus hsPtr hsM 48 248 hsM.transcript.toBytes
    (TrBufMem hsM.transcript trBuf ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R) m (by decide)
    (SSL_HANDSHAKE.slice_transcript hsM) (by fperm hm)
  have hTrMem : (TranscriptStructMem ro (hsPtr + 48#64) bt cid? hsM.transcript.buffer ⋆
      (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
        Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ TrBufMem hsM.transcript trBuf ⋆
        Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R)) m :=
    sep_mono (P := Eq (hsM.transcript.toBytes.At (hsPtr + 48#64)))
      (fun _ hx => by subst hx; exact hTrStruct) (by fperm hTrF)
  have hlenNat : (BitVec.ofNat 64 msgBs.length).toNat = msgBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine FC.Head.head_wpRoInd_call
    (vs := (hsPtr + 48#64, outPtr + 5#64, BitVec.ofNat 64 msgBs.length, ()))
    (by simp [vals, htr, hmsg, hlen]) (hTrUpd _ m _ _ ?_)
  by_cases herr : bt.err = true
  · refine ⟨bt, cid?, hsM.transcript.buffer,
      Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
        Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ TrBufMem hsM.transcript trBuf ⋆
        Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R, ?_⟩
    simp only [herr, ↓reduceIte]; exact ⟨hTrMem, hkErr herr⟩
  · have herrF : bt.err = false := by cases h : bt.err <;> simp_all
    cases hmd : bt.md? with
    | some h =>
      refine ⟨bt, cid?, hsM.transcript.buffer,
        Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
          Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ TrBufMem hsM.transcript trBuf ⋆
          Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R, ?_⟩
      simp only [herrF, Bool.false_eq_true, ↓reduceIte, hmd]
      obtain ⟨hdisj, hmaxH⟩ := hStream h herrF hmd
      have hRead : TrFrameBytesReadable ro m
          (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
            Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ TrBufMem hsM.transcript trBuf ⋆
            Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R) (outPtr + 5#64) msgBs := by
        intro mr hmr
        have hsp := Mem.At_append_sep hdrBs msgBs outPtr (by omega)
        rw [hhdrL] at hsp; rw [hsp] at hmr; exact ⟨_, by fperm hmr⟩
      refine ⟨msgBs, hlenNat.symm, hmaxH, hdisj, hTrMem, hRead, fun m' hm' => ?_⟩
      obtain ⟨_, mRest, hu, hd, hTr', hRest⟩ := sep_iff.mp hm'
      obtain ⟨tr', rfl, hbuf', _, _⟩ := transcriptStructMem_to_struct hTr'
      have hmTr : (Eq (tr'.toBytes.At (hsPtr + 48#64)) ⋆
          (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
            (Eq ((hsM.toBytes.take 48).At hsPtr) ⋆
              (TrBufMem hsM.transcript trBuf ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R)))) m' := by
        fperm (sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mRest, hu, hd, rfl, hRest⟩)
      have hunf := hs_sub_unfocus hsPtr hsM (hsM.set_transcript tr') 48 248 tr'.toBytes _ m'
        (by decide) (SSL_TRANSCRIPT.toBytes_length tr')
        (SSL_HANDSHAKE.set_transcript_toBytes hsM tr') hmTr
      have hbt' : (bt.update msgBs).2 = { bt with hashedMsgs := bt.hashedMsgs ++ msgBs } := by
        simp [BufferedTranscript.update, herrF, hmd]
      have hwf' : TrBufWf tr' (bt.update msgBs).2 trBuf := by
        rw [hbt']; rcases hTrWf with ⟨h0, hnil, _⟩ | ⟨hne, hL, htk⟩
        · left; exact ⟨hbuf'.trans h0, hnil, fun _ hnone => by simp [hmd] at hnone⟩
        · right; exact ⟨hbuf'.symm ▸ hne, hL, htk⟩
      have htrBufEq : TrBufMem tr' trBuf = TrBufMem hsM.transcript trBuf := by
        simp [TrBufMem, hbuf']
      exact hkOk herrF (by simp [hmd]) tr' trBuf m' hTr' hbuf' hwf'
        (fun h => by simp [hmd] at h) (fun _ => rfl) (by rw [htrBufEq]; fperm hunf)
    | none =>
      have ⟨_, _, _, hcapLt, hle⟩ := transcriptStructMem_hdr hTrStruct
      have hcidNone : cid? = none := by
        unfold TranscriptStructMem at hTrStruct; rw [hmd] at hTrStruct; exact hTrStruct.2.2.1
      subst hcidNone
      by_cases hovf : bt.bufferCap - bt.buffer.length < msgBs.length
      · refine ⟨bt, none, hsM.transcript.buffer,
          Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
            Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ TrBufMem hsM.transcript trBuf ⋆
            Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R, ?_⟩
        simp only [herrF, Bool.false_eq_true, ↓reduceIte, hmd, hlenNat, hovf]
        refine ⟨hTrMem, fun m' hm' => ?_⟩
        obtain ⟨_, mRest, hu, hd, hTr', hRest⟩ := sep_iff.mp hm'
        obtain ⟨tr', rfl, hbuf', _, _⟩ := transcriptStructMem_to_struct hTr'
        have hmTr : (Eq (tr'.toBytes.At (hsPtr + 48#64)) ⋆
            (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
              (Eq ((hsM.toBytes.take 48).At hsPtr) ⋆
                (TrBufMem hsM.transcript trBuf ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R)))) m' := by
          fperm (sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mRest, hu, hd, rfl, hRest⟩)
        have hunf := hs_sub_unfocus hsPtr hsM (hsM.set_transcript tr') 48 248 tr'.toBytes _ m'
          (by decide) (SSL_TRANSCRIPT.toBytes_length tr')
          (SSL_HANDSHAKE.set_transcript_toBytes hsM tr') hmTr
        have htrBufEq : TrBufMem tr' trBuf = TrBufMem hsM.transcript trBuf := by
          simp [TrBufMem, hbuf']
        exact hkOvf herrF (by simp [hmd]) hovf tr' m' (by rwa [hmd]) hbuf'
          (by rw [htrBufEq]; fperm hunf)
      · refine ⟨bt, none, hsM.transcript.buffer,
          Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
            Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R, ?_⟩
        simp only [herrF, Bool.false_eq_true, ↓reduceIte, hmd, hlenNat, hovf]
        have hbufNe : hsM.transcript.buffer ≠ 0#64 := by
          rcases hTrWf with ⟨h0, _, hcap0⟩ | ⟨hne, _, _⟩
          · have hc0 := hcap0 herrF (by simp [hmd]); omega
          · exact hne
        have htrBufM := trBuf_to_transcriptBufMem hbufNe hTrWf hle hcapLt
          (by fperm hTrMem : (TrBufMem hsM.transcript trBuf ⋆ _) m)
        have hStateM : (TranscriptStateMem ro (hsPtr + 48#64) bt none hsM.transcript.buffer ⋆
            (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
              Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R)) m := by
          unfold TranscriptStateMem; fperm htrBufM
        have hRead : TrFrameBytesReadable ro m
            (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
              Eq ((hsM.toBytes.take 48).At hsPtr) ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R)
            (outPtr + 5#64) msgBs := by
          intro mr hmr
          have hsp := Mem.At_append_sep hdrBs msgBs outPtr (by omega)
          rw [hhdrL] at hsp; rw [hsp] at hmr; exact ⟨_, by fperm hmr⟩
        refine ⟨msgBs, rfl, hStateM, hRead, fun m' hm' => ?_⟩
        have hbt' : (bt.update msgBs).2 = { bt with buffer := bt.buffer ++ msgBs } := by
          simp [BufferedTranscript.update, herrF, hmd, hovf]
        unfold TranscriptStateMem at hm'
        obtain ⟨mS, mRest, hu, hd, hS, hRest⟩ := sep_iff.mp hm'
        obtain ⟨mTr, mBuf, huS, hdS, hTr', hBuf'⟩ := sep_iff.mp hS
        obtain ⟨tr', rfl, hbuf', _, _⟩ := transcriptStructMem_to_struct hTr'
        unfold TranscriptBufMem at hBuf'
        obtain ⟨tailBs, htailL, hBufEq⟩ := region_sep_elim
          (by fperm hBuf' : (region _ _ ⋆ Eq (((bt.update msgBs).2.buffer).At _)) mBuf)
        let trBuf' := (bt.update msgBs).2.buffer ++ tailBs
        have htrBuf'L : trBuf'.length = bt.bufferCap := by
          simp only [trBuf', hbt', List.length_append, htailL]; omega
        have hBufAt : Eq (trBuf'.At hsM.transcript.buffer) mBuf := by
          have hsp := Mem.At_append_sep (bt.update msgBs).2.buffer tailBs hsM.transcript.buffer
            (by rw [← List.length_append]; change trBuf'.length ≤ 2 ^ 64; omega)
          rw [hsp]; fperm hBufEq
        have hmTr : (Eq (tr'.toBytes.At (hsPtr + 48#64)) ⋆
            (Eq ((hsM.toBytes.drop 296).At (hsPtr + 48#64 + 248#64)) ⋆
              (Eq ((hsM.toBytes.take 48).At hsPtr) ⋆
                (TrBufMem tr' trBuf' ⋆ Eq ((hdrBs ++ msgBs).At outPtr) ⋆ R)))) m' := by
          have hbufMem : TrBufMem tr' trBuf' mBuf := by
            rw [TrBufMem, ite_eq_right (hbuf'.symm ▸ hbufNe), hbuf']; exact hBufAt
          fperm (sep_iff.mpr ⟨mS, mRest, hu, hd,
            sep_iff.mpr ⟨tr'.At (hsPtr + 48#64), mBuf, huS, hdS, rfl, hbufMem⟩, hRest⟩)
        have hunf := hs_sub_unfocus hsPtr hsM (hsM.set_transcript tr') 48 248 tr'.toBytes _ m'
          (by decide) (SSL_TRANSCRIPT.toBytes_length tr')
          (SSL_HANDSHAKE.set_transcript_toBytes hsM tr') hmTr
        have htrTk : trBuf.take bt.buffer.length = bt.buffer := by
          rcases hTrWf with ⟨h0, _⟩ | ⟨_, _, htk⟩
          · exact absurd h0 hbufNe
          · exact htk
        have hwf' : TrBufWf tr' (bt.update msgBs).2 trBuf' := by
          right; refine ⟨hbuf'.symm ▸ hbufNe, by simp [hbt', htrBuf'L], ?_⟩
          simp [trBuf']
        exact hkOk herrF (by simp [hmd, hovf]) tr' trBuf' m' hTr' hbuf' hwf'
          (fun _ => by
            rw [htrTk]
            have hEq : trBuf' = (bt.buffer ++ msgBs) ++ tailBs := by simp [trBuf', hbt']
            rw [hEq, ← List.length_append, List.take_left])
          (fun h => by simp [hmd] at h) (by fperm hunf)

local macro "ch_lets" : tactic =>
  `(tactic| repeat
    first | apply ch_let_add | apply ch_let_trunc | apply ch_let_sext | apply ch_let_zext)

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
                   (ftactic => fail_if_success (with_reducible apply is_wpRoInd_store)); fstep))

private theorem ch_bv64_add_ofNat {p : BitVec 64} {a b : BitVec 64} (h : a.toNat = b.toNat) :
    p + a = p + b := congrArg (p + ·) (BitVec.eq_of_toNat_eq h)

private theorem ch_trunc16_toNat {n : Nat} (h : n < 65536) :
    ((BitVec.ofNat 64 n).setWidth 16).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem ch_trunc16_add_toNat {a b : Nat} (h : a + b < 65536) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b).setWidth 16).toNat = a + b := by
  rw [bv64_ofNat_add_eq (by omega), ch_trunc16_toNat h]

private theorem bv64_sext_2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := rfl
private theorem bv64_sext_3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := rfl
private theorem bv64_sext_4 : BitVec.signExtend 64 (4 : BitVec 32) = 4#64 := rfl
private theorem bv64_sext_6 : BitVec.signExtend 64 (6 : BitVec 32) = 6#64 := rfl
private theorem bv64_sext_38 : BitVec.signExtend 64 (38 : BitVec 32) = 38#64 := rfl

private theorem ch_ptr_add_ofNat {p : BitVec 64} {a b : Nat} (h : a = b) :
    p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b := h ▸ rfl

local macro "ch_bv_eq" : tactic =>
  `(tactic| (try simp only [BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add]
             try exact ch_ptr_add_ofNat (by simp +arith only)))

local macro "ch_step " h:term " using " hb:ident : tactic =>
  `(tactic| (ch_lets; rename_i hmOld
             refine $h hmOld (Nat.le_trans (by simp +arith only) $hb) ?_ fun _ _ => ?_
             · simp only [Arg.val, lift2, bv64_signExtend_zero, bv64_sext_0, bv64_sext_1,
                 bv64_sext_2, bv64_sext_3, bv64_sext_4, bv64_sext_5, bv64_sext_6, bv64_sext_38,
                 BitVec.add_assoc, BitVec.add_zero]
               try simp only [BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add]
               try exact ch_ptr_add_ofNat (by simp +arith only)
             clear hmOld))

private theorem ch_read_disj_pin {ro : RoState} {hsPtr outPtr outLenPtr sessIdPtr : BitVec 64}
    {hs hsX : SSL_HANDSHAKE} {trBuf out0Bs outCurBs sidBs : List UInt8}
    {oldOutLen : BitVec 64} {R : Mem 64 → Prop} {m mX mRest0 : Mem 64}
    (hOutL : out0Bs.length = outCurBs.length)
    (hRest0 : (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R) mRest0)
    (hmFix : (Eq (hs.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m)
    (hmX : (Eq (hsX.At hsPtr) ⋆ Eq (outCurBs.At outPtr) ⋆ Eq mRest0) mX)
    (hRead : BytesReadableDisj ro R m sessIdPtr sidBs) :
    BytesReadableDisj ro (Eq (hsX.At hsPtr) ⋆ Eq mRest0) mX sessIdPtr sidBs := by
  rcases hRead with hram | ⟨hdisj, hro⟩
  · left; intro mr hmr
    obtain ⟨mH, _, hu1, hd1, _, rfl⟩ := sep_iff.mp hmr
    obtain ⟨mTB, mR', hu2, hd2, _, hR'⟩ := sep_iff.mp
      (by fperm hRest0 : ((TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen) ⋆ R) mRest0)
    obtain ⟨R', hR''⟩ := hram mR' hR'
    exact ⟨_, by fperm (sep_iff.mpr ⟨mH, mRest0, hu1, hd1, rfl,
      sep_iff.mpr ⟨mTB, mR', hu2, hd2, rfl, hR''⟩⟩)⟩
  · exact Or.inr ⟨sep_inter_empty_preserve
      (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length]) hOutL hdisj hmFix hmX,
      hro⟩

/-! ## 4. Compact Postcondition Bundle & Lifted Sub-Lemmas (`<= 400` LOC/decl) -/

private def ChCoreTailInst (ro : RoState) (Q : Post [i32])
    (hsPtr outPtr outLenPtr outCap : BitVec 64) (m : Mem 64) (hs hsKp : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (effSid trBuf : List UInt8)
    (outBufCap : Nat) (oldOutLen : BitVec 64) (R : Mem 64 → Prop)
    (kpOk : BitVec 32) (pub : List UInt8) : Prop :=
  let recBs := buildClientHelloRecBytes hsKp effSid pub
  let msgBs := buildClientHelloMsgBytes hsKp effSid pub
  (recBs.length ≤ outCap.toNat → recBs.length ≤ outBufCap) ∧
  (∀ h, bt.err = false → bt.md? = some h → recBs.length ≤ outCap.toNat →
    m.inter ro.mem = ∅ ∧ bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h) ∧
  if kpOk = 0#32 ∨ outCap.toNat < recBs.length then
    ∀ m', (Eq (hsKp.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outBufCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m' → Q (0#32, ()) m'
  else
    let hsMask := hsKp.set_ch_exts_sent_mask (chRecExtMask hs)
    if bt.err then
      ∀ m', (Eq (hsMask.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        Eq (recBs.At outPtr) ⋆
        region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
        cell64 outLenPtr oldOutLen ⋆ R) m' → Q (0#32, ()) m'
    else if bt.md?.isNone ∧ bt.bufferCap - bt.buffer.length < msgBs.length then
      ∀ (tr' : SSL_TRANSCRIPT) m',
        TranscriptStructMem ro (hsPtr + 48#64) { bt with err := true } none
          hs.transcript.buffer (tr'.At (hsPtr + 48#64)) →
        tr'.buffer = hs.transcript.buffer →
        let hsErr := hsMask.set_transcript tr'
        (Eq (hsErr.At hsPtr) ⋆ TrBufMem tr' trBuf ⋆ Eq (recBs.At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
          cell64 outLenPtr oldOutLen ⋆ R) m' → Q (0#32, ()) m'
    else
      let bt' := (bt.update msgBs).2
      ∀ (tr' : SSL_TRANSCRIPT) (trBuf' : List UInt8) m',
        TranscriptStructMem ro (hsPtr + 48#64) bt' cid?
          hs.transcript.buffer (tr'.At (hsPtr + 48#64)) →
        tr'.buffer = hs.transcript.buffer →
        TrBufWf tr' bt' trBuf' →
        (bt.md?.isNone → trBuf'.take (bt.buffer.length + msgBs.length) =
          trBuf.take bt.buffer.length ++ msgBs) →
        (bt.md?.isSome → trBuf' = trBuf) →
        let hsFin := (hsMask.set_transcript tr').set_ch1_sent 1#8
        (Eq (hsFin.At hsPtr) ⋆ TrBufMem tr' trBuf' ⋆ Eq (recBs.At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 recBs.length) ⋆ R) m' → Q (1#32, ()) m'

private def ChCoreTail (ro : RoState) (Q : Post [i32])
    (hsPtr outPtr outLenPtr outCap : BitVec 64) (m : Mem 64) (hs : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (sidBs trBuf : List UInt8)
    (outBufCap : Nat) (oldOutLen : BitVec 64) (R : Mem 64 → Prop) : Prop :=
  let grp := chRecGroup hs
  let effSid := if hs.hrr_received = 0#8 then sidBs
    else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat
  let (p256Ok, priv', pubP) := cwGenKeypairP256Pure hs.ecdhe_private
  let pubX := cwGenKeypairX25519Pure hs.ecdhe_private
  let kpOk : BitVec 32 := if grp = 0x0017#16 then p256Ok else 1#32
  let hsKp := chBuildHsPreTr hs sidBs priv' pubX pubP
  let pub := if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX
  ChCoreTailInst ro Q hsPtr outPtr outLenPtr outCap m hs hsKp bt cid? effSid trBuf
    outBufCap oldOutLen R kpOk pub

private theorem chCoreTail_inst {ro : RoState} {Q : Post [i32]}
    {hsPtr outPtr outLenPtr outCap : BitVec 64} {m : Mem 64} {hs hsKp : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {sidBs effSid trBuf : List UInt8}
    {outBufCap : Nat} {oldOutLen : BitVec 64} {R : Mem 64 → Prop}
    {kpOk p256Ok : BitVec 32} {priv' pubX : C0Arr (BitVec 8) 32} {pubP : C0Arr (BitVec 8) 65}
    (hTail : ChCoreTail ro Q hsPtr outPtr outLenPtr outCap m hs bt cid? sidBs trBuf
      outBufCap oldOutLen R)
    (hP256 : cwGenKeypairP256Pure hs.ecdhe_private = (p256Ok, priv', pubP))
    (hPubX : pubX = cwGenKeypairX25519Pure hs.ecdhe_private)
    (hEff : effSid = if hs.hrr_received = 0#8 then sidBs
      else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat)
    (hKpOk : kpOk = if chRecGroup hs = 0x0017#16 then p256Ok else 1#32)
    (hHsKp : hsKp = chBuildHsPreTr hs sidBs priv' pubX pubP) :
    ChCoreTailInst ro Q hsPtr outPtr outLenPtr outCap m hs hsKp bt cid? effSid trBuf
      outBufCap oldOutLen R kpOk
      (if chRecGroup hs = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX) := by
  dsimp only [ChCoreTail] at hTail
  rwa [hP256, ← hPubX, ← hEff, ← hKpOk, ← hHsKp] at hTail

private structure ChTrPack (ro : RoState) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (trBuf : List UInt8) : Prop where
  trStruct : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
    (hs.transcript.At (hsPtr + 48#64))
  trWf : TrBufWf hs.transcript bt trBuf

private structure ChCoreArgs (ro : RoState) (Q : Post [i32]) where
  hsPtr : BitVec 64
  sessIdPtr : BitVec 64
  sidLen : BitVec 64
  outPtr : BitVec 64
  outLenPtr : BitVec 64
  outCap : BitVec 64
  m : Mem 64
  hs : SSL_HANDSHAKE
  bt : BufferedTranscript
  cid? : Option Tls13Cipher
  sidBs : List UInt8
  trBuf : List UInt8
  outBufCap : Nat
  oldOutLen : BitVec 64
  R : Mem 64 → Prop
  hnnHs : hsPtr ≠ 0#64
  hnnOut : outPtr ≠ 0#64
  hnnOutLen : outLenPtr ≠ 0#64
  hSidLe : sidLen.toNat ≤ 32
  hHrrOk : hs.hrr_received = 0#8 → sidLen ≠ 0#64 → sessIdPtr ≠ 0#64
  hPtrValid : HsPtrValid hsPtr
  hOutBufMax : outBufCap < 2 ^ 64
  hSidHs : hs.legacy_session_id_len.toNat ≤ 32
  hSniL : hs.sni_len.toNat ≤ 64
  hAlpnL : hs.alpn_len.toNat ≤ 32
  hCkL : hs.hrr_cookie_len.toNat ≤ 126
  hSidBsL : sidBs.length = sidLen.toNat
  hTrPack : ChTrPack ro hsPtr hs bt cid? trBuf
  hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
    region outPtr outBufCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m
  hSidRead : hs.hrr_received = 0#8 → sidLen ≠ 0#64 → BytesReadableDisj ro R m sessIdPtr sidBs
  hTail : ChCoreTail ro Q hsPtr outPtr outLenPtr outCap m hs bt cid? sidBs trBuf
    outBufCap oldOutLen R

private def ChAccState (outPtr hsPtr : BitVec 64) (outBufCap : Nat) (hsKp : SSL_HANDSHAKE)
    (mRest0 : Mem 64) (acc : List UInt8) (n : Nat) (m : Mem 64) : Prop :=
  acc.length = n ∧
  (Eq (acc.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 n) (outBufCap - n) ⋆
    (Eq (hsKp.At hsPtr) ⋆ Eq mRest0)) m

private structure ChAccOps (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (Q : Post [i32]) (X : XPost) (outPtr hsPtr : BitVec 64) (outBufCap : Nat)
    (hsKp : SSL_HANDSHAKE) (mRest0 : Mem 64) where
  u8 : ∀ {acc : List UInt8} {n : Nat} {a_v : Arg Val i8} {a_ptr : Arg Val i64} {m_ : Mem 64}
    {k : Expr Val Cont [i32]},
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 acc n m_ →
    n + 1 ≤ outBufCap → Arg.val a_ptr = outPtr + BitVec.ofNat 64 n →
    (∀ m', ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (acc ++ [UInt8.ofNat (Arg.val a_v).toNat]) (n + 1) m' → wpRoInd ro Γ Ψ Q X k m') →
    wpRoInd ro Γ Ψ Q X (.store (t := i8) a_v a_ptr k) m_
  u16 : ∀ {acc : List UInt8} {n : Nat} {a_ptr : Arg Val i64} {a_v : Arg Val i16} {m_ : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]},
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 acc n m_ →
    n + 2 ≤ outBufCap → Arg.val a_ptr = outPtr + BitVec.ofNat 64 n →
    (∀ m', ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (acc ++ encodeU16BE (Arg.val a_v).toNat) (n + 2) m' → wpRoInd ro Γ Ψ Q X (k ()) m') →
    wpRoInd ro Γ Ψ Q X (.call "cw_write_u16_be" (as := [i64, i16]) (bs := [])
      (a_ptr, a_v, ()) k) m_
  u24 : ∀ {acc : List UInt8} {n : Nat} {a_ptr a_v : Arg Val i64} {m_ : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]},
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 acc n m_ →
    n + 3 ≤ outBufCap → Arg.val a_ptr = outPtr + BitVec.ofNat 64 n →
    (∀ m', ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (acc ++ encodeU24BE (Arg.val a_v).toNat) (n + 3) m' → wpRoInd ro Γ Ψ Q X (k ()) m') →
    wpRoInd ro Γ Ψ Q X (.call "cw_write_u24_be" (as := [i64, i64]) (bs := [])
      (a_ptr, a_v, ()) k) m_
  cpy : ∀ {acc : List UInt8} {n srcOff klen : Nat} {a_dst a_src a_n : Arg Val i64} {m_ : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i32]},
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 acc n m_ →
    n + klen ≤ outBufCap → srcOff + klen ≤ 2752 →
    Arg.val a_dst = outPtr + BitVec.ofNat 64 n →
    Arg.val a_src = hsPtr + BitVec.ofNat 64 srcOff → Arg.val a_n = BitVec.ofNat 64 klen →
    (∀ m', ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (acc ++ (hsKp.toBytes.drop srcOff).take klen) (n + klen) m' → wpRoInd ro Γ Ψ Q X (k ()) m') →
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (a_dst, a_src, a_n, ()) k) m_

private theorem mkChAccOps {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {Q : Post [i32]} {X : XPost}
    {outPtr hsPtr : BitVec 64} {outBufCap : Nat} {hsKp : SSL_HANDSHAKE} {mRest0 : Mem 64}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hWriteU16 : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec)
    (hWriteU24 : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec)
    (hOutBufMax : outBufCap < 2 ^ 64) :
    ChAccOps ro Γ Ψ Q X outPtr hsPtr outBufCap hsKp mRest0 :=
  ⟨fun ⟨hL, hm⟩ h1 h2 hk => by
      subst hL; exact wpRoInd_acc_u8 hm h1 hOutBufMax h2 (fun m' hm' => hk m' ⟨by simp, hm'⟩),
   fun ⟨hL, hm⟩ h1 h2 hk => by
      subst hL; exact wpRoInd_acc_u16 hWriteU16 hm h1 hOutBufMax h2
        (fun m' hm' => hk m' ⟨by simp [encodeU16BE], hm'⟩),
   fun ⟨hL, hm⟩ h1 h2 hk => by
      subst hL; exact wpRoInd_acc_u24 hWriteU24 hm h1 hOutBufMax h2
        (fun m' hm' => hk m' ⟨by simp [encodeU24BE], hm'⟩),
   fun ⟨hL, hm⟩ h1 h2 h3 h4 h5 hk => by
      subst hL; exact wpRoInd_acc_copy_hs (hs := hsKp) (F := Eq mRest0) hMemcpy
        (by fperm hm) h1 hOutBufMax h2 h3 h4 h5
        (fun m' hm' => hk m' ⟨by
          rw [List.length_append, List.length_take_of_le
            (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; omega)],
          by fperm hm'⟩)⟩

private theorem ch_hrr0_sid_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr outPtr outLenPtr sessIdPtr sidLen : BitVec 64}
    {hs h0 : SSL_HANDSHAKE} {trBuf out0Bs sidBs : List UInt8} {oldOutLen : BitVec 64}
    {R : Mem 64 → Prop} {m mS mRest0 : Mem 64} {a_dst a_src a_n : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hSidLe : sidLen.toNat ≤ 32) (hSidBsL : sidBs.length = sidLen.toNat)
    (hRest0 : (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R) mRest0)
    (hmFix : (Eq (hs.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m)
    (hmSFix : (Eq (h0.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) mS)
    (hSidRead : BytesReadableDisj ro R m sessIdPtr sidBs)
    (hdst : Arg.val a_dst = hsPtr + 2280#64) (hsrc : Arg.val a_src = sessIdPtr)
    (hn : Arg.val a_n = sidLen)
    (hk : ∀ m1, (Eq ((h0.set_legacy_session_id
        (Spec.Ssl.HandshakeClient.c0ArrSetPrefix h0.legacy_session_id sidBs)).At hsPtr) ⋆
        Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m1 → wpRoInd ro Γ Ψ Q X (k ()) m1) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (a_dst, a_src, a_n, ()) k) mS := by
  have hmF := hs_arr_prefix_focus hsPtr h0 2280 32 sidLen.toNat
    (Eq (out0Bs.At outPtr) ⋆ Eq mRest0) mS (by decide) (by omega) (by fperm hmSFix)
  refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2280#64, sessIdPtr, sidLen, ()))
    (by simp [vals, hdst, hsrc, hn])
    (hMemcpy _ mS _ _ (Or.inr (Or.inr ⟨sidBs, _, hSidBsL, by fperm hmF, by
      rcases hSidRead with hram | ⟨hdisj, hro⟩
      · left; intro mr hmr
        obtain ⟨_, _, hu', hd', _, rfl⟩ := sep_iff.mp (by fperm hmr : (_ ⋆ Eq mRest0) mr)
        obtain ⟨_, mR', hu2, hd2, _, hR'⟩ := sep_iff.mp (by
          fperm hRest0 : ((TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen) ⋆ R) mRest0)
        obtain ⟨R', hR''⟩ := hram mR' hR'
        exact ⟨_, by fperm (sep_iff.mpr ⟨_, mRest0, hu', hd', rfl,
          sep_iff.mpr ⟨_, mR', hu2, hd2, rfl, hR''⟩⟩)⟩
      · exact Or.inr ⟨sep_inter_empty_preserve (by rw [SSL_HANDSHAKE.toBytes_length,
          SSL_HANDSHAKE.toBytes_length]) rfl hdisj hmFix hmSFix, hro⟩,
      fun m1 hm1 => ?_⟩)))
  let h1 := h0.set_legacy_session_id
    (Spec.Ssl.HandshakeClient.c0ArrSetPrefix h0.legacy_session_id sidBs)
  have hm1a : (Eq (sidBs.At (hsPtr + BitVec.ofNat 64 2280)) ⋆
      (Eq ((h0.toBytes.drop (2280 + sidBs.length)).At
        (hsPtr + BitVec.ofNat 64 2280 + BitVec.ofNat 64 sidBs.length)) ⋆
        (Eq ((h0.toBytes.take 2280).At hsPtr) ⋆
          (Eq (out0Bs.At outPtr) ⋆ Eq mRest0)))) m1 := by rw [hSidBsL]; fperm hm1
  exact hk m1 (by fperm (hs_arr_prefix_unfocus hsPtr h0 h1 2280 h0.legacy_session_id sidBs
    (Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m1 (by decide) (by omega)
    (SSL_HANDSHAKE.slice_legacy_session_id h0)
    (SSL_HANDSHAKE.set_legacy_session_id_toBytes h0 _) hm1a))

private theorem ch_unpin_raw {hsPtr outPtr outLenPtr : BitVec 64} {hs hsX : SSL_HANDSHAKE}
    {trBuf out0Bs : List UInt8} {outBufCap : Nat} {oldOutLen : BitVec 64}
    {R : Mem 64 → Prop} {mX mRest0 : Mem 64} (hout0L : out0Bs.length = outBufCap)
    (hRest0 : (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R) mRest0)
    (hmX : (Eq (hsX.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) mX) :
    (Eq (hsX.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outBufCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) mX := by
  obtain ⟨m12, _, hu, hd, h12, rfl⟩ := sep_iff.mp hmX
  have hR := sep_iff.mpr ⟨m12, mRest0, hu, hd, h12, hRest0⟩
  fperm (sep_mono (P' := region outPtr outBufCap)
    (fun _ hx => ⟨out0Bs, hout0L, hx.symm⟩) (by fperm hR : (Eq (out0Bs.At outPtr) ⋆ _) mX))

private theorem ch_disj_mM {ro : RoState} {hsPtr outPtr : BitVec 64}
    {hs hsMask : SSL_HANDSHAKE} {out0Bs recBs : List UInt8} {outBufCap : Nat}
    {m mM mRest0 : Mem 64} (hout0L : out0Bs.length = outBufCap) (hrecLe : recBs.length ≤ outBufCap)
    (hOutBufMax : outBufCap < 2 ^ 64) (hdisj0 : m.inter ro.mem = ∅)
    (hmFix : (Eq (hs.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m)
    (hmMaskPin : (Eq (hsMask.At hsPtr) ⋆ Eq (recBs.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆ Eq mRest0) mM) :
    mM.inter ro.mem = ∅ := by
  obtain ⟨tailOut, htailL, hmFlat⟩ := region_sep_elim
    (by fperm hmMaskPin : (region (outPtr + BitVec.ofNat 64 recBs.length)
      (outBufCap - recBs.length) ⋆ _) mM)
  have hmCat : (Eq (hsMask.At hsPtr) ⋆ Eq ((recBs ++ tailOut).At outPtr) ⋆ Eq mRest0) mM := by
    have hsp := Mem.At_append_sep recBs tailOut outPtr (by rw [htailL]; omega)
    rw [hsp]; fperm hmFlat
  exact sep_inter_empty_preserve (by rw [SSL_HANDSHAKE.toBytes_length,
    SSL_HANDSHAKE.toBytes_length]) (by rw [hout0L, List.length_append, htailL]; omega)
    hdisj0 hmFix hmCat

private theorem ch_mask_unpin {hsPtr outPtr outLenPtr : BitVec 64}
    {hs hsMask : SSL_HANDSHAKE} {trBuf hdrBs msgBs recBs : List UInt8}
    {outBufCap : Nat} {oldOutLen : BitVec 64} {R : Mem 64 → Prop} {mM mRest0 : Mem 64}
    (hTrMask : hsMask.transcript = hs.transcript) (hrecSplit : recBs = hdrBs ++ msgBs)
    (hRest0 : (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R) mRest0)
    (hmMaskPin : (Eq (hsMask.At hsPtr) ⋆ Eq (recBs.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆ Eq mRest0) mM) :
    (Eq (hsMask.At hsPtr) ⋆ TrBufMem hsMask.transcript trBuf ⋆
      Eq ((hdrBs ++ msgBs).At outPtr) ⋆
      (region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
        cell64 outLenPtr oldOutLen ⋆ R)) mM := by
  obtain ⟨m12, _, hu, hd, h12, rfl⟩ := sep_iff.mp
    (by fperm hmMaskPin : ((Eq (hsMask.At hsPtr) ⋆ Eq (recBs.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length)) ⋆ Eq mRest0) mM)
  have hR := sep_iff.mpr ⟨m12, mRest0, hu, hd, h12, hRest0⟩
  rw [hTrMask, ← hrecSplit]; fperm hR

private theorem ch_arr_take_slice {hsKp : SSL_HANDSHAKE} {off cap n : Nat}
    {arr : C0Arr (BitVec 8) cap} (hLe : n ≤ cap)
    (hSl : (hsKp.toBytes.drop off).take cap = c0ArrToByteList arr) :
    (hsKp.toBytes.drop off).take n = (c0ArrToByteList arr).take n := by
  have h1 := congrArg (List.take n) hSl
  rwa [List.take_take, Nat.min_eq_left hLe] at h1

private theorem ch_eff_sid_read_pin {ro : RoState} {hsPtr outPtr outLenPtr sessIdPtr : BitVec 64}
    {hs hsKp : SSL_HANDSHAKE} {trBuf out0Bs preSid sidBs : List UInt8}
    {outBufCap : Nat} {oldOutLen : BitVec 64} {R : Mem 64 → Prop} {m mP mRest0 : Mem 64}
    (hout0L : out0Bs.length = outBufCap) (hPreSidL : preSid.length = 44) (hCap : 44 ≤ outBufCap)
    (hOutBufMax : outBufCap < 2 ^ 64)
    (hRest0 : (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R) mRest0)
    (hmFix : (Eq (hs.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m)
    (hmPreSid' : (Eq (preSid.At outPtr) ⋆ region (outPtr + 44#64) (outBufCap - 44) ⋆
      (Eq (hsKp.At hsPtr) ⋆ Eq mRest0)) mP)
    (hRead : BytesReadableDisj ro R m sessIdPtr sidBs) :
    BytesReadableDisj ro (Eq (hsKp.At hsPtr) ⋆ Eq mRest0) mP sessIdPtr sidBs := by
  obtain ⟨tailBs, htailL, hmFlat⟩ := region_sep_elim
    (by fperm hmPreSid' : (region (outPtr + 44#64) (outBufCap - 44) ⋆ _) mP)
  have hmCat : (Eq (hsKp.At hsPtr) ⋆ Eq ((preSid ++ tailBs).At outPtr) ⋆ Eq mRest0) mP := by
    have hsp := Mem.At_append_sep preSid tailBs outPtr (by rw [hPreSidL, htailL]; omega)
    rw [hPreSidL] at hsp; rw [hsp]; fperm hmFlat
  exact ch_read_disj_pin (by rw [hout0L, List.length_append, hPreSidL, htailL]; omega)
    hRest0 hmFix hmCat hRead

private theorem ch_setup_lens (hs : SSL_HANDSHAKE) (sidBs : List UInt8)
    (hSidBsLe : sidBs.length ≤ 32) (hSidHs : hs.legacy_session_id_len.toNat ≤ 32)
    (hSniL : hs.sni_len.toNat ≤ 64) (hAlpnL : hs.alpn_len.toNat ≤ 32)
    (hCkL : hs.hrr_cookie_len.toNat ≤ 126) :
    let grp := chRecGroup hs
    let effSid := if hs.hrr_received = 0#8 then sidBs
      else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat
    let ksPub := if grp = 0x0017#16 then 65 else 32
    let sniExt := if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
    let alpnExt := if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
    let ckExt := if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0
    let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
    let bodyLen := 47 + effSid.length + extsLen
    let msgLen := 4 + bodyLen
    effSid.length ≤ 32 ∧
    (buildClientHelloMsgBytes hs effSid
      (List.replicate (if grp = 0x0017#16 then 65 else 32) 0)).length = msgLen ∧
    msgLen < 65536 ∧
    ((7 : BitVec 64) + 10 + 8 + (10 + BitVec.ofNat 64 ksPub) +
      BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt + BitVec.ofNat 64 ckExt =
      BitVec.ofNat 64 extsLen) ∧
    ((2 : BitVec 64) + 32 + 1 + BitVec.ofNat 64 effSid.length + 2 + 6 + 2 + 2 +
      BitVec.ofNat 64 extsLen = BitVec.ofNat 64 bodyLen) ∧
    ((4 : BitVec 64) + BitVec.ofNat 64 bodyLen = BitVec.ofNat 64 msgLen) ∧
    ((5#64 + BitVec.ofNat 64 msgLen).toNat = 5 + msgLen) := by
  dsimp only
  have hEffLe : (if hs.hrr_received = 0#8 then sidBs
      else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat).length ≤
      32 := by
    split
    · exact hSidBsLe
    · rw [List.length_take_of_le (by rw [c0ArrToByteList_length]; omega)]; exact hSidHs
  have hKsLe : (if chRecGroup hs = 0x0017#16 then 65 else 32) ≤ 65 := by split <;> omega
  have hSnLe : (if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0) ≤ 73 := by split <;> omega
  have hAlLe : (if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0) ≤ 38 := by split <;> omega
  have hCkLe : (if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0) ≤ 132 := by split <;> omega
  have hC := ch_calc_lens hEffLe hKsLe hSnLe hAlLe hCkLe
  refine ⟨hEffLe, ?_, by omega, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2⟩
  simpa using buildChMsg_len hs _ _ hSniL hAlpnL hCkL (by simp)

private theorem ch_mask_or2 (hs : SSL_HANDSHAKE) :
    ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) ||| 0x0008#16) =
      ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) ||| 0x0008#16) ∧
    ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) ||| 0#16) =
      (if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) := by
  constructor
  · rfl
  · by_cases h : hs.sni_len ≠ 0#8 <;> simp [h]

private theorem ch_mask_or3 (hs : SSL_HANDSHAKE) :
    (hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 →
      (((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) |||
        (if hs.alpn_len ≠ 0#8 then 0x0008#16 else 0#16)) ||| 0x0020#16) = chRecExtMask hs) ∧
    (¬ (hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8) →
      ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) |||
        (if hs.alpn_len ≠ 0#8 then 0x0008#16 else 0#16)) = chRecExtMask hs) := by
  constructor <;> intro hck <;> simp only [chRecExtMask] <;>
    (by_cases h1 : hs.sni_len ≠ 0#8 <;> by_cases h2 : hs.alpn_len ≠ 0#8 <;>
      simp [hck, h1, h2] <;> try decide)

private theorem ch_ptr2280_ne_zero {hsPtr : BitVec 64} (hV : HsPtrValid hsPtr) :
    hsPtr + 2280#64 ≠ 0#64 := by
  intro hz; have h1 := congrArg BitVec.toNat hz; have h2 := hV.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2280 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : hsPtr.toNat + 2280 < 2 ^ 64)] at h1; simp at h1

private theorem ch_acc_cast {outPtr hsPtr : BitVec 64} {outBufCap n n' : Nat}
    {hsKp : SSL_HANDSHAKE} {mRest0 m : Mem 64} {acc acc' : List UInt8}
    (ha : acc = acc') (hn : n = n')
    (h : ChAccState outPtr hsPtr outBufCap hsKp mRest0 acc n m) :
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 acc' n' m := by subst ha hn; exact h

private theorem ch_post_kp_meta (hs : SSL_HANDSHAKE) (sidBs effSid : List UInt8)
    (priv' : C0Arr (BitVec 8) 32) (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65)
    (hSniL : hs.sni_len.toNat ≤ 64) (hAlpnL : hs.alpn_len.toNat ≤ 32)
    (hCkL : hs.hrr_cookie_len.toNat ≤ 126) :
    let grp := chRecGroup hs
    let hsKp := chBuildHsPreTr hs sidBs priv' pubX pubP
    let ksPub := if grp = 0x0017#16 then 65 else 32
    let sniExt := if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
    let alpnExt := if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
    let ckExt := if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0
    let msgLen := 4 + (47 + effSid.length + (35 + ksPub + sniExt + alpnExt + ckExt))
    let pub := if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX
    chRecGroup hsKp = grp ∧ ksPub ≤ pub.length ∧
    (buildClientHelloMsgBytes hsKp effSid pub).length = msgLen ∧
    (buildClientHelloRecBytes hsKp effSid pub).length = 5 + msgLen := by
  dsimp only
  have hF := hsKp_fields hs sidBs priv' pubX pubP
  have hGrp : chRecGroup (chBuildHsPreTr hs sidBs priv' pubX pubP) = chRecGroup hs := by
    by_cases hg : hs.selected_group = 0x0017#16 <;> simp [chRecGroup, hF.1, hg]
  have hPubL : (if chRecGroup hs = 0x0017#16 then 65 else 32) ≤
      (if chRecGroup hs = 0x0017#16 then
        c0ArrToByteList pubP else c0ArrToByteList pubX).length := by
    split <;> simp [c0ArrToByteList_length]
  have hMsgL : (buildClientHelloMsgBytes (chBuildHsPreTr hs sidBs priv' pubX pubP) effSid
      (if chRecGroup hs = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX)).length =
      4 + (47 + effSid.length + (35 + (if chRecGroup hs = 0x0017#16 then 65 else 32) +
        (if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0) +
        (if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0) +
        (if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
          6 + hs.hrr_cookie_len.toNat else 0))) := by
    simpa [hGrp, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.1, hF.2.2.1, hF.2.2.2.1] using
      buildChMsg_len (chBuildHsPreTr hs sidBs priv' pubX pubP) effSid
        (if chRecGroup hs = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX)
        (hF.2.2.2.2.2.1 ▸ hSniL) (hF.2.2.2.2.2.2.2.1 ▸ hAlpnL) (hF.2.2.2.1 ▸ hCkL)
        (hGrp.symm ▸ hPubL)
  refine ⟨hGrp, hPubL, hMsgL, ?_⟩
  simp [buildClientHelloRecBytes, encodeU16BE, hMsgL]; omega

private theorem ch_pin_out0 {hsPtr outPtr outLenPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {trBuf : List UInt8} {outBufCap : Nat} {oldOutLen : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
      region outPtr outBufCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m) :
    ∃ (out0Bs : List UInt8), out0Bs.length = outBufCap ∧
      ∃ (mRest0 : Mem 64), (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R) mRest0 ∧
        (Eq (hs.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m := by
  obtain ⟨out0Bs, hout0L, hmOut0⟩ := region_sep_elim (by fperm hm : (region outPtr outBufCap ⋆ _) m)
  obtain ⟨mHO, mRest0, hu0, hd0, hHO, hRest0⟩ := sep_iff.mp
    (by fperm hmOut0 : ((Eq (hs.At hsPtr) ⋆ Eq (out0Bs.At outPtr)) ⋆
      (TrBufMem hs.transcript trBuf ⋆ cell64 outLenPtr oldOutLen ⋆ R)) m)
  exact ⟨out0Bs, hout0L, mRest0, hRest0, sep_iff.mpr ⟨mHO, mRest0, hu0, hd0, hHO, rfl⟩⟩

private theorem ch_bv64_pos_of_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 0#64 < x := by
  rw [BitVec.lt_def]; have : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  simp only [BitVec.toNat_ofNat]; omega

private def chMidFixed (extsLen ksPub : Nat) (grp : BitVec 16) : List UInt8 :=
  encodeU16BE 6 ++ encodeU16BE 0x1302 ++ encodeU16BE 0x1301 ++ encodeU16BE 0x1303 ++ [1, 0] ++
  encodeU16BE extsLen ++ encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304 ++
  encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++ encodeU16BE 0x001d ++
  encodeU16BE 0x0017 ++ encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++
  encodeU16BE 0x0807 ++ encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPub) ++
  encodeU16BE (4 + ksPub) ++ encodeU16BE grp.toNat ++ encodeU16BE ksPub

private def chExtSni (hs : SSL_HANDSHAKE) : List UInt8 :=
  if hs.sni_len ≠ 0#8 then encodeU16BE 0x0000 ++ encodeU16BE (5 + hs.sni_len.toNat) ++
    encodeU16BE (3 + hs.sni_len.toNat) ++ [0] ++ encodeU16BE hs.sni_len.toNat ++
    (c0ArrToByteList hs.sni).take hs.sni_len.toNat else []

private def chExtAlpn (hs : SSL_HANDSHAKE) : List UInt8 :=
  if hs.alpn_len ≠ 0#8 then encodeU16BE 0x0010 ++ encodeU16BE (2 + hs.alpn_len.toNat) ++
    encodeU16BE hs.alpn_len.toNat ++ (c0ArrToByteList hs.alpn).take hs.alpn_len.toNat else []

private def chExtCookie (hs : SSL_HANDSHAKE) : List UInt8 :=
  if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then encodeU16BE 0x002c ++
    encodeU16BE (2 + hs.hrr_cookie_len.toNat) ++ encodeU16BE hs.hrr_cookie_len.toNat ++
    (c0ArrToByteList hs.hrr_cookie).take hs.hrr_cookie_len.toNat else []

private theorem ch_exact_rec_wrap (hs hsKp : SSL_HANDSHAKE)
    (effSid pub : List UInt8) (verLo : UInt8) (grp : BitVec 16)
    (ksPub sniExt alpnExt ckExt : Nat)
    (hSniL : hs.sni_len.toNat ≤ 64) (hAlpnL : hs.alpn_len.toNat ≤ 32)
    (hCkL : hs.hrr_cookie_len.toNat ≤ 126)
    (hGrp : chRecGroup hsKp = grp) (hHrr : hsKp.hrr_received = hs.hrr_received)
    (hVer : verLo = if hs.hrr_received ≠ 0#8 then 0x03 else 0x01)
    (hKs : ksPub = if grp = 0x0017#16 then 65 else 32) (hPubL : ksPub ≤ pub.length)
    (hRand : hsKp.client_random = hs.client_random)
    (hSniEq : hsKp.sni_len = hs.sni_len ∧ hsKp.sni = hs.sni)
    (hAlpnEq : hsKp.alpn_len = hs.alpn_len ∧ hsKp.alpn = hs.alpn)
    (hCkEq : hsKp.hrr_had_cookie = hs.hrr_had_cookie ∧ hsKp.hrr_cookie_len = hs.hrr_cookie_len ∧
      hsKp.hrr_cookie = hs.hrr_cookie)
    (hSnE : sniExt = if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0)
    (hAlE : alpnExt = if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0)
    (hCkE : ckExt = if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0) :
    let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
    let bodyLen := 47 + effSid.length + extsLen
    let msgLen := 4 + bodyLen
    let hdrBs := [22, 0x03, verLo] ++ encodeU16BE msgLen
    let preSid := hdrBs ++ [1] ++ encodeU24BE bodyLen ++ [0x03, 0x03] ++
      c0ArrToByteList hs.client_random ++ [UInt8.ofNat effSid.length]
    preSid ++ effSid ++ chMidFixed extsLen ksPub grp ++ pub.take ksPub ++
      chExtSni hs ++ chExtAlpn hs ++ chExtCookie hs = buildClientHelloRecBytes hsKp effSid pub := by
  have h1 := ch_exact_rec_eq hs hsKp effSid pub (chExtSni hs) (chExtAlpn hs) (chExtCookie hs)
    verLo grp ksPub sniExt alpnExt ckExt hGrp hHrr hVer hKs hPubL hRand
    (by simp [chExtSni, hSniEq.1, hSniEq.2]) (by simp [chExtAlpn, hAlpnEq.1, hAlpnEq.2])
    (by simp [chExtCookie, hHrr, hCkEq.1, hCkEq.2.1, hCkEq.2.2])
    (by rw [hSnE]; unfold chExtSni; split <;> simp [encodeU16BE, c0ArrToByteList_length]; omega)
    (by rw [hAlE]; unfold chExtAlpn; split <;> simp [encodeU16BE, c0ArrToByteList_length]; omega)
    (by rw [hCkE]; unfold chExtCookie; split <;> simp [encodeU16BE, c0ArrToByteList_length]; omega)
  simpa [chMidFixed, List.append_assoc] using h1

private theorem ch_pre_sid_cast {outPtr hsPtr : BitVec 64} {outBufCap : Nat}
    {hs hsKp : SSL_HANDSHAKE} {mRest0 m : Mem 64} {verLo : UInt8}
    {effSidLen msgLen bodyLen : Nat} {vVer : BitVec 32} {vMsg vBody : BitVec 64}
    (hVerB : UInt8.ofNat (vVer.setWidth 8).toNat = verLo)
    (hMsgEq : vMsg = BitVec.ofNat 64 msgLen) (hMsgLt : msgLen < 65536)
    (hBodyEq : vBody = BitVec.ofNat 64 bodyLen) (hBodyLt : bodyLen < 2 ^ 64)
    (hEffLt : effSidLen < 256) (hRandEq : hsKp.client_random = hs.client_random)
    (h : ChAccState outPtr hsPtr outBufCap hsKp mRest0
      ([22, 3] ++ [UInt8.ofNat (vVer.setWidth 8).toNat] ++
       encodeU16BE (vMsg.setWidth 16).toNat ++ [1] ++ encodeU24BE vBody.toNat ++
       [3] ++ [3] ++ (hsKp.toBytes.drop 2040).take 32 ++
       [UInt8.ofNat ((BitVec.ofNat 64 effSidLen).setWidth 8).toNat])
      (2 + 1 + 2 + 1 + 3 + 1 + 1 + 32 + 1) m) :
    ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (([22, 0x03, verLo] ++ encodeU16BE msgLen) ++ [1] ++ encodeU24BE bodyLen ++
       [0x03, 0x03] ++ c0ArrToByteList hs.client_random ++ [UInt8.ofNat effSidLen]) 44 m := by
  have hrandSl : (hsKp.toBytes.drop 2040).take 32 = c0ArrToByteList hs.client_random := by
    rw [SSL_HANDSHAKE.slice_client_random hsKp, hRandEq]; rfl
  have hBodyN : (BitVec.ofNat 64 bodyLen).toNat = bodyLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBodyLt]
  have hSidB : UInt8.ofNat ((BitVec.ofNat 64 effSidLen).setWidth 8).toNat =
      UInt8.ofNat effSidLen := by
    congr 1; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : effSidLen < 2 ^ 64), Nat.mod_eq_of_lt hEffLt]
  exact ch_acc_cast (by
    simp only [hVerB, hMsgEq, hBodyEq, ch_trunc16_toNat hMsgLt, hBodyN, hrandSl, hSidB,
      List.append_assoc]; rfl) (by omega) h

private theorem ch_mid_cast {outPtr hsPtr : BitVec 64} {outBufCap effSidLen extsLen ksPub : Nat}
    {hsKp : SSL_HANDSHAKE} {mRest0 m : Mem 64} {preSid effSid : List UInt8}
    {grp : BitVec 16} {vExts : BitVec 64} {vGrp : BitVec 32}
    (hExtsEq : vExts = BitVec.ofNat 64 extsLen) (hExtsLt : extsLen < 65536)
    (hKsLe : ksPub ≤ 65) (hGrpEq : vGrp.setWidth 16 = grp)
    (h : ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (preSid ++ effSid ++
        encodeU16BE (BitVec.setWidth 16 (6 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (4866 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (4865 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (4867 : BitVec 32)).toNat ++
        [UInt8.ofNat (BitVec.setWidth 8 (1 : BitVec 32)).toNat] ++
        [UInt8.ofNat (BitVec.setWidth 8 (0 : BitVec 32)).toNat] ++
        encodeU16BE (BitVec.setWidth 16 vExts).toNat ++
        encodeU16BE (BitVec.setWidth 16 (43 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (3 : BitVec 32)).toNat ++
        [UInt8.ofNat (BitVec.setWidth 8 (2 : BitVec 32)).toNat] ++
        encodeU16BE (BitVec.setWidth 16 (772 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (10 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (6 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (4 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (29 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (23 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (13 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (4 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (2 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (2055 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 (51 : BitVec 32)).toNat ++
        encodeU16BE (BitVec.setWidth 16 ((6 : BitVec 64) + BitVec.ofNat 64 ksPub)).toNat ++
        encodeU16BE (BitVec.setWidth 16 ((4 : BitVec 64) + BitVec.ofNat 64 ksPub)).toNat ++
        encodeU16BE (vGrp.setWidth 16).toNat ++
        encodeU16BE (BitVec.setWidth 16 (BitVec.ofNat 64 ksPub)).toNat)
      (44 + effSidLen + 2 + 2 + 2 + 2 + 1 + 1 + 2 + 2 + 2 + 1 + 2 + 2 + 2 + 2 + 2 + 2 +
       2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2) m) :
    ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (preSid ++ effSid ++ chMidFixed extsLen ksPub grp) (91 + effSidLen) m :=
  ch_acc_cast (by
    simp only [hExtsEq, BitVec.ofNat_eq_ofNat, ch_trunc16_toNat hExtsLt,
      ch_trunc16_add_toNat (by omega : 6 + ksPub < 65536),
      ch_trunc16_add_toNat (by omega : 4 + ksPub < 65536),
      ch_trunc16_toNat (by omega : ksPub < 65536), hGrpEq, chMidFixed, List.append_assoc]; rfl)
    (by omega) h

private theorem ch_sni_cast {outPtr hsPtr : BitVec 64} {outBufCap nK sniExt : Nat}
    {hs hsKp : SSL_HANDSHAKE} {mRest0 m : Mem 64} {accK : List UInt8}
    (hsn : hs.sni_len ≠ 0#8) (hsnEq : sniExt = 9 + hs.sni_len.toNat)
    (hSniL : hs.sni_len.toNat ≤ 64) (hLenEq : hsKp.sni_len = hs.sni_len)
    (hArrEq : hsKp.sni = hs.sni)
    (h : ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (accK ++ encodeU16BE 0 ++
       encodeU16BE ((5#64 + BitVec.setWidth 64 hsKp.sni_len).setWidth 16).toNat ++
       encodeU16BE ((3#64 + BitVec.setWidth 64 hsKp.sni_len).setWidth 16).toNat ++
       [0] ++ encodeU16BE ((BitVec.setWidth 64 hsKp.sni_len).setWidth 16).toNat ++
       (hsKp.toBytes.drop 2600).take hs.sni_len.toNat)
      (nK + 2 + 2 + 2 + 1 + 2 + hs.sni_len.toNat) m) :
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 (accK ++ chExtSni hs) (nK + sniExt) m := by
  have hSniSl := ch_arr_take_slice hSniL (SSL_HANDSHAKE.slice_sni hsKp); rw [hArrEq] at hSniSl
  exact ch_acc_cast (by
    simp only [hLenEq, bv_zext8_eq_ofNat, hSniSl, chExtSni, ite_eq_left hsn,
      ch_trunc16_add_toNat (by omega : 5 + hs.sni_len.toNat < 65536),
      ch_trunc16_add_toNat (by omega : 3 + hs.sni_len.toNat < 65536),
      ch_trunc16_toNat (by omega : hs.sni_len.toNat < 65536), List.append_assoc])
    (by omega) h

private theorem ch_alpn_cast {outPtr hsPtr : BitVec 64} {outBufCap nN alpnExt : Nat}
    {hs hsKp : SSL_HANDSHAKE} {mRest0 m : Mem 64} {accN : List UInt8}
    (hal : hs.alpn_len ≠ 0#8) (halEq : alpnExt = 6 + hs.alpn_len.toNat)
    (hAlpnL : hs.alpn_len.toNat ≤ 32) (hLenEq : hsKp.alpn_len = hs.alpn_len)
    (hArrEq : hsKp.alpn = hs.alpn)
    (h : ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (accN ++ encodeU16BE 16 ++
       encodeU16BE ((2#64 + BitVec.setWidth 64 hsKp.alpn_len).setWidth 16).toNat ++
       encodeU16BE ((BitVec.setWidth 64 hsKp.alpn_len).setWidth 16).toNat ++
       (hsKp.toBytes.drop 2664).take hs.alpn_len.toNat)
      (nN + 2 + 2 + 2 + hs.alpn_len.toNat) m) :
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 (accN ++ chExtAlpn hs) (nN + alpnExt) m := by
  have hAlpnSl := ch_arr_take_slice hAlpnL (SSL_HANDSHAKE.slice_alpn hsKp); rw [hArrEq] at hAlpnSl
  exact ch_acc_cast (by
    simp only [hLenEq, bv_zext8_eq_ofNat, hAlpnSl, chExtAlpn, ite_eq_left hal,
      ch_trunc16_add_toNat (by omega : 2 + hs.alpn_len.toNat < 65536),
      ch_trunc16_toNat (by omega : hs.alpn_len.toNat < 65536), List.append_assoc])
    (by omega) h

private theorem ch_ck_cast {outPtr hsPtr : BitVec 64} {outBufCap nA ckExt : Nat}
    {hs hsKp : SSL_HANDSHAKE} {mRest0 m : Mem 64} {accA : List UInt8}
    (hck : hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8)
    (hckEq : ckExt = 6 + hs.hrr_cookie_len.toNat) (hCkL : hs.hrr_cookie_len.toNat ≤ 126)
    (hLenEq : hsKp.hrr_cookie_len = hs.hrr_cookie_len) (hArrEq : hsKp.hrr_cookie = hs.hrr_cookie)
    (h : ChAccState outPtr hsPtr outBufCap hsKp mRest0
      (accA ++ encodeU16BE 44 ++
       encodeU16BE ((2#64 + BitVec.setWidth 64 hsKp.hrr_cookie_len).setWidth 16).toNat ++
       encodeU16BE ((BitVec.setWidth 64 hsKp.hrr_cookie_len).setWidth 16).toNat ++
       (hsKp.toBytes.drop 2322).take hs.hrr_cookie_len.toNat)
      (nA + 2 + 2 + 2 + hs.hrr_cookie_len.toNat) m) :
    ChAccState outPtr hsPtr outBufCap hsKp mRest0 (accA ++ chExtCookie hs) (nA + ckExt) m := by
  have hCkSl := ch_arr_take_slice hCkL (SSL_HANDSHAKE.slice_hrr_cookie hsKp); rw [hArrEq] at hCkSl
  exact ch_acc_cast (by
    simp only [hLenEq, bv_zext16_eq_ofNat, hCkSl, chExtCookie, ite_eq_left hck,
      ch_trunc16_add_toNat (by omega : 2 + hs.hrr_cookie_len.toNat < 65536),
      ch_trunc16_toNat (by omega : hs.hrr_cookie_len.toNat < 65536), List.append_assoc])
    (by omega) h

private structure ChLensPack (hs : SSL_HANDSHAKE) (sidBs effSid : List UInt8)
    (ksPub sniExt alpnExt ckExt extsLen bodyLen msgLen : Nat) : Prop where
  effDef : effSid = if hs.hrr_received = 0#8 then sidBs
    else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat
  ksDef : ksPub = if chRecGroup hs = 0x0017#16 then 65 else 32
  sniDef : sniExt = if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
  alpnDef : alpnExt = if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
  ckDef : ckExt = if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
    6 + hs.hrr_cookie_len.toNat else 0
  effLe : effSid.length ≤ 32
  msgDummy :
    (buildClientHelloMsgBytes hs effSid
      (List.replicate (if chRecGroup hs = 0x0017#16 then 65 else 32) 0)).length = msgLen
  msgLt : msgLen < 65536
  extsCalc :
    ((7 : BitVec 64) + 10 + 8 + (10 + BitVec.ofNat 64 ksPub) +
      BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt + BitVec.ofNat 64 ckExt =
      BitVec.ofNat 64 extsLen)
  bodyCalc :
    ((2 : BitVec 64) + 32 + 1 + BitVec.ofNat 64 effSid.length + 2 + 6 + 2 + 2 +
      BitVec.ofNat 64 extsLen = BitVec.ofNat 64 bodyLen)
  msgCalc :
    ((4 : BitVec 64) + BitVec.ofNat 64 bodyLen = BitVec.ofNat 64 msgLen)
  fiveMsgNat :
    ((5#64 + BitVec.ofNat 64 msgLen).toNat = 5 + msgLen)

private theorem mkChLensPack (hs : SSL_HANDSHAKE) (sidBs : List UInt8)
    (hSidBsLe : sidBs.length ≤ 32) (hSidHs : hs.legacy_session_id_len.toNat ≤ 32)
    (hSniL : hs.sni_len.toNat ≤ 64) (hAlpnL : hs.alpn_len.toNat ≤ 32)
    (hCkL : hs.hrr_cookie_len.toNat ≤ 126) :
    ∃ (effSid : List UInt8) (ksPub sniExt alpnExt ckExt : Nat),
      let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
      let bodyLen := 47 + effSid.length + extsLen
      let msgLen := 4 + bodyLen
      ChLensPack hs sidBs effSid ksPub sniExt alpnExt ckExt extsLen bodyLen msgLen :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ch_setup_lens hs sidBs hSidBsLe hSidHs hSniL hAlpnL hCkL
  ⟨_, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩⟩

private noncomputable def chBuildHs1 (hs : SSL_HANDSHAKE) (sidBs : List UInt8) : SSL_HANDSHAKE :=
  if hs.hrr_received = 0#8 then
    let h0 := hs.set_legacy_session_id_len (BitVec.ofNat 8 sidBs.length)
    if sidBs.isEmpty then h0
    else h0.set_legacy_session_id
      (Spec.Ssl.HandshakeClient.c0ArrSetPrefix h0.legacy_session_id sidBs)
  else hs

private theorem chBuildHs1_props (hs : SSL_HANDSHAKE) (sidBs : List UInt8) :
    (chBuildHs1 hs sidBs).selected_group = hs.selected_group ∧
    (chBuildHs1 hs sidBs).ecdhe_private = hs.ecdhe_private ∧
    ∀ priv' pubX pubP,
      let hs2 := (chBuildHs1 hs sidBs).set_selected_group (chRecGroup hs)
      (chRecGroup hs = 0x0017#16 →
        (hs2.set_ecdhe_private priv').set_ecdhe_public_p256 pubP =
          chBuildHsPreTr hs sidBs priv' pubX pubP) ∧
      (chRecGroup hs ≠ 0x0017#16 →
        hs2.set_ecdhe_public pubX =
          chBuildHsPreTr hs sidBs priv' pubX pubP) := by
  refine ⟨?_, ?_, fun priv' pubX pubP => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold chBuildHs1; split <;> (try split) <;> rfl
  · unfold chBuildHs1; split <;> (try split) <;> rfl
  · dsimp only [chBuildHs1, chBuildHsPreTr]; rw [ite_eq_left h]
  · dsimp only [chBuildHs1, chBuildHsPreTr]; rw [ite_eq_right h]

private structure HsKpPack (hs hsKp : SSL_HANDSHAKE) (effSid : List UInt8)
    (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65)
    (grp : BitVec 16) (ksPub msgLen : Nat) : Prop where
  selected_group : hsKp.selected_group = chRecGroup hs
  hrr_received : hsKp.hrr_received = hs.hrr_received
  hrr_had_cookie : hsKp.hrr_had_cookie = hs.hrr_had_cookie
  hrr_cookie_len : hsKp.hrr_cookie_len = hs.hrr_cookie_len
  hrr_cookie : hsKp.hrr_cookie = hs.hrr_cookie
  sni_len : hsKp.sni_len = hs.sni_len
  sni : hsKp.sni = hs.sni
  alpn_len : hsKp.alpn_len = hs.alpn_len
  alpn : hsKp.alpn = hs.alpn
  client_random : hsKp.client_random = hs.client_random
  transcript : hsKp.transcript = hs.transcript
  hrr_sid : hs.hrr_received ≠ 0#8 →
    hsKp.legacy_session_id = hs.legacy_session_id ∧
    hsKp.legacy_session_id_len = hs.legacy_session_id_len
  pub_p256 : chRecGroup hs = 0x0017#16 → hsKp.ecdhe_public_p256 = pubP
  pub_x25519 : chRecGroup hs ≠ 0x0017#16 → hsKp.ecdhe_public = pubX
  grpEq : chRecGroup hsKp = grp
  pubLe : ksPub ≤ (if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX).length
  msgBsL : (buildClientHelloMsgBytes hsKp effSid
    (if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX)).length = msgLen
  recBsL : (buildClientHelloRecBytes hsKp effSid
    (if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX)).length = 5 + msgLen

private theorem hsKp_elim_meta (hs : SSL_HANDSHAKE) (sidBs effSid : List UInt8)
    (priv' : C0Arr (BitVec 8) 32) (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65)
    (hSniL : hs.sni_len.toNat ≤ 64) (hAlpnL : hs.alpn_len.toNat ≤ 32)
    (hCkL : hs.hrr_cookie_len.toNat ≤ 126) :
    let grp := chRecGroup hs
    let ksPub := if grp = 0x0017#16 then 65 else 32
    let sniExt := if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
    let alpnExt := if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
    let ckExt := if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0
    let msgLen := 4 + (47 + effSid.length + (35 + ksPub + sniExt + alpnExt + ckExt))
    ∃ hsKp : SSL_HANDSHAKE,
      hsKp = chBuildHsPreTr hs sidBs priv' pubX pubP ∧
      HsKpPack hs hsKp effSid pubX pubP grp ksPub msgLen := by
  have ⟨h1, h2, h3, h4⟩ := ch_post_kp_meta hs sidBs effSid priv' pubX pubP hSniL hAlpnL hCkL
  have ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ :=
    hsKp_fields hs sidBs priv' pubX pubP
  exact ⟨chBuildHsPreTr hs sidBs priv' pubX pubP, rfl,
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, h1, h2, h3, h4⟩⟩

private theorem wpRoInd_ch_gen_kp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {grp : BitVec 16} {hs hs2 : SSL_HANDSHAKE} {sidBs : List UInt8}
    {hsPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {a_hs : Arg Val i64} {a_grp : Arg Val i16} {k : Tup Val [i32] → Expr Val Cont rs}
    (hGenKp : Γ.Has "cw_gen_keypair" cwGenKeypairSpec)
    (hhs : a_hs.val = hsPtr) (hgrp : a_grp.val = grp) (hm : (Eq (hs2.At hsPtr) ⋆ F) m)
    (hEqP : grp = 0x0017#16 → ∀ priv' pubX pubP,
      (hs2.set_ecdhe_private priv').set_ecdhe_public_p256 pubP =
        chBuildHsPreTr hs sidBs priv' pubX pubP)
    (hEqX : grp ≠ 0x0017#16 → ∀ priv' pubX pubP,
      hs2.set_ecdhe_public pubX = chBuildHsPreTr hs sidBs priv' pubX pubP)
    (hPr : hs2.ecdhe_private = hs.ecdhe_private)
    (hPost : ∀ (kpOk p256Ok : BitVec 32) (priv' : C0Arr (BitVec 8) 32)
      (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65) (m2 : Mem 64),
      cwGenKeypairP256Pure hs.ecdhe_private = (p256Ok, priv', pubP) →
      pubX = cwGenKeypairX25519Pure hs.ecdhe_private →
      kpOk = (if grp = 0x0017#16 then p256Ok else 1#32) →
      (Eq ((chBuildHsPreTr hs sidBs priv' pubX pubP).At hsPtr) ⋆ F) m2 →
      wpRoInd ro Γ Ψ Q X (k (kpOk, ())) m2) :
    wpRoInd ro Γ Ψ Q X (.call "cw_gen_keypair" (as := [i64, i16]) (bs := [i32])
      (a_hs, a_grp, ()) k) m := by
  refine FC.Head.head_wpRoInd_call (vs := (hsPtr, grp, ())) (by simp [vals, hhs, hgrp])
    (hGenKp _ m _ X ⟨hs2, F, hm, ?_⟩)
  obtain ⟨p256Ok, priv', pubP, hP256⟩ :
      ∃ a b c, cwGenKeypairP256Pure hs.ecdhe_private = (a, b, c) := ⟨_, _, _, rfl⟩
  by_cases hgr : grp = 0x0017#16
  · rw [ite_eq_left hgr, hPr, hP256]; dsimp only; intro m2 hm2
    rw [hEqP hgr priv' (cwGenKeypairX25519Pure hs.ecdhe_private) pubP] at hm2
    exact hPost p256Ok p256Ok priv' (cwGenKeypairX25519Pure hs.ecdhe_private) pubP m2
      hP256 rfl (by rw [ite_eq_left hgr]) hm2
  · rw [ite_eq_right hgr, hPr]; dsimp only; intro m2 hm2
    rw [hEqX hgr priv' (cwGenKeypairX25519Pure hs.ecdhe_private) pubP] at hm2
    exact hPost 1#32 p256Ok priv' (cwGenKeypairX25519Pure hs.ecdhe_private) pubP m2
      hP256 rfl (by rw [ite_eq_right hgr]) hm2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 780000 in
private theorem ch_rec_ch1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hWriteU16 : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec)
    (hWriteU24 : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec)
    (hGenKp : Γ.Has "cw_gen_keypair" cwGenKeypairSpec)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (Q : Post [i32]) (X : XPost) (c : ChCoreArgs ro Q) (hHrr0 : c.hs.hrr_received = 0#8) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_build_client_hello_rec_body
      (c.hsPtr, c.sessIdPtr, c.sidLen, c.outPtr, c.outLenPtr, c.outCap, ()) c.m Q X := by
  rcases c with ⟨hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, m, hs, bt, cid?, sidBs,
    trBuf, outBufCap, oldOutLen, R, hnnHs, hnnOut, hnnOutLen, hSidLe, hHrrOk, hPtrValid,
    hOutBufMax, hSidHs, hSniL, hAlpnL, hCkL, hSidBsL, hTrPack, hm, hSidRead, hTail⟩
  dsimp only at hHrr0 ⊢
  have hNotGt32 : ¬ (32#64 < sidLen) := by rw [BitVec.lt_def]; simp; omega
  obtain ⟨out0Bs, hout0L, mRest0, hRest0, hmFix⟩ := ch_pin_out0 hm; clear hm
  let grp := chRecGroup hs
  obtain ⟨effSid, ksPub, sniExt, alpnExt, ckExt, hLPack⟩ :=
    mkChLensPack hs sidBs (by omega) hSidHs hSniL hAlpnL hCkL
  let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
  let bodyLen := 47 + effSid.length + extsLen
  let msgLen := 4 + bodyLen
  have hEffLe := hLPack.effLe; have hMsgLt := hLPack.msgLt
  have hEffEq : effSid = sidBs := by rw [hLPack.effDef]; simp [hHrr0]
  have hCk0 : ckExt = 0 := by rw [hLPack.ckDef]; simp [hHrr0]
  unfold Func.wpRoInd bssl_tls13_build_client_hello_rec_body; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () m_ => m = m_) (fun _ _ => by
    by_cases hSid0 : sidLen = 0#64
    · subst hSid0; sym => fsteps; tactic => rfl
    · have hSidNN := hHrrOk hHrr0 hSid0; have := ch_bv64_pos_of_ne_zero hSid0
      sym => fsteps; tactic => rfl) ?_
  rintro ⟨⟩ _ rfl; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64])
    (fun (vSessPtr, vSidLen, ()) m1 => vSidLen = BitVec.ofNat 64 effSid.length ∧
      vSessPtr = sessIdPtr ∧ ∃ hs1 : SSL_HANDSHAKE, hs1 = chBuildHs1 hs sidBs ∧
        (Eq (hs1.At hsPtr) ⋆ Eq (out0Bs.At outPtr) ⋆ Eq mRest0) m1) ?_ ?_
  · intro _ _
    by_cases hSid0 : sidLen = 0#64
    · subst hSid0; have hEmpty : sidBs = [] := List.eq_nil_of_length_eq_zero hSidBsL
      sym => fsteps; tactic =>
        refine ⟨by simp [hEffEq, hEmpty], rfl, hs.set_legacy_session_id_len 0#8,
          by simp [chBuildHs1, hHrr0, hEmpty], by framecalc⟩
    · have hSidNN := hHrrOk hHrr0 hSid0; have := ch_bv64_pos_of_ne_zero hSid0
      have hNotEmpty : sidBs.isEmpty = false := by
        cases sidBs with
        | nil => simp at hSidBsL; exact absurd (BitVec.eq_of_toNat_eq hSidBsL.symm) hSid0
        | cons _ _ => rfl
      sym => fsteps; ftactic =>
        rename_i mS hmS; let h0 := hs.set_legacy_session_id_len (sidLen.setWidth 8)
        refine ch_hrr0_sid_call (h0 := h0) hMemcpy hSidLe hSidBsL hRest0 hmFix
          (by dsimp only [h0]; framecalc) (hSidRead hHrr0 hSid0)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl rfl fun m1 hm1 => ?_
        have hlen8 : sidLen.setWidth 8 = BitVec.ofNat 8 sidBs.length := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hSidBsL]
        sym => fsteps; tactic =>
          refine ⟨by simp [hEffEq, hSidBsL], rfl, _, ?_, hm1⟩
          simp only [chBuildHs1, hHrr0, hNotEmpty, Bool.false_eq_true, ↓reduceIte, h0, hlen8]
  rintro ⟨vSessPtr, _, ⟨⟩⟩ m1 ⟨rfl, hSessEq, hs1, hHs1Eq, hm1⟩; subst vSessPtr
  have hHs1P := chBuildHs1_props hs sidBs
  have hsel1 : hs1.selected_group = hs.selected_group := hHs1Eq ▸ hHs1P.1
  let hs2 := hs1.set_selected_group grp
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vG, ()) m_ => vG = grp.setWidth 32 ∧ m1 = m_)
    (fun _ _ => by
      by_cases hg : hs.selected_group = 0x0017#16
      · have : hs1.selected_group = 0x0017#16 := hsel1.trans hg
        sym => fsteps; tactic => exact ⟨by simp [grp, chRecGroup, hg], rfl⟩
      · have : hs1.selected_group ≠ 0x0017#16 := fun h => hg (hsel1.symm.trans h)
        sym => fsteps; tactic => exact ⟨by simp [grp, chRecGroup, hg], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  rename_i mS2 hmS2
  have hGTrunc : BitVec.setWidth 16 (BitVec.setWidth 32 grp) = grp := by
    apply BitVec.eq_of_toNat_eq; simp
  refine wpRoInd_ch_gen_kp (hs := hs) (hs2 := hs2) (sidBs := sidBs) (grp := grp)
    (F := Eq (out0Bs.At outPtr) ⋆ Eq mRest0) hGenKp rfl (by simp [Arg.val, hGTrunc])
    (by dsimp only [hs2]; rw [hGTrunc] at *; framecalc)
    (fun hgr priv' pubX pubP => by
      dsimp only [hs2]; rw [hHs1Eq]; exact (hHs1P.2.2 priv' pubX pubP).1 hgr)
    (fun hgr priv' pubX pubP => by
      dsimp only [hs2]; rw [hHs1Eq]; exact (hHs1P.2.2 priv' pubX pubP).2 hgr)
    (by rw [show hs2.ecdhe_private = hs1.ecdhe_private from rfl, hHs1Eq]; exact hHs1P.2.1)
    fun kpOk p256Ok priv' pubX pubP m2 hP256Eq hPubXEq hKpOkEq hm2 => ?_
  clear hmS2 mS2 hm1 hsel1 hHs1Eq hHs1P hs2 hs1 hNotGt32 hSidLe
  obtain ⟨hsKp, hHsKpEq, hF⟩ : ∃ hsKp, hsKp = chBuildHsPreTr hs sidBs priv' pubX pubP ∧
      HsKpPack hs hsKp effSid pubX pubP grp ksPub msgLen := by
    have h := hsKp_elim_meta hs sidBs effSid priv' pubX pubP hSniL hAlpnL hCkL
    dsimp only at h
    rwa [← hLPack.ksDef, ← hLPack.sniDef, ← hLPack.alpnDef, ← hLPack.ckDef] at h
  rw [← hHsKpEq] at hm2
  let pub := if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX
  let msgBs := buildClientHelloMsgBytes hsKp effSid pub
  let recBs := buildClientHelloRecBytes hsKp effSid pub
  have hTail' := chCoreTail_inst hTail hP256Eq hPubXEq hLPack.effDef hKpOkEq hHsKpEq
  dsimp only [ChCoreTailInst] at hTail'
  by_cases hKp0 : kpOk = 0#32
  · have hQ0 := hTail'.2.2; rw [ite_eq_left (Or.inl hKp0)] at hQ0; subst hKp0
    sym => fsteps; tactic => exact ch_unpin_raw hout0L hRest0 (by fperm hm2)
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 ksPub ∧ m2 = m_)
    (fun _ _ => by by_cases hgr : grp = 0x0017#16 <;>
      (sym => fsteps; tactic => exact ⟨by rw [hLPack.ksDef]; dsimp only [grp] at hgr; simp [hgr],
        rfl⟩)) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 sniExt ∧ m2 = m_)
    (fun _ _ => by
      by_cases hsn : hs.sni_len ≠ 0#8
      · have := bv_u8_pos_zext32 (hF.sni_len.symm ▸ hsn)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; rw [hLPack.sniDef, ite_eq_left hsn, hF.sni_len]
          exact bv64_add_zext_eq 9 hs.sni_len (by decide)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSniL 9) (by decide))
      · have hsn0 : hs.sni_len = 0#8 := Classical.not_not.mp hsn
        have : hsKp.sni_len = 0#8 := hF.sni_len.trans hsn0
        sym => fsteps; tactic => exact ⟨by rw [hLPack.sniDef]; simp [hsn0], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 alpnExt ∧ m2 = m_)
    (fun _ _ => by
      by_cases hal : hs.alpn_len ≠ 0#8
      · have := bv_u8_pos_zext32 (hF.alpn_len.symm ▸ hal)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; rw [hLPack.alpnDef, ite_eq_left hal, hF.alpn_len]
          exact bv64_add_zext_eq 6 hs.alpn_len (by decide)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hAlpnL 6) (by decide))
      · have hal0 : hs.alpn_len = 0#8 := Classical.not_not.mp hal
        have : hsKp.alpn_len = 0#8 := hF.alpn_len.trans hal0
        sym => fsteps; tactic => exact ⟨by rw [hLPack.alpnDef]; simp [hal0], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 ckExt ∧ m2 = m_)
    (fun _ _ => by
      have : hsKp.hrr_received = 0#8 := hF.hrr_received.trans hHrr0
      sym => fsteps; tactic => exact ⟨by rw [hCk0]; rfl, rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  by_cases hCapBad : outCap.toNat < 5 + msgLen
  · have hQ0 := hTail'.2.2
    rw [ite_eq_left (Or.inr (by rw [hF.recBsL]; exact hCapBad))] at hQ0
    have : outCap < (5#64 + ((4 : BitVec 64) + ((2 : BitVec 64) + 32 + 1 +
        BitVec.ofNat 64 effSid.length + 2 + 6 + 2 + 2 + ((7 : BitVec 64) + 10 + 8 +
          (10 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt +
          BitVec.ofNat 64 ckExt)))) := by
      rw [hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc, BitVec.lt_def, hLPack.fiveMsgNat]
      exact hCapBad
    sym => fsteps; tactic => exact ch_unpin_raw hout0L hRest0 (by fperm hm2)
  have hCapOk : 5 + msgLen ≤ outCap.toNat := Nat.le_of_not_lt hCapBad
  have hBufFit : 5 + msgLen ≤ outBufCap := by
    have h1 := hTail'.1; rw [hF.recBsL] at h1; exact h1 hCapOk
  have hCapLin : 91 + effSid.length + ksPub + sniExt + alpnExt + ckExt ≤ outBufCap :=
    Nat.le_trans (by dsimp only [msgLen, bodyLen, extsLen]; simp +arith only) hBufFit
  have hNoOvf : ¬ (outCap < (5#64 + ((4 : BitVec 64) + ((2 : BitVec 64) + 32 + 1 +
      BitVec.ofNat 64 effSid.length + 2 + 6 + 2 + 2 + ((7 : BitVec 64) + 10 + 8 +
        (10 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt +
        BitVec.ofNat 64 ckExt))))) := by
    rw [hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc, BitVec.lt_def, hLPack.fiveMsgNat]
    exact hCapBad
  let S := ChAccState outPtr hsPtr outBufCap hsKp mRest0
  have ops := mkChAccOps (ro := ro) (Γ := Γ) (Ψ := Ψ) (Q := Q) (X := X) (outPtr := outPtr)
    (hsPtr := hsPtr) (outBufCap := outBufCap) (hsKp := hsKp) (mRest0 := mRest0)
    hMemcpy hWriteU16 hWriteU24 hOutBufMax
  sym => ro_nogrp; ftactic =>
  rename_i hcOvf; clear hNoOvf hcOvf
  have hmA0 : S [] 0 m2 := ⟨rfl, by
    rw [list_At_nil_eq_empty, eq_empty_eq_emp, Nat.sub_zero, BitVec.add_zero, emp_sep]
    exact sep_mono (P := Eq (out0Bs.At outPtr)) (P' := region outPtr outBufCap)
      (fun _ hx => ⟨out0Bs, hout0L, hx.symm⟩) (by fperm hm2)⟩
  ch_step ops.u8 using hCapLin; ch_step ops.u8 using hCapLin; rename_i hmV0
  have hmV0Mem := hmV0.2
  let verLo : UInt8 := if hs.hrr_received ≠ 0#8 then 0x03 else 0x01
  refine wpRoInd_join (ts := [i32]) (fun (vVer, ()) m_ => vVer = 1#32 ∧ S [22, 3] 2 m_)
    (fun _ _ => by
      have : hsKp.hrr_received = 0#8 := hF.hrr_received.trans hHrr0
      sym => fsteps; tactic => exact ⟨rfl, ch_acc_cast rfl rfl hmV0⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, hmV⟩; clear hmV0 hmV0Mem
  have hVerByte : UInt8.ofNat ((1#32 : BitVec 32).setWidth 8).toNat = verLo := by
    simp [verLo, hHrr0]
  have _ := hmV
  ch_step ops.u8 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u8 using hCapLin
  ch_step ops.u24 using hCapLin; ch_step ops.u8 using hCapLin; ch_step ops.u8 using hCapLin
  ch_lets; rename_i hmRandPre
  refine ops.cpy (srcOff := 2040) (klen := 32) hmRandPre
    (Nat.le_trans (by simp +arith only) hCapLin) (by decide)
    (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; apply ch_bv64_add_ofNat; rfl)
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun _ _ => ?_
  clear hmRandPre; ch_step ops.u8 using hCapLin; rename_i hmPreSid
  let hdrBs : List UInt8 := [22, 0x03, verLo] ++ encodeU16BE msgLen
  let preSid : List UInt8 := hdrBs ++ [1] ++ encodeU24BE bodyLen ++ [0x03, 0x03] ++
    c0ArrToByteList hs.client_random ++ [UInt8.ofNat effSid.length]
  have hmPreSid' : S preSid 44 _ := ch_pre_sid_cast hVerByte
    (by simp only [Arg.val]; rw [hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc]) hMsgLt
    (by simp only [Arg.val]; rw [hLPack.extsCalc, hLPack.bodyCalc])
    (Nat.lt_trans (Nat.lt_of_le_of_lt (by dsimp only [bodyLen, extsLen]; simp +arith only) hMsgLt)
      (by decide))
    (Nat.lt_of_le_of_lt hEffLe (by decide)) hF.client_random hmPreSid
  clear hmPreSid
  refine wpRoInd_join (ts := [i64]) (fun (vPos, ()) mS =>
    vPos = BitVec.ofNat 64 (39 + effSid.length) ∧ S (preSid ++ effSid) (44 + effSid.length) mS)
    ?_ ?_
  · intro _ _
    by_cases hEff0 : effSid.length = 0
    · have hNil : effSid = [] := List.eq_nil_of_length_eq_zero hEff0
      have : BitVec.ofNat 64 effSid.length = 0#64 := by rw [hEff0]
      sym => fsteps; tactic =>
        exact ⟨by simp [hEff0, lift2], ch_acc_cast (by simp [hNil]) (by simp +arith only [hEff0])
          hmPreSid'⟩
    · have : 0#64 < BitVec.ofNat 64 effSid.length :=
        bv64_ofNat_pos (Nat.pos_of_ne_zero hEff0) (Nat.lt_of_le_of_lt hEffLe (by decide))
      have hSidNz : sidLen ≠ 0#64 := fun h => hEff0 (by rw [hEffEq, hSidBsL, h]; rfl)
      have hSidNN := hHrrOk hHrr0 hSidNz
      have hReadS := ch_eff_sid_read_pin hout0L hmPreSid'.1
        (Nat.le_trans (by simp +arith only) hCapLin) hOutBufMax hRest0 hmFix hmPreSid'.2
        (hSidRead hHrr0 hSidNz)
      sym => ro_nogrp; ftactic =>
        refine wpRoInd_acc_copy_disj (cap := outBufCap) (n := effSid.length)
          (srcPtr := sessIdPtr) (srcBs := sidBs) (F := Eq (hsKp.At hsPtr) ⋆ Eq mRest0)
          hMemcpy (by rw [hmPreSid'.1]; exact hmPreSid'.2) hReadS
          (by rw [hmPreSid'.1]; exact Nat.le_trans (by simp +arith only) hCapLin) hOutBufMax
          (by rw [hEffEq])
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc, hmPreSid'.1]; rfl)
          rfl rfl fun m' hm' => ?_
        sym => fsteps; tactic => exact ⟨by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              BitVec.ofNat_eq_ofNat, Nat.reducePow]; omega,
          by simp [hmPreSid'.1, hEffEq], by simpa [hmPreSid'.1, hEffEq] using hm'⟩
  rintro ⟨_, ⟨⟩⟩ mS ⟨rfl, hmS⟩; clear hmPreSid' hSidBsL hHrrOk hSidRead
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u8 using hCapLin; ch_step ops.u8 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u8 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_lets
  rename_i hmMid
  let prePub := preSid ++ effSid ++ chMidFixed extsLen ksPub grp
  have hmMid' : S prePub (91 + effSid.length) _ := ch_mid_cast hLPack.extsCalc
    (Nat.lt_of_le_of_lt (by dsimp only [extsLen]; simp +arith only) hMsgLt)
    (by rw [hLPack.ksDef]; split <;> decide) hGTrunc hmMid
  clear hmMid
  refine wpRoInd_join (ts := []) (fun () mK =>
    S (prePub ++ pub.take ksPub) (91 + effSid.length + ksPub) mK) ?_ ?_
  · intro _ _
    by_cases hgr : grp = 0x0017#16
    · have hksEq : ksPub = 65 := hLPack.ksDef.trans (ite_eq_left hgr)
      have hpubEq : (hsKp.toBytes.drop 2464).take 65 = pub.take ksPub := by
        rw [SSL_HANDSHAKE.slice_ecdhe_public_p256 hsKp, hF.pub_p256 hgr]
        simp only [pub, hgr, hksEq, ↓reduceIte]
        rw [List.take_of_length_le (by rw [c0ArrToByteList_length]; exact Nat.le_refl _)]; rfl
      sym => ro_nogrp; ftactic =>
        refine ops.cpy (srcOff := 2464) (klen := 65) hmMid'
          (Nat.le_trans (by simp +arith only [hksEq]) hCapLin) (by decide) (by
            simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ch_acc_cast (by rw [hpubEq]) (by simp +arith only [hksEq]) hm'
    · have hksEq : ksPub = 32 := hLPack.ksDef.trans (ite_eq_right hgr)
      have hpubEq : (hsKp.toBytes.drop 2136).take 32 = pub.take ksPub := by
        rw [SSL_HANDSHAKE.slice_ecdhe_public hsKp, hF.pub_x25519 hgr]
        simp only [pub, hgr, hksEq, ↓reduceIte]
        rw [List.take_of_length_le (by rw [c0ArrToByteList_length]; exact Nat.le_refl _)]; rfl
      sym => ro_nogrp; ftactic =>
        refine ops.cpy (srcOff := 2136) (klen := 32) hmMid'
          (Nat.le_trans (by simp +arith only [hksEq]) hCapLin) (by decide) (by
            simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ch_acc_cast (by rw [hpubEq]) (by simp +arith only [hksEq]) hm'
  intro ⟨⟩ mK hmK; clear hmMid'
  let accK := prePub ++ pub.take ksPub
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (vP, ()) mN =>
    vP = BitVec.ofNat 64 (86 + effSid.length + ksPub + sniExt) ∧
      S (accK ++ chExtSni hs) (91 + effSid.length + ksPub + sniExt) mN) ?_ ?_
  · intro _ _
    by_cases hsn : hs.sni_len ≠ 0#8
    · have hsnEq : sniExt = 9 + hs.sni_len.toNat := hLPack.sniDef.trans (ite_eq_left hsn)
      have hCapSni : 91 + effSid.length + ksPub + 9 + hs.sni_len.toNat ≤ outBufCap :=
        Nat.le_trans (by simp +arith only [hsnEq]) hCapLin
      have : 0#64 < BitVec.ofNat 64 sniExt := hsnEq ▸
        bv64_ofNat_pos (by simp +arith only)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSniL 9) (by decide))
      have hmKMem := hmK.2
      sym => ro_nogrp; ftactic =>
        have _ := hmK
        ch_step ops.u16 using hCapSni; ch_step ops.u16 using hCapSni; ch_step ops.u16 using hCapSni
        ch_step ops.u8 using hCapSni; ch_step ops.u16 using hCapSni
        ch_lets; rename_i hmSniPre
        refine ops.cpy (srcOff := 2600) (klen := hs.sni_len.toNat) hmSniPre
          (Nat.le_trans (by simp +arith only) hCapSni)
          (Nat.le_trans (Nat.add_le_add_left hSniL 2600) (by decide))
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (by simp only [Arg.val, hF.sni_len]; exact bv_zext8_eq_ofNat _) fun m' hm' => ?_
        sym => fsteps; tactic =>
          refine ⟨by
            simp only [BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add]
            apply congrArg (BitVec.ofNat 64); simp +arith only [hsnEq],
            ch_sni_cast hsn hsnEq hSniL hF.sni_len hF.sni hm'⟩
    · have hsnEq : sniExt = 0 := hLPack.sniDef.trans (ite_eq_right hsn)
      have : BitVec.ofNat 64 sniExt = 0#64 := by rw [hsnEq]
      sym => fsteps; tactic =>
        refine ⟨?_, ch_acc_cast (by simp [accK, chExtSni, hsn]) (by simp +arith only [hsnEq]) hmK⟩
        simp only [hsnEq, BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add]
        apply congrArg (BitVec.ofNat 64); simp +arith only
  rintro ⟨_, ⟨⟩⟩ mN ⟨rfl, hmN⟩; clear hmK
  let accN := accK ++ chExtSni hs
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (vP, ()) mA =>
    vP = BitVec.ofNat 64 (86 + effSid.length + ksPub + sniExt + alpnExt) ∧
      S (accN ++ chExtAlpn hs) (91 + effSid.length + ksPub + sniExt + alpnExt) mA) ?_ ?_
  · intro _ _
    by_cases hal : hs.alpn_len ≠ 0#8
    · have halEq : alpnExt = 6 + hs.alpn_len.toNat := hLPack.alpnDef.trans (ite_eq_left hal)
      have hCapAlpn : 91 + effSid.length + ksPub + sniExt + 6 + hs.alpn_len.toNat ≤ outBufCap :=
        Nat.le_trans (by simp +arith only [halEq]) hCapLin
      have : 0#64 < BitVec.ofNat 64 alpnExt := halEq ▸
        bv64_ofNat_pos (by simp +arith only)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hAlpnL 6) (by decide))
      have hmNMem := hmN.2
      sym => ro_nogrp; ftactic =>
        have _ := hmN
        ch_step ops.u16 using hCapAlpn; ch_step ops.u16 using hCapAlpn
        ch_step ops.u16 using hCapAlpn; ch_lets; rename_i hmAlpnPre
        refine ops.cpy (srcOff := 2664) (klen := hs.alpn_len.toNat) hmAlpnPre
          (Nat.le_trans (by simp +arith only) hCapAlpn)
          (Nat.le_trans (Nat.add_le_add_left hAlpnL 2664) (by decide))
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (by simp only [Arg.val, hF.alpn_len]; exact bv_zext8_eq_ofNat _) fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ⟨by
            rw [bv64_ofNat_add_eq (Nat.lt_trans
              (Nat.lt_of_le_of_lt (by simp +arith only) hMsgLt) (by decide))],
            ch_alpn_cast hal halEq hAlpnL hF.alpn_len hF.alpn hm'⟩
    · have halEq : alpnExt = 0 := hLPack.alpnDef.trans (ite_eq_right hal)
      have : BitVec.ofNat 64 alpnExt = 0#64 := by rw [halEq]
      sym => fsteps; tactic =>
        exact ⟨by rw [halEq, Nat.add_zero],
          ch_acc_cast (by simp [accN, chExtAlpn, hal]) (by simp +arith only [halEq]) hmN⟩
  rintro ⟨_, ⟨⟩⟩ mA ⟨rfl, hmA⟩; clear hmN
  let accA := accN ++ chExtAlpn hs
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () mC =>
    S (accA ++ chExtCookie hs) (91 + effSid.length + ksPub + sniExt + alpnExt + ckExt) mC)
    (fun _ _ => by
      have : BitVec.ofNat 64 ckExt = 0#64 := by rw [hCk0]
      sym => fsteps; tactic =>
        exact ch_acc_cast (by simp [accA, chExtCookie, hHrr0]) (by simp +arith only [hCk0]) hmA) ?_
  intro ⟨⟩ mC hmC; clear hmA
  have hExactRec : accA ++ chExtCookie hs = recBs := ch_exact_rec_wrap hs hsKp effSid pub verLo grp
    ksPub sniExt alpnExt ckExt hSniL hAlpnL hCkL hF.grpEq hF.hrr_received rfl hLPack.ksDef hF.pubLe
    hF.client_random ⟨hF.sni_len, hF.sni⟩ ⟨hF.alpn_len, hF.alpn⟩
    ⟨hF.hrr_had_cookie, hF.hrr_cookie_len, hF.hrr_cookie⟩ hLPack.sniDef hLPack.alpnDef hLPack.ckDef
  have hmC' : (Eq (recBs.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 recBs.length)
      (outBufCap - recBs.length) ⋆ (Eq (hsKp.At hsPtr) ⋆ Eq mRest0)) mC :=
    (ch_acc_cast hExactRec (by
      rw [hF.recBsL]; dsimp only [msgLen, bodyLen, extsLen]; simp +arith only) hmC).2
  clear hmC
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i16]) (fun (mk1, ()) m_ =>
    mk1 = (if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) ∧ mC = m_)
    (fun _ _ => by
      by_cases hsn : hs.sni_len ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 sniExt := by
          rw [hLPack.sniDef, ite_eq_left hsn]
          exact bv64_ofNat_pos (by simp +arith only)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSniL 9) (by decide))
        sym => fsteps; tactic => exact ⟨by simp [hsn], rfl⟩
      · have : BitVec.ofNat 64 sniExt = 0#64 := by
          rw [hLPack.sniDef]; simp [Classical.not_not.mp hsn]
        sym => fsteps; tactic => exact ⟨by simp [hsn], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i16]) (fun (mk2, ()) m_ =>
    mk2 = ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) |||
      (if hs.alpn_len ≠ 0#8 then 0x0008#16 else 0#16)) ∧ mC = m_)
    (fun _ _ => by
      by_cases hal : hs.alpn_len ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 alpnExt := by
          rw [hLPack.alpnDef, ite_eq_left hal]
          exact bv64_ofNat_pos (by simp +arith only)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hAlpnL 6) (by decide))
        sym => fsteps; tactic => exact ⟨by simp [hal], rfl⟩
      · have : BitVec.ofNat 64 alpnExt = 0#64 := by
          rw [hLPack.alpnDef]; simp [Classical.not_not.mp hal]
        sym => fsteps; tactic => exact ⟨by simp [hal], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i16]) (fun (mk3, ()) m_ => mk3 = chRecExtMask hs ∧ mC = m_)
    (fun _ _ => by
      have : BitVec.ofNat 64 ckExt = 0#64 := by rw [hCk0]
      sym => fsteps; tactic => exact ⟨(ch_mask_or3 hs).2 (by simp [hHrr0]), rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  rename_i mM hmM
  let hsMask := hsKp.set_ch_exts_sent_mask (chRecExtMask hs)
  have hTrMask : hsMask.transcript = hs.transcript := hF.transcript
  have hmMaskPin : (Eq (hsMask.At hsPtr) ⋆ Eq (recBs.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
      Eq mRest0) mM := by dsimp only [hsMask]; framecalc
  have hrecSplit : recBs = hdrBs ++ msgBs := by
    dsimp only [recBs, msgBs, hdrBs, verLo, buildClientHelloRecBytes]
    rw [hF.hrr_received, hF.msgBsL]
  have hmMaskUnpin := ch_mask_unpin hTrMask hrecSplit hRest0 hmMaskPin
  have hQinst := hTail'.2.2
  rw [ite_eq_right (by simp only [hKp0, false_or]; rw [hF.recBsL]; exact hCapBad)] at hQinst
  have hCapEq : (5#64 + (4#64 + (35#64 + BitVec.ofNat 64 effSid.length + 2#64 + 6#64 + 2#64 +
      2#64 + (25#64 + (10#64 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt +
        BitVec.ofNat 64 alpnExt + BitVec.ofNat 64 ckExt)))) = BitVec.ofNat 64 recBs.length := by
    rw [hF.recBsL]; dsimp only [msgLen, bodyLen, extsLen]
    simp only [← BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); simp +arith only
  refine wpRoInd_tr_upd_ch hTrUpd (hTrMask.symm ▸ hTrPack.trStruct) (hTrMask.symm ▸ hTrPack.trWf)
    (by simp [hdrBs, encodeU16BE])
    (by rw [hF.msgBsL]; dsimp only [msgLen]; simp +arith only)
    (by rw [hF.msgBsL]; exact hMsgLt)
    (fun h herrF hmd => by
      have h2 := hTail'.2.1 h herrF hmd; rw [hF.recBsL] at h2
      let ⟨hd0, hmH⟩ := h2 hCapOk
      exact ⟨ch_disj_mM hout0L (by rw [hF.recBsL]; exact hBufFit) hOutBufMax hd0 hmFix hmMaskPin,
        hmH⟩)
    (by simp [Arg.val]) (by simp [Arg.val])
    (by
      simp only [Arg.val, hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc]
      exact congrArg (BitVec.ofNat 64) hF.msgBsL.symm)
    hmMaskUnpin
    (fun herr => by
      rw [ite_eq_left herr] at hQinst
      sym => fsteps; tactic => rw [← hrecSplit, hTrMask] at hmMaskUnpin; fperm hmMaskUnpin)
    (fun herrF hmdN hovf tr' mT hTr' hbuf' hmT => by
      rw [ite_eq_right (by simp [herrF]), ite_eq_left ⟨hmdN, hovf⟩] at hQinst
      sym => fsteps; tactic =>
        exact hQinst tr' mT (by rwa [hTrMask] at hTr')
          (hbuf'.trans (congrArg SSL_TRANSCRIPT.buffer hTrMask))
          (by rw [← hrecSplit] at hmT; fperm hmT))
    (fun herrF hnotOvf tr' trBuf' mT hTr' hbuf' hwf' htkNone htkSome hmT => by
      rw [ite_eq_right (by simp [herrF]), ite_eq_right hnotOvf] at hQinst
      rw [← hrecSplit] at hmT
      sym => fsteps; tactic =>
        exact hQinst tr' trBuf' _ (by rwa [hTrMask] at hTr')
          (hbuf'.trans (congrArg SSL_TRANSCRIPT.buffer hTrMask))
          hwf' htkNone htkSome (by rw [hCapEq] at *; framecalc))

private structure ChSess2 (hsPtr v : BitVec 64) : Prop where
  eq : v = hsPtr + 2280#64

set_option maxRecDepth 4096 in
set_option maxHeartbeats 780000 in
private theorem ch_rec_ch2_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hWriteU16 : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec)
    (hWriteU24 : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec)
    (hGenKp : Γ.Has "cw_gen_keypair" cwGenKeypairSpec)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (Q : Post [i32]) (X : XPost) (c : ChCoreArgs ro Q) (hHrrNz : c.hs.hrr_received ≠ 0#8) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_build_client_hello_rec_body
      (c.hsPtr, c.sessIdPtr, c.sidLen, c.outPtr, c.outLenPtr, c.outCap, ()) c.m Q X := by
  rcases c with ⟨hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, m, hs, bt, cid?, sidBs,
    trBuf, outBufCap, oldOutLen, R, hnnHs, hnnOut, hnnOutLen, hSidLe, hHrrOk, hPtrValid,
    hOutBufMax, hSidHs, hSniL, hAlpnL, hCkL, hSidBsL, hTrPack, hm, hSidRead, hTail⟩
  dsimp only at hHrrNz ⊢
  have hNotGt32 : ¬ (32#64 < sidLen) := by rw [BitVec.lt_def]; simp; omega
  have hHrrZ32 := (bv8_zext32_ne_zero _).mpr hHrrNz
  obtain ⟨out0Bs, hout0L, mRest0, hRest0, hmFix⟩ := ch_pin_out0 hm; clear hm hSidRead hHrrOk
  let grp := chRecGroup hs
  obtain ⟨effSid, ksPub, sniExt, alpnExt, ckExt, hLPack⟩ :=
    mkChLensPack hs sidBs (by omega) hSidHs hSniL hAlpnL hCkL
  let extsLen := 35 + ksPub + sniExt + alpnExt + ckExt
  let bodyLen := 47 + effSid.length + extsLen
  let msgLen := 4 + bodyLen
  have hEffLe := hLPack.effLe; have hMsgLt := hLPack.msgLt
  unfold Func.wpRoInd bssl_tls13_build_client_hello_rec_body; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () m_ => m = m_)
    (fun _ _ => by sym => fsteps; tactic => rfl) ?_
  rintro ⟨⟩ _ rfl; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64, i64])
    (fun (vSessPtr, vSidLen, ()) m1 => vSidLen = BitVec.ofNat 64 effSid.length ∧
      ChSess2 hsPtr vSessPtr ∧ m = m1)
    (fun _ _ => by
      sym => fsteps; tactic =>
        have hEffN : effSid.length = hs.legacy_session_id_len.toNat := by
          rw [hLPack.effDef]; simp only [hHrrNz, ↓reduceIte]
          rw [List.length_take_of_le (by rw [c0ArrToByteList_length]; omega)]
        exact ⟨by rw [hEffN, bv_zext8_eq_ofNat],
          ⟨by simp [bv64_signExtend_zero, BitVec.add_zero]⟩, rfl⟩) ?_
  rintro ⟨vSessPtr, _, ⟨⟩⟩ _ ⟨rfl, hSess2, rfl⟩
  clear hHrrZ32
  let hs2 := hs.set_selected_group grp
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i32]) (fun (vG, ()) m_ => vG = grp.setWidth 32 ∧ m = m_)
    (fun _ _ => by
      by_cases hg : hs.selected_group = 0x0017#16
      · sym => fsteps; tactic => exact ⟨by simp [grp, chRecGroup, hg], rfl⟩
      · sym => fsteps; tactic => exact ⟨by simp [grp, chRecGroup, hg], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps; ftactic =>
  rename_i mS2 hmS2
  have hGTrunc : BitVec.setWidth 16 (BitVec.setWidth 32 grp) = grp := by
    apply BitVec.eq_of_toNat_eq; simp
  refine wpRoInd_ch_gen_kp (hs := hs) (hs2 := hs2) (sidBs := sidBs) (grp := grp)
    (F := Eq (out0Bs.At outPtr) ⋆ Eq mRest0) hGenKp rfl (by simp [Arg.val, hGTrunc])
    (by dsimp only [hs2]; rw [hGTrunc] at *; framecalc)
    (fun hgr priv' pubX pubP => by
      dsimp only [hs2, chBuildHsPreTr]; rw [ite_eq_right hHrrNz, ite_eq_left hgr])
    (fun hgr priv' pubX pubP => by
      dsimp only [hs2, chBuildHsPreTr]; rw [ite_eq_right hHrrNz, ite_eq_right hgr]) rfl
    fun kpOk p256Ok priv' pubX pubP m2 hP256Eq hPubXEq hKpOkEq hm2 => ?_
  clear hmS2 mS2 hs2 hNotGt32 hSidLe hSidBsL
  obtain ⟨hsKp, hHsKpEq, hF⟩ : ∃ hsKp, hsKp = chBuildHsPreTr hs sidBs priv' pubX pubP ∧
      HsKpPack hs hsKp effSid pubX pubP grp ksPub msgLen := by
    have h := hsKp_elim_meta hs sidBs effSid priv' pubX pubP hSniL hAlpnL hCkL
    dsimp only at h
    rwa [← hLPack.ksDef, ← hLPack.sniDef, ← hLPack.alpnDef, ← hLPack.ckDef] at h
  rw [← hHsKpEq] at hm2
  let pub := if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX
  let msgBs := buildClientHelloMsgBytes hsKp effSid pub
  let recBs := buildClientHelloRecBytes hsKp effSid pub
  have hTail' := chCoreTail_inst hTail hP256Eq hPubXEq hLPack.effDef hKpOkEq hHsKpEq
  dsimp only [ChCoreTailInst] at hTail'
  by_cases hKp0 : kpOk = 0#32
  · have hQ0 := hTail'.2.2; rw [ite_eq_left (Or.inl hKp0)] at hQ0; subst hKp0
    sym => fsteps; tactic => exact ch_unpin_raw hout0L hRest0 (by fperm hm2)
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 ksPub ∧ m2 = m_)
    (fun _ _ => by by_cases hgr : grp = 0x0017#16 <;>
      (sym => fsteps; tactic => exact ⟨by rw [hLPack.ksDef]; dsimp only [grp] at hgr; simp [hgr],
        rfl⟩)) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 sniExt ∧ m2 = m_)
    (fun _ _ => by
      by_cases hsn : hs.sni_len ≠ 0#8
      · have := bv_u8_pos_zext32 (hF.sni_len.symm ▸ hsn)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; rw [hLPack.sniDef, ite_eq_left hsn, hF.sni_len]
          exact bv64_add_zext_eq 9 hs.sni_len (by decide)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSniL 9) (by decide))
      · have hsn0 : hs.sni_len = 0#8 := Classical.not_not.mp hsn
        have : hsKp.sni_len = 0#8 := hF.sni_len.trans hsn0
        sym => fsteps; tactic => exact ⟨by rw [hLPack.sniDef]; simp [hsn0], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 alpnExt ∧ m2 = m_)
    (fun _ _ => by
      by_cases hal : hs.alpn_len ≠ 0#8
      · have := bv_u8_pos_zext32 (hF.alpn_len.symm ▸ hal)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; rw [hLPack.alpnDef, ite_eq_left hal, hF.alpn_len]
          exact bv64_add_zext_eq 6 hs.alpn_len (by decide)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hAlpnL 6) (by decide))
      · have hal0 : hs.alpn_len = 0#8 := Classical.not_not.mp hal
        have : hsKp.alpn_len = 0#8 := hF.alpn_len.trans hal0
        sym => fsteps; tactic => exact ⟨by rw [hLPack.alpnDef]; simp [hal0], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  have hKpHrrZ32 := (bv8_zext32_ne_zero _).mpr (hF.hrr_received.symm ▸ hHrrNz)
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (v, ()) m_ => v = BitVec.ofNat 64 ckExt ∧ m2 = m_)
    (fun _ _ => by
      by_cases hck : hs.hrr_had_cookie ≠ 0#8
      · have := (bv8_zext32_ne_zero _).mpr (hF.hrr_had_cookie.symm ▸ hck)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; rw [hLPack.ckDef, ite_eq_left ⟨hHrrNz, hck⟩, hF.hrr_cookie_len]
          exact bv64_add_zext_eq 6 hs.hrr_cookie_len (by decide)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hCkL 6) (by decide))
      · have hck0 : hs.hrr_had_cookie = 0#8 := Classical.not_not.mp hck
        have : hsKp.hrr_had_cookie = 0#8 := hF.hrr_had_cookie.trans hck0
        sym => fsteps; tactic => exact ⟨by rw [hLPack.ckDef]; simp [hck0], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  by_cases hCapBad : outCap.toNat < 5 + msgLen
  · have hQ0 := hTail'.2.2
    rw [ite_eq_left (Or.inr (by rw [hF.recBsL]; exact hCapBad))] at hQ0
    have : outCap < (5#64 + ((4 : BitVec 64) + ((2 : BitVec 64) + 32 + 1 +
        BitVec.ofNat 64 effSid.length + 2 + 6 + 2 + 2 + ((7 : BitVec 64) + 10 + 8 +
          (10 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt +
          BitVec.ofNat 64 ckExt)))) := by
      rw [hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc, BitVec.lt_def, hLPack.fiveMsgNat]
      exact hCapBad
    sym => fsteps; tactic => exact ch_unpin_raw hout0L hRest0 (by fperm hm2)
  have hCapOk : 5 + msgLen ≤ outCap.toNat := Nat.le_of_not_lt hCapBad
  have hBufFit : 5 + msgLen ≤ outBufCap := by
    have h1 := hTail'.1; rw [hF.recBsL] at h1; exact h1 hCapOk
  have hCapLin : 91 + effSid.length + ksPub + sniExt + alpnExt + ckExt ≤ outBufCap :=
    Nat.le_trans (by dsimp only [msgLen, bodyLen, extsLen]; simp +arith only) hBufFit
  have hNoOvf : ¬ (outCap < (5#64 + ((4 : BitVec 64) + ((2 : BitVec 64) + 32 + 1 +
      BitVec.ofNat 64 effSid.length + 2 + 6 + 2 + 2 + ((7 : BitVec 64) + 10 + 8 +
        (10 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt + BitVec.ofNat 64 alpnExt +
        BitVec.ofNat 64 ckExt))))) := by
    rw [hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc, BitVec.lt_def, hLPack.fiveMsgNat]
    exact hCapBad
  let S := ChAccState outPtr hsPtr outBufCap hsKp mRest0
  have ops := mkChAccOps (ro := ro) (Γ := Γ) (Ψ := Ψ) (Q := Q) (X := X) (outPtr := outPtr)
    (hsPtr := hsPtr) (outBufCap := outBufCap) (hsKp := hsKp) (mRest0 := mRest0)
    hMemcpy hWriteU16 hWriteU24 hOutBufMax
  sym => ro_nogrp; ftactic =>
  rename_i hcOvf; clear hNoOvf hcOvf
  have hmA0 : S [] 0 m2 := ⟨rfl, by
    rw [list_At_nil_eq_empty, eq_empty_eq_emp, Nat.sub_zero, BitVec.add_zero, emp_sep]
    exact sep_mono (P := Eq (out0Bs.At outPtr)) (P' := region outPtr outBufCap)
      (fun _ hx => ⟨out0Bs, hout0L, hx.symm⟩) (by fperm hm2)⟩
  ch_step ops.u8 using hCapLin; ch_step ops.u8 using hCapLin; rename_i hmV0
  have hmV0Mem := hmV0.2
  let verLo : UInt8 := if hs.hrr_received ≠ 0#8 then 0x03 else 0x01
  refine wpRoInd_join (ts := [i32]) (fun (vVer, ()) m_ => vVer = 3#32 ∧ S [22, 3] 2 m_)
    (fun _ _ => by sym => fsteps; tactic => exact ⟨rfl, ch_acc_cast rfl rfl hmV0⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, hmV⟩; clear hmV0 hmV0Mem
  have hVerByte : UInt8.ofNat ((3#32 : BitVec 32).setWidth 8).toNat = verLo := by
    simp [verLo, hHrrNz]
  have _ := hmV
  ch_step ops.u8 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u8 using hCapLin
  ch_step ops.u24 using hCapLin; ch_step ops.u8 using hCapLin; ch_step ops.u8 using hCapLin
  ch_lets; rename_i hmRandPre
  refine ops.cpy (srcOff := 2040) (klen := 32) hmRandPre
    (Nat.le_trans (by simp +arith only) hCapLin) (by decide)
    (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; apply ch_bv64_add_ofNat; rfl)
    (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun _ _ => ?_
  clear hmRandPre; ch_step ops.u8 using hCapLin; rename_i hmPreSid
  let hdrBs : List UInt8 := [22, 0x03, verLo] ++ encodeU16BE msgLen
  let preSid : List UInt8 := hdrBs ++ [1] ++ encodeU24BE bodyLen ++ [0x03, 0x03] ++
    c0ArrToByteList hs.client_random ++ [UInt8.ofNat effSid.length]
  have hmPreSid' : S preSid 44 _ := ch_pre_sid_cast hVerByte
    (by simp only [Arg.val]; rw [hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc]) hMsgLt
    (by simp only [Arg.val]; rw [hLPack.extsCalc, hLPack.bodyCalc])
    (Nat.lt_trans (Nat.lt_of_le_of_lt (by dsimp only [bodyLen, extsLen]; simp +arith only) hMsgLt)
      (by decide))
    (Nat.lt_of_le_of_lt hEffLe (by decide)) hF.client_random hmPreSid
  clear hmPreSid
  refine wpRoInd_join (ts := [i64]) (fun (vPos, ()) mS =>
    vPos = BitVec.ofNat 64 (39 + effSid.length) ∧ S (preSid ++ effSid) (44 + effSid.length) mS)
    ?_ ?_
  · intro _ _
    by_cases hEff0 : effSid.length = 0
    · have hNil : effSid = [] := List.eq_nil_of_length_eq_zero hEff0
      have : BitVec.ofNat 64 effSid.length = 0#64 := by rw [hEff0]
      sym => fsteps; tactic =>
        exact ⟨by simp [hEff0, lift2], ch_acc_cast (by simp [hNil]) (by simp +arith only [hEff0])
          hmPreSid'⟩
    · have : 0#64 < BitVec.ofNat 64 effSid.length :=
        bv64_ofNat_pos (Nat.pos_of_ne_zero hEff0) (Nat.lt_of_le_of_lt hEffLe (by decide))
      have hEffSl : (hsKp.toBytes.drop 2280).take effSid.length = effSid := by
        have ⟨hIdEq, _⟩ := hF.hrr_sid hHrrNz
        have hEffN : effSid.length = hs.legacy_session_id_len.toNat := by
          rw [hLPack.effDef]; simp only [hHrrNz, ↓reduceIte]
          rw [List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hSidHs)]
        rw [hEffN, ch_arr_take_slice hSidHs (SSL_HANDSHAKE.slice_legacy_session_id hsKp), hIdEq,
          hLPack.effDef]
        simp only [hHrrNz, ↓reduceIte]
      have hSessNN : vSessPtr ≠ 0#64 := hSess2.eq.symm ▸ ch_ptr2280_ne_zero hPtrValid
      sym => ro_nogrp; ftactic =>
        refine ops.cpy (srcOff := 2280) (klen := effSid.length) hmPreSid'
          (Nat.le_trans (by simp +arith only) hCapLin)
          (Nat.le_trans (Nat.add_le_add_left hEffLe 2280) (by decide))
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, hSess2.eq]) rfl fun m' hm' => ?_
        sym => fsteps; tactic => exact ⟨by
            simp only [BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add],
          ch_acc_cast (by rw [hEffSl]) (by simp +arith only) hm'⟩
  rintro ⟨_, ⟨⟩⟩ mS ⟨rfl, hmS⟩; clear hmPreSid' hSess2
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u8 using hCapLin; ch_step ops.u8 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u8 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin; ch_step ops.u16 using hCapLin
  ch_step ops.u16 using hCapLin; ch_lets
  rename_i hmMid
  let prePub := preSid ++ effSid ++ chMidFixed extsLen ksPub grp
  have hmMid' : S prePub (91 + effSid.length) _ := ch_mid_cast hLPack.extsCalc
    (Nat.lt_of_le_of_lt (by dsimp only [extsLen]; simp +arith only) hMsgLt)
    (by rw [hLPack.ksDef]; split <;> decide) hGTrunc hmMid
  clear hmMid
  refine wpRoInd_join (ts := []) (fun () mK =>
    S (prePub ++ pub.take ksPub) (91 + effSid.length + ksPub) mK) ?_ ?_
  · intro _ _
    by_cases hgr : grp = 0x0017#16
    · have hksEq : ksPub = 65 := hLPack.ksDef.trans (ite_eq_left hgr)
      have hpubEq : (hsKp.toBytes.drop 2464).take 65 = pub.take ksPub := by
        rw [SSL_HANDSHAKE.slice_ecdhe_public_p256 hsKp, hF.pub_p256 hgr]
        simp only [pub, hgr, hksEq, ↓reduceIte]
        rw [List.take_of_length_le (by rw [c0ArrToByteList_length]; exact Nat.le_refl _)]; rfl
      sym => ro_nogrp; ftactic =>
        refine ops.cpy (srcOff := 2464) (klen := 65) hmMid'
          (Nat.le_trans (by simp +arith only [hksEq]) hCapLin) (by decide) (by
            simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ch_acc_cast (by rw [hpubEq]) (by simp +arith only [hksEq]) hm'
    · have hksEq : ksPub = 32 := hLPack.ksDef.trans (ite_eq_right hgr)
      have hpubEq : (hsKp.toBytes.drop 2136).take 32 = pub.take ksPub := by
        rw [SSL_HANDSHAKE.slice_ecdhe_public hsKp, hF.pub_x25519 hgr]
        simp only [pub, hgr, hksEq, ↓reduceIte]
        rw [List.take_of_length_le (by rw [c0ArrToByteList_length]; exact Nat.le_refl _)]; rfl
      sym => ro_nogrp; ftactic =>
        refine ops.cpy (srcOff := 2136) (klen := 32) hmMid'
          (Nat.le_trans (by simp +arith only [hksEq]) hCapLin) (by decide) (by
            simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ch_acc_cast (by rw [hpubEq]) (by simp +arith only [hksEq]) hm'
  intro ⟨⟩ mK hmK; clear hmMid'
  let accK := prePub ++ pub.take ksPub
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (vP, ()) mN =>
    vP = BitVec.ofNat 64 (86 + effSid.length + ksPub + sniExt) ∧
      S (accK ++ chExtSni hs) (91 + effSid.length + ksPub + sniExt) mN) ?_ ?_
  · intro _ _
    by_cases hsn : hs.sni_len ≠ 0#8
    · have hsnEq : sniExt = 9 + hs.sni_len.toNat := hLPack.sniDef.trans (ite_eq_left hsn)
      have hCapSni : 91 + effSid.length + ksPub + 9 + hs.sni_len.toNat ≤ outBufCap :=
        Nat.le_trans (by simp +arith only [hsnEq]) hCapLin
      have : 0#64 < BitVec.ofNat 64 sniExt := hsnEq ▸
        bv64_ofNat_pos (by simp +arith only)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSniL 9) (by decide))
      have hmKMem := hmK.2
      sym => ro_nogrp; ftactic =>
        have _ := hmK
        ch_step ops.u16 using hCapSni; ch_step ops.u16 using hCapSni; ch_step ops.u16 using hCapSni
        ch_step ops.u8 using hCapSni; ch_step ops.u16 using hCapSni
        ch_lets; rename_i hmSniPre
        refine ops.cpy (srcOff := 2600) (klen := hs.sni_len.toNat) hmSniPre
          (Nat.le_trans (by simp +arith only) hCapSni)
          (Nat.le_trans (Nat.add_le_add_left hSniL 2600) (by decide))
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (by simp only [Arg.val, hF.sni_len]; exact bv_zext8_eq_ofNat _) fun m' hm' => ?_
        sym => fsteps; tactic =>
          refine ⟨by
            simp only [BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add]
            apply congrArg (BitVec.ofNat 64); simp +arith only [hsnEq],
            ch_sni_cast hsn hsnEq hSniL hF.sni_len hF.sni hm'⟩
    · have hsnEq : sniExt = 0 := hLPack.sniDef.trans (ite_eq_right hsn)
      have : BitVec.ofNat 64 sniExt = 0#64 := by rw [hsnEq]
      sym => fsteps; tactic =>
        refine ⟨?_, ch_acc_cast (by simp [accK, chExtSni, hsn]) (by simp +arith only [hsnEq]) hmK⟩
        simp only [hsnEq, BitVec.ofNat_eq_ofNat, ← BitVec.ofNat_add]
        apply congrArg (BitVec.ofNat 64); simp +arith only
  rintro ⟨_, ⟨⟩⟩ mN ⟨rfl, hmN⟩; clear hmK
  let accN := accK ++ chExtSni hs
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i64]) (fun (vP, ()) mA =>
    vP = BitVec.ofNat 64 (86 + effSid.length + ksPub + sniExt + alpnExt) ∧
      S (accN ++ chExtAlpn hs) (91 + effSid.length + ksPub + sniExt + alpnExt) mA) ?_ ?_
  · intro _ _
    by_cases hal : hs.alpn_len ≠ 0#8
    · have halEq : alpnExt = 6 + hs.alpn_len.toNat := hLPack.alpnDef.trans (ite_eq_left hal)
      have hCapAlpn : 91 + effSid.length + ksPub + sniExt + 6 + hs.alpn_len.toNat ≤ outBufCap :=
        Nat.le_trans (by simp +arith only [halEq]) hCapLin
      have : 0#64 < BitVec.ofNat 64 alpnExt := halEq ▸
        bv64_ofNat_pos (by simp +arith only)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hAlpnL 6) (by decide))
      have hmNMem := hmN.2
      sym => ro_nogrp; ftactic =>
        have _ := hmN
        ch_step ops.u16 using hCapAlpn; ch_step ops.u16 using hCapAlpn
        ch_step ops.u16 using hCapAlpn; ch_lets; rename_i hmAlpnPre
        refine ops.cpy (srcOff := 2664) (klen := hs.alpn_len.toNat) hmAlpnPre
          (Nat.le_trans (by simp +arith only) hCapAlpn)
          (Nat.le_trans (Nat.add_le_add_left hAlpnL 2664) (by decide))
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (by simp only [Arg.val, hF.alpn_len]; exact bv_zext8_eq_ofNat _) fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ⟨by
            rw [bv64_ofNat_add_eq (Nat.lt_trans
              (Nat.lt_of_le_of_lt (by simp +arith only) hMsgLt) (by decide))],
            ch_alpn_cast hal halEq hAlpnL hF.alpn_len hF.alpn hm'⟩
    · have halEq : alpnExt = 0 := hLPack.alpnDef.trans (ite_eq_right hal)
      have : BitVec.ofNat 64 alpnExt = 0#64 := by rw [halEq]
      sym => fsteps; tactic =>
        exact ⟨by rw [halEq, Nat.add_zero],
          ch_acc_cast (by simp [accN, chExtAlpn, hal]) (by simp +arith only [halEq]) hmN⟩
  rintro ⟨_, ⟨⟩⟩ mA ⟨rfl, hmA⟩; clear hmN
  let accA := accN ++ chExtAlpn hs
  sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := []) (fun () mC =>
    S (accA ++ chExtCookie hs) (91 + effSid.length + ksPub + sniExt + alpnExt + ckExt) mC) ?_ ?_
  · intro _ _
    by_cases hck : hs.hrr_had_cookie ≠ 0#8
    · have hckEq : ckExt = 6 + hs.hrr_cookie_len.toNat :=
        hLPack.ckDef.trans (ite_eq_left ⟨hHrrNz, hck⟩)
      have hCapCk : 91 + effSid.length + ksPub + sniExt + alpnExt +
          6 + hs.hrr_cookie_len.toNat ≤ outBufCap :=
        Nat.le_trans (by simp +arith only [hckEq]) hCapLin
      have : 0#64 < BitVec.ofNat 64 ckExt := hckEq ▸
        bv64_ofNat_pos (by simp +arith only)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hCkL 6) (by decide))
      have hmAMem := hmA.2
      sym => ro_nogrp; ftactic =>
        have _ := hmA
        ch_step ops.u16 using hCapCk; ch_step ops.u16 using hCapCk; ch_step ops.u16 using hCapCk
        ch_lets; rename_i hmCkPre
        refine ops.cpy (srcOff := 2322) (klen := hs.hrr_cookie_len.toNat) hmCkPre
          (Nat.le_trans (by simp +arith only) hCapCk)
          (Nat.le_trans (Nat.add_le_add_left hCkL 2322) (by decide))
          (by simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; ch_bv_eq)
          (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (by simp only [Arg.val, hF.hrr_cookie_len]; exact bv_zext16_eq_ofNat _) fun m' hm' => ?_
        sym => fsteps; tactic =>
          exact ch_ck_cast ⟨hHrrNz, hck⟩ hckEq hCkL hF.hrr_cookie_len hF.hrr_cookie hm'
    · have hckEq : ckExt = 0 := hLPack.ckDef.trans (ite_eq_right (fun h => hck h.2))
      have : BitVec.ofNat 64 ckExt = 0#64 := by rw [hckEq]
      sym => fsteps; tactic =>
        exact ch_acc_cast (by simp [accA, chExtCookie, Classical.not_not.mp hck])
          (by simp +arith only [hckEq]) hmA
  intro ⟨⟩ mC hmC; clear hmA
  have hExactRec : accA ++ chExtCookie hs = recBs := ch_exact_rec_wrap hs hsKp effSid pub verLo grp
    ksPub sniExt alpnExt ckExt hSniL hAlpnL hCkL hF.grpEq hF.hrr_received rfl hLPack.ksDef hF.pubLe
    hF.client_random ⟨hF.sni_len, hF.sni⟩ ⟨hF.alpn_len, hF.alpn⟩
    ⟨hF.hrr_had_cookie, hF.hrr_cookie_len, hF.hrr_cookie⟩ hLPack.sniDef hLPack.alpnDef hLPack.ckDef
  have hmC' : (Eq (recBs.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 recBs.length)
      (outBufCap - recBs.length) ⋆ (Eq (hsKp.At hsPtr) ⋆ Eq mRest0)) mC :=
    (ch_acc_cast hExactRec (by
      rw [hF.recBsL]; dsimp only [msgLen, bodyLen, extsLen]; simp +arith only) hmC).2
  clear hmC; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i16]) (fun (mk1, ()) m_ =>
    mk1 = (if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) ∧ mC = m_)
    (fun _ _ => by
      by_cases hsn : hs.sni_len ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 sniExt := by
          rw [hLPack.sniDef, ite_eq_left hsn]; exact bv64_ofNat_pos (by omega) (by omega)
        sym => fsteps; tactic => exact ⟨by simp [hsn], rfl⟩
      · have : BitVec.ofNat 64 sniExt = 0#64 := by
          rw [hLPack.sniDef]; simp [Classical.not_not.mp hsn]
        sym => fsteps; tactic => exact ⟨by simp [hsn], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i16]) (fun (mk2, ()) m_ =>
    mk2 = ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) |||
      (if hs.alpn_len ≠ 0#8 then 0x0008#16 else 0#16)) ∧ mC = m_)
    (fun _ _ => by
      by_cases hal : hs.alpn_len ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 alpnExt := by
          rw [hLPack.alpnDef, ite_eq_left hal]; exact bv64_ofNat_pos (by omega) (by omega)
        sym => fsteps; tactic => exact ⟨by simp [hal], rfl⟩
      · have : BitVec.ofNat 64 alpnExt = 0#64 := by
          rw [hLPack.alpnDef]; simp [Classical.not_not.mp hal]
        sym => fsteps; tactic => exact ⟨by simp [hal], rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => ro_nogrp; ftactic =>
  refine wpRoInd_join (ts := [i16]) (fun (mk3, ()) m_ => mk3 = chRecExtMask hs ∧ mC = m_)
    (fun _ _ => by
      by_cases hck : hs.hrr_had_cookie ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 ckExt := by
          rw [hLPack.ckDef, ite_eq_left ⟨hHrrNz, hck⟩]; exact bv64_ofNat_pos (by omega) (by omega)
        sym => fsteps; tactic =>
          exact ⟨(bv16_or_zext32_trunc16 _ 0x0020#16).trans ((ch_mask_or3 hs).1 ⟨hHrrNz, hck⟩), rfl⟩
      · have : BitVec.ofNat 64 ckExt = 0#64 := by rw [hLPack.ckDef]; simp [Classical.not_not.mp hck]
        sym => fsteps; tactic => exact ⟨(ch_mask_or3 hs).2 (fun h => hck h.2), rfl⟩) ?_
  rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps; ftactic =>
  rename_i mM hmM
  let hsMask := hsKp.set_ch_exts_sent_mask (chRecExtMask hs)
  have hTrMask : hsMask.transcript = hs.transcript := hF.transcript
  have hmMaskPin : (Eq (hsMask.At hsPtr) ⋆ Eq (recBs.At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
      Eq mRest0) mM := by dsimp only [hsMask]; framecalc
  have hrecSplit : recBs = hdrBs ++ msgBs := by
    dsimp only [recBs, msgBs, hdrBs, verLo, buildClientHelloRecBytes]
    rw [hF.hrr_received, hF.msgBsL]
  have hmMaskUnpin := ch_mask_unpin hTrMask hrecSplit hRest0 hmMaskPin
  have hQinst := hTail'.2.2
  rw [ite_eq_right (by simp only [hKp0, false_or]; rw [hF.recBsL]; exact hCapBad)] at hQinst
  have hCapEq : (5#64 + (4#64 + (35#64 + BitVec.ofNat 64 effSid.length + 2#64 + 6#64 + 2#64 +
      2#64 + (25#64 + (10#64 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt +
        BitVec.ofNat 64 alpnExt + BitVec.ofNat 64 ckExt)))) = BitVec.ofNat 64 recBs.length := by
    rw [hF.recBsL]; dsimp only [msgLen, bodyLen, extsLen]
    simp only [← BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); simp +arith only
  refine wpRoInd_tr_upd_ch hTrUpd (hTrMask.symm ▸ hTrPack.trStruct) (hTrMask.symm ▸ hTrPack.trWf)
    (by simp [hdrBs, encodeU16BE])
    (by rw [hF.msgBsL]; dsimp only [msgLen]; simp +arith only)
    (by rw [hF.msgBsL]; exact hMsgLt)
    (fun h herrF hmd => by
      have h2 := hTail'.2.1 h herrF hmd; rw [hF.recBsL] at h2
      let ⟨hd0, hmH⟩ := h2 hCapOk
      exact ⟨ch_disj_mM hout0L (by rw [hF.recBsL]; exact hBufFit) hOutBufMax hd0 hmFix hmMaskPin,
        hmH⟩)
    (by simp [Arg.val]) (by simp [Arg.val])
    (by
      simp only [Arg.val, hLPack.extsCalc, hLPack.bodyCalc, hLPack.msgCalc]
      exact congrArg (BitVec.ofNat 64) hF.msgBsL.symm)
    hmMaskUnpin
    (fun herr => by
      rw [ite_eq_left herr] at hQinst
      sym => fsteps; tactic => rw [← hrecSplit, hTrMask] at hmMaskUnpin; fperm hmMaskUnpin)
    (fun herrF hmdN hovf tr' mT hTr' hbuf' hmT => by
      rw [ite_eq_right (by simp [herrF]), ite_eq_left ⟨hmdN, hovf⟩] at hQinst
      sym => fsteps; tactic =>
        exact hQinst tr' mT (by rwa [hTrMask] at hTr')
          (hbuf'.trans (congrArg SSL_TRANSCRIPT.buffer hTrMask))
          (by rw [← hrecSplit] at hmT; fperm hmT))
    (fun herrF hnotOvf tr' trBuf' mT hTr' hbuf' hwf' htkNone htkSome hmT => by
      rw [ite_eq_right (by simp [herrF]), ite_eq_right hnotOvf] at hQinst
      rw [← hrecSplit] at hmT
      sym => fsteps; tactic =>
        exact hQinst tr' trBuf' _ (by rwa [hTrMask] at hTr')
          (hbuf'.trans (congrArg SSL_TRANSCRIPT.buffer hTrMask))
          hwf' htkNone htkSome (by rw [hCapEq] at *; framecalc))

set_option maxRecDepth 4096 in
/-- Canonical WP proof for `bssl_tls13_build_client_hello_rec` against
`bsslTls13BuildClientHelloRecSpec ro` (Audit `#122`). -/
public theorem bssl_tls13_build_client_hello_rec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hWriteU16 : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec)
    (hWriteU24 : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec)
    (hGenKp : Γ.Has "cw_gen_keypair" cwGenKeypairSpec)
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ a m Q X, bsslTls13BuildClientHelloRecSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_client_hello_rec_body a m Q X := by
  rintro ⟨hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hspec
  by_cases hguard : hsPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨ 32 < sidLen.toNat
  · rw [bsslTls13BuildClientHelloRecSpec, ite_eq_left hguard] at hspec
    unfold Func.wpRoInd bssl_tls13_build_client_hello_rec_body
    rcases hguard with rfl | rfl | rfl | hgt
    · sym => fsteps
    · sym => fsteps
    · sym => fsteps
    · have : 32#64 < sidLen := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
  · rw [bsslTls13BuildClientHelloRecSpec, ite_eq_right hguard] at hspec
    rcases hspec with ⟨hs, R0, hm0, hspec⟩
    simp only [not_or, Nat.not_lt] at hguard; rcases hguard with ⟨hnnHs, hnnOut, hnnOutLen, hSidLe⟩
    have hNotGt32 : ¬ (32#64 < sidLen) := by rw [BitVec.lt_def]; simp; omega
    by_cases hbadSid : hs.hrr_received = 0#8 ∧ sidLen ≠ 0#64 ∧ sessIdPtr = 0#64
    · rw [ite_eq_left hbadSid] at hspec
      rcases hbadSid with ⟨hHrr0, hSidNz, rfl⟩
      have hSidPos : 0#64 < sidLen := by
        rw [BitVec.lt_def]; have : sidLen.toNat ≠ 0 := fun h => hSidNz (BitVec.eq_of_toNat_eq h)
        simp only [BitVec.toNat_ofNat]; omega
      unfold Func.wpRoInd bssl_tls13_build_client_hello_rec_body; sym => fsteps
    · rw [ite_eq_right hbadSid] at hspec
      rcases hspec with ⟨bt, cid?, sidBs, trBuf, outBufCap, oldOutLen, R,
        hPtrValid, hOutBufMax, hSidHs, hSniL, hAlpnL, hCkL, hSidBsL, hTrStruct, hTrWf, hm,
        hSidRead, hCapFit, hStream, hQ⟩
      let args : ChCoreArgs ro Q :=
        ⟨hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, m, hs, bt, cid?, sidBs, trBuf,
          outBufCap, oldOutLen, R, hnnHs, hnnOut, hnnOutLen, hSidLe,
          fun h1 h2 h3 => hbadSid ⟨h1, h2, h3⟩, hPtrValid, hOutBufMax, hSidHs, hSniL, hAlpnL,
          hCkL, hSidBsL, ⟨hTrStruct, hTrWf⟩, hm, hSidRead, ⟨hCapFit, hStream, hQ⟩⟩
      by_cases hHrr0 : hs.hrr_received = 0#8
      · exact ch_rec_ch1_wp ro Γ Ψ hMemcpy hWriteU16 hWriteU24 hGenKp hTrUpd Q X args hHrr0
      · exact ch_rec_ch2_wp ro Γ Ψ hMemcpy hWriteU16 hWriteU24 hGenKp hTrUpd Q X args hHrr0

#assert_std3 bssl_tls13_build_client_hello_rec_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
