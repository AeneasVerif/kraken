/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Soundness Proofs & RFC 8448 §4 KATs for PSK / mTLS (`Proofs.Ref.PskMtls`)

Zero-axiom (`<= std3`, `#assert_std3`, `0` `sorry`, `0` `native_decide`, `0` `public section`)
mathematical verification of `Ref.PskMtls`:

1. **Wire Encode/Decode Roundtrips (RFC 8446 §4.2.9, §4.2.11, §4.3.2, §4.6.1)**:
   `encodeU32BE_decodeU32BE`, `decodeExtensions_encodeExtensions`,
   `PskKeyExchangeModes.encode_decode`, `PreSharedKeyServerHello.encode_decode`,
   `PreSharedKeyClientHello.encode_decode`, `RfcNewSessionTicket.encodeBody_decodeBody`,
   `RfcNewSessionTicket.encodeMessage_decodeMessage`,
   `RfcCertificateRequest.encodeBody_decodeBody`, and
   `RfcCertificateRequest.encodeMessage_decodeMessage`.
2. **Strict Last-Extension & PSK Mode Invariants (RFC 8446 §4.2.9, §4.2.11)**:
   `preSharedKeyIsLast_false_of_followed`, `validateClientHelloPskExts_nonlast_reject`,
   `validateClientHelloPskExts_missing_modes_reject`, `validateClientHelloPskExts_dup_reject`,
   and `validateClientHelloPskExts_valid_roundtrip`.
3. **Mutual TLS `CertificateVerify` Domain Separation (RFC 8446 §4.4.3)**:
   `clientCertVerifyContent_ne_serverCertVerifyContent`, `clientCertVerifyContent_eq_spec`,
   and `serverCertVerifyContent_eq_spec`.
4. **TLS 1.3 Key Schedule Bridges & Digest Length Invariants (`tls13HashKdf`)**:
   `encodeHkdfLabel_eq_cbsCbb`, `deriveResumptionMasterSecret_eq_deriveSecret`,
   `deriveSessionPsk_length`, `deriveEarlySecret_length`, `deriveBinderKey_length`,
   `computePskBinderFromHash_length`, and `computePskBinder_length`.
5. **Kernel-Verified (`by decide`, `#assert_std3`) RFC 8448 §3 / §4 PSK & Binder KATs**:
   `rfc8448_sec3_session_psk_kat`, `rfc8448_sec4_early_secret_kat`,
   `rfc8448_sec4_binder_key_kat`, `rfc8448_sec4_psk_binder_kat`,
   `rfc8448_sec4_resumption_master_kat`, and `rfc8448_sec3_nst_roundtrip_kat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec

/-! ## 0. Private Integer & List Helpers -/

private theorem decodeU16_encodeU16 (n : Nat) (hn : n < 65536) :
    (UInt8.ofNat ((n / 256) % 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n := by
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  omega

private theorem decodeU24_encodeU24 (n : Nat) (hn : n < 16777216) :
    (UInt8.ofNat ((n / 65536) % 256)).toNat * 65536 +
      (UInt8.ofNat ((n / 256) % 256)).toNat * 256 +
      (UInt8.ofNat (n % 256)).toNat = n := by
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  omega

private theorem uint16_ofNat_toNat_eq (v : UInt16) : UInt16.ofNat v.toNat = v := by
  cases v with
  | ofBitVec bv =>
    apply UInt16.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change bv.toNat % 2 ^ 16 = bv.toNat
    exact Nat.mod_eq_of_lt bv.isLt

private theorem uint32_ofNat_toNat_eq (v : UInt32) : UInt32.ofNat v.toNat = v := by
  cases v with
  | ofBitVec bv =>
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change bv.toNat % 2 ^ 32 = bv.toNat
    exact Nat.mod_eq_of_lt bv.isLt

private theorem encodeU32BE_length (v : UInt32) : (encodeU32BE v).length = 4 := rfl

private theorem list_take_drop_append {α : Type _} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs ∧ (xs ++ ys).drop xs.length = ys :=
  ⟨List.take_left, List.drop_left⟩

/-! ## 1. Wire Encode/Decode Roundtrip Theorems -/

/-- Exact 32-bit big-endian encode/decode roundtrip (RFC 8446 §3.3). -/
public theorem encodeU32BE_decodeU32BE (v : UInt32) :
    decodeU32BE (encodeU32BE v) = some v := by
  have hlt : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  dsimp only [encodeU32BE, decodeU32BE]
  have hsum :
      (UInt8.ofNat ((v.toNat / 16777216) % 256)).toNat * 16777216 +
        (UInt8.ofNat ((v.toNat / 65536) % 256)).toNat * 65536 +
        (UInt8.ofNat ((v.toNat / 256) % 256)).toNat * 256 +
        (UInt8.ofNat (v.toNat % 256)).toNat = v.toNat := by
    simp only [UInt8.toNat_ofNat', Nat.mod_mod]
    omega
  rw [hsum, uint32_ofNat_toNat_eq]

private theorem decodeExtensionsAux_encode (exts : List Extension) (fuel : Nat)
    (hfuel : exts.length ≤ fuel)
    (hbound : ∀ e ∈ exts, e.extension_data.length < 65536) :
    decodeExtensionsAux (encodeExtensions exts) fuel = some exts := by
  induction exts generalizing fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ _ => rfl
  | cons e rest ih =>
    rcases fuel with _ | f
    · simp at hfuel
    have hlt : e.extension_data.length < 65536 := hbound e (by simp)
    have hrest : ∀ e' ∈ rest, e'.extension_data.length < 65536 :=
      fun e' hm => hbound e' (by simp [hm])
    have henc : encodeExtensions (e :: rest) =
        encodeU16BE e.extension_type.toNat ++
          encodeU16BE e.extension_data.length ++
          e.extension_data ++ encodeExtensions rest := by
      simp [encodeExtensions, Extension.encode, vecU16, List.append_assoc]
    rw [henc]
    dsimp only [encodeU16BE, decodeExtensionsAux]
    simp only [List.cons_append, List.nil_append]
    rw [decodeU16_encodeU16 e.extension_type.toNat (UInt16.toNat_lt e.extension_type),
      uint16_ofNat_toNat_eq, decodeU16_encodeU16 e.extension_data.length hlt]
    have hle : e.extension_data.length ≤ (e.extension_data ++ encodeExtensions rest).length := by
      rw [List.length_append]; omega
    rw [ite_eq_left hle, List.drop_left, List.take_left,
      ih f (by simp at hfuel; omega) hrest]

private theorem encodeExtensions_length_ge (exts : List Extension) :
    exts.length ≤ (encodeExtensions exts).length := by
  induction exts with
  | nil => simp [encodeExtensions]
  | cons e rest ih =>
    simp only [encodeExtensions, List.flatMap_cons, List.length_append, Extension.encode,
      vecU16, encodeU16BE, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Exact encode/decode roundtrip for RFC 8446 §4.2 `Extension` lists. -/
public theorem decodeExtensions_encodeExtensions (exts : List Extension)
    (hbound : ∀ e ∈ exts, e.extension_data.length < 65536) :
    decodeExtensions (encodeExtensions exts) = some exts :=
  decodeExtensionsAux_encode exts (encodeExtensions exts).length
    (encodeExtensions_length_ge exts) hbound

/-- RFC 8446 §4.2.9 `PskKeyExchangeModes` exact encode/decode roundtrip. -/
public theorem PskKeyExchangeModes.encode_decode (m : PskKeyExchangeModes)
    (hne : 0 < m.ke_modes.length) (hlt : m.ke_modes.length < 256) :
    PskKeyExchangeModes.decode m.encode = some m := by
  dsimp only [PskKeyExchangeModes.encode, vecU8, PskKeyExchangeModes.decode]
  simp only [List.cons_append, List.nil_append, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hcond : (0 < m.ke_modes.length && (m.ke_modes.length == m.ke_modes.length)) = true := by
    simp [hne]
  rw [hcond]
  rfl

/-- RFC 8446 §4.2.11 `ServerHello` `PreSharedKeyServerHello` unconditional encode/decode roundtrip.
-/
public theorem PreSharedKeyServerHello.encode_decode (sh : PreSharedKeyServerHello) :
    PreSharedKeyServerHello.decode sh.encode = some sh := by
  dsimp only [PreSharedKeyServerHello.encode, encodeU16BE, PreSharedKeyServerHello.decode]
  rw [decodeU16_encodeU16 sh.selected_identity.toNat (UInt16.toNat_lt sh.selected_identity),
    uint16_ofNat_toNat_eq]

private theorem decodePskIdentitiesAux_encode (ids : List PskIdentity) (fuel : Nat)
    (hfuel : ids.length ≤ fuel)
    (hbound : ∀ id ∈ ids, 0 < id.identity.length ∧ id.identity.length < 65536) :
    decodePskIdentitiesAux (ids.flatMap PskIdentity.encode) fuel = some ids := by
  induction ids generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons id rest ih =>
    rcases fuel with _ | f
    · simp at hfuel
    have ⟨hpos, hlt⟩ := hbound id (by simp)
    have hrest : ∀ x ∈ rest, 0 < x.identity.length ∧ x.identity.length < 65536 :=
      fun x hm => hbound x (by simp [hm])
    have henc : (id :: rest).flatMap PskIdentity.encode =
        encodeU16BE id.identity.length ++
          (id.identity ++ (encodeU32BE id.obfuscated_ticket_age ++
            rest.flatMap PskIdentity.encode)) := by
      simp [PskIdentity.encode, vecU16, List.append_assoc]
    rw [henc]
    dsimp only [encodeU16BE, decodePskIdentitiesAux]
    simp only [List.cons_append, List.nil_append]
    rw [decodeU16_encodeU16 id.identity.length hlt]
    have hcond :
        (id.identity.length == 0 ||
          decide (id.identity.length + 4 >
            (id.identity ++ (encodeU32BE id.obfuscated_ticket_age ++
              rest.flatMap PskIdentity.encode)).length)) = false := by
      have hlen : (id.identity ++ (encodeU32BE id.obfuscated_ticket_age ++
          rest.flatMap PskIdentity.encode)).length =
          id.identity.length + 4 + (rest.flatMap PskIdentity.encode).length := by
        simp [encodeU32BE]; omega
      rw [hlen]
      have h1 : (id.identity.length == 0) = false := by
        cases h : (id.identity.length == 0) with
        | false => rfl
        | true => have := eq_of_beq h; omega
      rw [h1, Bool.false_or]
      exact decide_eq_false (by omega)
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.take_left, List.drop_left]
    have htk : (encodeU32BE id.obfuscated_ticket_age ++
        rest.flatMap PskIdentity.encode).take 4 = encodeU32BE id.obfuscated_ticket_age := by
      simpa [encodeU32BE_length] using
        List.take_left (l₁ := encodeU32BE id.obfuscated_ticket_age)
          (l₂ := rest.flatMap PskIdentity.encode)
    have hdr : (encodeU32BE id.obfuscated_ticket_age ++
        rest.flatMap PskIdentity.encode).drop 4 = rest.flatMap PskIdentity.encode := by
      simpa [encodeU32BE_length] using
        List.drop_left (l₁ := encodeU32BE id.obfuscated_ticket_age)
          (l₂ := rest.flatMap PskIdentity.encode)
    rw [htk, encodeU32BE_decodeU32BE, hdr, ih f (by simp at hfuel; omega) hrest]
    rfl

private theorem pskIdentities_encode_length_ge (ids : List PskIdentity) :
    ids.length ≤ (ids.flatMap PskIdentity.encode).length := by
  induction ids with
  | nil => simp
  | cons id rest ih =>
    simp only [List.flatMap_cons, List.length_append, PskIdentity.encode, vecU16, encodeU16BE,
      encodeU32BE, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem decodePskBindersAux_encode (bnds : List (List UInt8)) (fuel : Nat)
    (hfuel : bnds.length ≤ fuel)
    (hbound : ∀ b ∈ bnds, 32 ≤ b.length ∧ b.length < 256) :
    decodePskBindersAux (bnds.flatMap vecU8) fuel = some bnds := by
  induction bnds generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons b rest ih =>
    rcases fuel with _ | f
    · simp at hfuel
    have ⟨hge, hlt⟩ := hbound b (by simp)
    have hrest : ∀ x ∈ rest, 32 ≤ x.length ∧ x.length < 256 :=
      fun x hm => hbound x (by simp [hm])
    have henc : (b :: rest).flatMap vecU8 =
        UInt8.ofNat b.length :: (b ++ rest.flatMap vecU8) := by
      simp [vecU8]
    rw [henc]
    dsimp only [decodePskBindersAux]
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    have hcond : (decide (b.length < 32) || decide (b.length > (b ++ rest.flatMap vecU8).length)) =
        false := by
      rw [List.length_append]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.take_left, List.drop_left, ih f (by simp at hfuel; omega) hrest]
    rfl

private theorem pskBinders_encode_length_ge (bnds : List (List UInt8)) :
    bnds.length ≤ (bnds.flatMap vecU8).length := by
  induction bnds with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.length_append, vecU8, List.length_cons, List.length_nil]
      at ih ⊢
    omega

/-- RFC 8446 §4.2.11 `ClientHello` `PreSharedKeyClientHello` exact encode/decode roundtrip. -/
public theorem PreSharedKeyClientHello.encode_decode (psk : PreSharedKeyClientHello)
    (hne : 0 < psk.identities.length)
    (heqLen : psk.identities.length = psk.binders.length)
    (hids : ∀ id ∈ psk.identities, 0 < id.identity.length ∧ id.identity.length < 65536)
    (hbnds : ∀ b ∈ psk.binders, 32 ≤ b.length ∧ b.length < 256)
    (hidsTot : (psk.identities.flatMap PskIdentity.encode).length < 65536)
    (hbndsTot : (psk.binders.flatMap vecU8).length < 65536) :
    PreSharedKeyClientHello.decode psk.encode = some psk := by
  let idsBs := psk.identities.flatMap PskIdentity.encode
  let bndsBs := psk.binders.flatMap vecU8
  have hidsPos : 0 < idsBs.length :=
    Nat.lt_of_lt_of_le hne (pskIdentities_encode_length_ge psk.identities)
  have hbndsPos : 0 < bndsBs.length :=
    Nat.lt_of_lt_of_le (heqLen ▸ hne) (pskBinders_encode_length_ge psk.binders)
  dsimp only [PreSharedKeyClientHello.encode, vecU16, encodeU16BE, PreSharedKeyClientHello.decode]
  simp only [List.cons_append, List.nil_append]
  change (match encodeU16BE idsBs.length ++ idsBs ++ encodeU16BE bndsBs.length ++ bndsBs with
    | iHi :: iLo :: rest0 => _ | _ => none) = some psk
  dsimp only [encodeU16BE]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [decodeU16_encodeU16 idsBs.length hidsTot]
  have hcond1 :
      (idsBs.length == 0 ||
        decide (idsBs.length + 2 >
          (idsBs ++ (UInt8.ofNat ((bndsBs.length / 256) % 256) ::
            UInt8.ofNat (bndsBs.length % 256) :: bndsBs)).length)) = false := by
    have h1 : (idsBs.length == 0) = false := by
      cases h : (idsBs.length == 0) with
      | false => rfl
      | true => have := eq_of_beq h; omega
    rw [h1, Bool.false_or, List.length_append, List.length_cons, List.length_cons]
    exact decide_eq_false (by omega)
  rw [hcond1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.take_left, List.drop_left]
  dsimp only
  rw [decodeU16_encodeU16 bndsBs.length hbndsTot]
  have hcond2 : (bndsBs.length == 0 || (bndsBs.length != bndsBs.length)) = false := by
    have h1 : (bndsBs.length == 0) = false := by
      cases h : (bndsBs.length == 0) with
      | false => rfl
      | true => have := eq_of_beq h; omega
    simp [h1]
  rw [hcond2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [decodePskIdentitiesAux_encode psk.identities idsBs.length
        (pskIdentities_encode_length_ge psk.identities) hids,
      decodePskBindersAux_encode psk.binders bndsBs.length
        (pskBinders_encode_length_ge psk.binders) hbnds]
  have hcond3 : ((psk.identities.length == psk.binders.length) &&
      decide (psk.identities.length > 0)) = true := by
    rw [heqLen, beq_self_eq_true, Bool.true_and]
    exact decide_eq_true (by omega)
  dsimp only
  rw [hcond3]
  rfl

/-- RFC 8446 §4.6.1 `NewSessionTicket` body exact encode/decode roundtrip. -/
public theorem RfcNewSessionTicket.encodeBody_decodeBody (nst : RfcNewSessionTicket)
    (hnonce : nst.ticket_nonce.length < 256)
    (htktPos : 0 < nst.ticket.length) (htktLt : nst.ticket.length < 65536)
    (hextBound : ∀ e ∈ nst.extensions, e.extension_data.length < 65536)
    (hextTot : (encodeExtensions nst.extensions).length < 65536) :
    RfcNewSessionTicket.decodeBody nst.encodeBody = some nst := by
  let extBs := encodeExtensions nst.extensions
  have hbodyLen : nst.encodeBody.length =
      13 + nst.ticket_nonce.length + nst.ticket.length + extBs.length := by
    simp [RfcNewSessionTicket.encodeBody, encodeU32BE, vecU8, vecU16, encodeU16BE, extBs]; omega
  dsimp only [RfcNewSessionTicket.decodeBody]
  rw [ite_eq_right (by omega : ¬ nst.encodeBody.length < 13)]
  have htk1 : nst.encodeBody.take 4 = encodeU32BE nst.ticket_lifetime := by
    dsimp only [RfcNewSessionTicket.encodeBody]
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    simpa [encodeU32BE_length] using List.take_left (l₁ := encodeU32BE nst.ticket_lifetime)
  have hdr1 : nst.encodeBody.drop 4 =
      encodeU32BE nst.ticket_age_add ++ vecU8 nst.ticket_nonce ++ vecU16 nst.ticket ++
        vecU16 extBs := by
    dsimp only [RfcNewSessionTicket.encodeBody]
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    have := List.drop_left (l₁ := encodeU32BE nst.ticket_lifetime)
      (l₂ := encodeU32BE nst.ticket_age_add ++
        (vecU8 nst.ticket_nonce ++ (vecU16 nst.ticket ++ vecU16 extBs)))
    simpa [encodeU32BE_length, List.append_assoc] using this
  have htk2 : (nst.encodeBody.drop 4).take 4 = encodeU32BE nst.ticket_age_add := by
    rw [hdr1, List.append_assoc, List.append_assoc]
    simpa [encodeU32BE_length] using List.take_left (l₁ := encodeU32BE nst.ticket_age_add)
  have hdr8 : nst.encodeBody.drop 8 =
      vecU8 nst.ticket_nonce ++ vecU16 nst.ticket ++ vecU16 extBs := by
    rw [show (8 : Nat) = 4 + 4 from rfl, ← List.drop_drop, hdr1, List.append_assoc,
      List.append_assoc]
    have := List.drop_left (l₁ := encodeU32BE nst.ticket_age_add)
      (l₂ := vecU8 nst.ticket_nonce ++ (vecU16 nst.ticket ++ vecU16 extBs))
    simpa [encodeU32BE_length, List.append_assoc] using this
  rw [htk1, htk2, encodeU32BE_decodeU32BE, encodeU32BE_decodeU32BE, hdr8]
  dsimp only [vecU8, vecU16, encodeU16BE]
  simp only [List.cons_append, List.nil_append, List.append_assoc,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt hnonce]
  rw [ite_eq_right (by simp), List.take_left, List.drop_left]
  dsimp only
  rw [decodeU16_encodeU16 nst.ticket.length htktLt]
  have htc : (nst.ticket.length == 0 ||
      decide (nst.ticket.length + 2 >
        (nst.ticket ++ (UInt8.ofNat ((extBs.length / 256) % 256) ::
          UInt8.ofNat (extBs.length % 256) :: extBs)).length)) = false := by
    have h1 : (nst.ticket.length == 0) = false := by
      cases h : (nst.ticket.length == 0) with
      | false => rfl
      | true => have := eq_of_beq h; omega
    rw [h1, Bool.false_or, List.length_append, List.length_cons, List.length_cons]
    exact decide_eq_false (by omega)
  rw [htc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.take_left, List.drop_left]
  dsimp only
  rw [decodeU16_encodeU16 extBs.length hextTot]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decodeExtensions_encodeExtensions nst.extensions hextBound]
  rfl

/-- RFC 8446 §4.6.1 complete framed `NewSessionTicket` handshake message roundtrip. -/
public theorem RfcNewSessionTicket.encodeMessage_decodeMessage (nst : RfcNewSessionTicket)
    (hnonce : nst.ticket_nonce.length < 256)
    (htktPos : 0 < nst.ticket.length) (htktLt : nst.ticket.length < 65536)
    (hextBound : ∀ e ∈ nst.extensions, e.extension_data.length < 65536)
    (hextTot : (encodeExtensions nst.extensions).length < 65536)
    (hbodyLt : nst.encodeBody.length < 16777216) :
    RfcNewSessionTicket.decodeMessage nst.encodeMessage = some nst := by
  dsimp only [RfcNewSessionTicket.encodeMessage, RfcNewSessionTicket.toHandshakeMessage,
    HandshakeMessage.encode, encodeU24BE, RfcNewSessionTicket.decodeMessage,
    HandshakeMessage.decode]
  simp only [List.cons_append, List.nil_append, HandshakeType.toUInt8, tls3MtNewSessionTicket,
    HandshakeType.ofUInt8?]
  rw [decodeU24_encodeU24 nst.encodeBody.length hbodyLt]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact RfcNewSessionTicket.encodeBody_decodeBody nst hnonce htktPos htktLt hextBound hextTot

/-- RFC 8446 §4.3.2 `CertificateRequest` body exact encode/decode roundtrip. -/
public theorem RfcCertificateRequest.encodeBody_decodeBody (cr : RfcCertificateRequest)
    (hctx : cr.certificate_request_context.length < 256)
    (hextBound : ∀ e ∈ cr.extensions, e.extension_data.length < 65536)
    (hextTot : (encodeExtensions cr.extensions).length < 65536) :
    RfcCertificateRequest.decodeBody cr.encodeBody = some cr := by
  dsimp only [RfcCertificateRequest.encodeBody, vecU8, vecU16, encodeU16BE,
    RfcCertificateRequest.decodeBody]
  simp only [List.cons_append, List.nil_append,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt hctx]
  rw [ite_eq_right (by simp), List.take_left, List.drop_left]
  dsimp only
  rw [decodeU16_encodeU16 (encodeExtensions cr.extensions).length hextTot]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decodeExtensions_encodeExtensions cr.extensions hextBound]
  rfl

/-- RFC 8446 §4.3.2 complete framed `CertificateRequest` handshake message roundtrip. -/
public theorem RfcCertificateRequest.encodeMessage_decodeMessage (cr : RfcCertificateRequest)
    (hctx : cr.certificate_request_context.length < 256)
    (hextBound : ∀ e ∈ cr.extensions, e.extension_data.length < 65536)
    (hextTot : (encodeExtensions cr.extensions).length < 65536)
    (hbodyLt : cr.encodeBody.length < 16777216) :
    RfcCertificateRequest.decodeMessage cr.encodeMessage = some cr := by
  dsimp only [RfcCertificateRequest.encodeMessage, RfcCertificateRequest.toHandshakeMessage,
    HandshakeMessage.encode, encodeU24BE, RfcCertificateRequest.decodeMessage,
    HandshakeMessage.decode]
  simp only [List.cons_append, List.nil_append, HandshakeType.toUInt8, tls3MtCertificateRequest,
    HandshakeType.ofUInt8?]
  rw [decodeU24_encodeU24 cr.encodeBody.length hbodyLt]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact RfcCertificateRequest.encodeBody_decodeBody cr hctx hextBound hextTot

/-! ## 2. Strict Last-Extension & PSK Mode Invariants (RFC 8446 §4.2.9 & §4.2.11) -/

/-- RFC 8446 §4.2.11 strict last-extension invariant: if `pre_shared_key` (`0x0029`) is followed by
at least one trailing extension, `preSharedKeyIsLast` returns `false`. -/
public theorem preSharedKeyIsLast_false_of_followed (pre : List Extension)
    (pskExt trailing : Extension) (rest : List Extension)
    (hpsk : pskExt.extension_type = extTypePreSharedKey) :
    preSharedKeyIsLast (pre ++ pskExt :: trailing :: rest) = false := by
  induction pre with
  | nil =>
    simp [preSharedKeyIsLast, hpsk]
  | cons e pre' ih =>
    cases h : pre' ++ pskExt :: trailing :: rest with
    | nil =>
      have : (pre' ++ pskExt :: trailing :: rest).length = 0 := by simp [h]
      simp at this
    | cons x xs =>
      rw [List.cons_append, h]
      dsimp only [preSharedKeyIsLast]
      rw [← h, ih, Bool.and_false]

/-- Any `ClientHello` extension list containing `pre_shared_key` before another extension is
unconditionally rejected with `AlertDescription.illegal_parameter` (`47`). -/
public theorem validateClientHelloPskExts_nonlast_reject (pre : List Extension)
    (pskExt trailing : Extension) (rest : List Extension)
    (hpsk : pskExt.extension_type = extTypePreSharedKey) :
    validateClientHelloPskExts (pre ++ pskExt :: trailing :: rest) = .err .illegal_parameter := by
  dsimp only [validateClientHelloPskExts]
  by_cases hnodup : extTypesNodup (pre ++ pskExt :: trailing :: rest) = true
  · rw [hnodup, preSharedKeyIsLast_false_of_followed pre pskExt trailing rest hpsk]
    rfl
  · have hf : extTypesNodup (pre ++ pskExt :: trailing :: rest) = false :=
      Bool.eq_false_iff.mpr hnodup
    rw [hf]
    rfl

/-- Duplicate extensions are always rejected with `AlertDescription.illegal_parameter` (`47`). -/
public theorem validateClientHelloPskExts_dup_reject (exts : List Extension)
    (hdup : extTypesNodup exts = false) :
    validateClientHelloPskExts exts = .err .illegal_parameter := by
  simp [validateClientHelloPskExts, hdup]

/-- Offering `pre_shared_key` last without `psk_key_exchange_modes` (`0x002d`) is rejected with
`AlertDescription.missing_extension` (`109`, matching BoringSSL `tls13_server.cc:508-513`). -/
public theorem validateClientHelloPskExts_missing_modes_reject (pskExt : Extension)
    (hpsk : pskExt.extension_type = extTypePreSharedKey) :
    validateClientHelloPskExts [pskExt] = .err .missing_extension := by
  have hne : (extTypePreSharedKey == extTypePskKeyExchangeModes) = false := by decide
  simp [validateClientHelloPskExts, extTypesNodup, preSharedKeyIsLast, List.find?, hpsk, hne]

/-- Canonical valid `[psk_key_exchange_modes(psk_dhe_ke), pre_shared_key(psk)]` passes validation
and recovers both extensions verbatim. -/
public theorem validateClientHelloPskExts_valid_roundtrip (psk : PreSharedKeyClientHello)
    (hne : 0 < psk.identities.length)
    (heqLen : psk.identities.length = psk.binders.length)
    (hids : ∀ id ∈ psk.identities, 0 < id.identity.length ∧ id.identity.length < 65536)
    (hbnds : ∀ b ∈ psk.binders, 32 ≤ b.length ∧ b.length < 256)
    (hidsTot : (psk.identities.flatMap PskIdentity.encode).length < 65536)
    (hbndsTot : (psk.binders.flatMap vecU8).length < 65536) :
    validateClientHelloPskExts [extPskKeyExchangeModes [pskModeDheKe], extPreSharedKeyClient psk] =
      .ok (some { ke_modes := [pskModeDheKe] }) (some psk) := by
  have hdec := PreSharedKeyClientHello.encode_decode psk hne heqLen hids hbnds hidsTot hbndsTot
  have hmodes : PskKeyExchangeModes.decode
      (extPskKeyExchangeModes [pskModeDheKe]).extension_data =
      some { ke_modes := [pskModeDheKe] } := by
    decide
  have hneq1 : (extTypePreSharedKey == extTypePskKeyExchangeModes) = false := by decide
  have hneq2 : (extTypePskKeyExchangeModes == extTypePreSharedKey) = false := by decide
  dsimp only [validateClientHelloPskExts]
  have hnodup : extTypesNodup [extPskKeyExchangeModes [pskModeDheKe], extPreSharedKeyClient psk] =
      true := by
    simp [extTypesNodup, extPskKeyExchangeModes, extPreSharedKeyClient, hneq1]
  have hlast : preSharedKeyIsLast [extPskKeyExchangeModes [pskModeDheKe],
      extPreSharedKeyClient psk] = true := by
    simp only [preSharedKeyIsLast, extPskKeyExchangeModes, bne, hneq2, Bool.not_false,
      Bool.and_self]
  rw [hnodup, hlast]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.find?,
    extPskKeyExchangeModes, extPreSharedKeyClient, beq_self_eq_true, hneq2]
  rw [show PskKeyExchangeModes.decode (PskKeyExchangeModes.encode { ke_modes := [pskModeDheKe] }) =
      some { ke_modes := [pskModeDheKe] } from hmodes, hdec]

/-! ## 3. Mutual TLS `CertificateVerify` Domain Separation (RFC 8446 §4.4.3) -/

/-- Unconditional domain separation between client and server `CertificateVerify` signing inputs:
for EVERY pair of transcript hashes `h₁, h₂`, `clientCertVerifyContent h₁ ≠
serverCertVerifyContent h₂` (byte `73` is `'c' = 0x63` vs `'s' = 0x73`). -/
public theorem clientCertVerifyContent_ne_serverCertVerifyContent (h₁ h₂ : List UInt8) :
    clientCertVerifyContent h₁ ≠ serverCertVerifyContent h₂ := by
  intro heq
  have h73 := congrArg (fun bs => bs[73]?) heq
  have hcli : (clientCertVerifyContent h₁)[73]? = some (0x63 : UInt8) := by
    dsimp only [clientCertVerifyContent]
    rw [List.getElem?_append_left (by decide)]
    decide
  have hsrv : (serverCertVerifyContent h₂)[73]? = some (0x73 : UInt8) := by
    dsimp only [serverCertVerifyContent]
    rw [List.getElem?_append_left (by decide)]
    decide
  rw [hcli, hsrv] at h73
  exact absurd h73 (by decide)

/-- Byte-for-byte agreement between `clientCertVerifyContent` and
`Spec.certVerifySigInput false`. -/
public theorem clientCertVerifyContent_eq_spec (h : List UInt8) :
    clientCertVerifyContent h = Spec.certVerifySigInput false h := by
  dsimp only [clientCertVerifyContent, Spec.certVerifySigInput]
  have hstr : asciiBytes "TLS 1.3, client CertificateVerify" =
      CbsCbb.asciiBytes "TLS 1.3, client CertificateVerify" := by
    decide
  simp only [Bool.false_eq_true, ↓reduceIte, hstr]

/-- Byte-for-byte agreement between `serverCertVerifyContent` and `Spec.certVerifySigInput true`. -/
public theorem serverCertVerifyContent_eq_spec (h : List UInt8) :
    serverCertVerifyContent h = Spec.certVerifySigInput true h := by
  dsimp only [serverCertVerifyContent, Spec.certVerifySigInput]
  have hstr : asciiBytes "TLS 1.3, server CertificateVerify" =
      CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify" := by
    decide
  simp only [↓reduceIte, hstr]

/-! ## 4. TLS 1.3 KDF Instantiation & Key-Schedule Length Invariants -/

/-- Instantiate `Ref.PskMtls.PskKdfSuite` with verified `Crypto.Tls13.Tls13Hash` (SHA-256/384). -/
public def tls13HashKdf (h : Tls13Hash) : PskKdfSuite where
  digestLen := h.digestLen
  hash := h.hash
  hmac := h.hmac
  hkdfExtract := h.hkdfExtract
  hkdfExpand := h.hkdfExpand

/-- Exact equivalence between `Ref.PskMtls.encodeHkdfLabel` and `CbsCbb.encodeHkdfLabel`. -/
public theorem encodeHkdfLabel_eq_cbsCbb (outLen : Nat) (label ctx : List UInt8) :
    encodeHkdfLabel outLen label ctx = CbsCbb.encodeHkdfLabel outLen label ctx := by
  dsimp only [encodeHkdfLabel, CbsCbb.encodeHkdfLabel, vecU8, encodeU16BE, CbsCbb.encodeU16BE]
  have hpfx : asciiBytes "tls13 " = CbsCbb.asciiBytes "tls13 " := by decide
  have hlen : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
  rw [hpfx]
  simp only [List.length_append, hlen, List.append_assoc]

/-- Exact equivalence between `deriveResumptionMasterSecret` and `Crypto.Tls13.deriveSecret`. -/
public theorem deriveResumptionMasterSecret_eq_deriveSecret (h : Tls13Hash)
    (masterSecret chCfHash : List UInt8) :
    deriveResumptionMasterSecret (tls13HashKdf h) masterSecret chCfHash =
      Tls13.deriveSecret h masterSecret Tls13.labelResMaster chCfHash := by
  have hlbl : Ref.PskMtls.labelResMaster = Tls13.labelResMaster := by decide
  dsimp only [deriveResumptionMasterSecret, pskDeriveSecret, pskHkdfExpandLabel,
    tls13HashKdf, Tls13.deriveSecret, Tls13.hkdfExpandLabel]
  rw [encodeHkdfLabel_eq_cbsCbb, hlbl]

/-- Exact length invariant of `deriveSessionPsk`. -/
public theorem deriveSessionPsk_length (h : Tls13Hash) (resMaster nonce : List UInt8) :
    (deriveSessionPsk (tls13HashKdf h) resMaster nonce).length = h.digestLen :=
  h.hkdfExpand_length _ _ _ (by cases h <;> decide)

/-- Exact length invariant of `deriveEarlySecret`. -/
public theorem deriveEarlySecret_length (h : Tls13Hash) (psk : List UInt8) :
    (deriveEarlySecret (tls13HashKdf h) psk).length = h.digestLen :=
  h.hkdfExtract_length _ _

/-- Exact length invariant of `deriveBinderKey`. -/
public theorem deriveBinderKey_length (h : Tls13Hash) (psk : List UInt8) :
    (deriveBinderKey (tls13HashKdf h) psk).length = h.digestLen :=
  h.hkdfExpand_length _ _ _ (by cases h <;> decide)

/-- Exact length invariant of `computePskBinderFromHash`. -/
public theorem computePskBinderFromHash_length (h : Tls13Hash) (psk truncHash : List UInt8) :
    (computePskBinderFromHash (tls13HashKdf h) psk truncHash).length = h.digestLen :=
  h.hmac_length _ _

/-- Exact length invariant of `computePskBinder`. -/
public theorem computePskBinder_length (h : Tls13Hash)
    (priorTranscript psk truncatedCh : List UInt8) :
    (computePskBinder (tls13HashKdf h) priorTranscript psk truncatedCh).length = h.digestLen :=
  h.hmac_length _ _

/-! ## 5. Kernel-Verified (`by decide`, `#assert_std3`) RFC 8448 §3 / §4 PSK & Binder KATs -/

/-- RFC 8448 §3 `resumption_master_secret` (32 B). -/
public def rfc8448Sec3ResMaster : List UInt8 :=
  HmacHkdf.hexToBytes "7df235f2031d2a051287d02b0241b0bfdaf86cc856231f2d5aba46c434ec196c"

/-- RFC 8448 §3 / §4 derived resumption PSK (`nonce = 0x0000`, 32 B). -/
public def rfc8448Sec3Psk : List UInt8 :=
  HmacHkdf.hexToBytes "4ecd0eb6ec3b4d87f5d6028f922ca4c5851a277fd41311c9e62d2c9492e1c4f3"

/-- RFC 8448 §4 `early_secret = HKDF-Extract(0^32, PSK)` (32 B). -/
public def rfc8448Sec4EarlySecret : List UInt8 :=
  HmacHkdf.hexToBytes "9b2188e9b2fc6d64d71dc329900e20bb41915000f678aa839cbb797cb7d8332c"

/-- RFC 8448 §4 `binder_key = Derive-Secret(early_secret, "res binder", "")` (32 B). -/
public def rfc8448Sec4BinderKey : List UInt8 :=
  HmacHkdf.hexToBytes "69fe131a3bbad5d63c64eebcc30e395b9d8107726a13d074e389dbc8a4e47256"

/-- RFC 8448 §4 `SHA-256(Truncated(ClientHello))` (32 B). -/
public def rfc8448Sec4TruncChHash : List UInt8 :=
  HmacHkdf.hexToBytes "63224b2e4573f2d3454ca84b9d009a04f6be9e05711a8396473aefa01e924a14"

/-- RFC 8448 §4 expected PSK `binder` (32 B). -/
public def rfc8448Sec4Binder : List UInt8 :=
  HmacHkdf.hexToBytes "3add4fb2d8fdf822a0ca3cf7678ef5e88dae990141c5924d57bb6fa31b9e5f9d"

/-- RFC 8448 §4 resumed `master_secret` (32 B). -/
public def rfc8448Sec4MasterSecret : List UInt8 :=
  HmacHkdf.hexToBytes "e2d32d4ed66dd37897a0e80c84107503ce58bf8aad4cb55a5002d77ecb890ece"

/-- RFC 8448 §4 resumed transcript hash `Hash(CH..CF)` (32 B). -/
public def rfc8448Sec4ChCfHash : List UInt8 :=
  HmacHkdf.hexToBytes "c3c122e0bd907a4a3ff6112d8fd53dbf89c773d9552e8b6b9d56d361b3a97bf6"

/-- RFC 8448 §4 resumed `resumption_master_secret` (32 B). -/
public def rfc8448Sec4ResMaster : List UInt8 :=
  HmacHkdf.hexToBytes "5e95bdf1f89005ea2e9aa0ba85e728e3c19c5fe0c699e3f5bee59faebd0b5406"

/-- Kernel-verified RFC 8448 §3 `NewSessionTicket` resumption PSK KAT (`by t_kernel_rfl`). -/
public theorem rfc8448_sec3_session_psk_kat :
    deriveSessionPsk (tls13HashKdf .sha256) rfc8448Sec3ResMaster [0x00, 0x00] =
      rfc8448Sec3Psk := by
  t_kernel_rfl

/-- Kernel-verified RFC 8448 §4 `early_secret` KAT (`by t_kernel_rfl`). -/
public theorem rfc8448_sec4_early_secret_kat :
    deriveEarlySecret (tls13HashKdf .sha256) rfc8448Sec3Psk = rfc8448Sec4EarlySecret := by
  t_kernel_rfl

/-- Kernel-verified RFC 8448 §4 `binder_key` KAT (`by t_kernel_rfl`). -/
public theorem rfc8448_sec4_binder_key_kat :
    deriveBinderKey (tls13HashKdf .sha256) rfc8448Sec3Psk = rfc8448Sec4BinderKey := by
  t_kernel_rfl

/-- Kernel-verified RFC 8448 §4 PSK binder MAC KAT (`by t_kernel_rfl`). -/
public theorem rfc8448_sec4_psk_binder_kat :
    computePskBinderFromHash (tls13HashKdf .sha256) rfc8448Sec3Psk rfc8448Sec4TruncChHash =
      rfc8448Sec4Binder := by
  t_kernel_rfl

/-- Kernel-verified RFC 8448 §4 resumed `resumption_master_secret` KAT (`by t_kernel_rfl`). -/
public theorem rfc8448_sec4_resumption_master_kat :
    deriveResumptionMasterSecret (tls13HashKdf .sha256)
        rfc8448Sec4MasterSecret rfc8448Sec4ChCfHash =
      rfc8448Sec4ResMaster := by
  t_kernel_rfl

/-- Kernel-verified RFC 8448 §3 `NewSessionTicket` wire decode + extension validation + PSK
derivation KAT (`by decide` + `t_kernel_rfl`). -/
public theorem rfc8448_sec3_nst_roundtrip_kat :
    let nst : RfcNewSessionTicket :=
      { ticket_lifetime := 30
        ticket_age_add := 0xfad6aac5
        ticket_nonce := [0x00, 0x00]
        ticket := [0x2c, 0x03, 0x5d, 0x82]
        extensions := [{ extension_type := extTypeEarlyData,
                         extension_data := encodeU32BE 1024 }] }
    RfcNewSessionTicket.decodeMessage nst.encodeMessage = some nst ∧
    validateNstExtensions nst.extensions = none ∧
    deriveSessionPsk (tls13HashKdf .sha256) rfc8448Sec3ResMaster nst.ticket_nonce =
      rfc8448Sec3Psk :=
  ⟨by decide, by decide, rfc8448_sec3_session_psk_kat⟩

/-! ## 6. `#assert_std3` Axiom Audits (Every `public theorem`) -/

#assert_std3 encodeU32BE_decodeU32BE
#assert_std3 decodeExtensions_encodeExtensions
#assert_std3 PskKeyExchangeModes.encode_decode
#assert_std3 PreSharedKeyServerHello.encode_decode
#assert_std3 PreSharedKeyClientHello.encode_decode
#assert_std3 RfcNewSessionTicket.encodeBody_decodeBody
#assert_std3 RfcNewSessionTicket.encodeMessage_decodeMessage
#assert_std3 RfcCertificateRequest.encodeBody_decodeBody
#assert_std3 RfcCertificateRequest.encodeMessage_decodeMessage
#assert_std3 preSharedKeyIsLast_false_of_followed
#assert_std3 validateClientHelloPskExts_nonlast_reject
#assert_std3 validateClientHelloPskExts_dup_reject
#assert_std3 validateClientHelloPskExts_missing_modes_reject
#assert_std3 validateClientHelloPskExts_valid_roundtrip
#assert_std3 clientCertVerifyContent_ne_serverCertVerifyContent
#assert_std3 clientCertVerifyContent_eq_spec
#assert_std3 serverCertVerifyContent_eq_spec
#assert_std3 encodeHkdfLabel_eq_cbsCbb
#assert_std3 deriveResumptionMasterSecret_eq_deriveSecret
#assert_std3 deriveSessionPsk_length
#assert_std3 deriveEarlySecret_length
#assert_std3 deriveBinderKey_length
#assert_std3 computePskBinderFromHash_length
#assert_std3 computePskBinder_length
#assert_std3 rfc8448_sec3_session_psk_kat
#assert_std3 rfc8448_sec4_early_secret_kat
#assert_std3 rfc8448_sec4_binder_key_kat
#assert_std3 rfc8448_sec4_psk_binder_kat
#assert_std3 rfc8448_sec4_resumption_master_kat
#assert_std3 rfc8448_sec3_nst_roundtrip_kat

end LeanQbe.T.Examples.BoringSsl.Proofs.Ref.PskMtls
