/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.KeySchedule
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.Tls13.Spec
meta import LeanQbe.T.Examples.BoringSsl.Ref.Base
meta import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
meta import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13

/-!
# Pure Soundness Proofs & KATs for `Spec.Ref.Tls13` (`Proofs.Ref.Tls13`)

Extracted zero-axiom (`<= std3`, `0` sorry, `0` `public section`) state-machine safety theorems
(`ssl_dead_absorbing`, `ssl_fail_closed_zeroizes`, `srv_dead_absorbing`,
`srv_fail_closed_zeroizes`, `post_hs_*`, HRR cipher-lock / double-HRR rejection,
`certVerifySigInput_length`, and `kat_downgrade_sentinel_rejected`) plus `#guard` wire checks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

public theorem certVerifySigInput_length (isServer : Bool) (h : Tls13Hash) (th : List UInt8)
    (hth : th.length = h.digestLen) :
    (certVerifySigInput isServer th).length = 98 + h.digestLen := by
  cases isServer <;> simp [certVerifySigInput, CbsCbb.asciiBytes, hth] <;>
    exact by
      have : ("TLS 1.3, server CertificateVerify".toUTF8.data.toList).length = 33 := by decide
      have : ("TLS 1.3, client CertificateVerify".toUTF8.data.toList).length = 33 := by decide
      omega

/-- `DEAD` state absorbing theorem (`ssl_dead_absorbing`). -/
public theorem ssl_dead_absorbing (st : HandshakeSpecState) (ev : ClientHsEvent)
    (hdead : st.hsState = .hsDead) :
    tls13ClientStep st ev = st := by
  simp [tls13ClientStep, hdead]

/-- Fail-closed zeroization theorem (`ssl_fail_closed_zeroizes`). -/
public theorem ssl_fail_closed_zeroizes (st : HandshakeSpecState) (alert : UInt8)
    (ks : Tls13KsState) (hks : (failClosed st alert).ks = some ks) :
    (failClosed st alert).hsState = .hsDead ∧
    (failClosed st alert).wait = .hsError ∧
    ksAllZero ks := by
  dsimp only [failClosed] at hks ⊢
  cases h : st.ks with
  | none => simp [h] at hks
  | some k0 =>
    simp [h] at hks
    subst hks
    exact ⟨rfl, rfl, zeroizeKs_allZero k0⟩

/-- `srvDead` absorbing theorem for the TLS 1.3 server state machine. -/
public theorem srv_dead_absorbing (st : ServerHandshakeSpecState) (ev : ServerHsEvent)
    (hdead : st.srvState = .srvDead) :
    tls13ServerStep st ev = st := by
  simp [tls13ServerStep, hdead]

/-- Fail-closed secret zeroization theorem for `tls13_server.cc`. -/
public theorem srv_fail_closed_zeroizes (st : ServerHandshakeSpecState) (alert : UInt8)
    (ks : Tls13KsState) (hks : (srvFailClosed st alert).ks = some ks) :
    (srvFailClosed st alert).srvState = .srvDead ∧
    (srvFailClosed st alert).wait = .hsError ∧
    ksAllZero ks := by
  dsimp only [srvFailClosed] at hks ⊢
  cases h : st.ks with
  | none => simp [h] at hks
  | some k0 =>
    simp [h] at hks
    subst hks
    exact ⟨rfl, rfl, zeroizeKs_allZero k0⟩

/-- RFC 8446 §4.1.3 downgrade sentinel rejection check (`by decide`). -/
public theorem kat_downgrade_sentinel_rejected :
    let rand12 := List.replicate 24 (0x11 : UInt8) ++ kTls12DowngradeRandom
    let rand11 := List.replicate 24 (0x22 : UInt8) ++ kTls11DowngradeRandom
    let randOk := List.replicate 32 (0x33 : UInt8)
    hasTls13DowngradeSentinel rand12 = true ∧
    hasTls13DowngradeSentinel rand11 = true ∧
    hasTls13DowngradeSentinel randOk = false := by
  decide

public theorem post_hs_dead_absorbing (st : HandshakeSpecState) (ev : PostHandshakeEvent)
    (hdead : st.hsState = .hsDead) :
    tls13PostHandshakeStep st ev = st := by
  simp [tls13PostHandshakeStep, hdead]

public theorem post_hs_app_data_resets_ku (st : HandshakeSpecState) (pt : List UInt8)
    (hdone : st.hsState = .done) :
    (tls13PostHandshakeStep st (.appRecvData pt)).keyUpdateCount = 0 := by
  simp [tls13PostHandshakeStep, hdone]

public theorem post_hs_ku_overflow_fail_closed (st : HandshakeSpecState) (ks : Tls13KsState)
    (hdone : st.hsState = .done) (hks : st.ks = some ks)
    (hmax : st.keyUpdateCount ≥ tls13MaxKeyUpdates) :
    (tls13PostHandshakeStep st (.recvKeyUpdate 0)).hsState = .hsDead ∧
    (tls13PostHandshakeStep st (.recvKeyUpdate 0)).lastAlert = sslAdUnexpectedMessage := by
  simp [tls13PostHandshakeStep, hdone, hks, ksRotateTrafficKey, hmax, failClosed]

public theorem post_hs_ku_bad_req_illegal_param (st : HandshakeSpecState) (req : UInt8)
    (hdone : st.hsState = .done) (hbad : req > 1) :
    (tls13PostHandshakeStep st (.sendKeyUpdate req)).hsState = .hsDead ∧
    (tls13PostHandshakeStep st (.sendKeyUpdate req)).lastAlert = sslAdIllegalParameter := by
  simp [tls13PostHandshakeStep, hdone, hbad, failClosed]

public theorem tls13ClientStep_second_hrr_rejected (st : HandshakeSpecState)
    (raw shared : List UInt8) (sh : ParsedServerHello)
    (hst : st.hsState = .sendSecondClientHello) (hhrr : sh.isHrr = true) :
    tls13ClientStep st (.serverHello raw sh shared) = failClosed st sslAdUnexpectedMessage := by
  simp [tls13ClientStep, hst, hhrr]

public theorem tls13ClientStep_hrr_cipher_lock (st : HandshakeSpecState) (raw shared : List UInt8)
    (sh : ParsedServerHello) (c0 c : Tls13Cipher)
    (hst : st.hsState = .sendSecondClientHello) (hhrr : sh.isHrr = false)
    (hc0 : st.cipher? = some c0) (hc : cipherFromId? sh.cipherId = some c) (hne : c0 ≠ c) :
    tls13ClientStep st (.serverHello raw sh shared) = failClosed st sslAdIllegalParameter := by
  simp [tls13ClientStep, hst, hhrr, hc0, hc, hne]

public theorem tls13ServerStep_hrr_cipher_lock (st : ServerHandshakeSpecState)
    (ch2Raw sid shared shRaw : List UInt8) (cid : UInt16) (c0 c : Tls13Cipher)
    (hst : st.srvState = .srvReadClientHelloAfterHrr) (hc0 : st.cipher? = some c0)
    (hc : cipherFromId? cid = some c) (hne : c0 ≠ c) :
    tls13ServerStep st (.clientHello ch2Raw sid cid true shared shRaw) =
      srvFailClosed st sslAdIllegalParameter := by
  simp [tls13ServerStep, hst, hc0, hc, hne]

public theorem tls13ServerStep_hrr_no_ks_rejected (st : ServerHandshakeSpecState)
    (ch2Raw sid shared shRaw : List UInt8) (cid : UInt16)
    (hst : st.srvState = .srvReadClientHelloAfterHrr) :
    tls13ServerStep st (.clientHello ch2Raw sid cid false shared shRaw) =
      srvFailClosed st sslAdIllegalParameter := by
  simp [tls13ServerStep, hst]

-- RFC 8446 §4.4.3 single-NUL `CertificateVerify` input length & separator check (`130B` / `146B`).
#guard
  let th256 := List.replicate 32 (0x11 : UInt8)
  let th384 := List.replicate 48 (0x22 : UInt8)
  let cv256 := certVerifySigInput true th256
  let cv384 := certVerifySigInput true th384
  cv256.length == 130 && cv384.length == 146 && cv256[97]? == some 0x00 &&
    cv256[96]? == some 0x79 && cv256[98]? == some 0x11

-- HRR `message_hash` transcript replacement (`0xFE || 00 00 20 || SHA-256(CH1)`) KAT (`#guard`).
#guard
  let ch1 := buildClientHelloMsg (List.replicate 32 0xaa) []
    [tlsCipherAes128GcmSha256] namedGroupX25519 (List.replicate 32 0xbb)
  let tr0 := (BoringTranscript.empty.update ch1).initHash .sha256
  match tr0.updateForHrr with
  | none => false
  | some tr1 =>
    tr1.messages.length == 36 && tr1.messages.take 4 == [0xfe, 0x00, 0x00, 0x20]

#assert_std3 certVerifySigInput_length
#assert_std3 ssl_dead_absorbing
#assert_std3 ssl_fail_closed_zeroizes
#assert_std3 srv_dead_absorbing
#assert_std3 srv_fail_closed_zeroizes
#assert_std3 kat_downgrade_sentinel_rejected
#assert_std3 post_hs_dead_absorbing
#assert_std3 post_hs_app_data_resets_ku
#assert_std3 post_hs_ku_overflow_fail_closed
#assert_std3 post_hs_ku_bad_req_illegal_param
#assert_std3 tls13ClientStep_second_hrr_rejected
#assert_std3 tls13ClientStep_hrr_cipher_lock
#assert_std3 tls13ServerStep_hrr_cipher_lock
#assert_std3 tls13ServerStep_hrr_no_ks_rejected

end LeanQbe.T.Examples.BoringSsl.Spec
