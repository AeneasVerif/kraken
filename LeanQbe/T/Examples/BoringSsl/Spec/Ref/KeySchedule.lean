/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base

/-!
# BoringSSL `tls13_enc.cc` Key Schedule Reference Spec (`Spec.Ref.KeySchedule`)

Pure `[P-Spec]` specification of `ssl/tls13_enc.cc`: `Tls13KsState`, `ksInit`, `ksAdvance`,
`ksDeriveHandshake`, `ksDeriveApplication`, `ksDeriveResumption`, `rotateTrafficSecret`,
`zeroizeKs`, `ksAllZero`, `ksFinishedMac`, and `ksRotateTrafficKey` (`0` theorems, `0` `meta
import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

def labelTrafficUpd : List UInt8 := CbsCbb.asciiBytes "traffic upd"

/-- Incremental `SSL_HANDSHAKE` key-schedule state matching `ssl/tls13_enc.cc`. -/
structure Tls13KsState where
  cipher : Tls13Cipher
  secret : List UInt8
  earlyTrafficSecret : List UInt8
  clientHsSecret : List UInt8
  serverHsSecret : List UInt8
  clientTrafficSecret0 : List UInt8
  serverTrafficSecret0 : List UInt8
  exporterSecret : List UInt8
  resumptionMasterSecret : List UInt8
  readTrafficSecret : List UInt8
  writeTrafficSecret : List UInt8
  deriving DecidableEq, Repr

/-- `tls13_init_key_schedule` (`tls13_enc.cc:65-73`). -/
def ksInit (c : Tls13Cipher) (pskOpt : Option (List UInt8)) : Tls13KsState :=
  let h := c.hash
  let z := List.replicate h.digestLen 0
  let psk := pskOpt.getD z
  { cipher := c
    secret := h.hkdfExtract z psk
    earlyTrafficSecret := []
    clientHsSecret := []
    serverHsSecret := []
    clientTrafficSecret0 := []
    serverTrafficSecret0 := []
    exporterSecret := []
    resumptionMasterSecret := []
    readTrafficSecret := []
    writeTrafficSecret := [] }

/-- `tls13_advance_key_schedule` (`tls13_enc.cc:139-149`), supporting arbitrary `ikm` length. -/
def ksAdvance (st : Tls13KsState) (ikm : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  let derived := hkdfExpandLabel h st.secret labelDerived h.emptyHash h.digestLen
  { st with secret := h.hkdfExtract derived ikm }

/-- `tls13_derive_handshake_secrets` (`tls13_enc.cc:361-375`). -/
def ksDeriveHandshake (st : Tls13KsState) (chShHash : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  let chs := deriveSecret h st.secret labelClientHsTraffic chShHash
  let shs := deriveSecret h st.secret labelServerHsTraffic chShHash
  { st with
    clientHsSecret := chs
    serverHsSecret := shs
    writeTrafficSecret := chs
    readTrafficSecret := shs }

/-- `tls13_derive_application_secrets` (`tls13_enc.cc:377-393`). -/
def ksDeriveApplication (st : Tls13KsState) (chSfHash : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  let cap := deriveSecret h st.secret labelClientAppTraffic chSfHash
  let sap := deriveSecret h st.secret labelServerAppTraffic chSfHash
  let exp := deriveSecret h st.secret labelExpMaster chSfHash
  { st with
    clientTrafficSecret0 := cap
    serverTrafficSecret0 := sap
    exporterSecret := exp }

/-- `tls13_derive_resumption_secret` (`tls13_enc.cc:414-416`). -/
def ksDeriveResumption (st : Tls13KsState) (chCfHash : List UInt8) : Tls13KsState :=
  let h := st.cipher.hash
  { st with resumptionMasterSecret := deriveSecret h st.secret labelResMaster chCfHash }

/-- `tls13_rotate_traffic_key` (`tls13_enc.cc:397-410`): `"traffic upd"` ratchet. -/
def rotateTrafficSecret (h : Tls13Hash) (secret : List UInt8) : List UInt8 :=
  hkdfExpandLabel h secret labelTrafficUpd [] h.digestLen

/-- Zeroize all key-schedule secret vectors on fatal error (`ssl_fail_closed_zeroizes`). -/
def zeroizeKs (ks : Tls13KsState) : Tls13KsState :=
  { ks with
    secret := List.replicate ks.secret.length 0
    earlyTrafficSecret := List.replicate ks.earlyTrafficSecret.length 0
    clientHsSecret := List.replicate ks.clientHsSecret.length 0
    serverHsSecret := List.replicate ks.serverHsSecret.length 0
    clientTrafficSecret0 := List.replicate ks.clientTrafficSecret0.length 0
    serverTrafficSecret0 := List.replicate ks.serverTrafficSecret0.length 0
    exporterSecret := List.replicate ks.exporterSecret.length 0
    resumptionMasterSecret := List.replicate ks.resumptionMasterSecret.length 0
    readTrafficSecret := List.replicate ks.readTrafficSecret.length 0
    writeTrafficSecret := List.replicate ks.writeTrafficSecret.length 0 }

def ksAllZero (ks : Tls13KsState) : Prop :=
  ks.secret.all (· == 0) = true ∧
  ks.earlyTrafficSecret.all (· == 0) = true ∧
  ks.clientHsSecret.all (· == 0) = true ∧
  ks.serverHsSecret.all (· == 0) = true ∧
  ks.clientTrafficSecret0.all (· == 0) = true ∧
  ks.serverTrafficSecret0.all (· == 0) = true ∧
  ks.exporterSecret.all (· == 0) = true ∧
  ks.resumptionMasterSecret.all (· == 0) = true ∧
  ks.readTrafficSecret.all (· == 0) = true ∧
  ks.writeTrafficSecret.all (· == 0) = true

/-- `tls13_finished_mac` (`tls13_enc.cc:439-470`):
`HMAC(HKDF-Expand-Label(hsSecret, "finished"), th)`. -/
def ksFinishedMac (st : Tls13KsState) (isServer : Bool) (transcriptHash : List UInt8) :
    List UInt8 :=
  let h := st.cipher.hash
  let baseSec := if isServer then st.serverHsSecret else st.clientHsSecret
  let finKey := hkdfExpandLabel h baseSec labelFinished [] h.digestLen
  tls13FinishedVerifyData h finKey transcriptHash

/-- `tls13_rotate_traffic_key` (`tls13_enc.cc:397-413`) with `BSSL_MAX_KEY_UPDATES = 32` cap. -/
def ksRotateTrafficKey (st : Tls13KsState) (isRead : Bool) (keyUpdateCount : Nat) :
    Option (Tls13KsState × Nat) :=
  if keyUpdateCount ≥ tls13MaxKeyUpdates then none
  else
    let h := st.cipher.hash
    if isRead then
      some ({ st with readTrafficSecret := rotateTrafficSecret h st.readTrafficSecret },
        keyUpdateCount + 1)
    else
      some ({ st with writeTrafficSecret := rotateTrafficSecret h st.writeTrafficSecret },
        keyUpdateCount + 1)

end

end LeanQbe.T.Examples.BoringSsl.Spec
