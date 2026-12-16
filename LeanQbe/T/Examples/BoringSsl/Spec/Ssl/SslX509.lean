/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL `SSL_X509_METHOD` & Peer Cert Verification Specs (`Spec.Ssl.SslX509`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `9` C++0 functions in `Src.Ssl.SslX509` (upstream `ssl/ssl_x509.cc` & `handshake.cc`):
1. Big-endian wire readers (`hsReadU16Spec`, `hsReadU24Spec`) with `BytesReadable` support.
2. Pure TLS 1.3 `Certificate` message body parser (`parseCertMsgBody`) and depth-aware X.509 v3
   Ed25519 certificate & chain verification (`extractEd25519CertFull`, `verifyEd25519CertDepth`,
   `verifyPeerCertChainFull`), matching `bssl_x509_verify_ed25519_ca_depth_der(..., target - 1)`.
3. Individual canonical `: Spec` contracts for `bssl_x509_check_ca`, `bssl_x509_cert_clear`,
   `bssl_x509_cert_free`, `bssl_x509_session_clear`, unified `bssl_x509_verify_peer_cert`
   (covering null/short, malformed framing, unsolicited extensions, missing root, chain pass, and
   chain failure with exact `last_alert` and `peer_pubkey` zeroization), `bssl_default_x509_method`,
   and `bssl_ssl_set_trusted_root` (`BytesReadable` RAM/`.rodata`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Wire-Integer Helpers & Alert Constant -/

/-- RFC 8446 / BoringSSL `SSL_AD_UNKNOWN_CA` (`48`). -/
def sslAdUnknownCa : UInt8 := 48

/-- Big-endian 16-bit `BitVec` decoded from two wire bytes. -/
def hsReadU16Bv (b0 b1 : UInt8) : BitVec 16 :=
  (BitVec.setWidth 16 b0.toBitVec <<< 8) ||| BitVec.setWidth 16 b1.toBitVec

/-- Big-endian 24-bit `BitVec 32` decoded from three wire bytes. -/
def hsReadU24Bv (b0 b1 b2 : UInt8) : BitVec 32 :=
  (BitVec.setWidth 32 b0.toBitVec <<< 16) |||
    (BitVec.setWidth 32 b1.toBitVec <<< 8) ||| BitVec.setWidth 32 b2.toBitVec

/-- Big-endian 16-bit `BitVec` at byte offset `off` inside `bs` (0-padded out of bounds). -/
def hsReadU16At (bs : List UInt8) (off : Nat) : BitVec 16 :=
  hsReadU16Bv (bs.getD off 0) (bs.getD (off + 1) 0)

/-- Big-endian 24-bit `BitVec 32` at byte offset `off` inside `bs` (0-padded out of bounds). -/
def hsReadU24At (bs : List UInt8) (off : Nat) : BitVec 32 :=
  hsReadU24Bv (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)

/-- Big-endian 16-bit `Nat` at byte offset `off` inside `bs`. -/
def hsReadU16Nat (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 256 + (bs.getD (off + 1) 0).toNat

/-- Big-endian 24-bit `Nat` at byte offset `off` inside `bs`. -/
def hsReadU24Nat (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 65536 + (bs.getD (off + 1) 0).toNat * 256 + (bs.getD (off + 2) 0).toNat

/-- Read-only byte slice readable from frame `R` or disjoint `.rodata` `ro.mem`. -/
def X509FrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Pure null-address reservation predicate guaranteeing non-empty `.stackalloc` allocations
return a non-null pointer (`p ≠ 0#64`) without polluting the spatial heap with `region 0#64 1`. -/
def sslX509NullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-! ## 2. Pure TLS 1.3 `Certificate` Message Body Parser -/

/-- Iterative scan of TLS 1.3 `CertificateEntry` list matching `bssl_x509_verify_peer_cert`
(`Src.Ssl.SslX509`, L95–L115): rejects malformed framing with `DECODE_ERROR (50)` and well-formed
non-empty certificate extensions with `UNSUPPORTED_EXTENSION (110)`. -/
def parseCertEntriesAux :
    Nat → List UInt8 → Nat → List (List UInt8) → Except UInt8 (List (List UInt8))
  | 0, msg, scan, acc =>
    if scan = msg.length ∧ 1 ≤ acc.length ∧ acc.length ≤ 16 then .ok acc.reverse
    else .error sslAdDecodeError
  | fuel + 1, msg, scan, acc =>
    if scan ≥ msg.length then
      if scan = msg.length ∧ 1 ≤ acc.length ∧ acc.length ≤ 16 then .ok acc.reverse
      else .error sslAdDecodeError
    else if scan + 3 > msg.length then .error sslAdDecodeError
    else
      let clen := hsReadU24Nat msg scan
      let scan1 := scan + 3
      if clen = 0 ∨ scan1 + clen + 2 > msg.length then .error sslAdDecodeError
      else
        let certDer := (msg.drop scan1).take clen
        let scan2 := scan1 + clen
        let elen := hsReadU16Nat msg scan2
        if scan2 + 2 + elen > msg.length then .error sslAdDecodeError
        else if elen != 0 then
          let ep := scan2 + 2
          let eend := ep + elen
          if ep + 4 > eend then .error sslAdDecodeError
          else
            let exl := hsReadU16Nat msg (ep + 2)
            if ep + 4 + exl > eend then .error sslAdDecodeError
            else .error sslAdUnsupportedExtension
        else
          parseCertEntriesAux fuel msg (scan2 + 2) (certDer :: acc)

/-- Parse a TLS 1.3 `Certificate` message body (`len ≥ 10`) into its leaf-first list of
`1..16` DER certificates, or return the exact alert code (`50` or `110`). -/
def parseCertMsgBody (msg : List UInt8) : Except UInt8 (List (List UInt8)) :=
  if msg.length < 10 then .error sslAdDecodeError
  else if msg.getD 0 0 != 0 then .error sslAdDecodeError
  else
    let entriesLen := hsReadU24Nat msg 1
    if 4 + entriesLen ≠ msg.length ∨ entriesLen < 5 then .error sslAdDecodeError
    else parseCertEntriesAux msg.length msg 4 []

/-! ## 3. Full Depth-Aware X.509 v3 Ed25519 Cert & Chain Verification Model -/

/-- Full X.509 v3 Ed25519 certificate extractor matching `asym_extract_ed25519_cert_impl`
(`certMode = 0` leaf, `1` CA at `depthBelow`, `2` generic extract), delegated to
`Spec.Crypto.X509.X509.extractEd25519CertFull` for single-source-of-truth composition. -/
abbrev extractEd25519CertFull : List UInt8 → Nat → Nat → Option ExtractedEd25519Cert :=
  Spec.Crypto.X509.X509.extractEd25519CertFull

/-- Verify a single DER Ed25519 certificate under `trustedCaPk32` at `(certMode, depthBelow)`
matching `bssl_x509_verify_ed25519_der` (`0, 0`) and `bssl_x509_verify_ed25519_ca_depth_der`
(`1, depthBelow`), delegated to `Spec.Crypto.X509.X509.verifyEd25519CertDepth`. -/
abbrev verifyEd25519CertDepth : List UInt8 → List UInt8 → Nat → Nat → Option (List UInt8) :=
  Spec.Crypto.X509.X509.verifyEd25519CertDepth

/-- Depth-aware reverse chain walk matching `bssl_x509_verify_peer_cert` (`L125-L158`):
verifies `entries[target]` from `target = count - 1` down to `0`, passing `depth_below = target - 1`
to `bssl_x509_verify_ed25519_ca_depth_der` for every intermediate CA (`target > 0`) and classifying
failures into exact alert codes (`50` `DECODE_ERROR`, `48` `UNKNOWN_CA`, `42` `BAD_CERTIFICATE`). -/
def verifyPeerCertChainAux (entries : List (List UInt8)) (count : Nat) :
    Nat → List UInt8 → Except UInt8 (List UInt8)
  | 0, curPk => .ok curPk
  | target + 1, curPk =>
    let certDer := entries.getD target []
    let verified :=
      if target == 0 then verifyEd25519CertDepth certDer curPk 0 0
      else verifyEd25519CertDepth certDer curPk 1 (target - 1)
    match verified with
    | some nextPk => verifyPeerCertChainAux entries count target nextPk
    | none =>
      match extractEd25519CertFull certDer 2 0 with
      | none => .error sslAdDecodeError
      | some _ =>
        if target + 1 == count then .error sslAdUnknownCa
        else .error sslAdBadCertificate

/-- Full depth-aware TLS 1.3 leaf-first Ed25519 certificate chain verification returning either
`.ok leafPub32` or `.error alert`. -/
def verifyPeerCertChainFull (entries : List (List UInt8)) (trustedRootPk32 : List UInt8) :
    Except UInt8 (List UInt8) :=
  if entries.isEmpty = true ∨ entries.length > 16 then .error sslAdDecodeError
  else verifyPeerCertChainAux entries entries.length entries.length trustedRootPk32

/-! ## 4. Canonical `SSL_X509_METHOD` Specifications (`9` C++0 Functions) -/

/-- Specification of `hs_read_u16(p)`: reads 2 bytes from RAM or `.rodata` (`BytesReadable`) and
returns their big-endian `BitVec 16` without modifying memory. -/
def hsReadU16Spec (ro : RoState) : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 : UInt8, BytesReadable ro m p [b0, b1] ∧ Q (hsReadU16Bv b0 b1, ()) m

/-- Specification of `hs_read_u24(p)`: reads 3 bytes from RAM or `.rodata` (`BytesReadable`) and
returns their big-endian `BitVec 32` without modifying memory. -/
def hsReadU24Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 b2 : UInt8, BytesReadable ro m p [b0, b1, b2] ∧ Q (hsReadU24Bv b0 b1 b2, ()) m

/-- Specification of `bssl_x509_check_ca(hs_void)` (`ssl_x509.cc:92-106`):
returns `0#32` for `NULL`, or `(hs->has_trusted_root != 0) ? 1 : 0` without modifying memory. -/
def bsslX509CheckCaSpec : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        Q (if hs.has_trusted_root ≠ 0#8 then 1#32 else 0#32, ()) m

/-- Shared no-op callback specification for `bssl_x509_{cert_clear,cert_free,session_clear}`. -/
def bsslX509NoopSpec : Spec [i64] [] :=
  fun (_, ()) m Q _ => Q () m

/-- Specification of `bssl_x509_cert_clear(cert)` (`ssl_x509.cc:107-114`). -/
def bsslX509CertClearSpec : Spec [i64] [] :=
  bsslX509NoopSpec

/-- Specification of `bssl_x509_cert_free(cert)` (`ssl_x509.cc:115-119`). -/
def bsslX509CertFreeSpec : Spec [i64] [] :=
  bsslX509NoopSpec

/-- Specification of `bssl_x509_session_clear(sess)` (`ssl_x509.cc:193-201`). -/
def bsslX509SessionClearSpec : Spec [i64] [] :=
  bsslX509NoopSpec

/-- Unified specification of `bssl_x509_verify_peer_cert(hs, cert_msg, len)`
(`handshake.cc:266-310`):
- null `hs`, null `cert_msg`, or `len < 10`: returns `0#32` without touching memory;
- `parseCertMsgBody msg = .error alert` (non-zero context, malformed framing, count `∉ 1..16` →
  `50`; well-formed non-empty cert extensions → `110`): sets `cert_verified = 0`, `last_alert =
  alert`, and returns `0#32`;
- `has_trusted_root = 0`: zeroes `peer_pubkey[32]`, sets `cert_verified = 0`, `last_alert = 48`
  (`UNKNOWN_CA`), and returns `0#32`;
- `has_trusted_root ≠ 0`: walks the chain top-down with `depth_below = target - 1`
  (`verifyPeerCertChainFull`), returning `1#32` with `peer_pubkey = leafPk`, `cert_verified = 1`,
  `last_alert = 0` on success, or `0#32` with `peer_pubkey` 32B-zeroized, `cert_verified = 0`, and
  exact `last_alert ∈ {50, 48, 42}` on failure (wiping stack `cur_pk`/`next_pk` on all paths). -/
def bsslX509VerifyPeerCertSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, len, ()) m Q _ =>
    if hsPtr = 0#64 ∨ len.toNat < 10 ∨ msgPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (msg : List UInt8) (R : Mem 64 → Prop),
        msg.length = len.toNat ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        X509FrameBytesReadable ro m R msgPtr msg ∧
        match parseCertMsgBody msg with
        | .error alert =>
          let hs' :=
            (hs.set_cert_verified 0#8).set_last_alert (BitVec.ofNat 32 alert.toNat)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
        | .ok entries =>
          if hs.has_trusted_root = 0#8 then
            let hs' :=
              ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert 48#32
            ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
          else
            sslX509NullReserved ro m ∧
            msgPtr.toNat + msg.length < 2 ^ 64 ∧
            (∀ mr, R mr → ∃ R', (Eq (msg.At msgPtr) ⋆ R') mr) ∧
            match verifyPeerCertChainFull entries (c0ArrToByteList hs.trusted_root_pubkey) with
            | .error alert =>
              let hs' :=
                ((hs.set_cert_verified 0#8).set_peer_pubkey (c0ArrZero 32)).set_last_alert
                  (BitVec.ofNat 32 alert.toNat)
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
            | .ok leafPk =>
              let leafArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 leafPk
              let hs' :=
                ((hs.set_peer_pubkey leafArr).set_last_alert 0#32).set_cert_verified 1#8
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_default_x509_method()` (`ssl_x509.cc:380-417`): resolves `.data.rel.ro`
symbol `"k_bssl_x509_method__ro_bytes"`. -/
def bsslDefaultX509MethodSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bssl_x509_method__ro_bytes"

/-- Specification of `bssl_ssl_set_trusted_root(hs, root_pk32)` (`ssl_x509.cc:339-350`):
returns `0#32` on null `hs` or null `root_pk32`; otherwise copies 32 bytes from RAM, `.rodata`, or
in-place `&hs->trusted_root_pubkey[0]`, sets `has_trusted_root := 1#8`, and returns `1#32`. -/
def bsslSslSetTrustedRootSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (hsPtr, pkPtr, ()) m Q _ =>
    if hsPtr = 0#64 ∨ pkPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (pkBs : List UInt8) (R : Mem 64 → Prop),
        pkBs.length = 32 ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        ((pkPtr = hsPtr + 2248#64 ∧ pkBs = c0ArrToByteList hs.trusted_root_pubkey) ∨
          X509FrameBytesReadable ro m R pkPtr pkBs) ∧
        let pkArr := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs
        let hs' := (hs.set_trusted_root_pubkey pkArr).set_has_trusted_root 1#8
        ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
