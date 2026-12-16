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
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical BoringSSL Client Transport & Handshake Specs (`Spec.Ssl.HandshakeClient`)

Pure `[P-Spec]` canonical specifications (`0` theorems, `0` `meta import`, `0` `Proof.*` imports)
for all `12` C++0 functions in `Src/Ssl/HandshakeClient.lean` (mirroring upstream
`ssl/handshake_client.cc`, `ssl/tls13_client.cc`, `ssl/tls13_both.cc`, and `ssl/tls_record.cc`),
covering **100% of every byte sent and received over the TLS 1.3 transport** with ZERO
unconstrained wire bytes, ZERO unconstrained keygen outputs, and ZERO vacuous shortcuts:

1. **Wire Encoders, Extensions, & Deterministic ECDHE Keygen (`RFC 8446 §4.2, §4.2.8, §7.4`):**
   - `cwWriteU16BeSpec`, `cwWriteU24BeSpec`, `bsslTls13SetSniSpec` (`#118`),
     `bsslTls13SetAlpnSpec` (`#119`, RFC 7301).
   - `cwGenKeypairSpec`: binds X25519 public keys deterministically to RFC 7748
     `x25519PubFromPrivPure` and NIST P-256 SEC1 uncompressed public keys to
     `p256KeygenSec1Pure` (with `p256ClampPrivate` fallback).
2. **Exact Byte-for-Byte `ClientHello` Record Builder (`#122`, `RFC 8446 §4.1.2 & §5.1`):**
   - `bsslTls13BuildClientHelloRecSpec`: deterministic CH1 (`0x0301`) & CH2 (`0x0303`) records
     with cryptographically bound X25519/P-256 `key_share`, SNI/ALPN/HRR cookie extensions, and
     canonical `TranscriptStructMem` update.
3. **Handshake Reassembly, Flight-Boundary Enforcement, & `ClientFinished` Sealing
   (`RFC 8446 §4, §4.4.4, §5.1–§5.3, §D.4`):**
   - `cwEnsureHsBufSpec` (deterministic 4-branch `ensureHsBufPure`), `cwIsFlightBoundarySpec`.
   - `cwRunHsMsgsSpec`: exact compositional dispatch directly over `bsslTls13ClientStepSpec ro`
     (via `ClientDoHsOk`), exact buffered compaction, exact `-47`/`-50` framing errors, and
     exact RFC 8446 §5.1 flight-boundary rejection (`-10 UNEXPECTED_MESSAGE`,
     `hs_has_unprocessed := 1`, `prev_st = 7` write-key switch before `bsslTls13FailEmitSpec ro`).
   - `cwSealClientFinSpec`: deterministic `1#32` sealing of exact
     `CCS? || tls13RecordSeal c hsKeys 0 finBs 22 0`, `pt_buf` zeroization, app write key
     installation, and 5-buffer ephemeral secret wipe (`hsWipeEphemeralFin`).
4. **Unified Client Record Receiver & Streaming Byte Feeder
   (`#123, #127`, `RFC 8446 §5.1–§5.3, §6, §D.4`):**
   - `bsslTls13ClientRecvRecordSpec`: exact byte-for-byte composition over
     `bsslTls13FailEmitSpec ro`, `bsslTls13ProcessAlertSpec ro`, `cwFailSpec ro`,
     `bsslTlsOpenRecordSpec ro` (handling `read_aead = null` explicitly with `-80`),
     `cwRunHsMsgsSpec ro`, `bsslTls13BuildClientHelloRecSpec ro` (HRR CH2), and
     `cwSealClientFinSpec ro` (`ClientFinished`).
   - `bsslTls13ClientFeedBytesSpec`: exact record-by-record inductive execution over
     `bsslTls13ClientRecvRecordSpec ro` with exact compaction, exact concatenated outbound wire
     bytes, and exact `rbody > 16704` `RECORD_OVERFLOW (-22)` alert appended at
     `out_rec + total_out` (with `64`-byte headroom, never clobbering earlier records).
5. **Canonical `12`-row `specs` table** matching `Src.Ssl.HandshakeClient` 1-to-1.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. RFC 8446 Wire Constants, Pure Helpers, & Deterministic ECDHE Keygen -/

/-- RFC 8446 §4.2.7 `NamedGroup.secp256r1 (0x0017)`. -/
def namedGroupSecp256r1 : BitVec 16 := 0x0017#16

/-- RFC 8446 §4.2.7 `NamedGroup.x25519 (0x001d)`. -/
def namedGroupX25519 : BitVec 16 := 0x001d#16

/-- Monotonicity closure of a continuation-passing `Spec` (`SpecBind S a m P X ↔ S a m P X` for
every monotonic `Spec S`, with `SpecBind S a m P X → S a m P X` unconditionally by instantiating
`Q' := P`). Enables zero-boilerplate CPS composition across transport and handshake layers. -/
def SpecBind {as bs : List Ty} (S : Spec as bs) (a : Tup Val as) (m : Mem 64)
    (P : Post bs) (X : XPost) : Prop :=
  ∀ Q' : Post bs, (∀ r m', P r m' → Q' r m') → S a m Q' X

/-- Separation-logic frame + monotonicity closure of a `Spec` (`SpecFrameBind ro S a m P X →
S a m P X` unconditionally by taking `mF := ∅` and `Q' := P`, and logically equivalent to
`S a m P X` for every frame-closed monotonic `Spec`). Composes callees cleanly inside local
`.stackalloc` frames (`pt_buf`, `pt_cap`, `inner_t`, `dec_len`, `ch2_len`). -/
def SpecFrameBind {as bs : List Ty} (ro : RoState) (S : Spec as bs) (a : Tup Val as)
    (m : Mem 64) (P : Post bs) (_X : XPost) : Prop :=
  ∀ (mF mAll : Mem 64) (Q' : Post bs) (X' : XPost),
    mF.inter ro.mem = ∅ →
    (Eq m ⋆ Eq mF) mAll →
    (∀ r m' mAll', (Eq m' ⋆ Eq mF) mAll' → P r m' → Q' r mAll') →
    S a mAll Q' X'

/-- Overwrite the first `bs.length` bytes of `xs : C0Arr (BitVec 8) n` with `bs`. -/
def c0ArrSetPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8) :
    C0Arr (BitVec 8) n :=
  Tls13Enc.c0ArrSetPrefix xs bs

/-- Read-only byte slice `bs` at `p` disjoint from the mutated heap footprint: either present
inside the caller frame `R`, or in `.rodata` `ro.mem` disjoint from mutable memory `m`. -/
def BytesReadableDisj (ro : RoState) (R : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Zeroed `SSL_AEAD_CTX` matching `rec_zero_aead_ctx` / `bssl_aead_ctx_cleanup` while preserving
the 7-byte trailing alignment padding inside `EVP_AEAD_CTX`. -/
def aeadCtxZeroFrom (actx : SSL_AEAD_CTX) : SSL_AEAD_CTX :=
  zeroSslAeadCtx actx.ctx._pad0

/-- Zeroed `bssl_hash_ctx_u` (`208` zero bytes). -/
def hashCtxZero : bssl_hash_ctx_u :=
  { _bytes := 0#1664 }

/-- Exact post-state of `bssl_tls13_fail_closed(hs, alert)` (identical to `Tls13Enc.hsFailClosed`).
-/
def hsFailClosed (hs : SSL_HANDSHAKE) (alert : BitVec 32) : SSL_HANDSHAKE :=
  Tls13Enc.hsFailClosed hs alert

/-- Exact 5-buffer post-`Finished` ephemeral zeroization & `in_handshake := 0`
(`cw_seal_client_fin`, RFC 8446 §7.1 forward-secrecy hygiene). -/
def hsWipeEphemeralFin (hs : SSL_HANDSHAKE) : SSL_HANDSHAKE :=
  { hs with
    secret := c0ArrZero 48
    client_handshake_secret := c0ArrZero 48
    server_handshake_secret := c0ArrZero 48
    ecdhe_private := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    in_handshake := 0#8 }

/-- Canonical 6-byte middlebox compatibility ChangeCipherSpec record `[20, 3, 3, 0, 1, 1]`
(RFC 8446 Appendix D.4). -/
def ccsRecordBytes : List UInt8 :=
  [20, 0x03, 0x03, 0, 1, 1]

/-- Canonical 7-byte plaintext TLS 1.3 fatal alert record `[21, 3, 3, 0, 2, 2, alert & 0xff]`
(RFC 8446 §6.2). -/
def plainFatalAlertBytes (alert : BitVec 32) : List UInt8 :=
  [21, 0x03, 0x03, 0, 2, 2, UInt8.ofNat (alert.toNat % 256)]

/-- Pure SNI update (RFC 6066 §3 / RFC 8446 §4.2) preserving every unmodified field of
`SSL_HANDSHAKE`. -/
noncomputable def hsSetSni (hs : SSL_HANDSHAKE) (hostBs : List UInt8) : SSL_HANDSHAKE :=
  ((hs.set_sni (c0ArrSetPrefix hs.sni hostBs)).set_sni_len
    (BitVec.ofNat 8 hostBs.length)).set_ch_exts_sent_mask (hs.ch_exts_sent_mask ||| 1#16)

/-- Fuel-bounded RFC 7301 ALPN wire-list validator matching `bssl_tls13_set_alpn`. -/
def validAlpnListAux (bs : List UInt8) (p : Nat) : Nat → Bool
  | 0 => decide (p == bs.length)
  | fuel + 1 =>
    if h : p < bs.length then
      let n := bs[p].toNat
      if n == 0 || p + 1 + n > bs.length then false
      else validAlpnListAux bs (p + 1 + n) fuel
    else decide (p == bs.length)

/-- Pure RFC 7301 ALPN wire-list validator (`2 ≤ len ≤ 32`, non-empty length-prefixed entries). -/
def validAlpnList (bs : List UInt8) : Bool :=
  decide (2 ≤ bs.length) && decide (bs.length ≤ 32) && validAlpnListAux bs 0 bs.length

/-- Pure ALPN update (RFC 7301 / RFC 8446 §4.2) preserving every unmodified field of
`SSL_HANDSHAKE`. -/
noncomputable def hsSetAlpn (hs : SSL_HANDSHAKE) (protosBs : List UInt8) : SSL_HANDSHAKE :=
  ((hs.set_alpn (c0ArrSetPrefix hs.alpn protosBs)).set_alpn_len
    (BitVec.ofNat 8 protosBs.length)).set_ch_exts_sent_mask (hs.ch_exts_sent_mask ||| 8#16)

/-- P-256 fallback scalar clamp (`priv[0] &= 0x7f; priv[31] |= 1`) ensuring `1 ≤ s < n_P256`. -/
def p256ClampPrivate (priv : C0Arr (BitVec 8) 32) : C0Arr (BitVec 8) 32 :=
  (priv.set 0 (priv.get 0 &&& 0x7f#8)).set 31 (priv.get 31 ||| 1#8)

/-- Pure RFC 7748 §6.1 X25519 public key derivation `X25519(priv, 9)` (32-byte little-endian). -/
def x25519PubFromPrivPure (priv32 : List UInt8) : List UInt8 :=
  X25519.x25519Spec priv32 (9 :: List.replicate 31 0)

/-- Pure NIST P-256 uncompressed SEC1 public key derivation `0x04 || BE32(Qx) || BE32(Qy)`
(RFC 8446 §4.2.8.2 / SEC 1 v2 §2.3.3) from a 32-byte big-endian private scalar `1 ≤ d < n_P256`. -/
def p256KeygenSec1Pure (scalarBE32 : List UInt8) : Option (List UInt8) :=
  if scalarBE32.length != 32 then none
  else
    let d := clientBeBytesToNat scalarBE32
    if 1 ≤ d ∧ d < P256Ecc.n256 then
      let q := P256Ecc.jacScalarMulLoop d ⟨P256Ecc.Gx, P256Ecc.Gy, 1⟩ 256 P256Ecc.JacPt.inf
      if q.Z ≠ 0 then
        let (ox, oy) := P256Ecc.jacToAffPair q
        some (0x04 :: clientNatToBEBytes ox 32 ++ clientNatToBEBytes oy 32)
      else none
    else none

/-- Exact deterministic outcome `(ok, priv', pubP)` of `cw_gen_keypair` for `secp256r1 (0x0017)`:
tries `p256KeygenSec1Pure priv`, falling back to `p256ClampPrivate priv` if the raw scalar is out
of range (returning `(0, privCl, 0^65)` only if both fail). -/
noncomputable def cwGenKeypairP256Pure (priv : C0Arr (BitVec 8) 32) :
    BitVec 32 × C0Arr (BitVec 8) 32 × C0Arr (BitVec 8) 65 :=
  match p256KeygenSec1Pure (c0ArrToByteList priv) with
  | some pubBs => (1#32, priv, c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pubBs)
  | none =>
    let privCl := p256ClampPrivate priv
    match p256KeygenSec1Pure (c0ArrToByteList privCl) with
    | some pubBs => (1#32, privCl, c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pubBs)
    | none => (0#32, privCl, c0ArrZero 65)

/-- Exact deterministic 32-byte X25519 public key computed by `cw_gen_keypair` from `priv`. -/
noncomputable def cwGenKeypairX25519Pure (priv : C0Arr (BitVec 8) 32) : C0Arr (BitVec 8) 32 :=
  c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 (x25519PubFromPrivPure (c0ArrToByteList priv))

/-- Effective `ClientHello` key-share named group (`secp256r1` if selected, else `x25519`). -/
def chRecGroup (hs : SSL_HANDSHAKE) : BitVec 16 :=
  if hs.selected_group = 0x0017#16 then 0x0017#16 else 0x001d#16

/-- Effective `ClientHello` sent-extension bitmask (`bssl_tls13_build_client_hello_rec`). -/
def chRecExtMask (hs : SSL_HANDSHAKE) : BitVec 16 :=
  let base : BitVec 16 := 0x0010#16 ||| 0x0002#16 ||| 0x0004#16 ||| 0x0040#16
  let m1 := if hs.sni_len ≠ 0#8 then base ||| 0x0001#16 else base
  let m2 := if hs.alpn_len ≠ 0#8 then m1 ||| 0x0008#16 else m1
  if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then m2 ||| 0x0020#16 else m2

/-- Exact byte-for-byte `ClientHello` handshake message (`4B` header + body, RFC 8446 §4.1.2)
built by `bssl_tls13_build_client_hello_rec` for both X25519 (`32` B) and P-256 (`65` B), with
optional SNI, ALPN, and HRR `cookie` extensions. -/
def buildClientHelloMsgBytes (hs : SSL_HANDSHAKE) (sid pub : List UInt8) : List UInt8 :=
  let grp := chRecGroup hs
  let ksPubLen := if grp = 0x0017#16 then 65 else 32
  let extSv := encodeU16BE 0x002b ++ encodeU16BE 3 ++ [2] ++ encodeU16BE 0x0304
  let extSg := encodeU16BE 0x000a ++ encodeU16BE 6 ++ encodeU16BE 4 ++
    encodeU16BE 0x001d ++ encodeU16BE 0x0017
  let extSa := encodeU16BE 0x000d ++ encodeU16BE 4 ++ encodeU16BE 2 ++ encodeU16BE 0x0807
  let extKs := encodeU16BE 0x0033 ++ encodeU16BE (6 + ksPubLen) ++ encodeU16BE (4 + ksPubLen) ++
    encodeU16BE grp.toNat ++ encodeU16BE ksPubLen ++ pub.take ksPubLen
  let extSni :=
    if hs.sni_len ≠ 0#8 then
      let sl := hs.sni_len.toNat
      encodeU16BE 0x0000 ++ encodeU16BE (5 + sl) ++ encodeU16BE (3 + sl) ++ [0] ++
        encodeU16BE sl ++ (c0ArrToByteList hs.sni).take sl
    else []
  let extAlpn :=
    if hs.alpn_len ≠ 0#8 then
      let al := hs.alpn_len.toNat
      encodeU16BE 0x0010 ++ encodeU16BE (2 + al) ++ encodeU16BE al ++
        (c0ArrToByteList hs.alpn).take al
    else []
  let extCookie :=
    if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      let cl := hs.hrr_cookie_len.toNat
      encodeU16BE 0x002c ++ encodeU16BE (2 + cl) ++ encodeU16BE cl ++
        (c0ArrToByteList hs.hrr_cookie).take cl
    else []
  let exts := extSv ++ extSg ++ extSa ++ extKs ++ extSni ++ extAlpn ++ extCookie
  let ciphers := encodeU16BE 6 ++ encodeU16BE 0x1302 ++ encodeU16BE 0x1301 ++ encodeU16BE 0x1303
  let body := [0x03, 0x03] ++ c0ArrToByteList hs.client_random ++ [UInt8.ofNat sid.length] ++
    sid ++ ciphers ++ [1, 0] ++ encodeU16BE exts.length ++ exts
  [1] ++ encodeU24BE body.length ++ body

/-- Exact byte-for-byte TLS record (`5B` header + `ClientHello`, RFC 8446 §4.1.2 & §5.1) built by
`bssl_tls13_build_client_hello_rec`: uses `legacy_record_version = 0x0301` on CH1 and `0x0303` on
CH2 after HRR. -/
def buildClientHelloRecBytes (hs : SSL_HANDSHAKE) (sid pub : List UInt8) : List UInt8 :=
  let msg := buildClientHelloMsgBytes hs sid pub
  let verLo : UInt8 := if hs.hrr_received ≠ 0#8 then 0x03 else 0x01
  [22, 0x03, verLo] ++ encodeU16BE msg.length ++ msg

/-- Exact deterministic 4-branch partition computed by `cw_ensure_hs_buf`:
returns `(pt_buf, pt_cap, hs')` with ZERO vacuous quantifiers. -/
noncomputable def ensureHsBufPure (hs : SSL_HANDSHAKE) : BitVec 64 × BitVec 64 × SSL_HANDSHAKE :=
  if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then
    (hs.work_buf, hs.work_cap, hs)
  else if hs.work_buf ≠ 0#64 ∧ 34000 ≤ hs.work_cap.toNat then
    (hs.work_buf, 16896#64,
      (hs.set_hs_buf (hs.work_buf + 16896#64)).set_hs_buf_cap (hs.work_cap - 16896#64))
  else if hs.work_buf ≠ 0#64 ∧ 16384 ≤ hs.work_cap.toNat then
    let half := hs.work_cap >>> 1
    (hs.work_buf, half,
      (hs.set_hs_buf (hs.work_buf + half)).set_hs_buf_cap (hs.work_cap - half))
  else
    (hs.work_buf, hs.work_cap, hs)

/-- Exact RFC 8446 §5.1 flight-boundary predicate matching `cw_is_flight_boundary` (`s3_both.cc`):
handshake messages MUST NOT span key-change boundaries (`ServerHello`/`HRR` and `ServerFinished`).
-/
def isFlightBoundary (prevSt nextSt : BitVec 32) : Bool :=
  ((prevSt == 0#32 || prevSt == 2#32) &&
    (nextSt == 3#32 || nextSt == 2#32 || nextSt == 1#32)) ||
  (prevSt == 7#32 && nextSt == 14#32)

/-- Result of splitting a handshake byte stream into framed TLS handshake messages (RFC 8446 §4).
-/
inductive HsMsgSplitResult
  | ok (msgs : List (List UInt8)) (rem : List UInt8)
  | err (msgs : List (List UInt8)) (alert : BitVec 32)
  deriving DecidableEq, Repr

/-- Pure framing splitter matching `cw_run_hs_msgs` (buffered `hs_buf` mode vs direct mode). -/
def splitHsMsgsAux (buffered : Bool) (cap : Nat) (stream : List UInt8) :
    Nat → HsMsgSplitResult
  | 0 => .ok [] stream
  | fuel + 1 =>
    if buffered then
      if stream.length < 4 then .ok [] stream
      else
        let ml := (decodeU24BE ((stream.drop 1).take 3)).getD 0
        if 4 + ml > cap then .err [] 47#32
        else if 4 + ml > stream.length then .ok [] stream
        else
          let msg := stream.take (4 + ml)
          match splitHsMsgsAux true cap (stream.drop (4 + ml)) fuel with
          | .ok rest rem => .ok (msg :: rest) rem
          | .err rest al => .err (msg :: rest) al
    else
      if stream.isEmpty then .ok [] []
      else if stream.length < 4 then .err [] 50#32
      else
        let ml := (decodeU24BE ((stream.drop 1).take 3)).getD 0
        if 4 + ml > stream.length then .err [] 50#32
        else
          let msg := stream.take (4 + ml)
          match splitHsMsgsAux false cap (stream.drop (4 + ml)) fuel with
          | .ok rest rem => .ok (msg :: rest) rem
          | .err rest al => .err (msg :: rest) al

def splitHsMsgs (buffered : Bool) (cap : Nat) (stream : List UInt8) : HsMsgSplitResult :=
  splitHsMsgsAux buffered cap stream stream.length

/-- Result of splitting a streaming byte buffer into complete TLS wire records (`≤ 16704` B body,
RFC 8446 §5.1). -/
inductive TlsRecSplitResult
  | ok (recs : List (List UInt8)) (rem : List UInt8)
  | overflow (recs : List (List UInt8)) (rem : List UInt8)
  deriving DecidableEq, Repr

def splitTlsRecordsAux (buf : List UInt8) : Nat → TlsRecSplitResult
  | 0 => .ok [] buf
  | fuel + 1 =>
    if buf.length < 5 then .ok [] buf
    else
      let rbody := (decodeU16BE ((buf.drop 3).take 2)).getD 0
      if rbody > bsslMaxEncryptedLen then .overflow [] buf
      else
        let rlen := 5 + rbody
        if rlen > buf.length then .ok [] buf
        else
          let recBs := buf.take rlen
          match splitTlsRecordsAux (buf.drop rlen) fuel with
          | .ok rest rem => .ok (recBs :: rest) rem
          | .overflow rest rem => .overflow (recBs :: rest) rem

def splitTlsRecords (buf : List UInt8) : TlsRecSplitResult :=
  splitTlsRecordsAux buf buf.length

/-- Pure alert-record outcome matching `bssl_tls13_process_alert` followed by the `arc == 0`
`close_notify` rejection (`cw_fail(hs, UNEXPECTED_MESSAGE)`) in `bssl_tls13_client_recv_record`
(RFC 8446 §6). -/
inductive ClientAlertOutcome
  | warningUserCanceled (nextWarnCount : BitVec 8)
  | warningCapFail (nextWarnCount : BitVec 8)
  | peerFatal (peerRec : BitVec 8) (alert : BitVec 32)
  | closeNotifyReject
  | failEmit (alert : BitVec 32)
  deriving DecidableEq, Repr

def clientAlertOutcome (hs : SSL_HANDSHAKE) (alertBs : List UInt8) : ClientAlertOutcome :=
  match alertBs with
  | [lvl, desc] =>
    if lvl == 1 then
      if desc == 0 then .closeNotifyReject
      else if desc != 90 then .failEmit 50#32
      else
        let nextW := hs.warning_alert_count + 1#8
        if 4 < nextW.toNat then .warningCapFail nextW
        else .warningUserCanceled nextW
    else if lvl == 2 then
      let peerRec := if desc ≠ 0 then desc.toBitVec else 1#8
      let pad := if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32
      .peerFatal peerRec pad
    else .failEmit 47#32
  | _ => .failEmit 50#32

/-- Exact output bytes emitted by `bssl_tls13_fail_emit(hs, alert, out, out_len, allow_plain)`
given optional active write traffic keys `(c, wrKeys)` when `hs.write_aead.ctx.aead ≠ 0`
(RFC 8446 §6.2 & §D.4). -/
def failEmitBytes (hs : SSL_HANDSHAKE) (alert : BitVec 32) (allowPlain : Bool)
    (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) : List UInt8 :=
  if hs.write_aead.ctx.aead ≠ 0#64 then
    match wrAead? with
    | some (c, wrKeys) =>
      let ccs :=
        if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 then ccsRecordBytes
        else []
      let abuf : List UInt8 := [2, UInt8.ofNat (alert.toNat % 256)]
      match tlsRecordSealBssl c wrKeys (UInt64.ofBitVec hs.write_aead.seq) abuf
          ssl3RtAlert 0 with
      | .ok sealed => ccs ++ sealed
      | .error _ => []
    | none => []
  else if allowPlain then plainFatalAlertBytes alert
  else []

/-- Exact post-state of `SSL_HANDSHAKE` after `bssl_tls13_fail_emit(hs, alert, out, outLen, _)`. -/
noncomputable def hsAfterFailEmit (hs : SSL_HANDSHAKE) (alert : BitVec 32)
    (outPtr outLenPtr : BitVec 64) : SSL_HANDSHAKE :=
  let hs1 :=
    if outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
       hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 then
      hs.set_ccs_sent 1#8
    else hs
  hsFailClosed hs1 alert

/-- Separation-logic postcondition for `outPtr` / `outLenPtr` after `bssl_tls13_fail_emit`. -/
def FailEmitOutMem (hs : SSL_HANDSHAKE) (alert : BitVec 32) (allowPlain : Bool)
    (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys))
    (outPtr outLenPtr oldOutLen : BitVec 64) (outCap : Nat) : Mem 64 → Prop :=
  if outPtr = 0#64 ∨ outLenPtr = 0#64 then
    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
    (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen)
  else
    let bs := failEmitBytes hs alert allowPlain wrAead?
    Eq (bs.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 bs.length) (outCap - bs.length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 bs.length)

/-- Structural consistency of `hs.read_aead` / `hs.write_aead` with an active TLS 1.3 cipher +
traffic keys `(c, keys)` and `.data.rel.ro` `EVP_AEAD` vtable in `ro`. -/
def SslAeadMatches (ro : RoState) (actx : SSL_AEAD_CTX)
    (st? : Option (Tls13Cipher × Tls13TrafficKeys)) : Prop :=
  match st? with
  | none => actx.ctx.aead = 0#64
  | some (c, keys) =>
    SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧
    EvpAeadVtableRo ro actx.ctx.aead

/-- Separation-logic footprint of `SSL_HANDSHAKE.transcript.buffer` when `tr.buffer ≠ 0`. -/
def TrBufMem (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : Mem 64 → Prop :=
  if tr.buffer = 0#64 then emp else Eq (trBuf.At tr.buffer)

/-- Well-formedness of `SSL_HANDSHAKE.transcript` paired with `bt` and `trBuf`. -/
def TrBufWf (tr : SSL_TRANSCRIPT) (bt : BufferedTranscript) (trBuf : List UInt8) : Prop :=
  (tr.buffer = 0#64 ∧ bt.buffer = [] ∧ (bt.err = false → bt.md?.isNone → bt.bufferCap = 0)) ∨
  (tr.buffer ≠ 0#64 ∧ trBuf.length = bt.bufferCap ∧ trBuf.take bt.buffer.length = bt.buffer)

/-- `.data.rel.ro` `SSL_PROTOCOL_METHOD.set_write_state` dispatch contract in `Ψ`. -/
def MethodSetWriteOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (methPtr : BitVec 64) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
    (Eq (meth.At methPtr) ⋆ R_ro) ro.mem →
    ∀ a m Q X, bsslTls13SetWriteStateSpec ro a m Q X →
      Ψ meth.set_write_state [i64, i64, i64] [i32] a m Q X

/-- `.data.rel.ro` `SSL_PROTOCOL_METHOD.do_handshake` dispatch contract in `Ψ`, tying every
indirect handshake message step directly to `Tls13Client.bsslTls13ClientStepSpec ro`
(RFC 8446 §4.1.3–§4.4.4). -/
def ClientDoHsOk (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (methPtr : BitVec 64) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
    (Eq (meth.At methPtr) ⋆ R_ro) ro.mem →
    ∀ a m Q X, bsslTls13ClientStepSpec ro a m Q X →
      Ψ meth.do_handshake [i64, i64, i64, i64, i64] [i32] a m Q X

/-- Structural client wire-layer invariant on `SSL_HANDSHAKE` tying transcript, AEAD contexts,
`.data.rel.ro` tables, and wire-length bounds together. -/
def HsWireInv (ro : RoState) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
    (rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) : Prop :=
  HsPtrValid hsPtr ∧
  ProtocolMethodRo ro hs.method ∧
  EvpAeadRo ro ∧
  TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
    (hs.transcript.At (hsPtr + 48#64)) ∧
  SslAeadMatches ro hs.read_aead rdAead? ∧
  SslAeadMatches ro hs.write_aead wrAead? ∧
  hs.legacy_session_id_len.toNat ≤ 32 ∧
  hs.sni_len.toNat ≤ 64 ∧
  hs.alpn_len.toNat ≤ 32 ∧
  hs.hrr_cookie_len.toNat ≤ 126 ∧
  (hs.ccs_sent = 0#8 ∨ hs.ccs_sent = 1#8) ∧
  (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 → hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat)

/-! ## 2. Endian Writers, SNI/ALPN Config, & Deterministic Keypair Generation (`#118–#119`) -/

/-- Canonical spec for `cw_write_u16_be(p, v)`: writes `encodeU16BE v.toNat` into `region p 2`. -/
def cwWriteU16BeSpec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 2 ⋆ R) m ∧
      ∀ m', (Eq ((encodeU16BE v.toNat).At p) ⋆ R) m' → Q () m'

/-- Canonical spec for `cw_write_u24_be(p, v)`: writes `encodeU24BE v.toNat` into `region p 3`. -/
def cwWriteU24BeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 3 ⋆ R) m ∧
      ∀ m', (Eq ((encodeU24BE v.toNat).At p) ⋆ R) m' → Q () m'

/-- Canonical spec for `bssl_tls13_set_sni(hs, host, host_len)` (Audit `#118`, RFC 6066 §3):
- Gates ALL heap requirements strictly after null and length checks (`1 ≤ host_len ≤ 64`).
- Accepts RAM or `.rodata` `host` via `BytesReadableDisj ro`.
- Asserts exact unmodified field preservation (`hs' = hsSetSni hs hostBs`). -/
def bsslTls13SetSniSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, hostPtr, hostLen, ()) m Q _ =>
    if hsPtr = 0#64 ∨ hostPtr = 0#64 ∨ hostLen = 0#64 ∨ 64 < hostLen.toNat then
      Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (hostBs : List UInt8) (R : Mem 64 → Prop),
        hostBs.length = hostLen.toNat ∧
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        BytesReadableDisj ro R m hostPtr hostBs ∧
        ∀ m', (Eq ((hsSetSni hs hostBs).At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical spec for `bssl_tls13_set_alpn(hs, protos, protos_len)` (Audit `#119`, RFC 7301):
- Gates ALL heap requirements strictly after null and length checks (`2 ≤ protos_len ≤ 32`).
- Rejects malformed RFC 7301 wire lists (`validAlpnList protosBs = false`) without mutating `hs`
  or even requiring `hs` ownership on the early return.
- Accepts RAM or `.rodata` `protos` via `BytesReadable` / `BytesReadableDisj ro`.
- Asserts exact unmodified field preservation (`hs' = hsSetAlpn hs protosBs`). -/
def bsslTls13SetAlpnSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, protosPtr, protosLen, ()) m Q _ =>
    if hsPtr = 0#64 ∨ protosPtr = 0#64 ∨ protosLen.toNat < 2 ∨ 32 < protosLen.toNat then
      Q (0#32, ()) m
    else
      ∃ (protosBs : List UInt8),
        protosBs.length = protosLen.toNat ∧
        if validAlpnList protosBs = false then
          BytesReadable ro m protosPtr protosBs ∧ Q (0#32, ()) m
        else
          ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
            (Eq (hs.At hsPtr) ⋆ R) m ∧
            BytesReadableDisj ro R m protosPtr protosBs ∧
            ∀ m', (Eq ((hsSetAlpn hs protosBs).At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical deterministic spec for `cw_gen_keypair(hs, grp)` (RFC 8446 §4.2.8):
- For `grp = 0x0017#16` (`secp256r1`): deterministically computes `(ok, priv', pubP) :=
  cwGenKeypairP256Pure hs.ecdhe_private` (exact `p256KeygenSec1Pure` with `p256ClampPrivate`
  fallback) and preserves every other field of `hs` identically.
- For `grp ≠ 0x0017#16` (`x25519`): deterministically computes `pubX :=
  cwGenKeypairX25519Pure hs.ecdhe_private` (`X25519(priv, 9)`) and returns `1#32`, preserving
  every other field of `hs` identically. -/
def cwGenKeypairSpec : Spec [i64, i16] [i32] :=
  fun (hsPtr, grp, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      if grp = 0x0017#16 then
        let (ok, priv', pubP) := cwGenKeypairP256Pure hs.ecdhe_private
        let hs' := (hs.set_ecdhe_private priv').set_ecdhe_public_p256 pubP
        ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (ok, ()) m'
      else
        let pubX := cwGenKeypairX25519Pure hs.ecdhe_private
        ∀ m', (Eq ((hs.set_ecdhe_public pubX).At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. Exact `ClientHello` Record Builder (`#122`, RFC 8446 §4.1.2 & §5.1) -/

/-- Exact post-`hs` state produced by `bssl_tls13_build_client_hello_rec` before transcript update.
-/
noncomputable def chBuildHsPreTr (hs : SSL_HANDSHAKE) (sidBs : List UInt8)
    (priv' : C0Arr (BitVec 8) 32) (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65) :
    SSL_HANDSHAKE :=
  let hs1 :=
    if hs.hrr_received = 0#8 then
      let h0 := hs.set_legacy_session_id_len (BitVec.ofNat 8 sidBs.length)
      if sidBs.isEmpty then h0
      else h0.set_legacy_session_id (c0ArrSetPrefix h0.legacy_session_id sidBs)
    else hs
  let grp := chRecGroup hs
  let hs2 := hs1.set_selected_group grp
  if grp = 0x0017#16 then (hs2.set_ecdhe_private priv').set_ecdhe_public_p256 pubP
  else hs2.set_ecdhe_public pubX

/-- Canonical deterministic spec for `bssl_tls13_build_client_hello_rec(hs, sess_id, sid_len,
out_rec, out_rec_len, out_cap)` (Audit `#122`, RFC 8446 §4.1.2 & §5.1):
- Rejects null `hs`/`out_rec`/`out_rec_len`, `sid_len > 32`, and (after reading `hs->hrr_received`)
  CH1 `sess_id == nullptr && sid_len > 0` with `0#32` and zero mutation.
- Derives the exact `key_share` public key deterministically from `hs.ecdhe_private` via
  `cwGenKeypairP256Pure` (P-256) or `cwGenKeypairX25519Pure` (X25519).
- Rejects P-256 keygen failure or short `out_cap < recBs.length` with `0#32` without writing
  `out_rec` or `*out_rec_len`.
- On success (`1#32`), writes exact byte-for-byte `buildClientHelloRecBytes` (CH1 `0x0301` vs CH2
  `0x0303`, bound X25519/P-256 `key_share`, SNI/ALPN/cookie extensions), sets `ch_exts_sent_mask`,
  updates `&hs->transcript` via `TranscriptStructMem` (refining `bt.update msgBs`), sets
  `ch1_sent := 1#8`, and writes `*out_rec_len = recBs.length`. -/
def bsslTls13BuildClientHelloRecSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, ()) m Q _ =>
    if hsPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨ 32 < sidLen.toNat then
      Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R0) m ∧
        if hs.hrr_received = 0#8 ∧ sidLen ≠ 0#64 ∧ sessIdPtr = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
            (sidBs trBuf : List UInt8) (outBufCap : Nat)
            (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
            HsPtrValid hsPtr ∧ outBufCap < 2 ^ 64 ∧
            hs.legacy_session_id_len.toNat ≤ 32 ∧ hs.sni_len.toNat ≤ 64 ∧
            hs.alpn_len.toNat ≤ 32 ∧ hs.hrr_cookie_len.toNat ≤ 126 ∧
            sidBs.length = sidLen.toNat ∧
            TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
              (hs.transcript.At (hsPtr + 48#64)) ∧
            TrBufWf hs.transcript bt trBuf ∧
            (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
              region outPtr outBufCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
            (hs.hrr_received = 0#8 → sidLen ≠ 0#64 → BytesReadableDisj ro R m sessIdPtr sidBs) ∧
            let grp := chRecGroup hs
            let effSid :=
              if hs.hrr_received = 0#8 then sidBs
              else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat
            let (p256Ok, priv', pubP) := cwGenKeypairP256Pure hs.ecdhe_private
            let pubX := cwGenKeypairX25519Pure hs.ecdhe_private
            let kpOk : BitVec 32 := if grp = 0x0017#16 then p256Ok else 1#32
            let hsKp := chBuildHsPreTr hs sidBs priv' pubX pubP
            let pub :=
              if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX
            let recBs := buildClientHelloRecBytes hsKp effSid pub
            let msgBs := buildClientHelloMsgBytes hsKp effSid pub
            (recBs.length ≤ outCap.toNat → recBs.length ≤ outBufCap) ∧
            (∀ h, bt.err = false → bt.md? = some h → recBs.length ≤ outCap.toNat →
              m.inter ro.mem = ∅ ∧ bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes h) ∧
            if kpOk = 0#32 ∨ outCap.toNat < recBs.length then
              ∀ m', (Eq (hsKp.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                region outPtr outBufCap ⋆ cell64 outLenPtr oldOutLen ⋆ R) m' →
                Q (0#32, ()) m'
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
                  (Eq (hsErr.At hsPtr) ⋆ TrBufMem tr' trBuf ⋆
                    Eq (recBs.At outPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
                    cell64 outLenPtr oldOutLen ⋆ R) m' → Q (0#32, ()) m'
              else
                let bt' := (bt.update msgBs).2
                ∀ (tr' : SSL_TRANSCRIPT) (trBuf' : List UInt8) m',
                  TranscriptStructMem ro (hsPtr + 48#64) bt' cid?
                    hs.transcript.buffer (tr'.At (hsPtr + 48#64)) →
                  tr'.buffer = hs.transcript.buffer →
                  TrBufWf tr' bt' trBuf' →
                  (bt.md?.isNone →
                    trBuf'.take (bt.buffer.length + msgBs.length) =
                      trBuf.take bt.buffer.length ++ msgBs) →
                  (bt.md?.isSome → trBuf' = trBuf) →
                  let hsFin := (hsMask.set_transcript tr').set_ch1_sent 1#8
                  (Eq (hsFin.At hsPtr) ⋆ TrBufMem tr' trBuf' ⋆
                    Eq (recBs.At outPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 recBs.length) (outBufCap - recBs.length) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 recBs.length) ⋆ R) m' →
                  Q (1#32, ()) m'

/-! ## 4. Handshake Reassembly, Flight-Boundary, & Client `Finished` Sealing (RFC 8446 §4–§5) -/

/-- Canonical deterministic spec for `cw_ensure_hs_buf(hs, out_pt_buf, out_pt_cap)`:
computes exact `ensureHsBufPure hs` with ZERO vacuous hypotheses. -/
def cwEnsureHsBufSpec : Spec [i64, i64, i64] [] :=
  fun (hsPtr, ptBufOutPtr, ptCapOutPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region ptBufOutPtr 8 ⋆ region ptCapOutPtr 8 ⋆ R) m ∧
      let (ptBuf, ptCap, hs') := ensureHsBufPure hs
      ∀ m', (Eq (hs'.At hsPtr) ⋆ cell64 ptBufOutPtr ptBuf ⋆ cell64 ptCapOutPtr ptCap ⋆ R) m' →
        Q () m'

/-- Canonical spec for `cw_is_flight_boundary(prev_st, next_st)` (RFC 8446 §5.1). -/
def cwIsFlightBoundarySpec : Spec [i32, i32] [i8] :=
  fun (prevSt, nextSt, ()) m Q _ =>
    Q (if isFlightBoundary prevSt nextSt then 1#8 else 0#8, ()) m

/-- Optional handshake reassembly buffer memory predicate (`hs_buf != null && hs_buf_cap > 0`). -/
def HsBufMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then Eq (hsBufBs.At hs.hs_buf) else emp

/-- Exact buffered compaction & exit contract of `cw_run_hs_msgs` (RFC 8446 §4):
compacts the `rem := hs.hs_buf_len - pos` trailing partial handshake bytes to the front of
`hs->hs_buf`, sets `hs_buf_len := rem`, `hs_has_unprocessed := (rem > 0 ? 1 : 0)`, writes
`*out_rec_len := finLen`, and returns `1#32`. -/
def cwRunHsBufExitSpec (hsPtr outLenPtr : BitVec 64) (pos : Nat) (finLen : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (hs : SSL_HANDSHAKE) (bufBs : List UInt8) (R : Mem 64 → Prop),
    hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 ∧
    bufBs.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat ∧
    pos ≤ hs.hs_buf_len.toNat ∧ hs.hs_buf_cap.toNat + 16777220 < 2 ^ 64 ∧
    (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At hs.hs_buf) ⋆ region outLenPtr 8 ⋆ R) m ∧
    let rem := hs.hs_buf_len.toNat - pos
    let bufBs' :=
      if 0 < rem ∧ 0 < pos then (bufBs.drop pos).take rem ++ bufBs.drop rem else bufBs
    let hs' :=
      (hs.set_hs_buf_len (BitVec.ofNat 64 rem)).set_hs_has_unprocessed
        (if 0 < rem then 1#8 else 0#8)
    ∀ m', (Eq (hs'.At hsPtr) ⋆ Eq (bufBs'.At hs.hs_buf) ⋆ cell64 outLenPtr finLen ⋆ R) m' →
      Q (1#32, ()) m'

/-- Exact RFC 8446 §5.1 flight-boundary rejection contract of `cw_run_hs_msgs`:
if `prevSt = 7` (`READ_SERVER_FINISHED`, where `bssl_tls13_client_step` already installed
application write keys), switches `write_aead` back to `client_handshake_secret` via
`bsslTls13SetWriteStateSpec ro` so the fatal `UNEXPECTED_MESSAGE (10)` alert is encrypted under
handshake keys; then emits the exact alert via `bsslTls13FailEmitSpec ro`. -/
def cwRunHsFlightRejectSpec (ro : RoState) (hsPtr outPtr outLenPtr : BitVec 64)
    (prevSt : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost) : Prop :=
  let emitAlert : Mem 64 → Prop := fun mA =>
    ∃ (hsA : SSL_HANDSHAKE) (RA : Mem 64 → Prop),
      (Eq (hsA.At hsPtr) ⋆ RA) mA ∧
      let ap : BitVec 8 := if hsA.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
      SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 10#32, outPtr, outLenPtr, ap, ()) mA Q X
  if prevSt = 7#32 then
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧ ProtocolMethodRo ro hs.method ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      SpecBind (bsslTls13SetWriteStateSpec ro)
        (hsPtr, hsPtr + 1608#64, hs.hash_len.setWidth 64, ()) m
        (fun (_, ()) m1 => emitAlert m1) X
  else
    emitAlert m

/-- Exact inductive buffered-mode handshake loop contract of `cw_run_hs_msgs` (RFC 8446 §4 & §5.1):
- parses each 4-byte handshake header `[mtype, len24]` from `hs->hs_buf[pos..)`, rejecting
  `4 + ml > hs_buf_cap` with `ILLEGAL_PARAMETER (47)` via `bsslTls13FailEmitSpec ro` and pausing
  cleanly on partial fragments (`pos + 4 + ml > hs_buf_len`);
- dispatches each complete message directly to `bsslTls13ClientStepSpec ro`;
- zeroes `hs_buf_len` and propagates any `rc ≠ 1` error directly;
- rejects trailing bytes past any key-change flight boundary (`isFlightBoundary`) via
  `cwRunHsFlightRejectSpec ro` (`-10 UNEXPECTED_MESSAGE`, `hs_has_unprocessed := 1`). -/
def cwRunHsBufLoopSpec (ro : RoState) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Nat → BitVec 64 → Mem 64 →
    Post [i32] → XPost → Prop
  | 0, hsPtr, _, outLenPtr, pos, finLen, m, Q, _ =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R0) m ∧
      hs.hs_buf_len.toNat < pos + 4 ∧ pos + 4 < 2 ^ 64 ∧
      cwRunHsBufExitSpec hsPtr outLenPtr pos finLen m Q
  | fuel + 1, hsPtr, outPtr, outLenPtr, pos, finLen, m, Q, X =>
    ∃ (hs : SSL_HANDSHAKE) (bufBs : List UInt8) (R : Mem 64 → Prop),
      hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 ∧
      bufBs.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat ∧
      pos ≤ hs.hs_buf_len.toNat ∧ hs.hs_buf_cap.toNat + 16777220 < 2 ^ 64 ∧
      (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At hs.hs_buf) ⋆ region outLenPtr 8 ⋆ R) m ∧
      if hs.hs_buf_len.toNat < pos + 4 then
        cwRunHsBufExitSpec hsPtr outLenPtr pos finLen m Q
      else
        let ml := (decodeU24BE ((bufBs.drop (pos + 1)).take 3)).getD 0
        if hs.hs_buf_cap.toNat < 4 + ml then
          let hsZ := hs.set_hs_buf_len 0#64
          let ap : BitVec 8 := if hsZ.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
          ∀ m1, (Eq (hsZ.At hsPtr) ⋆ Eq (bufBs.At hs.hs_buf) ⋆ region outLenPtr 8 ⋆ R) m1 →
            SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 47#32, outPtr, outLenPtr, ap, ()) m1 Q X
        else if hs.hs_buf_len.toNat < pos + 4 + ml then
          cwRunHsBufExitSpec hsPtr outLenPtr pos finLen m Q
        else
          m.inter ro.mem = ∅ ∧ ProtocolMethodRo ro hs.method ∧
          ∀ m0, (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At hs.hs_buf) ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 →
            SpecBind (bsslTls13ClientStepSpec ro)
              (hsPtr, hs.hs_buf + BitVec.ofNat 64 pos, BitVec.ofNat 64 (4 + ml),
                outPtr, outLenPtr, ()) m0
              (fun (rc, ()) m1 =>
                ∃ (hs1 : SSL_HANDSHAKE) (R1 : Mem 64 → Prop),
                  (Eq (hs1.At hsPtr) ⋆ R1) m1 ∧
                  if rc ≠ 1#32 then
                    ∀ m2, (Eq ((hs1.set_hs_buf_len 0#64).At hsPtr) ⋆ R1) m2 → Q (rc, ()) m2
                  else
                    ∃ (stepOutLen : BitVec 64) (R1' : Mem 64 → Prop),
                      (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr stepOutLen ⋆ R1') m1 ∧
                      let nextFin := if stepOutLen ≠ 0#64 then stepOutLen else finLen
                      let nextPos := pos + 4 + ml
                      if isFlightBoundary hs.state hs1.state = true ∧
                         nextPos < hs1.hs_buf_len.toNat then
                        let hsU := (hs1.set_hs_buf_len 0#64).set_hs_has_unprocessed 1#8
                        ∀ m2, (Eq (hsU.At hsPtr) ⋆ cell64 outLenPtr stepOutLen ⋆ R1') m2 →
                          cwRunHsFlightRejectSpec ro hsPtr outPtr outLenPtr hs.state m2 Q X
                      else
                        cwRunHsBufLoopSpec ro fuel hsPtr outPtr outLenPtr nextPos nextFin m1 Q X)
              X

/-- Exact inductive direct-mode handshake loop contract of `cw_run_hs_msgs` (when
`hs_buf = 0 ∨ hs_buf_cap = 0`, RFC 8446 §4 & §5.1):
rejects truncated messages (`pos + 4 > hs_len` or `pos + 4 + ml > hs_len`) with `DECODE_ERROR (50)`
via `bsslTls13FailEmitSpec ro`, dispatches every complete message directly to
`bsslTls13ClientStepSpec ro`, enforces `isFlightBoundary` via `cwRunHsFlightRejectSpec ro`, and
writes `*out_rec_len := finLen` on completion. -/
def cwRunHsDirLoopSpec (ro : RoState) :
    Nat → BitVec 64 → BitVec 64 → List UInt8 → BitVec 64 → BitVec 64 → Nat → BitVec 64 →
    Mem 64 → Post [i32] → XPost → Prop
  | 0, _, _, hsBs, _, outLenPtr, pos, finLen, m, Q, _ =>
    hsBs.length ≤ pos ∧ pos < 2 ^ 64 ∧
    ∃ R : Mem 64 → Prop, (region outLenPtr 8 ⋆ R) m ∧
      ∀ m', (cell64 outLenPtr finLen ⋆ R) m' → Q (1#32, ()) m'
  | fuel + 1, hsPtr, hsBytesPtr, hsBs, outPtr, outLenPtr, pos, finLen, m, Q, X =>
    hsBs.length + 16777220 < 2 ^ 64 ∧ pos ≤ hsBs.length ∧
    if hsBs.length ≤ pos then
      ∃ R : Mem 64 → Prop, (region outLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outLenPtr finLen ⋆ R) m' → Q (1#32, ()) m'
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R) m ∧
        let ap : BitVec 8 := if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
        if hsBs.length < pos + 4 then
          SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 50#32, outPtr, outLenPtr, ap, ()) m Q X
        else
          BytesReadable ro m hsBytesPtr hsBs ∧
          let ml := (decodeU24BE ((hsBs.drop (pos + 1)).take 3)).getD 0
          if hsBs.length < pos + 4 + ml then
            SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 50#32, outPtr, outLenPtr, ap, ()) m Q X
          else
            m.inter ro.mem = ∅ ∧ ProtocolMethodRo ro hs.method ∧
            ∀ m0, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m0 →
              SpecBind (bsslTls13ClientStepSpec ro)
                (hsPtr, hsBytesPtr + BitVec.ofNat 64 pos, BitVec.ofNat 64 (4 + ml),
                  outPtr, outLenPtr, ()) m0
                (fun (rc, ()) m1 =>
                  if rc ≠ 1#32 then Q (rc, ()) m1
                  else
                    ∃ (hs1 : SSL_HANDSHAKE) (stepOutLen : BitVec 64) (R1 : Mem 64 → Prop),
                      (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr stepOutLen ⋆ R1) m1 ∧
                      let nextFin := if stepOutLen ≠ 0#64 then stepOutLen else finLen
                      let nextPos := pos + 4 + ml
                      if isFlightBoundary hs.state hs1.state = true ∧
                         nextPos < hsBs.length then
                        let hsU := hs1.set_hs_has_unprocessed 1#8
                        ∀ m2, (Eq (hsU.At hsPtr) ⋆ cell64 outLenPtr stepOutLen ⋆ R1) m2 →
                          cwRunHsFlightRejectSpec ro hsPtr outPtr outLenPtr hs.state m2 Q X
                      else
                        cwRunHsDirLoopSpec ro fuel hsPtr hsBytesPtr hsBs outPtr outLenPtr
                          nextPos nextFin m1 Q X)
                X

/-- Canonical compositional spec for `cw_run_hs_msgs(hs, hs_bytes, hs_len, out_rec, out_rec_len)`
(RFC 8446 §4 & §5.1):
covers BOTH buffered reassembly mode (`hs_buf ≠ 0 ∧ hs_buf_cap > 0`) and direct mode, binding
every single inbound handshake message to `bsslTls13ClientStepSpec ro`, every outbound alert to
`bsslTls13FailEmitSpec ro`, every flight-boundary violation to `-10 UNEXPECTED_MESSAGE` (including
the `prev_st = 7` write-key switch), and every trailing fragment to exact `hs_buf` compaction. -/
def cwRunHsMsgsSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R0) m ∧
      if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then
        hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat ∧
        hs.hs_buf_cap.toNat + 16777220 < 2 ^ 64 ∧
        if hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < hsLen.toNat then
          let ap : BitVec 8 := if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
          SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 47#32, outPtr, outLenPtr, ap, ()) m Q X
        else
          ∃ (hsBufBs hsBs : List UInt8) (R : Mem 64 → Prop),
            hsBufBs.length = hs.hs_buf_cap.toNat ∧ hsBs.length = hsLen.toNat ∧
            (Eq (hs.At hsPtr) ⋆ Eq (hsBufBs.At hs.hs_buf) ⋆ R) m ∧
            (hsLen ≠ 0#64 → BytesReadableDisj ro R m hsBytesPtr hsBs) ∧
            let hsBufBs1 :=
              if hsLen = 0#64 then hsBufBs
              else hsBufBs.take hs.hs_buf_len.toNat ++ hsBs ++
                hsBufBs.drop (hs.hs_buf_len.toNat + hsLen.toNat)
            let hs1 :=
              if hsLen = 0#64 then hs else hs.set_hs_buf_len (hs.hs_buf_len + hsLen)
            ∃ fuel : Nat,
              ∀ m1, (Eq (hs1.At hsPtr) ⋆ Eq (hsBufBs1.At hs.hs_buf) ⋆ R) m1 →
                cwRunHsBufLoopSpec ro fuel hsPtr outPtr outLenPtr 0 0#64 m1 Q X
      else
        ∃ (hsBs : List UInt8) (fuel : Nat),
          hsBs.length = hsLen.toNat ∧
          cwRunHsDirLoopSpec ro fuel hsPtr hsBytesPtr hsBs outPtr outLenPtr 0 0#64 m Q X

/-- Canonical deterministic spec for `cw_seal_client_fin(hs, pt_buf, out_rec, out_rec_len, fin_len)`
(RFC 8446 §4.4.4, §5.2, §7.1, §D.4):
- Copies plaintext client flight `finBs` (`EmptyCert? || ClientFinished`, `≤ 64` B) from
  `out_rec[0..fin_len)` into `pt_buf`, prepends 6-byte `ccsRecordBytes` if `hs.ccs_sent = 0`,
  switches `write_aead` to `client_handshake_secret`, seals exact
  `tls13RecordSeal c hsKeys 0 finBs ssl3RtHandshake 0`, unconditionally zeroes
  `pt_buf[0..fin_len)`, writes exact `*out_rec_len = wireOut.length`, switches `write_aead` to
  `client_traffic_secret_0` (`seq = 0`), wipes all 5 ephemeral buffers (`hsWipeEphemeralFin`),
  sets `in_handshake := 0`, and deterministically returns `1#32`. -/
def cwSealClientFinSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, ptBufPtr, outPtr, outLenPtr, finLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (c : Tls13Cipher)
      (finBs trBuf : List UInt8) (ptCap outCap : Nat) (oldOutLen : BitVec 64)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧
      tlsBothNullReserved ro m ∧
      ptBufPtr ≠ 0#64 ∧ outPtr ≠ 0#64 ∧ outPtr + 6#64 ≠ 0#64 ∧
      ProtocolMethodRo ro hs.method ∧
      EvpAeadCipherRo ro c ∧
      (hs.read_aead.ctx.aead ≠ 0#64 → EvpAeadVtableRo ro hs.read_aead.ctx.aead) ∧
      cipherFromId? (UInt16.ofBitVec hs.cipher_id) = some c ∧
      hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
      hs.key_len = BitVec.ofNat 8 c.keyLen ∧
      finBs.length = finLen.toNat ∧ finBs.length ≤ 64 ∧
      finBs.length ≤ ptCap ∧ ptCap < 2 ^ 64 ∧ outCap < 2 ^ 64 ∧
      let ccsPrefix := if hs.ccs_sent = 0#8 then ccsRecordBytes else []
      let hsSec := (c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen
      let appSec := (c0ArrToByteList hs.client_traffic_secret_0).take c.hash.digestLen
      let hsKeys := deriveTrafficKeys c hsSec
      let appKeys := deriveTrafficKeys c appSec
      let wireOut := ccsPrefix ++ tls13RecordSeal c hsKeys 0 finBs ssl3RtHandshake 0
      wireOut.length ≤ outCap ∧
      TrBufWf hs.transcript bt trBuf ∧
      trBuf.length < 2 ^ 64 ∧
      (hs.transcript.buffer ≠ 0#64 → hs.transcript.buffer_len.toNat ≤ trBuf.length) ∧
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        region ptBufPtr ptCap ⋆
        Eq (finBs.At outPtr) ⋆
        region (outPtr + finLen) (outCap - finLen.toNat) ⋆
        cell64 outLenPtr oldOutLen ⋆ R) m ∧
      m.inter ro.mem = ∅ ∧
      let hsCcs := if hs.ccs_sent = 0#8 then hs.set_ccs_sent 1#8 else hs
      ∀ (hs' : SSL_HANDSHAKE) m',
        SslAeadMatches ro hs'.write_aead (some (c, appKeys)) →
        hs'.write_aead.seq = 0#64 →
        hs' = hsWipeEphemeralFin
          ((hsCcs.set_write_aead hs'.write_aead).set_write_traffic_secret
            (c0ArrSetPrefix hs.write_traffic_secret appSec)) →
        (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
          Eq ((List.replicate finBs.length 0).At ptBufPtr) ⋆
          region (ptBufPtr + finLen) (ptCap - finBs.length) ⋆
          Eq (wireOut.At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 wireOut.length) (outCap - wireOut.length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 wireOut.length) ⋆ R) m' →
        Q (1#32, ()) m'

/-! ## 5. Unified Client Record Receiver & Streaming Feed (`#123, #127`, RFC 8446 §5–§6) -/

/-- Non-overlapping workspace memory footprint owned by `bssl_tls13_client_recv_record`
(`work_buf` plaintext buffer of actual mapped size `ptMemCap` & `hs_buf` reassembly buffer),
invariant before and after `cw_ensure_hs_buf` splits `work_buf`. -/
def ClientWorkMem (hs : SSL_HANDSHAKE) (ptMemCap : Nat) (hsBufBs : List UInt8) :
    Mem 64 → Prop :=
  let (ptBuf, _, hs1) := ensureHsBufPure hs
  (if ptBuf = 0#64 then emp else region ptBuf ptMemCap) ⋆
  (if hs1.hs_buf ≠ 0#64 ∧ hs1.hs_buf_cap ≠ 0#64 then Eq (hsBufBs.At hs1.hs_buf) else emp)

/-- Capacity invariant ensuring `ptMemCap` covers every decrypted plaintext (`≤ 16385`) and
`ClientFinished` staging buffer (`≤ 64`) reachable under `cw_ensure_hs_buf`. -/
def ClientWorkWf (hs : SSL_HANDSHAKE) (ptMemCap : Nat) (hsBufBs : List UInt8) : Prop :=
  let (ptBuf, _, hs1) := ensureHsBufPure hs
  (ptBuf ≠ 0#64 → min hs.work_cap.toNat 16385 ≤ ptMemCap ∧ 64 ≤ ptMemCap) ∧
  (hs1.hs_buf ≠ 0#64 ∧ hs1.hs_buf_cap ≠ 0#64 →
    hsBufBs.length = hs1.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs1.hs_buf_cap.toNat ∧
    hs1.hs_buf_cap.toNat + 16777220 < 2 ^ 64)

/-- Exact post-`cw_run_hs_msgs` continuation of `bssl_tls13_client_recv_record`
(RFC 8446 §4.1.2, §4.1.4, §4.4.4, §5.1–§5.2, §D.4):
- On HRR transition (`wasHrr = 0 ∧ hs.hrr_received ≠ 0 ∧ hs.state = 2 ∧ *out_rec_len = 0`):
  prepends 6-byte `ccsRecordBytes` (setting `hs.ccs_sent := 1`) if `hs.ccs_sent = 0`, invokes
  `bsslTls13BuildClientHelloRecSpec ro` for CH2 (`0x0303` record version, deterministic
  X25519/P-256 `key_share`, HRR `cookie`), setting `*out_rec_len := ccsOff + ch2Len` on `1#32` or
  emitting exact `INTERNAL_ERROR (80)` via `bsslTls13FailEmitSpec ro` on `0#32`.
- On `ServerFinished` completion (`hs.state = 14 ∧ 0 < *out_rec_len ≤ 64`): zeroes `*out_rec_len`
  and delegates to `cwSealClientFinSpec ro`, emitting exact `CCS? || Seal(EmptyCert? || Finished)`
  and wiping all 5 ephemeral buffers.
- Otherwise (normal `ServerHello`, `EE`, `CR`, `Cert`, `CV`, or partial fragment): returns `1#32`
  with `*out_rec_len` untouched (`0#64`). -/
def clientRecvPostHsSpec (ro : RoState) (hsPtr ptBuf outPtr outLenPtr : BitVec 64)
    (wasHrr : BitVec 8) (m : Mem 64) (Q : Post [i32]) (X : XPost) : Prop :=
  ∃ (hs2 : SSL_HANDSHAKE) (outLen2 : BitVec 64) (R2 : Mem 64 → Prop),
    (Eq (hs2.At hsPtr) ⋆ cell64 outLenPtr outLen2 ⋆ R2) m ∧
    if wasHrr = 0#8 ∧ hs2.hrr_received ≠ 0#8 ∧ hs2.state = 2#32 ∧ outLen2 = 0#64 then
      let cap : BitVec 64 := if 512#64 < hs2.work_cap then hs2.work_cap else 512#64
      let runCh2 : SSL_HANDSHAKE → BitVec 64 → Mem 64 → Prop := fun hsC ccsOff mC =>
        ∀ (pCh2Len : BitVec 64) (mS : Mem 64),
          (Eq mC ⋆ cell64 pCh2Len 0#64) mS →
          (mC.inter ro.mem = ∅ → mS.inter ro.mem = ∅) →
          (tlsBothNullReserved ro mC → tlsBothNullReserved ro mS ∧ pCh2Len ≠ 0#64) →
          SpecFrameBind ro (bsslTls13BuildClientHelloRecSpec ro)
            (hsPtr, hsPtr + 2280#64, hsC.legacy_session_id_len.setWidth 64,
              outPtr + ccsOff, pCh2Len, cap - ccsOff, ()) mS
            (fun (ok, ()) m1 =>
              ∃ (ch2Len : BitVec 64) (m1' : Mem 64),
                (Eq m1' ⋆ cell64 pCh2Len ch2Len) m1 ∧
                if ok = 0#32 then
                  SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                    (hsPtr, 80#32, outPtr, outLenPtr, 1#8, ()) m1' Q X
                else
                  ∃ R1 : Mem 64 → Prop, (region outLenPtr 8 ⋆ R1) m1' ∧
                    ∀ m2, (cell64 outLenPtr (ccsOff + ch2Len) ⋆ R1) m2 → Q (1#32, ()) m2) X
      if hs2.ccs_sent = 0#8 then
        ∃ R2' : Mem 64 → Prop,
          (Eq (hs2.At hsPtr) ⋆ region outPtr 6 ⋆ cell64 outLenPtr 0#64 ⋆ R2') m ∧
          ∀ mC,
            (Eq ((hs2.set_ccs_sent 1#8).At hsPtr) ⋆ Eq (ccsRecordBytes.At outPtr) ⋆
              cell64 outLenPtr 0#64 ⋆ R2') mC →
            runCh2 (hs2.set_ccs_sent 1#8) 6#64 mC
      else
        runCh2 hs2 0#64 m
    else if hs2.state = 14#32 ∧ 0 < outLen2.toNat ∧ outLen2.toNat ≤ 64 then
      ∀ m3, (Eq (hs2.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R2) m3 →
        SpecFrameBind ro (cwSealClientFinSpec ro)
          (hsPtr, ptBuf, outPtr, outLenPtr, outLen2, ()) m3 Q X
    else
      Q (1#32, ()) m

/-- Canonical unified, byte-exact spec for `bssl_tls13_client_recv_record(hs, rec, rec_len,
out_rec, out_rec_len)` (Audit `#123`, RFC 8446 §4–§6 & §D.4):
1. Zeroes `*out_rec_len := 0`; dead guard (`dead ≠ 0 ∨ state = 255` → `wait := 0`, `-80`).
2. Record framing guard (`rec = null ∨ rec_len < 5 ∨ 5 + u16(rec[3..5)) ≠ rec_len` →
   `bsslTls13FailEmitSpec ro` with `DECODE_ERROR 50`).
3. Middlebox ChangeCipherSpec (`rec[0] = 20`, RFC 8446 §D.4): bad major version → `fail_emit 70`;
   allowed single CCS below cap `32` → `2#32` (`*out_rec_len = 0`); else → `fail_emit 10`.
4. Deterministic workspace split via `ensureHsBufPure hs`.
5. Plaintext states (`state ∈ {0, 2}`, RFC 8446 §5.1): version `0x03` (`-70`), overflow `> 16384`
   (`-22`), alerts (`bsslTls13ProcessAlertSpec ro` + `close_notify` → `cwFailSpec ro 10`),
   unexpected ctype (`-10`), empty handshake cap `32` (`2#32` / `-10`), else `cwRunHsMsgsSpec ro`
   → `clientRecvPostHsSpec ro` (HRR CH2 or `1#32` with `*out_rec_len = 0`).
6. Encrypted states (`state ∉ {0, 2}`, RFC 8446 §5.2–§5.3): `pt_buf` capacity (`-22`), explicit
   record-header / `read_aead = null` (`-80`) / `wireLen < 16` (`-20`) / `bsslOpenOutcome` checks
   (ZERO `rdAead? = none` vacuity!), decrypted alert (`bsslTls13ProcessAlertSpec ro` + `pt_buf`
   wipe + `close_notify` → `cwFailSpec ro 10`), unexpected inner ctype (`pt_buf` wipe +
   `fail_emit 10`), else `cwRunHsMsgsSpec ro` → `clientRecvPostHsSpec ro` (`cwSealClientFinSpec ro`
   emitting exact `CCS? || Seal(EmptyCert? || ClientFinished)` or `1#32`). -/
def bsslTls13ClientRecvRecordSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
      ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
        if hs.dead ≠ 0#8 ∨ hs.state = 255#32 then
          ∀ m2, (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
            Q (-80#32, ()) m2
        else
          let allowPlain : BitVec 8 := if hs.state = 0#32 ∨ hs.state = 2#32 then 1#8 else 0#8
          if recPtr = 0#64 ∨ recLen.toNat < 5 then
            SpecBind (bsslTls13FailEmitSpec ro)
              (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
          else
            ∃ recBs : List UInt8,
              recBs.length = recLen.toNat ∧ BytesReadableDisj ro R0 m1 recPtr recBs ∧
              match recBs with
              | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
                let recBody := b3.toNat * 256 + b4.toNat
                if 5 + recBody ≠ recLen.toNat then
                  SpecBind (bsslTls13FailEmitSpec ro)
                    (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
                else if b0 = ssl3RtChangeCipherSpec then
                  if b1 ≠ 0x03 then
                    SpecBind (bsslTls13FailEmitSpec ro)
                      (hsPtr, 70#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
                  else if hs.state ≠ 14#32 ∧ ¬(hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
                          recBody = 1 ∧ rest.getD 0 0 = 1 ∧
                          hs.empty_record_count.toNat < 32 then
                    let c1 := hs.empty_record_count + 1#8
                    let hsC := (hs.set_empty_record_count c1).set_consec_ccs_count c1
                    ∀ m2, (Eq (hsC.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 → Q (2#32, ()) m2
                  else
                    SpecBind (bsslTls13FailEmitSpec ro)
                      (hsPtr, 10#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X
                else
                  let (ptBuf, ptCap, hs1) := ensureHsBufPure hs
                  ∀ m2, (Eq (hs1.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m2 →
                    if allowPlain ≠ 0#8 then
                      if b1 ≠ 0x03 then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 70#32, outPtr, outLenPtr, 1#8, ()) m2 Q X
                      else if 16384 < recBody then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 22#32, outPtr, outLenPtr, 1#8, ()) m2 Q X
                      else if b0 = ssl3RtAlert then
                        SpecFrameBind ro (bsslTls13ProcessAlertSpec ro)
                          (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, 1#8,
                            ()) m2
                          (fun (arc, ()) m3 =>
                            if arc = 0#32 then
                              SpecFrameBind ro (cwFailSpec ro) (hsPtr, 10#32, ()) m3 Q X
                            else Q (arc, ()) m3) X
                      else if b0 ≠ ssl3RtHandshake then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 10#32, outPtr, outLenPtr, 1#8, ()) m2 Q X
                      else if recBody = 0 then
                        let c1 := hs1.empty_record_count + 1#8
                        let hsE := hs1.set_empty_record_count c1
                        ∀ m3, (Eq (hsE.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m3 →
                          if 32 < c1.toNat then
                            SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                              (hsPtr, 10#32, outPtr, outLenPtr, 1#8, ()) m3 Q X
                          else Q (2#32, ()) m3
                      else
                        let hsClr :=
                          ((hs1.set_empty_record_count 0#8).set_warning_alert_count
                            0#8).set_consec_ccs_count 0#8
                        ∀ m3, (Eq (hsClr.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m3 →
                          SpecFrameBind ro (cwRunHsMsgsSpec ro)
                            (hsPtr, recPtr + 5#64, BitVec.ofNat 64 recBody, outPtr, outLenPtr, ())
                            m3
                            (fun (mrc, ()) m4 =>
                              if mrc ≠ 1#32 then Q (mrc, ()) m4
                              else clientRecvPostHsSpec ro hsPtr ptBuf outPtr outLenPtr
                                hs.hrr_received m4 Q X) X
                    else
                      if ptBuf = 0#64 ∨ ptCap.toNat < recBody + 8 then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 22#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
                      else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 70#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
                      else if bsslMaxEncryptedLen < recBody then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 22#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
                      else if hsPtr + 296#64 = 0#64 ∨ hs1.read_aead.ctx.aead = 0#64 ∨
                              hs1.read_aead.seq + 1#64 = 0#64 then
                        SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                          (hsPtr, 80#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
                      else
                        tlsBothNullReserved ro m2 ∧
                        if recBody < 16 then
                          SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                            (hsPtr, 20#32, outPtr, outLenPtr, 0#8, ()) m2 Q X
                        else
                          ∃ (c : Tls13Cipher) (rdKeys : Tls13TrafficKeys)
                            (R_open : Mem 64 → Prop),
                            SslAeadCtxInv ro hs1.read_aead c rdKeys
                              (UInt64.ofBitVec hs1.read_aead.seq) ∧
                            m2.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs1.read_aead.ctx.aead ∧
                            (Eq (hs1.At hsPtr) ⋆
                              Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open) m2 ∧
                            match bsslOpenOutcome c rdKeys (UInt64.ofBitVec hs1.read_aead.seq)
                                (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
                            | .err al =>
                              SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                                (hsPtr, BitVec.ofNat 32 al.toNat, outPtr, outLenPtr, 0#8, ())
                                m2 Q X
                            | .ok content ctype =>
                              ∃ (R_pt : Mem 64 → Prop),
                                (Eq (hs1.At hsPtr) ⋆ region ptBuf content.length ⋆
                                  cell64 outLenPtr 0#64 ⋆ R_pt) m2 ∧
                                let hsSeq := hs1.set_read_aead
                                  (hs1.read_aead.set_seq (hs1.read_aead.seq + 1#64))
                                if ctype = ssl3RtAlert then
                                  ∀ m3,
                                    (Eq (hsSeq.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆
                                      cell64 outLenPtr 0#64 ⋆ R_pt) m3 →
                                    SpecFrameBind ro (bsslTls13ProcessAlertSpec ro)
                                      (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr,
                                        outLenPtr, 0#8, ()) m3
                                      (fun (arc, ()) m4 =>
                                        ∃ Rz : Mem 64 → Prop,
                                          (region ptBuf content.length ⋆ Rz) m4 ∧
                                          ∀ m5,
                                            (Eq ((List.replicate content.length 0).At ptBuf) ⋆ Rz)
                                              m5 →
                                            if arc = 0#32 then
                                              SpecFrameBind ro (cwFailSpec ro)
                                                (hsPtr, 10#32, ()) m5 Q X
                                            else Q (arc, ()) m5) X
                                else if ctype ≠ ssl3RtHandshake then
                                  ∀ m3,
                                    (Eq (hsSeq.At hsPtr) ⋆
                                      Eq ((List.replicate content.length 0).At ptBuf) ⋆
                                      cell64 outLenPtr 0#64 ⋆ R_pt) m3 →
                                    SpecFrameBind ro (bsslTls13FailEmitSpec ro)
                                      (hsPtr, 10#32, outPtr, outLenPtr, 0#8, ()) m3 Q X
                                else
                                  let hsClr :=
                                    ((hsSeq.set_empty_record_count 0#8).set_warning_alert_count
                                      0#8).set_consec_ccs_count 0#8
                                  ∀ m3,
                                    (Eq (hsClr.At hsPtr) ⋆ Eq (content.At ptBuf) ⋆
                                      cell64 outLenPtr 0#64 ⋆ R_pt) m3 →
                                    SpecFrameBind ro (cwRunHsMsgsSpec ro)
                                      (hsPtr, ptBuf, BitVec.ofNat 64 content.length, outPtr,
                                        outLenPtr, ()) m3
                                      (fun (mrc, ()) m4 =>
                                        if mrc ≠ 1#32 then Q (mrc, ()) m4
                                        else clientRecvPostHsSpec ro hsPtr ptBuf outPtr outLenPtr
                                          hs.hrr_received m4 Q X) X
              | _ => False

/-- Exact inductive record-by-record streaming loop contract of `bssl_tls13_client_feed_bytes`
(RFC 8446 §5.1):
- pauses cleanly (`*out_rec_len := totalOut`, `1#32`) when `read_buf_len < 5`, `state = 14`, or
  the front record is incomplete (`5 + rbody > read_buf_len`);
- on oversized record body (`rbody > 16704`): emits `RECORD_OVERFLOW (22)` alert at
  `adst := (outPtr ≠ 0 ∧ totalOut + 64 ≤ outCap) ? outPtr + totalOut : 0` via
  `bsslTls13FailEmitSpec ro` (never clobbering earlier records in `outPtr[0..totalOut)`), updates
  `totalOut`, writes `*out_rec_len := totalOut'`, and returns `arc` (`-22`);
- on each complete record (`5 + rbody ≤ read_buf_len`): dispatches to
  `bsslTls13ClientRecvRecordSpec ro` at `dst := (outPtr ≠ 0 ∧ totalOut + 512 ≤ outCap) ?
  outPtr + totalOut : 0`, compacts the exact remaining bytes `rbBs2` into `hs->read_buf[0..rem)`
  setting `hs->read_buf_len := rem`, accumulates `totalOut'`, and on `rc < 0` writes
  `*out_rec_len := totalOut'` and returns `rc`, else recurses on `fuel`. -/
def clientFeedLoopSpec (ro : RoState) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
    Mem 64 → Post [i32] → XPost → Prop
  | 0, hsPtr, _, outLenPtr, _, totalOut, m, Q, _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R) m ∧
      (hs.read_buf_len.toNat < 5 ∨ hs.state = 14#32) ∧
      ∀ m', (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr totalOut ⋆ R) m' → Q (1#32, ()) m'
  | fuel + 1, hsPtr, outPtr, outLenPtr, outCap, totalOut, m, Q, X =>
    ∃ (hs : SSL_HANDSHAKE) (rbBs : List UInt8) (R : Mem 64 → Prop),
      hs.read_buf ≠ 0#64 ∧ 5 ≤ hs.read_buf_cap.toNat ∧
      rbBs.length = hs.read_buf_cap.toNat ∧ hs.read_buf_len.toNat ≤ hs.read_buf_cap.toNat ∧
      outCap.toNat + 512 < 2 ^ 64 ∧ totalOut.toNat ≤ outCap.toNat ∧
      (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆ region outLenPtr 8 ⋆ R) m ∧
      if hs.read_buf_len.toNat < 5 ∨ hs.state = 14#32 then
        ∀ m', (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆
          cell64 outLenPtr totalOut ⋆ R) m' → Q (1#32, ()) m'
      else
        let rbody := (decodeU16BE ((rbBs.drop 3).take 2)).getD 0
        if bsslMaxEncryptedLen < rbody then
          let ap : BitVec 8 := if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
          let adst : BitVec 64 :=
            if outPtr ≠ 0#64 ∧ totalOut.toNat + 64 ≤ outCap.toNat then outPtr + totalOut
            else 0#64
          ∀ (pStep : BitVec 64) (mS : Mem 64) (X' : XPost),
            (Eq m ⋆ cell64 pStep 0#64) mS →
            (m.inter ro.mem = ∅ → mS.inter ro.mem = ∅) →
            (tlsBothNullReserved ro m → tlsBothNullReserved ro mS ∧ pStep ≠ 0#64) →
            SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 22#32, adst, pStep, ap, ()) mS
              (fun (arc, ()) m1 =>
                ∃ (stepLen : BitVec 64) (m1' : Mem 64),
                  (Eq m1' ⋆ cell64 pStep stepLen) m1 ∧
                  ∃ R1 : Mem 64 → Prop, (region outLenPtr 8 ⋆ R1) m1' ∧
                  let totalOut' :=
                    if totalOut + stepLen ≤ outCap then totalOut + stepLen else totalOut
                  ∀ m2, (cell64 outLenPtr totalOut' ⋆ R1) m2 → Q (arc, ()) m2) X'
        else
          let rlen := 5 + rbody
          if hs.read_buf_len.toNat < rlen then
            ∀ m', (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆
              cell64 outLenPtr totalOut ⋆ R) m' → Q (1#32, ()) m'
          else
            let dst : BitVec 64 :=
              if outPtr ≠ 0#64 ∧ totalOut.toNat + 512 ≤ outCap.toNat then outPtr + totalOut
              else 0#64
            ∀ (pStep : BitVec 64) (mS : Mem 64) (X' : XPost),
              (Eq m ⋆ cell64 pStep 0#64) mS →
              (m.inter ro.mem = ∅ → mS.inter ro.mem = ∅) →
              (tlsBothNullReserved ro m → tlsBothNullReserved ro mS ∧ pStep ≠ 0#64) →
              SpecBind (bsslTls13ClientRecvRecordSpec ro)
                (hsPtr, hs.read_buf, BitVec.ofNat 64 rlen, dst, pStep, ()) mS
                (fun (rc, ()) m1 =>
                  ∃ (stepLen : BitVec 64) (m1' : Mem 64),
                    (Eq m1' ⋆ cell64 pStep stepLen) m1 ∧
                    ∃ (hs1 : SSL_HANDSHAKE) (rbBs1 : List UInt8) (R1 : Mem 64 → Prop),
                      hs1.read_buf = hs.read_buf ∧ hs1.read_buf_cap = hs.read_buf_cap ∧
                      rbBs1.length = hs.read_buf_cap.toNat ∧
                      rlen ≤ hs1.read_buf_len.toNat ∧
                      hs1.read_buf_len.toNat ≤ hs.read_buf_cap.toNat ∧
                      (Eq (hs1.At hsPtr) ⋆ Eq (rbBs1.At hs.read_buf) ⋆
                        region outLenPtr 8 ⋆ R1) m1' ∧
                      let rem := hs1.read_buf_len.toNat - rlen
                      let rbBs2 :=
                        if 0 < rem then (rbBs1.drop rlen).take rem ++ rbBs1.drop rem
                        else rbBs1
                      let hs2 := hs1.set_read_buf_len (BitVec.ofNat 64 rem)
                      let totalOut' :=
                        if totalOut + stepLen ≤ outCap then totalOut + stepLen else totalOut
                      ∀ m2,
                        (Eq (hs2.At hsPtr) ⋆ Eq (rbBs2.At hs.read_buf) ⋆
                          region outLenPtr 8 ⋆ R1) m2 →
                        if rc.toInt < 0 then
                          ∀ m3,
                            (Eq (hs2.At hsPtr) ⋆ Eq (rbBs2.At hs.read_buf) ⋆
                              cell64 outLenPtr totalOut' ⋆ R1) m3 → Q (rc, ()) m3
                        else
                          clientFeedLoopSpec ro fuel hsPtr outPtr outLenPtr outCap totalOut'
                            m2 Q X) X'

/-- Canonical unified, byte-exact streaming spec for `bssl_tls13_client_feed_bytes(hs, data,
data_len, out_rec, out_rec_len, out_cap)` (Audit `#127`, RFC 8446 §5.1):
- Zeroes `*out_rec_len := 0` whenever `out_rec_len ≠ null`.
- Rejects null `hs`/`out_rec_len`, dead state, null `read_buf`, or `read_buf_cap < 5` with `-80`.
- Rejects `read_buf` overflow (`data_len > read_buf_cap - read_buf_len`) with exact
  `bsslTls13FailEmitSpec ro` (`RECORD_OVERFLOW 22`).
- Appends `data[0..data_len)` into `hs->read_buf` (accepting RAM or `.rodata` `data`).
- Executes exact record-by-record `clientFeedLoopSpec ro`, covering every consumed record, every
  leftover byte compacted in `read_buf`, every concatenated outbound wire record, and exact
  `rbody > 16704` alert emission at `out_rec + total_out` (with `64`-byte headroom). -/
def bsslTls13ClientFeedBytesSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X =>
    if hsPtr = 0#64 then
      if outLenPtr = 0#64 then Q (-80#32, ()) m
      else
        ∃ R : Mem 64 → Prop, (region outLenPtr 8 ⋆ R) m ∧
          ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m'
    else if outLenPtr = 0#64 then
      ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ R0) m ∧ Q (-80#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
        ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
          if hs.dead ≠ 0#8 ∨ hs.state = 255#32 ∨ hs.read_buf = 0#64 ∨
             hs.read_buf_cap.toNat < 5 then
            Q (-80#32, ()) m1
          else
            hs.read_buf_len.toNat ≤ hs.read_buf_cap.toNat ∧
            if hs.read_buf_cap.toNat - hs.read_buf_len.toNat < dataLen.toNat then
              let ap : BitVec 8 := if hs.write_aead.ctx.aead = 0#64 then 1#8 else 0#8
              SpecBind (bsslTls13FailEmitSpec ro) (hsPtr, 22#32, outPtr, outLenPtr, ap, ()) m1 Q X
            else
              ∃ (rbBs dataBs : List UInt8) (R : Mem 64 → Prop),
                rbBs.length = hs.read_buf_cap.toNat ∧
                (dataPtr ≠ 0#64 → dataBs.length = dataLen.toNat) ∧
                (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m1 ∧
                (dataLen ≠ 0#64 → dataPtr ≠ 0#64 → BytesReadableDisj ro R m1 dataPtr dataBs) ∧
                let rbBs0 :=
                  if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then
                    rbBs.take hs.read_buf_len.toNat ++ dataBs ++
                      rbBs.drop (hs.read_buf_len.toNat + dataLen.toNat)
                  else rbBs
                let hs0 :=
                  if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then
                    hs.set_read_buf_len (hs.read_buf_len + dataLen)
                  else hs
                ∃ fuel : Nat,
                  ∀ mA,
                    (Eq (hs0.At hsPtr) ⋆ Eq (rbBs0.At hs.read_buf) ⋆
                      cell64 outLenPtr 0#64 ⋆ R) mA →
                    clientFeedLoopSpec ro fuel hsPtr outPtr outLenPtr outCap 0#64 mA Q X

/-! ## 6. Canonical `12`-Row `SpecEntry` Table (`Src.Ssl.HandshakeClient`) -/

/-- Canonical `12`-row `SpecEntry` table matching `Src.Ssl.HandshakeClient` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"cw_write_u16_be", [i64, i16], [], cwWriteU16BeSpec, true⟩
  , ⟨"cw_write_u24_be", [i64, i64], [], cwWriteU24BeSpec, true⟩
  , ⟨"bssl_tls13_set_sni", [i64, i64, i64], [i32], bsslTls13SetSniSpec ro, true⟩
  , ⟨"bssl_tls13_set_alpn", [i64, i64, i64], [i32], bsslTls13SetAlpnSpec ro, true⟩
  , ⟨"cw_gen_keypair", [i64, i16], [i32], cwGenKeypairSpec, true⟩
  , ⟨"bssl_tls13_build_client_hello_rec",
      [i64, i64, i64, i64, i64, i64], [i32], bsslTls13BuildClientHelloRecSpec ro, true⟩
  , ⟨"cw_ensure_hs_buf", [i64, i64, i64], [], cwEnsureHsBufSpec, true⟩
  , ⟨"cw_is_flight_boundary", [i32, i32], [i8], cwIsFlightBoundarySpec, true⟩
  , ⟨"cw_run_hs_msgs", [i64, i64, i64, i64, i64], [i32], cwRunHsMsgsSpec ro, true⟩
  , ⟨"cw_seal_client_fin", [i64, i64, i64, i64, i64], [i32], cwSealClientFinSpec ro, true⟩
  , ⟨"bssl_tls13_client_recv_record",
      [i64, i64, i64, i64, i64], [i32], bsslTls13ClientRecvRecordSpec ro, true⟩
  , ⟨"bssl_tls13_client_feed_bytes",
      [i64, i64, i64, i64, i64, i64], [i32], bsslTls13ClientFeedBytesSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
