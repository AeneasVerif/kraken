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
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical BoringSSL Client Wire Framing & `ClientHello` Specs (`Spec.Ssl.HandshakeClient`)

Pure `[P-Spec]` canonical specifications (`0` theorems, `0` `meta import`, `0` `Proof.*` imports)
for all `12` C++0 functions in `Src/Ssl/HandshakeClient.lean` (mirroring upstream
`ssl/handshake_client.cc` and `ssl/tls_record.cc`):
1. Endian writers (`cwWriteU16BeSpec`, `cwWriteU24BeSpec`), SNI & ALPN configuration
   (`bsslTls13SetSniSpec`, `bsslTls13SetAlpnSpec` — Audit `#118–#119`), and keypair generation
   (`cwGenKeypairSpec`).
2. Exact byte-for-byte `ClientHello` record builder (`bsslTls13BuildClientHelloRecSpec` — Audit
   `#122`, covering null/`sid_len > 32`/`sess_id == null && sid_len > 0`/short-`out_cap` rejection,
   CH1 `0x0301` vs CH2 `0x0303`, X25519 + P-256, SNI/ALPN/cookie extensions, transcript update).
3. Deterministic `cwEnsureHsBufSpec` (eliminating legacy vacuous `hEnsPt`), flight-boundary guard
   `cwIsFlightBoundarySpec`, handshake reassembly & dispatch `cwRunHsMsgsSpec`, and post-Finished
   sealing + 5-buffer ephemeral zeroization `cwSealClientFinSpec`.
4. Unified, non-vacuous `bsslTls13ClientRecvRecordSpec` (Audit `#123`) covering ALL paths (dead,
   null/short/framing, CCS policy, plaintext alerts/empty/HS, encrypted open/alerts/HS, HRR CH2
   emission, and ClientFinished sealing) and exact streaming record-framing
   `bsslTls13ClientFeedBytesSpec` (Audit `#127`, with `512`-byte `out_cap` headroom check).
5. Canonical `12`-row `specs` table matching `Src.Ssl.HandshakeClient` 1-to-1.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, Zeroization Models, & Wire Encoders -/

/-- Overwrite the first `bs.length` bytes of `xs : C0Arr (BitVec 8) n` with `bs`. -/
def c0ArrSetPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8) :
    C0Arr (BitVec 8) n :=
  c0ArrFromBytes (c0ScalarFromBytes 8) 1 n (bs ++ (c0ArrToByteList xs).drop bs.length)

/-- Read-only byte slice `bs` at `p` disjoint from the mutated heap footprint: either present
inside the caller frame `R`, or in `.rodata` `ro.mem` disjoint from mutable memory `m`. -/
def BytesReadableDisj (ro : RoState) (R : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Zeroed `SSL_AEAD_CTX` matching `rec_zero_aead_ctx` / `bssl_aead_ctx_cleanup` while preserving
the 7-byte trailing alignment padding inside `EVP_AEAD_CTX`. -/
def aeadCtxZeroFrom (actx : SSL_AEAD_CTX) : SSL_AEAD_CTX :=
  { actx with
    cipher_id := 0#16
    version := 0#16
    secret_len := 0#8
    fixed_nonce_len := 0#8
    variable_nonce_len := 0#8
    xor_fixed_nonce := 0#8
    seq := 0#64
    ctx := { actx.ctx with
      aead := 0#64
      state := ⟨List.replicate 70 0#64, List.length_replicate⟩
      tag_len := 0#8 }
    fixed_nonce := c0ArrZero 12
    _pad0 := 0#32 }

/-- Zeroed `bssl_hash_ctx_u` (`208` zero bytes). -/
def hashCtxZero : bssl_hash_ctx_u :=
  { _bytes := 0#1664 }

/-- Exact post-state of `bssl_tls13_fail_closed(hs, alert)`: absorbing dead state, alert, all `19`
secret/ECDHE/cookie/P-256/transcript-hash buffers wiped, transcript reset, and both AEAD contexts
cleaned up. -/
def hsFailClosed (hs : SSL_HANDSHAKE) (alert : BitVec 32) : SSL_HANDSHAKE :=
  { hs with
    state := 255#32
    wait := 0#32
    dead := 1#8
    last_alert := alert
    secret := c0ArrZero 48
    early_traffic_secret := c0ArrZero 48
    client_handshake_secret := c0ArrZero 48
    server_handshake_secret := c0ArrZero 48
    client_traffic_secret_0 := c0ArrZero 48
    server_traffic_secret_0 := c0ArrZero 48
    exporter_secret := c0ArrZero 48
    resumption_master_secret := c0ArrZero 48
    read_traffic_secret := c0ArrZero 48
    write_traffic_secret := c0ArrZero 48
    expected_verify_data := c0ArrZero 48
    ecdhe_private := c0ArrZero 32
    ecdhe_public := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    peer_pubkey := c0ArrZero 32
    hrr_cookie := c0ArrZero 126
    hrr_cookie_len := 0#16
    ecdhe_public_p256 := c0ArrZero 65
    peer_ecdhe_p256 := c0ArrZero 65
    transcript := { hs.transcript with
      hash := hashCtxZero
      buffer_len := 0#64
      md := 0#64
      error := 1#32 }
    read_aead := aeadCtxZeroFrom hs.read_aead
    write_aead := aeadCtxZeroFrom hs.write_aead }

/-- Exact 5-buffer post-Finished ephemeral zeroization & `in_handshake := 0` (`cw_seal_client_fin`).
-/
def hsWipeEphemeralFin (hs : SSL_HANDSHAKE) : SSL_HANDSHAKE :=
  { hs with
    secret := c0ArrZero 48
    client_handshake_secret := c0ArrZero 48
    server_handshake_secret := c0ArrZero 48
    ecdhe_private := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    in_handshake := 0#8 }

/-- Canonical 6-byte middlebox compatibility ChangeCipherSpec record `[20, 3, 3, 0, 1, 1]`. -/
def ccsRecordBytes : List UInt8 :=
  [20, 0x03, 0x03, 0, 1, 1]

/-- Canonical 7-byte plaintext TLS 1.3 fatal alert record `[21, 3, 3, 0, 2, 2, alert & 0xff]`. -/
def plainFatalAlertBytes (alert : BitVec 32) : List UInt8 :=
  [21, 0x03, 0x03, 0, 2, 2, UInt8.ofNat (alert.toNat % 256)]

/-- Pure SNI update preserving every unmodified field of `SSL_HANDSHAKE`. -/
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

/-- Pure ALPN update preserving every unmodified field of `SSL_HANDSHAKE`. -/
noncomputable def hsSetAlpn (hs : SSL_HANDSHAKE) (protosBs : List UInt8) : SSL_HANDSHAKE :=
  ((hs.set_alpn (c0ArrSetPrefix hs.alpn protosBs)).set_alpn_len
    (BitVec.ofNat 8 protosBs.length)).set_ch_exts_sent_mask (hs.ch_exts_sent_mask ||| 8#16)

/-- P-256 fallback scalar clamp (`priv[0] &= 0x7f; priv[31] |= 1`) ensuring `1 ≤ s < n_P256`. -/
def p256ClampPrivate (priv : C0Arr (BitVec 8) 32) : C0Arr (BitVec 8) 32 :=
  (priv.set 0 (priv.get 0 &&& 0x7f#8)).set 31 (priv.get 31 ||| 1#8)

/-- Effective `ClientHello` key-share named group (`P-256` if selected, else `X25519`). -/
def chRecGroup (hs : SSL_HANDSHAKE) : BitVec 16 :=
  if hs.selected_group = 0x0017#16 then 0x0017#16 else 0x001d#16

/-- Effective `ClientHello` sent-extension bitmask (`bssl_tls13_build_client_hello_rec`). -/
def chRecExtMask (hs : SSL_HANDSHAKE) : BitVec 16 :=
  let base : BitVec 16 := 0x0010#16 ||| 0x0002#16 ||| 0x0004#16 ||| 0x0040#16
  let m1 := if hs.sni_len ≠ 0#8 then base ||| 0x0001#16 else base
  let m2 := if hs.alpn_len ≠ 0#8 then m1 ||| 0x0008#16 else m1
  if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then m2 ||| 0x0020#16 else m2

/-- Exact byte-for-byte `ClientHello` handshake message (`4B` header + body) built by
`bssl_tls13_build_client_hello_rec` for both X25519 (`32` B) and P-256 (`65` B), with optional
SNI, ALPN, and HRR cookie extensions. -/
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

/-- Exact byte-for-byte TLS record (`5B` header + `ClientHello`) built by
`bssl_tls13_build_client_hello_rec`: uses `legacy_record_version = 0x0301` on CH1 and `0x0303` on
CH2 after HRR (RFC 8446 §5.1). -/
def buildClientHelloRecBytes (hs : SSL_HANDSHAKE) (sid pub : List UInt8) : List UInt8 :=
  let msg := buildClientHelloMsgBytes hs sid pub
  let verLo : UInt8 := if hs.hrr_received ≠ 0#8 then 0x03 else 0x01
  [22, 0x03, verLo] ++ encodeU16BE msg.length ++ msg

/-- Exact deterministic 4-branch partition computed by `cw_ensure_hs_buf`:
returns `(pt_buf, pt_cap, hs')` with no vacuous quantifiers. -/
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

/-- Exact flight-boundary predicate matching `cw_is_flight_boundary` (`s3_both.cc`). -/
def isFlightBoundary (prevSt nextSt : BitVec 32) : Bool :=
  ((prevSt == 0#32 || prevSt == 2#32) &&
    (nextSt == 3#32 || nextSt == 2#32 || nextSt == 1#32)) ||
  (prevSt == 7#32 && nextSt == 14#32)

/-- Result of splitting a handshake byte stream into framed TLS handshake messages. -/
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

/-- Result of splitting a streaming byte buffer into complete TLS wire records (`≤ 16704` B body).
-/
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
close-notify rejection (`cw_fail(hs, UNEXPECTED_MESSAGE)`) in `bssl_tls13_client_recv_record`. -/
inductive ClientAlertOutcome
  | warningUserCanceled (nextWarnCount : BitVec 8)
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
        if 4 < nextW.toNat then .failEmit 10#32
        else .warningUserCanceled nextW
    else if lvl == 2 then
      let peerRec := if desc ≠ 0 then desc.toBitVec else 1#8
      let pad := if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32
      .peerFatal peerRec pad
    else .failEmit 47#32
  | _ => .failEmit 50#32

/-- Exact output bytes emitted by `bssl_tls13_fail_emit(hs, alert, out, out_len, allow_plain)`
given optional active write traffic keys `(c, wrKeys)` when `hs.write_aead.ctx.aead ≠ 0`. -/
def failEmitBytes (hs : SSL_HANDSHAKE) (alert : BitVec 32) (allowPlain : Bool)
    (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) : List UInt8 :=
  if hs.write_aead.ctx.aead ≠ 0#64 then
    match wrAead? with
    | some (c, wrKeys) =>
      let ccs :=
        if hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 then ccsRecordBytes
        else []
      let abuf : List UInt8 := [2, UInt8.ofNat (alert.toNat % 256)]
      match tlsRecordSealBssl c wrKeys (UInt64.ofNat hs.write_aead.seq.toNat) abuf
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
    (outPtr outLenPtr : BitVec 64) (outCap : Nat) : Mem 64 → Prop :=
  if outPtr = 0#64 ∨ outLenPtr = 0#64 then
    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
    (if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64)
  else
    let bs := failEmitBytes hs alert allowPlain wrAead?
    Eq (bs.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 bs.length) (outCap - bs.length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 bs.length)

/-- Structural consistency of `hs.read_aead` / `hs.write_aead` with an active TLS 1.3 cipher +
traffic keys `(c, keys)`. -/
def SslAeadMatches (actx : SSL_AEAD_CTX) (st? : Option (Tls13Cipher × Tls13TrafficKeys)) : Prop :=
  match st? with
  | none => actx.ctx.aead = 0#64
  | some (c, keys) =>
    actx.ctx.aead ≠ 0#64 ∧ actx.cipher_id = (cipherToId c).toBitVec ∧
    actx.version = 0x0304#16 ∧ actx.secret_len = BitVec.ofNat 8 c.keyLen ∧
    keys.key.length = c.keyLen ∧ keys.iv.length = 12 ∧
    c0ArrToByteList actx.fixed_nonce = keys.iv

/-- Separation-logic footprint of `SSL_HANDSHAKE.transcript.buffer` when `tr.buffer ≠ 0`. -/
def TrBufMem (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : Mem 64 → Prop :=
  if tr.buffer = 0#64 then emp else Eq (trBuf.At tr.buffer)

/-- Well-formedness of `SSL_HANDSHAKE.transcript` paired with `trBuf`. -/
def TrBufWf (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : Prop :=
  tr.buffer = 0#64 ∨
    (tr.buffer_cap = BitVec.ofNat 64 trBuf.length ∧ tr.buffer_len.toNat ≤ trBuf.length)

/-! ## 2. Endian Writers, SNI/ALPN Config, & Keypair Generation (`#118–#119`) -/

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

/-- Canonical spec for `bssl_tls13_set_sni(hs, host, host_len)` (Audit `#118`):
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

/-- Canonical spec for `bssl_tls13_set_alpn(hs, protos, protos_len)` (Audit `#119`):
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

/-- Canonical spec for `cw_gen_keypair(hs, grp)`:
- For `grp = 0x0017#16` (P-256): derives uncompressed SEC1 `ecdhe_public_p256` (`pub[0] = 0x04`),
  with fallback clamp `p256ClampPrivate hs.ecdhe_private` if initial scalar is out of range;
  preserves every other field of `hs` identically.
- For `grp ≠ 0x0017#16` (X25519): deterministically returns `1#32` with exact
  `hs' = hs.set_ecdhe_public pubX`, preserving every other field of `hs` identically. -/
def cwGenKeypairSpec : Spec [i64, i16] [i32] :=
  fun (hsPtr, grp, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      if grp = 0x0017#16 then
        ∀ (ok : BitVec 32) (priv' : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65) m',
          (ok = 0#32 ∨ ok = 1#32) →
          (priv' = hs.ecdhe_private ∨ priv' = p256ClampPrivate hs.ecdhe_private) →
          (ok = 1#32 → pubP.get 0 = 0x04#8) →
          (ok = 0#32 → priv' = p256ClampPrivate hs.ecdhe_private) →
          let hs' := (hs.set_ecdhe_private priv').set_ecdhe_public_p256 pubP
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (ok, ()) m'
      else
        ∀ (pubX : C0Arr (BitVec 8) 32) m',
          (Eq ((hs.set_ecdhe_public pubX).At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. Exact `ClientHello` Record Builder (`#122`) -/

/-- Exact post-`hs` state produced by `bssl_tls13_build_client_hello_rec` before transcript update.
-/
noncomputable def chBuildHsPreTr (hs : SSL_HANDSHAKE) (sidBs : List UInt8) (priv' : C0Arr (BitVec 8) 32)
    (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65) : SSL_HANDSHAKE :=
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

/-- Canonical spec for `bssl_tls13_build_client_hello_rec(hs, sess_id, sid_len, out_rec,
out_rec_len, out_cap)` (Audit `#122`):
- Rejects null `hs`/`out_rec`/`out_rec_len`, `sid_len > 32`, and (after reading `hs->hrr_received`)
  CH1 `sess_id == nullptr && sid_len > 0` with `0#32` and zero mutation.
- Rejects short `out_cap < 5 + msg_len` with `0#32` without writing `out_rec` or `*out_rec_len`.
- On success (`1#32`), writes exact byte-for-byte `buildClientHelloRecBytes` (CH1 `0x0301` vs CH2
  `0x0303`, X25519 + P-256, SNI/ALPN/cookie extensions), sets `ch_exts_sent_mask`, updates
  `&hs->transcript` (buffered CH1 or streaming CH2), sets `ch1_sent := 1#8`, and writes
  `*out_rec_len = 5 + msg_len`. -/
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
          ∃ (sidBs trBuf : List UInt8) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
            hs.legacy_session_id_len.toNat ≤ 32 ∧ hs.sni_len.toNat ≤ 64 ∧
            hs.alpn_len.toNat ≤ 32 ∧ hs.hrr_cookie_len.toNat ≤ 126 ∧
            sidBs.length = sidLen.toNat ∧ hsPtr + 2280#64 ≠ 0#64 ∧
            TrBufWf hs.transcript trBuf ∧
            (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
              region outPtr outCap.toNat ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
            (hs.hrr_received = 0#8 → sidLen ≠ 0#64 → BytesReadableDisj ro R m sessIdPtr sidBs) ∧
            let grp := chRecGroup hs
            let effSid :=
              if hs.hrr_received = 0#8 then sidBs
              else (c0ArrToByteList hs.legacy_session_id).take hs.legacy_session_id_len.toNat
            ∀ (kpOk : BitVec 32) (priv' : C0Arr (BitVec 8) 32)
              (pubX : C0Arr (BitVec 8) 32) (pubP : C0Arr (BitVec 8) 65),
              (grp ≠ 0x0017#16 → kpOk = 1#32 ∧ priv' = hs.ecdhe_private) →
              (grp = 0x0017#16 → (kpOk = 0#32 ∨ kpOk = 1#32) ∧
                (priv' = hs.ecdhe_private ∨ priv' = p256ClampPrivate hs.ecdhe_private) ∧
                (kpOk = 1#32 → pubP.get 0 = 0x04#8)) →
              let hsKp := chBuildHsPreTr hs sidBs priv' pubX pubP
              let pub :=
                if grp = 0x0017#16 then c0ArrToByteList pubP else c0ArrToByteList pubX
              let recBs := buildClientHelloRecBytes hsKp effSid pub
              let msgBs := buildClientHelloMsgBytes hsKp effSid pub
              if kpOk = 0#32 ∨ outCap.toNat < recBs.length then
                ∀ m', (Eq (hsKp.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
                  region outPtr outCap.toNat ⋆ cell64 outLenPtr oldOutLen ⋆ R) m' →
                  Q (0#32, ()) m'
              else
                let hsMask := hsKp.set_ch_exts_sent_mask (chRecExtMask hs)
                let tr := hsMask.transcript
                if tr.error ≠ 0#32 then
                  ∀ m', (Eq (hsMask.At hsPtr) ⋆ TrBufMem tr trBuf ⋆
                    Eq (recBs.At outPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 recBs.length) (outCap.toNat - recBs.length) ⋆
                    cell64 outLenPtr oldOutLen ⋆ R) m' → Q (0#32, ()) m'
                else if tr.md = 0#64 ∧ tr.buffer_cap.toNat - tr.buffer_len.toNat < msgBs.length then
                  let hsErr := hsMask.set_transcript { tr with error := 1#32 }
                  ∀ m', (Eq (hsErr.At hsPtr) ⋆ TrBufMem tr trBuf ⋆
                    Eq (recBs.At outPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 recBs.length) (outCap.toNat - recBs.length) ⋆
                    cell64 outLenPtr oldOutLen ⋆ R) m' → Q (0#32, ()) m'
                else
                  ∀ (tr' : SSL_TRANSCRIPT) (trBuf' : List UInt8) m',
                    (tr.md = 0#64 →
                      tr' = { tr with buffer_len := tr.buffer_len + BitVec.ofNat 64 msgBs.length } ∧
                      trBuf' = trBuf.take tr.buffer_len.toNat ++ msgBs ++
                        trBuf.drop (tr.buffer_len.toNat + msgBs.length)) →
                    (tr.md ≠ 0#64 →
                      tr'.md = tr.md ∧ tr'.active_hash_type = tr.active_hash_type ∧
                      tr'.error = 0#32 ∧ tr'.buffer = tr.buffer ∧
                      tr'.buffer_len = tr.buffer_len ∧ tr'.buffer_cap = tr.buffer_cap ∧
                      trBuf' = trBuf) →
                    let hsFin := (hsMask.set_transcript tr').set_ch1_sent 1#8
                    (Eq (hsFin.At hsPtr) ⋆ TrBufMem tr' trBuf' ⋆
                      Eq (recBs.At outPtr) ⋆
                      region (outPtr + BitVec.ofNat 64 recBs.length)
                        (outCap.toNat - recBs.length) ⋆
                      cell64 outLenPtr (BitVec.ofNat 64 recBs.length) ⋆ R) m' →
                    Q (1#32, ()) m'

/-! ## 4. Handshake Reassembly, Flight-Boundary, & Client `Finished` Sealing -/

/-- Canonical deterministic spec for `cw_ensure_hs_buf(hs, out_pt_buf, out_pt_cap)`:
computes exact `ensureHsBufPure hs` with ZERO vacuous hypotheses. -/
def cwEnsureHsBufSpec : Spec [i64, i64, i64] [] :=
  fun (hsPtr, ptBufOutPtr, ptCapOutPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region ptBufOutPtr 8 ⋆ region ptCapOutPtr 8 ⋆ R) m ∧
      let (ptBuf, ptCap, hs') := ensureHsBufPure hs
      ∀ m', (Eq (hs'.At hsPtr) ⋆ cell64 ptBufOutPtr ptBuf ⋆ cell64 ptCapOutPtr ptCap ⋆ R) m' →
        Q () m'

/-- Canonical spec for `cw_is_flight_boundary(prev_st, next_st)`. -/
def cwIsFlightBoundarySpec : Spec [i32, i32] [i8] :=
  fun (prevSt, nextSt, ()) m Q _ =>
    Q (if isFlightBoundary prevSt nextSt then 1#8 else 0#8, ()) m

/-- Optional handshake reassembly buffer memory predicate (`hs_buf != null && hs_buf_cap > 0`). -/
def HsBufMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then Eq (hsBufBs.At hs.hs_buf) else emp

/-- Canonical spec for `cw_run_hs_msgs(hs, hs_bytes, hs_len, out_rec, out_rec_len)`:
covers BOTH buffered reassembly mode (`hs_buf ≠ 0 ∧ hs_buf_cap > 0`) and direct mode,
enforcing buffer overflow (`-47`), oversized message (`-47`), direct truncation (`-50`),
per-message `hs->method->do_handshake` dispatch, strict flight-boundary rejection (`-10` with
`hs_has_unprocessed := 1`, switching write state to `client_handshake_secret` if `prev_st = 7`),
remainder compaction, and exact `read_buf*` preservation. -/
def cwRunHsMsgsSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (hsBs hsBufBs trBuf : List UInt8) (outCap : Nat)
      (oldOutLen : BitVec 64) (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys))
      (R : Mem 64 → Prop),
      hsBs.length = hsLen.toNat ∧
      TrBufWf hs.transcript trBuf ∧
      SslAeadMatches hs.write_aead wrAead? ∧
      (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 →
        hsBufBs.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat) ∧
      (outPtr ≠ 0#64 → 64 ≤ outCap) ∧
      (Eq (hs.At hsPtr) ⋆ HsBufMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr oldOutLen ⋆ R) m ∧
      (hsLen ≠ 0#64 → BytesReadableDisj ro R m hsBytesPtr hsBs) ∧
      let buffered : Bool := decide (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64)
      let allowPlain : Bool := decide (hs.write_aead.ctx.aead = 0#64)
      if buffered = true ∧ hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < hsLen.toNat then
        let hsF := hsAfterFailEmit hs 47#32 outPtr outLenPtr
        ∀ (trBuf' : List UInt8) m',
          (hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 →
            trBuf' = List.replicate hs.transcript.buffer_len.toNat 0 ++
              trBuf.drop hs.transcript.buffer_len.toNat) →
          (¬(hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64) → trBuf' = trBuf) →
          (Eq (hsF.At hsPtr) ⋆ HsBufMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
            FailEmitOutMem hs 47#32 allowPlain wrAead? outPtr outLenPtr outCap ⋆ R) m' →
          Q (-47#32, ()) m'
      else
        let stream :=
          if buffered = true then hsBufBs.take hs.hs_buf_len.toNat ++ hsBs else hsBs
        let splitRes := splitHsMsgs buffered hs.hs_buf_cap.toNat stream
        ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (hsBufBs' trBuf' outBs : List UInt8)
          (outLen' : BitVec 64) m',
          hs'.read_buf = hs.read_buf →
          hs'.read_buf_cap = hs.read_buf_cap →
          hs'.read_buf_len = hs.read_buf_len →
          hs'.hs_buf = hs.hs_buf →
          hs'.hs_buf_cap = hs.hs_buf_cap →
          outBs.length = outLen'.toNat →
          outLen'.toNat ≤ outCap →
          (buffered = true → hsBufBs'.length = hs.hs_buf_cap.toNat) →
          (rc = 1#32 →
            match splitRes with
            | .ok _ rem =>
              (buffered = true →
                hs'.hs_buf_len = BitVec.ofNat 64 rem.length ∧
                hsBufBs'.take rem.length = rem ∧
                hs'.hs_has_unprocessed = if rem.isEmpty then 0#8 else 1#8)
            | .err _ _ => False) →
          (rc.toInt < 0 → hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32 ∧
            (buffered = true → hs'.hs_buf_len = 0#64)) →
          (Eq (hs'.At hsPtr) ⋆ HsBufMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp
             else Eq (outBs.At outPtr) ⋆
               region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
            cell64 outLenPtr outLen' ⋆ R) m' →
          Q (rc, ()) m'

/-- Canonical spec for `cw_seal_client_fin(hs, pt_buf, out_rec, out_rec_len, fin_len)`:
- Copies plaintext client flight `finBs` from `out_rec[0..fin_len)` into `pt_buf`, prepends
  6-byte CCS if `hs.ccs_sent = 0`, switches `write_aead` to `client_handshake_secret`, seals
  exact `tls13RecordSeal c hsKeys 0 finBs 22 0`, unconditionally zeroes `pt_buf[0..fin_len)`,
  switches `write_aead` to `client_traffic_secret_0`, wipes all 5 ephemeral buffers
  (`hsWipeEphemeralFin`), and sets `in_handshake := 0`.
- On any failure, zeroes `pt_buf[0..fin_len)` and fails closed (`hsFailClosed`). -/
def cwSealClientFinSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, ptBufPtr, outPtr, outLenPtr, finLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (c : Tls13Cipher) (finBs trBuf : List UInt8)
      (ptCap outCap : Nat) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      cipherFromId? (UInt16.ofBitVec hs.cipher_id) = some c ∧
      hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
      hs.key_len = BitVec.ofNat 8 c.keyLen ∧
      finBs.length = finLen.toNat ∧ finBs.length ≤ 64 ∧
      finBs.length ≤ ptCap ∧
      let ccsPrefix := if hs.ccs_sent = 0#8 then ccsRecordBytes else []
      let hsSec := (c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen
      let appSec := (c0ArrToByteList hs.client_traffic_secret_0).take c.hash.digestLen
      let hsKeys := deriveTrafficKeys c hsSec
      let appKeys := deriveTrafficKeys c appSec
      let wireOut := ccsPrefix ++ tls13RecordSeal c hsKeys 0 finBs ssl3RtHandshake 0
      wireOut.length ≤ outCap ∧
      TrBufWf hs.transcript trBuf ∧
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        region ptBufPtr ptCap ⋆
        Eq (finBs.At outPtr) ⋆
        region (outPtr + finLen) (outCap - finLen.toNat) ⋆
        cell64 outLenPtr oldOutLen ⋆ R) m ∧
      (m.inter ro.mem = ∅) ∧
      ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
        ((rc = 1#32 ∧
          outLen' = BitVec.ofNat 64 wireOut.length ∧
          trBuf' = trBuf ∧
          SslAeadMatches hs'.write_aead (some (c, appKeys)) ∧
          hs'.write_aead.seq = 0#64 ∧
          hs' = hsWipeEphemeralFin
            (((hs.set_ccs_sent 1#8).set_write_aead hs'.write_aead).set_write_traffic_secret
              (c0ArrSetPrefix hs.write_traffic_secret appSec)) ∧
          (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
            Eq ((List.replicate finBs.length 0).At ptBufPtr) ⋆
            region (ptBufPtr + finLen) (ptCap - finBs.length) ⋆
            Eq (wireOut.At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 wireOut.length) (outCap - wireOut.length) ⋆
            cell64 outLenPtr outLen' ⋆ R) m') ∨
         (rc.toInt < 0 ∧
          hs' = hsFailClosed (if hs.ccs_sent = 0#8 then hs.set_ccs_sent 1#8 else hs) (-rc) ∧
          (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
            Eq ((List.replicate finBs.length 0).At ptBufPtr) ⋆
            region (ptBufPtr + finLen) (ptCap - finBs.length) ⋆
            region outPtr outCap ⋆
            cell64 outLenPtr outLen' ⋆ R) m')) →
        Q (rc, ()) m'

/-! ## 5. Unified Client Record Receiver & Streaming Feed (`#123, #127`) -/

/-- Workspace memory footprint owned by `bssl_tls13_client_recv_record` (`work_buf` & `hs_buf`),
handling both the pre-split (`hs_buf = null`) and already-split (`hs_buf ≠ null`) cases cleanly. -/
def ClientWorkMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  let (ptBuf, ptCap, hs1) := ensureHsBufPure hs
  if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then
    (if ptBuf = 0#64 then emp else region ptBuf ptCap.toNat) ⋆ Eq (hsBufBs.At hs.hs_buf)
  else if hs1.hs_buf ≠ 0#64 ∧ hs1.hs_buf_cap ≠ 0#64 then
    region ptBuf ptCap.toNat ⋆ Eq (hsBufBs.At hs1.hs_buf)
  else
    if ptBuf = 0#64 then emp else region ptBuf ptCap.toNat

/-- Canonical unified, non-vacuous spec for `bssl_tls13_client_recv_record(hs, rec, rec_len,
out_rec, out_rec_len)` (Audit `#123` — replaces legacy vacuous `enc_wp` + 4 split theorems):
1. Absorbing dead guard (`dead ≠ 0 ∨ state = 255 → -80`, `wait := 0`, `*out_rec_len := 0`).
2. Framing guard (`rec = null ∨ rec_len < 5 ∨ 5 + u16(rec[3..5)) ≠ rec_len → fail_emit -50`).
3. ChangeCipherSpec (`rec[0] = 20`): bad major version (`-70`), allowed mid-handshake single CCS
   below `32` cap (`→ 2`, increments `empty_record_count` & `consec_ccs_count`), else `-10`.
4. Deterministic `ensureHsBufPure hs` workspace split.
5. Plaintext states (`state ∈ {0, 2}`): version (`-70`), overflow `> 16384` (`-22`), alerts
   (`clientAlertOutcome`), unexpected ctype (`-10`), empty handshake cap `32`, else `cw_run_hs_msgs`
   + HRR CH2 emission (optional CCS + `0x0303` CH2) or ClientFinished sealing.
6. Encrypted states (`state ∉ {0, 2}`): `pt_buf` capacity check (`-22`), `bssl_tls_open_record`
   (refining `tlsRecordOpenBsslWire`), decrypted alerts/unexpected ctype + `pt_buf` wipe, else
   `cw_run_hs_msgs` + `cw_seal_client_fin` (with 5-buffer ephemeral wipe). -/
def bsslTls13ClientRecvRecordSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, recPtr, recLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (oldOutLen : BitVec 64) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R0) m ∧
      if hs.dead ≠ 0#8 ∨ hs.state = 255#32 then
        ∀ m', (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (-80#32, ()) m'
      else
        let allowPlain := decide (hs.state = 0#32 ∨ hs.state = 2#32)
        ∃ (recBs hsBufBs trBuf : List UInt8) (outCap : Nat)
          (rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
          (recPtr ≠ 0#64 → recBs.length = recLen.toNat) ∧
          TrBufWf hs.transcript trBuf ∧
          SslAeadMatches hs.read_aead rdAead? ∧
          SslAeadMatches hs.write_aead wrAead? ∧
          let (ptBuf, ptCap, hs1) := ensureHsBufPure hs
          (hs1.hs_buf ≠ 0#64 ∧ hs1.hs_buf_cap ≠ 0#64 →
            hsBufBs.length = hs1.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs1.hs_buf_cap.toNat) ∧
          (outPtr ≠ 0#64 → 512 ≤ outCap) ∧
          (Eq (hs.At hsPtr) ⋆ ClientWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr oldOutLen ⋆ R) m ∧
          (recPtr ≠ 0#64 → recLen ≠ 0#64 → BytesReadableDisj ro R m recPtr recBs) ∧
          -- Framing & null check
          if recPtr = 0#64 ∨ recLen.toNat < 5 ∨
             5 + (decodeU16BE ((recBs.drop 3).take 2)).getD 0 ≠ recLen.toNat then
            let hsF := hsAfterFailEmit hs 50#32 outPtr outLenPtr
            ∀ (trBuf' : List UInt8) m',
              (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                FailEmitOutMem hs 50#32 allowPlain wrAead? outPtr outLenPtr outCap ⋆ R) m' →
              Q (-50#32, ()) m'
          else
            let b0 := recBs.getD 0 0
            let b1 := recBs.getD 1 0
            let recBody := (decodeU16BE ((recBs.drop 3).take 2)).getD 0
            let bodyBs := recBs.drop 5
            -- ChangeCipherSpec (`rec[0] == 20`)
            if b0 = 20 then
              if b1 ≠ 0x03 then
                let hsF := hsAfterFailEmit hs 70#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                    FailEmitOutMem hs 70#32 allowPlain wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-70#32, ()) m'
              else if hs.state ≠ 14#32 ∧ ¬(hs.state = 0#32 ∧ hs.hrr_received = 0#8) ∧
                      recBody = 1 ∧ recBs.getD 5 0 = 1 ∧ hs.empty_record_count.toNat < 32 then
                let c1 := hs.empty_record_count + 1#8
                let hsC := (hs.set_empty_record_count c1).set_consec_ccs_count c1
                ∀ m', (Eq (hsC.At hsPtr) ⋆ ClientWorkMem hs hsBufBs ⋆
                  TrBufMem hs.transcript trBuf ⋆
                  (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
              else
                let hsF := hsAfterFailEmit hs 10#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                    FailEmitOutMem hs 10#32 allowPlain wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-10#32, ()) m'
            -- Plaintext states (`READ_SERVER_HELLO` / `READ_SERVER_HELLO_AFTER_HRR`)
            else if allowPlain = true then
              if b1 ≠ 0x03 then
                let hsF := hsAfterFailEmit hs1 70#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                    FailEmitOutMem hs1 70#32 true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-70#32, ()) m'
              else if 16384 < recBody then
                let hsF := hsAfterFailEmit hs1 22#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                    FailEmitOutMem hs1 22#32 true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-22#32, ()) m'
              else if b0 = 21 then
                match clientAlertOutcome hs1 bodyBs with
                | .warningUserCanceled nw =>
                  ∀ m', (Eq ((hs1.set_warning_alert_count nw).At hsPtr) ⋆
                    ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
                    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                    cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
                | .peerFatal pr pad =>
                  let hsF := hsFailClosed (hs1.set_peer_alert_received pr) pad
                  ∀ (trBuf' : List UInt8) m',
                    (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                      cell64 outLenPtr 0#64 ⋆ R) m' → Q (-pad, ()) m'
                | .closeNotifyReject =>
                  let hsF := hsFailClosed hs1 10#32
                  ∀ (trBuf' : List UInt8) m',
                    (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                      (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                      cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
                | .failEmit al =>
                  let hsF := hsAfterFailEmit hs1 al outPtr outLenPtr
                  ∀ (trBuf' : List UInt8) m',
                    (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                      FailEmitOutMem hs1 al true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                    Q (-al, ()) m'
              else if b0 ≠ 22 then
                let hsF := hsAfterFailEmit hs1 10#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                    FailEmitOutMem hs1 10#32 true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-10#32, ()) m'
              else if recBody = 0 then
                let c1 := hs1.empty_record_count + 1#8
                if 32 < c1.toNat then
                  let hsF := hsAfterFailEmit (hs1.set_empty_record_count c1) 10#32 outPtr outLenPtr
                  ∀ (trBuf' : List UInt8) m',
                    (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                      FailEmitOutMem (hs1.set_empty_record_count c1) 10#32 true wrAead?
                        outPtr outLenPtr outCap ⋆ R) m' → Q (-10#32, ()) m'
                else
                  ∀ m', (Eq ((hs1.set_empty_record_count c1).At hsPtr) ⋆
                    ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
                    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                    cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
              else
                outPtr ≠ 0#64 ∧
                ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (hsBufBs' trBuf' outBs : List UInt8)
                  (outLen' : BitVec 64) m',
                  hs'.read_buf = hs.read_buf →
                  hs'.read_buf_cap = hs.read_buf_cap →
                  hs'.read_buf_len = hs.read_buf_len →
                  outBs.length = outLen'.toNat →
                  outLen'.toNat ≤ outCap →
                  (rc = 1#32 ∧ hs.hrr_received = 0#8 ∧ hs'.hrr_received ≠ 0#8 ∧
                    hs'.state = 2#32 →
                    let ccs := if hs.ccs_sent = 0#8 then ccsRecordBytes else []
                    let sid := (c0ArrToByteList hs'.legacy_session_id).take
                      hs'.legacy_session_id_len.toNat
                    let pub := if chRecGroup hs' = 0x0017#16 then
                      c0ArrToByteList hs'.ecdhe_public_p256 else c0ArrToByteList hs'.ecdhe_public
                    outBs = ccs ++ buildClientHelloRecBytes hs' sid pub ∧ hs'.ccs_sent = 1#8) →
                  (rc.toInt < 0 → hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32) →
                  (Eq (hs'.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
                    (if outPtr = 0#64 then emp
                     else Eq (outBs.At outPtr) ⋆
                       region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
                    cell64 outLenPtr outLen' ⋆ R) m' →
                  Q (rc, ()) m'
            -- Encrypted states (`state ∉ {0, 2}`)
            else
              if ptBuf = 0#64 ∨ ptCap.toNat < recBody + 8 then
                let hsF := hsAfterFailEmit hs1 22#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (hsF.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                    FailEmitOutMem hs1 22#32 false wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-22#32, ()) m'
              else
                outPtr ≠ 0#64 ∧
                ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (hsBufBs' trBuf' outBs : List UInt8)
                  (outLen' : BitVec 64) m',
                  hs'.read_buf = hs.read_buf →
                  hs'.read_buf_cap = hs.read_buf_cap →
                  hs'.read_buf_len = hs.read_buf_len →
                  outBs.length = outLen'.toNat →
                  outLen'.toNat ≤ outCap →
                  (∀ c rdKeys, rdAead? = some (c, rdKeys) →
                    match tlsRecordOpenBsslWire c rdKeys
                        (UInt64.ofNat hs1.read_aead.seq.toNat) recBs with
                    | .err al =>
                      (rc.toInt < 0 ∧ hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧
                       (b0 = 0x17 ∧ 17 ≤ recBody ∧ recBody ≤ tls13MaxWireCipherLen →
                        rc = -(al.toBitVec.setWidth 32)))
                    | .ok ptBs ctype =>
                      if ctype = 21 then
                        match clientAlertOutcome hs1 ptBs with
                        | .warningUserCanceled nw =>
                          rc = 2#32 ∧ hs'.warning_alert_count = nw ∧ hs'.dead = 0#8
                        | .peerFatal pr pad =>
                          rc = -pad ∧ hs'.dead = 1#8 ∧ hs'.peer_alert_received = pr
                        | .closeNotifyReject => rc = -10#32 ∧ hs'.dead = 1#8
                        | .failEmit al => rc = -al ∧ hs'.dead = 1#8
                      else if ctype ≠ 22 then
                        rc = -10#32 ∧ hs'.dead = 1#8 ∧ hs'.state = 255#32
                      else
                        (rc = 1#32 ∧ hs'.state = 14#32 ∧ outLen' ≠ 0#64 →
                          hs'.in_handshake = 0#8 ∧ hs'.ccs_sent = 1#8 ∧
                          hs'.secret = c0ArrZero 48 ∧
                          hs'.client_handshake_secret = c0ArrZero 48 ∧
                          hs'.server_handshake_secret = c0ArrZero 48 ∧
                          hs'.ecdhe_private = c0ArrZero 32 ∧
                          hs'.ecdhe_shared = c0ArrZero 32) ∧
                        (rc.toInt < 0 → hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32)) →
                  (Eq (hs'.At hsPtr) ⋆ ClientWorkMem hs1 hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
                    (if outPtr = 0#64 then emp
                     else Eq (outBs.At outPtr) ⋆
                       region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
                    cell64 outLenPtr outLen' ⋆ R) m' →
                  Q (rc, ()) m'

/-- Canonical unified streaming spec for `bssl_tls13_client_feed_bytes(hs, data, data_len,
out_rec, out_rec_len, out_cap)` (Audit `#127`):
- Always clears `*out_rec_len := 0` when `out_rec_len ≠ null`.
- Rejects null `hs`/`out_rec_len`, dead state, null `read_buf`, or `read_buf_cap < 5` with `-80`.
- Rejects `read_buf` overflow (`data_len > read_buf_cap - read_buf_len`) with `fail_emit -22`.
- Appends `data[0..data_len)` into `hs->read_buf` (accepting RAM or `.rodata` `data`).
- Dispatches complete records (rejecting body `> 16704` with `fail_emit -22`) to
  `bssl_tls13_client_recv_record` with the `512`-byte `out_cap` headroom check, compacting
  `hs->read_buf` after every record and accumulating `total_out ≤ out_cap`, pausing cleanly on
  partial trailing records or `BSSL_STATE_DONE (14)`. -/
def bsslTls13ClientFeedBytesSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q _ =>
    if hsPtr = 0#64 ∨ outLenPtr = 0#64 then
      if outLenPtr = 0#64 then Q (-80#32, ()) m
      else
        ∃ (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
          (cell64 outLenPtr oldOutLen ⋆ R) m ∧
          ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m'
    else
      ∃ (hs : SSL_HANDSHAKE) (oldOutLen : BitVec 64) (R0 : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R0) m ∧
        if hs.dead ≠ 0#8 ∨ hs.state = 255#32 ∨ hs.read_buf = 0#64 ∨
           hs.read_buf_cap.toNat < 5 then
          ∀ m', (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' → Q (-80#32, ()) m'
        else
          ∃ (rbBs dataBs hsBufBs trBuf : List UInt8)
            (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
            rbBs.length = hs.read_buf_cap.toNat ∧
            hs.read_buf_len.toNat ≤ hs.read_buf_cap.toNat ∧
            (dataPtr ≠ 0#64 → dataBs.length = dataLen.toNat) ∧
            TrBufWf hs.transcript trBuf ∧
            SslAeadMatches hs.write_aead wrAead? ∧
            (Eq (hs.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆
              ClientWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆
              cell64 outLenPtr oldOutLen ⋆ R) m ∧
            (dataLen ≠ 0#64 → dataPtr ≠ 0#64 → BytesReadableDisj ro R m dataPtr dataBs) ∧
            let allowPlain := decide (hs.write_aead.ctx.aead = 0#64)
            if hs.read_buf_cap.toNat - hs.read_buf_len.toNat < dataLen.toNat then
              let hsF := hsAfterFailEmit hs 22#32 outPtr outLenPtr
              ∀ (trBuf' : List UInt8) m',
                (Eq (hsF.At hsPtr) ⋆ Eq (rbBs.At hs.read_buf) ⋆
                  ClientWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                  FailEmitOutMem hs 22#32 allowPlain wrAead? outPtr outLenPtr outCap.toNat ⋆ R) m' →
                Q (-22#32, ()) m'
            else
              let appended := if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then dataBs else []
              let stream0 := rbBs.take hs.read_buf_len.toNat ++ appended
              let split0 := splitTlsRecords stream0
              ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE)
                (rbBs' hsBufBs' trBuf' outBs : List UInt8) (totalOut : BitVec 64) m',
                rbBs'.length = hs.read_buf_cap.toNat →
                hs'.read_buf = hs.read_buf →
                hs'.read_buf_cap = hs.read_buf_cap →
                hs'.read_buf_len.toNat ≤ stream0.length →
                outBs.length = totalOut.toNat →
                totalOut.toNat ≤ outCap.toNat →
                (hs.state = 14#32 →
                  rc = 1#32 ∧ totalOut = 0#64 ∧
                  hs' = hs.set_read_buf_len (BitVec.ofNat 64 stream0.length) ∧
                  rbBs'.take stream0.length = stream0) →
                (rc = 1#32 →
                  ∃ (consumed : Nat), consumed ≤ stream0.length ∧
                    let rem := stream0.drop consumed
                    hs'.read_buf_len = BitVec.ofNat 64 rem.length ∧
                    rbBs'.take rem.length = rem ∧
                    (hs'.state = 14#32 ∨ rem.length < 5 ∨
                      5 + (decodeU16BE ((rem.drop 3).take 2)).getD 0 > rem.length) ∧
                    match split0 with
                    | .ok _ rem0 => hs'.state ≠ 14#32 → rem = rem0
                    | .overflow _ _ => hs'.state = 14#32) →
                (rc.toInt < 0 →
                  hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32 ∧
                  ∃ (consumed : Nat), consumed ≤ stream0.length ∧
                    let rem := stream0.drop consumed
                    hs'.read_buf_len = BitVec.ofNat 64 rem.length ∧
                    rbBs'.take rem.length = rem) →
                (rc = 1#32 ∨ rc.toInt < 0) →
                (Eq (hs'.At hsPtr) ⋆ Eq (rbBs'.At hs.read_buf) ⋆
                  ClientWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
                  (if outPtr = 0#64 then emp
                   else Eq (outBs.At outPtr) ⋆
                     region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)) ⋆
                  cell64 outLenPtr totalOut ⋆ R) m' →
                Q (rc, ()) m'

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
