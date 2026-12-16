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
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL Generic Handshake Driver Specifications (`Spec.Ssl.Handshake`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `4` C++0 functions in `Src.Ssl.Handshake` (upstream `ssl/handshake.cc`):
1. `hsZeroPreservingTranscript`, `HsZeroedAll`, and `bsslHsZeroAllSpec`: explicitly specifies ALL
   zeroed scalar fields, cleaned `read_aead`/`write_aead` (`zeroSslAeadCtx`), preserved
   `transcript`, and ALL `25` zeroed byte arrays (including all `19` secret/key/random/cookie/
   P-256/SNI/ALPN buffers), accepting both `Eq (hs.At hsPtr)` and uninitialized `region hsPtr 2752`.
2. `hsInitVal` and `bsslSslHandshakeInitSpec`: deterministic initialization covering `hash_len`,
   `key_len`, `selected_group = 0x001d`, `ch_exts_sent_mask = 0x0056`, `dead = 0`, `.data.rel.ro`
   `method`/`x509_method` getters, full `transcript` init, and deterministic `ch1` buffering
   (empty/null → `1`, fits → `1` with exact `TranscriptBufMem`, overflow → `0` with `error = 1`).
3. `hsExpectFlightSpec`: polymorphic `.callInd hs->method->expect_flight` specification over `Ψ`.
4. `bsslSslRunHandshakeSpec`: unified dead/live/done/`.callInd` dispatch specification eliminating
   the spurious `Q (0#32, ()) m` requirement when `expect_flight` returns nonzero!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Complete Zeroization & Initialization Models (`SSL_HANDSHAKE`) -/

/-- Exact deterministic post-state of `bssl_hs_zero_all(hs)` (`handshake.cc:40-150`):
zeroes EVERY scalar field, cleans `read_aead` & `write_aead` (preserving unreachable `ctx._pad0`),
zeroes ALL `25` byte arrays (all `19` secret/key/random/cookie/P-256/SNI/ALPN buffers plus
`_pad_p256`), and preserves `hs.transcript` unchanged. -/
def hsZeroPreservingTranscript (hs : SSL_HANDSHAKE) : SSL_HANDSHAKE :=
  { state := 0#32
    wait := 0#32
    cipher_id := 0#16
    min_version := 0#16
    max_version := 0#16
    hash_len := 0#8
    key_len := 0#8
    in_handshake := 0#8
    hrr_received := 0#8
    cert_request_seen := 0#8
    cert_verified := 0#8
    finished_verified := 0#8
    early_data_accepted := 0#8
    need_peer_cert := 0#8
    dead := 0#8
    key_update_count := 0#32
    last_alert := 0#32
    method := 0#64
    x509_method := 0#64
    transcript := hs.transcript
    read_aead := zeroSslAeadCtx hs.read_aead.ctx._pad0
    write_aead := zeroSslAeadCtx hs.write_aead.ctx._pad0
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
    client_random := c0ArrZero 32
    server_random := c0ArrZero 32
    ecdhe_private := c0ArrZero 32
    ecdhe_public := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    peer_pubkey := c0ArrZero 32
    work_buf := 0#64
    work_cap := 0#64
    trusted_root_pubkey := c0ArrZero 32
    legacy_session_id := c0ArrZero 32
    has_trusted_root := 0#8
    legacy_session_id_len := 0#8
    hrr_group := 0#16
    consec_ccs_count := 0#8
    ch1_sent := 0#8
    peer_alert_received := 0#8
    hrr_had_cookie := 0#8
    hrr_cookie_len := 0#16
    hrr_cookie := c0ArrZero 126
    is_server := 0#8
    key_update_pending := 0#8
    empty_record_count := 0#8
    warning_alert_count := 0#8
    ccs_sent := 0#8
    hs_has_unprocessed := 0#8
    sni_len := 0#8
    alpn_len := 0#8
    selected_group := 0#16
    negotiated_sig_alg := 0#16
    ch_exts_sent_mask := 0#16
    _pad_flags := 0#16
    ecdhe_public_p256 := c0ArrZero 65
    peer_ecdhe_p256 := c0ArrZero 65
    _pad_p256 := c0ArrZero 6
    sni := c0ArrZero 64
    alpn := c0ArrZero 32
    hs_buf := 0#64
    hs_buf_len := 0#64
    hs_buf_cap := 0#64
    read_buf := 0#64
    read_buf_len := 0#64
    read_buf_cap := 0#64
    hs_read_off := 0#64 }

/-- Explicit named zeroization predicate over `SSL_HANDSHAKE` asserting ALL scalar fields, both
AEAD contexts, and ALL zeroed secret/key/random/cookie/P-256/SNI/ALPN byte arrays. -/
def HsZeroedAll (hs : SSL_HANDSHAKE) : Prop :=
  hs = hsZeroPreservingTranscript hs

/-- Exact `SSL_HANDSHAKE` value produced by `bssl_ssl_handshake_init` before optional `ch1`
transcript update (`handshake.cc:40-150`). -/
def hsInitVal (c : Tls13Cipher) (mPtr xPtr trBuf trCap : BitVec 64)
    (rdPad wrPad : BitVec 56) : SSL_HANDSHAKE :=
  { state := 0#32
    wait := 3#32
    cipher_id := (cipherToId c).toBitVec
    min_version := 0x0304#16
    max_version := 0x0304#16
    hash_len := BitVec.ofNat 8 c.hash.digestLen
    key_len := BitVec.ofNat 8 c.keyLen
    in_handshake := 1#8
    hrr_received := 0#8
    cert_request_seen := 0#8
    cert_verified := 0#8
    finished_verified := 0#8
    early_data_accepted := 0#8
    need_peer_cert := 1#8
    dead := 0#8
    key_update_count := 0#32
    last_alert := 0#32
    method := mPtr
    x509_method := xPtr
    transcript := transcriptInitVal trBuf trCap
    read_aead := zeroSslAeadCtx rdPad
    write_aead := zeroSslAeadCtx wrPad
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
    client_random := c0ArrZero 32
    server_random := c0ArrZero 32
    ecdhe_private := c0ArrZero 32
    ecdhe_public := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    peer_pubkey := c0ArrZero 32
    work_buf := 0#64
    work_cap := 0#64
    trusted_root_pubkey := c0ArrZero 32
    legacy_session_id := c0ArrZero 32
    has_trusted_root := 0#8
    legacy_session_id_len := 0#8
    hrr_group := 0#16
    consec_ccs_count := 0#8
    ch1_sent := 0#8
    peer_alert_received := 0#8
    hrr_had_cookie := 0#8
    hrr_cookie_len := 0#16
    hrr_cookie := c0ArrZero 126
    is_server := 0#8
    key_update_pending := 0#8
    empty_record_count := 0#8
    warning_alert_count := 0#8
    ccs_sent := 0#8
    hs_has_unprocessed := 0#8
    sni_len := 0#8
    alpn_len := 0#8
    selected_group := 0x001d#16
    negotiated_sig_alg := 0#16
    ch_exts_sent_mask := 0x0056#16
    _pad_flags := 0#16
    ecdhe_public_p256 := c0ArrZero 65
    peer_ecdhe_p256 := c0ArrZero 65
    _pad_p256 := c0ArrZero 6
    sni := c0ArrZero 64
    alpn := c0ArrZero 32
    hs_buf := 0#64
    hs_buf_len := 0#64
    hs_buf_cap := 0#64
    read_buf := 0#64
    read_buf_len := 0#64
    read_buf_cap := 0#64
    hs_read_off := 0#64 }

/-! ## 2. Canonical Generic Handshake Driver Specifications (`4` C++0 Functions) -/

/-- Specification of `bssl_hs_zero_all(hs)` (`handshake.cc:40-150`):
supports both initialized `Eq (hs.At hsPtr)` (deterministically producing
`hsZeroPreservingTranscript hs` preserving `hs.transcript` and AEAD alignment padding) and raw
uninitialized `region hsPtr 2752` (producing an `hs'` satisfying `HsZeroedAll hs'`). Because
`bssl_hs_zero_all` clears `{read,write}_aead.ctx.aead := nullptr` prior to `bssl_aead_ctx_cleanup`,
it requires zero `.rodata` state. -/
def bsslHsZeroAllSpec : Spec [i64] [] :=
  fun (hsPtr, ()) m Q _ =>
    (∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ m', (Eq ((hsZeroPreservingTranscript hs).At hsPtr) ⋆ R) m' → Q () m') ∨
    (∃ R : Mem 64 → Prop,
      (region hsPtr 2752 ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
        HsZeroedAll hs' → (Eq (hs'.At hsPtr) ⋆ R) m' → Q () m')

/-- Deterministic specification of `bssl_ssl_handshake_init(hs, cipher_id, tr_buf, tr_cap, ch1,
ch1_len)` (`handshake.cc:40-150`):
- rejects null `hs` or unsupported `cipher_id ∉ {0x1301, 0x1302, 0x1303}` with `0#32` and zero
  memory requirements;
- accepts uninitialized `region hsPtr 2752`, installs `.data.rel.ro` `method`
  (`k_bssl_tls13_method__ro_bytes`) and `x509_method` (`k_bssl_x509_method__ro_bytes`), initializes
  ALL fields to `hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad` (including `hash_len`, `key_len`,
  `selected_group = 0x001d`, `ch_exts_sent_mask = 0x0056`, `dead = 0`, all zeroed arrays, and
  `transcriptInitVal trBuf trCap`), and deterministically handles `ch1`:
  - `ch1_len = 0 ∨ ch1 = null` → `1#32`;
  - `ch1_len > tr_cap` → `0#32` with `transcript.error = 1#32` (no `tr_buf` / `ch1` memory needed);
  - `0 < ch1_len ≤ tr_cap` → `1#32` with `ch1Bs` copied to `trBuf[0..ch1_len)` (readable from
    frame `R` or `.rodata`) and `transcript.buffer_len = ch1_len`, refining
    `BufferedTranscript.init trCap.toNat` followed by `.update ch1Bs`. -/
def bsslSslHandshakeInitSpec (ro : RoState) :
    Spec [i64, i16, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, cid, trBuf, trCap, ch1Ptr, ch1Len, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      ∃ (mPtr xPtr : BitVec 64),
        ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr ∧
        ro.addr "k_bssl_x509_method__ro_bytes" = some xPtr ∧
        if ch1Len = 0#64 ∨ ch1Ptr = 0#64 then
          ∃ R : Mem 64 → Prop,
            (region hsPtr 2752 ⋆ R) m ∧
            ∀ (rdPad wrPad : BitVec 56) (m' : Mem 64),
              (Eq ((hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad).At hsPtr) ⋆ R) m' →
              Q (1#32, ()) m'
        else if trCap.toNat < ch1Len.toNat then
          ∃ R : Mem 64 → Prop,
            (region hsPtr 2752 ⋆ R) m ∧
            ∀ (rdPad wrPad : BitVec 56) (tr' : SSL_TRANSCRIPT) (m' : Mem 64),
              TranscriptStructMem ro (hsPtr + 48#64)
                { BufferedTranscript.init trCap.toNat with err := true } none trBuf
                (tr'.At (hsPtr + 48#64)) →
              let hsErr := (hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad).set_transcript tr'
              (Eq (hsErr.At hsPtr) ⋆ R) m' →
              Q (0#32, ()) m'
        else
          ∃ (ch1Bs : List UInt8) (R : Mem 64 → Prop),
            ch1Bs.length = ch1Len.toNat ∧
            (region hsPtr 2752 ⋆ region trBuf trCap.toNat ⋆ R) m ∧
            TrFrameBytesReadable ro m R ch1Ptr ch1Bs ∧
            ∀ (rdPad wrPad : BitVec 56) (tr' : SSL_TRANSCRIPT) (m' : Mem 64),
              TranscriptStructMem ro (hsPtr + 48#64)
                ((BufferedTranscript.init trCap.toNat).update ch1Bs).2 none trBuf
                (tr'.At (hsPtr + 48#64)) →
              let hsOk := (hsInitVal c mPtr xPtr trBuf trCap rdPad wrPad).set_transcript tr'
              (Eq (hsOk.At hsPtr) ⋆ Eq (ch1Bs.At trBuf) ⋆
                region (trBuf + ch1Len) (trCap.toNat - ch1Len.toNat) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Specification of `hs_expect_flight(hs)` (`tls13_client.cc:1114-1178`):
loads `hs->method->expect_flight` from `.data.rel.ro` (`SSL_PROTOCOL_METHOD + 8`) and dispatches
via `.callInd` using `Ψ`. -/
def hsExpectFlightSpec (ro : RoState) (Ψ : CodeSpecEnv) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (meth : SSL_PROTOCOL_METHOD) (R R_ro : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
      (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧
      Ψ meth.expect_flight [i64] [i32] (hsPtr, ()) m Q X

/-- Unified specification of `bssl_ssl_run_handshake(hs, in, in_len, out, out_len)`
(`handshake.cc:500-690`):
- `dead ≠ 0 ∨ state = 255`: sets `wait := 0` (`BSSL_WAIT_ERROR`) and returns `-80#32` (absorbing
  dead state, requiring neither `ro.mem` nor `Ψ`);
- live handshake: dispatches `.callInd hs->method->expect_flight` via `Ψ` WITHOUT requiring a
  spurious `Q (0#32, ()) m` branch when `expect_flight` returns nonzero! Returns `0#32` iff
  `expect_flight` returns `0#32`, returns `1#32` when `state = 14#32` (`DONE`), and otherwise
  dispatches `.callInd hs->method->do_handshake` via `Ψ`. -/
def bsslSslRunHandshakeSpec (ro : RoState) (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      if hs.dead ≠ 0#8 ∨ hs.state = 255#32 then
        ∀ m', (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ R) m' → Q (-80#32, ()) m'
      else
        ∃ (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
          m.inter ro.mem = ∅ ∧ (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧
          Ψ meth.expect_flight [i64] [i32] (hsPtr, ()) m
            (fun (rcExp, ()) m1 =>
              if rcExp = 0#32 then Q (0#32, ()) m1
              else
                ∃ (hs1 : SSL_HANDSHAKE) (R1 : Mem 64 → Prop),
                  (Eq (hs1.At hsPtr) ⋆ R1) m1 ∧
                  if hs1.state = 14#32 then Q (1#32, ()) m1
                  else
                    ∃ (meth1 : SSL_PROTOCOL_METHOD) (R_ro1 : Mem 64 → Prop),
                      m1.inter ro.mem = ∅ ∧ (Eq (meth1.At hs1.method) ⋆ R_ro1) ro.mem ∧
                      Ψ meth1.do_handshake [i64, i64, i64, i64, i64] [i32]
                        (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m1 Q X)
            X

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
