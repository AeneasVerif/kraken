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
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL TLS 1.3 Key Schedule & Fail-Closed Interface Specifications (`Spec.Ssl.Tls13Enc`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `16` C++0 functions in `Src.Ssl.Tls13Enc` (upstream `ssl/tls13_enc.cc` + fail-closed
secret wipe):
1. Pure helpers: `cipherIdToCipher?`, `c0ArrSetPrefix`, `HsPtrValid`, `hsToKsState`, and exact
   `19`-buffer + dual-AEAD zeroization model `hsFailClosed` (preserving `ctx._pad0` for exact
   composition with `SslAeadCtx.bsslAeadCtxCleanupSpec ro`).
2. Unified `HKDF-Expand-Label` (`bsslTls13HkdfExpandLabelSpec ro`: reject + zero-len + positive
   up to `255 * hlen` refining `Tls13.hkdfExpandLabel` with `BytesReadable` inputs).
3. Key-schedule primitives (`ksValidCipherSpec`, `bsslHsHkdfExtractSpec`, `bsslHsDeriveSecretSpec`,
   `bsslHsExpandEmptySpec`) with zero reject-branch memory over-constraints.
4. Full TLS 1.3 key-schedule lifecycle (`bsslTls13InitKeyScheduleSpec`,
   `bsslTls13AdvanceKeyScheduleSpec`, `bsslTls13SetTrafficKeySpec` with `secret_len != hlen` guard
   and deterministic `SslAeadCtxInv`, `bsslTls13SetReadStateSpec`, `bsslTls13SetWriteStateSpec`,
   `bsslTls13DeriveHandshakeSecretsSpec`, `bsslTls13DeriveApplicationSecretsSpec`,
   `bsslTls13DeriveResumptionSecretSpec`, `bsslTls13RotateTrafficKeySpec`,
   `bsslTls13FinishedMacSpec`, and `bsslTls13FailClosedSpec`) — composing cleanly with
   deterministic `TranscriptStructMem` / `TranscriptStateMem` and `SslAeadCtxInv`, with ZERO
   artificial null-page heap preconditions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, `SSL_HANDSHAKE` Projection, & Fail-Closed Wipe Model -/

/-- Map a wire `BitVec 16` cipher suite ID to `Tls13Cipher`. -/
def cipherIdToCipher? (cid : BitVec 16) : Option Tls13Cipher :=
  cipherFromId? (UInt16.ofBitVec cid)

/-- Overwrite the first `bs.length` bytes of `xs : C0Arr (BitVec 8) n` with `bs`. -/
def c0ArrSetPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8) :
    C0Arr (BitVec 8) n :=
  c0ArrFromBytes (c0ScalarFromBytes 8) 1 n (bs ++ (c0ArrToByteList xs).drop bs.length)

/-- Non-null, non-wrapping address range for a `2752`-byte `SSL_HANDSHAKE` object (ensuring every
embedded field address `hsPtr + off` is non-null without any null-page heap precondition). -/
def HsPtrValid (hsPtr : BitVec 64) : Prop :=
  hsPtr ≠ 0#64 ∧ hsPtr.toNat + 2752 < 2 ^ 64

/-- Project `SSL_HANDSHAKE` secret buffers (first `c.hash.digestLen` bytes) to `Tls13KsState`. -/
def hsToKsState (c : Tls13Cipher) (hs : SSL_HANDSHAKE) : Tls13KsState :=
  let n := c.hash.digestLen
  { cipher := c
    secret := (c0ArrToByteList hs.secret).take n
    earlyTrafficSecret := (c0ArrToByteList hs.early_traffic_secret).take n
    clientHsSecret := (c0ArrToByteList hs.client_handshake_secret).take n
    serverHsSecret := (c0ArrToByteList hs.server_handshake_secret).take n
    clientTrafficSecret0 := (c0ArrToByteList hs.client_traffic_secret_0).take n
    serverTrafficSecret0 := (c0ArrToByteList hs.server_traffic_secret_0).take n
    exporterSecret := (c0ArrToByteList hs.exporter_secret).take n
    resumptionMasterSecret := (c0ArrToByteList hs.resumption_master_secret).take n
    readTrafficSecret := (c0ArrToByteList hs.read_traffic_secret).take n
    writeTrafficSecret := (c0ArrToByteList hs.write_traffic_secret).take n }

/-- Exact post-state of `bssl_tls13_fail_closed(hs, alert)`: absorbing dead state (`state = 255`,
`wait = 0` [`BSSL_WAIT_ERROR`], `dead = 1`, `last_alert = alert`), all `19` secret/ECDHE/cookie/
P-256/transcript-hash buffers zeroed, transcript error-locked (`buffer_len = 0`, `md = 0`,
`error = 1`), and both `read_aead` / `write_aead` cleaned up via `zeroSslAeadCtx` (preserving
`ctx._pad0` to compose directly with `SslAeadCtx.bsslAeadCtxCleanupSpec ro`). -/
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
    transcript :=
      { hs.transcript with
        hash := { _bytes := 0#1664 }
        buffer_len := 0#64
        md := 0#64
        error := 1#32 }
    read_aead := zeroSslAeadCtx hs.read_aead.ctx._pad0
    write_aead := zeroSslAeadCtx hs.write_aead.ctx._pad0 }

/-! ## 2. Chunk 1: `bssl_hkdf_label` (`1` C++0 Function) -/

/-- Unified specification of `bssl_tls13_hkdf_expand_label(out, out_len, md, secret, label, hash)`
(`tls13_enc.cc:100-138`):
- rejects null `md`/`secret`/`label`/`hash`, null `out` with `out_len > 0`, `md->md_size ∉ {32,
  48}`, `out_len > 255 * hlen`, `label->len > 249`, `hash->len > 255`, or non-empty vector with
  null data pointer, returning `0#32` without touching memory;
- succeeds immediately with `1#32` when `out_len = 0` on valid metadata;
- on positive `0 < out_len ≤ 255 * hlen`: accepts `BytesReadable ro m` for `label` and `hash`
  (and `secret` when `secret->len ≤ 128`, supporting RAM, `.rodata`, mutual aliasing, and in-place
  `out` overlap; `FrameBytesReadable` when `secret->len > 128`), writes exact
  `Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat` to `out`, wipes all stack workspaces,
  and returns `1#32` deterministically. -/
def bsslTls13HkdfExpandLabelSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (out, outLen, md, secret, label, hash, ()) m Q _ =>
    if md = 0#64 ∨ secret = 0#64 ∨ label = 0#64 ∨ hash = 0#64 ∨
       (out = 0#64 ∧ outLen ≠ 0#64) then
      Q (0#32, ()) m
    else
      ∃ (mdSize : BitVec 32),
        loadVal (roLoadMem ro.mem m) i32 (md + 4#64) = some mdSize ∧
        if mdSize ≠ 32#32 ∧ mdSize ≠ 48#32 then Q (0#32, ()) m
        else
          let h : Tls13Hash := if mdSize = 32#32 then .sha256 else .sha384
          ∃ (secV lblV hshV : CRYPTO_IVEC) (R0 : Mem 64 → Prop),
            (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆ R0) m ∧
            if 255 * h.digestLen < outLen.toNat ∨ 249 < lblV.len.toNat ∨
               255 < hshV.len.toNat ∨
               (lblV.len ≠ 0#64 ∧ lblV.in = 0#64) ∨
               (hshV.len ≠ 0#64 ∧ hshV.in = 0#64) ∨
               (secV.len ≠ 0#64 ∧ secV.in = 0#64) then
              Q (0#32, ()) m
            else if outLen = 0#64 then Q (1#32, ()) m
            else
              ∃ (secBs lblBs hshBs : List UInt8) (R : Mem 64 → Prop),
                secBs.length = secV.len.toNat ∧ lblBs.length = lblV.len.toNat ∧
                hshBs.length = hshV.len.toNat ∧
                secBs.length < maxHashMsgBytes h ∧
                (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆
                  region out outLen.toNat ⋆ R) m ∧
                (if secBs.length ≤ 128 then BytesReadable ro m secV.in secBs
                 else FrameBytesReadable ro m R secV.in secBs) ∧
                BytesReadable ro m lblV.in lblBs ∧
                BytesReadable ro m hshV.in hshBs ∧
                ∀ m',
                  (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆
                    Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
                    R) m' →
                  Q (1#32, ()) m'

/-! ## 3. Chunk 2: `bssl_hs_prim` (`4` C++0 Functions) -/

/-- Specification of `ks_valid_cipher(cipher_id)`: returns `1#32` iff
`cipher_id ∈ {0x1301, 0x1302, 0x1303}`, else `0#32`, without touching memory. -/
def ksValidCipherSpec : Spec [i16] [i32] :=
  fun (cid, ()) m Q _ =>
    Q (if cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 then 1#32 else 0#32, ()) m

/-- Specification of `bssl_hs_hkdf_extract(cipher_id, out, secret, secret_len, salt, salt_len)`:
rejects invalid `cipher_id` or oversized lengths with `0#32`; on valid inputs, writes
`c.hash.hkdfExtract saltBs secBs` to `out` (with `BytesReadable` inputs, allowing `.rodata` and
in-place overlap), wipes stack `ws[1200]`, and returns `1#32`. -/
def bsslHsHkdfExtractSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, outPtr, secPtr, secLen, saltPtr, saltLen, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      let h := c.hash
      if saltLen.toNat < maxHashMsgBytes h ∧ secLen.toNat < maxHashMsgBytes h then
        ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
          secBs.length = secLen.toNat ∧ saltBs.length = saltLen.toNat ∧
          (region outPtr h.digestLen ⋆ R) m ∧
          BytesReadable ro m secPtr secBs ∧ BytesReadable ro m saltPtr saltBs ∧
          ∀ m', (Eq ((h.hkdfExtract saltBs secBs).At outPtr) ⋆ R) m' → Q (1#32, ()) m'
      else Q (0#32, ()) m

/-- Specification of `bssl_hs_derive_secret(cipher_id, out, secret, label, label_len, hash)`:
checks invalid `cipher_id`, null pointers, and `label_len > 249` BEFORE requiring buffer
ownership; on valid inputs, writes `Tls13.deriveSecret c.hash secBs lblBs hshBs` to `out` and
returns `1#32`. -/
def bsslHsDeriveSecretSpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, outPtr, secPtr, lblPtr, lblLen, hshPtr, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      let h := c.hash
      if outPtr = 0#64 ∨ secPtr = 0#64 ∨ hshPtr = 0#64 ∨ 249 < lblLen.toNat ∨
         (lblLen ≠ 0#64 ∧ lblPtr = 0#64) then
        Q (0#32, ()) m
      else
        ∃ (secBs lblBs hshBs : List UInt8) (R : Mem 64 → Prop),
          m.inter ro.mem = ∅ ∧
          secBs.length = h.digestLen ∧ lblBs.length = lblLen.toNat ∧
          hshBs.length = h.digestLen ∧
          (region outPtr h.digestLen ⋆ R) m ∧
          BytesReadable ro m secPtr secBs ∧ BytesReadable ro m lblPtr lblBs ∧
          BytesReadable ro m hshPtr hshBs ∧
          ∀ m',
            (Eq ((Tls13.deriveSecret h secBs lblBs hshBs).At outPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-- Specification of `bssl_hs_expand_empty(cipher_id, out, out_len, secret, label, label_len)`:
checks invalid `cipher_id`, null pointers, and length bounds (`out_len > 255 * hlen`,
`label_len > 249`) BEFORE requiring buffer ownership; handles `out_len = 0` immediately (`1#32`);
on positive valid inputs, writes `Tls13.hkdfExpandLabel c.hash secBs lblBs [] outLen.toNat` to
`out` and returns `1#32`. -/
def bsslHsExpandEmptySpec (ro : RoState) :
    Spec [i16, i64, i64, i64, i64, i64] [i32] :=
  fun (cid, outPtr, outLen, secPtr, lblPtr, lblLen, ()) m Q _ =>
    match cipherIdToCipher? cid with
    | none => Q (0#32, ()) m
    | some c =>
      let h := c.hash
      m.inter ro.mem = ∅ ∧
      if (outPtr = 0#64 ∧ outLen ≠ 0#64) ∨ 255 * h.digestLen < outLen.toNat ∨
         249 < lblLen.toNat ∨ (lblLen ≠ 0#64 ∧ lblPtr = 0#64) ∨ secPtr = 0#64 then
        Q (0#32, ()) m
      else if outLen = 0#64 then Q (1#32, ()) m
      else
        ∃ (secBs lblBs : List UInt8) (R : Mem 64 → Prop),
          secBs.length = h.digestLen ∧ lblBs.length = lblLen.toNat ∧
          (region outPtr outLen.toNat ⋆ R) m ∧
          BytesReadable ro m secPtr secBs ∧ BytesReadable ro m lblPtr lblBs ∧
          ∀ m',
            (Eq ((Tls13.hkdfExpandLabel h secBs lblBs [] outLen.toNat).At outPtr) ⋆ R) m' →
            Q (1#32, ()) m'

/-! ## 4. Chunk 3: `bssl_hs_enc` Key Schedule Lifecycle & Fail-Closed (`11` C++0 Functions) -/

/-- Specification of `bssl_tls13_init_key_schedule(hs, psk, psk_len)` (`tls13_enc.cc:65-99`):
rejects null `hs` or invalid `cipher_id` without mutating `hs`; on valid `cipher_id` (`c`), sets
`hash_len`/`key_len`, accepts `BytesReadable` optional `psk`, and populates `hs.secret` refining
`Spec.ksInit c pskOpt`. -/
def bsslTls13InitKeyScheduleSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, pskPtr, pskLen, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (hs.At hsPtr) ⋆ R) m ∧
        match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          let h := c.hash
          let hs1 : SSL_HANDSHAKE :=
            (hs.set_hash_len (BitVec.ofNat 8 h.digestLen)).set_key_len
              (BitVec.ofNat 8 c.keyLen)
          if pskLen ≠ 0#64 ∧ pskPtr ≠ 0#64 then
            if pskLen.toNat < maxHashMsgBytes h then
              ∃ (pskBs : List UInt8),
                pskBs.length = pskLen.toNat ∧ FrameBytesReadable ro m R pskPtr pskBs ∧
                let sec := (Spec.ksInit c (some pskBs)).secret
                let hs' := hs1.set_secret (c0ArrSetPrefix hs1.secret sec)
                ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
            else
              ∀ m', (Eq (hs1.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
          else
            let sec := (Spec.ksInit c none).secret
            let hs' := hs1.set_secret (c0ArrSetPrefix hs1.secret sec)
            ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_tls13_advance_key_schedule(hs, in, len)` (`tls13_enc.cc:139-175`):
derives `"derived"` against `k_bssl_empty_sha{256,384}`, extracts `in[0..len)` (`BytesReadable`),
wipes stack `derived[48]`, and updates `hs.secret` refining `Spec.ksAdvance`. -/
def bsslTls13AdvanceKeyScheduleSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (0#32, ()) m
      | some c =>
        let h := c.hash
        hs.hash_len = BitVec.ofNat 8 h.digestLen ∧
        if inLen.toNat < maxHashMsgBytes h then
          ∃ (inBs : List UInt8),
            inBs.length = inLen.toNat ∧ BytesReadable ro m inPtr inBs ∧
            let sec' := (Spec.ksAdvance (hsToKsState c hs) inBs).secret
            let hs' := hs.set_secret (c0ArrSetPrefix hs.secret sec')
            ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
        else Q (0#32, ()) m

/-- Deterministic specification of `bssl_tls13_set_traffic_key(hs, is_read, secret, secret_len)`
(`tls13_enc.cc:176-240`, including the `secret_len != hlen` bounds check):
- rejects null `hs`/`secret`, `secret_len ≠ hlen`, `key_len ∉ {16, 32}`, or invalid `cipher_id`
  with `0#32` and `m` untouched;
- on `key_len ∈ {16, 32}` mismatched with `c.keyLen`: zeroes `{read,write}_aead`, wipes stack
  `k_dst`/`iv_dst`, and deterministically returns `0#32`;
- on valid `(c, secBs)` (`secBs.length = c.hash.digestLen`, `hs.key_len = c.keyLen`, supporting
  external RAM/`.rodata`, other `SSL_HANDSHAKE` secret fields, and self-alias for key rotation):
  deterministically returns `1#32` with `SslAeadCtxInv ro actx' c (Tls13.deriveTrafficKeys c
  secBs) 0`, updated `{read,write}_traffic_secret`, and stack `k_dst`/`iv_dst` zeroized. -/
def bsslTls13SetTrafficKeySpec (ro : RoState) : Spec [i64, i32, i64, i64] [i32] :=
  fun (hsPtr, isRead, secPtr, secLen, ()) m Q _ =>
    if hsPtr = 0#64 ∨ secPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        HsPtrValid hsPtr ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
        let hlen : Nat := if hs.cipher_id = 0x1302#16 then 48 else 32
        if secLen.toNat ≠ hlen then Q (0#32, ()) m
        else if hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8 then Q (0#32, ()) m
        else match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          let dstPtr := hsPtr + (if isRead ≠ 0#32 then 1896#64 else 1944#64)
          let aeadFieldPtr := hsPtr + (if isRead ≠ 0#32 then 296#64 else 904#64)
          m.inter ro.mem = ∅ ∧ EvpAeadCipherRo ro c ∧
          ∃ (secBs : List UInt8),
            secBs.length = c.hash.digestLen ∧
            BytesReadable ro m secPtr secBs ∧
            recBuffersAlias secPtr secLen aeadFieldPtr 608#64 = false ∧
            (secPtr = dstPtr ∨ recBuffersAlias secPtr secLen dstPtr secLen = false) ∧
            if hs.key_len.toNat ≠ c.keyLen then
              let hs' :=
                if isRead ≠ 0#32 then
                  hs.set_read_aead (zeroSslAeadCtx hs.read_aead.ctx._pad0)
                else
                  hs.set_write_aead (zeroSslAeadCtx hs.write_aead.ctx._pad0)
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
            else
              let keys := Tls13.deriveTrafficKeys c secBs
              ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
                SslAeadCtxInv ro actx' c keys 0 →
                actx'.ctx._pad0 =
                  (if isRead ≠ 0#32 then hs.read_aead.ctx._pad0
                   else hs.write_aead.ctx._pad0) →
                actx'._pad0 = 0#32 →
                let hs' :=
                  if isRead ≠ 0#32 then
                    (hs.set_read_aead actx').set_read_traffic_secret
                      (c0ArrSetPrefix hs.read_traffic_secret secBs)
                  else
                    (hs.set_write_aead actx').set_write_traffic_secret
                      (c0ArrSetPrefix hs.write_traffic_secret secBs)
                (Eq (hs'.At hsPtr) ⋆ R) m' →
                Q (1#32, ()) m'

/-- Specification of `bssl_tls13_set_read_state(hs, sec, len)`:
delegates to `bsslTls13SetTrafficKeySpec ro` with `is_read = 1#32`. -/
def bsslTls13SetReadStateSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, secPtr, secLen, ()) m Q X =>
    bsslTls13SetTrafficKeySpec ro (hsPtr, 1#32, secPtr, secLen, ()) m Q X

/-- Specification of `bssl_tls13_set_write_state(hs, sec, len)`:
delegates to `bsslTls13SetTrafficKeySpec ro` with `is_read = 0#32`. -/
def bsslTls13SetWriteStateSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, secPtr, secLen, ()) m Q X =>
    bsslTls13SetTrafficKeySpec ro (hsPtr, 0#32, secPtr, secLen, ()) m Q X

/-- Deterministic specification of `bssl_tls13_derive_handshake_secrets(hs)`
(`tls13_enc.cc:361-376`), composing cleanly with `TranscriptStructMem` (zero unconstrained `th?`):
hashes `hs.transcript`, derives `client_handshake_secret` and
`server_handshake_secret` refining `Spec.ksDeriveHandshake`, and wipes stack `thash[48]`. -/
def bsslTls13DeriveHandshakeSecretsSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      match bt.getHash with
      | none => Q (0#32, ()) m
      | some th =>
        match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          bt.md? = some c.hash ∧
          let st' := Spec.ksDeriveHandshake (hsToKsState c hs) th
          let hs1 := hs.set_client_handshake_secret
            (c0ArrSetPrefix hs.client_handshake_secret st'.clientHsSecret)
          let hs' := hs1.set_server_handshake_secret
            (c0ArrSetPrefix hs1.server_handshake_secret st'.serverHsSecret)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Deterministic specification of `bssl_tls13_derive_application_secrets(hs)`
(`tls13_enc.cc:377-396`), composing cleanly with `TranscriptStructMem`: hashes `hs.transcript`,
derives `client_traffic_secret_0`, `server_traffic_secret_0`, and `exporter_secret` refining
`Spec.ksDeriveApplication`, and wipes stack `thash[48]`. -/
def bsslTls13DeriveApplicationSecretsSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      match bt.getHash with
      | none => Q (0#32, ()) m
      | some th =>
        match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          bt.md? = some c.hash ∧
          let st' := Spec.ksDeriveApplication (hsToKsState c hs) th
          let hs1 := hs.set_client_traffic_secret_0
            (c0ArrSetPrefix hs.client_traffic_secret_0 st'.clientTrafficSecret0)
          let hs2 := hs1.set_server_traffic_secret_0
            (c0ArrSetPrefix hs1.server_traffic_secret_0 st'.serverTrafficSecret0)
          let hs' := hs2.set_exporter_secret
            (c0ArrSetPrefix hs2.exporter_secret st'.exporterSecret)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Deterministic specification of `bssl_tls13_derive_resumption_secret(hs)`
(`tls13_enc.cc:414-438`), composing cleanly with `TranscriptStructMem`: hashes `hs.transcript`,
rejects `hash_len > 48` or invalid `cipher_id` with `0#32`, derives `resumption_master_secret`
refining `Spec.ksDeriveResumption`, and wipes stack `thash[48]`. -/
def bsslTls13DeriveResumptionSecretSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      match bt.getHash with
      | none => Q (0#32, ()) m
      | some th =>
        if 48 < hs.hash_len.toNat then Q (0#32, ()) m
        else match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          bt.md? = some c.hash ∧
          let st' := Spec.ksDeriveResumption (hsToKsState c hs) th
          let hs' := hs.set_resumption_master_secret
            (c0ArrSetPrefix hs.resumption_master_secret st'.resumptionMasterSecret)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Deterministic specification of `bssl_tls13_rotate_traffic_key(hs, is_read)`
(`tls13_enc.cc:397-413`):
- rejects null `hs`, null `hs.method`, inbound `is_read ≠ 0 ∧ key_update_count ≥ 32`
  (`BSSL_MAX_KEY_UPDATES`, outbound is NOT gated and does NOT increment `key_update_count`),
  `hash_len ∉ {32, 48}`, or invalid `cipher_id` with `0#32`;
- ratchets `{read,write}_traffic_secret` via `Spec.rotateTrafficSecret` (`"traffic upd"`), wipes
  stack `next_sec[48]`, and dispatches `.callInd hs->method->set_{read,write}_state`;
- on valid `hs.key_len = c.keyLen`: deterministically returns `1#32` with `SslAeadCtxInv ro
  actx' c (Tls13.deriveTrafficKeys c nextSec) 0` and increments `key_update_count` iff
  `is_read ≠ 0`;
- on mismatched `hs.key_len`: zeroes `{read,write}_traffic_secret[48]` (and `{read,write}_aead`
  if `key_len ∈ {16, 32}`) and deterministically returns `0#32`. -/
def bsslTls13RotateTrafficKeySpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (hsPtr, isRead, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        HsPtrValid hsPtr ∧ (Eq (hs.At hsPtr) ⋆ R) m ∧
        if hs.method = 0#64 then Q (0#32, ()) m
        else if isRead ≠ 0#32 ∧ 32 ≤ hs.key_update_count.toNat then Q (0#32, ()) m
        else if hs.hash_len ≠ 32#8 ∧ hs.hash_len ≠ 48#8 then Q (0#32, ()) m
        else match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          m.inter ro.mem = ∅ ∧
          hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
          ∃ (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
            (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧
            let oldSec :=
              (c0ArrToByteList (if isRead ≠ 0#32 then hs.read_traffic_secret
                else hs.write_traffic_secret)).take c.hash.digestLen
            let nextSec := Spec.rotateTrafficSecret c.hash oldSec
            if hs.key_len.toNat = c.keyLen then
              EvpAeadCipherRo ro c ∧
              let keys := Tls13.deriveTrafficKeys c nextSec
              ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
                SslAeadCtxInv ro actx' c keys 0 →
                actx'.ctx._pad0 =
                  (if isRead ≠ 0#32 then hs.read_aead.ctx._pad0
                   else hs.write_aead.ctx._pad0) →
                actx'._pad0 = 0#32 →
                let hs' :=
                  if isRead ≠ 0#32 then
                    ((hs.set_read_traffic_secret
                      (c0ArrSetPrefix hs.read_traffic_secret nextSec)).set_read_aead
                        actx').set_key_update_count (hs.key_update_count + 1#32)
                  else
                    (hs.set_write_traffic_secret
                      (c0ArrSetPrefix hs.write_traffic_secret nextSec)).set_write_aead actx'
                (Eq (hs'.At hsPtr) ⋆ R) m' →
                Q (1#32, ()) m'
            else if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
              EvpAeadCipherRo ro c ∧
              let hs' :=
                if isRead ≠ 0#32 then
                  (hs.set_read_aead
                    (zeroSslAeadCtx hs.read_aead.ctx._pad0)).set_read_traffic_secret
                      (c0ArrZero 48)
                else
                  (hs.set_write_aead
                    (zeroSslAeadCtx hs.write_aead.ctx._pad0)).set_write_traffic_secret
                      (c0ArrZero 48)
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
            else
              let hs' :=
                if isRead ≠ 0#32 then hs.set_read_traffic_secret (c0ArrZero 48)
                else hs.set_write_traffic_secret (c0ArrZero 48)
              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'

/-- Deterministic specification of `bssl_tls13_finished_mac(hs, out, out_len, is_server)`
(`tls13_enc.cc:439-470`), composing cleanly with `TranscriptStructMem`:
expands `"finished"` from `{server,client}_handshake_secret`, hashes `hs.transcript`, computes
`Spec.ksFinishedMac` via `hmac_sha{256,384}`, writes `*out_len = c.hash.digestLen`, wipes stack
`fkey[48]`, `thash[48]`, and `ws[1200]`, and returns `1#32` (or `0#32` with `m` untouched on
invalid `cipher_id` or uninitialized/errored transcript). -/
def bsslTls13FinishedMacSpec (ro : RoState) : Spec [i64, i64, i64, i32] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, isServer, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R0 : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ R0) m ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (0#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
        match bt.getHash with
        | none => Q (0#32, ()) m
        | some th =>
          bt.md? = some c.hash ∧
          ∃ (R : Mem 64 → Prop),
            (Eq (hs.At hsPtr) ⋆ region outPtr c.hash.digestLen ⋆
              region outLenPtr 8 ⋆ R) m ∧
            let mac := Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th
            ∀ m',
              (Eq (hs.At hsPtr) ⋆ Eq (mac.At outPtr) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 c.hash.digestLen) ⋆ R) m' →
              Q (1#32, ()) m'

/-- `ro`-aware specification of `bssl_tls13_fail_closed(hs, alert)` (`handshake.cc:500-690`,
returning `void`):
- on `hs == nullptr`: returns immediately without touching memory;
- on non-null `hs`: sets `state = 255#32`, `wait = 0#32` (`BSSL_WAIT_ERROR`), `dead = 1#8`,
  `last_alert = alert`, `hrr_cookie_len = 0#16`, zeroes all `19` secret/ECDHE/cookie/P-256/
  transcript-hash buffers, conditionally wipes `transcript.buffer[0..buffer_len)`, locks
  `transcript.{buffer_len, md, error}` to `(0, 0, 1)`, and cleans up both `read_aead` and
  `write_aead` composing directly with `SslAeadCtx.bsslAeadCtxCleanupSpec ro`. -/
def bsslTls13FailClosedSpec (ro : RoState) : Spec [i64, i32] [] :=
  fun (hsPtr, alert, ()) m Q _ =>
    if hsPtr = 0#64 then Q () m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (hs.read_aead.ctx.aead ≠ 0#64 →
          m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.read_aead.ctx.aead) ∧
        (hs.write_aead.ctx.aead ≠ 0#64 →
          m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.write_aead.ctx.aead) ∧
        if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
          (Eq (hs.At hsPtr) ⋆
            region hs.transcript.buffer hs.transcript.buffer_len.toNat ⋆ R) m ∧
          ∀ m',
            (Eq ((hsFailClosed hs alert).At hsPtr) ⋆
              Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At
                hs.transcript.buffer) ⋆ R) m' →
            Q () m'
        else
          (Eq (hs.At hsPtr) ⋆ R) m ∧
          ∀ m', (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ R) m' → Q () m'

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
