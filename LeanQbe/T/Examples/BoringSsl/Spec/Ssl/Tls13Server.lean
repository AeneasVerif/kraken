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
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical BoringSSL TLS 1.3 Server Handshake & FSM Specs (`Spec.Ssl.Tls13Server`)

Pure `[P-Spec]` canonical specifications (`0` theorems, `0` `meta import`, `0` `Proof.*` imports)
for all `34` C++0 functions in `Src/Ssl/Tls13Server.lean` (mirroring upstream `ssl/tls13_server.cc`,
`ssl/handshake_server.cc`, and `ssl/tls_record.cc`):
1. Chunk 1 (`10` fns): ClientHello parsing (`chpU16Spec`, `chpPutU16Spec`, `chpPutU24Spec`,
   `chpHasU16Spec`, `chpFindKsSpec`, `chpParseExtsSpec`, `chpParseChCoreSpec`,
   `bsslParseTls13ChRawSpec` [`#128`], `bsslParseTls13ChCtxSpec` [`#129`]) and exact byte-for-byte
   ServerHello/HRR emission (`bsslEmitTls13ShRecSpec` [`#130`] for X25519 & P-256).
2. Chunk 2 (`11` fns): Server flight helpers (`fltPutU16Spec`, `fltPutU24Spec`, `fltFailSpec`,
   `srvAppendSealedSpec`, `srvEmitEeCertSpec`, `srvEmitCvSpec`, `srvEmitFinSpec`,
   `srvInstallHsKeysSpec`, `srvInstallAppWriteSpec`, `srvComputeEcdheSpec`) and full server flight
   (`bsslSrvSendFlightSpec` [`#131`], covering null/cap guards, error paths, and exact wire flight).
3. Chunk 3 (`13` fns): Server FSM (`fsmU16Spec`, `fsmU24Spec`, `fsmFailSpec`, `fsmFailEmitSpec`,
   `srvSendHrrSpec`, `srvDispatchChSpec`, `srvStepChSpec`, `srvFinVerifyAndSwitchSpec`), unified
   `bsslTls13ServerFinStepSpec` (`#132`), unified `bsslTls13ServerStepSpec` (`#133`) refining
   `Spec.tls13ServerStep`, previously missing streaming `bsslTls13ServerFeedBytesSpec` (`#134`,
   with `16384`-byte `out_cap` guard), `bsslTls13ServerProtocolMethodSpec` (`#135`), and unified
   `bsslTls13ServerInitSpec` (`#136`).
4. Canonical `34`-row `specs` table matching `Src.Ssl.Tls13Server` 1-to-1.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, Zeroization Models, & Wire Encoders/Parsers -/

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

/-- Big-endian 16-bit read at offset `off`. -/
def beU16 (bs : List UInt8) (off : Nat) : BitVec 16 :=
  ((bs.getD off 0).toBitVec.setWidth 16 <<< 8) ||| (bs.getD (off + 1) 0).toBitVec.setWidth 16

/-- Big-endian 24-bit read at offset `off`. -/
def beU24 (bs : List UInt8) (off : Nat) : BitVec 32 :=
  ((bs.getD off 0).toBitVec.setWidth 32 <<< 16) |||
  ((bs.getD (off + 1) 0).toBitVec.setWidth 32 <<< 8) |||
  (bs.getD (off + 2) 0).toBitVec.setWidth 32

/-- Big-endian 2-byte encoding of `BitVec 16`. -/
def u16BeBytes (v : BitVec 16) : List UInt8 :=
  encodeU16BE v.toNat

/-- Big-endian 3-byte encoding of low 24 bits of `BitVec 64`. -/
def u24BeBytes (v : BitVec 64) : List UInt8 :=
  encodeU24BE v.toNat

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

/-- Exact server-context fail-closed state (`flt_fail` / `fsm_fail`). -/
noncomputable def srvCtxFailClosed (ctx : SSL_SERVER_CTX) (alert : BitVec 32) : SSL_SERVER_CTX :=
  (ctx.set_hs (hsFailClosed ctx.hs alert)).set_srv_state 255#32

/-- Exact 5-buffer post-ClientFinished ephemeral zeroization & completion fields
(`srv_fin_verify_and_switch`). -/
def hsSrvFinComplete (hs : SSL_HANDSHAKE) : SSL_HANDSHAKE :=
  { hs with
    secret := c0ArrZero 48
    client_handshake_secret := c0ArrZero 48
    server_handshake_secret := c0ArrZero 48
    ecdhe_private := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    finished_verified := 1#8
    in_handshake := 0#8
    state := 14#32
    wait := 1#32 }

/-- Exact `bssl_hs_zero_all` post-state preserving `hs0.transcript` and `EVP_AEAD_CTX` tail pad.
-/
def hsZeroFrom (hs0 : SSL_HANDSHAKE) : SSL_HANDSHAKE :=
  { hs0 with
    state := 0#32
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
    read_aead := aeadCtxZeroFrom hs0.read_aead
    write_aead := aeadCtxZeroFrom hs0.write_aead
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

/-- Exact `(hs_buf, hs_buf_cap)` carve-out computed by `bssl_tls13_server_init`. -/
def srvInitHsBuf (workBuf workCap : BitVec 64) : BitVec 64 × BitVec 64 :=
  if workBuf ≠ 0#64 ∧ 34000 ≤ workCap.toNat then
    (workBuf + 16896#64, workCap - 16896#64)
  else if workBuf ≠ 0#64 ∧ 16384 ≤ workCap.toNat then
    let half := workCap >>> 1
    (workBuf + half, workCap - half)
  else (0#64, 0#64)

/-- Base `SSL_SERVER_CTX` produced by `bssl_tls13_server_init` prior to `cred` copy (exact post
state when certificate extraction fails: `cred` stays all-zero, `send_ccs = 0`). -/
def srvInitCtxBase (ctx0 : SSL_SERVER_CTX) (trBuf trCap workBuf workCap srvMethodPtr x509Ptr :
    BitVec 64) : SSL_SERVER_CTX :=
  let (hb, hcap) := srvInitHsBuf workBuf workCap
  let hsBase : SSL_HANDSHAKE :=
    { hsZeroFrom ctx0.hs with
      min_version := 0x0304#16
      max_version := 0x0304#16
      in_handshake := 1#8
      is_server := 1#8
      selected_group := 0x001d#16
      method := srvMethodPtr
      x509_method := x509Ptr
      work_buf := workBuf
      work_cap := workCap
      hs_buf := hb
      hs_buf_cap := hcap
      transcript := {
        md := 0#64
        active_hash_type := 0#32
        error := 0#32
        buffer_len := 0#64
        buffer_cap := trCap
        buffer := trBuf
        hash := hashCtxZero } }
  { hs := hsBase
    cred := { cert_der := 0#64, cert_der_len := 0#64,
              priv_seed := c0ArrZero 32, pubkey := c0ArrZero 32 }
    rbio := 0#64
    wbio := 0#64
    srv_state := 0#32
    send_ccs := 0#32
    in_buf := 0#64
    in_len := 0#64
    in_cap := 0#64 }

/-- Exact post-state of `bssl_tls13_server_init` on valid certificate extraction `pub32`. -/
def srvInitCtxOk (ctx0 : SSL_SERVER_CTX) (trBuf trCap workBuf workCap srvMethodPtr x509Ptr :
    BitVec 64) (cred : BSSL_SERVER_CRED) (pub32 : List UInt8) : SSL_SERVER_CTX :=
  let base := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
  { base with
    cred := {
      cert_der := cred.cert_der
      cert_der_len := cred.cert_der_len
      priv_seed := cred.priv_seed
      pubkey := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pub32 }
    srv_state := 0#32
    send_ccs := 1#32 }

/-- Canonical 6-byte middlebox compatibility ChangeCipherSpec record `[20, 3, 3, 0, 1, 1]`. -/
def ccsRecordBytes : List UInt8 :=
  [20, 0x03, 0x03, 0, 1, 1]

/-- Canonical 7-byte plaintext TLS 1.3 fatal alert record `[21, 3, 3, 0, 2, 2, alert & 0xff]`. -/
def plainFatalAlertBytes (alert : BitVec 32) : List UInt8 :=
  [21, 0x03, 0x03, 0, 2, 2, UInt8.ofNat (alert.toNat % 256)]

/-- P-256 fallback scalar clamp (`priv[0] &= 0x7f; priv[31] |= 1`). -/
def p256ClampPrivate (priv : C0Arr (BitVec 8) 32) : C0Arr (BitVec 8) 32 :=
  (priv.set 0 (priv.get 0 &&& 0x7f#8)).set 31 (priv.get 31 ||| 1#8)

/-- Pure `chp_has_u16` scanning 2-byte big-endian entries from offset `i`. -/
def chpHasU16From (bs : List UInt8) (needle : BitVec 16) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i < bs.length then
      if beU16 bs i == needle then true else chpHasU16From bs needle fuel (i + 2)
    else false

/-- Pure specification of `chp_has_u16(p, byte_len, needle)`. -/
def chpHasU16Pure (bs : List UInt8) (needle : BitVec 16) : Bool :=
  if bs.length % 2 != 0 then false else chpHasU16From bs needle bs.length 0

/-- Server-preference TLS 1.3 cipher selection (`0x1301 > 0x1302 > 0x1303 > 0`). -/
def chpSelectCipher (mask : BitVec 8) : BitVec 16 :=
  if (mask &&& 1#8) != 0#8 then 0x1301#16
  else if (mask &&& 2#8) != 0#8 then 0x1302#16
  else if (mask &&& 4#8) != 0#8 then 0x1303#16
  else 0#16

/-- Scan cipher-suite vector `bs[off .. off + len)` updating the 3-bit preference mask. -/
def chpScanCiphersFrom (bs : List UInt8) (off len : Nat) :
    Nat → Nat → BitVec 8 → BitVec 8
  | 0, _, mask => mask
  | fuel + 1, i, mask =>
    if i < len then
      let c := beU16 bs (off + i)
      let mask' :=
        if c == 0x1301#16 then mask ||| 1#8
        else if c == 0x1302#16 then mask ||| 2#8
        else if c == 0x1303#16 then mask ||| 4#8
        else mask
      chpScanCiphersFrom bs off len fuel (i + 2) mask'
    else mask

/-- Result of parsing `key_share` entries (`chp_find_ks`). -/
inductive KsParseRes
  | err (code : BitVec 32)
  | ok (x25519? p256? : Option (List UInt8))
  deriving DecidableEq, Repr

/-- Pure specification of `chp_find_ks` (dual X25519 32B + P-256 65B, dup/bad-len `-47`). -/
def chpFindKsGo (bs : List UInt8) :
    Nat → Nat → List (BitVec 16) → Option (List UInt8) → Option (List UInt8) → KsParseRes
  | 0, _, _, ox, op => .ok ox op
  | fuel + 1, kp, seen, ox, op =>
    if kp < bs.length then
      if kp + 4 > bs.length then .err (-50#32)
      else
        let grp := beU16 bs kp
        let klen := (beU16 bs (kp + 2)).toNat
        let kp' := kp + 4
        if klen == 0 || kp' + klen > bs.length then .err (-50#32)
        else if seen.contains grp then .err (-47#32)
        else
          let seen' := if seen.length < 16 then seen ++ [grp] else seen
          if grp == 0x001d#16 then
            if klen != 32 then .err (-47#32)
            else chpFindKsGo bs fuel (kp' + klen) seen' (some ((bs.drop kp').take 32)) op
          else if grp == 0x0017#16 then
            if klen != 65 then .err (-47#32)
            else chpFindKsGo bs fuel (kp' + klen) seen' ox (some ((bs.drop kp').take 65))
          else chpFindKsGo bs fuel (kp' + klen) seen' ox op
    else .ok ox op

def chpFindKsPure (bs : List UInt8) : KsParseRes :=
  chpFindKsGo bs bs.length 0 [] none none

/-- Result of parsing ClientHello extensions (`chp_parse_exts`). -/
inductive ExtParseRes
  | err (code : BitVec 32)
  | ok (f0 f1 f2 f3 : BitVec 8) (x25519? p256? : Option (List UInt8))
  deriving DecidableEq, Repr

/-- Pure specification of `chp_parse_exts` starting from initial flags `(f0, f1, f2, f3)`. -/
def chpParseExtsGo (bs : List UInt8) :
    Nat → Nat → List (BitVec 16) → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8 →
    Option (List UInt8) → Option (List UInt8) → ExtParseRes
  | 0, _, _, f0, f1, f2, f3, ox, op => .ok f0 f1 f2 f3 ox op
  | fuel + 1, pos, seen, f0, f1, f2, f3, ox, op =>
    if pos < bs.length then
      if pos + 4 > bs.length then .err (-50#32)
      else
        let et := beU16 bs pos
        let el := (beU16 bs (pos + 2)).toNat
        let p' := pos + 4
        if p' + el > bs.length then .err (-50#32)
        else if seen.contains et then .err (-47#32)
        else
          let seen' := if seen.length < 32 then seen ++ [et] else seen
          let extData := (bs.drop p').take el
          if et == 0x002b#16 then
            if el < 3 || 1 + (bs.getD p' 0).toNat != el || ((el - 1) % 2 != 0) then .err (-50#32)
            else
              let f0' := (f0 ||| 1#8) |||
                (if chpHasU16Pure (extData.drop 1) 0x0304#16 then 2#8 else 0#8)
              chpParseExtsGo bs fuel (p' + el) seen' f0' f1 f2 f3 ox op
          else if et == 0x000a#16 then
            if el < 4 || 2 + (beU16 bs p').toNat != el || ((el - 2) % 2 != 0) then .err (-50#32)
            else
              let g1 := f1 ||| 1#8
              let g2 := if chpHasU16Pure (extData.drop 2) 0x001d#16 then g1 ||| 2#8 else g1
              let f1' := if chpHasU16Pure (extData.drop 2) 0x0017#16 then g2 ||| 4#8 else g2
              chpParseExtsGo bs fuel (p' + el) seen' f0 f1' f2 f3 ox op
          else if et == 0x000d#16 then
            if el < 4 || 2 + (beU16 bs p').toNat != el || ((el - 2) % 2 != 0) then .err (-50#32)
            else
              let f2' := (f2 ||| 1#8) |||
                (if chpHasU16Pure (extData.drop 2) 0x0807#16 then 2#8 else 0#8)
              chpParseExtsGo bs fuel (p' + el) seen' f0 f1 f2' f3 ox op
          else if et == 0x0033#16 then
            if el < 2 || 2 + (beU16 bs p').toNat != el then .err (-50#32)
            else match chpFindKsPure (extData.drop 2) with
              | .err e => .err e
              | .ok ox' op' =>
                let nx := match ox' with | some x => some x | none => ox
                let np := match op' with | some p => some p | none => op
                chpParseExtsGo bs fuel (p' + el) seen' f0 f1 f2 1#8 nx np
          else chpParseExtsGo bs fuel (p' + el) seen' f0 f1 f2 f3 ox op
    else .ok f0 f1 f2 f3 ox op

def chpParseExtsPure (bs : List UInt8) (f0 f1 f2 f3 : BitVec 8 := 0#8) : ExtParseRes :=
  chpParseExtsGo bs bs.length 0 [] f0 f1 f2 f3 none none

/-- Parsed ClientHello result matching `chp_parse_ch_core`. -/
inductive ChCoreRes
  | err (code : BitVec 32)
  | ok (cipher : BitVec 16) (sid : List UInt8) (grpBits : BitVec 8)
       (x25519? p256? : Option (List UInt8))
  deriving DecidableEq, Repr

/-- Pure specification of `chp_parse_ch_core` enforcing all RFC 8446 ClientHello rules. -/
def chpParseChCorePure (body : List UInt8) : ChCoreRes :=
  if body.length < 42 then .err (-50#32)
  else if beU16 body 0 < 0x0300#16 then .err (-70#32)
  else
    let sidLen := (body.getD 34 0).toNat
    let pos0 := 35 + sidLen
    if sidLen > 32 || pos0 + 2 > body.length then .err (-50#32)
    else
      let sid := (body.drop 35).take sidLen
      let csLen := (beU16 body pos0).toNat
      let pos1 := pos0 + 2
      if csLen < 2 || csLen % 2 != 0 || pos1 + csLen + 1 > body.length then .err (-50#32)
      else
        let chosen := chpSelectCipher (chpScanCiphersFrom body pos1 csLen csLen 0 0#8)
        let pos2 := pos1 + csLen
        let compLen := (body.getD pos2 0).toNat
        if compLen == 0 || pos2 + 1 + compLen > body.length then .err (-50#32)
        else
          let badComp := compLen != 1 || body.getD (pos2 + 1) 0 != 0
          let pos3 := pos2 + 1 + compLen
          if pos3 == body.length then .err (-70#32)
          else if pos3 + 2 > body.length then .err (-50#32)
          else
            let extsLen := (beU16 body pos3).toNat
            let pos4 := pos3 + 2
            if pos4 + extsLen != body.length then .err (-50#32)
            else match chpParseExtsPure ((body.drop pos4).take extsLen) with
              | .err e => .err e
              | .ok f0 f1 f2 f3 ox op =>
                if (f0 &&& 2#8) == 0#8 then .err (-70#32)
                else if badComp then .err (-47#32)
                else if chosen == 0#16 then .err (-40#32)
                else if f2 == 0#8 then .err (-109#32)
                else if (f2 &&& 2#8) == 0#8 then .err (-40#32)
                else if (f1 &&& 1#8) == 0#8 then .err (-109#32)
                else if (f1 &&& 6#8) == 0#8 then .err (-40#32)
                else if f3 == 0#8 then .err (-109#32)
                else .ok chosen sid f1 ox op

/-- Exact byte-for-byte wire record (`5B` header + `ServerHello` / `HelloRetryRequest`) emitted
by `bssl_emit_tls13_sh_rec` for both X25519 (`32` B) and P-256 (`65` B). -/
def emitShRecBytes (grp cipher : BitVec 16) (isHrr : Bool)
    (sid rand32 pubX25519 pubP256 : List UInt8) : List UInt8 :=
  let g : BitVec 16 := if grp == 0x0017#16 then 0x0017#16 else 0x001d#16
  let ksPubLen : Nat := if g == 0x0017#16 then 65 else 32
  let extsLen : Nat := if isHrr then 12 else 14 + ksPubLen
  let bodyLen : Nat := 40 + sid.length + extsLen
  let msgLen : Nat := 4 + bodyLen
  let recHdr : List UInt8 := [22, 3, 3] ++ u16BeBytes (BitVec.ofNat 16 msgLen)
  let shHdr : List UInt8 := [2] ++ u24BeBytes (BitVec.ofNat 64 bodyLen) ++ [3, 3] ++ rand32 ++
    [UInt8.ofNat sid.length] ++ sid ++ u16BeBytes cipher ++ [0] ++
    u16BeBytes (BitVec.ofNat 16 extsLen)
  let svExt : List UInt8 := u16BeBytes 0x002b#16 ++ u16BeBytes 2#16 ++ u16BeBytes 0x0304#16
  let ksExt : List UInt8 :=
    u16BeBytes 0x0033#16 ++
    if isHrr then u16BeBytes 2#16 ++ u16BeBytes g
    else u16BeBytes (BitVec.ofNat 16 (4 + ksPubLen)) ++ u16BeBytes g ++
      u16BeBytes (BitVec.ofNat 16 ksPubLen) ++ (if g == 0x0017#16 then pubP256 else pubX25519)
  recHdr ++ shHdr ++ svExt ++ ksExt

/-- Exact 6-byte empty `EncryptedExtensions` handshake message (`srv_emit_ee_cert`). -/
def srvEeMsgBytes : List UInt8 :=
  [8, 0, 0, 2, 0, 0]

/-- Exact single-entry `Certificate` handshake message (`srv_emit_ee_cert`). -/
def srvCertMsgBytes (certDer : List UInt8) : List UInt8 :=
  [11] ++ encodeU24BE (9 + certDer.length) ++ [0] ++ encodeU24BE (5 + certDer.length) ++
    encodeU24BE certDer.length ++ certDer ++ [0, 0]

/-- Exact 72-byte Ed25519 `CertificateVerify` handshake message (`srv_emit_cv`). -/
def srvCvMsgBytes (sig64 : List UInt8) : List UInt8 :=
  [15, 0, 0, 68] ++ encodeU16BE 0x0807 ++ encodeU16BE 64 ++ sig64

/-- Exact `Finished` handshake message (`srv_emit_fin`). -/
def srvFinMsgBytes (mac : List UInt8) : List UInt8 :=
  [20] ++ encodeU24BE mac.length ++ mac

/-- Pure alert outcome matching `bssl_tls13_process_alert` + `arc == 0` close-notify reject. -/
inductive SrvAlertOutcome
  | warningUserCanceled (nextWarnCount : BitVec 8)
  | peerFatal (peerRec : BitVec 8) (alert : BitVec 32)
  | closeNotifyReject
  | failEmit (alert : BitVec 32)
  deriving DecidableEq, Repr

def srvAlertOutcome (hs : SSL_HANDSHAKE) (alertBs : List UInt8) : SrvAlertOutcome :=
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

/-- Structural consistency of `SSL_AEAD_CTX` with an active TLS 1.3 cipher + traffic keys. -/
def SslAeadMatches (actx : SSL_AEAD_CTX) (st? : Option (Tls13Cipher × Tls13TrafficKeys)) : Prop :=
  match st? with
  | none => actx.ctx.aead = 0#64
  | some (c, keys) =>
    actx.ctx.aead ≠ 0#64 ∧ actx.cipher_id = (cipherToId c).toBitVec ∧
    actx.version = 0x0304#16 ∧ actx.secret_len = BitVec.ofNat 8 c.keyLen ∧
    keys.key.length = c.keyLen ∧ keys.iv.length = 12 ∧
    c0ArrToByteList actx.fixed_nonce = keys.iv

/-- Exact bytes emitted by `bssl_tls13_fail_emit` on a server handshake context. -/
def srvFailEmitBytes (hs : SSL_HANDSHAKE) (alert : BitVec 32) (allowPlain : Bool)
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

/-- Exact post-`SSL_HANDSHAKE` after `bssl_tls13_fail_emit`. -/
noncomputable def hsAfterSrvFailEmit (hs : SSL_HANDSHAKE) (alert : BitVec 32)
    (outPtr outLenPtr : BitVec 64) : SSL_HANDSHAKE :=
  let hs1 :=
    if outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧
       hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 then
      hs.set_ccs_sent 1#8
    else hs
  hsFailClosed hs1 alert

/-- Exact post-`SSL_SERVER_CTX` after `fsm_fail_emit`. -/
noncomputable def srvCtxAfterFailEmit (ctx : SSL_SERVER_CTX) (alert : BitVec 32)
    (outPtr outLenPtr : BitVec 64) : SSL_SERVER_CTX :=
  (ctx.set_hs (hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr)).set_srv_state 255#32

/-- Separation-logic postcondition for `out` / `*out_len` after `bssl_tls13_fail_emit`. -/
def SrvFailEmitOutMem (hs : SSL_HANDSHAKE) (alert : BitVec 32) (allowPlain : Bool)
    (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys))
    (outPtr outLenPtr : BitVec 64) (outCap : Nat) : Mem 64 → Prop :=
  if outPtr = 0#64 ∨ outLenPtr = 0#64 then
    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
    (if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64)
  else
    let bs := srvFailEmitBytes hs alert allowPlain wrAead?
    Eq (bs.At outPtr) ⋆ region (outPtr + BitVec.ofNat 64 bs.length) (outCap - bs.length) ⋆
      cell64 outLenPtr (BitVec.ofNat 64 bs.length)

/-- Separation-logic footprint of `SSL_TRANSCRIPT.buffer` when non-null. -/
def TrBufMem (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : Mem 64 → Prop :=
  if tr.buffer = 0#64 then emp else Eq (trBuf.At tr.buffer)

/-- Well-formedness of `SSL_TRANSCRIPT` paired with `trBuf`. -/
def TrBufWf (tr : SSL_TRANSCRIPT) (trBuf : List UInt8) : Prop :=
  tr.buffer = 0#64 ∨
    (tr.buffer_cap = BitVec.ofNat 64 trBuf.length ∧ tr.buffer_len.toNat ≤ trBuf.length)

/-- Optional handshake reassembly buffer memory (`hs_buf != null && hs_buf_cap > 0`). -/
def HsBufMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then Eq (hsBufBs.At hs.hs_buf) else emp

/-- Workspace footprint for server handlers (`work_buf` prefix + optional `hs_buf`). -/
def SrvWorkMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  let wlim :=
    if hs.hs_buf ≠ 0#64 ∧ hs.work_buf < hs.hs_buf then (hs.hs_buf - hs.work_buf).toNat
    else hs.work_cap.toNat
  (if hs.work_buf = 0#64 then emp else region hs.work_buf wlim) ⋆ HsBufMem hs hsBufBs

/-- Faithful refinement invariant linking concrete C++0 `SSL_SERVER_CTX` states (`0, 1, 2, 3, 4,
5, 255` from `Src/Header.lean`) to `Spec.ServerHandshakeSpecState` (`Spec.Ref.Tls13`). -/
def ServerCtxRefines (ctx : SSL_SERVER_CTX) (st : ServerHandshakeSpecState) : Prop :=
  match st.srvState with
  | .srvReadClientHello => ctx.srv_state = 0#32 ∧ ctx.hs.dead = 0#8
  | .srvReadClientHelloAfterHrr =>
      ctx.srv_state = 1#32 ∧ ctx.hs.dead = 0#8 ∧ ctx.hs.hrr_received ≠ 0#8
  | .srvSendServerHello => ctx.srv_state = 2#32 ∧ ctx.hs.dead = 0#8
  | .srvSendServerFlight => ctx.srv_state = 3#32 ∧ ctx.hs.dead = 0#8
  | .srvReadClientFinished => ctx.srv_state = 4#32 ∧ ctx.hs.dead = 0#8
  | .srvDone => ctx.srv_state = 5#32 ∧ ctx.hs.dead = 0#8 ∧ ctx.hs.finished_verified = 1#8
  | .srvDead => ctx.srv_state = 255#32 ∨ ctx.hs.dead ≠ 0#8

/-- Result of splitting a streaming byte buffer into complete TLS records (`≤ 16704` B body). -/
inductive SrvRecSplitResult
  | ok (recs : List (List UInt8)) (rem : List UInt8)
  | overflow (recs : List (List UInt8)) (rem : List UInt8)
  deriving DecidableEq, Repr

def splitSrvRecordsAux (buf : List UInt8) : Nat → SrvRecSplitResult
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
          match splitSrvRecordsAux (buf.drop rlen) fuel with
          | .ok rest rem => .ok (recBs :: rest) rem
          | .overflow rest rem => .overflow (recBs :: rest) rem

def splitSrvRecords (buf : List UInt8) : SrvRecSplitResult :=
  splitSrvRecordsAux buf buf.length

/-! ## 2. Chunk 1: ClientHello Parser & ServerHello/HRR Emission (`10` fns, `#128–#130`) -/

/-- Canonical spec for `chp_u16(p)`: reads 2-byte big-endian `u16` from RAM or `.rodata`. -/
def chpU16Spec (ro : RoState) : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 : UInt8), BytesReadable ro m p [b0, b1] ∧ Q (beU16 [b0, b1] 0, ()) m

/-- Canonical spec for `chp_put_u16(p, v)`: writes `encodeU16BE v.toNat` into `region p 2`. -/
def chpPutU16Spec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 2 ⋆ R) m ∧
      ∀ m', (Eq ((u16BeBytes v).At p) ⋆ R) m' → Q () m'

/-- Canonical spec for `chp_put_u24(p, v)`: writes `encodeU24BE v.toNat` into `region p 3`. -/
def chpPutU24Spec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 3 ⋆ R) m ∧
      ∀ m', (Eq ((u24BeBytes v).At p) ⋆ R) m' → Q () m'

/-- Canonical spec for `chp_has_u16(p, byte_len, needle)`:
odd `byte_len` immediately returns `0` without reading `p`; even `byte_len` refines
`chpHasU16Pure` over RAM or `.rodata`. -/
def chpHasU16Spec (ro : RoState) : Spec [i64, i64, i16] [i32] :=
  fun (p, byteLen, needle, ()) m Q _ =>
    if byteLen.toNat % 2 ≠ 0 then Q (0#32, ()) m
    else
      ∃ (bs : List UInt8), bs.length = byteLen.toNat ∧ BytesReadable ro m p bs ∧
        Q (if chpHasU16Pure bs needle = true then 1#32 else 0#32, ()) m

/-- Canonical spec for `chp_find_ks(p, kl, out_x25519, out_p256, ks_flags)`:
supports nullable `out_x25519` and `out_p256`, RAM or `.rodata` input `p`, and refines
`chpFindKsPure`. -/
def chpFindKsSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (p, kl, outX, outP, ksFlags, ()) m Q _ =>
    ∃ (bs : List UInt8) (f0 f1 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = kl.toNat ∧
      let xReg := if outX = 0#64 then emp else region outX 32
      let pReg := if outP = 0#64 then emp else region outP 65
      (xReg ⋆ pReg ⋆ cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R) m ∧
      (kl ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
      match chpFindKsPure bs with
      | .err code =>
        ∀ (f0' f1' : BitVec 8) m',
          (xReg ⋆ pReg ⋆ cell (t := i8) ksFlags f0' ⋆
            cell (t := i8) (ksFlags + 1#64) f1' ⋆ R) m' → Q (code, ()) m'
      | .ok ox op =>
        let xPost :=
          if outX = 0#64 then emp
          else match ox with | some x => Eq (x.At outX) | none => region outX 32
        let pPost :=
          if outP = 0#64 then emp
          else match op with | some p2 => Eq (p2.At outP) | none => region outP 65
        let f0' := if ox.isSome then 1#8 else f0
        let f1' := if op.isSome then 1#8 else f1
        ∀ m', (xPost ⋆ pPost ⋆ cell (t := i8) ksFlags f0' ⋆
          cell (t := i8) (ksFlags + 1#64) f1' ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical spec for `chp_parse_exts(p, end_pos, out_x25519, out_p256, flags)`:
supports nullable `out_x25519`/`out_p256`, RAM or `.rodata` input, and refines `chpParseExtsPure`.
-/
def chpParseExtsSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (p, endPos, outX, outP, flagsPtr, ()) m Q _ =>
    ∃ (bs : List UInt8) (f0 f1 f2 f3 f4 f5 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = endPos.toNat ∧
      let xReg := if outX = 0#64 then emp else region outX 32
      let pReg := if outP = 0#64 then emp else region outP 65
      let flagsMem := fun (a0 a1 a2 a3 a4 a5 : BitVec 8) =>
        cell (t := i8) flagsPtr a0 ⋆ cell (t := i8) (flagsPtr + 1#64) a1 ⋆
        cell (t := i8) (flagsPtr + 2#64) a2 ⋆ cell (t := i8) (flagsPtr + 3#64) a3 ⋆
        cell (t := i8) (flagsPtr + 4#64) a4 ⋆ cell (t := i8) (flagsPtr + 5#64) a5
      (xReg ⋆ pReg ⋆ flagsMem f0 f1 f2 f3 f4 f5 ⋆ R) m ∧
      (endPos ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
      match chpParseExtsPure bs f0 f1 f2 f3 with
      | .err code =>
        ∀ m', (xReg ⋆ pReg ⋆ region flagsPtr 6 ⋆ R) m' → Q (code, ()) m'
      | .ok g0 g1 g2 g3 ox op =>
        let xPost :=
          if outX = 0#64 then emp
          else match ox with | some x => Eq (x.At outX) | none => region outX 32
        let pPost :=
          if outP = 0#64 then emp
          else match op with | some p2 => Eq (p2.At outP) | none => region outP 65
        let g4 := if ox.isSome then 1#8 else f4
        let g5 := if op.isSome then 1#8 else f5
        ∀ m', (xPost ⋆ pPost ⋆ flagsMem g0 g1 g2 g3 g4 g5 ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical spec for `chp_parse_ch_core(body_ptr, body_len, out_sid32, out_sid_len, out_x25519,
out_p256_and_flags)`:
- `body_len < 42` returns `-50` immediately with ZERO memory dereference.
- Supports nullable `out_sid32` & `out_x25519`, RAM or `.rodata` `body_ptr`, `region` outputs,
  and exact refinement of `chpParseChCorePure`. -/
def chpParseChCoreSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outXPtr, outP256FlagsPtr, ()) m Q _ =>
    if bodyLen.toNat < 42 then Q (-50#32, ()) m
    else
      ∃ (body : List UInt8) (R : Mem 64 → Prop),
        body.length = bodyLen.toNat ∧
        let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
        let xReg := if outXPtr = 0#64 then emp else region outXPtr 32
        (sidReg ⋆ region outSidLenPtr 8 ⋆ xReg ⋆ region outP256FlagsPtr 71 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        match chpParseChCorePure body with
        | .err code =>
          ∀ m', (sidReg ⋆ region outSidLenPtr 8 ⋆ xReg ⋆
            region outP256FlagsPtr 71 ⋆ R) m' → Q (code, ()) m'
        | .ok cipher sid grpBits ox op =>
          let sidPost :=
            if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)
          let xPost :=
            if outXPtr = 0#64 then emp
            else match ox with | some x => Eq (x.At outXPtr) | none => region outXPtr 32
          let pPost :=
            match op with | some p => Eq (p.At outP256FlagsPtr) | none => region outP256FlagsPtr 65
          ∀ (f0 f2 f3 : BitVec 8) m',
            (sidPost ⋆ cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ xPost ⋆ pPost ⋆
              cell (t := i8) (outP256FlagsPtr + 65#64) f0 ⋆
              cell (t := i8) (outP256FlagsPtr + 66#64) grpBits ⋆
              cell (t := i8) (outP256FlagsPtr + 67#64) f2 ⋆
              cell (t := i8) (outP256FlagsPtr + 68#64) f3 ⋆
              cell (t := i8) (outP256FlagsPtr + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
              cell (t := i8) (outP256FlagsPtr + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
              R) m' →
            Q (cipher.setWidth 32, ()) m'

/-- Canonical spec for `bssl_parse_tls13_ch_raw(body_ptr, body_len, out_sid32, out_sid_len,
out_peer_ks32, out_ks_len)` (Audit `#128`):
always clears `*out_ks_len := 0` first, allows nullable `out_sid32` & `out_peer_ks32`, accepts
RAM or `.rodata` `body_ptr`, and sets `*out_ks_len` to `32` (X25519), `65` (P-256), or `0` (HRR).
-/
def bsslParseTls13ChRawSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outKsPtr, outKsLenPtr, ()) m Q _ =>
    if bodyLen.toNat < 42 then
      ∃ (R : Mem 64 → Prop), (region outKsLenPtr 8 ⋆ R) m ∧
        ∀ m', (cell64 outKsLenPtr 0#64 ⋆ R) m' → Q (-50#32, ()) m'
    else
      ∃ (body : List UInt8) (R : Mem 64 → Prop),
        body.length = bodyLen.toNat ∧
        let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
        let ksReg := if outKsPtr = 0#64 then emp else region outKsPtr 32
        (sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ region outKsLenPtr 8 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        match chpParseChCorePure body with
        | .err code =>
          ∀ m', (sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆
            cell64 outKsLenPtr 0#64 ⋆ R) m' → Q (code, ()) m'
        | .ok cipher sid _ ox op =>
          let sidPost :=
            if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)
          let ksPost :=
            if outKsPtr = 0#64 then emp
            else match ox with | some x => Eq (x.At outKsPtr) | none => region outKsPtr 32
          let ksLen : BitVec 64 :=
            if ox.isSome then 32#64 else if op.isSome then 65#64 else 0#64
          ∀ m', (sidPost ⋆ cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ ksPost ⋆
            cell64 outKsLenPtr ksLen ⋆ R) m' → Q (cipher.setWidth 32, ()) m'

/-- Pure `SSL_HANDSHAKE` update & return code for `bssl_parse_tls13_ch_ctx` on successful
`chpParseChCorePure`.

**Documented `legacy_session_id_len` contract (Audit Sec. 4 #13):** on CH1 (`hs.hrr_received = 0`),
`bssl_parse_tls13_ch_ctx` records `hs.legacy_session_id_len := sid.length` WITHOUT copying `sid`
into `hs.legacy_session_id` (leaving `hs.legacy_session_id` unchanged for caller `srv_dispatch_ch`
to copy from `out_sid32`). -/
noncomputable def chCtxUpdate (hs : SSL_HANDSHAKE) (cipher : BitVec 16) (sid : List UInt8)
    (grpBits : BitVec 8) (ox op : Option (List UInt8)) : BitVec 32 × SSL_HANDSHAKE :=
  let hs1 :=
    match ox with
    | some x => hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x)
    | none => hs
  if hs.hrr_received ≠ 0#8 then
    let sidOk : Bool :=
      (cipher == hs.cipher_id) && (sid.length == hs.legacy_session_id_len.toNat) &&
      (sid.length == 0 || (sid == (c0ArrToByteList hs.legacy_session_id).take sid.length))
    if !sidOk then (-47#32, hs1)
    else if hs.selected_group == 0x0017#16 then
      match op with
      | some p => (1#32, hs1.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p))
      | none => (2#32, hs1)
    else (if ox.isSome then 1#32 else 2#32, hs1)
  else
    let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
    let hLen : BitVec 8 := if cipher == 0x1302#16 then 48#8 else 32#8
    let kLen : BitVec 8 := if cipher == 0x1301#16 then 16#8 else 32#8
    let hs2 :=
      ((((hs1.set_cipher_id cipher).set_hash_len hLen).set_key_len kLen).set_legacy_session_id_len
        (BitVec.ofNat 8 sid.length)).set_selected_group selGrp
    if selGrp == 0x0017#16 then
      match op with
      | some p => (1#32, hs2.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p))
      | none => (2#32, hs2)
    else (if ox.isSome then 1#32 else 2#32, hs2)

/-- Canonical spec for `bssl_parse_tls13_ch_ctx(hs, body_ptr, body_len, out_sid32, out_sid_len)`
(Audit `#129`):
asserts EXACT `hs'` (including `peer_pubkey`, `peer_ecdhe_p256`, `cipher_id`, `hash_len`,
`key_len`, `selected_group`, `legacy_session_id_len`, and exact preservation of every unmodified
field including `legacy_session_id` per the documented contract above). -/
def bsslParseTls13ChCtxSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, bodyPtr, bodyLen, outSidPtr, outSidLenPtr, ()) m Q _ =>
    if bodyLen.toNat < 42 then Q (-50#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (body : List UInt8) (R : Mem 64 → Prop),
        body.length = bodyLen.toNat ∧
        (hs.hrr_received ≠ 0#8 → hs.legacy_session_id_len.toNat ≤ 32) ∧
        let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
        (Eq (hs.At hsPtr) ⋆ sidReg ⋆ region outSidLenPtr 8 ⋆ R) m ∧
        BytesReadableDisj ro R m bodyPtr body ∧
        match chpParseChCorePure body with
        | .err code =>
          ∀ (pk' : C0Arr (BitVec 8) 32) m',
            (Eq ((hs.set_peer_pubkey pk').At hsPtr) ⋆ sidReg ⋆
              region outSidLenPtr 8 ⋆ R) m' → Q (code, ()) m'
        | .ok cipher sid grpBits ox op =>
          let (rc, hs') := chCtxUpdate hs cipher sid grpBits ox op
          let sidPost :=
            if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)
          (hs.hrr_received ≠ 0#8 → sid.length > 0 → outSidPtr ≠ 0#64) ∧
          ∀ m', (Eq (hs'.At hsPtr) ⋆ sidPost ⋆
            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (rc, ()) m'

/-- Canonical spec for `bssl_emit_tls13_sh_rec(hs, sid, sid_len_and_hrr, rand32, out_wire,
out_pos)` (Audit `#130`):
- Rejects null `hs`/`rand32`/`out_wire`/`out_pos`, `sid_len > 32`, or `sid_len > 0 ∧ sid = null`
  with `0#32` and zero memory requirements.
- Accepts arbitrary read-only aliasing among `hs`, `sid` (e.g. `&hs->legacy_session_id[0]`), and
  `rand32` (e.g. `&hs->server_random[0]` OR `.rodata` `&k_srv_hrr_random[0]`) via
  `BytesReadableDisj ro`.
- Writes exact byte-for-byte `emitShRecBytes` into `region (outWire + pos0) cap` (`bs.length ≤ cap`)
  for BOTH SH & HRR and BOTH X25519 & P-256, advancing `*out_pos` by `bs.length`. -/
def bsslEmitTls13ShRecSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, sidPtr, sidLenAndHrr, randPtr, outWire, outPosPtr, ()) m Q _ =>
    let sidLen := (sidLenAndHrr &&& 0xff#64).toNat
    let isHrr : Bool := decide (((sidLenAndHrr >>> 8) &&& 1#64) ≠ 0#64)
    if hsPtr = 0#64 ∨ randPtr = 0#64 ∨ outWire = 0#64 ∨ outPosPtr = 0#64 ∨
       32 < sidLen ∨ (0 < sidLen ∧ sidPtr = 0#64) then
      Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (sid rand32 : List UInt8) (pos0 : BitVec 64) (cap : Nat)
        (R : Mem 64 → Prop),
        sid.length = sidLen ∧ rand32.length = 32 ∧
        let bs := emitShRecBytes hs.selected_group hs.cipher_id isHrr sid rand32
          (c0ArrToByteList hs.ecdhe_public) (c0ArrToByteList hs.ecdhe_public_p256)
        bs.length ≤ cap ∧
        (region (outWire + pos0) cap ⋆ cell64 outPosPtr pos0 ⋆ R) m ∧
        BytesReadableDisj ro R m hsPtr hs.toBytes ∧
        BytesReadableDisj ro R m randPtr rand32 ∧
        (0 < sidLen → BytesReadableDisj ro R m sidPtr sid) ∧
        ∀ m', (Eq (bs.At (outWire + pos0)) ⋆
          region (outWire + pos0 + BitVec.ofNat 64 bs.length) (cap - bs.length) ⋆
          cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m'

/-! ## 3. Chunk 2: Server Flight Helpers & `bssl_srv_send_flight` (`11` fns, `#131`) -/

/-- Canonical spec for `flt_put_u16(p, v)`. -/
def fltPutU16Spec : Spec [i64, i16] [] :=
  chpPutU16Spec

/-- Canonical spec for `flt_put_u24(p, v)`. -/
def fltPutU24Spec : Spec [i64, i64] [] :=
  chpPutU24Spec

/-- Canonical spec for `flt_fail(ctx, alert)`: fails closed `&ctx->hs` (wiping all 19 buffers,
AEADs, and conditional `transcript.buffer`), sets `ctx->srv_state := 255#32`, returns `-alert`. -/
def fltFailSpec : Spec [i64, i32] [i32] :=
  fun (ctxPtr, alert, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (trBuf : List UInt8) (R : Mem 64 → Prop),
      TrBufWf ctx.hs.transcript trBuf ∧
      (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ R) m ∧
      let trBuf' :=
        if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
          List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
            trBuf.drop ctx.hs.transcript.buffer_len.toNat
        else trBuf
      ∀ m', (Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf' ⋆ R) m' → Q (-alert, ()) m'

/-- Canonical spec for `srv_append_sealed(hs, msg, mlen, out_wire, out_len, out_cap)`:
checks `saved_len + mlen + 32 ≤ out_cap`, updates `&hs->transcript`, seals exact TLS 1.3
handshake record (`ctype = 22`) at `out_wire + saved_len`, and advances `*out_len` & `seq`. -/
def srvAppendSealedSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, mlen, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (msgBs trBuf : List UInt8) (savedLen : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      msgBs.length = mlen.toNat ∧
      savedLen.toNat ≤ outCap.toNat ∧
      TrBufWf hs.transcript trBuf ∧
      SslAeadMatches hs.write_aead wrAead? ∧
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
        cell64 outLenPtr savedLen ⋆ R) m ∧
      (mlen ≠ 0#64 → BytesReadableDisj ro R m msgPtr msgBs) ∧
      if outCap.toNat < savedLen.toNat + mlen.toNat + 32 then
        Q (-80#32, ()) m
      else
        ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (trBuf' recBs : List UInt8)
          (outLen' : BitVec 64) m',
          (hs.transcript.error ≠ 0#32 → rc = -80#32 ∧ hs' = hs ∧ outLen' = savedLen) →
          (∀ c keys, hs.transcript.error = 0#32 → hs.transcript.md ≠ 0#64 →
            wrAead? = some (c, keys) →
            match tlsRecordSealBssl c keys (UInt64.ofNat hs.write_aead.seq.toNat)
                msgBs ssl3RtHandshake 0 with
            | .error al =>
              rc = -(al.toBitVec.setWidth 32) ∧ outLen' = savedLen
            | .ok sealed =>
              rc = 1#32 ∧ recBs = sealed ∧
              outLen' = savedLen + BitVec.ofNat 64 sealed.length ∧
              hs'.write_aead.seq = hs.write_aead.seq + 1#64 ∧
              SslAeadMatches hs'.write_aead (some (c, keys))) →
          (rc = 1#32 →
            (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
              Eq (recBs.At (outWire + savedLen)) ⋆
              region (outWire + outLen') (outCap.toNat - outLen'.toNat) ⋆
              cell64 outLenPtr outLen' ⋆ R) m' → Q (1#32, ()) m') ∧
          (rc.toInt < 0 →
            (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
              region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
              cell64 outLenPtr savedLen ⋆ R) m' → Q (rc, ()) m')

/-- Canonical spec for `srv_emit_ee_cert(ctx, out_wire, out_len, out_cap)`:
emits exact sealed `srvEeMsgBytes` (`seq0`) followed by exact sealed `srvCertMsgBytes certDer`
(`seq0 + 1`), updating `&ctx->hs.transcript` and advancing `*out_len` and `write_aead.seq += 2`. -/
def srvEmitEeCertSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (certDer hsBufBs trBuf : List UInt8) (pos0 : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      certDer.length = ctx.cred.cert_der_len.toNat ∧
      pos0.toNat ≤ outCap.toNat ∧
      ctx.hs.work_buf ≠ 0#64 ∧ 6 ≤ ctx.hs.work_cap.toNat ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      SslAeadMatches ctx.hs.write_aead wrAead? ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ R) m ∧
      BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
      ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (trBuf' wireBs : List UInt8)
        (pos' : BitVec 64) m',
        (∀ c keys, wrAead? = some (c, keys) →
          let seq0 := UInt64.ofNat ctx.hs.write_aead.seq.toNat
          let eeRec := tls13RecordSeal c keys seq0 srvEeMsgBytes ssl3RtHandshake 0
          let certRec := tls13RecordSeal c keys (seq0 + 1) (srvCertMsgBytes certDer)
            ssl3RtHandshake 0
          rc = 1#32 →
            wireBs = eeRec ++ certRec ∧
            pos' = pos0 + BitVec.ofNat 64 wireBs.length ∧
            ctx'.hs.write_aead.seq = ctx.hs.write_aead.seq + 2#64) →
        (rc = 1#32 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            Eq (wireBs.At (outWire + pos0)) ⋆
            region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆
            cell64 outLenPtr pos' ⋆ R) m' → Q (1#32, ()) m') ∧
        (rc.toInt < 0 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
            cell64 outLenPtr pos' ⋆ R) m' → Q (rc, ()) m')

/-- Canonical spec for `srv_emit_cv(ctx, out_wire, out_len, out_cap)`:
computes `certVerifySigInput true th`, signs via `ed25519SignSpec ctx.cred.priv_seed sigIn`,
unconditionally wipes `work_buf[128..274)`, emits exact sealed `srvCvMsgBytes sig64` (`94` B),
and updates `&ctx->hs.transcript`. -/
def srvEmitCvSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (hsBufBs trBuf th : List UInt8) (pos0 : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      pos0.toNat ≤ outCap.toNat ∧
      ctx.hs.work_buf ≠ 0#64 ∧ 274 ≤ ctx.hs.work_cap.toNat ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      SslAeadMatches ctx.hs.write_aead wrAead? ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ R) m ∧
      (m.inter ro.mem = ∅) ∧
      ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (trBuf' wireBs : List UInt8)
        (pos' : BitVec 64) m',
        (∀ c keys sig64, wrAead? = some (c, keys) →
          ed25519SignSpec (c0ArrToByteList ctx.cred.priv_seed) (certVerifySigInput true th) =
            some sig64 →
          rc = 1#32 →
            wireBs = tls13RecordSeal c keys (UInt64.ofNat ctx.hs.write_aead.seq.toNat)
              (srvCvMsgBytes sig64) ssl3RtHandshake 0 ∧
            pos' = pos0 + 94#64 ∧
            ctx'.hs.write_aead.seq = ctx.hs.write_aead.seq + 1#64) →
        (rc = 1#32 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            Eq (wireBs.At (outWire + pos0)) ⋆
            region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆
            cell64 outLenPtr pos' ⋆ R) m' → Q (1#32, ()) m') ∧
        (rc.toInt < 0 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
            cell64 outLenPtr pos' ⋆ R) m' → Q (rc, ()) m')

/-- Canonical spec for `srv_emit_fin(ctx, out_wire, out_len, out_cap)`:
computes exact server `Finished` MAC `tls13FinishedVerifyData`, emits exact sealed
`srvFinMsgBytes sfin`, and updates `&ctx->hs.transcript`. -/
def srvEmitFinSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (hsBufBs trBuf th : List UInt8) (pos0 : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      pos0.toNat ≤ outCap.toNat ∧
      ctx.hs.work_buf ≠ 0#64 ∧ 52 ≤ ctx.hs.work_cap.toNat ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      SslAeadMatches ctx.hs.write_aead wrAead? ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ R) m ∧
      (m.inter ro.mem = ∅) ∧
      ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (trBuf' wireBs : List UInt8)
        (pos' : BitVec 64) m',
        (∀ c keys, wrAead? = some (c, keys) →
          let shs := (c0ArrToByteList ctx.hs.server_handshake_secret).take c.hash.digestLen
          let fkey := hkdfExpandLabel c.hash shs labelFinished [] c.hash.digestLen
          let sfin := tls13FinishedVerifyData c.hash fkey th
          rc = 1#32 →
            wireBs = tls13RecordSeal c keys (UInt64.ofNat ctx.hs.write_aead.seq.toNat)
              (srvFinMsgBytes sfin) ssl3RtHandshake 0 ∧
            pos' = pos0 + BitVec.ofNat 64 wireBs.length ∧
            ctx'.hs.write_aead.seq = ctx.hs.write_aead.seq + 1#64) →
        (rc = 1#32 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            Eq (wireBs.At (outWire + pos0)) ⋆
            region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆
            cell64 outLenPtr pos' ⋆ R) m' → Q (1#32, ()) m') ∧
        (rc.toInt < 0 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆
            cell64 outLenPtr pos' ⋆ R) m' → Q (rc, ()) m')

/-- Canonical spec for `srv_install_hs_keys(hs)`:
derives `ksInit → ksAdvance(ecdhe_shared) → ksDeriveHandshake(chShHash)` and installs
`server_handshake_secret` into `write_aead` and `client_handshake_secret` into `read_aead` via
`.callInd hs->method->set_{write,read}_state`. -/
def srvInstallHsKeysSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (chShHash : List UInt8) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧ m.inter ro.mem = ∅ ∧
      ∀ (ok : BitVec 32) (hs' : SSL_HANDSHAKE) m',
        (ok = 0#32 ∨ ok = 1#32) →
        (ok = 1#32 →
          ∃ c, cipherFromId? (UInt16.ofBitVec hs.cipher_id) = some c ∧
            let ks1 := ksDeriveHandshake
              (ksAdvance (ksInit c none) (c0ArrToByteList hs.ecdhe_shared)) chShHash
            let wrKeys := deriveTrafficKeys c ks1.serverHsSecret
            let rdKeys := deriveTrafficKeys c ks1.clientHsSecret
            (c0ArrToByteList hs'.secret).take c.hash.digestLen = ks1.secret ∧
            (c0ArrToByteList hs'.client_handshake_secret).take c.hash.digestLen =
              ks1.clientHsSecret ∧
            (c0ArrToByteList hs'.server_handshake_secret).take c.hash.digestLen =
              ks1.serverHsSecret ∧
            (c0ArrToByteList hs'.write_traffic_secret).take c.hash.digestLen =
              ks1.serverHsSecret ∧
            (c0ArrToByteList hs'.read_traffic_secret).take c.hash.digestLen =
              ks1.clientHsSecret ∧
            SslAeadMatches hs'.write_aead (some (c, wrKeys)) ∧ hs'.write_aead.seq = 0#64 ∧
            SslAeadMatches hs'.read_aead (some (c, rdKeys)) ∧ hs'.read_aead.seq = 0#64) →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (ok, ()) m'

/-- Canonical spec for `srv_install_app_write(hs)`:
zeroes `expected_verify_data`, advances key schedule with `0^hlen`, derives application secrets
against `chSfHash`, and installs `server_traffic_secret_0` into `write_aead`. -/
def srvInstallAppWriteSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (chSfHash : List UInt8) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧ m.inter ro.mem = ∅ ∧
      ∀ (ok : BitVec 32) (hs' : SSL_HANDSHAKE) m',
        (ok = 0#32 ∨ ok = 1#32) →
        hs'.expected_verify_data = c0ArrZero 48 →
        (ok = 1#32 →
          ∃ c, cipherFromId? (UInt16.ofBitVec hs.cipher_id) = some c ∧
            let hlen := c.hash.digestLen
            let ksHs : Tls13KsState :=
              { cipher := c
                secret := (c0ArrToByteList hs.secret).take hlen
                earlyTrafficSecret := []
                clientHsSecret := (c0ArrToByteList hs.client_handshake_secret).take hlen
                serverHsSecret := (c0ArrToByteList hs.server_handshake_secret).take hlen
                clientTrafficSecret0 := []
                serverTrafficSecret0 := []
                exporterSecret := []
                resumptionMasterSecret := []
                readTrafficSecret := []
                writeTrafficSecret := [] }
            let ksApp := ksDeriveApplication (ksAdvance ksHs (List.replicate hlen 0)) chSfHash
            let appWrKeys := deriveTrafficKeys c ksApp.serverTrafficSecret0
            (c0ArrToByteList hs'.secret).take hlen = ksApp.secret ∧
            (c0ArrToByteList hs'.client_traffic_secret_0).take hlen = ksApp.clientTrafficSecret0 ∧
            (c0ArrToByteList hs'.server_traffic_secret_0).take hlen = ksApp.serverTrafficSecret0 ∧
            (c0ArrToByteList hs'.exporter_secret).take hlen = ksApp.exporterSecret ∧
            (c0ArrToByteList hs'.write_traffic_secret).take hlen = ksApp.serverTrafficSecret0 ∧
            SslAeadMatches hs'.write_aead (some (c, appWrKeys)) ∧ hs'.write_aead.seq = 0#64) →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (ok, ()) m'

/-- Canonical spec for `srv_compute_ecdhe(hs)`:
handles BOTH `selected_group = 0x0017` (P-256 keygen + clamping fallback + `p256_ecdh_sec1`,
returning `-80` on keygen fail, `-47` on bad peer point) and X25519 (`X25519_public_from_private` +
`X25519`, returning `-47` on all-zero shared secret), preserving every unrelated `hs` field. -/
def srvComputeEcdheSpec : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      if hs.selected_group = 0x0017#16 then
        ∀ (rc : BitVec 32) (priv' shared' : C0Arr (BitVec 8) 32)
          (pubP' : C0Arr (BitVec 8) 65) m',
          (rc = 1#32 ∨ rc = -47#32 ∨ rc = -80#32) →
          (priv' = hs.ecdhe_private ∨ priv' = p256ClampPrivate hs.ecdhe_private) →
          (rc = 1#32 → pubP'.get 0 = 0x04#8) →
          let hs' := ((hs.set_ecdhe_private priv').set_ecdhe_public_p256 pubP').set_ecdhe_shared
            shared'
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (rc, ()) m'
      else
        ∀ (rc : BitVec 32) (pubX' shared' : C0Arr (BitVec 8) 32) m',
          (rc = 1#32 ∨ rc = -47#32) →
          let hs' := (hs.set_ecdhe_public pubX').set_ecdhe_shared shared'
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (rc, ()) m'

/-- Canonical spec for `bssl_srv_send_flight(ctx, ch_msg, ch_len, out_wire, out_len, out_cap)`
(Audit `#131`):
- Rejects null `ctx`/`out_wire`/`out_len` immediately with `-80` and zero memory requirements.
- Supports arbitrary initial `*out_len = pos0`; covers ALL `flt_fail` error paths (`pos0 > out_cap`,
  `out_cap - pos0 < 256`, `work_cap < 2048`, ECDHE fail, transcript/key/emit fail → `-alert` with
  `srvCtxFailClosed`).
- On success (`1#32`), writes exact server flight `SH || CCS? || Seal(EE) || Seal(Cert) ||
  Seal(CV) || Seal(Fin)`, updates transcript, installs handshake read & application write AEAD
  keys, and transitions to `srv_state := 4#32` (`BSSL_SRV_READ_CLIENT_FINISHED`). -/
def bsslSrvSendFlightSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, chPtr, chLen, outWire, outLenPtr, outCap, ()) m Q _ =>
    if ctxPtr = 0#64 ∨ outWire = 0#64 ∨ outLenPtr = 0#64 then
      Q (-80#32, ()) m
    else
      ∃ (ctx : SSL_SERVER_CTX) (chMsg certDer hsBufBs trBuf : List UInt8) (pos0 : BitVec 64)
        (R : Mem 64 → Prop),
        chMsg.length = chLen.toNat ∧
        certDer.length = ctx.cred.cert_der_len.toNat ∧
        ctx.hs.legacy_session_id_len.toNat ≤ 32 ∧
        TrBufWf ctx.hs.transcript trBuf ∧
        (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
          region outWire outCap.toNat ⋆ cell64 outLenPtr pos0 ⋆ R) m ∧
        BytesReadableDisj ro R m chPtr chMsg ∧
        BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
        m.inter ro.mem = ∅ ∧
        ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (trBuf' flightBs : List UInt8)
          (pos' : BitVec 64) m',
          (rc = 1#32 ∨ rc.toInt < 0) →
          (pos0.toNat > outCap.toNat ∨ outCap.toNat - pos0.toNat < 256 ∨
            ctx.hs.work_cap.toNat < 2048 → rc.toInt < 0) →
          (rc = 1#32 →
            pos0.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ outCap.toNat ∧
            flightBs.length = pos'.toNat - pos0.toNat ∧
            ctx'.srv_state = 4#32 ∧ ctx'.hs.state = 7#32 ∧ ctx'.hs.wait = 3#32 ∧
            ctx'.hs.dead = 0#8 ∧ ctx'.in_len = 0#64 ∧
            ∃ c, cipherFromId? (UInt16.ofBitVec ctx.hs.cipher_id) = some c ∧
              let sid := (c0ArrToByteList ctx.hs.legacy_session_id).take
                ctx.hs.legacy_session_id_len.toNat
              let shRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id false sid
                (c0ArrToByteList ctx.hs.server_random)
                (c0ArrToByteList ctx'.hs.ecdhe_public)
                (c0ArrToByteList ctx'.hs.ecdhe_public_p256)
              let ccsOpt :=
                if ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8 ∧
                   pos0.toNat + shRec.length + 6 ≤ outCap.toNat then ccsRecordBytes else []
              let shs := (c0ArrToByteList ctx'.hs.server_handshake_secret).take c.hash.digestLen
              let chs := (c0ArrToByteList ctx'.hs.client_handshake_secret).take c.hash.digestLen
              let sap := (c0ArrToByteList ctx'.hs.server_traffic_secret_0).take c.hash.digestLen
              let hsWrKeys := deriveTrafficKeys c shs
              let hsRdKeys := deriveTrafficKeys c chs
              let appWrKeys := deriveTrafficKeys c sap
              SslAeadMatches ctx'.hs.read_aead (some (c, hsRdKeys)) ∧
              ctx'.hs.read_aead.seq = 0#64 ∧
              SslAeadMatches ctx'.hs.write_aead (some (c, appWrKeys)) ∧
              ctx'.hs.write_aead.seq = 0#64 ∧
              ∃ sig64 sfin,
                sig64.length = 64 ∧ sfin.length = c.hash.digestLen ∧
                flightBs = shRec ++ ccsOpt ++
                  tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0 ++
                  tls13RecordSeal c hsWrKeys 1 (srvCertMsgBytes certDer) ssl3RtHandshake 0 ++
                  tls13RecordSeal c hsWrKeys 2 (srvCvMsgBytes sig64) ssl3RtHandshake 0 ++
                  tls13RecordSeal c hsWrKeys 3 (srvFinMsgBytes sfin) ssl3RtHandshake 0) →
          (rc.toInt < 0 →
            ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8 ∧ ctx'.hs.state = 255#32 ∧
            ctx'.hs.wait = 0#32 ∧ ctx'.hs.last_alert = -rc ∧
            ctx'.hs.secret = c0ArrZero 48 ∧ ctx'.hs.ecdhe_private = c0ArrZero 32 ∧
            ctx'.hs.ecdhe_shared = c0ArrZero 32) →
          (rc = 1#32 →
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              region outWire pos0.toNat ⋆ Eq (flightBs.At (outWire + pos0)) ⋆
              region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆
              cell64 outLenPtr pos' ⋆ R) m' → Q (1#32, ()) m') ∧
          (rc.toInt < 0 →
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              region outWire outCap.toNat ⋆ cell64 outLenPtr pos' ⋆ R) m' → Q (rc, ()) m')

/-! ## 4. Chunk 3: Server FSM, ClientFinished, Feed Bytes, & Init (`13` fns, `#132–#136`) -/

/-- Canonical spec for `fsm_u16(p)`. -/
def fsmU16Spec (ro : RoState) : Spec [i64] [i16] :=
  chpU16Spec ro

/-- Canonical spec for `fsm_u24(p)`: reads 3-byte big-endian `u24` from RAM or `.rodata`. -/
def fsmU24Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 b2 : UInt8), BytesReadable ro m p [b0, b1, b2] ∧ Q (beU24 [b0, b1, b2] 0, ()) m

/-- Canonical spec for `fsm_fail(ctx, alert)`. -/
def fsmFailSpec : Spec [i64, i32] [i32] :=
  fltFailSpec

/-- Canonical spec for `fsm_fail_emit(ctx, alert, out, out_len, allow_p)`:
emits encrypted or plaintext fatal alert via `bssl_tls13_fail_emit`, fails closed `&ctx->hs`,
sets `ctx->srv_state := 255#32`, and returns `-alert`. -/
def fsmFailEmitSpec (ro : RoState) : Spec [i64, i32, i64, i64, i8] [i32] :=
  fun (ctxPtr, alert, outPtr, outLenPtr, allowP, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (trBuf : List UInt8) (outCap : Nat) (oldOutLen : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      TrBufWf ctx.hs.transcript trBuf ∧
      SslAeadMatches ctx.hs.write_aead wrAead? ∧
      (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 → 30 ≤ outCap) ∧
      (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ R) m ∧
      (m.inter ro.mem = ∅) ∧
      let allowPlain := decide (allowP ≠ 0#8)
      let ctxF := srvCtxAfterFailEmit ctx alert outPtr outLenPtr
      let trBuf' :=
        if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
          List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
            trBuf.drop ctx.hs.transcript.buffer_len.toNat
        else trBuf
      ∀ m', (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
        SrvFailEmitOutMem ctx.hs alert allowPlain wrAead? outPtr outLenPtr outCap ⋆ R) m' →
        Q (-alert, ()) m'

/-- Canonical spec for `srv_send_hrr(ctx, ch, ch_total, sid, out, out_len)`:
- Rejects second HRR (`ctx.srv_state = 1#32`) with `fsm_fail -47` (`ILLEGAL_PARAMETER`).
- Initializes hash, hashes `ch1`, applies `update_for_hrr`, emits exact `emitShRecBytes` HRR wire
  record using `.rodata` `k_srv_hrr_random`, updates transcript with HRR body, appends optional
  6-byte CCS, sets `hs.hrr_received := 1`, `ctx.srv_state := 1`, and returns `1#32`. -/
def srvSendHrrSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, chPtr, chTotal, sidPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (chBs sidBs trBuf : List UInt8) (outCap : Nat) (R : Mem 64 → Prop),
      chBs.length = chTotal.toNat ∧
      sidBs.length = ctx.in_len.toNat ∧ ctx.in_len.toNat ≤ 32 ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m ∧
      BytesReadableDisj ro R m chPtr chBs ∧
      (0 < sidBs.length → BytesReadableDisj ro R m sidPtr sidBs) ∧
      m.inter ro.mem = ∅ ∧
      if ctx.srv_state = 1#32 then
        let ctx1 := ctx.set_in_len 0#64
        ∀ (trBuf' : List UInt8) m',
          (Eq ((srvCtxFailClosed ctx1 47#32).At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) m' → Q (-47#32, ()) m'
      else
        let hrrRec := emitShRecBytes ctx.hs.selected_group ctx.hs.cipher_id true sidBs
          kHelloRetryRequest (c0ArrToByteList ctx.hs.ecdhe_public)
          (c0ArrToByteList ctx.hs.ecdhe_public_p256)
        let ccsOpt := if ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8 then ccsRecordBytes else []
        let wireOut := hrrRec ++ ccsOpt
        wireOut.length ≤ outCap ∧
        (∃ hrrPtr, ro.addr "k_srv_hrr_random" = some hrrPtr ∧
          ∃ R_ro, (Eq (kHelloRetryRequest.At hrrPtr) ⋆ R_ro) ro.mem) ∧
        ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
          (rc = 1#32 →
            outLen' = BitVec.ofNat 64 wireOut.length ∧
            ctx'.srv_state = 1#32 ∧ ctx'.hs.hrr_received = 1#8 ∧ ctx'.in_len = 0#64 ∧
            (ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8 → ctx'.hs.ccs_sent = 1#8) ∧
            (Eq (ctx'.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              Eq (wireOut.At outPtr) ⋆
              region (outPtr + outLen') (outCap - wireOut.length) ⋆
              cell64 outLenPtr outLen' ⋆ R) m' → Q (1#32, ()) m') ∧
          (rc = -80#32 →
            ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8 ∧ ctx'.hs.last_alert = 80#32 ∧
            (Eq (ctx'.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              region outPtr outCap ⋆ cell64 outLenPtr outLen' ⋆ R) m' → Q (-80#32, ()) m')

/-- Canonical spec for `srv_dispatch_ch(ctx, ch, ch_total, out, out_len)`:
validates `ClientHello` type (`1`) & framing (excess trailing bytes → `hs_has_unprocessed := 1` &
`-10`, mismatch → `-50`), parses via `bssl_parse_tls13_ch_ctx`, copies CH1 `sid` into
`hs->legacy_session_id`, and dispatches either `srv_send_hrr` (`prc = 2`) or
`bssl_srv_send_flight(..., 16384)` (`prc = 1`). -/
def srvDispatchChSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, chPtr, chTotal, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (chBs certDer hsBufBs trBuf : List UInt8) (outCap : Nat)
      (R : Mem 64 → Prop),
      chBs.length = chTotal.toNat ∧ 4 ≤ chBs.length ∧
      certDer.length = ctx.cred.cert_der_len.toNat ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      (outPtr ≠ 0#64 → 16384 ≤ outCap) ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ R) m ∧
      BytesReadableDisj ro R m chPtr chBs ∧
      BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
      m.inter ro.mem = ∅ ∧
      if chBs.getD 0 0 ≠ 1 then
        ∀ (trBuf' : List UInt8) m',
          (Eq ((srvCtxFailClosed ctx 10#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
      else
        let chMlen := (beU24 chBs 1).toNat
        if 4 + chMlen < chBs.length then
          let ctx1 := ctx.set_hs (ctx.hs.set_hs_has_unprocessed 1#8)
          ∀ (trBuf' : List UInt8) m',
            (Eq ((srvCtxFailClosed ctx1 10#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
        else if 4 + chMlen ≠ chBs.length then
          ∀ (trBuf' : List UInt8) m',
            (Eq ((srvCtxFailClosed ctx 50#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m' → Q (-50#32, ()) m'
        else
          ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (trBuf' outBs : List UInt8)
            (outLen' : BitVec 64) m',
            (rc = 1#32 ∨ rc.toInt < 0) →
            outBs.length = outLen'.toNat → outLen'.toNat ≤ outCap →
            (rc = 1#32 → (ctx'.srv_state = 1#32 ∧ ctx'.hs.hrr_received = 1#8) ∨
              ctx'.srv_state = 4#32) →
            (rc.toInt < 0 → ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8 ∧
              ctx'.hs.state = 255#32 ∧ ctx'.hs.last_alert = -rc) →
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              (if outPtr = 0#64 then emp
               else Eq (outBs.At outPtr) ⋆
                 region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
              cell64 outLenPtr outLen' ⋆ R) m' → Q (rc, ()) m'

/-- Canonical spec for `srv_step_ch(ctx, in, rec_body, out, out_len)`:
validates handshake record type (`22`), empty-record cap (`32`), handles BOTH `hs_buf` fragment
reassembly (overflow `-47`, partial `→ 2` with `hs_has_unprocessed := 1`, wrong type `-10`,
oversized `-47`) and direct dispatch (`rec_body < 4 → -50`), forwarding complete `ClientHello` to
`srv_dispatch_ch`. -/
def srvStepChSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, inPtr, recBody, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (recBs certDer hsBufBs trBuf : List UInt8) (outCap : Nat)
      (R : Mem 64 → Prop),
      recBs.length = 5 + recBody.toNat ∧
      certDer.length = ctx.cred.cert_der_len.toNat ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 →
        hsBufBs.length = ctx.hs.hs_buf_cap.toNat ∧
        ctx.hs.hs_buf_len.toNat ≤ ctx.hs.hs_buf_cap.toNat) ∧
      (outPtr ≠ 0#64 → 16384 ≤ outCap) ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ R) m ∧
      BytesReadableDisj ro R m inPtr recBs ∧
      BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
      m.inter ro.mem = ∅ ∧
      if recBs.getD 0 0 ≠ 22 then
        ∀ (trBuf' : List UInt8) m',
          (Eq ((srvCtxFailClosed ctx 10#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
      else if recBody = 0#64 then
        let c1 := ctx.hs.empty_record_count + 1#8
        let ctx1 := ctx.set_hs (ctx.hs.set_empty_record_count c1)
        if 32 < c1.toNat then
          ∀ (trBuf' : List UInt8) m',
            (Eq ((srvCtxFailClosed ctx1 10#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
              TrBufMem ctx.hs.transcript trBuf' ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
        else
          ∀ m', (Eq (ctx1.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
            TrBufMem ctx.hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
      else
        ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' outBs : List UInt8)
          (outLen' : BitVec 64) m',
          (rc = 1#32 ∨ rc = 2#32 ∨ rc.toInt < 0) →
          outBs.length = outLen'.toNat → outLen'.toNat ≤ outCap →
          (rc = 2#32 → ctx'.hs.hs_has_unprocessed = 1#8 ∧ ctx'.hs.dead = 0#8 ∧
            ctx'.srv_state = ctx.srv_state) →
          (rc = 1#32 → (ctx'.srv_state = 1#32 ∧ ctx'.hs.hrr_received = 1#8) ∨
            ctx'.srv_state = 4#32) →
          (rc.toInt < 0 → ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8 ∧
            ctx'.hs.state = 255#32 ∧ ctx'.hs.last_alert = -rc) →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp
             else Eq (outBs.At outPtr) ⋆
               region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
            cell64 outLenPtr outLen' ⋆ R) m' → Q (rc, ()) m'

/-- Canonical spec for `srv_fin_verify_and_switch(hs, msg, pt_len, out, out_len)`:
- Computes expected ClientFinished MAC, compares in constant time (`bssl_ct_memeq`), and
  unconditionally wipes `hs->expected_verify_data` (`48` B).
- On MAC mismatch: `fail_emit(hs, DECRYPT_ERROR = 51)` (`-51#32`).
- On MAC match: **strictly RFC 8446 §7.1 order** — hashes `ClientFinished` into `&hs->transcript`
  BEFORE deriving `resumption_master_secret`, switches `read_aead` to `client_traffic_secret_0`
  via `.callInd hs->method->set_read_state`, **zeroes all 5 ephemeral buffers**
  (`hsSrvFinComplete`), and sets `finished_verified := 1`, `in_handshake := 0`, `state := 14`,
  `wait := 1`, returning `1#32`. -/
def srvFinVerifyAndSwitchSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, ptLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (c : Tls13Cipher) (msgBs trBuf th : List UInt8)
      (outCap : Nat) (ol0 : BitVec 64) (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys))
      (R : Mem 64 → Prop),
      cipherFromId? (UInt16.ofBitVec hs.cipher_id) = some c ∧
      hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
      hs.key_len = BitVec.ofNat 8 c.keyLen ∧
      msgBs.length = ptLen.toNat ∧ ptLen.toNat = 4 + c.hash.digestLen ∧
      TrBufWf hs.transcript trBuf ∧
      SslAeadMatches hs.write_aead wrAead? ∧
      (outPtr ≠ 0#64 → 30 ≤ outCap) ∧
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr ol0 ⋆ R) m ∧
      BytesReadableDisj ro R m msgPtr msgBs ∧
      m.inter ro.mem = ∅ ∧
      let chs := (c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen
      let fkey := hkdfExpandLabel c.hash chs labelFinished [] c.hash.digestLen
      let expectedMac := tls13FinishedVerifyData c.hash fkey th
      let verifyData := msgBs.drop 4
      if verifyData ≠ expectedMac then
        let hs0 := hs.set_expected_verify_data (c0ArrZero 48)
        let hsF := hsAfterSrvFailEmit hs0 51#32 outPtr outLenPtr
        ∀ (trBuf' : List UInt8) m',
          (Eq (hsF.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
            SrvFailEmitOutMem hs0 51#32 false wrAead? outPtr outLenPtr outCap ⋆ R) m' →
          Q (-51#32, ()) m'
      else
        let capSec := (c0ArrToByteList hs.client_traffic_secret_0).take c.hash.digestLen
        let appRdKeys := deriveTrafficKeys c capSec
        ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (trBuf' : List UInt8) m',
          (rc = 1#32 →
            hs'.expected_verify_data = c0ArrZero 48 ∧
            hs'.secret = c0ArrZero 48 ∧
            hs'.client_handshake_secret = c0ArrZero 48 ∧
            hs'.server_handshake_secret = c0ArrZero 48 ∧
            hs'.ecdhe_private = c0ArrZero 32 ∧
            hs'.ecdhe_shared = c0ArrZero 32 ∧
            hs'.finished_verified = 1#8 ∧ hs'.in_handshake = 0#8 ∧
            hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧
            (c0ArrToByteList hs'.read_traffic_secret).take c.hash.digestLen = capSec ∧
            SslAeadMatches hs'.read_aead (some (c, appRdKeys)) ∧ hs'.read_aead.seq = 0#64 ∧
            (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
              cell64 outLenPtr ol0 ⋆ R) m' → Q (1#32, ()) m') ∧
          (rc = -80#32 →
            hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.last_alert = 80#32 ∧
            (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
              SrvFailEmitOutMem hs 80#32 false wrAead? outPtr outLenPtr outCap ⋆ R) m' →
            Q (-80#32, ()) m')

/-- Canonical unified spec for `bssl_tls13_server_fin_step(hs, in, in_len, out, out_len)`
(Audit `#132` — unifies all 4 legacy split theorems AND covers the full AEAD-open, alert,
`hs_buf` reassembly, framing, and `srv_fin_verify_and_switch` body):
- Dead (`dead ≠ 0 ∨ state = 255`): `wait := 0`, `*out_len := 0`, returns `-80`.
- Done (`state = 14`): `wait := 1`, `*out_len := 0`, returns `1`.
- Null/short (`in = 0 ∨ out = 0 ∨ in_len < 5`): `fail_emit -50`.
- CCS (`in[0] = 20`): bad version `-70`, valid 6B CCS below cap `32` → `2`, else `-10`.
- Encrypted record: opens via `bssl_tls_open_record` (refining `tlsRecordOpenBsslWire`), handles
  alerts (wiping `pt_buf`), unexpected ctype (`-10` + wipe), `hs_buf` reassembly (overflow `-47`,
  partial `2`, bad type `-10`), ClientFinished framing (`< 4 → -50`, `msg[0] ≠ 20 → -10`,
  trailing data across flight boundary → `hs_has_unprocessed := 1, -10`, len mismatch → `-50`),
  and full `srv_fin_verify_and_switch` (MAC check `-51`, transcript before resumption secret,
  read-key switch, 5-buffer ephemeral wipe, `state := 14`, `finished_verified := 1`). -/
def bsslTls13ServerFinStepSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (ol0 : BitVec 64) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ R0) m ∧
      if hs.dead ≠ 0#8 ∨ hs.state = 255#32 then
        ∀ m', (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (-80#32, ()) m'
      else if hs.state = 14#32 then
        ∀ m', (Eq ((hs.set_wait 1#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (1#32, ()) m'
      else
        ∃ (inBs hsBufBs trBuf : List UInt8) (outCap : Nat)
          (rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
          (inPtr ≠ 0#64 → inBs.length = inLen.toNat) ∧
          TrBufWf hs.transcript trBuf ∧
          SslAeadMatches hs.read_aead rdAead? ∧
          SslAeadMatches hs.write_aead wrAead? ∧
          (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 →
            hsBufBs.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat) ∧
          (outPtr ≠ 0#64 → 30 ≤ outCap) ∧
          (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr ol0 ⋆ R) m ∧
          (inPtr ≠ 0#64 → inLen ≠ 0#64 → BytesReadableDisj ro R m inPtr inBs) ∧
          m.inter ro.mem = ∅ ∧
          if inPtr = 0#64 ∨ outPtr = 0#64 ∨ inLen.toNat < 5 then
            let hsF := hsAfterSrvFailEmit hs 50#32 outPtr outLenPtr
            ∀ (trBuf' : List UInt8) m',
              (Eq (hsF.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                SrvFailEmitOutMem hs 50#32 false wrAead? outPtr outLenPtr outCap ⋆ R) m' →
              Q (-50#32, ()) m'
          else if inBs.getD 0 0 = 20 then
            if inBs.getD 1 0 ≠ 0x03 then
              let hsF := hsAfterSrvFailEmit hs 70#32 outPtr outLenPtr
              ∀ (trBuf' : List UInt8) m',
                (Eq (hsF.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                  SrvFailEmitOutMem hs 70#32 false wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                Q (-70#32, ()) m'
            else if inLen = 6#64 ∧ inBs.getD 3 0 = 0 ∧ inBs.getD 4 0 = 1 ∧
                    inBs.getD 5 0 = 1 ∧ hs.empty_record_count.toNat < 32 then
              let c1 := hs.empty_record_count + 1#8
              let hsC := (hs.set_empty_record_count c1).set_consec_ccs_count c1
              ∀ m', (Eq (hsC.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆
                TrBufMem hs.transcript trBuf ⋆ region outPtr outCap ⋆
                cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
            else
              let hsF := hsAfterSrvFailEmit hs 10#32 outPtr outLenPtr
              ∀ (trBuf' : List UInt8) m',
                (Eq (hsF.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf' ⋆
                  SrvFailEmitOutMem hs 10#32 false wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                Q (-10#32, ()) m'
          else
            (hs.work_buf = 0#64 → inLen.toNat ≤ outCap) ∧
            ∀ (rc : BitVec 32) (hs' : SSL_HANDSHAKE) (hsBufBs' trBuf' outBs : List UInt8)
              (outLen' : BitVec 64) m',
              (rc = 1#32 ∨ rc = 2#32 ∨ rc.toInt < 0) →
              hs'.read_buf = hs.read_buf →
              hs'.read_buf_cap = hs.read_buf_cap →
              hs'.read_buf_len = hs.read_buf_len →
              outBs.length = outLen'.toNat → outLen'.toNat ≤ outCap →
              (rc = 1#32 →
                hs'.finished_verified = 1#8 ∧ hs'.in_handshake = 0#8 ∧
                hs'.state = 14#32 ∧ hs'.wait = 1#32 ∧ hs'.dead = 0#8 ∧
                hs'.expected_verify_data = c0ArrZero 48 ∧
                hs'.secret = c0ArrZero 48 ∧
                hs'.client_handshake_secret = c0ArrZero 48 ∧
                hs'.server_handshake_secret = c0ArrZero 48 ∧
                hs'.ecdhe_private = c0ArrZero 32 ∧
                hs'.ecdhe_shared = c0ArrZero 32) →
              (rc.toInt < 0 → hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32) →
              (∀ c rdKeys, rdAead? = some (c, rdKeys) →
                match tlsRecordOpenBsslWire c rdKeys
                    (UInt64.ofNat hs.read_aead.seq.toNat) inBs with
                | .err al =>
                  rc.toInt < 0 ∧ hs'.dead = 1#8 ∧
                  (inBs.getD 0 0 = 0x17 ∧ 21 ≤ inLen.toNat ∧
                    inLen.toNat ≤ 5 + tls13MaxWireCipherLen →
                    rc = -(al.toBitVec.setWidth 32))
                | .ok ptBs ctype =>
                  if ctype = 21 then
                    match srvAlertOutcome hs ptBs with
                    | .warningUserCanceled nw =>
                      rc = 2#32 ∧ hs'.warning_alert_count = nw ∧ hs'.dead = 0#8
                    | .peerFatal pr pad =>
                      rc = -pad ∧ hs'.dead = 1#8 ∧ hs'.peer_alert_received = pr
                    | .closeNotifyReject => rc = -10#32 ∧ hs'.dead = 1#8
                    | .failEmit al => rc = -al ∧ hs'.dead = 1#8
                  else if ctype ≠ 22 then rc = -10#32 ∧ hs'.dead = 1#8
                  else True) →
              (Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
                Eq (outBs.At outPtr) ⋆ region (outPtr + outLen') (outCap - outLen'.toNat) ⋆
                cell64 outLenPtr outLen' ⋆ R) m' → Q (rc, ()) m'

/-- Canonical unified spec for `bssl_tls13_server_step(ctx, in, in_len, out, out_len)`
(Audit `#133` — covers ALL server states `dead`, `0` CH1 → flight/HRR, `1` CH2 → flight/reject,
`4` ClientFinished → Done/Dead, `5` Done, and unknown states → `-80`, refining
`Spec.tls13ServerStep` via `ServerCtxRefines`):
- Dead (`hs.dead ≠ 0 ∨ srv_state = 255`): sets `hs.wait := 0`, `*out_len := 0`, returns `-80`.
- Done (`srv_state = 5`): sets `hs.wait := 1`, `*out_len := 0`, returns `1`.
- Null / short (`in = 0 ∨ in_len < 5`) or body mismatch (`5 + u16(in[3..5)) ≠ in_len`):
  `fsm_fail_emit(..., 50, ..., allow_plain)` → `-50`.
- Plaintext states (`srv_state ∈ {0, 1}`): version (`-70`), overflow `> 16384` (`-22`), alerts,
  post-HRR CCS (`srv_state = 1`, cap `32` → `2`; otherwise `-10`), and `srv_step_ch` (with exact
  7-byte `plainFatalAlertBytes (-rc)` written to `out` on `rc < 0 ∧ out ≠ null`).
- ClientFinished state (`srv_state = 4`): dispatches `hs->method->do_handshake`, transitioning
  `srv_state` to `5` (`DONE`) on `rc = 1 ∧ hs.state = 14` or `255` (`DEAD`) on `rc < 0`.
- Any other `srv_state` (`2`, `3`, `≥ 6`): `fsm_fail(..., 80)` → `-80`, `srv_state := 255`. -/
def bsslTls13ServerStepSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (ol0 : BitVec 64) (R0 : Mem 64 → Prop),
      (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆ R0) m ∧
      if ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32 then
        ∀ m', (Eq ((ctx.set_hs_wait 0#32).At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (-80#32, ()) m'
      else if ctx.srv_state = 5#32 then
        ∀ m', (Eq ((ctx.set_hs_wait 1#32).At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' →
          Q (1#32, ()) m'
      else
        let allowPlain : Bool := decide (ctx.srv_state = 0#32 ∨ ctx.srv_state = 1#32)
        ∃ (inBs certDer hsBufBs trBuf : List UInt8) (outCap : Nat)
          (rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
          (inPtr ≠ 0#64 → inBs.length = inLen.toNat) ∧
          certDer.length = ctx.cred.cert_der_len.toNat ∧
          TrBufWf ctx.hs.transcript trBuf ∧
          SslAeadMatches ctx.hs.read_aead rdAead? ∧
          SslAeadMatches ctx.hs.write_aead wrAead? ∧
          (ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 →
            hsBufBs.length = ctx.hs.hs_buf_cap.toNat ∧
            ctx.hs.hs_buf_len.toNat ≤ ctx.hs.hs_buf_cap.toNat) ∧
          (outPtr ≠ 0#64 → (if allowPlain = true then 16384 else 30) ≤ outCap) ∧
          (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr ol0 ⋆ R) m ∧
          (inPtr ≠ 0#64 → inLen ≠ 0#64 → BytesReadableDisj ro R m inPtr inBs) ∧
          (allowPlain = true → BytesReadableDisj ro R m ctx.cred.cert_der certDer) ∧
          m.inter ro.mem = ∅ ∧
          if inPtr = 0#64 ∨ inLen.toNat < 5 ∨
             5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inLen.toNat then
            let ctxF := srvCtxAfterFailEmit ctx 50#32 outPtr outLenPtr
            ∀ (trBuf' : List UInt8) m',
              (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                SrvFailEmitOutMem ctx.hs 50#32 allowPlain wrAead? outPtr outLenPtr outCap ⋆ R) m' →
              Q (-50#32, ()) m'
          else if allowPlain = true then
            let b0 := inBs.getD 0 0
            let b1 := inBs.getD 1 0
            let recBody := (decodeU16BE ((inBs.drop 3).take 2)).getD 0
            let bodyBs := inBs.drop 5
            if b1 ≠ 0x03 then
              let ctxF := srvCtxAfterFailEmit ctx 70#32 outPtr outLenPtr
              ∀ (trBuf' : List UInt8) m',
                (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                  TrBufMem ctx.hs.transcript trBuf' ⋆
                  SrvFailEmitOutMem ctx.hs 70#32 true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                Q (-70#32, ()) m'
            else if 16384 < recBody then
              let ctxF := srvCtxAfterFailEmit ctx 22#32 outPtr outLenPtr
              ∀ (trBuf' : List UInt8) m',
                (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                  TrBufMem ctx.hs.transcript trBuf' ⋆
                  SrvFailEmitOutMem ctx.hs 22#32 true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                Q (-22#32, ()) m'
            else if b0 = 21 then
              match srvAlertOutcome ctx.hs bodyBs with
              | .warningUserCanceled nw =>
                ∀ m', (Eq ((ctx.set_hs (ctx.hs.set_warning_alert_count nw)).At ctxPtr) ⋆
                  SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
                  (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
              | .peerFatal pr pad =>
                let ctxF := srvCtxFailClosed
                  (ctx.set_hs (ctx.hs.set_peer_alert_received pr)) pad
                ∀ (trBuf' : List UInt8) m',
                  (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                    TrBufMem ctx.hs.transcript trBuf' ⋆
                    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                    cell64 outLenPtr 0#64 ⋆ R) m' → Q (-pad, ()) m'
              | .closeNotifyReject =>
                ∀ (trBuf' : List UInt8) m',
                  (Eq ((srvCtxFailClosed ctx 10#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                    TrBufMem ctx.hs.transcript trBuf' ⋆
                    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                    cell64 outLenPtr 0#64 ⋆ R) m' → Q (-10#32, ()) m'
              | .failEmit al =>
                let ctxF := srvCtxAfterFailEmit ctx al outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                    TrBufMem ctx.hs.transcript trBuf' ⋆
                    SrvFailEmitOutMem ctx.hs al true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-al, ()) m'
            else if b0 = 20 then
              if ctx.srv_state = 1#32 ∧ recBody = 1 ∧ inBs.getD 5 0 = 1 ∧
                 ctx.hs.empty_record_count.toNat < 32 then
                let c1 := ctx.hs.empty_record_count + 1#8
                let ctxC := ctx.set_hs
                  ((ctx.hs.set_empty_record_count c1).set_consec_ccs_count c1)
                ∀ m', (Eq (ctxC.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                  TrBufMem ctx.hs.transcript trBuf ⋆
                  (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                  cell64 outLenPtr 0#64 ⋆ R) m' → Q (2#32, ()) m'
              else
                let ctxF := srvCtxAfterFailEmit ctx 10#32 outPtr outLenPtr
                ∀ (trBuf' : List UInt8) m',
                  (Eq (ctxF.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                    TrBufMem ctx.hs.transcript trBuf' ⋆
                    SrvFailEmitOutMem ctx.hs 10#32 true wrAead? outPtr outLenPtr outCap ⋆ R) m' →
                  Q (-10#32, ()) m'
            else
              ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' outBs : List UInt8)
                (outLen' : BitVec 64) m',
                (rc = 1#32 ∨ rc = 2#32 ∨ rc.toInt < 0) →
                ctx'.hs.read_buf = ctx.hs.read_buf →
                ctx'.hs.read_buf_cap = ctx.hs.read_buf_cap →
                ctx'.hs.read_buf_len = ctx.hs.read_buf_len →
                outBs.length = outLen'.toNat → outLen'.toNat ≤ outCap →
                (rc = 1#32 → ctx'.hs.dead = 0#8 ∧
                  ((ctx.srv_state = 0#32 ∧ ctx'.srv_state = 1#32 ∧ ctx'.hs.hrr_received = 1#8) ∨
                   ctx'.srv_state = 4#32)) →
                (rc = 2#32 → ctx'.srv_state = ctx.srv_state ∧ ctx'.hs.dead = 0#8) →
                (rc.toInt < 0 →
                  ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8 ∧ ctx'.hs.state = 255#32 ∧
                  (outPtr ≠ 0#64 → outLen' = 7#64 ∧ outBs = plainFatalAlertBytes (-rc))) →
                (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                  TrBufMem ctx.hs.transcript trBuf' ⋆
                  (if outPtr = 0#64 then emp
                   else Eq (outBs.At outPtr) ⋆
                     region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
                  cell64 outLenPtr outLen' ⋆ R) m' → Q (rc, ()) m'
          else if ctx.srv_state = 4#32 then
            ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' outBs : List UInt8)
              (outLen' : BitVec 64) m',
              (rc = 1#32 ∨ rc = 2#32 ∨ rc.toInt < 0) →
              ctx'.hs.read_buf = ctx.hs.read_buf →
              ctx'.hs.read_buf_cap = ctx.hs.read_buf_cap →
              ctx'.hs.read_buf_len = ctx.hs.read_buf_len →
              outBs.length = outLen'.toNat → outLen'.toNat ≤ outCap →
              (rc = 1#32 ∧ ctx'.hs.state = 14#32 →
                ctx'.srv_state = 5#32 ∧ ctx'.hs.finished_verified = 1#8 ∧
                ctx'.hs.in_handshake = 0#8 ∧ ctx'.hs.dead = 0#8) →
              (rc.toInt < 0 → ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8) →
              (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆
                TrBufMem ctx.hs.transcript trBuf' ⋆
                (if outPtr = 0#64 then emp
                 else Eq (outBs.At outPtr) ⋆
                   region (outPtr + outLen') (outCap - outLen'.toNat)) ⋆
                cell64 outLenPtr outLen' ⋆ R) m' → Q (rc, ()) m'
          else
            ∀ (trBuf' : List UInt8) m',
              (Eq ((srvCtxFailClosed ctx 80#32).At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆
                TrBufMem ctx.hs.transcript trBuf' ⋆
                (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m'

/-- Canonical unified streaming spec for `bssl_tls13_server_feed_bytes(ctx, data, data_len, out,
out_len, out_cap)` (Audit `#134` — previously MISSING main BoGo server entrypoint!):
- Always clears `*out_len := 0` when `out_len ≠ null`.
- Rejects null `ctx`/`out_len`, dead state (`hs.dead ≠ 0 ∨ srv_state = 255`), null `read_buf`, or
  `read_buf_cap < 5` with `-80`.
- Rejects `read_buf` overflow (`data_len > read_buf_cap - read_buf_len`) with `fsm_fail_emit -22`.
- Appends `data[0..data_len)` into `hs->read_buf` (RAM or `.rodata` via `BytesReadableDisj`).
- Loops while `read_buf_len ≥ 5 ∧ srv_state ≠ 5`: rejects record body `> 16704` with
  `fsm_fail_emit -22`, pauses cleanly on partial records, dispatches complete records to
  `bssl_tls13_server_step` with the `16384`-byte `out_cap` headroom guard, compacts `read_buf`,
  and accounts `total_out ≤ out_cap`. -/
def bsslTls13ServerFeedBytesSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q _ =>
    if ctxPtr = 0#64 ∨ outLenPtr = 0#64 then
      if outLenPtr = 0#64 then Q (-80#32, ()) m
      else
        ∃ (ol0 : BitVec 64) (R : Mem 64 → Prop),
          (cell64 outLenPtr ol0 ⋆ R) m ∧
          ∀ m', (cell64 outLenPtr 0#64 ⋆ R) m' → Q (-80#32, ()) m'
    else
      ∃ (ctx : SSL_SERVER_CTX) (ol0 : BitVec 64) (R0 : Mem 64 → Prop),
        (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆ R0) m ∧
        if ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32 ∨ ctx.hs.read_buf = 0#64 ∨
           ctx.hs.read_buf_cap.toNat < 5 then
          ∀ m', (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m' → Q (-80#32, ()) m'
        else
          ∃ (rbBs dataBs certDer hsBufBs trBuf : List UInt8)
            (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
            rbBs.length = ctx.hs.read_buf_cap.toNat ∧
            ctx.hs.read_buf_len.toNat ≤ ctx.hs.read_buf_cap.toNat ∧
            (dataPtr ≠ 0#64 → dataBs.length = dataLen.toNat) ∧
            certDer.length = ctx.cred.cert_der_len.toNat ∧
            TrBufWf ctx.hs.transcript trBuf ∧
            SslAeadMatches ctx.hs.write_aead wrAead? ∧
            (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆
              SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆
              cell64 outLenPtr ol0 ⋆ R) m ∧
            (dataLen ≠ 0#64 → dataPtr ≠ 0#64 → BytesReadableDisj ro R m dataPtr dataBs) ∧
            BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
            m.inter ro.mem = ∅ ∧
            let allowPlain : Bool := decide (ctx.hs.write_aead.ctx.aead = 0#64)
            if ctx.hs.read_buf_cap.toNat - ctx.hs.read_buf_len.toNat < dataLen.toNat then
              let ctxF := srvCtxAfterFailEmit ctx 22#32 outPtr outLenPtr
              ∀ (trBuf' : List UInt8) m',
                (Eq (ctxF.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆
                  SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                  SrvFailEmitOutMem ctx.hs 22#32 allowPlain wrAead? outPtr outLenPtr
                    outCap.toNat ⋆ R) m' → Q (-22#32, ()) m'
            else
              let appended := if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then dataBs else []
              let stream0 := rbBs.take ctx.hs.read_buf_len.toNat ++ appended
              let split0 := splitSrvRecords stream0
              ∀ (rc : BitVec 32) (ctx' : SSL_SERVER_CTX)
                (rbBs' hsBufBs' trBuf' outBs : List UInt8) (totalOut : BitVec 64) m',
                rbBs'.length = ctx.hs.read_buf_cap.toNat →
                ctx'.hs.read_buf = ctx.hs.read_buf →
                ctx'.hs.read_buf_cap = ctx.hs.read_buf_cap →
                ctx'.hs.read_buf_len.toNat ≤ stream0.length →
                outBs.length = totalOut.toNat →
                totalOut.toNat ≤ outCap.toNat →
                (ctx.srv_state = 5#32 →
                  rc = 1#32 ∧ totalOut = 0#64 ∧
                  ctx' = ctx.set_hs
                    (ctx.hs.set_read_buf_len (BitVec.ofNat 64 stream0.length)) ∧
                  rbBs'.take stream0.length = stream0) →
                (rc = 1#32 →
                  ∃ (consumed : Nat), consumed ≤ stream0.length ∧
                    let rem := stream0.drop consumed
                    ctx'.hs.read_buf_len = BitVec.ofNat 64 rem.length ∧
                    rbBs'.take rem.length = rem ∧
                    (ctx'.srv_state = 5#32 ∨ rem.length < 5 ∨
                      5 + (decodeU16BE ((rem.drop 3).take 2)).getD 0 > rem.length) ∧
                    match split0 with
                    | .ok _ rem0 => ctx'.srv_state ≠ 5#32 → rem = rem0
                    | .overflow _ _ => ctx'.srv_state = 5#32) →
                (rc.toInt < 0 →
                  ctx'.srv_state = 255#32 ∧ ctx'.hs.dead = 1#8 ∧ ctx'.hs.state = 255#32 ∧
                  ctx'.hs.wait = 0#32 ∧
                  ∃ (consumed : Nat), consumed ≤ stream0.length ∧
                    let rem := stream0.drop consumed
                    ctx'.hs.read_buf_len = BitVec.ofNat 64 rem.length ∧
                    rbBs'.take rem.length = rem) →
                (rc = 1#32 ∨ rc.toInt < 0) →
                (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx.hs.read_buf) ⋆
                  SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                  (if outPtr = 0#64 then emp
                   else Eq (outBs.At outPtr) ⋆
                     region (outPtr + totalOut) (outCap.toNat - totalOut.toNat)) ⋆
                  cell64 outLenPtr totalOut ⋆ R) m' → Q (rc, ()) m'

/-- Canonical spec for `bssl_tls13_server_protocol_method()` (Audit `#135`):
returns `.data.rel.ro` pointer `ro.addr "k_bssl_tls13_server_method__ro_bytes"`. -/
def bsslTls13ServerProtocolMethodSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bssl_tls13_server_method__ro_bytes"

/-- Canonical unified spec for `bssl_tls13_server_init(ctx, tr_buf, tr_cap, work_buf, work_cap,
cred)` (Audit `#136`):
- Rejects null `ctx` or null `cred` with `0#32` and zero memory requirements.
- Accepts uninitialized `region ctxPtr 2880` and RAM or `.rodata` `cred` & `cred->cert_der`.
- Installs `.data.rel.ro` `k_bssl_tls13_server_method__ro_bytes` and `k_bssl_x509_method__ro_bytes`,
  carves `srvInitHsBuf workBuf workCap`, and initializes `&ctx->hs.transcript`.
- On invalid certificate DER (`0#32`): `cred` remains all-zero (`priv_seed` NOT copied!),
  `send_ccs = 0#32`.
- On valid certificate DER (`1#32`): `extractEd25519Cert certDer false = some ext`, copies
  `ext.pub32` into `ctx->cred.pubkey` and `cred->{cert_der,cert_der_len,priv_seed}`, sets
  `srv_state := 0#32`, `send_ccs := 1#32`. -/
def bsslTls13ServerInitSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, trBuf, trCap, workBuf, workCap, credPtr, ()) m Q _ =>
    if ctxPtr = 0#64 ∨ credPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (srvMethodPtr x509Ptr : BitVec 64) (cred : BSSL_SERVER_CRED) (certDer : List UInt8)
        (R : Mem 64 → Prop),
        ro.addr "k_bssl_tls13_server_method__ro_bytes" = some srvMethodPtr ∧
        ro.addr "k_bssl_x509_method__ro_bytes" = some x509Ptr ∧
        (cred.cert_der ≠ 0#64 → certDer.length = cred.cert_der_len.toNat) ∧
        (region ctxPtr 2880 ⋆ R) m ∧
        BytesReadableDisj ro R m credPtr cred.toBytes ∧
        (cred.cert_der ≠ 0#64 → cred.cert_der_len ≠ 0#64 →
          BytesReadableDisj ro R m cred.cert_der certDer) ∧
        ∀ (rc : BitVec 32) (ctx0 : SSL_SERVER_CTX) m',
          (rc = 0#32 ∨ rc = 1#32) →
          (cred.cert_der = 0#64 ∨ extractEd25519Cert certDer false = none → rc = 0#32) →
          (rc = 0#32 →
            let ctxFail := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
            (Eq (ctxFail.At ctxPtr) ⋆ R) m' → Q (0#32, ()) m') ∧
          (rc = 1#32 →
            ∀ ext, extractEd25519Cert certDer false = some ext →
              let ctxOk := srvInitCtxOk ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
                cred ext.pub32
              (Eq (ctxOk.At ctxPtr) ⋆ R) m' → Q (1#32, ()) m')

/-! ## 5. Canonical `34`-Row `SpecEntry` Table (`Src.Ssl.Tls13Server`) -/

/-- Canonical `34`-row `SpecEntry` table matching `Src.Ssl.Tls13Server` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  -- Chunk 1: `bssl_srv_ch` (10 fns)
  [ ⟨"chp_u16", [i64], [i16], chpU16Spec ro, true⟩
  , ⟨"chp_put_u16", [i64, i16], [], chpPutU16Spec, true⟩
  , ⟨"chp_put_u24", [i64, i64], [], chpPutU24Spec, true⟩
  , ⟨"chp_has_u16", [i64, i64, i16], [i32], chpHasU16Spec ro, true⟩
  , ⟨"chp_find_ks", [i64, i64, i64, i64, i64], [i32], chpFindKsSpec ro, true⟩
  , ⟨"chp_parse_exts", [i64, i64, i64, i64, i64], [i32], chpParseExtsSpec ro, true⟩
  , ⟨"chp_parse_ch_core",
      [i64, i64, i64, i64, i64, i64], [i32], chpParseChCoreSpec ro, true⟩
  , ⟨"bssl_parse_tls13_ch_raw",
      [i64, i64, i64, i64, i64, i64], [i32], bsslParseTls13ChRawSpec ro, true⟩
  , ⟨"bssl_parse_tls13_ch_ctx",
      [i64, i64, i64, i64, i64], [i32], bsslParseTls13ChCtxSpec ro, true⟩
  , ⟨"bssl_emit_tls13_sh_rec",
      [i64, i64, i64, i64, i64, i64], [i32], bsslEmitTls13ShRecSpec ro, true⟩
  -- Chunk 2: `bssl_srv_flight` (11 fns)
  , ⟨"flt_put_u16", [i64, i16], [], fltPutU16Spec, true⟩
  , ⟨"flt_put_u24", [i64, i64], [], fltPutU24Spec, true⟩
  , ⟨"flt_fail", [i64, i32], [i32], fltFailSpec, true⟩
  , ⟨"srv_append_sealed",
      [i64, i64, i64, i64, i64, i64], [i32], srvAppendSealedSpec ro, true⟩
  , ⟨"srv_emit_ee_cert", [i64, i64, i64, i64], [i32], srvEmitEeCertSpec ro, true⟩
  , ⟨"srv_emit_cv", [i64, i64, i64, i64], [i32], srvEmitCvSpec ro, true⟩
  , ⟨"srv_emit_fin", [i64, i64, i64, i64], [i32], srvEmitFinSpec ro, true⟩
  , ⟨"srv_install_hs_keys", [i64], [i32], srvInstallHsKeysSpec ro, true⟩
  , ⟨"srv_install_app_write", [i64], [i32], srvInstallAppWriteSpec ro, true⟩
  , ⟨"srv_compute_ecdhe", [i64], [i32], srvComputeEcdheSpec, true⟩
  , ⟨"bssl_srv_send_flight",
      [i64, i64, i64, i64, i64, i64], [i32], bsslSrvSendFlightSpec ro, true⟩
  -- Chunk 3: `bssl_srv_fsm` (13 fns)
  , ⟨"fsm_u16", [i64], [i16], fsmU16Spec ro, true⟩
  , ⟨"fsm_u24", [i64], [i32], fsmU24Spec ro, true⟩
  , ⟨"fsm_fail", [i64, i32], [i32], fsmFailSpec, true⟩
  , ⟨"fsm_fail_emit", [i64, i32, i64, i64, i8], [i32], fsmFailEmitSpec ro, true⟩
  , ⟨"srv_send_hrr",
      [i64, i64, i64, i64, i64, i64], [i32], srvSendHrrSpec ro, true⟩
  , ⟨"srv_dispatch_ch", [i64, i64, i64, i64, i64], [i32], srvDispatchChSpec ro, true⟩
  , ⟨"srv_step_ch", [i64, i64, i64, i64, i64], [i32], srvStepChSpec ro, true⟩
  , ⟨"srv_fin_verify_and_switch",
      [i64, i64, i64, i64, i64], [i32], srvFinVerifyAndSwitchSpec ro, true⟩
  , ⟨"bssl_tls13_server_fin_step",
      [i64, i64, i64, i64, i64], [i32], bsslTls13ServerFinStepSpec ro, true⟩
  , ⟨"bssl_tls13_server_step",
      [i64, i64, i64, i64, i64], [i32], bsslTls13ServerStepSpec ro, true⟩
  , ⟨"bssl_tls13_server_feed_bytes",
      [i64, i64, i64, i64, i64, i64], [i32], bsslTls13ServerFeedBytesSpec ro, true⟩
  , ⟨"bssl_tls13_server_protocol_method",
      [], [i64], bsslTls13ServerProtocolMethodSpec ro, true⟩
  , ⟨"bssl_tls13_server_init",
      [i64, i64, i64, i64, i64, i64], [i32], bsslTls13ServerInitSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
