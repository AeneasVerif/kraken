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
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Transcript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Tls13
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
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
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, Zeroization Models, & Wire Encoders/Parsers -/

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
  zeroSslAeadCtx actx.ctx._pad0

/-- Zeroed `bssl_hash_ctx_u` (`208` zero bytes). -/
def hashCtxZero : bssl_hash_ctx_u :=
  { _bytes := 0#1664 }

/-- Exact server-context fail-closed state (`flt_fail` / `fsm_fail`). -/
noncomputable def srvCtxFailClosed (ctx : SSL_SERVER_CTX) (alert : BitVec 32) : SSL_SERVER_CTX :=
  (ctx.set_hs (Tls13Enc.hsFailClosed ctx.hs alert)).set_srv_state 255#32

/-- Exact `bssl_hs_zero_all` post-state preserving `hs0.transcript` and `EVP_AEAD_CTX` tail pad.
-/
def hsZeroFrom (hs0 : SSL_HANDSHAKE) : SSL_HANDSHAKE :=
  hsZeroPreservingTranscript hs0

/-- Exact `(hs_buf, hs_buf_cap)` carve-out computed by `bssl_tls13_server_init`. -/
def srvInitHsBuf (workBuf workCap : BitVec 64) : BitVec 64 × BitVec 64 :=
  if workBuf ≠ 0#64 ∧ 34000 ≤ workCap.toNat then (workBuf + 16896#64, workCap - 16896#64)
  else if workBuf ≠ 0#64 ∧ 16384 ≤ workCap.toNat then
    let half := workCap >>> 1; (workBuf + half, workCap - half)
  else (0#64, 0#64)

/-- Base `SSL_SERVER_CTX` produced by `bssl_tls13_server_init` prior to `cred` copy (exact post
state when certificate extraction fails: `cred` stays all-zero, `send_ccs = 0`). -/
def srvInitCtxBase (ctx0 : SSL_SERVER_CTX) (trBuf trCap workBuf workCap srvMethodPtr x509Ptr :
    BitVec 64) : SSL_SERVER_CTX :=
  let (hb, hcap) := srvInitHsBuf workBuf workCap
  let hsBase : SSL_HANDSHAKE :=
    { hsZeroFrom ctx0.hs with
      min_version := 0x0304#16, max_version := 0x0304#16, in_handshake := 1#8, is_server := 1#8,
      selected_group := 0x001d#16, method := srvMethodPtr, x509_method := x509Ptr,
      work_buf := workBuf, work_cap := workCap, hs_buf := hb, hs_buf_cap := hcap,
      transcript :=
        { md := 0#64, active_hash_type := 0#32, error := 0#32, buffer_len := 0#64,
          buffer_cap := trCap, buffer := trBuf, hash := hashCtxZero } }
  { hs := hsBase,
    cred := { cert_der := 0#64, cert_der_len := 0#64,
              priv_seed := c0ArrZero 32, pubkey := c0ArrZero 32 },
    rbio := 0#64, wbio := 0#64, srv_state := 0#32, send_ccs := 0#32,
    in_buf := 0#64, in_len := 0#64, in_cap := 0#64 }

/-- Exact post-state of `bssl_tls13_server_init` on valid certificate extraction `pub32`. -/
def srvInitCtxOk (ctx0 : SSL_SERVER_CTX) (trBuf trCap workBuf workCap srvMethodPtr x509Ptr :
    BitVec 64) (cred : BSSL_SERVER_CRED) (pub32 : List UInt8) : SSL_SERVER_CTX :=
  let base := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
  { base with
    cred := { cert_der := cred.cert_der, cert_der_len := cred.cert_der_len,
              priv_seed := cred.priv_seed,
              pubkey := c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pub32 },
    srv_state := 0#32, send_ccs := 1#32 }

/-- Canonical 6-byte middlebox compatibility ChangeCipherSpec record `[20, 3, 3, 0, 1, 1]`. -/
def ccsRecordBytes : List UInt8 :=
  [20, 0x03, 0x03, 0, 1, 1]

/-- Canonical 7-byte plaintext TLS 1.3 fatal alert record `[21, 3, 3, 0, 2, 2, alert & 0xff]`. -/
def plainFatalAlertBytes (alert : BitVec 32) : List UInt8 :=
  [21, 0x03, 0x03, 0, 2, 2, UInt8.ofNat (alert.toNat % 256)]

/-- P-256 fallback scalar clamp (`priv[0] &= 0x7f; priv[31] |= 1`). -/
def p256ClampPrivate (priv : C0Arr (BitVec 8) 32) : C0Arr (BitVec 8) 32 :=
  (priv.set 0 (priv.get 0 &&& 0x7f#8)).set 31 (priv.get 31 ||| 1#8)

/-- Byte-list view of `p256ClampPrivate` (`priv[0] &= 0x7f`, `priv[31] |= 1`). -/
def p256ClampBytes (bs : List UInt8) : List UInt8 :=
  bs.mapIdx fun i b =>
    if i == 0 then b &&& 0x7f else if i == 31 then b ||| 1 else b

/-- RFC 7748 §6.1 X25519 public-key derivation (`X25519_public_from_private`). -/
def srvX25519PubFromPriv (priv32 : List UInt8) : List UInt8 :=
  X25519.encodeUCoordinate (X25519.x25519Nat (LeanQbe.T.Native.littleEndian priv32) 9)

/-- RFC 7748 §6.1 X25519 ECDH with all-zero low-order output rejection (`X25519`). -/
def srvX25519Ecdh (priv32 peer32 : List UInt8) : Option (List UInt8) :=
  if priv32.length != 32 || peer32.length != 32 then none
  else
    let out := X25519.x25519Spec priv32 peer32
    if out == List.replicate 32 0 then none else some out

/-- NIST P-256 checked scalar multiplication (`1 ≤ d < n256`, `(x, y)` on P-256, `Z ≠ 0`). -/
def srvP256ScalarMulChecked (d x y : Nat) : Option (Nat × Nat) :=
  if 1 ≤ d ∧ d < P256Ecc.n256 ∧ x < P256Ecc.p256 ∧ y < P256Ecc.p256 ∧
     P256Ecc.fpSqr y =
       P256Ecc.fpAdd
         (P256Ecc.fpAdd (P256Ecc.fpMul (P256Ecc.fpSqr x) x) (P256Ecc.fpMul P256Ecc.a256 x))
         P256Ecc.b256 then
    let pt : P256Ecc.JacPt :=
      ⟨x % P256Ecc.p256, y % P256Ecc.p256,
        if x % P256Ecc.p256 = 0 ∧ y % P256Ecc.p256 = 0 then 0 else 1⟩
    let q := P256Ecc.jacScalarMulLoop d pt 256 P256Ecc.JacPt.inf
    if q.Z ≠ 0 then some (P256Ecc.jacToAffPair q) else none
  else none

/-- NIST P-256 SEC1 uncompressed keygen (`0x04 || BE32(x) || BE32(y)`). -/
def srvP256KeygenSec1 (scalarBE32 : List UInt8) : Option (List UInt8) :=
  if scalarBE32.length == 32 then
    match srvP256ScalarMulChecked (LeanQbe.T.Native.littleEndian scalarBE32.reverse)
        P256Ecc.Gx P256Ecc.Gy with
    | some (ox, oy) =>
      some (0x04 :: (LeanQbe.T.Native.decodeBytesAux ox 32).reverse ++
        (LeanQbe.T.Native.decodeBytesAux oy 32).reverse)
    | none => none
  else none

/-- NIST P-256 SEC1 uncompressed ECDH (`p256_ecdh_sec1`). -/
def srvP256EcdhSec1 (scalarBE32 peerSEC1 : List UInt8) : Option (List UInt8) :=
  if scalarBE32.length == 32 && peerSEC1.length == 65 && peerSEC1[0]? == some 0x04 then
    let x := LeanQbe.T.Native.littleEndian ((peerSEC1.drop 1).take 32).reverse
    let y := LeanQbe.T.Native.littleEndian (peerSEC1.drop 33).reverse
    match srvP256ScalarMulChecked (LeanQbe.T.Native.littleEndian scalarBE32.reverse) x y with
    | some (ox, _) => some (LeanQbe.T.Native.decodeBytesAux ox 32).reverse
    | none => none
  else none

/-- Deterministic RFC 8032 Ed25519 signature (`ed25519SignSpec` is always `some` on 32B seeds). -/
def srvEd25519Sign (seed32 msg : List UInt8) : List UInt8 :=
  (ed25519SignSpec seed32 msg).getD []

/-- Pure RFC 8446 §4.2.8 server ECDHE keygen + shared-secret outcome (`srv_compute_ecdhe`). -/
inductive SrvEcdheOutcome
  | ok (hs' : SSL_HANDSHAKE)
  | err (alert : BitVec 32) (hs' : SSL_HANDSHAKE)

/-- Exact deterministic specification of `srv_compute_ecdhe(hs)` (RFC 8446 §4.2.8, RFC 7748,
FIPS 186-4 P-256):
- `selected_group = 0x0017` (`secp256r1`): keygen with `p256ClampPrivate` fallback (`-80` if still
  invalid), then `srvP256EcdhSec1` against `hs.peer_ecdhe_p256` (`-47` on bad peer point).
- Otherwise (`x25519`, `0x001d`): derives `ecdhe_public` via `srvX25519PubFromPriv` and
  `ecdhe_shared` via `srvX25519Ecdh` (`-47` on all-zero shared secret). -/
noncomputable def srvComputeEcdhePure (hs : SSL_HANDSHAKE) : SrvEcdheOutcome :=
  if hs.selected_group = 0x0017#16 then
    let priv0 := c0ArrToByteList hs.ecdhe_private
    let (privArr, kg?) :=
      match srvP256KeygenSec1 priv0 with
      | some pub => (hs.ecdhe_private, some pub)
      | none =>
        let pc := p256ClampPrivate hs.ecdhe_private
        (pc, srvP256KeygenSec1 (c0ArrToByteList pc))
    match kg? with
    | none =>
      .err 80#32
        ((hs.set_ecdhe_private privArr).set_ecdhe_public_p256 (c0ArrZero 65))
    | some pub65 =>
      let hs1 :=
        (hs.set_ecdhe_private privArr).set_ecdhe_public_p256
          (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pub65)
      match srvP256EcdhSec1 (c0ArrToByteList privArr) (c0ArrToByteList hs.peer_ecdhe_p256) with
      | none => .err 47#32 (hs1.set_ecdhe_shared (c0ArrZero 32))
      | some sh32 =>
        .ok (hs1.set_ecdhe_shared (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32))
  else
    let priv0 := c0ArrToByteList hs.ecdhe_private
    let peer0 := c0ArrToByteList hs.peer_pubkey
    let pub32 := srvX25519PubFromPriv priv0
    let hs1 := hs.set_ecdhe_public (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pub32)
    match srvX25519Ecdh priv0 peer0 with
    | none => .err 47#32 (hs1.set_ecdhe_shared (c0ArrZero 32))
    | some sh32 =>
      .ok (hs1.set_ecdhe_shared (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 sh32))

/-- Exact RFC 8446 §4.4.1 post-HelloRetryRequest transcript:
`initHash(cipher) → update(CH1) → updateForHrr(message_hash || Hash(CH1)) → update(HRR_body)`. -/
def srvHrrTranscript (cipherId : BitVec 16) (bt : BufferedTranscript)
    (chBs hrrRec : List UInt8) : BufferedTranscript :=
  let bt1 := (bt.initHash (UInt16.ofBitVec cipherId)).2
  let bt2 := (bt1.update chBs).2
  let bt3 := bt2.updateForHrr.2
  (bt3.update (hrrRec.drop 5)).2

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
  | warningOverflow (nextWarnCount : BitVec 8)
  | peerFatal (peerRec : BitVec 8) (alert : BitVec 32)
  | closeNotifyReject
  | failEmit (alert : BitVec 32)
  deriving DecidableEq, Repr

/-- Pure RFC 8446 §6 alert outcome (`bssl_tls13_process_alert` + close-notify reject). -/
def srvAlertOutcomePure (warnCount : BitVec 8) (alertBs : List UInt8) : SrvAlertOutcome :=
  match alertBs with
  | [lvl, desc] =>
    if lvl == 1 then
      if desc == 0 then .closeNotifyReject
      else if desc != 90 then .failEmit 50#32
      else
        let nextW := warnCount + 1#8
        if 4 < nextW.toNat then .warningOverflow nextW else .warningUserCanceled nextW
    else if lvl == 2 then
      .peerFatal (if desc ≠ 0 then desc.toBitVec else 1#8)
        (if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32)
    else .failEmit 47#32
  | _ => .failEmit 50#32

def srvAlertOutcome (hs : SSL_HANDSHAKE) (alertBs : List UInt8) : SrvAlertOutcome :=
  srvAlertOutcomePure hs.warning_alert_count alertBs

/-- Non-null, non-wrapping address range for a `2880`-byte `SSL_SERVER_CTX` object. -/
def CtxPtrValid (ctxPtr : BitVec 64) : Prop :=
  ctxPtr ≠ 0#64 ∧ ctxPtr.toNat + 2880 < 2 ^ 64

/-- `.rodata` presence of the 32-byte `k_srv_hrr_random` constant (`SHA-256("HelloRetryRequest")`).
-/
def HrrRandomSrvRo (ro : RoState) : Prop :=
  ∃ (hrrPtr : BitVec 64) (R_ro : Mem 64 → Prop),
    ro.addr "k_srv_hrr_random" = some hrrPtr ∧ hrrPtr ≠ 0#64 ∧
    (Eq (kHelloRetryRequest.At hrrPtr) ⋆ R_ro) ro.mem

/-- `.data.rel.ro` server `SSL_PROTOCOL_METHOD` vtable at `methPtr` bound to the canonical server
method targets in `ro.codeAddr`. -/
def SrvProtocolMethodRo (ro : RoState) (methPtr : BitVec 64) : Prop :=
  ∃ (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
    methPtr ≠ 0#64 ∧
    ro.codeAddr "bssl_tls13_set_read_state" = some meth.set_read_state ∧
    ro.codeAddr "bssl_tls13_set_write_state" = some meth.set_write_state ∧
    ro.codeAddr "bssl_tls13_server_fin_step" = some meth.do_handshake ∧
    (Eq (meth.At methPtr) ⋆ R_ro) ro.mem

/-- Canonical server AEAD invariant: either inactive (`aead = 0`) or satisfying full
`SslAeadCtxInv` + `.data.rel.ro` `EvpAeadVtableRo`. -/
def SrvAeadState (ro : RoState) (actx : SSL_AEAD_CTX)
    (st? : Option (Tls13Cipher × Tls13TrafficKeys)) : Prop :=
  match st? with
  | none => actx.ctx.aead = 0#64
  | some (c, keys) =>
    SslAeadCtxInv ro actx c keys (UInt64.ofBitVec actx.seq) ∧ EvpAeadVtableRo ro actx.ctx.aead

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
      match tlsRecordSealBssl c wrKeys (UInt64.ofBitVec hs.write_aead.seq) abuf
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
  Tls13Enc.hsFailClosed hs1 alert

/-- Exact post-`SSL_SERVER_CTX` after `fsm_fail_emit`. -/
noncomputable def srvCtxAfterFailEmit (ctx : SSL_SERVER_CTX) (alert : BitVec 32)
    (outPtr outLenPtr : BitVec 64) : SSL_SERVER_CTX :=
  (ctx.set_hs (hsAfterSrvFailEmit ctx.hs alert outPtr outLenPtr)).set_srv_state 255#32

/-- Separation-logic postcondition for `out` / `*out_len` after `bssl_tls13_fail_emit`. -/
def SrvFailEmitOutMem (hs : SSL_HANDSHAKE) (alert : BitVec 32) (allowPlain : Bool)
    (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys))
    (outPtr outLenPtr : BitVec 64) (outCap : Nat) (oldOutLen : BitVec 64 := 0#64) :
    Mem 64 → Prop :=
  if outPtr = 0#64 ∨ outLenPtr = 0#64 then
    (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
    (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen)
  else if hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.write_aead.seq = 0xffffffffffffffff#64 then
    region outPtr outCap ⋆ cell64 outLenPtr 0#64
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
    (tr.buffer_cap = BitVec.ofNat 64 trBuf.length ∧ tr.buffer_len.toNat ≤ trBuf.length ∧
      trBuf.length < 2 ^ 64)

/-- Full server transcript invariant linking `hs.transcript` and `trBuf` to
`TranscriptStructMem` (`Spec.Ssl.SslTranscript`). -/
def SrvTrWf (ro : RoState) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (trBuf : List UInt8) : Prop :=
  TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
    (hs.transcript.At (hsPtr + 48#64)) ∧
  TrBufWf hs.transcript trBuf ∧
  (hs.transcript.buffer = 0#64 → bt.bufferCap = 0) ∧
  (hs.transcript.buffer ≠ 0#64 → trBuf.take bt.buffer.length = bt.buffer)

/-- In-place `&hs->expected_verify_data[0]` (`outPtr = hsPtr + 1992#64`) contract for
`bssl_tls13_finished_mac(hs, &hs->expected_verify_data[0], out_len, is_server)` used by
`srv_fin_verify_and_switch`. -/
def srvFinishedMacEvdSpec (ro : RoState) : Spec [i64, i64, i64, i32] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, isServer, ()) m Q _ =>
    outPtr = hsPtr + 1992#64 ∧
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
            (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R) m ∧
            let mac := Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th
            let hs' := hs.set_expected_verify_data (c0ArrSetPrefix hs.expected_verify_data mac)
            ∀ m',
              (Eq (hs'.At hsPtr) ⋆
                cell64 outLenPtr (BitVec.ofNat 64 c.hash.digestLen) ⋆ R) m' →
              Q (1#32, ()) m'

/-- Shared `SSL_HANDSHAKE` fields preserved across key installation and `ClientFinished`. -/
def SrvHsInstallPreserved (hs' hs : SSL_HANDSHAKE) : Prop :=
  hs'.read_buf = hs.read_buf ∧ hs'.read_buf_cap = hs.read_buf_cap ∧
  hs'.read_buf_len = hs.read_buf_len ∧ hs'.work_buf = hs.work_buf ∧
  hs'.work_cap = hs.work_cap ∧ hs'.hs_buf = hs.hs_buf ∧ hs'.hs_buf_cap = hs.hs_buf_cap ∧
  hs'.transcript.buffer = hs.transcript.buffer ∧
  hs'.transcript.buffer_cap = hs.transcript.buffer_cap ∧ hs'.method = hs.method

/-- Ephemeral secret & ECDHE wipe invariant enforced on `DONE` and `DEAD` (RFC 8446 §7.1). -/
def SrvHsEphemeralWiped (hs : SSL_HANDSHAKE) : Prop :=
  hs.expected_verify_data = c0ArrZero 48 ∧ hs.secret = c0ArrZero 48 ∧
  hs.client_handshake_secret = c0ArrZero 48 ∧ hs.server_handshake_secret = c0ArrZero 48 ∧
  hs.ecdhe_private = c0ArrZero 32 ∧ hs.ecdhe_shared = c0ArrZero 32

/-- Spatial postcondition for an exact outbound wire slice `bs` at nullable `outPtr` + `*out_len`.
-/
def SrvOutSliceMem (outPtr outLenPtr : BitVec 64) (outCap : Nat) (bs : List UInt8) :
    Mem 64 → Prop :=
  (if outPtr = 0#64 then emp
   else Eq (bs.At outPtr) ⋆
     region (outPtr + BitVec.ofNat 64 bs.length) (outCap - bs.length)) ⋆
  cell64 outLenPtr (BitVec.ofNat 64 bs.length)

/-- Metadata & peer/key fields preserved across key installation and flight emitters. -/
def SrvHsMetaPreserved (hs' hs : SSL_HANDSHAKE) : Prop :=
  hs'.in_handshake = hs.in_handshake ∧ hs'.is_server = hs.is_server ∧
  hs'.hrr_received = hs.hrr_received ∧ hs'.finished_verified = hs.finished_verified ∧
  hs'.ccs_sent = hs.ccs_sent ∧ hs'.selected_group = hs.selected_group ∧
  hs'.legacy_session_id_len = hs.legacy_session_id_len ∧
  hs'.legacy_session_id = hs.legacy_session_id ∧ hs'.server_random = hs.server_random ∧
  hs'.empty_record_count = hs.empty_record_count ∧
  hs'.warning_alert_count = hs.warning_alert_count ∧
  hs'.consec_ccs_count = hs.consec_ccs_count ∧
  hs'.peer_alert_received = hs.peer_alert_received ∧
  hs'.hs_has_unprocessed = hs.hs_has_unprocessed ∧ hs'.ecdhe_private = hs.ecdhe_private ∧
  hs'.peer_pubkey = hs.peer_pubkey ∧ hs'.peer_ecdhe_p256 = hs.peer_ecdhe_p256 ∧
  hs'.ecdhe_shared = hs.ecdhe_shared ∧
  hs'.resumption_master_secret = hs.resumption_master_secret ∧ hs'.last_alert = hs.last_alert

/-- Shared `SSL_HANDSHAKE` fields preserved across server flight emission steps. -/
def SrvHsCorePreserved (hs' hs : SSL_HANDSHAKE) : Prop :=
  SrvHsInstallPreserved hs' hs ∧ SrvHsMetaPreserved hs' hs ∧ hs'.hs_buf_len = hs.hs_buf_len ∧
  hs'.read_aead = hs.read_aead ∧ hs'.cipher_id = hs.cipher_id ∧
  hs'.hash_len = hs.hash_len ∧ hs'.key_len = hs.key_len ∧ hs'.dead = hs.dead ∧
  hs'.secret = hs.secret ∧ hs'.client_handshake_secret = hs.client_handshake_secret ∧
  hs'.server_handshake_secret = hs.server_handshake_secret ∧
  hs'.ecdhe_public = hs.ecdhe_public ∧ hs'.ecdhe_public_p256 = hs.ecdhe_public_p256

/-- Shared `SSL_SERVER_CTX` buffer/config fields preserved across server steps. -/
def SrvCtxBufPreserved (ctx' ctx : SSL_SERVER_CTX) : Prop :=
  SrvHsInstallPreserved ctx'.hs ctx.hs ∧ ctx'.cred = ctx.cred

/-- Effective writable prefix size of `hs.work_buf` disjoint from `hs.hs_buf`. -/
def srvWlim (hs : SSL_HANDSHAKE) : Nat :=
  if hs.hs_buf ≠ 0#64 ∧ hs.work_buf < hs.hs_buf then (hs.hs_buf - hs.work_buf).toNat
  else hs.work_cap.toNat

/-- Optional handshake reassembly buffer memory (`hs_buf != null && hs_buf_cap > 0`). -/
def HsBufMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then Eq (hsBufBs.At hs.hs_buf) else emp

/-- Workspace footprint for server handlers (`work_buf` prefix + optional `hs_buf`). -/
def SrvWorkMem (hs : SSL_HANDSHAKE) (hsBufBs : List UInt8) : Mem 64 → Prop :=
  (if hs.work_buf = 0#64 then emp else region hs.work_buf (srvWlim hs)) ⋆ HsBufMem hs hsBufBs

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

/-! ## 1b. Layer A: Pure RFC 8446 Server Protocol State & Exact Wire Evaluators

Pointer-free, `Mem`-free, `RoState`-free mathematical model of every byte sent and received by
the BoringSSL TLS 1.3 server across RFC 8446 §4.1.2–§4.4.4 (handshake), §5.1–§5.3 (record layer),
§6 (alerts), §7.1 (key schedule), and §D.4 (middlebox compatibility CCS). -/

/-- Active TLS 1.3 §7.1 handshake & application secrets stored in `SSL_HANDSHAKE` while awaiting
`ClientFinished` (`BSSL_SRV_READ_CLIENT_FINISHED = 4`). Wiped to zero on `DONE` or `DEAD`. -/
structure SrvHsSecrets where
  secret : List UInt8
  clientHsSecret : List UInt8
  serverHsSecret : List UInt8
  clientAppSecret0 : List UInt8
  serverAppSecret0 : List UInt8
  deriving DecidableEq

/-- Pure RFC 8446 TLS 1.3 server protocol state (pointer-free, `Mem`-free, `RoState`-free).
Every wire byte sent or received by the server is uniquely determined by `SrvPureState` plus the
server's static Ed25519 credential `(certDer, privSeed)`. -/
structure SrvPureState where
  srvState : BitVec 32
  hsState : BitVec 32
  wait : BitVec 32
  dead : Bool
  inHandshake : Bool
  isServer : Bool
  hrrReceived : Bool
  finishedVerified : Bool
  ccsSent : Bool
  sendCcs : Bool
  cipherId : BitVec 16
  selectedGroup : BitVec 16
  hashLen : Nat
  keyLen : Nat
  legacySidLen : BitVec 8
  legacySid : List UInt8
  serverRandom : List UInt8
  ecdhePrivate : List UInt8
  ecdhePublicX : List UInt8
  ecdhePublicP : List UInt8
  peerPubX : List UInt8
  peerPubP : List UInt8
  ecdheShared : List UInt8
  hsSecrets? : Option SrvHsSecrets
  resumptionSecret? : Option (List UInt8)
  emptyRecCount : BitVec 8
  warnAlertCount : BitVec 8
  consecCcsCount : BitVec 8
  peerAlertReceived : BitVec 8
  lastAlert : BitVec 32
  hsHasUnprocessed : Bool
  hsBufEnabled : Bool
  hsBufCap : Nat
  workCap : Nat
  wlim : Nat
  hsBuf : List UInt8
  bt : BufferedTranscript
  btCid? : Option Tls13Cipher
  rdAead? : Option (Tls13Cipher × Tls13TrafficKeys × BitVec 64)
  wrAead? : Option (Tls13Cipher × Tls13TrafficKeys × BitVec 64)
  deriving DecidableEq

/-- Exact bytes emitted by `bssl_tls13_fail_emit` on pure state `st` (RFC 8446 §6.2 / §D.4). -/
def srvFailEmitBytesPure (st : SrvPureState) (alert : BitVec 32) (allowPlain : Bool) :
    List UInt8 :=
  match st.wrAead? with
  | some (c, wrKeys, seq) =>
    if seq = 0xffffffffffffffff#64 then []
    else
      let ccs := if !st.isServer ∧ !st.ccsSent ∧ st.inHandshake then ccsRecordBytes else []
      let abuf : List UInt8 := [2, UInt8.ofNat (alert.toNat % 256)]
      match tlsRecordSealBssl c wrKeys (UInt64.ofBitVec seq) abuf ssl3RtAlert 0 with
      | .ok sealed => ccs ++ sealed
      | .error _ => []
  | none => if allowPlain then plainFatalAlertBytes alert else []

/-- Pure fail-closed transition (`bssl_tls13_fail_closed` + `srv_state := 255`): zeroes all
secret/ECDHE buffers, tears down both AEADs, and locks transcript (`error := 1`, `md? := none`).
-/
def srvFailPure (st : SrvPureState) (alert : BitVec 32) : SrvPureState :=
  { st with
    srvState := 255#32, hsState := 255#32, wait := 0#32, dead := true, lastAlert := alert,
    ecdhePrivate := List.replicate 32 0, ecdhePublicX := List.replicate 32 0,
    ecdhePublicP := List.replicate 65 0, peerPubX := List.replicate 32 0,
    peerPubP := List.replicate 65 0, ecdheShared := List.replicate 32 0,
    hsSecrets? := none, resumptionSecret? := none,
    bt := { st.bt with err := true, md? := none, buffer := [] },
    btCid? := none, rdAead? := none, wrAead? := none }

/-- Pure `bssl_tls13_fail_emit` transition (updates `ccsSent` when a client emits compat CCS
before an encrypted alert, then applies `srvFailPure`). -/
def srvFailEmitPure (st : SrvPureState) (alert : BitVec 32) (hasOut : Bool) : SrvPureState :=
  let st1 :=
    if hasOut ∧ st.wrAead?.isSome ∧ !st.isServer ∧ !st.ccsSent ∧ st.inHandshake then
      { st with ccsSent := true }
    else st
  srvFailPure st1 alert

/-- Pure RFC 8446 §4.2.8 ECDHE keygen + shared-secret step on `SrvPureState`. -/
inductive SrvEcdheStateRes
  | ok (st' : SrvPureState)
  | err (alert : BitVec 32) (st' : SrvPureState)

def srvComputeEcdheState (st : SrvPureState) : SrvEcdheStateRes :=
  if st.selectedGroup = 0x0017#16 then
    let (priv1, kg?) :=
      match srvP256KeygenSec1 st.ecdhePrivate with
      | some pub => (st.ecdhePrivate, some pub)
      | none =>
        let pc := p256ClampBytes st.ecdhePrivate
        (pc, srvP256KeygenSec1 pc)
    match kg? with
    | none =>
      .err 80#32 { st with ecdhePrivate := priv1, ecdhePublicP := List.replicate 65 0 }
    | some pub65 =>
      let st1 := { st with ecdhePrivate := priv1, ecdhePublicP := pub65 }
      match srvP256EcdhSec1 priv1 st.peerPubP with
      | none => .err 47#32 { st1 with ecdheShared := List.replicate 32 0 }
      | some sh32 => .ok { st1 with ecdheShared := sh32 }
  else
    let pub32 := srvX25519PubFromPriv st.ecdhePrivate
    let st1 := { st with ecdhePublicX := pub32 }
    match srvX25519Ecdh st.ecdhePrivate st.peerPubX with
    | none => .err 47#32 { st1 with ecdheShared := List.replicate 32 0 }
    | some sh32 => .ok { st1 with ecdheShared := sh32 }

/-- Pure RFC 8446 §4.1.3 / §4.3.1 / §4.4.2–§4.4.4 / §7.1 / §D.4 server flight outcome:
- `.ok c flightBs st'`: exact wire bytes `SH || CCS? || Seal(EE) || Seal(Cert) || Seal(CV) ||
  Seal(Fin)` and exact post-flight state (`srvState = 4`, `btFin`, `hsRdKeys`, `appWrKeys`).
- `.err alert posErr st'`: exact alert code, exact `*out_len` at failure, and fail-closed `st'`.
-/
inductive SrvFlightOutcome
  | ok (c : Tls13Cipher) (flightBs : List UInt8) (st' : SrvPureState)
  | err (alert : BitVec 32) (posErr : Nat) (st' : SrvPureState)

/-- Exact deterministic pure specification of `bssl_srv_send_flight` (RFC 8446 §4.1.3–§4.4.4,
§7.1, §D.4): binds X25519/P-256 ECDHE, `ServerHello`, optional CCS, `ksDeriveHandshake`,
`EncryptedExtensions`, `Certificate`, Ed25519 `CertificateVerify` (`srvEd25519Sign`),
`Finished` (`tls13FinishedVerifyData`), `ksDeriveApplication`, exact rolling transcript, and
exact failure-path `*out_len`. -/
def srvFlightPure (st : SrvPureState) (certDer privSeed chMsg : List UInt8)
    (pos0 outCap : Nat) : SrvFlightOutcome :=
  match srvComputeEcdheState st with
  | .err al stE => .err al pos0 (srvFailPure stE al)
  | .ok stE =>
    if pos0 > outCap ∨ outCap - pos0 < 256 ∨ stE.workCap < 2048 then
      .err 80#32 pos0 (srvFailPure stE 80#32)
    else
      let sid := stE.legacySid.take stE.legacySidLen.toNat
      let shRec := emitShRecBytes stE.selectedGroup stE.cipherId false sid
        stE.serverRandom stE.ecdhePublicX stE.ecdhePublicP
      let pos1 := pos0 + shRec.length
      let bt0? : Option (Tls13Cipher × BufferedTranscript) :=
        if stE.bt.err then none
        else match cipherIdToCipher? stE.cipherId with
        | none => none
        | some c =>
          if stE.srvState = 0#32 then
            if stE.bt.md?.isSome ∧ stE.btCid? ≠ some c then none
            else some (c, (stE.bt.initHash (UInt16.ofBitVec stE.cipherId)).2)
          else if stE.bt.md? = some c.hash then some (c, stE.bt)
          else none
      match bt0? with
      | none => .err 80#32 pos1 (srvFailPure stE 80#32)
      | some (c, bt0) =>
        let btSh := ((bt0.update chMsg).2.update (shRec.drop 5)).2
        let ccsOpt :=
          if stE.sendCcs ∧ !stE.ccsSent ∧ pos1 + 6 ≤ outCap then ccsRecordBytes else []
        let pos2 := pos1 + ccsOpt.length
        let stCcs := { stE with ccsSent := stE.ccsSent || !ccsOpt.isEmpty }
        let stKm := { stCcs with hashLen := c.hash.digestLen, keyLen := c.keyLen }
        if stE.hashLen ≠ c.hash.digestLen then
          .err 80#32 pos2 (srvFailPure stKm 80#32)
        else
          let thSh := c.hash.hash btSh.hashedMsgs
          let ksHs := ksDeriveHandshake (ksAdvance (ksInit c none) stE.ecdheShared) thSh
          let hsWrKeys := deriveTrafficKeys c ksHs.serverHsSecret
          let hsRdKeys := deriveTrafficKeys c ksHs.clientHsSecret
          if outCap < pos2 + 38 then .err 80#32 pos2 (srvFailPure stKm 80#32)
          else
            let eeRec := tls13RecordSeal c hsWrKeys 0 srvEeMsgBytes ssl3RtHandshake 0
            let pos3 := pos2 + eeRec.length
            let btEe := (btSh.update srvEeMsgBytes).2
            let certMsg := srvCertMsgBytes certDer
            if outCap < pos3 + certMsg.length + 64 ∨ stE.wlim < certMsg.length then
              .err 80#32 pos3 (srvFailPure stKm 80#32)
            else if 16384 < certMsg.length then
              .err 22#32 pos3 (srvFailPure stKm 22#32)
            else
              let certRec := tls13RecordSeal c hsWrKeys 1 certMsg ssl3RtHandshake 0
              let pos4 := pos3 + certRec.length
              let btCert := (btEe.update certMsg).2
              let thCert := c.hash.hash btCert.hashedMsgs
              let sig64 := srvEd25519Sign privSeed (certVerifySigInput true thCert)
              let cvMsg := srvCvMsgBytes sig64
              if outCap < pos4 + 104 then .err 80#32 pos4 (srvFailPure stKm 80#32)
              else
                let cvRec := tls13RecordSeal c hsWrKeys 2 cvMsg ssl3RtHandshake 0
                let pos5 := pos4 + cvRec.length
                let btCv := (btCert.update cvMsg).2
                let thCv := c.hash.hash btCv.hashedMsgs
                let fkey :=
                  hkdfExpandLabel c.hash ksHs.serverHsSecret labelFinished [] c.hash.digestLen
                let sfin := tls13FinishedVerifyData c.hash fkey thCv
                let finMsg := srvFinMsgBytes sfin
                if outCap < pos5 + finMsg.length + 32 then
                  .err 80#32 pos5 (srvFailPure stKm 80#32)
                else
                  let finRec := tls13RecordSeal c hsWrKeys 3 finMsg ssl3RtHandshake 0
                  let btFin := (btCv.update finMsg).2
                  let thFin := c.hash.hash btFin.hashedMsgs
                  let ksApp :=
                    ksDeriveApplication (ksAdvance ksHs (List.replicate c.hash.digestLen 0)) thFin
                  let appWrKeys := deriveTrafficKeys c ksApp.serverTrafficSecret0
                  let flightBs := shRec ++ ccsOpt ++ eeRec ++ certRec ++ cvRec ++ finRec
                  let secs : SrvHsSecrets :=
                    ⟨ksApp.secret, ksHs.clientHsSecret, ksHs.serverHsSecret,
                     ksApp.clientTrafficSecret0, ksApp.serverTrafficSecret0⟩
                  let stFin : SrvPureState :=
                    { stCcs with
                      srvState := 4#32, hsState := 7#32, wait := 3#32, dead := false,
                      keyLen := c.keyLen, hsSecrets? := some secs, bt := btFin, btCid? := some c,
                      rdAead? := some (c, hsRdKeys, 0#64), wrAead? := some (c, appWrKeys, 0#64) }
                  .ok c flightBs stFin

/-- Unified result of a single server record/message step (`rc`, exact `st'`, exact `outBs`). -/
structure SrvStepRes where
  rc : BitVec 32
  st : SrvPureState
  outBs : List UInt8
  deriving DecidableEq

/-- Exact pure specification of `srv_send_hrr` (RFC 8446 §4.1.4, §4.4.1, §D.4):
rejects second HRR (`-47`), rejects errored/unknown cipher or null `out` (`-80`), otherwise emits
exact `HRR || CCS?` and replaces the transcript with `message_hash || HRR`. -/
def srvSendHrrPure (st : SrvPureState) (chBs sidBs : List UInt8) (hasOut : Bool) : SrvStepRes :=
  if st.srvState = 1#32 then ⟨-47#32, srvFailPure st 47#32, []⟩
  else
    let hrrRec := emitShRecBytes st.selectedGroup st.cipherId true sidBs
      kHelloRetryRequest st.ecdhePublicX st.ecdhePublicP
    match cipherIdToCipher? st.cipherId with
    | none => ⟨-80#32, srvFailPure st 80#32, []⟩
    | some c =>
      if st.bt.err ∨ (st.bt.md?.isSome ∧ st.btCid? ≠ some c) ∨ !hasOut then
        ⟨-80#32, srvFailPure st 80#32, []⟩
      else
        let bt' := srvHrrTranscript st.cipherId st.bt chBs hrrRec
        let ccsOpt := if st.sendCcs ∧ !st.ccsSent then ccsRecordBytes else []
        ⟨1#32,
          { st with
            srvState := 1#32, hrrReceived := true,
            ccsSent := st.ccsSent || !ccsOpt.isEmpty, bt := bt', btCid? := some c },
          hrrRec ++ ccsOpt⟩

/-- Pure `ClientHello` parsing & state update matching `bssl_parse_tls13_ch_ctx` + CH1 `sid` copy
(`srv_dispatch_ch`, RFC 8446 §4.1.2). -/
def srvDispatchChPure (st : SrvPureState) (certDer privSeed chBs : List UInt8)
    (hasOut : Bool) : SrvStepRes :=
  let runFlight (stX : SrvPureState) : SrvStepRes :=
    if !hasOut then ⟨-80#32, stX, []⟩
    else match srvFlightPure stX certDer privSeed chBs 0 16384 with
      | .ok _ flightBs stF => ⟨1#32, stF, flightBs⟩
      | .err al _ stF => ⟨-al, stF, []⟩
  if chBs.getD 0 0 ≠ 1 then ⟨-10#32, srvFailPure st 10#32, []⟩
  else
    let chMlen := (beU24 chBs 1).toNat
    if 4 + chMlen < chBs.length then
      ⟨-10#32, srvFailPure { st with hsHasUnprocessed := true } 10#32, []⟩
    else if 4 + chMlen ≠ chBs.length then ⟨-50#32, srvFailPure st 50#32, []⟩
    else match chpParseChCorePure (chBs.drop 4) with
      | .err code => ⟨code, srvFailPure st (-code), []⟩
      | .ok cipher sid grpBits ox op =>
        let st1 := { st with peerPubX := ox.getD st.peerPubX }
        if st.hrrReceived then
          let curSid := st.legacySid.take st.legacySidLen.toNat
          let sidOk : Bool :=
            (cipher == st.cipherId) && (sid.length == st.legacySidLen.toNat) &&
            (sid.length == 0 || (sid == curSid))
          if !sidOk then ⟨-47#32, srvFailPure st1 47#32, []⟩
          else if st.selectedGroup == 0x0017#16 then
            match op with
            | some p => runFlight { st1 with peerPubP := p }
            | none => srvSendHrrPure st1 chBs curSid hasOut
          else if ox.isSome then runFlight st1
          else srvSendHrrPure st1 chBs curSid hasOut
        else
          let selGrp : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
          let stBase : SrvPureState :=
            { st1 with
              cipherId := cipher, hashLen := if cipher == 0x1302#16 then 48 else 32,
              keyLen := if cipher == 0x1301#16 then 16 else 32,
              legacySidLen := BitVec.ofNat 8 sid.length,
              legacySid :=
                if sid.length > 0 then sid ++ st.legacySid.drop sid.length else st.legacySid,
              selectedGroup := selGrp, hsSecrets? := none, resumptionSecret? := none }
          if selGrp == 0x0017#16 then
            match op with
            | some p => runFlight { stBase with peerPubP := p }
            | none => srvSendHrrPure stBase chBs sid hasOut
          else if ox.isSome then runFlight stBase
          else srvSendHrrPure stBase chBs sid hasOut

/-- Exact pure specification of `srv_step_ch` (RFC 8446 §4.1.2, §5.1): validates `ContentType =
handshake (22)`, empty-record cap `32`, `hs_buf` fragment reassembly (overflow `-47`, partial `2`,
wrong type `-10`, oversized `-47`), and dispatches complete `ClientHello` to `srvDispatchChPure`.
-/
def srvStepChPure (st : SrvPureState) (certDer privSeed recBs : List UInt8)
    (hasOut : Bool) : SrvStepRes :=
  if recBs.getD 0 0 ≠ 22 then ⟨-10#32, srvFailPure st 10#32, []⟩
  else
    let body := recBs.drop 5
    if body.isEmpty then
      let c1 := st.emptyRecCount + 1#8
      let st1 := { st with emptyRecCount := c1 }
      if 32 < c1.toNat then ⟨-10#32, srvFailPure st1 10#32, []⟩ else ⟨2#32, st1, []⟩
    else
      let stClr := { st with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
      if st.hsBufEnabled then
        if body.length > st.hsBufCap - st.hsBuf.length then
          ⟨-47#32, srvFailPure stClr 47#32, []⟩
        else
          let buf1 := st.hsBuf ++ body
          if buf1.length < 4 then
            ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩
          else if buf1.getD 0 0 ≠ 1 then
            ⟨-10#32, srvFailPure { stClr with hsBuf := [] } 10#32, []⟩
          else
            let chMlen := (beU24 buf1 1).toNat
            if 4 + chMlen > st.hsBufCap then
              ⟨-47#32, srvFailPure { stClr with hsBuf := [] } 47#32, []⟩
            else if 4 + chMlen > buf1.length then
              ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩
            else
              srvDispatchChPure { stClr with hsBuf := [], hsHasUnprocessed := false }
                certDer privSeed buf1 hasOut
      else if body.length < 4 then ⟨-50#32, srvFailPure stClr 50#32, []⟩
      else srvDispatchChPure stClr certDer privSeed body hasOut

/-- Exact RFC 8446 §5.2 encrypted record open matching `bssl_tls_open_record`
(`Spec.Ssl.TlsRecord.bsslTlsOpenRecordSpec`), including pre-AEAD framing/version/overflow guards
and inactive-AEAD / sequence-saturation `internal_error (80)`. -/
def srvOpenRecordPure (rdAead? : Option (Tls13Cipher × Tls13TrafficKeys × BitVec 64))
    (inBs : List UInt8) : RecordOpenResult :=
  match inBs with
  | _ :: b1 :: b2 :: b3 :: b4 :: _ =>
    let wireLen := b3.toNat * 256 + b4.toNat
    if 5 + wireLen ≠ inBs.length then .err sslAdDecodeError
    else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then .err sslAdProtocolVersion
    else if wireLen > bsslMaxEncryptedLen then .err sslAdRecordOverflow
    else match rdAead? with
    | none => .err sslAdInternalError
    | some (c, keys, seq) =>
      if seq + 1#64 = 0#64 then .err sslAdInternalError
      else if wireLen < 16 then .err sslAdBadRecordMac
      else bsslOpenOutcome c keys (UInt64.ofBitVec seq) inBs
  | _ => .err sslAdDecodeError

/-- Pure `ClientFinished` verification & RFC 8446 §7.1 key switch matching
`srv_fin_verify_and_switch` (`Src:716-745`). -/
def srvFinVerifyPure (st : SrvPureState) (msgBs : List UInt8) (hasOut : Bool) : SrvStepRes :=
  let failAl (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
    ⟨-al, srvFailEmitPure st0 al hasOut, if hasOut then srvFailEmitBytesPure st0 al false else []⟩
  match cipherIdToCipher? st.cipherId, st.bt.getHash, st.hsSecrets? with
  | some c, some th, some secs =>
    let fkey := hkdfExpandLabel c.hash secs.clientHsSecret labelFinished [] c.hash.digestLen
    if msgBs.drop 4 ≠ tls13FinishedVerifyData c.hash fkey th then failAl 51#32 st
    else
      let btAfter := (st.bt.update msgBs).2
      let thAfterCF := c.hash.hash btAfter.hashedMsgs
      let appRdKeys := deriveTrafficKeys c secs.clientAppSecret0
      let resSec :=
        (Spec.ksDeriveResumption
          { cipher := c, secret := secs.secret, earlyTrafficSecret := [],
            clientHsSecret := secs.clientHsSecret, serverHsSecret := secs.serverHsSecret,
            clientTrafficSecret0 := secs.clientAppSecret0,
            serverTrafficSecret0 := secs.serverAppSecret0,
            exporterSecret := [], resumptionMasterSecret := [],
            readTrafficSecret := [], writeTrafficSecret := [] }
          thAfterCF).resumptionMasterSecret
      ⟨1#32,
        { st with
          hsState := 14#32, wait := 1#32, dead := false, inHandshake := false,
          finishedVerified := true, ecdhePrivate := List.replicate 32 0,
          ecdheShared := List.replicate 32 0, hsSecrets? := none, resumptionSecret? := some resSec,
          bt := btAfter, rdAead? := some (c, appRdKeys, 0#64) }, []⟩
  | _, _, _ => failAl 51#32 st

/-- Exact pure specification of `bssl_tls13_server_fin_step` (RFC 8446 §4.4.4, §5.2, §6, §7.1,
§D.4) — ZERO `else True`, ZERO unconstrained outbound bytes:
covers dead/done guards, null/short reject, compat CCS, `srvOpenRecordPure` AEAD decryption,
encrypted alerts, unexpected inner content types, `hs_buf` reassembly, `Finished` header/length/
trailing-byte checks, constant-time MAC check, transcript update, resumption secret derivation,
application read-key switch, 5-buffer wipe, and exact encrypted fatal alert bytes on every error.
-/
def srvFinStepPure (st : SrvPureState) (inPtr : BitVec 64) (inBs : List UInt8)
    (hasOut : Bool) : SrvStepRes :=
  let failAl (al : BitVec 32) (st0 : SrvPureState) : SrvStepRes :=
    ⟨-al, srvFailEmitPure st0 al hasOut, if hasOut then srvFailEmitBytesPure st0 al false else []⟩
  if st.dead ∨ st.hsState = 255#32 then ⟨-80#32, { st with wait := 0#32 }, []⟩
  else if st.hsState = 14#32 then ⟨1#32, { st with wait := 1#32 }, []⟩
  else if inPtr = 0#64 ∨ !hasOut ∨ inBs.length < 5 then failAl 50#32 st
  else if inBs.getD 0 0 = 20 then
    if inBs.getD 1 0 ≠ 0x03 then failAl 70#32 st
    else if inBs.length = 6 ∧ inBs.getD 3 0 = 0 ∧ inBs.getD 4 0 = 1 ∧ inBs.getD 5 0 = 1 ∧
            st.emptyRecCount.toNat < 32 then
      let c1 := st.emptyRecCount + 1#8
      ⟨2#32, { st with emptyRecCount := c1, consecCcsCount := c1 }, []⟩
    else failAl 10#32 st
  else match srvOpenRecordPure st.rdAead? inBs with
    | .err al => failAl (al.toBitVec.setWidth 32) st
    | .ok ptBs ctype =>
      let stOpen := { st with rdAead? := st.rdAead?.map fun (c, k, s) => (c, k, s + 1#64) }
      if ctype = 21 then
        match srvAlertOutcomePure stOpen.warnAlertCount ptBs with
        | .warningUserCanceled nw => ⟨2#32, { stOpen with warnAlertCount := nw }, []⟩
        | .warningOverflow nw => failAl 10#32 { stOpen with warnAlertCount := nw }
        | .peerFatal pr pad => ⟨-pad, srvFailPure { stOpen with peerAlertReceived := pr } pad, []⟩
        | .closeNotifyReject => ⟨-10#32, srvFailPure stOpen 10#32, []⟩
        | .failEmit al => failAl al stOpen
      else if ctype ≠ 22 then failAl 10#32 stOpen
      else
        let stClr :=
          { stOpen with emptyRecCount := 0#8, warnAlertCount := 0#8, consecCcsCount := 0#8 }
        let checkMsg (stR : SrvPureState) (msgBs : List UInt8) : SrvStepRes :=
          if msgBs.length < 4 then failAl 50#32 stR
          else if msgBs.getD 0 0 ≠ 20 then failAl 10#32 stR
          else
            let flen := (beU24 msgBs 1).toNat
            if 4 + flen < msgBs.length then failAl 10#32 { stR with hsHasUnprocessed := true }
            else if 4 + flen ≠ msgBs.length ∨ flen ≠ stR.hashLen then failAl 50#32 stR
            else srvFinVerifyPure stR msgBs hasOut
        if stClr.hsBufEnabled then
          if ptBs.length > stClr.hsBufCap - stClr.hsBuf.length then failAl 47#32 stClr
          else
            let buf1 := stClr.hsBuf ++ ptBs
            if buf1.length < 4 then
              ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩
            else if buf1.getD 0 0 ≠ 20 then failAl 10#32 { stClr with hsBuf := [] }
            else
              let fml := (beU24 buf1 1).toNat
              if 4 + fml > stClr.hsBufCap then failAl 47#32 { stClr with hsBuf := [] }
              else if 4 + fml > buf1.length then
                ⟨2#32, { stClr with hsBuf := buf1, hsHasUnprocessed := true }, []⟩
              else checkMsg { stClr with hsBuf := [], hsHasUnprocessed := false } buf1
        else checkMsg stClr ptBs

/-- Exact pure specification of `bssl_tls13_server_step` across ALL server states
(`0=READ_CH`, `1=READ_CH_AFTER_HRR`, `4=READ_CLIENT_FINISHED`, `5=DONE`, `dead`, unknown). -/
def srvStepPure (st : SrvPureState) (certDer privSeed : List UInt8) (inPtr : BitVec 64)
    (inBs : List UInt8) (hasOut : Bool) : SrvStepRes :=
  let allowPlain : Bool := decide (st.srvState = 0#32 ∨ st.srvState = 1#32)
  let failEmit (al : BitVec 32) (st0 : SrvPureState) (ap : Bool) : SrvStepRes :=
    ⟨-al, srvFailEmitPure st0 al hasOut, if hasOut then srvFailEmitBytesPure st0 al ap else []⟩
  if st.dead ∨ st.srvState = 255#32 then ⟨-80#32, { st with wait := 0#32 }, []⟩
  else if st.srvState = 5#32 then ⟨1#32, { st with wait := 1#32 }, []⟩
  else if inPtr = 0#64 ∨ inBs.length < 5 ∨
          5 + (decodeU16BE ((inBs.drop 3).take 2)).getD 0 ≠ inBs.length then
    failEmit 50#32 st allowPlain
  else if allowPlain then
    let b0 := inBs.getD 0 0; let b1 := inBs.getD 1 0
    let recBody := (decodeU16BE ((inBs.drop 3).take 2)).getD 0
    if b1 ≠ 0x03 then failEmit 70#32 st true
    else if 16384 < recBody then failEmit 22#32 st true
    else if b0 = 21 then
      match srvAlertOutcomePure st.warnAlertCount (inBs.drop 5) with
      | .warningUserCanceled nw => ⟨2#32, { st with warnAlertCount := nw }, []⟩
      | .warningOverflow nw => failEmit 10#32 { st with warnAlertCount := nw } true
      | .peerFatal pr pad => ⟨-pad, srvFailPure { st with peerAlertReceived := pr } pad, []⟩
      | .closeNotifyReject => ⟨-10#32, srvFailPure st 10#32, []⟩
      | .failEmit al => failEmit al st true
    else if b0 = 20 then
      if st.srvState = 1#32 ∧ recBody = 1 ∧ inBs.getD 5 0 = 1 ∧ st.emptyRecCount.toNat < 32 then
        let c1 := st.emptyRecCount + 1#8
        ⟨2#32, { st with emptyRecCount := c1, consecCcsCount := c1 }, []⟩
      else failEmit 10#32 st true
    else
      let res := srvStepChPure st certDer privSeed inBs hasOut
      if res.rc.toInt < 0 then
        ⟨res.rc, res.st, if hasOut then plainFatalAlertBytes (-res.rc) else []⟩
      else res
  else if st.srvState = 4#32 then
    let res := srvFinStepPure st inPtr inBs hasOut
    let nextSrvSt :=
      if res.rc = 1#32 ∧ res.st.hsState = 14#32 then 5#32
      else if res.rc.toInt < 0 then 255#32 else res.st.srvState
    { res with st := { res.st with srvState := nextSrvSt } }
  else ⟨-80#32, srvFailPure st 80#32, []⟩

/-- Exact multi-record transport loop result for `bssl_tls13_server_feed_bytes`. -/
structure SrvFeedRes where
  rc : BitVec 32
  st : SrvPureState
  rem : List UInt8
  outBs : List UInt8
  deriving DecidableEq

/-- Exact multi-record streaming evaluator matching `bssl_tls13_server_feed_bytes` (`Src:923-951`):
consumes complete TLS records from `stream`, stopping at `BSSL_SRV_DONE (5)`, partial trailing
record, record body `> 16704` (`RECORD_OVERFLOW = 22` appended at `out + total_out` without
clobbering prior records!), or any fatal step error — concatenating exact `outBs` across every
record processed. -/
def srvFeedLoopPure (certDer privSeed : List UInt8) (hasOut : Bool) (outCap : Nat) :
    Nat → SrvPureState → List UInt8 → List UInt8 → SrvFeedRes
  | 0, st, stream, outAcc => ⟨1#32, st, stream, outAcc⟩
  | fuel + 1, st, stream, outAcc =>
    if stream.length < 5 ∨ st.srvState = 5#32 then ⟨1#32, st, stream, outAcc⟩
    else
      let rbody := (decodeU16BE ((stream.drop 3).take 2)).getD 0
      if rbody > bsslMaxEncryptedLen then
        let hasAlertOut := hasOut && decide (outAcc.length + 64 ≤ outCap)
        let alertBs :=
          if hasAlertOut then srvFailEmitBytesPure st 22#32 st.wrAead?.isNone else []
        let outFin :=
          if outAcc.length + alertBs.length ≤ outCap then outAcc ++ alertBs else outAcc
        ⟨-22#32, srvFailEmitPure st 22#32 hasAlertOut, stream, outFin⟩
      else
        let rlen := 5 + rbody
        if rlen > stream.length then ⟨1#32, st, stream, outAcc⟩
        else
          let hasStepOut := hasOut && decide (outAcc.length + 16384 ≤ outCap)
          let stepRes := srvStepPure st certDer privSeed 1#64 (stream.take rlen) hasStepOut
          let outNext :=
            if outAcc.length + stepRes.outBs.length ≤ outCap then outAcc ++ stepRes.outBs
            else outAcc
          if stepRes.rc.toInt < 0 then ⟨stepRes.rc, stepRes.st, stream.drop rlen, outNext⟩
          else srvFeedLoopPure certDer privSeed hasOut outCap fuel stepRes.st
            (stream.drop rlen) outNext

/-- Refinement relation tying concrete C++0 `SSL_HANDSHAKE` memory (`hs`, `hsBufBs`, `trBuf`) to
its pure RFC 8446 protocol state `st : SrvPureState`. -/
def SrvHsMatchesPure (ro : RoState) (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (hsBufBs trBuf : List UInt8) (st : SrvPureState) : Prop :=
  hs.state = st.hsState ∧ hs.wait = st.wait ∧
  decide (hs.dead ≠ 0#8) = st.dead ∧ decide (hs.in_handshake ≠ 0#8) = st.inHandshake ∧
  decide (hs.is_server ≠ 0#8) = st.isServer ∧ decide (hs.hrr_received ≠ 0#8) = st.hrrReceived ∧
  decide (hs.finished_verified ≠ 0#8) = st.finishedVerified ∧
  decide (hs.ccs_sent ≠ 0#8) = st.ccsSent ∧
  hs.cipher_id = st.cipherId ∧ hs.selected_group = st.selectedGroup ∧
  hs.hash_len.toNat = st.hashLen ∧ hs.key_len.toNat = st.keyLen ∧
  hs.legacy_session_id_len = st.legacySidLen ∧
  c0ArrToByteList hs.legacy_session_id = st.legacySid ∧
  c0ArrToByteList hs.server_random = st.serverRandom ∧
  c0ArrToByteList hs.ecdhe_private = st.ecdhePrivate ∧
  c0ArrToByteList hs.ecdhe_public = st.ecdhePublicX ∧
  c0ArrToByteList hs.ecdhe_public_p256 = st.ecdhePublicP ∧
  c0ArrToByteList hs.peer_pubkey = st.peerPubX ∧
  c0ArrToByteList hs.peer_ecdhe_p256 = st.peerPubP ∧
  c0ArrToByteList hs.ecdhe_shared = st.ecdheShared ∧
  (∀ secs, st.hsSecrets? = some secs →
    (c0ArrToByteList hs.secret).take st.hashLen = secs.secret ∧
    (c0ArrToByteList hs.client_handshake_secret).take st.hashLen = secs.clientHsSecret ∧
    (c0ArrToByteList hs.server_handshake_secret).take st.hashLen = secs.serverHsSecret ∧
    (c0ArrToByteList hs.client_traffic_secret_0).take st.hashLen = secs.clientAppSecret0 ∧
    (c0ArrToByteList hs.server_traffic_secret_0).take st.hashLen = secs.serverAppSecret0) ∧
  (∀ resSec, st.resumptionSecret? = some resSec →
    (c0ArrToByteList hs.resumption_master_secret).take st.hashLen = resSec) ∧
  hs.empty_record_count = st.emptyRecCount ∧ hs.warning_alert_count = st.warnAlertCount ∧
  hs.consec_ccs_count = st.consecCcsCount ∧ hs.peer_alert_received = st.peerAlertReceived ∧
  hs.last_alert = st.lastAlert ∧ decide (hs.hs_has_unprocessed ≠ 0#8) = st.hsHasUnprocessed ∧
  decide (hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64) = st.hsBufEnabled ∧
  (st.hsBufEnabled = true →
    hsBufBs.length = hs.hs_buf_cap.toNat ∧ hs.hs_buf_cap.toNat = st.hsBufCap ∧
    hs.hs_buf_len.toNat = st.hsBuf.length ∧ st.hsBuf.length ≤ st.hsBufCap ∧
    hsBufBs.take st.hsBuf.length = st.hsBuf) ∧
  hs.work_cap.toNat = st.workCap ∧ srvWlim hs = st.wlim ∧
  SrvAeadState ro hs.read_aead (st.rdAead?.map fun (c, k, _) => (c, k)) ∧
  (∀ c k s, st.rdAead? = some (c, k, s) → hs.read_aead.seq = s) ∧
  SrvAeadState ro hs.write_aead (st.wrAead?.map fun (c, k, _) => (c, k)) ∧
  (∀ c k s, st.wrAead? = some (c, k, s) → hs.write_aead.seq = s) ∧
  (st.dead = false → SrvTrWf ro hsPtr hs st.bt st.btCid? trBuf) ∧
  (st.dead = true →
    TrBufWf hs.transcript trBuf ∧ hs.transcript.md = 0#64 ∧ hs.transcript.error = 1#32 ∧
    hs.transcript.buffer_len = 0#64 ∧ hs.transcript.hash = hashCtxZero ∧ SrvHsEphemeralWiped hs) ∧
  (st.finishedVerified = true ∧ st.dead = false → SrvHsEphemeralWiped hs)

/-- Refinement relation tying concrete C++0 `SSL_SERVER_CTX` memory to `st : SrvPureState`. -/
def SrvCtxMatchesPure (ro : RoState) (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (hsBufBs trBuf : List UInt8) (st : SrvPureState) : Prop :=
  ctx.srv_state = st.srvState ∧ decide (ctx.send_ccs ≠ 0#32) = st.sendCcs ∧
  SrvHsMatchesPure ro ctxPtr ctx.hs hsBufBs trBuf st

/-- Shared server environment & workspace well-formedness predicate for FSM entrypoints. -/
def SrvCtxEnvOk (ro : RoState) (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (st : SrvPureState)
    (certDer hsBufBs trBuf : List UInt8) (m : Mem 64) : Prop :=
  CtxPtrValid ctxPtr ∧ HsAeadVtablesRo ro m ctx.hs ∧ tlsBothNullReserved ro m ∧
  st.dead = false ∧ SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st ∧
  SrvProtocolMethodRo ro ctx.hs.method ∧ EvpMdRo ro ∧ EvpAeadRo ro ∧ HrrRandomSrvRo ro ∧
  certDer.length = ctx.cred.cert_der_len.toNat ∧ certDer.length + 16640 < 2 ^ 64 ∧
  (2048 ≤ st.workCap →
    ctx.hs.work_buf ≠ 0#64 ∧ 274 ≤ st.wlim ∧ ctx.hs.work_buf.toNat + 274 < 2 ^ 64) ∧
  (st.hsBufEnabled = true → st.hsBufCap + 32 < 2 ^ 64)

/-- Shared plaintext `ClientHello` / HRR transcript & session-ID preconditions. -/
def SrvPlainChPre (st : SrvPureState) (maxChLen certLen : Nat) : Prop :=
  st.finishedVerified = false ∧ (st.hrrReceived = true → st.legacySidLen.toNat ≤ 32) ∧
  (∀ (c : Tls13Cipher), (st.bt.md? = none ∨ st.bt.md? = some c.hash) →
    st.bt.buffer.length + st.bt.hashedMsgs.length + maxChLen + certLen + 512 <
      maxHashMsgBytes c.hash) ∧
  (st.hrrReceived = true → ∀ c, cipherIdToCipher? st.cipherId = some c →
    (st.btCid? = none ∧ st.bt.md? = none) ∨
    (st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
  (st.hrrReceived = false → st.btCid? = none ∧ st.bt.md? = none) ∧
  (st.srvState ≠ 0#32 → st.bt.err = false →
    ∃ c, cipherIdToCipher? st.cipherId = some c ∧
      st.btCid? = some c ∧ st.bt.md? = some c.hash)

/-- Shared `READ_CLIENT_FINISHED` (`srv_state = 4`) transcript & secret preconditions. -/
def SrvReadFinPre (st : SrvPureState) : Prop :=
  ∀ c, cipherIdToCipher? st.cipherId = some c →
    st.hashLen = c.hash.digestLen ∧ st.keyLen = c.keyLen ∧
    st.bt.err = false ∧ st.bt.md? = some c.hash ∧ st.hsSecrets?.isSome ∧
    st.bt.hashedMsgs.length + 128 < maxHashMsgBytes c.hash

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
      bs.length = kl.toNat ∧ kl.toNat + 65540 < 2 ^ 64 ∧
      match chpFindKsPure bs with
      | .err code =>
        let xReg := if outX = 0#64 then emp else region outX 32
        let pReg := if outP = 0#64 then emp else region outP 65
        (xReg ⋆ pReg ⋆ cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R) m ∧
        (kl ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ (f0' f1' : BitVec 8) m',
          (xReg ⋆ pReg ⋆ cell (t := i8) ksFlags f0' ⋆
            cell (t := i8) (ksFlags + 1#64) f1' ⋆ R) m' → Q (code, ()) m'
      | .ok ox op =>
        let xPre := if outX = 0#64 ∨ !ox.isSome then emp else region outX 32
        let pPre := if outP = 0#64 ∨ !op.isSome then emp else region outP 65
        let xPost :=
          if outX = 0#64 then emp
          else match ox with | some x => Eq (x.At outX) | none => emp
        let pPost :=
          if outP = 0#64 then emp
          else match op with | some p2 => Eq (p2.At outP) | none => emp
        let f0' := if ox.isSome then 1#8 else f0
        let f1' := if op.isSome then 1#8 else f1
        (xPre ⋆ pPre ⋆ cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R) m ∧
        (kl ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ m', (xPost ⋆ pPost ⋆ cell (t := i8) ksFlags f0' ⋆
          cell (t := i8) (ksFlags + 1#64) f1' ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical spec for `chp_parse_exts(p, end_pos, out_x25519, out_p256, flags)`:
supports nullable `out_x25519`/`out_p256`, RAM or `.rodata` input, and refines `chpParseExtsPure`.
-/
def chpParseExtsSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (p, endPos, outX, outP, flagsPtr, ()) m Q _ =>
    ∃ (bs : List UInt8) (f0 f1 f2 f3 f4 f5 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = endPos.toNat ∧ endPos.toNat + 65540 < 2 ^ 64 ∧
      let flagsMem := fun (a0 a1 a2 a3 a4 a5 : BitVec 8) =>
        cell (t := i8) flagsPtr a0 ⋆ cell (t := i8) (flagsPtr + 1#64) a1 ⋆
        cell (t := i8) (flagsPtr + 2#64) a2 ⋆ cell (t := i8) (flagsPtr + 3#64) a3 ⋆
        cell (t := i8) (flagsPtr + 4#64) a4 ⋆ cell (t := i8) (flagsPtr + 5#64) a5
      match chpParseExtsPure bs f0 f1 f2 f3 with
      | .err code =>
        let xReg := if outX = 0#64 then emp else region outX 32
        let pReg := if outP = 0#64 then emp else region outP 65
        (xReg ⋆ pReg ⋆ flagsMem f0 f1 f2 f3 f4 f5 ⋆ R) m ∧
        (endPos ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ m', (xReg ⋆ pReg ⋆ region flagsPtr 6 ⋆ R) m' → Q (code, ()) m'
      | .ok g0 g1 g2 g3 ox op =>
        let xPre := if outX = 0#64 ∨ !ox.isSome then emp else region outX 32
        let pPre := if outP = 0#64 ∨ !op.isSome then emp else region outP 65
        let xPost :=
          if outX = 0#64 then emp
          else match ox with | some x => Eq (x.At outX) | none => emp
        let pPost :=
          if outP = 0#64 then emp
          else match op with | some p2 => Eq (p2.At outP) | none => emp
        let g4 := if ox.isSome then 1#8 else f4
        let g5 := if op.isSome then 1#8 else f5
        (xPre ⋆ pPre ⋆ flagsMem f0 f1 f2 f3 f4 f5 ⋆ R) m ∧
        (endPos ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ m', (xPost ⋆ pPost ⋆ flagsMem g0 g1 g2 g3 g4 g5 ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical spec for `chp_parse_ch_core(body_ptr, body_len, out_sid32, out_sid_len, out_x25519,
out_p256_and_flags)`:
- `body_len < 42` returns `-50` immediately with ZERO memory dereference.
- Supports nullable `out_sid32` & `out_x25519`, RAM or `.rodata` `body_ptr`, `region` outputs,
  and exact refinement of `chpParseChCorePure` (preserving `out_x25519` untouched in `R` when no
  X25519 key share is present). -/
def chpParseChCoreSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outXPtr, outP256FlagsPtr, ()) m Q _ =>
    if bodyLen.toNat < 42 then Q (-50#32, ()) m
    else
      ∃ (body : List UInt8) (R : Mem 64 → Prop),
        body.length = bodyLen.toNat ∧
        let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
        match chpParseChCorePure body with
        | .err code =>
          let xReg := if outXPtr = 0#64 then emp else region outXPtr 32
          (sidReg ⋆ region outSidLenPtr 8 ⋆ xReg ⋆ region outP256FlagsPtr 71 ⋆ R) m ∧
          BytesReadableDisj ro R m bodyPtr body ∧
          ∀ m', (sidReg ⋆ region outSidLenPtr 8 ⋆ xReg ⋆
            region outP256FlagsPtr 71 ⋆ R) m' → Q (code, ()) m'
        | .ok cipher sid grpBits ox op =>
          let xPre := if outXPtr = 0#64 ∨ !ox.isSome then emp else region outXPtr 32
          let sidPost :=
            if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)
          let xPost :=
            if outXPtr = 0#64 then emp
            else match ox with | some x => Eq (x.At outXPtr) | none => emp
          let pPost :=
            if outP256FlagsPtr = 0#64 then region outP256FlagsPtr 65
            else match op with
              | some p => Eq (p.At outP256FlagsPtr)
              | none => region outP256FlagsPtr 65
          (sidReg ⋆ region outSidLenPtr 8 ⋆ xPre ⋆ region outP256FlagsPtr 71 ⋆ R) m ∧
          BytesReadableDisj ro R m bodyPtr body ∧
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
        HsPtrValid hsPtr ∧ tlsBothNullReserved ro m ∧ body.length = bodyLen.toNat ∧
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
        bs.length ≤ cap ∧ cap ≤ 2 ^ 64 ∧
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
def fltFailSpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (ctxPtr, alert, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (trBuf : List UInt8) (R : Mem 64 → Prop),
      ctxPtr ≠ 0#64 ∧ TrBufWf ctx.hs.transcript trBuf ∧
      HsAeadVtablesRo ro m ctx.hs ∧
      (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆ R) m ∧
      let trBuf' :=
        if ctx.hs.transcript.buffer ≠ 0#64 ∧ ctx.hs.transcript.buffer_len ≠ 0#64 then
          List.replicate ctx.hs.transcript.buffer_len.toNat 0 ++
            trBuf.drop ctx.hs.transcript.buffer_len.toNat
        else trBuf
      ∀ m', (Eq ((srvCtxFailClosed ctx alert).At ctxPtr) ⋆
        TrBufMem ctx.hs.transcript trBuf' ⋆ R) m' → Q (-alert, ()) m'

/-- Canonical spec for `srv_append_sealed(hs, msg, mlen, out_wire, out_len, out_cap)`
(RFC 8446 §4.4.1 & §5.2):
checks `saved_len + mlen + 32 ≤ out_cap`, updates `&hs->transcript` over RAM-framed `msg`
(`TrFrameBytesReadable`), deterministically seals exact TLS 1.3 handshake record (`ctype = 22`)
via `tlsRecordSealBssl` at `out_wire + saved_len`, and advances `*out_len` & `write_aead.seq`. -/
def srvAppendSealedSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, mlen, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msgBs trBuf : List UInt8) (savedLen : BitVec 64)
      (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ HsAeadVtablesRo ro m hs ∧ msgBs.length = mlen.toNat ∧
      savedLen.toNat ≤ outCap.toNat ∧ savedLen.toNat + mlen.toNat + 32 < 2 ^ 64 ∧
      outLenPtr ≠ 0#64 ∧ outWire + savedLen ≠ 0#64 ∧ (mlen ≠ 0#64 → msgPtr ≠ 0#64) ∧
      SrvTrWf ro hsPtr hs bt cid? trBuf ∧
      bt.err = false ∧ bt.md? = some c.hash ∧
      bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes c.hash ∧
      SrvAeadState ro hs.write_aead (some (c, keys)) ∧
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
        cell64 outLenPtr savedLen ⋆ R) m ∧
      (mlen ≠ 0#64 → TrFrameBytesReadable ro m R msgPtr msgBs) ∧
      m.inter ro.mem = ∅ ∧
      if outCap.toNat < savedLen.toNat + mlen.toNat + 32 then
        Q (-80#32, ()) m
      else
        let bt' := (bt.update msgBs).2
        match tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
            msgBs ssl3RtHandshake 0 with
        | .error al =>
          ∀ (hs' : SSL_HANDSHAKE) (trBuf' : List UInt8) m',
            SrvHsCorePreserved hs' hs → m'.inter ro.mem = ∅ →
            SrvTrWf ro hsPtr hs' bt' cid? trBuf' →
            HsAeadVtablesRo ro m' hs' →
            (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
              region (outWire + savedLen) (outCap.toNat - savedLen.toNat) ⋆
              cell64 outLenPtr savedLen ⋆ R) m' →
            Q (-(al.toBitVec.setWidth 32), ()) m'
        | .ok sealed =>
          let outLen' := savedLen + BitVec.ofNat 64 sealed.length
          ∀ (hs' : SSL_HANDSHAKE) (trBuf' : List UInt8) m',
            SrvHsCorePreserved hs' hs → m'.inter ro.mem = ∅ →
            SrvTrWf ro hsPtr hs' bt' cid? trBuf' →
            hs'.write_aead.seq = hs.write_aead.seq + 1#64 →
            SrvAeadState ro hs'.write_aead (some (c, keys)) →
            HsAeadVtablesRo ro m' hs' →
            (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
              Eq (sealed.At (outWire + savedLen)) ⋆
              region (outWire + outLen') (outCap.toNat - outLen'.toNat) ⋆
              cell64 outLenPtr outLen' ⋆ R) m' → Q (1#32, ()) m'

/-- Shared precondition & spatial layout for server flight emitters (`srv_emit_{ee_cert,cv,fin}`).
-/
def SrvEmitPre (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 : BitVec 64)
    (ctx : SSL_SERVER_CTX) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
    (hsBufBs trBuf : List UInt8) (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  CtxPtrValid ctxPtr ∧ HsAeadVtablesRo ro m ctx.hs ∧ pos0.toNat ≤ outCap.toNat ∧
  outLenPtr ≠ 0#64 ∧ outWire ≠ 0#64 ∧ outWire.toNat + outCap.toNat < 2 ^ 64 ∧
  ctx.hs.work_buf ≠ 0#64 ∧ SrvTrWf ro ctxPtr ctx.hs bt cid? trBuf ∧
  bt.err = false ∧ bt.md? = some c.hash ∧ SrvAeadState ro ctx.hs.write_aead (some (c, keys)) ∧
  (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
    region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr pos0 ⋆ R) m ∧
  m.inter ro.mem = ∅

/-- Shared error postcondition for `srv_emit_{ee_cert,cv,fin}`. -/
def SrvEmitErrPost (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 posErr : BitVec 64)
    (ctx : SSL_SERVER_CTX) (hsBufBs : List UInt8) (R : Mem 64 → Prop) (Q : Post [i32])
    (rc : BitVec 32) : Prop :=
  ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
    SrvHsCorePreserved ctx'.hs ctx.hs → ctx'.cred = ctx.cred → ctx'.in_len = ctx.in_len →
    ctx'.send_ccs = ctx.send_ccs → m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
    TrBufWf ctx'.hs.transcript trBuf' →
    (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      region (outWire + pos0) (outCap.toNat - pos0.toNat) ⋆ cell64 outLenPtr posErr ⋆ R) m' →
    Q (rc, ()) m'

/-- Shared success postcondition for `srv_emit_{ee_cert,cv,fin}` (`seqStep ∈ {1, 2}`). -/
def SrvEmitOkPost (ro : RoState) (ctxPtr outWire outLenPtr outCap pos0 : BitVec 64)
    (ctx : SSL_SERVER_CTX) (bt' : BufferedTranscript) (cid? : Option Tls13Cipher)
    (hsBufBs wireBs : List UInt8) (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seqStep : BitVec 64) (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  let pos' := pos0 + BitVec.ofNat 64 wireBs.length
  ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
    SrvHsCorePreserved ctx'.hs ctx.hs → ctx'.cred = ctx.cred → ctx'.in_len = ctx.in_len →
    ctx'.send_ccs = ctx.send_ccs → m'.inter ro.mem = ∅ →
    SrvTrWf ro ctxPtr ctx'.hs bt' cid? trBuf' →
    ctx'.hs.write_aead.seq = ctx.hs.write_aead.seq + seqStep →
    SrvAeadState ro ctx'.hs.write_aead (some (c, keys)) → HsAeadVtablesRo ro m' ctx'.hs →
    (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
      Eq (wireBs.At (outWire + pos0)) ⋆ region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆
      cell64 outLenPtr pos' ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical deterministic spec for `srv_emit_ee_cert(ctx, out_wire, out_len, out_cap)`
(RFC 8446 §4.3.1 `EncryptedExtensions` + §4.4.2 `Certificate`). -/
def srvEmitEeCertSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (certDer hsBufBs trBuf : List UInt8) (pos0 : BitVec 64)
      (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
      SrvEmitPre ro ctxPtr outWire outLenPtr outCap pos0 ctx bt cid? hsBufBs trBuf c keys R m ∧
      certDer.length = ctx.cred.cert_der_len.toNat ∧ outCap.toNat + certDer.length + 128 < 2 ^ 64 ∧
      6 ≤ srvWlim ctx.hs ∧
      bt.hashedMsgs.length + 6 + (13 + certDer.length) < maxHashMsgBytes c.hash ∧
      BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
      let seq0 := UInt64.ofBitVec ctx.hs.write_aead.seq
      if outCap.toNat < pos0.toNat + 38 then
        SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos0 ctx hsBufBs R Q (-80#32)
      else match tlsRecordSealBssl c keys seq0 srvEeMsgBytes ssl3RtHandshake 0 with
      | .error al =>
        SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos0 ctx hsBufBs R Q
          (-(al.toBitVec.setWidth 32))
      | .ok eeRec =>
        let pos1 := pos0 + BitVec.ofNat 64 eeRec.length
        let bt1 := (bt.update srvEeMsgBytes).2
        let certMsg := srvCertMsgBytes certDer
        if outCap.toNat < pos1.toNat + certMsg.length + 64 ∨ srvWlim ctx.hs < certMsg.length then
          SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos1 ctx hsBufBs R Q (-80#32)
        else match tlsRecordSealBssl c keys (seq0 + 1) certMsg ssl3RtHandshake 0 with
        | .error al =>
          SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos1 ctx hsBufBs R Q
            (-(al.toBitVec.setWidth 32))
        | .ok certRec =>
          SrvEmitOkPost ro ctxPtr outWire outLenPtr outCap pos0 ctx (bt1.update certMsg).2 cid?
            hsBufBs (eeRec ++ certRec) c keys 2#64 R Q

/-- Canonical deterministic spec for `srv_emit_cv(ctx, out_wire, out_len, out_cap)`
(RFC 8446 §4.4.3 `CertificateVerify`, RFC 8032 Ed25519). -/
def srvEmitCvSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (hsBufBs trBuf th : List UInt8) (pos0 : BitVec 64)
      (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
      SrvEmitPre ro ctxPtr outWire outLenPtr outCap pos0 ctx bt cid? hsBufBs trBuf c keys R m ∧
      outCap.toNat + 128 < 2 ^ 64 ∧ 274 ≤ srvWlim ctx.hs ∧ ctx.hs.work_buf.toNat + 274 < 2 ^ 64 ∧
      bt.getHash = some th ∧ bt.hashedMsgs.length + 72 < maxHashMsgBytes c.hash ∧
      let sig64 := srvEd25519Sign (c0ArrToByteList ctx.cred.priv_seed) (certVerifySigInput true th)
      let cvMsg := srvCvMsgBytes sig64
      if outCap.toNat < pos0.toNat + 104 then
        SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos0 ctx hsBufBs R Q (-80#32)
      else match tlsRecordSealBssl c keys (UInt64.ofBitVec ctx.hs.write_aead.seq)
          cvMsg ssl3RtHandshake 0 with
      | .error al =>
        SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos0 ctx hsBufBs R Q
          (-(al.toBitVec.setWidth 32))
      | .ok cvRec =>
        SrvEmitOkPost ro ctxPtr outWire outLenPtr outCap pos0 ctx (bt.update cvMsg).2 cid?
          hsBufBs cvRec c keys 1#64 R Q

/-- Canonical deterministic spec for `srv_emit_fin(ctx, out_wire, out_len, out_cap)`
(RFC 8446 §4.4.4 `Finished`). -/
def srvEmitFinSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, outWire, outLenPtr, outCap, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (hsBufBs trBuf th : List UInt8) (pos0 : BitVec 64)
      (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
      SrvEmitPre ro ctxPtr outWire outLenPtr outCap pos0 ctx bt cid? hsBufBs trBuf c keys R m ∧
      outCap.toNat + 128 < 2 ^ 64 ∧ 52 ≤ srvWlim ctx.hs ∧
      cipherIdToCipher? ctx.hs.cipher_id = some c ∧
      ctx.hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
      bt.getHash = some th ∧ bt.hashedMsgs.length + 52 < maxHashMsgBytes c.hash ∧
      let shs := (c0ArrToByteList ctx.hs.server_handshake_secret).take c.hash.digestLen
      let fkey := hkdfExpandLabel c.hash shs labelFinished [] c.hash.digestLen
      let finMsg := srvFinMsgBytes (tls13FinishedVerifyData c.hash fkey th)
      if outCap.toNat < pos0.toNat + finMsg.length + 32 then
        SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos0 ctx hsBufBs R Q (-80#32)
      else match tlsRecordSealBssl c keys (UInt64.ofBitVec ctx.hs.write_aead.seq)
          finMsg ssl3RtHandshake 0 with
      | .error al =>
        SrvEmitErrPost ro ctxPtr outWire outLenPtr outCap pos0 pos0 ctx hsBufBs R Q
          (-(al.toBitVec.setWidth 32))
      | .ok finRec =>
        SrvEmitOkPost ro ctxPtr outWire outLenPtr outCap pos0 ctx (bt.update finMsg).2 cid?
          hsBufBs finRec c keys 1#64 R Q

/-- Canonical deterministic spec for `srv_install_hs_keys(hs)` (RFC 8446 §7.1):
deterministically succeeds (`1#32`) when `cipherIdToCipher? = some c ∧ bt.getHash = some chShHash ∧
hs.hash_len = c.hash.digestLen`, deriving `ksDeriveHandshake` and installing both handshake AEADs;
otherwise deterministically returns `0#32`. -/
def srvInstallHsKeysSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ HsAeadVtablesRo ro m hs ∧ SrvProtocolMethodRo ro hs.method ∧
      (∀ c, cipherIdToCipher? hs.cipher_id = some c →
        EvpAeadCipherRo ro c ∧ (bt.md? = none ∨ bt.md? = some c.hash)) ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧ m.inter ro.mem = ∅ ∧
      let willOk : Bool :=
        match cipherIdToCipher? hs.cipher_id, bt.getHash with
        | some c, some _ => hs.hash_len == BitVec.ofNat 8 c.hash.digestLen
        | _, _ => false
      if willOk = false then
        ∀ (hs' : SSL_HANDSHAKE) m',
          m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' hs' →
          SrvHsInstallPreserved hs' hs → SrvHsMetaPreserved hs' hs →
          hs'.hs_buf_len = hs.hs_buf_len → hs'.transcript = hs.transcript →
          hs'.cipher_id = hs.cipher_id → hs'.dead = hs.dead →
          hs'.ecdhe_public = hs.ecdhe_public → hs'.ecdhe_public_p256 = hs.ecdhe_public_p256 →
          (∀ c, cipherIdToCipher? hs.cipher_id = some c →
            hs'.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
            hs'.key_len = BitVec.ofNat 8 c.keyLen) →
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
      else
        ∀ (hs' : SSL_HANDSHAKE) m',
          m'.inter ro.mem = ∅ → SrvHsInstallPreserved hs' hs → SrvHsMetaPreserved hs' hs →
          hs'.hs_buf_len = hs.hs_buf_len → hs'.transcript = hs.transcript →
          hs'.cipher_id = hs.cipher_id → hs'.dead = hs.dead →
          hs'.ecdhe_public = hs.ecdhe_public → hs'.ecdhe_public_p256 = hs.ecdhe_public_p256 →
        (∀ c chShHash, cipherIdToCipher? hs.cipher_id = some c → bt.getHash = some chShHash →
          hs'.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧ hs'.key_len = BitVec.ofNat 8 c.keyLen ∧
          let ks1 := ksDeriveHandshake
            (ksAdvance (ksInit c none) (c0ArrToByteList hs.ecdhe_shared)) chShHash
          let wrKeys := deriveTrafficKeys c ks1.serverHsSecret
          let rdKeys := deriveTrafficKeys c ks1.clientHsSecret
          (c0ArrToByteList hs'.secret).take c.hash.digestLen = ks1.secret ∧
          (c0ArrToByteList hs'.client_handshake_secret).take c.hash.digestLen = ks1.clientHsSecret ∧
          (c0ArrToByteList hs'.server_handshake_secret).take c.hash.digestLen = ks1.serverHsSecret ∧
          (c0ArrToByteList hs'.write_traffic_secret).take c.hash.digestLen = ks1.serverHsSecret ∧
          (c0ArrToByteList hs'.read_traffic_secret).take c.hash.digestLen = ks1.clientHsSecret ∧
          SrvAeadState ro hs'.write_aead (some (c, wrKeys)) ∧ hs'.write_aead.seq = 0#64 ∧
          SrvAeadState ro hs'.read_aead (some (c, rdKeys)) ∧ hs'.read_aead.seq = 0#64) →
          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical deterministic spec for `srv_install_app_write(hs)` (RFC 8446 §7.1):
zeroes `expected_verify_data`, advances key schedule with `0^hlen`, derives application secrets
against `bt.getHash = some chSfHash`, and deterministically installs `server_traffic_secret_0`
into `write_aead` returning `1#32`. -/
def srvInstallAppWriteSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (c : Tls13Cipher) (chSfHash : List UInt8) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ HsAeadVtablesRo ro m hs ∧ SrvProtocolMethodRo ro hs.method ∧
      cipherIdToCipher? hs.cipher_id = some c ∧
      hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧ hs.key_len = BitVec.ofNat 8 c.keyLen ∧
      EvpAeadCipherRo ro c ∧ bt.md? = some c.hash ∧ bt.getHash = some chSfHash ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      (Eq (hs.At hsPtr) ⋆ R) m ∧ m.inter ro.mem = ∅ ∧
      let hlen := c.hash.digestLen
      let ksApp := ksDeriveApplication
        (ksAdvance (hsToKsState c hs) (List.replicate hlen 0)) chSfHash
      let appWrKeys := deriveTrafficKeys c ksApp.serverTrafficSecret0
      ∀ (hs' : SSL_HANDSHAKE) m',
        m'.inter ro.mem = ∅ → SrvHsInstallPreserved hs' hs → SrvHsMetaPreserved hs' hs →
        hs'.hs_buf_len = hs.hs_buf_len → hs'.expected_verify_data = c0ArrZero 48 →
        hs'.transcript = hs.transcript → hs'.read_aead = hs.read_aead →
        hs'.cipher_id = hs.cipher_id → hs'.hash_len = hs.hash_len → hs'.key_len = hs.key_len →
        hs'.dead = hs.dead → hs'.ecdhe_public = hs.ecdhe_public →
        hs'.ecdhe_public_p256 = hs.ecdhe_public_p256 →
        hs'.client_handshake_secret = hs.client_handshake_secret →
        hs'.server_handshake_secret = hs.server_handshake_secret →
        (c0ArrToByteList hs'.secret).take hlen = ksApp.secret →
        (c0ArrToByteList hs'.client_traffic_secret_0).take hlen = ksApp.clientTrafficSecret0 →
        (c0ArrToByteList hs'.server_traffic_secret_0).take hlen = ksApp.serverTrafficSecret0 →
        (c0ArrToByteList hs'.exporter_secret).take hlen = ksApp.exporterSecret →
        (c0ArrToByteList hs'.write_traffic_secret).take hlen = ksApp.serverTrafficSecret0 →
        SrvAeadState ro hs'.write_aead (some (c, appWrKeys)) → hs'.write_aead.seq = 0#64 →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical exact spec for `srv_compute_ecdhe(hs)` (RFC 8446 §4.2.8, RFC 7748, FIPS 186-4):
deterministically binds `ecdhe_private`, `ecdhe_public` (X25519), `ecdhe_public_p256` (P-256), and
`ecdhe_shared` to `srvComputeEcdhePure hs`. -/
def srvComputeEcdheSpec : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ R) m ∧
      match srvComputeEcdhePure hs with
      | .ok hs' => ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
      | .err al hs' => ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (-al, ()) m'

/-- Canonical byte-exact spec for `bssl_srv_send_flight(ctx, ch_msg, ch_len, out_wire, out_len,
out_cap)` (Audit `#131`, RFC 8446 §4.1.3–§4.4.4, §7.1, §D.4):
- Rejects null `ctx`/`out_wire`/`out_len` immediately with `-80` and zero memory requirements.
- Otherwise refines `srvFlightPure st certDer privSeed chMsg pos0.toNat outCap.toNat`:
  - on `.ok c flightBs st'`: writes exact `flightBs = SH || CCS? || Seal(EE) || Seal(Cert) ||
    Seal(CV) || Seal(Fin)` (cryptographically bound to X25519/P-256 ECDHE, Ed25519 `srvEd25519Sign`,
    `tls13FinishedVerifyData`, `ksDeriveHandshake`, `ksDeriveApplication`, and exact transcript
    `st'.bt`), advancing `*out_len` to `pos0 + flightBs.length` and matching `st'` via
    `SrvCtxMatchesPure`;
  - on `.err al posErr stF`: fails closed matching `stF` with exact `*out_len = posErr`. -/
def bsslSrvSendFlightSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, chPtr, chLen, outWire, outLenPtr, outCap, ()) m Q _ =>
    if ctxPtr = 0#64 ∨ outWire = 0#64 ∨ outLenPtr = 0#64 then
      Q (-80#32, ()) m
    else
      ∃ (ctx : SSL_SERVER_CTX) (st : SrvPureState)
        (chMsg certDer hsBufBs trBuf : List UInt8) (pos0 : BitVec 64) (R : Mem 64 → Prop),
        CtxPtrValid ctxPtr ∧ HsAeadVtablesRo ro m ctx.hs ∧ st.dead = false ∧
        st.finishedVerified = false ∧ SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st ∧
        SrvProtocolMethodRo ro ctx.hs.method ∧ EvpMdRo ro ∧ EvpAeadRo ro ∧
        chMsg.length = chLen.toNat ∧ certDer.length = ctx.cred.cert_der_len.toNat ∧
        st.legacySidLen.toNat ≤ 32 ∧
        outWire.toNat + outCap.toNat < 2 ^ 64 ∧ outCap.toNat + certDer.length + 256 < 2 ^ 64 ∧
        (2048 ≤ st.workCap →
          ctx.hs.work_buf ≠ 0#64 ∧ 274 ≤ st.wlim ∧ ctx.hs.work_buf.toNat + 274 < 2 ^ 64) ∧
        (∀ h, st.bt.md? = some h →
          st.bt.hashedMsgs.length + chMsg.length + 256 < maxHashMsgBytes h) ∧
        (∀ c, cipherIdToCipher? st.cipherId = some c →
          ((st.btCid? = none ∧ st.bt.md? = none) ∨ (st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
          st.bt.buffer.length + st.bt.hashedMsgs.length + chMsg.length + certDer.length + 512 <
            maxHashMsgBytes c.hash) ∧
        (st.srvState ≠ 0#32 → st.bt.err = false →
          ∃ c, cipherIdToCipher? st.cipherId = some c ∧ st.btCid? = some c ∧
            st.bt.md? = some c.hash) ∧
        (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
          region outWire outCap.toNat ⋆ cell64 outLenPtr pos0 ⋆ R) m ∧
        ((ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx.hs.hs_buf ∧
            chMsg = hsBufBs.take chLen.toNat ∧ chLen.toNat ≤ hsBufBs.length ∧
            hsBufBs.length < 2 ^ 64) ∨
          TrFrameBytesReadable ro m R chPtr chMsg) ∧
        BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧
        m.inter ro.mem = ∅ ∧
        match srvFlightPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chMsg
            pos0.toNat outCap.toNat with
        | .ok _ flightBs st' =>
          let pos' := pos0 + BitVec.ofNat 64 flightBs.length
          ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
            SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
            ctx'.in_len = 0#64 → m'.inter ro.mem = ∅ →
            HsAeadVtablesRo ro m' ctx'.hs →
            SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' st' →
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              region outWire pos0.toNat ⋆ Eq (flightBs.At (outWire + pos0)) ⋆
              region (outWire + pos') (outCap.toNat - pos'.toNat) ⋆
              cell64 outLenPtr pos' ⋆ R) m' → Q (1#32, ()) m'
        | .err al posErr stF =>
          ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
            SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
            ctx'.in_len = 0#64 → m'.inter ro.mem = ∅ →
            SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' stF →
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              region outWire outCap.toNat ⋆ cell64 outLenPtr (BitVec.ofNat 64 posErr) ⋆ R) m' →
            Q (-al, ()) m'

/-! ## 4. Chunk 3: Server FSM, ClientFinished, Feed Bytes, & Init (`13` fns, `#132–#136`) -/

/-- Canonical spec for `fsm_u16(p)`. -/
def fsmU16Spec (ro : RoState) : Spec [i64] [i16] :=
  chpU16Spec ro

/-- Canonical spec for `fsm_u24(p)`: reads 3-byte big-endian `u24` from RAM or `.rodata`. -/
def fsmU24Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 b2 : UInt8), BytesReadable ro m p [b0, b1, b2] ∧ Q (beU24 [b0, b1, b2] 0, ()) m

/-- Canonical spec for `fsm_fail(ctx, alert)`. -/
def fsmFailSpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fltFailSpec ro

/-- Canonical spec for `fsm_fail_emit(ctx, alert, out, out_len, allow_p)`:
emits encrypted or plaintext fatal alert via `bssl_tls13_fail_emit`, fails closed `&ctx->hs`,
sets `ctx->srv_state := 255#32`, and returns `-alert`. -/
def fsmFailEmitSpec (ro : RoState) : Spec [i64, i32, i64, i64, i8] [i32] :=
  fun (ctxPtr, alert, outPtr, outLenPtr, allowP, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (trBuf : List UInt8) (outCap : Nat) (oldOutLen : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      CtxPtrValid ctxPtr ∧ HsAeadVtablesRo ro m ctx.hs ∧
      TrBufWf ctx.hs.transcript trBuf ∧
      SrvAeadState ro ctx.hs.write_aead wrAead? ∧
      (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64) ∧
      (outPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64 ∧ ctx.hs.write_aead.ctx.aead ≠ 0#64 →
        tlsBothNullReserved ro m ∧
        (ctx.hs.is_server = 0#8 ∧ ctx.hs.ccs_sent = 0#8 ∧ ctx.hs.in_handshake ≠ 0#8 →
          outPtr + 6#64 ≠ 0#64)) ∧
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
      ∀ m', m'.inter ro.mem = ∅ →
        (Eq (ctxF.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvFailEmitOutMem ctx.hs alert allowPlain wrAead? outPtr outLenPtr outCap oldOutLen ⋆
          R) m' → Q (-alert, ()) m'

/-- Canonical byte-exact spec for `srv_send_hrr(ctx, ch, ch_total, sid, out, out_len)`
(RFC 8446 §4.1.4 `HelloRetryRequest`, §4.4.1 `message_hash || HRR`, §D.4 CCS):
- Handles nullable `out` (`emit_ok == 0 || *out_len < 5` → `fsm_fail -80`), RAM-framed `ch`
  (`TrFrameBytesReadable`), and second-HRR rejection (`-47`).
- Refines `srvSendHrrPure`: emits exact `hrrRec ++ ccsOpt` using `.rodata` `k_srv_hrr_random` and
  pins exact post-HRR transcript `srvHrrTranscript`. -/
def srvSendHrrSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, chPtr, chTotal, sidPtr, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (st : SrvPureState) (chBs sidBs hsBufBs trBuf : List UInt8)
      (outCap : Nat) (R : Mem 64 → Prop),
      CtxPtrValid ctxPtr ∧ HsAeadVtablesRo ro m ctx.hs ∧ st.dead = false ∧
      SrvCtxMatchesPure ro ctxPtr ctx hsBufBs trBuf st ∧ EvpMdRo ro ∧ HrrRandomSrvRo ro ∧
      chBs.length = chTotal.toNat ∧ sidBs.length = ctx.in_len.toNat ∧ ctx.in_len.toNat ≤ 32 ∧
      outLenPtr ≠ 0#64 ∧
      (outPtr ≠ 0#64 →
        (emitShRecBytes st.selectedGroup st.cipherId true sidBs kHelloRetryRequest
          st.ecdhePublicX st.ecdhePublicP).length + 6 ≤ outCap ∧ outCap ≤ 2 ^ 64) ∧
      (∀ c, cipherIdToCipher? st.cipherId = some c →
        ((st.btCid? = none ∧ st.bt.md? = none) ∨
          (st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
        st.bt.buffer.length + st.bt.hashedMsgs.length + chBs.length + 256 <
          maxHashMsgBytes c.hash) ∧
      (Eq (ctx.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ R) m ∧
      TrFrameBytesReadable ro m R chPtr chBs ∧
      (0 < sidBs.length →
        (sidPtr = ctxPtr + 2280#64 ∧
          sidBs = (c0ArrToByteList ctx.hs.legacy_session_id).take sidBs.length) ∨
        (sidPtr ≠ 0#64 ∧ BytesReadableDisj ro R m sidPtr sidBs)) ∧
      m.inter ro.mem = ∅ ∧
      let res := srvSendHrrPure st chBs sidBs (decide (outPtr ≠ 0#64))
      ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
        SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
        ctx'.in_len = 0#64 → m'.inter ro.mem = ∅ →
        HsAeadVtablesRo ro m' ctx'.hs →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
        (Eq (ctx'.At ctxPtr) ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
          SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m'

/-- Canonical byte-exact spec for `srv_dispatch_ch(ctx, ch, ch_total, out, out_len)`
(RFC 8446 §4.1.2 `ClientHello` → §4.1.4 HRR or §4.1.3–§4.4.4 Server Flight):
thin spatial wrapper over `srvDispatchChPure` pinning exact `chpParseChCorePure` validation,
CH1/CH2 HRR lock, exact HRR / Server Flight wire bytes, and exact post-state `res.st`. -/
def srvDispatchChSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, chPtr, chTotal, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (st : SrvPureState)
      (chBs certDer hsBufBs trBuf : List UInt8) (outCap : Nat) (R : Mem 64 → Prop),
      SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m ∧
      chBs.length = chTotal.toNat ∧ 4 ≤ chBs.length ∧ chBs.length + 16 < 2 ^ 64 ∧
      SrvPlainChPre st chBs.length certDer.length ∧
      outLenPtr ≠ 0#64 ∧
      (outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64) ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ R) m ∧
      ((ctx.hs.hs_buf ≠ 0#64 ∧ ctx.hs.hs_buf_cap ≠ 0#64 ∧ chPtr = ctx.hs.hs_buf ∧
          chBs = hsBufBs.take chTotal.toNat ∧ chTotal.toNat ≤ hsBufBs.length ∧
          hsBufBs.length < 2 ^ 64) ∨
        TrFrameBytesReadable ro m R chPtr chBs) ∧
      BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧ m.inter ro.mem = ∅ ∧
      let res := srvDispatchChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) chBs
        (decide (outPtr ≠ 0#64))
      ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) (outLen' : BitVec 64) m',
        SrvCtxBufPreserved ctx' ctx → ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
        m'.inter ro.mem = ∅ → HsAeadVtablesRo ro m' ctx'.hs →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' res.st →
        (res.rc = 1#32 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (1#32, ()) m') ∧
        (res.rc.toInt < 0 →
          (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')

/-- Canonical byte-exact spec for `srv_step_ch(ctx, in, rec_body, out, out_len)`
(RFC 8446 §4.1.2 & §5.1):
thin spatial wrapper over `srvStepChPure` pinning exact `hs_buf` fragment reassembly, empty-record
cap `32`, `ClientHello` parsing, and exact HRR / Server Flight wire bytes. -/
def srvStepChSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (ctxPtr, inPtr, recBody, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (ctx : SSL_SERVER_CTX) (st : SrvPureState)
      (recBs certDer hsBufBs trBuf : List UInt8) (outCap : Nat) (R : Mem 64 → Prop),
      SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m ∧
      recBs.length = 5 + recBody.toNat ∧ recBody.toNat + 32 < 2 ^ 64 ∧
      SrvPlainChPre st (max recBody.toNat st.hsBufCap) certDer.length ∧
      outLenPtr ≠ 0#64 ∧
      (outPtr ≠ 0#64 → 16384 ≤ outCap ∧ outPtr.toNat + outCap < 2 ^ 64) ∧
      (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
        cell64 outLenPtr 0#64 ⋆ R) m ∧
      TrFrameBytesReadable ro m R inPtr recBs ∧
      BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧ m.inter ro.mem = ∅ ∧
      let res := srvStepChPure st certDer (c0ArrToByteList ctx.cred.priv_seed) recBs
        (decide (outPtr ≠ 0#64))
      ∀ (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' : List UInt8) (outLen' : BitVec 64) m',
        SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ →
        HsAeadVtablesRo ro m' ctx'.hs →
        SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res.st →
        (res.rc = 1#32 ∨ res.rc = 2#32 →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m') ∧
        (res.rc.toInt < 0 →
          (outPtr ≠ 0#64 → outLen'.toNat ≤ outCap) → (outPtr = 0#64 → outLen' = 0#64) →
          (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr outLen' ⋆ R) m' → Q (res.rc, ()) m')

/-- Canonical deterministic spec for `srv_fin_verify_and_switch(hs, msg, pt_len, out, out_len)`
(RFC 8446 §4.4.4 `ClientFinished` & §7.1 key switch):
- Constant-time verifies `ClientFinished` MAC against live `bt.getHash = some th` and
  unconditionally wipes `hs->expected_verify_data` (`48` B).
- On MAC mismatch or invalid cipher: `fail_emit(hs, DECRYPT_ERROR = 51)` (`-51#32`).
- On MAC match: deterministically returns `1#32` (no spurious `-80`), hashing `ClientFinished` into
  `&hs->transcript` BEFORE deriving `resumption_master_secret`, switching `read_aead` to
  `client_traffic_secret_0` (`seq = 0`), wiping all 5 ephemeral buffers, and setting `state := 14`,
  `wait := 1`, `finished_verified := 1`, `in_handshake := 0`. -/
def srvFinVerifyAndSwitchSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, msgPtr, ptLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (msgBs trBuf : List UInt8) (outCap : Nat) (ol0 : BitVec 64)
      (wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ HsAeadVtablesRo ro m hs ∧ hs.dead = 0#8 ∧
      SrvProtocolMethodRo ro hs.method ∧
      msgBs.length = ptLen.toNat ∧
      SrvTrWf ro hsPtr hs bt cid? trBuf ∧
      SrvAeadState ro hs.write_aead wrAead? ∧
      outLenPtr ≠ 0#64 ∧ (outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64) ∧
      (outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 →
        tlsBothNullReserved ro m ∧
        (hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 →
          outPtr + 6#64 ≠ 0#64)) ∧
      (Eq (hs.At hsPtr) ⋆ TrBufMem hs.transcript trBuf ⋆
        (if outPtr = 0#64 then emp
         else if msgPtr = outPtr then
           Eq (msgBs.At outPtr) ⋆ region (outPtr + ptLen) (outCap - ptLen.toNat)
         else region outPtr outCap) ⋆
        cell64 outLenPtr ol0 ⋆ R) m ∧
      (outPtr ≠ 0#64 ∧ msgPtr = outPtr → ptLen.toNat ≤ outCap) ∧
      (outPtr = 0#64 ∨ msgPtr ≠ outPtr → TrFrameBytesReadable ro m R msgPtr msgBs) ∧
      m.inter ro.mem = ∅ ∧
      match cipherIdToCipher? hs.cipher_id with
      | none =>
        let hs0 := hs.set_expected_verify_data (c0ArrZero 48)
        let hsF := hsAfterSrvFailEmit hs0 51#32 outPtr outLenPtr
        ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ → TrBufWf hsF.transcript trBuf' →
          (Eq (hsF.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
            SrvFailEmitOutMem hs0 51#32 false wrAead? outPtr outLenPtr outCap ol0 ⋆ R) m' →
          Q (-51#32, ()) m'
      | some c =>
        ∃ th : List UInt8,
          EvpAeadCipherRo ro c ∧ hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
          hs.key_len = BitVec.ofNat 8 c.keyLen ∧ ptLen.toNat = 4 + c.hash.digestLen ∧
          bt.err = false ∧ bt.md? = some c.hash ∧ bt.getHash = some th ∧
          bt.hashedMsgs.length + msgBs.length < maxHashMsgBytes c.hash ∧
          let chs := (c0ArrToByteList hs.client_handshake_secret).take c.hash.digestLen
          let fkey := hkdfExpandLabel c.hash chs labelFinished [] c.hash.digestLen
          if msgBs.drop 4 ≠ tls13FinishedVerifyData c.hash fkey th then
            let hs0 := hs.set_expected_verify_data (c0ArrZero 48)
            let hsF := hsAfterSrvFailEmit hs0 51#32 outPtr outLenPtr
            ∀ (trBuf' : List UInt8) m', m'.inter ro.mem = ∅ → TrBufWf hsF.transcript trBuf' →
              (Eq (hsF.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
                SrvFailEmitOutMem hs0 51#32 false wrAead? outPtr outLenPtr outCap ol0 ⋆ R) m' →
              Q (-51#32, ()) m'
          else
            let capSec := (c0ArrToByteList hs.client_traffic_secret_0).take c.hash.digestLen
            let appRdKeys := deriveTrafficKeys c capSec
            let btAfter := (bt.update msgBs).2
            let thAfterCF := c.hash.hash btAfter.hashedMsgs
            ∀ (hs' : SSL_HANDSHAKE) (trBuf' : List UInt8) m',
              m'.inter ro.mem = ∅ → SrvHsInstallPreserved hs' hs →
              hs'.hs_buf_len = hs.hs_buf_len → hs'.cipher_id = hs.cipher_id →
              hs'.selected_group = hs.selected_group → hs'.hash_len = hs.hash_len →
              hs'.key_len = hs.key_len → hs'.is_server = hs.is_server →
              hs'.hrr_received = hs.hrr_received → hs'.ccs_sent = hs.ccs_sent →
              hs'.legacy_session_id = hs.legacy_session_id →
              hs'.legacy_session_id_len = hs.legacy_session_id_len →
              hs'.server_random = hs.server_random → hs'.ecdhe_public = hs.ecdhe_public →
              hs'.ecdhe_public_p256 = hs.ecdhe_public_p256 → hs'.peer_pubkey = hs.peer_pubkey →
              hs'.peer_ecdhe_p256 = hs.peer_ecdhe_p256 →
              hs'.empty_record_count = hs.empty_record_count →
              hs'.warning_alert_count = hs.warning_alert_count →
              hs'.consec_ccs_count = hs.consec_ccs_count →
              hs'.peer_alert_received = hs.peer_alert_received →
              hs'.last_alert = hs.last_alert → hs'.hs_has_unprocessed = hs.hs_has_unprocessed →
              hs'.write_aead = hs.write_aead → SrvHsEphemeralWiped hs' →
              hs'.finished_verified = 1#8 → hs'.in_handshake = 0#8 →
              hs'.state = 14#32 → hs'.wait = 1#32 → hs'.dead = 0#8 →
              SrvTrWf ro hsPtr hs' btAfter cid? trBuf' → HsAeadVtablesRo ro m' hs' →
              (c0ArrToByteList hs'.read_traffic_secret).take c.hash.digestLen = capSec →
              (c0ArrToByteList hs'.resumption_master_secret).take c.hash.digestLen =
                (Spec.ksDeriveResumption (hsToKsState c hs) thAfterCF).resumptionMasterSecret →
              SrvAeadState ro hs'.read_aead (some (c, appRdKeys)) → hs'.read_aead.seq = 0#64 →
              (Eq (hs'.At hsPtr) ⋆ TrBufMem hs.transcript trBuf' ⋆
                (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
                cell64 outLenPtr ol0 ⋆ R) m' → Q (1#32, ()) m'

/-- Canonical byte-exact spec for `bssl_tls13_server_fin_step(hs, in, in_len, out, out_len)`
(Audit `#132`, RFC 8446 §4.4.4, §5.2, §6, §7.1, §D.4):
thin spatial wrapper over `srvFinStepPure` — ZERO `else True`, ZERO unconstrained outbound bytes,
full `hs_buf` reassembly, framing, trailing-byte rejection, CT Finished MAC check, app key switch,
5-buffer wipe, and exact encrypted fatal alerts on every error (including `-80`). -/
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
        ∃ (st : SrvPureState) (inBs hsBufBs trBuf : List UInt8) (outCap : Nat) (R : Mem 64 → Prop),
          HsPtrValid hsPtr ∧ HsAeadVtablesRo ro m hs ∧ tlsBothNullReserved ro m ∧ st.dead = false ∧
          SrvHsMatchesPure ro hsPtr hs hsBufBs trBuf st ∧ SrvProtocolMethodRo ro hs.method ∧
          EvpAeadRo ro ∧ (inPtr ≠ 0#64 → inBs.length = inLen.toNat) ∧
          (st.hsBufEnabled = true → st.hsBufCap + 32 < 2 ^ 64) ∧
          outLenPtr ≠ 0#64 ∧ (outPtr ≠ 0#64 → 30 ≤ outCap ∧ outCap ≤ 2 ^ 64) ∧
          (outPtr ≠ 0#64 ∧ hs.write_aead.ctx.aead ≠ 0#64 ∧ hs.is_server = 0#8 ∧
            hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8 → outPtr + 6#64 ≠ 0#64) ∧
          (inPtr ≠ 0#64 → outPtr ≠ 0#64 → 5 ≤ inLen.toNat → inBs.getD 0 0 ≠ 20 →
            (hs.work_buf = 0#64 → min inLen.toNat 16384 ≤ outCap) ∧
            (hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ st.wlim) ∧ SrvReadFinPre st) ∧
          (Eq (hs.At hsPtr) ⋆ SrvWorkMem hs hsBufBs ⋆ TrBufMem hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr ol0 ⋆ R) m ∧
          (inPtr ≠ 0#64 → inLen ≠ 0#64 → TrFrameBytesReadable ro m R inPtr inBs) ∧
          m.inter ro.mem = ∅ ∧
          let res := srvFinStepPure st inPtr inBs (decide (outPtr ≠ 0#64))
          ∀ (hs' : SSL_HANDSHAKE) (hsBufBs' trBuf' : List UInt8) m',
            m'.inter ro.mem = ∅ → SrvHsInstallPreserved hs' hs →
            HsAeadVtablesRo ro m' hs' →
            SrvHsMatchesPure ro hsPtr hs' hsBufBs' trBuf' res.st →
            (Eq (hs'.At hsPtr) ⋆ SrvWorkMem hs hsBufBs' ⋆ TrBufMem hs.transcript trBuf' ⋆
              SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m'

/-- Canonical byte-exact unified spec for `bssl_tls13_server_step(ctx, in, in_len, out, out_len)`
(Audit `#133`, RFC 8446 §4.1.2–§4.4.4, §5.1–§5.3, §6, §7.1, §D.4):
thin spatial wrapper over `srvStepPure` covering ALL server states (`0`, `1`, `4`, `5`, `dead`,
unknown) with ZERO unconstrained outbound wire bytes and ZERO dropped inbound checks. -/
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
        ∃ (st : SrvPureState) (inBs certDer hsBufBs trBuf : List UInt8) (outCap : Nat)
          (R : Mem 64 → Prop),
          SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m ∧
          (inPtr ≠ 0#64 → inBs.length = inLen.toNat ∧ inPtr.toNat + max 6 inLen.toNat < 2 ^ 64) ∧
          (allowPlain = true →
            SrvPlainChPre st (max (min (inLen.toNat - 5) 16384) st.hsBufCap) certDer.length) ∧
          (st.srvState = 4#32 → st.hsState ≠ 14#32 → outPtr ≠ 0#64 → inPtr ≠ 0#64 →
            5 ≤ inLen.toNat → inBs.getD 0 0 ≠ 20 →
            (ctx.hs.work_buf = 0#64 → min inLen.toNat 16384 ≤ outCap) ∧
            (ctx.hs.work_buf ≠ 0#64 → min inLen.toNat 16384 ≤ st.wlim) ∧ SrvReadFinPre st) ∧
          outLenPtr ≠ 0#64 ∧
          (outPtr ≠ 0#64 →
            (if allowPlain = true then 16384 else 30) ≤ outCap ∧
            outPtr.toNat + outCap < 2 ^ 64) ∧
          (Eq (ctx.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
            (if outPtr = 0#64 then emp else region outPtr outCap) ⋆
            cell64 outLenPtr ol0 ⋆ R) m ∧
          (inPtr ≠ 0#64 → inLen ≠ 0#64 → TrFrameBytesReadable ro m R inPtr inBs) ∧
          (allowPlain = true → BytesReadableDisj ro R m ctx.cred.cert_der certDer) ∧
          m.inter ro.mem = ∅ ∧
          let res := srvStepPure st certDer (c0ArrToByteList ctx.cred.priv_seed) inPtr inBs
            (decide (outPtr ≠ 0#64))
          ∀ (ctx' : SSL_SERVER_CTX) (hsBufBs' trBuf' : List UInt8) m',
            SrvCtxBufPreserved ctx' ctx → m'.inter ro.mem = ∅ →
            HsAeadVtablesRo ro m' ctx'.hs →
            SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res.st →
            (Eq (ctx'.At ctxPtr) ⋆ SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
              SrvOutSliceMem outPtr outLenPtr outCap res.outBs ⋆ R) m' → Q (res.rc, ()) m'

/-- Canonical byte-exact multi-record streaming spec for `bssl_tls13_server_feed_bytes(ctx, data,
data_len, out, out_len, out_cap)` (Audit `#134`, RFC 8446 §5.1–§5.3):
thin spatial wrapper over `srvFeedLoopPure` pinning:
- exact unconsumed remainder `res.rem` compacted into `hs->read_buf[0..read_buf_len)` (NO
  existential `∃ consumed`!);
- exact concatenated outbound wire bytes `res.outBs` across all processed records in
  `out[0..*out_len)`;
- exact non-clobbering `RECORD_OVERFLOW (-22)` alert appended at `out + total_out` when `rbody >
  16704` (`Src:926-934`), and exact `16384`-byte `out_cap` headroom guard. -/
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
          ∃ (st : SrvPureState) (rbBs dataBs certDer hsBufBs trBuf : List UInt8)
            (R : Mem 64 → Prop),
            SrvCtxEnvOk ro ctxPtr ctx st certDer hsBufBs trBuf m ∧
            rbBs.length = ctx.hs.read_buf_cap.toNat ∧
            ctx.hs.read_buf_len.toNat ≤ ctx.hs.read_buf_cap.toNat ∧
            ctx.hs.read_buf.toNat + ctx.hs.read_buf_cap.toNat + 6 < 2 ^ 64 ∧
            ctx.hs.read_buf_cap.toNat + 32 < 2 ^ 64 ∧
            (dataPtr ≠ 0#64 → dataBs.length = dataLen.toNat) ∧
            (st.hrrReceived = true → st.legacySidLen.toNat ≤ 32) ∧
            (ctx.hs.work_buf ≠ 0#64 → 16384 ≤ st.wlim) ∧
            (outPtr ≠ 0#64 → 30 ≤ outCap.toNat ∧ outPtr.toNat + outCap.toNat < 2 ^ 64 ∧
              outCap.toNat + 16384 < 2 ^ 64) ∧
            (st.srvState = 0#32 → st.finishedVerified = false ∧ st.hrrReceived = false ∧
              st.btCid? = none ∧ st.bt.md? = none) ∧
            (st.srvState = 1#32 → st.finishedVerified = false ∧ st.hrrReceived = true ∧
              (∀ c, cipherIdToCipher? st.cipherId = some c →
                (st.btCid? = none ∧ st.bt.md? = none) ∨
                (st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
              (st.bt.err = false → ∃ c, cipherIdToCipher? st.cipherId = some c ∧
                st.btCid? = some c ∧ st.bt.md? = some c.hash)) ∧
            (st.srvState = 4#32 → st.hsState ≠ 14#32 → SrvReadFinPre st) ∧
            (∀ (c : Tls13Cipher), (st.bt.md? = none ∨ st.bt.md? = some c.hash) →
              st.bt.buffer.length + st.bt.hashedMsgs.length +
                max 16384 st.hsBufCap + certDer.length + 768 < maxHashMsgBytes c.hash) ∧
            (Eq (ctx.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆
              SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf ⋆
              (if outPtr = 0#64 then emp else region outPtr outCap.toNat) ⋆
              cell64 outLenPtr ol0 ⋆ R) m ∧
            (dataLen ≠ 0#64 → dataPtr ≠ 0#64 → BytesReadableDisj ro R m dataPtr dataBs) ∧
            BytesReadableDisj ro R m ctx.cred.cert_der certDer ∧ m.inter ro.mem = ∅ ∧
            let allowPlain : Bool := st.wrAead?.isNone
            if ctx.hs.read_buf_cap.toNat - ctx.hs.read_buf_len.toNat < dataLen.toNat then
              let outBs := if outPtr ≠ 0#64 then srvFailEmitBytesPure st 22#32 allowPlain else []
              let stF := srvFailEmitPure st 22#32 (decide (outPtr ≠ 0#64))
              ∀ (ctx' : SSL_SERVER_CTX) (trBuf' : List UInt8) m',
                m'.inter ro.mem = ∅ → SrvCtxBufPreserved ctx' ctx →
                ctx'.hs.hs_buf_len = ctx.hs.hs_buf_len →
                SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs trBuf' stF →
                (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs.At ctx.hs.read_buf) ⋆
                  SrvWorkMem ctx.hs hsBufBs ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                  SrvOutSliceMem outPtr outLenPtr outCap.toNat outBs ⋆ R) m' → Q (-22#32, ()) m'
            else
              let appended := if dataLen ≠ 0#64 ∧ dataPtr ≠ 0#64 then dataBs else []
              let stream0 := rbBs.take ctx.hs.read_buf_len.toNat ++ appended
              let res := srvFeedLoopPure certDer (c0ArrToByteList ctx.cred.priv_seed)
                (decide (outPtr ≠ 0#64)) outCap.toNat stream0.length st stream0 []
              ∀ (ctx' : SSL_SERVER_CTX) (rbBs' hsBufBs' trBuf' : List UInt8) m',
                rbBs'.length = ctx.hs.read_buf_cap.toNat →
                ctx'.hs.read_buf = ctx.hs.read_buf → ctx'.hs.read_buf_cap = ctx.hs.read_buf_cap →
                ctx'.hs.read_buf_len = BitVec.ofNat 64 res.rem.length →
                rbBs'.take res.rem.length = res.rem → m'.inter ro.mem = ∅ →
                HsAeadVtablesRo ro m' ctx'.hs →
                SrvCtxMatchesPure ro ctxPtr ctx' hsBufBs' trBuf' res.st →
                (Eq (ctx'.At ctxPtr) ⋆ Eq (rbBs'.At ctx.hs.read_buf) ⋆
                  SrvWorkMem ctx.hs hsBufBs' ⋆ TrBufMem ctx.hs.transcript trBuf' ⋆
                  SrvOutSliceMem outPtr outLenPtr outCap.toNat res.outBs ⋆ R) m' →
                Q (res.rc, ()) m'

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
- On valid certificate DER (`1#32`): `extractEd25519CertFull certDer 2 0 = some ext`, copies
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
        (cred.cert_der ≠ 0#64 →
          x509NullReserved ro m ∧
          certDer.length = cred.cert_der_len.toNat ∧
          cred.cert_der.toNat + certDer.length < 2 ^ 64) ∧
        (region ctxPtr 2880 ⋆ R) m ∧
        BytesReadableDisj ro R m credPtr cred.toBytes ∧
        (cred.cert_der ≠ 0#64 → cred.cert_der_len ≠ 0#64 →
          BytesReadableDisj ro R m cred.cert_der certDer) ∧
        ∀ (rc : BitVec 32) (ctx0 : SSL_SERVER_CTX) m',
          (rc = 0#32 ∨ rc = 1#32) →
          (cred.cert_der = 0#64 ∨ extractEd25519CertFull certDer 2 0 = none → rc = 0#32) →
          (rc = 0#32 →
            let ctxFail := srvInitCtxBase ctx0 trBuf trCap workBuf workCap srvMethodPtr x509Ptr
            (Eq (ctxFail.At ctxPtr) ⋆ R) m' → Q (0#32, ()) m') ∧
          (rc = 1#32 →
            ∀ ext, extractEd25519CertFull certDer 2 0 = some ext →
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
  , ⟨"chp_parse_ch_core", [i64, i64, i64, i64, i64, i64], [i32], chpParseChCoreSpec ro, true⟩
  , ⟨"bssl_parse_tls13_ch_raw",
      [i64, i64, i64, i64, i64, i64], [i32], bsslParseTls13ChRawSpec ro, true⟩
  , ⟨"bssl_parse_tls13_ch_ctx", [i64, i64, i64, i64, i64], [i32], bsslParseTls13ChCtxSpec ro, true⟩
  , ⟨"bssl_emit_tls13_sh_rec",
      [i64, i64, i64, i64, i64, i64], [i32], bsslEmitTls13ShRecSpec ro, true⟩
  -- Chunk 2: `bssl_srv_flight` (11 fns)
  , ⟨"flt_put_u16", [i64, i16], [], fltPutU16Spec, true⟩
  , ⟨"flt_put_u24", [i64, i64], [], fltPutU24Spec, true⟩
  , ⟨"flt_fail", [i64, i32], [i32], fltFailSpec ro, true⟩
  , ⟨"srv_append_sealed", [i64, i64, i64, i64, i64, i64], [i32], srvAppendSealedSpec ro, true⟩
  , ⟨"srv_emit_ee_cert", [i64, i64, i64, i64], [i32], srvEmitEeCertSpec ro, true⟩
  , ⟨"srv_emit_cv", [i64, i64, i64, i64], [i32], srvEmitCvSpec ro, true⟩
  , ⟨"srv_emit_fin", [i64, i64, i64, i64], [i32], srvEmitFinSpec ro, true⟩
  , ⟨"srv_install_hs_keys", [i64], [i32], srvInstallHsKeysSpec ro, true⟩
  , ⟨"srv_install_app_write", [i64], [i32], srvInstallAppWriteSpec ro, true⟩
  , ⟨"srv_compute_ecdhe", [i64], [i32], srvComputeEcdheSpec, true⟩
  , ⟨"bssl_srv_send_flight", [i64, i64, i64, i64, i64, i64], [i32], bsslSrvSendFlightSpec ro, true⟩
  -- Chunk 3: `bssl_srv_fsm` (13 fns)
  , ⟨"fsm_u16", [i64], [i16], fsmU16Spec ro, true⟩
  , ⟨"fsm_u24", [i64], [i32], fsmU24Spec ro, true⟩
  , ⟨"fsm_fail", [i64, i32], [i32], fsmFailSpec ro, true⟩
  , ⟨"fsm_fail_emit", [i64, i32, i64, i64, i8], [i32], fsmFailEmitSpec ro, true⟩
  , ⟨"srv_send_hrr", [i64, i64, i64, i64, i64, i64], [i32], srvSendHrrSpec ro, true⟩
  , ⟨"srv_dispatch_ch", [i64, i64, i64, i64, i64], [i32], srvDispatchChSpec ro, true⟩
  , ⟨"srv_step_ch", [i64, i64, i64, i64, i64], [i32], srvStepChSpec ro, true⟩
  , ⟨"srv_fin_verify_and_switch",
      [i64, i64, i64, i64, i64], [i32], srvFinVerifyAndSwitchSpec ro, true⟩
  , ⟨"bssl_tls13_server_fin_step",
      [i64, i64, i64, i64, i64], [i32], bsslTls13ServerFinStepSpec ro, true⟩
  , ⟨"bssl_tls13_server_step", [i64, i64, i64, i64, i64], [i32], bsslTls13ServerStepSpec ro, true⟩
  , ⟨"bssl_tls13_server_feed_bytes",
      [i64, i64, i64, i64, i64, i64], [i32], bsslTls13ServerFeedBytesSpec ro, true⟩
  , ⟨"bssl_tls13_server_protocol_method", [], [i64], bsslTls13ServerProtocolMethodSpec ro, true⟩
  , ⟨"bssl_tls13_server_init",
      [i64, i64, i64, i64, i64, i64], [i32], bsslTls13ServerInitSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
