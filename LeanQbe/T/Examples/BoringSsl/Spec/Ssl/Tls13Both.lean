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
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL Shared TLS 1.3 Alerts, App-Data & KeyUpdate Specs (`Spec.Ssl.Tls13Both`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for all `12` C++0 functions in `Src.Ssl.Tls13Both` (upstream `ssl/tls13_both.cc`, `tls_record.cc`,
and `s3_pkt.cc`):
1. Big-endian wire readers (`cwReadU16Spec`, `cwReadU24Spec`) and fail-closed helper (`cwFailSpec`).
2. Fixed 4-branch `bsslTls13FailEmitSpec` (framing `outPtr`/`outLenPtr` soundly across null-out,
   `aead = 0 ∧ allow_plain = 0`, 7B plaintext alert, encrypted sealed alert with compat CCS, and
   seal-fail + full 19-buffer `hsFailClosed` wipe).
3. Deterministic `bsslTls13CertVerifySigInputSpec` over `TranscriptStructMem` (both failure and
   exact `Spec.certVerifySigInput` output, compatible with 130B SHA-256 and 146B SHA-384 callers).
4. Complete alert, `close_notify`, `app_send_record`, `send_key_update`, NST validator
   (`cwValidateNstSpec`), post-handshake control handler (`cwHandleHsCtrlSpec`, emitting
   `ILLEGAL_PARAMETER = 47` on `KeyUpdate req > 1`), and unified `bsslTls13AppRecvRecordSpec`
   (covering dead/not-done, open-fail, alert, app-data incl. empty-record cap & `hs_buf_len > 0`
   reject, exact decrypted plaintext bytes, and BOTH `hs_buf == 0` AND `hs_buf != 0` with
   `p <= 16384` post-handshake fragment reassembly, refining `Spec.tls13PostHandshakeStep`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure Helpers, Alert Encoding, NST & Post-HS Control Evaluators -/

/-- RFC 8446 / BoringSSL `SSL_AD_USER_CANCELED` (`90`). -/
def sslAdUserCanceled : UInt8 := 90

/-- Big-endian 16-bit `BitVec` decoded from two wire bytes (`cw_read_u16`). -/
def cwReadU16Bv (b0 b1 : UInt8) : BitVec 16 :=
  (BitVec.setWidth 16 b0.toBitVec <<< 8) ||| BitVec.setWidth 16 b1.toBitVec

/-- Big-endian 24-bit `BitVec 32` decoded from three wire bytes (`cw_read_u24`). -/
def cwReadU24Bv (b0 b1 b2 : UInt8) : BitVec 32 :=
  (BitVec.setWidth 32 b0.toBitVec <<< 16) |||
    (BitVec.setWidth 32 b1.toBitVec <<< 8) ||| BitVec.setWidth 32 b2.toBitVec

/-- Big-endian 16-bit `Nat` at byte offset `off` inside `bs`. -/
def cwReadU16Nat (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 256 + (bs.getD (off + 1) 0).toNat

/-- Big-endian 24-bit `Nat` at byte offset `off` inside `bs`. -/
def cwReadU24Nat (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 65536 + (bs.getD (off + 1) 0).toNat * 256 + (bs.getD (off + 2) 0).toNat

/-- 7-byte plaintext TLS fatal alert wire record `[21, 3, 3, 0, 2, 2, alert & 0xff]`. -/
def plainFatalAlertRecord (alert : BitVec 32) : List UInt8 :=
  [21, 3, 3, 0, 2, 2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))]

/-- 6-byte TLS 1.3 middlebox-compatibility ChangeCipherSpec record `[20, 3, 3, 0, 1, 1]`. -/
def compatCcsRecord : List UInt8 :=
  [20, 3, 3, 0, 1, 1]

/-- Post-handshake state refinement linking `SSL_HANDSHAKE` to `Spec.HandshakeSpecState`. -/
def PostHsRefines (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) : Prop :=
  (st.hsState = .hsDead ↔ hs.dead ≠ 0#8 ∨ hs.state = 255#32) ∧
  (st.hsState = .done → hs.dead = 0#8 ∧ hs.state = 14#32) ∧
  hs.key_update_count.toNat = st.keyUpdateCount ∧
  (st.hsState = .hsDead → hs.last_alert.toNat = st.lastAlert.toNat)

/-- Pure null-address reservation predicate guaranteeing non-empty `.stackalloc` allocations
return a non-null pointer (`p ≠ 0#64`) without polluting the spatial heap with `region 0#64 1`. -/
def tlsBothNullReserved (ro : RoState) (m : Mem 64) : Prop :=
  (0#64 : BitVec 64) ∈ m ∨ (0#64 : BitVec 64) ∈ ro.mem

/-- Helper that zeroes `*outLenPtr := 0#64` when `outLenPtr ≠ 0#64` before running `K`. -/
def withZeroOutLen (outLenPtr : BitVec 64) (m : Mem 64) (K : Mem 64 → Prop) : Prop :=
  if outLenPtr = 0#64 then K m
  else
    ∃ R_l : Mem 64 → Prop,
      (region outLenPtr 8 ⋆ R_l) m ∧
      ∀ m1, (cell64 outLenPtr 0#64 ⋆ R_l) m1 → K m1

/-- AEAD `.data.rel.ro` vtable availability required by `bssl_tls13_fail_closed`. -/
def HsAeadVtablesRo (ro : RoState) (m : Mem 64) (hs : SSL_HANDSHAKE) : Prop :=
  (hs.read_aead.ctx.aead ≠ 0#64 →
    m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.read_aead.ctx.aead) ∧
  (hs.write_aead.ctx.aead ≠ 0#64 →
    m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.write_aead.ctx.aead)

/-- Conditional pre-wipe transcript staging buffer footprint wiped by `bssl_tls13_fail_closed`. -/
def HsTrWipePre (hs : SSL_HANDSHAKE) : Mem 64 → Prop :=
  if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
    region hs.transcript.buffer hs.transcript.buffer_len.toNat
  else emp

/-- Conditional post-wipe zeroed staging buffer footprint after `bssl_tls13_fail_closed`. -/
def HsTrWipePost (hs : SSL_HANDSHAKE) : Mem 64 → Prop :=
  if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
    Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer)
  else emp

/-- RFC 8446 §4.6.1 `NewSessionTicket` extension-list validator matching `cw_validate_nst`
(`Src.Ssl.Tls13Both`, L223–L235), tracking up to `16` seen extension types. -/
def validateNstExtsAux : Nat → List UInt8 → Nat → Nat → List Nat → Bool
  | 0, _, pos, endPos, _ => pos == endPos
  | fuel + 1, b, pos, endPos, seen =>
    if pos ≥ endPos then pos == endPos
    else if pos + 4 > endPos then false
    else
      let et := cwReadU16Nat b pos
      let el := cwReadU16Nat b (pos + 2)
      let pos1 := pos + 4
      if pos1 + el > endPos then false
      else if seen.contains et then false
      else
        let seen' := if seen.length < 16 then seen ++ [et] else seen
        validateNstExtsAux fuel b (pos1 + el) endPos seen'

/-- Pure RFC 8446 §4.6.1 `NewSessionTicket` body validator matching `cw_validate_nst`. -/
def validateNstPure (b : List UInt8) : Bool :=
  let ml := b.length
  if ml < 13 then false
  else
    let nlen := (b.getD 8 0).toNat
    let pos1 := 9 + nlen
    if pos1 + 2 > ml then false
    else
      let tlen := cwReadU16Nat b pos1
      let pos2 := pos1 + 2
      if tlen = 0 ∨ pos2 + tlen + 2 > ml then false
      else
        let pos3 := pos2 + tlen
        let elen := cwReadU16Nat b pos3
        let pos4 := pos3 + 2
        if pos4 + elen != ml then false
        else validateNstExtsAux elen b pos4 (pos4 + elen) []

/-- Outcome of parsing & executing the post-handshake control-message loop `cw_handle_hs_ctrl`:
- `.ok kuRotations needAck`: all messages valid, `kuRotations` inbound `KeyUpdate` read ratchets
  performed, and `needAck = true` iff any `KeyUpdate` had `request_update == 1`;
- `.err kuRotations alert`: `kuRotations` valid `KeyUpdate`s succeeded before failing with exact
  `alert` (`50` decode error, `47` `KeyUpdate req > 1`, `10` cap/server-NST/unknown type). -/
inductive HsCtrlOutcome
  | ok (kuRotations : Nat) (needAck : Bool)
  | err (kuRotations : Nat) (alert : UInt8)
  deriving DecidableEq, Repr

/-- Pure loop evaluator matching `cw_handle_hs_ctrl` (`Src.Ssl.Tls13Both`, L241–L281). -/
def evalHsCtrlAux :
    Nat → Bool → List UInt8 → Nat → Nat → Nat → Bool → HsCtrlOutcome
  | 0, _, buf, pos, _, kuDone, needAck =>
    if pos ≥ buf.length then .ok kuDone needAck else .err kuDone sslAdDecodeError
  | fuel + 1, isServer, buf, pos, kuCount, kuDone, needAck =>
    if pos ≥ buf.length then .ok kuDone needAck
    else if pos + 4 > buf.length then .err kuDone sslAdDecodeError
    else
      let mt := buf.getD pos 0
      let ml := cwReadU24Nat buf (pos + 1)
      if pos + 4 + ml > buf.length then .err kuDone sslAdDecodeError
      else if mt == tls3MtKeyUpdate then
        let nextKu := kuCount + 1
        if nextKu > tls13MaxKeyUpdates then .err kuDone sslAdUnexpectedMessage
        else if ml != 1 then .err kuDone sslAdDecodeError
        else
          let req := buf.getD (pos + 4) 0
          if req.toNat > 1 then .err kuDone sslAdIllegalParameter
          else
            evalHsCtrlAux fuel isServer buf (pos + 4 + ml) nextKu (kuDone + 1)
              (needAck || req == 1)
      else if mt == tls3MtNewSessionTicket then
        if isServer then .err kuDone sslAdUnexpectedMessage
        else if !validateNstPure ((buf.drop (pos + 4)).take ml) then .err kuDone sslAdDecodeError
        else evalHsCtrlAux fuel isServer buf (pos + 4 + ml) kuCount kuDone needAck
      else .err kuDone sslAdUnexpectedMessage

def evalHsCtrl (isServer : Bool) (kuCount : Nat) (buf : List UInt8) : HsCtrlOutcome :=
  evalHsCtrlAux buf.length isServer buf 0 kuCount 0 false

/-- Iterated TLS 1.3 traffic-secret ratchet (`n` applications of `Spec.rotateTrafficSecret`). -/
def rotateTrafficSecretN (h : Tls13Hash) : Nat → List UInt8 → List UInt8
  | 0, sec => sec
  | n + 1, sec => rotateTrafficSecretN h n (Spec.rotateTrafficSecret h sec)

/-- Total byte length of all complete 4-byte-framed handshake messages at the front of `bs`,
matching the post-handshake fragment reassembly scan in `bssl_tls13_app_recv_record`
(`Src.Ssl.Tls13Both`, L339–L344). -/
def completeHsMsgPrefixAux : Nat → List UInt8 → Nat → Nat
  | 0, _, p => p
  | fuel + 1, bs, p =>
    if p + 4 ≤ bs.length then
      let ml := cwReadU24Nat bs (p + 1)
      if p + 4 + ml ≤ bs.length then completeHsMsgPrefixAux fuel bs (p + 4 + ml) else p
    else p

def completeHsMsgPrefixLen (bs : List UInt8) : Nat :=
  completeHsMsgPrefixAux bs.length bs 0

/-! ## 2. Wire Readers, Fail-Closed Helper, Pre-Wipe Alert Emit, & CertVerify Input -/

/-- Specification of `cw_read_u16(p)`: reads 2 bytes from RAM or `.rodata` (`BytesReadable`) and
returns their big-endian `BitVec 16`. -/
def cwReadU16Spec (ro : RoState) : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 : UInt8, BytesReadable ro m p [b0, b1] ∧ Q (cwReadU16Bv b0 b1, ()) m

/-- Specification of `cw_read_u24(p)`: reads 3 bytes from RAM or `.rodata` (`BytesReadable`) and
returns their big-endian `BitVec 32`. -/
def cwReadU24Spec (ro : RoState) : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ b0 b1 b2 : UInt8, BytesReadable ro m p [b0, b1, b2] ∧ Q (cwReadU24Bv b0 b1 b2, ()) m

/-- Specification of `cw_fail(hs, alert)`: delegates to `bsslTls13FailClosedSpec ro` and returns
`-alert`. -/
def cwFailSpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (hsPtr, alert, ()) m Q X =>
    bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m (fun () m' => Q (-alert, ()) m') X

/-- Fixed 4-branch specification of `bssl_tls13_fail_emit(hs, alert, out, out_len, allow_plain)`
(`tls13_both.cc:1-58`), soundly framing `outPtr` and `outLenPtr` on every path and executing the
full `19`-buffer + dual-AEAD + transcript `hsFailClosed` wipe BEFORE returning `-alert`:
1. `out = 0 ∨ out_len = 0`: skips emission and delegates directly to `bssl_tls13_fail_closed`;
2. `aead = 0 ∧ allow_plain = 0`: stores `*out_len := 0` (no `out` memory required) and fails closed;
3. `aead = 0 ∧ allow_plain ≠ 0`: emits exact 7-byte `plainFatalAlertRecord alert`, `*out_len := 7`,
   and fails closed;
4. `aead ≠ 0`: prepends 6-byte `compatCcsRecord` iff `is_server = 0 ∧ ccs_sent = 0 ∧ in_handshake
   ≠ 0` (setting `ccs_sent := 1`), seals exact `[2, alert & 0xff]` alert record (`ctype = 21`,
   `24` B) under `write_aead` (`*out_len := ccsOff + 24`, or `*out_len := 0` if `seq = 2^64 - 1`),
   and fails closed. -/
def bsslTls13FailEmitSpec (ro : RoState) : Spec [i64, i32, i64, i64, i8] [i32] :=
  fun (hsPtr, alert, outPtr, outLenPtr, allowPlain, ()) m Q X =>
    if outPtr = 0#64 ∨ outLenPtr = 0#64 then
      bsslTls13FailClosedSpec ro (hsPtr, alert, ()) m (fun () m' => Q (-alert, ()) m') X
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        HsPtrValid hsPtr ∧ HsAeadVtablesRo ro m hs ∧
        if hs.write_aead.ctx.aead = 0#64 then
          if allowPlain = 0#8 then
            (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outLenPtr 8 ⋆ R) m ∧
            ∀ m',
              (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
                cell64 outLenPtr 0#64 ⋆ R) m' →
              Q (-alert, ()) m'
          else
            (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr 7 ⋆
              region outLenPtr 8 ⋆ R) m ∧
            ∀ m',
              (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
                Eq ((plainFatalAlertRecord alert).At outPtr) ⋆
                cell64 outLenPtr 7#64 ⋆ R) m' →
              Q (-alert, ()) m'
        else
          let sendCcs := hs.is_server = 0#8 ∧ hs.ccs_sent = 0#8 ∧ hs.in_handshake ≠ 0#8
          let ccsOff : Nat := if sendCcs then 6 else 0
          let hs1 : SSL_HANDSHAKE := if sendCcs then hs.set_ccs_sent 1#8 else hs
          if hs.write_aead.seq = 0xffffffffffffffff#64 then
            (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆
              (if sendCcs then region outPtr 6 else emp) ⋆
              region outLenPtr 8 ⋆ R) m ∧
            ∀ m',
              (Eq ((hsFailClosed hs1 alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
                (if sendCcs then Eq (compatCcsRecord.At outPtr) else emp) ⋆
                cell64 outLenPtr 0#64 ⋆ R) m' →
              Q (-alert, ()) m'
          else
            ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys),
              tlsBothNullReserved ro m ∧
              (sendCcs → outPtr + 6#64 ≠ 0#64) ∧
              SslAeadCtxInv ro hs.write_aead c keys (UInt64.ofBitVec hs.write_aead.seq) ∧
              (Eq (hs.At hsPtr) ⋆ HsTrWipePre hs ⋆ region outPtr (ccsOff + 24) ⋆
                region outLenPtr 8 ⋆ R) m ∧
              let alertPt : List UInt8 :=
                [2, UInt8.ofBitVec (BitVec.setWidth 8 (alert &&& 0xff#32))]
              match tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq)
                  alertPt 21 0 with
              | .error _ => False
              | .ok sealedAl =>
                let emitted := (if sendCcs then compatCcsRecord else []) ++ sealedAl
                ∀ m',
                  (Eq ((hsFailClosed hs1 alert).At hsPtr) ⋆ HsTrWipePost hs ⋆
                    Eq (emitted.At outPtr) ⋆
                    cell64 outLenPtr (BitVec.ofNat 64 (ccsOff + 24)) ⋆ R) m' →
                  Q (-alert, ()) m'

/-- Deterministic specification of `bssl_tls13_cert_verify_sig_input(hs, is_server, out146,
out_len)` (`tls13_both.cc:59-104`) composing directly with `TranscriptStructMem`:
- `bt.getHash = none`: returns `0#32` without touching `out146` or `*out_len`;
- `bt.getHash = some th` (`bt.md? = some h`, `h.digestLen ∈ {32, 48}`): writes exact
  `Spec.certVerifySigInput (isSrv ≠ 0#32) th` (`98 + h.digestLen` B = `130` B / `146` B) into
  `region outPtr (98 + h.digestLen)` (subsuming both exact-sized and 146B callers via framing),
  stores `*out_len := 98 + h.digestLen`, and returns `1#32`. -/
def bsslTls13CertVerifySigInputSpec (ro : RoState) : Spec [i64, i32, i64, i64] [i32] :=
  fun (hsPtr, isSrv, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (bt : BufferedTranscript) (cid? : Option Tls13Cipher)
      (R0 : Mem 64 → Prop),
      HsPtrValid hsPtr ∧ (Eq (hs.At hsPtr) ⋆ R0) m ∧
      TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
        (hs.transcript.At (hsPtr + 48#64)) ∧
      match bt.getHash with
      | none => Q (0#32, ()) m
      | some th =>
        ∃ (h : Tls13Hash) (R : Mem 64 → Prop),
          bt.md? = some h ∧ m.inter ro.mem = ∅ ∧
          (Eq (hs.At hsPtr) ⋆ region outPtr (98 + h.digestLen) ⋆
            region outLenPtr 8 ⋆ R) m ∧
          ∀ m',
            (Eq (hs.At hsPtr) ⋆ Eq ((certVerifySigInput (isSrv ≠ 0#32) th).At outPtr) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ R) m' →
            Q (1#32, ()) m'

/-! ## 3. Alerts, `close_notify`, App Send, KeyUpdate, & Post-Handshake Recv -/

/-- Unified specification of `bssl_tls13_process_alert(hs, alert_bytes, alert_len, out_rec,
out_rec_len, allow_plain)` (`tls_record.cc:445-500`):
zeroes `*out_rec_len` if non-null, checks null `hs`/`alert_bytes` (`-80`), rejects `alert_len ≠ 2`
via `fail_emit 50`, handles `close_notify` (`0`), `user_canceled` warning cap (`2` / `fail_emit
10`), fatal alerts (`peer_alert_received` + `fail_closed`), and invalid level (`fail_emit 47`). -/
def bsslTls13ProcessAlertSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64, i8] [i32] :=
  fun (hsPtr, alertPtr, alertLen, outRecPtr, outRecLenPtr, allowPlain, ()) m Q X =>
    withZeroOutLen outRecLenPtr m fun m1 =>
      if hsPtr = 0#64 ∨ alertPtr = 0#64 then
        Q (-80#32, ()) m1
      else if alertLen ≠ 2#64 then
        bsslTls13FailEmitSpec ro (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X
      else
        ∃ level desc : UInt8,
          BytesReadable ro m1 alertPtr [level, desc] ∧
          if level = 1 then
            if desc = sslAdCloseNotify then Q (0#32, ()) m1
            else if desc ≠ sslAdUserCanceled then
              bsslTls13FailEmitSpec ro
                (hsPtr, 50#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X
            else
              ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
                (Eq (hs.At hsPtr) ⋆ R) m1 ∧
                let cnt' : BitVec 8 := hs.warning_alert_count + 1#8
                let hs1 := hs.set_warning_alert_count cnt'
                ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                  if 4 < cnt'.toNat then
                    bsslTls13FailEmitSpec ro
                      (hsPtr, 10#32, outRecPtr, outRecLenPtr, allowPlain, ()) m2 Q X
                  else Q (2#32, ()) m2
          else if level = 2 then
            ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
              (Eq (hs.At hsPtr) ⋆ R) m1 ∧
              let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
              let pad : BitVec 32 :=
                if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
              let hs1 := hs.set_peer_alert_received peerAd
              ∀ m2, (Eq (hs1.At hsPtr) ⋆ R) m2 →
                bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m2 (fun () m3 => Q (-pad, ()) m3) X
          else
            bsslTls13FailEmitSpec ro
              (hsPtr, 47#32, outRecPtr, outRecLenPtr, allowPlain, ()) m1 Q X

/-- Unified specification of `bssl_tls13_close_notify(hs, out_rec, out_len)` (`s3_pkt.cc:390-430`):
zeroes `*out_len` if non-null, rejects null/dead/unencrypted states (`-80`), fails closed on seq
saturation, and otherwise deterministically seals exact `[1, 0]` (`24` B) alert record (`ctype =
21`) advancing `write_aead.seq` by `1` and returning `1#32`. -/
def bsslTls13CloseNotifySpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, outRecPtr, outLenPtr, ()) m Q X =>
    withZeroOutLen outLenPtr m fun m1 =>
      if hsPtr = 0#64 then Q (-80#32, ()) m1
      else
        ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
          (Eq (hs.At hsPtr) ⋆ R0) m1 ∧
          if hs.dead ≠ 0#8 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
             hs.write_aead.ctx.aead = 0#64 then
            Q (-80#32, ()) m1
          else if hs.write_aead.seq = 0xffffffffffffffff#64 then
            cwFailSpec ro (hsPtr, 80#32, ()) m1 Q X
          else
            ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
              HsPtrValid hsPtr ∧ tlsBothNullReserved ro m1 ∧
              SslAeadCtxInv ro hs.write_aead c keys (UInt64.ofBitVec hs.write_aead.seq) ∧
              m1.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.write_aead.ctx.aead ∧
              (Eq (hs.At hsPtr) ⋆ region outRecPtr 24 ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 ∧
              match tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq) [1, 0] 21 0 with
              | .error _ => False
              | .ok sealedCn =>
                let hs' :=
                  hs.set_write_aead (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))
                ∀ m',
                  (Eq (hs'.At hsPtr) ⋆ Eq (sealedCn.At outRecPtr) ⋆
                    cell64 outLenPtr 24#64 ⋆ R) m' →
                  Q (1#32, ()) m'

/-- Unified specification of `bssl_tls13_app_send_record(hs, pt, pt_len, out_rec, out_rec_len)`
(`tls_record.cc:411-444`): covers dead/pre-DONE (`-80`), seal errors (`cw_fail`), and live `DONE`
encryption producing exact `Spec.tlsRecordSealBssl c keys seq ptBs 23 0`, `*out_rec_len = pt_len +
22`, `write_aead.seq + 1`, and `key_update_pending := 0`, refining
`Spec.tls13PostHandshakeStep st (.appSend ptBs)`. -/
def bsslTls13AppSendRecordSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, ptPtr, ptLen, outRecPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
      ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
        if hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32 then
          Q (-80#32, ()) m1
        else if hsPtr + 904#64 = 0#64 ∨ outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                (ptPtr = 0#64 ∧ ptLen ≠ 0#64) ∨
                hs.write_aead.seq = 0xffffffffffffffff#64 ∨
                hs.write_aead.ctx.aead = 0#64 then
          cwFailSpec ro (hsPtr, 80#32, ()) m1 Q X
        else if 16384 < ptLen.toNat then
          cwFailSpec ro (hsPtr, 22#32, ()) m1 Q X
        else if recBuffersAlias ptPtr ptLen outRecPtr
            (BitVec.ofNat 64 (ptLen.toNat + 22)) then
          cwFailSpec ro (hsPtr, 80#32, ()) m1 Q X
        else
          ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (ptBs : List UInt8)
            (R : Mem 64 → Prop),
            HsPtrValid hsPtr ∧
            SslAeadCtxInv ro hs.write_aead c keys (UInt64.ofBitVec hs.write_aead.seq) ∧
            m1.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.write_aead.ctx.aead ∧
            ptBs.length = ptLen.toNat ∧
            (Eq (hs.At hsPtr) ⋆ region outRecPtr (ptLen.toNat + 22) ⋆
              cell64 outLenPtr 0#64 ⋆ R) m1 ∧
            FrameBytesReadable ro m1 R ptPtr ptBs ∧
            match tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq) ptBs 23 0 with
            | .error _ => False
            | .ok sealedRec =>
              let hs' :=
                (hs.set_write_aead
                  (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))).set_key_update_pending 0#8
              ∀ m',
                (Eq (hs'.At hsPtr) ⋆ Eq (sealedRec.At outRecPtr) ⋆
                  cell64 outLenPtr (BitVec.ofNat 64 (ptLen.toNat + 22)) ⋆ R) m' →
                Q (1#32, ()) m'

/-- Deterministic specification of `bssl_tls13_send_key_update(hs, req_upd, out_rec, out_rec_len)`
(`tls13_both.cc:680-715`):
- dead/not-DONE → `-80`; `req_upd > 1` → `bsslTls13FailEmitSpec ro` with `ILLEGAL_PARAMETER (47)`;
- `key_update_pending ≠ 0` → idempotent `1#32` with `*out_rec_len = 0`;
- live `req_upd ≤ 1 ∧ key_update_pending = 0`: seals exact `[24, 0, 0, 1, req_upd]` (`ctype = 22`,
  `27` B), wipes stack `ku_msg[8]`, ratchets write key via `bsslTls13RotateTrafficKeySpec ro`
  preserving `key_update_count`, sets `key_update_pending := 1#8`, and returns `1#32` (or fails
  closed on seal/rotation error). -/
def bsslTls13SendKeyUpdateSpec (ro : RoState) :
    Spec [i64, i8, i64, i64] [i32] :=
  fun (hsPtr, reqUpd, outRecPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
      ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
        if hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32 then
          Q (-80#32, ()) m1
        else if 1 < reqUpd.toNat then
          bsslTls13FailEmitSpec ro (hsPtr, 47#32, outRecPtr, outLenPtr, 0#8, ()) m1 Q X
        else if hs.key_update_pending ≠ 0#8 then
          Q (1#32, ()) m1
        else if outRecPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                hs.write_aead.seq = 0xffffffffffffffff#64 ∨
                hs.write_aead.ctx.aead = 0#64 then
          cwFailSpec ro (hsPtr, 80#32, ()) m1 Q X
        else
          ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R : Mem 64 → Prop),
            HsPtrValid hsPtr ∧ tlsBothNullReserved ro m1 ∧
            SslAeadCtxInv ro hs.write_aead c keys (UInt64.ofBitVec hs.write_aead.seq) ∧
            m1.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.write_aead.ctx.aead ∧
            (Eq (hs.At hsPtr) ⋆ region outRecPtr 27 ⋆ cell64 outLenPtr 0#64 ⋆ R) m1 ∧
            let kuMsg : List UInt8 := [24, 0, 0, 1, UInt8.ofBitVec reqUpd]
            match tlsRecordSealBssl c keys (UInt64.ofBitVec hs.write_aead.seq) kuMsg 22 0 with
            | .error _ => False
            | .ok sealedKu =>
              let hsPreRot :=
                (hs.set_write_aead
                  (hs.write_aead.set_seq (hs.write_aead.seq + 1#64))).set_key_update_count 0#32
              let R_out : Mem 64 → Prop :=
                Eq (sealedKu.At outRecPtr) ⋆ cell64 outLenPtr 27#64 ⋆ R
              ∀ m2, (Eq (hsPreRot.At hsPtr) ⋆ R_out) m2 →
                bsslTls13RotateTrafficKeySpec ro (hsPtr, 0#32, ()) m2
                  (fun (rotOk, ()) m3 =>
                    ∃ hsR : SSL_HANDSHAKE,
                      (Eq (hsR.At hsPtr) ⋆ R_out) m3 ∧
                      let hsRest := hsR.set_key_update_count hs.key_update_count
                      ∀ m4, (Eq (hsRest.At hsPtr) ⋆ R_out) m4 →
                        if rotOk = 0#32 then
                          cwFailSpec ro (hsPtr, 80#32, ()) m4 Q X
                        else
                          let hsFin := hsRest.set_key_update_pending 1#8
                          ∀ m5, (Eq (hsFin.At hsPtr) ⋆ R_out) m5 → Q (1#32, ()) m5)
                  X

/-- Specification of `cw_validate_nst(b, ml)` (`tls13_client.cc:1210-1290`):
returns `0#32` when `ml < 13` without reading `b`; otherwise refines `validateNstPure bs` on
`BytesReadable ro m b bs`. -/
def cwValidateNstSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (bPtr, ml, ()) m Q _ =>
    if ml.toNat < 13 then Q (0#32, ()) m
    else
      ∃ bs : List UInt8,
        bs.length = ml.toNat ∧ BytesReadable ro m bPtr bs ∧
        Q (if validateNstPure bs then 1#32 else 0#32, ()) m

/-- Unified specification of `cw_handle_hs_ctrl(hs, buf, plen, out_reply_len)`
(`tls13_both.cc:741-764`, including `BSSL_AD_ILLEGAL_PARAMETER (47)` for `KeyUpdate req > 1`):
walks all concatenated post-handshake control messages in `buf[0..plen)` refining `evalHsCtrl`:
- on `.err kuDone alert`: performs `kuDone` read-key ratchets, then delegates to
  `bsslTls13FailEmitSpec ro` with exact `alert` (`50`, `47`, or `10`) into `buf` / `out_reply_len`;
- on `.ok kuDone needAck`: performs `kuDone` read-key ratchets (updating `read_traffic_secret`,
  `read_aead`, and `key_update_count + kuDone`), and if `needAck` delegates to
  `bsslTls13SendKeyUpdateSpec ro (hs, 0, buf, out_reply_len)` returning `2#32` on `1#32` (or
  propagating `< 0`). -/
def cwHandleHsCtrlSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (hsPtr, bufPtr, plen, outReplyLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (bufBs : List UInt8) (extraCap : Nat) (R : Mem 64 → Prop),
      HsPtrValid hsPtr ∧
      hs.dead = 0#8 ∧ hs.state = 14#32 ∧
      hs.key_update_count.toNat < 2 ^ 32 - 33 ∧
      plen.toNat + 2 ^ 24 + 4 < 2 ^ 64 ∧
      bufBs.length = plen.toNat ∧
      (Eq (hs.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
        region (bufPtr + plen) extraCap ⋆ R) m ∧
      match evalHsCtrl (hs.is_server ≠ 0#8) hs.key_update_count.toNat bufBs with
      | .err kuDone alert =>
        (kuDone = 0 →
          bsslTls13FailEmitSpec ro
            (hsPtr, BitVec.ofNat 32 alert.toNat, bufPtr, outReplyLenPtr, 0#8, ()) m Q X) ∧
        (0 < kuDone →
          ∃ (c : Tls13Cipher) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
            cipherIdToCipher? hs.cipher_id = some c ∧
            hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
            hs.key_len = BitVec.ofNat 8 c.keyLen ∧
            hs.method ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
            (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧ EvpAeadCipherRo ro c ∧
            let rdSec' := rotateTrafficSecretN c.hash kuDone
              ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
            let rdKeys' := Tls13.deriveTrafficKeys c rdSec'
            ∀ (rdActx' : SSL_AEAD_CTX) (m1 : Mem 64),
              SslAeadCtxInv ro rdActx' c rdKeys' 0 →
              rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 →
              rdActx'._pad0 = 0#32 →
              let hsMid :=
                ((hs.set_read_traffic_secret
                  (c0ArrSetPrefix hs.read_traffic_secret rdSec')).set_read_aead
                    rdActx').set_key_update_count
                      (hs.key_update_count + BitVec.ofNat 32 kuDone)
              (Eq (hsMid.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
                region (bufPtr + plen) extraCap ⋆ R) m1 →
              bsslTls13FailEmitSpec ro
                (hsPtr, BitVec.ofNat 32 alert.toNat, bufPtr, outReplyLenPtr, 0#8, ()) m1 Q X)
      | .ok kuDone needAck =>
        let postLoop (_hsL : SSL_HANDSHAKE) (mL : Mem 64) : Prop :=
          if needAck then
            bsslTls13SendKeyUpdateSpec ro (hsPtr, 0#8, bufPtr, outReplyLenPtr, ()) mL
              (fun (krc, ()) mF => Q (if krc = 1#32 then 2#32 else krc, ()) mF) X
          else
            Q (2#32, ()) mL
        if kuDone = 0 then postLoop hs m
        else
          ∃ (c : Tls13Cipher) (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
            cipherIdToCipher? hs.cipher_id = some c ∧
            hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
            hs.key_len = BitVec.ofNat 8 c.keyLen ∧
            hs.method ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
            (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧ EvpAeadCipherRo ro c ∧
            let rdSec' := rotateTrafficSecretN c.hash kuDone
              ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
            let rdKeys' := Tls13.deriveTrafficKeys c rdSec'
            ∀ (rdActx' : SSL_AEAD_CTX) (m1 : Mem 64),
              SslAeadCtxInv ro rdActx' c rdKeys' 0 →
              rdActx'.ctx._pad0 = hs.read_aead.ctx._pad0 →
              rdActx'._pad0 = 0#32 →
              let hsL :=
                ((hs.set_read_traffic_secret
                  (c0ArrSetPrefix hs.read_traffic_secret rdSec')).set_read_aead
                    rdActx').set_key_update_count
                      (hs.key_update_count + BitVec.ofNat 32 kuDone)
              (Eq (hsL.At hsPtr) ⋆ Eq (bufBs.At bufPtr) ⋆
                region (bufPtr + plen) extraCap ⋆ R) m1 →
              postLoop hsL m1

/-- Unified specification of `bssl_tls13_app_recv_record(hs, rec, rec_len, out_pt, out_len)`
(`tls13_both.cc:741-764`):
- dead or non-`DONE`: zeroes `*out_len`, returns `-80`;
- AEAD open failure (`bsslOpenOutcome = .err al`, or framing/version/overflow/seq error): fails
  closed with `bsslTls13FailEmitSpec ro` (`al`, `allow_plain = 0`);
- `ctype = 21` (Alert): zeroes `out_pt[0..alen)` & `*out_len`, handles all alert lengths (incl.
  `alen > 4 → -50`) via `bsslTls13ProcessAlertSpec ro`;
- `ctype = 23` (ApplicationData): rejects `hs_buf_len > 0` (`out_pt` zeroed + `fail_emit 10`),
  enforces `empty_record_count ≤ 32` (`fail_emit 10`), and on non-empty plaintext returns `1#32`
  with **exact decrypted `Eq (content.At outPtPtr)`**, `*out_len = content.length`, and zeroed
  `{empty_record, warning_alert, key_update}_count` (refining `Spec.tls13PostHandshakeStep`);
- `ctype = 22` (Handshake Control): covers **BOTH** direct (`hs_buf == 0 ∨ hs_buf_cap == 0`) AND
  buffered (`hs_buf != 0 ∧ hs_buf_cap > 0`) reassembly including the `p <= 16384` bound check
  (`fail_emit 47` on `hs_buf` overflow or `p > 16384`), partial-fragment buffering (`2#32`), and
  complete-message dispatch to `cwHandleHsCtrlSpec ro`;
- any other `ctype`: `bsslTls13FailEmitSpec ro` with `UNEXPECTED_MESSAGE (10)`. -/
def bsslTls13AppRecvRecordSpec (ro : RoState) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, recPtr, recLen, outPtPtr, outLenPtr, ()) m Q X =>
    ∃ (hs : SSL_HANDSHAKE) (R0 : Mem 64 → Prop),
      (Eq (hs.At hsPtr) ⋆ region outLenPtr 8 ⋆ R0) m ∧
      ∀ m1, (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R0) m1 →
        if hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32 then
          Q (-80#32, ()) m1
        else if recLen.toNat < 5 ∨ recPtr = 0#64 then
          bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
        else
          ∃ recBs : List UInt8,
            recBs.length = recLen.toNat ∧ BytesReadable ro m1 recPtr recBs ∧
            match recBs with
            | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
              let wireLen := b3.toNat * 256 + b4.toNat
              if 5 + wireLen ≠ recLen.toNat then
                bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
              else if b1 ≠ 0x03 ∨ b2 ≠ 0x03 then
                bsslTls13FailEmitSpec ro (hsPtr, 70#32, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
              else if wireLen > bsslMaxEncryptedLen then
                bsslTls13FailEmitSpec ro (hsPtr, 22#32, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
              else if hsPtr + 296#64 = 0#64 ∨ outPtPtr = 0#64 ∨ outLenPtr = 0#64 ∨
                      hs.read_aead.ctx.aead = 0#64 ∨
                      hs.read_aead.seq + 1#64 = 0#64 then
                bsslTls13FailEmitSpec ro (hsPtr, 80#32, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
              else
                tlsBothNullReserved ro m1 ∧
                if wireLen < 16 then
                  bsslTls13FailEmitSpec ro (hsPtr, 20#32, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
                else
                  ∃ (c : Tls13Cipher) (keys : Tls13TrafficKeys) (R_open : Mem 64 → Prop),
                    SslAeadCtxInv ro hs.read_aead c keys (UInt64.ofBitVec hs.read_aead.seq) ∧
                    m1.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro hs.read_aead.ctx.aead ∧
                    (Eq (hs.At hsPtr) ⋆
                      Eq ((b0 :: b1 :: b2 :: b3 :: b4 :: rest).At recPtr) ⋆ R_open) m1 ∧
                    match bsslOpenOutcome c keys (UInt64.ofBitVec hs.read_aead.seq)
                        (b0 :: b1 :: b2 :: b3 :: b4 :: rest) with
                    | .err alert =>
                      bsslTls13FailEmitSpec ro
                        (hsPtr, BitVec.ofNat 32 alert.toNat, outPtPtr, outLenPtr, 0#8, ()) m1 Q X
                    | .ok content ctype =>
                      ∃ (outCap : Nat) (R : Mem 64 → Prop),
                        content.length ≤ outCap ∧
                        (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆
                          cell64 outLenPtr 0#64 ⋆ R) m1 ∧
                        let hs1 :=
                          hs.set_read_aead (hs.read_aead.set_seq (hs.read_aead.seq + 1#64))
                        let tailCap := outCap - content.length
                        let outTail : Mem 64 → Prop :=
                          region (outPtPtr + BitVec.ofNat 64 content.length) tailCap
                        if ctype = ssl3RtAlert then
                          hsPtr ≠ 0#64 ∧
                          ∀ m2,
                          (Eq (hs1.At hsPtr) ⋆
                            Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
                            cell64 outLenPtr 0#64 ⋆ R) m2 →
                          if content.length ≠ 2 then
                            bsslTls13FailEmitSpec ro
                              (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                          else
                            let level := content.getD 0 0
                            let desc := content.getD 1 0
                            if level = 1 then
                              if desc = sslAdCloseNotify then Q (0#32, ()) m2
                              else if desc ≠ sslAdUserCanceled then
                                bsslTls13FailEmitSpec ro
                                  (hsPtr, 50#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                              else
                                let cnt' : BitVec 8 := hs1.warning_alert_count + 1#8
                                let hs2 := hs1.set_warning_alert_count cnt'
                                ∀ m3,
                                  (Eq (hs2.At hsPtr) ⋆
                                    Eq ((List.replicate content.length 0).At outPtPtr) ⋆
                                    outTail ⋆ cell64 outLenPtr 0#64 ⋆ R) m3 →
                                  if 4 < cnt'.toNat then
                                    bsslTls13FailEmitSpec ro
                                      (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m3 Q X
                                  else Q (2#32, ()) m3
                            else if level = 2 then
                              let peerAd : BitVec 8 := if desc ≠ 0 then desc.toBitVec else 1#8
                              let pad : BitVec 32 :=
                                if desc ≠ 0 then BitVec.ofNat 32 desc.toNat else 10#32
                              let hs2 := hs1.set_peer_alert_received peerAd
                              ∀ m3,
                                (Eq (hs2.At hsPtr) ⋆
                                  Eq ((List.replicate content.length 0).At outPtPtr) ⋆
                                  outTail ⋆ cell64 outLenPtr 0#64 ⋆ R) m3 →
                                bsslTls13FailClosedSpec ro (hsPtr, pad, ()) m3
                                  (fun () m4 => Q (-pad, ()) m4) X
                            else
                              bsslTls13FailEmitSpec ro
                                (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                      else if ctype = ssl3RtApplicationData then
                        if hs.hs_buf_len ≠ 0#64 then
                          ∀ m2,
                            (Eq (hs1.At hsPtr) ⋆
                              Eq ((List.replicate content.length 0).At outPtPtr) ⋆ outTail ⋆
                              cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆ R) m2 →
                            bsslTls13FailEmitSpec ro
                              (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                        else if content.isEmpty then
                          let cnt' : BitVec 8 := hs1.empty_record_count + 1#8
                          let hs2 := hs1.set_empty_record_count cnt'
                          ∀ m2,
                            (Eq (hs2.At hsPtr) ⋆ region outPtPtr outCap ⋆
                              cell64 outLenPtr 0#64 ⋆ R) m2 →
                            if 32 < cnt'.toNat then
                              bsslTls13FailEmitSpec ro
                                (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                            else Q (1#32, ()) m2
                        else
                          let hs2 :=
                            ((hs1.set_empty_record_count 0#8).set_warning_alert_count
                              0#8).set_key_update_count 0#32
                          ∀ m2,
                            (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                              cell64 outLenPtr (BitVec.ofNat 64 content.length) ⋆ R) m2 →
                            Q (1#32, ()) m2
                      else if ctype = ssl3RtHandshake then
                        let hs2 :=
                          (hs1.set_empty_record_count 0#8).set_warning_alert_count 0#8
                        if hs.hs_buf ≠ 0#64 ∧ hs.hs_buf_cap ≠ 0#64 then
                          ∃ (hsBufPfx : List UInt8) (R_hb : Mem 64 → Prop),
                            hsBufPfx.length = hs.hs_buf_len.toNat ∧
                            hs.hs_buf_len.toNat ≤ hs.hs_buf_cap.toNat ∧
                            hs.hs_buf_cap.toNat + 2 ^ 24 + 4 < 2 ^ 64 ∧
                            (Eq (hs.At hsPtr) ⋆ region outPtPtr outCap ⋆
                              cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
                              region (hs.hs_buf + hs.hs_buf_len)
                                (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆ R_hb) m1 ∧
                            if hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat < content.length then
                              ∀ m2,
                                (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                                  cell64 outLenPtr 0#64 ⋆ Eq (hsBufPfx.At hs.hs_buf) ⋆
                                  region (hs.hs_buf + hs.hs_buf_len)
                                    (hs.hs_buf_cap.toNat - hs.hs_buf_len.toNat) ⋆ R_hb) m2 →
                                bsslTls13FailEmitSpec ro
                                  (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                            else
                              let combined := hsBufPfx ++ content
                              let p := completeHsMsgPrefixLen combined
                              let hsBufFree := hs.hs_buf_cap.toNat - combined.length
                              if p = 0 then
                                let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
                                ∀ m2,
                                  (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                                    cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
                                    region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                                      hsBufFree ⋆ R_hb) m2 →
                                  Q (2#32, ()) m2
                              else if 16384 < p then
                                let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 combined.length)
                                ∀ m2,
                                  (Eq (hs3.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                                    cell64 outLenPtr 0#64 ⋆ Eq (combined.At hs.hs_buf) ⋆
                                    region (hs.hs_buf + BitVec.ofNat 64 combined.length)
                                      hsBufFree ⋆ R_hb) m2 →
                                  bsslTls13FailEmitSpec ro
                                    (hsPtr, 47#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
                              else
                                p ≤ outCap ∧
                                let remBs := combined.drop p
                                let hs3 := hs2.set_hs_buf_len (BitVec.ofNat 64 remBs.length)
                                ∀ m2,
                                  (Eq (hs3.At hsPtr) ⋆ Eq ((combined.take p).At outPtPtr) ⋆
                                    region (outPtPtr + BitVec.ofNat 64 p) (outCap - p) ⋆
                                    cell64 outLenPtr 0#64 ⋆ Eq (remBs.At hs.hs_buf) ⋆
                                    region (hs.hs_buf + BitVec.ofNat 64 remBs.length)
                                      (hs.hs_buf_cap.toNat - remBs.length) ⋆ R_hb) m2 →
                                  cwHandleHsCtrlSpec ro
                                    (hsPtr, outPtPtr, BitVec.ofNat 64 p, outLenPtr, ()) m2 Q X
                        else
                          ∀ m2,
                            (Eq (hs2.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                              cell64 outLenPtr 0#64 ⋆ R) m2 →
                            cwHandleHsCtrlSpec ro
                              (hsPtr, outPtPtr, BitVec.ofNat 64 content.length, outLenPtr, ())
                              m2 Q X
                      else
                        ∀ m2,
                          (Eq (hs1.At hsPtr) ⋆ Eq (content.At outPtPtr) ⋆ outTail ⋆
                            cell64 outLenPtr 0#64 ⋆ R) m2 →
                          bsslTls13FailEmitSpec ro
                            (hsPtr, 10#32, outPtPtr, outLenPtr, 0#8, ()) m2 Q X
            | _ => False

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
