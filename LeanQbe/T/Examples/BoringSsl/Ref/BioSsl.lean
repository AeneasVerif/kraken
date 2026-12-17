/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446

/-!
# RFC 8446 & BoringSSL BIO-Driven `SSL_*` Reference Model (`BoringSsl.Ref.BioSsl`)

Strict `[P-Ref]` pure specification (`0` theorems/tactics, `0` `meta import`, ONLY `Ref.Base` and
`Ref.Rfc8446`) modeling the M7-B BIO-driven `SSL_*` API, two-stage RFC 8446 §6.1 `close_notify`
shutdown, arbitrary-chunk `SSL_read`/`SSL_peek`/`SSL_write`, and mandatory CSPRNG safety:

1. **Abstract `BIO` Byte-Stream Model (`BioFlags`, `BioRetryReason`, `BioStream`):**
   Byte-exact `readStep` / `writeStep` transitions capturing partial non-blocking I/O,
   `BIO_FLAGS_SHOULD_RETRY`, and clean EOF (`rx = [] ∧ rxEof = true`).
2. **Upstream `SSL_ERROR_*` & Shutdown State (`SslError`, `ShutdownHalf`, `SslEndpointRole`):**
   Exact numeric codes matching BoringSSL `include/openssl/ssl.h:406-452, 5615-5616` and
   `ssl/internal.h:2801-2805`.
3. **Pure `SSL` Channel State Machine (`SslApiState`):**
   - `virtualRx` (`stagedRx ++ rbio.rx`) & `virtualTx` (`wbio.tx ++ stagedTx`)
   - Non-blocking `flushWriteStep` & `fillReadStep` over `WANT_WRITE` / `WANT_READ` pauses
   - `peekStep` (non-consuming) & `readStep` (exact prefix consumption)
   - `chunkPlaintext` & `writePlan` (RFC 8446 §5.1 `max_send_fragment` chunking & partial-write)
   - Two-stage `close_notify` shutdown (`shutdownStage1`, `shutdownStage2`, `shutdownStep`)
   - Deterministic `getError` (`SSL_get_error`, `ssl/ssl_lib.cc:1208-1289`).
4. **Mandatory Fail-Closed CSPRNG Predicate (`isAllZeroBytes`, `csprngDrawOk`,
   `csprngServerRandomOk`):**
   Retires `BSSL-DEV-011` by rejecting null callbacks, `rc ≠ 1`, all-zero outputs, and accidental
   RFC 8446 §4.1.3 `kHelloRetryRequest` sentinel collisions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.BioSsl

@[expose] public section

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446

/-! ## 1. Upstream BoringSSL `SSL_ERROR_*`, `BIO_FLAGS_*`, & Shutdown Constants -/

/-- Upstream `SSL_ERROR_*` classification (`include/openssl/ssl.h:406-452`). -/
inductive SslError
  | none
  | ssl
  | wantRead
  | wantWrite
  | wantX509Lookup
  | syscall
  | zeroReturn
  | wantConnect
  | wantAccept
  deriving DecidableEq, Repr

/-- Exact C integer value of `SSL_ERROR_*`. -/
def SslError.toInt32 : SslError → Int32
  | .none => 0
  | .ssl => 1
  | .wantRead => 2
  | .wantWrite => 3
  | .wantX509Lookup => 4
  | .syscall => 5
  | .zeroReturn => 6
  | .wantConnect => 7
  | .wantAccept => 8

/-- Exact `BitVec 32` value of `SSL_ERROR_*`. -/
def SslError.toBv32 : SslError → BitVec 32
  | .none => 0#32
  | .ssl => 1#32
  | .wantRead => 2#32
  | .wantWrite => 3#32
  | .wantX509Lookup => 4#32
  | .syscall => 5#32
  | .zeroReturn => 6#32
  | .wantConnect => 7#32
  | .wantAccept => 8#32

/-- Upstream `enum ssl_shutdown_t` (`ssl/internal.h:2801-2805`). -/
inductive ShutdownHalf
  | none
  | closeNotify
  | error
  deriving DecidableEq, Repr

/-- Exact `UInt8` tag of `BSSL_SHUTDOWN_*`. -/
def ShutdownHalf.toUInt8 : ShutdownHalf → UInt8
  | .none => 0
  | .closeNotify => 1
  | .error => 2

/-- Upstream `SSL_set_{connect,accept}_state` role (`BSSL_SSL.mode_set`). -/
inductive SslEndpointRole
  | unset
  | client
  | server
  deriving DecidableEq, Repr

/-- Upstream `BIO_RR_*` special retry reason (`include/openssl/bio.h:185-188`). -/
inductive BioRetryReason
  | none
  | connect
  | accept
  | other (code : UInt32)
  deriving DecidableEq, Repr

/-- Exact `BitVec 32` tag of `BIO_RR_*`. -/
def BioRetryReason.toBv32 : BioRetryReason → BitVec 32
  | .none => 0#32
  | .connect => 2#32
  | .accept => 3#32
  | .other c => c.toBitVec

/-- Upstream `BIO_FLAGS_*` retry bitmask (`include/openssl/bio.h:935-939`). -/
structure BioRetryFlags where
  read : Bool := false
  write : Bool := false
  ioSpecial : Bool := false
  shouldRetry : Bool := false
  deriving DecidableEq, Repr

/-- Pack `BioRetryFlags` into the exact low 4 bits of `BSSL_BIO.flags`. -/
def BioRetryFlags.toBv32 (f : BioRetryFlags) : BitVec 32 :=
  (if f.read then 0x01#32 else 0#32) |||
  (if f.write then 0x02#32 else 0#32) |||
  (if f.ioSpecial then 0x04#32 else 0#32) |||
  (if f.shouldRetry then 0x08#32 else 0#32)

/-- Cleared retry flags (`flags & ~(BIO_FLAGS_RWS | BIO_FLAGS_SHOULD_RETRY)`). -/
def BioRetryFlags.clear : BioRetryFlags := {}

/-- Non-blocking read retry flags (`BIO_FLAGS_READ | BIO_FLAGS_SHOULD_RETRY = 0x09`). -/
def BioRetryFlags.wantRead : BioRetryFlags := { read := true, shouldRetry := true }

/-- Non-blocking write retry flags (`BIO_FLAGS_WRITE | BIO_FLAGS_SHOULD_RETRY = 0x0a`). -/
def BioRetryFlags.wantWrite : BioRetryFlags := { write := true, shouldRetry := true }

/-! ## 2. Abstract `BIO` Byte Stream (`BioStream`) -/

/-- Pure RFC-8446-level state of an underlying bidirectional transport `BIO`. -/
structure BioStream where
  /-- Unread inbound wire bytes waiting to be consumed by `bread`. -/
  rx : List UInt8
  /-- Whether clean transport EOF holds once `rx = []`. -/
  rxEof : Bool := false
  /-- Cumulative outbound wire bytes already accepted by `bwrite`. -/
  tx : List UInt8
  /-- Last retry flags reported by `bread` / `bwrite`. -/
  retryFlags : BioRetryFlags := {}
  /-- Last `BIO_RR_*` special retry reason. -/
  retryReason : BioRetryReason := .none
  deriving DecidableEq, Repr

/-- Single `bread` step outcome on `BioStream`. -/
inductive BioReadOutcome
  | bytes (chunk : List UInt8) (next : BioStream)
  | eof (next : BioStream)
  | wantRead (next : BioStream)
  | hardError (next : BioStream)
  deriving DecidableEq, Repr

/-- Single `bwrite` step outcome on `BioStream`. -/
inductive BioWriteOutcome
  | wrote (count : Nat) (next : BioStream)
  | wantWrite (next : BioStream)
  | hardError (next : BioStream)
  deriving DecidableEq, Repr

/-- Abstract non-blocking `bread(ask)` step where the transport yields at most `grant` bytes
(`grant = 0` models an empty non-blocking socket returning `WANT_READ` or `EOF`). -/
def BioStream.readStep (b : BioStream) (ask grant : Nat) (hardFail : Bool := false) :
    BioReadOutcome :=
  if hardFail then
    .hardError { b with retryFlags := .clear }
  else if b.rx.isEmpty then
    if b.rxEof then
      .eof { b with retryFlags := .clear }
    else
      .wantRead { b with retryFlags := .wantRead }
  else
    let n := min (min ask grant) b.rx.length
    if n == 0 then
      .wantRead { b with retryFlags := .wantRead }
    else
      .bytes (b.rx.take n) { b with rx := b.rx.drop n, retryFlags := .clear }

/-- Abstract non-blocking `bwrite(src)` step where the transport accepts at most `grant` bytes
(`grant = 0` models a full non-blocking socket returning `WANT_WRITE`). -/
def BioStream.writeStep (b : BioStream) (src : List UInt8) (grant : Nat)
    (hardFail : Bool := false) : BioWriteOutcome :=
  if hardFail then
    .hardError { b with retryFlags := .clear }
  else
    let n := min grant src.length
    if n == 0 then
      .wantWrite { b with retryFlags := .wantWrite }
    else
      .wrote n { b with tx := b.tx ++ src.take n, retryFlags := .clear }

/-! ## 3. Abstract `SSL_*` API State Machine (`SslApiState`) -/

/-- Pure RFC-8446-readable state of a `BSSL_SSL` connection over two abstract `BioStream`s. -/
structure SslApiState where
  role : SslEndpointRole := .unset
  inInit : Bool := true
  dead : Bool := false
  /-- Buffered raw inbound TLS record bytes (`hs.read_buf[0..read_buf_len)`). -/
  stagedRx : List UInt8 := []
  /-- Buffered outbound TLS wire bytes awaiting `wbio` flush (`ssl.write_buf[off..len)`). -/
  stagedTx : List UInt8 := []
  /-- Buffered decrypted inbound application data (`ssl.app_buf[off..len)`). -/
  pendingApp : List UInt8 := []
  readShutdown : ShutdownHalf := .none
  writeShutdown : ShutdownHalf := .none
  quietShutdown : Bool := false
  closeNotifyQueued : Bool := false
  /-- Fatal TLS alert code (`0` when healthy). -/
  errCode : UInt32 := 0
  /-- Last I/O retry state (`SSL_ERROR_*`). -/
  rwstate : SslError := .none
  maxSendFrag : Nat := ssl3RtMaxPlainLen
  partialWrite : Bool := false
  hasRandFn : Bool := false
  rbio : BioStream := { rx := [], tx := [] }
  wbio : BioStream := { rx := [], tx := [] }
  deriving DecidableEq, Repr

/-- **Virtual Inbound Wire Stream:** `stagedRx ++ rbio.rx` (conserved across all `WANT_READ`
pauses and arbitrary `bread` chunk sizes). -/
def SslApiState.virtualRx (s : SslApiState) : List UInt8 :=
  s.stagedRx ++ s.rbio.rx

/-- **Virtual Outbound Wire Stream:** `wbio.tx ++ stagedTx` (conserved across all `WANT_WRITE`
pauses and arbitrary partial `bwrite` flushes). -/
def SslApiState.virtualTx (s : SslApiState) : List UInt8 :=
  s.wbio.tx ++ s.stagedTx

/-- Outcome of one non-blocking write-flush step (`ssl_flush_write_buf`). -/
inductive FlushResult
  | flushed (next : SslApiState)
  | wantWrite (next : SslApiState)
  | error (next : SslApiState)
  deriving DecidableEq, Repr

/-- Single `bwrite` progress step on `s.stagedTx` (`ssl/ssl_buffer.cc:tls_write_buffer_flush`). -/
def SslApiState.flushWriteStep (s : SslApiState) (grant : Nat) (hardFail : Bool := false) :
    FlushResult :=
  if s.stagedTx.isEmpty then
    .flushed s
  else
    match s.wbio.writeStep s.stagedTx grant hardFail with
    | .wrote n wb' =>
      let rem := s.stagedTx.drop n
      let s' := { s with stagedTx := rem, wbio := wb' }
      if rem.isEmpty then .flushed s' else .wantWrite { s' with rwstate := .wantWrite }
    | .wantWrite wb' =>
      .wantWrite { s with wbio := wb', rwstate := .wantWrite }
    | .hardError wb' =>
      .error { s with wbio := wb', rwstate := .wantWrite }

/-- Multi-step write flush driven by a schedule of transport write grants (including `0` pauses). -/
def SslApiState.flushWriteSteps (s : SslApiState) : List Nat → SslApiState
  | [] => s
  | g :: gs =>
    match s.flushWriteStep g false with
    | .flushed s' => s'
    | .wantWrite s' => s'.flushWriteSteps gs
    | .error s' => s'

/-- Outcome of one non-blocking read-fill step (`ssl_fill_read_buf`). -/
inductive FillResult
  | ready (next : SslApiState)
  | wantRead (next : SslApiState)
  | eof (next : SslApiState)
  | error (next : SslApiState)
  deriving DecidableEq, Repr

/-- Single `bread` progress step extending `s.stagedRx` toward `target` bytes. -/
def SslApiState.fillReadStep (s : SslApiState) (target grant : Nat) (hardFail : Bool := false) :
    FillResult :=
  if target ≤ s.stagedRx.length then
    .ready s
  else
    let need := target - s.stagedRx.length
    match s.rbio.readStep need grant hardFail with
    | .bytes chunk rb' =>
      let st' := s.stagedRx ++ chunk
      let s' := { s with stagedRx := st', rbio := rb' }
      if target ≤ st'.length then .ready s' else .wantRead { s' with rwstate := .wantRead }
    | .eof rb' =>
      .eof { s with rbio := rb' }
    | .wantRead rb' =>
      .wantRead { s with rbio := rb', rwstate := .wantRead }
    | .hardError rb' =>
      .error { s with rbio := rb', rwstate := .wantRead }

/-- Multi-step read fill driven by a schedule of transport read grants (including `0` pauses). -/
def SslApiState.fillReadSteps (s : SslApiState) (target : Nat) : List Nat → SslApiState
  | [] => s
  | g :: gs =>
    match s.fillReadStep target g false with
    | .ready s' => s'
    | .wantRead s' => s'.fillReadSteps target gs
    | .eof s' => s'
    | .error s' => s'

/-! ## 4. Arbitrary-Chunk `SSL_peek`, `SSL_read`, & `SSL_write` Plaintext Chunking -/

/-- Pure `SSL_peek(ssl, num)` on buffered decrypted plaintext (`ssl/ssl_lib.cc:928-946`):
returns exact prefix `s.pendingApp.take num` WITHOUT consuming `pendingApp`. -/
def SslApiState.peekBuffered (s : SslApiState) (num : Nat) : List UInt8 × SslApiState :=
  (s.pendingApp.take num, { s with rwstate := .none })

/-- Pure `SSL_read(ssl, num)` on buffered decrypted plaintext (`ssl/ssl_lib.cc:912-926`):
returns exact prefix `s.pendingApp.take num` and consumes exactly those bytes from `pendingApp`. -/
def SslApiState.readBuffered (s : SslApiState) (num : Nat) : List UInt8 × SslApiState :=
  let take := min num s.pendingApp.length
  (s.pendingApp.take take, { s with pendingApp := s.pendingApp.drop take, rwstate := .none })

/-- Drain `pendingApp` across an arbitrary sequence of caller `SSL_read` chunk sizes. -/
def SslApiState.readBufferedChunks (s : SslApiState) : List Nat → List UInt8 × SslApiState
  | [] => ([], s)
  | n :: ns =>
    let (c, s1) := s.readBuffered n
    let (cs, s2) := s1.readBufferedChunks ns
    (c ++ cs, s2)

/-- Effective RFC 8446 §5.1 maximum record fragment size (`1 ≤ eff ≤ 16384`). -/
def effectiveMaxFrag (maxFrag : Nat) : Nat :=
  if maxFrag == 0 then ssl3RtMaxPlainLen else min maxFrag ssl3RtMaxPlainLen

/-- Partition application plaintext `bs` into chunks each of length `1..effectiveMaxFrag`. -/
def chunkPlaintextAux : Nat → Nat → List UInt8 → List (List UInt8)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, k, bs =>
    let step := if k == 0 then 1 else k
    bs.take step :: chunkPlaintextAux fuel step (bs.drop step)

/-- RFC 8446 §5.1 application-data record chunker by `maxFrag`. -/
def chunkPlaintext (maxFrag : Nat) (bs : List UInt8) : List (List UInt8) :=
  chunkPlaintextAux bs.length (effectiveMaxFrag maxFrag) bs

/-- Chunks selected by `SSL_write`: all chunks normally, or only the first chunk when
`SSL_MODE_ENABLE_PARTIAL_WRITE` is set (`ssl/s3_pkt.cc:81-160`). -/
def SslApiState.writePlan (s : SslApiState) (pt : List UInt8) : List (List UInt8) :=
  let all := chunkPlaintext s.maxSendFrag pt
  if s.partialWrite then all.take 1 else all

/-! ## 5. Two-Stage RFC 8446 §6.1 `SSL_shutdown` & `SSL_get_error` -/

/-- Outcome of `bssl_ssl_shutdown(ssl)` (`ssl/ssl_lib.cc:1016-1080`). -/
structure ShutdownOutcome where
  ret : Int32
  next : SslApiState
  deriving DecidableEq, Repr

/-- Upstream `SSL_get_shutdown(ssl)` bitmask (`BSSL_SENT_SHUTDOWN=1 | BSSL_RECEIVED_SHUTDOWN=2`). -/
def SslApiState.getShutdownMask (s : SslApiState) : UInt32 :=
  (if s.writeShutdown == .closeNotify then 1 else 0) |||
  (if s.readShutdown == .closeNotify then 2 else 0)

/-- Stage 1 of `SSL_shutdown`: queue `closeNotifyRec` once (guarded by `closeNotifyQueued` for
`WANT_WRITE` idempotence!) and attempt to flush it onto `wbio`. -/
def SslApiState.shutdownStage1 (s : SslApiState) (closeNotifyRec : List UInt8)
    (grant : Nat) (hardFail : Bool := false) : ShutdownOutcome :=
  if s.writeShutdown == .error || s.dead then
    let ec := if s.errCode == 0 then sslAdInternalError.toUInt32 else s.errCode
    ⟨-1, { s with errCode := ec, rwstate := .none }⟩
  else
    let sQueued :=
      if s.closeNotifyQueued then { s with rwstate := .none }
      else { s with stagedTx := s.stagedTx ++ closeNotifyRec, closeNotifyQueued := true,
                    rwstate := .none }
    match sQueued.flushWriteStep grant hardFail with
    | .flushed sFlushed =>
      let sDone := { sFlushed with writeShutdown := .closeNotify }
      let rc : Int32 := if sDone.readShutdown == .closeNotify then 1 else 0
      ⟨rc, sDone⟩
    | .wantWrite sPaused => ⟨-1, sPaused⟩
    | .error sErr => ⟨-1, sErr⟩

/-- Peer signal observed during Stage 2 of `SSL_shutdown` (waiting for peer's `close_notify`). -/
inductive ShutdownPeerEvent
  | receivedCloseNotify
  | wantRead
  | unexpectedAppData
  | prematureEof
  | fatalAlert (ad : UInt8)
  deriving DecidableEq, Repr

/-- Stage 2 of `SSL_shutdown` (`writeShutdown = closeNotify`, waiting for peer `close_notify`). -/
def SslApiState.shutdownStage2 (s : SslApiState) (ev : ShutdownPeerEvent) : ShutdownOutcome :=
  if s.readShutdown == .closeNotify then
    ⟨1, { s with rwstate := .none }⟩
  else if !s.pendingApp.isEmpty then
    ⟨-1, { s with errCode := sslAdUnexpectedMessage.toUInt32, rwstate := .none }⟩
  else
    match ev with
    | .receivedCloseNotify =>
      ⟨1, { s with readShutdown := .closeNotify, rwstate := .zeroReturn }⟩
    | .wantRead =>
      ⟨-1, { s with rwstate := .wantRead, rbio := { s.rbio with retryFlags := .wantRead } }⟩
    | .unexpectedAppData =>
      ⟨-1, { s with errCode := sslAdUnexpectedMessage.toUInt32, rwstate := .none }⟩
    | .prematureEof =>
      ⟨-1, { s with rwstate := .none, rbio := { s.rbio with retryFlags := .clear } }⟩
    | .fatalAlert ad =>
      ⟨-1, { s with errCode := ad.toUInt32, readShutdown := .error, writeShutdown := .error,
                    dead := true, rwstate := .none }⟩

/-- Full two-stage `SSL_shutdown` transition (`ssl/ssl_lib.cc:1016-1080`). -/
def SslApiState.shutdownStep (s : SslApiState) (closeNotifyRec : List UInt8)
    (grant : Nat) (peerEv : ShutdownPeerEvent) (hardFail : Bool := false) : ShutdownOutcome :=
  if s.role == .unset then
    ⟨-1, s⟩
  else if s.inInit then
    ⟨1, { s with rwstate := .none }⟩
  else if s.quietShutdown then
    ⟨1, { s with writeShutdown := .closeNotify, readShutdown := .closeNotify, rwstate := .none }⟩
  else if s.writeShutdown != .closeNotify then
    s.shutdownStage1 closeNotifyRec grant hardFail
  else
    s.shutdownStage2 peerEv

/-- Helper mapping `BIO_RR_*` to `SSL_ERROR_WANT_{CONNECT,ACCEPT}` or `SSL_ERROR_SYSCALL`. -/
def bioRetryReasonToSslError : BioRetryReason → SslError
  | .connect => .wantConnect
  | .accept => .wantAccept
  | _ => .syscall

/-- Pure deterministic `SSL_get_error(ssl, retCode)` (`ssl/ssl_lib.cc:1208-1289`). -/
def SslApiState.getError (s : SslApiState) (retCode : Int32) : SslError :=
  if 0 < retCode then .none
  else if s.errCode != 0 || s.dead then .ssl
  else if retCode == 0 then
    if s.rwstate == .zeroReturn then .zeroReturn else .syscall
  else if s.rwstate == .wantRead then
    if s.rbio.retryFlags.shouldRetry then
      if s.rbio.retryFlags.read then .wantRead
      else if s.rbio.retryFlags.write then .wantWrite
      else if s.rbio.retryFlags.ioSpecial then bioRetryReasonToSslError s.rbio.retryReason
      else .syscall
    else .syscall
  else if s.rwstate == .wantWrite then
    if s.wbio.retryFlags.shouldRetry then
      if s.wbio.retryFlags.write then .wantWrite
      else if s.wbio.retryFlags.read then .wantRead
      else if s.wbio.retryFlags.ioSpecial then bioRetryReasonToSslError s.wbio.retryReason
      else .syscall
    else .syscall
  else .syscall

/-! ## 6. Mandatory Fail-Closed CSPRNG Predicate (Retiring `BSSL-DEV-011`) -/

/-- Branchless all-zero detector matching `ssl_ct_is_all_zero(buf, len)`. -/
def isAllZeroBytes (bs : List UInt8) : Bool :=
  bs.foldl (fun acc b => acc ||| b) 0 == 0

/-- Fail-closed CSPRNG draw predicate matching `ssl_rand_bytes_nonzero`:
rejects missing callback (`hasFn = false`), `len = 0`, callback error (`rc ≠ 1`), wrong output
length, and all-zero output (`isAllZeroBytes out = true`). -/
def csprngDrawOk (hasFn : Bool) (rc : Int32) (reqLen : Nat) (out : List UInt8) : Bool :=
  hasFn && rc == 1 && reqLen != 0 && out.length == reqLen && !isAllZeroBytes out

/-- Fail-closed server-random predicate matching `ssl_rand_server_random`:
requires a valid 32-byte non-zero CSPRNG draw AND strict inequality with RFC 8446 §4.1.3
`kHelloRetryRequest` sentinel. -/
def csprngServerRandomOk (hasFn : Bool) (rc : Int32) (out : List UInt8) : Bool :=
  csprngDrawOk hasFn rc 32 out && out != kHelloRetryRequest

end

end LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
