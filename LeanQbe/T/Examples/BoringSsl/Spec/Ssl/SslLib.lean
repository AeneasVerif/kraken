/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.Rfc8446Record
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-!
# M7-B BIO-Driven `SSL_*` API & CSPRNG Specifications (`Spec.Ssl.SslLib`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof*` imports) for
`Src.Ssl.SslLib` (`49` C++0 functions + `.data.rel.ro` `k_bio_mem_obj_method` + `.rodata`
`k_ssl_hrr_random`):

1. **Abstract `BIO` Byte-Stream & Mandatory CSPRNG Contracts:**
   `BioStream`, `BioBackingPred`, `BioObjMem`, `BioBreadSpec`, `BioBwriteSpec`, `RandFnSpec`
   (closing `SSL_*` session entropy under `BSSL-DEV-011`).
2. **Concrete Per-Function `: Spec` Contracts for All Core `BSSL_BIO` / CSPRNG / `BSSL_SSL`
   Primitives:**
   - `slU16Spec`, `bsslBioInitSpec`, `bioMemObj{Create,Destroy,CallbackCtrl,Ctrl}Spec`,
     `bsslBioSMemBioSpec`
   - `sslCtIsAllZeroSpec`, `sslRandBytesNonzeroSpec`, `sslRandServerRandomSpec`,
     `bsslSslSetRandSpec`
   - `bsslSslInitSpec`, `bsslSslSetBioSpec`, `bsslSslGet{Rbio,Wbio}Spec`, `bsslSslSetModeSpec`,
     `bsslSslSetMaxSendFragmentSpec`, `bsslSslSetQuietShutdownSpec`, `bsslSslSetVerifyModeSpec`,
     `bsslSslSetArenaSpec`, `bsslSslPendingSpec`, `bsslSslInInitSpec`,
     `bsslSslIsInitFinishedSpec`, `bsslSslGetShutdownSpec`, `sslBioRetryReasonToErrorSpec`,
     `bsslSslGetErrorDirectSpec`, `bsslSslConnectSpec`, `bsslSslAcceptSpec`,
     `bsslSslPeekDirectSpec`, `bsslSslReadDirectSpec`.
3. **High-Level BIO-Channel `: Spec` Contracts (`SslChannelView`, `SslBioMem`):**
   `bsslSslDoHandshakeSpec`, `bsslSslWriteSpec`, `bsslSslReadSpec`, `bsslSslShutdownSpec`,
   `bsslSslGetErrorSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

/-! ## 1. Abstract `BIO` Byte Streams & CSPRNG Callback Specifications -/

/-- Abstract logical state of a byte-stream `BIO` (`rbio` or `wbio`) in LP64 memory specs. -/
structure BioWireStream where
  rx : List UInt8
  rxEof : Bool
  tx : List UInt8
  flags : BitVec 32
  retryReason : BitVec 32
  deriving DecidableEq, Repr

/-- Projection from verified `BSSL_BIO_MEM` (`BioMemState`) to `BioWireStream`. -/
def bioMemToWireStream (bio : BSSL_BIO_MEM) (buf : List UInt8) (txPrev : List UInt8)
    (flags retryReason : BitVec 32) : BioWireStream :=
  { rx := (buf.drop bio.rd.toNat).take (bio.wr.toNat - bio.rd.toNat)
    rxEof := bio.eof != 0#32
    tx := txPrev
    flags := flags
    retryReason := retryReason }

/-- Parameterized backing-memory invariant for a `BSSL_BIO` object (`56` B). -/
abbrev BioBackingPred := BitVec 64 → BioWireStream → Mem 64 → Prop

/-- Spatial predicate for a live `BSSL_BIO` object at `bioPtr` with `.data.rel.ro` `BIO_METHOD`
vtable at `methPtr` and logical stream state `s`. -/
def BioObjMem (ro : RoState) (BioInv : BioBackingPred)
    (bioPtr methPtr : BitVec 64) (s : BioWireStream) : Mem 64 → Prop :=
  fun m =>
    ∃ (bio : BSSL_BIO) (bm : BIO_METHOD) (R_ro : Mem 64 → Prop),
      bio.method = methPtr ∧ bio.flags = s.flags ∧ bio.retry_reason = s.retryReason ∧
      m.inter ro.mem = ∅ ∧ (Eq (bm.At methPtr) ⋆ R_ro) ro.mem ∧
      (Eq (bio.At bioPtr) ⋆ BioInv bio.ptr s) m

/-- Byte-exact indirect spec for `BIO_METHOD.bread(bio, dst, ask)` (`[i64, i64, i32] → [i32]`). -/
def BioBreadSpec (ro : RoState) (BioInv : BioBackingPred) : Spec [i64, i64, i32] [i32] :=
  fun (bioPtr, dstPtr, ask, ()) m Q _ =>
    ∃ (methPtr : BitVec 64) (s : BioWireStream) (R : Mem 64 → Prop),
      (0#32 : BitVec 32).slt ask ∧
      (BioObjMem ro BioInv bioPtr methPtr s ⋆ region dstPtr ask.toNat ⋆ R) m ∧
      (∀ (n : Nat) (m' : Mem 64),
        0 < n → n ≤ min ask.toNat s.rx.length →
        let s' := { s with rx := s.rx.drop n, flags := s.flags &&& ~~~0x0f#32 }
        (BioObjMem ro BioInv bioPtr methPtr s' ⋆
          Eq ((s.rx.take n).At dstPtr) ⋆
          region (dstPtr + BitVec.ofNat 64 n) (ask.toNat - n) ⋆ R) m' →
        Q (BitVec.ofNat 32 n, ()) m') ∧
      (s.rx = [] → s.rxEof = true →
        ∀ m',
          let s' := { s with flags := s.flags &&& ~~~0x0f#32 }
          (BioObjMem ro BioInv bioPtr methPtr s' ⋆ region dstPtr ask.toNat ⋆ R) m' →
          Q (0#32, ()) m') ∧
      (s.rx = [] → s.rxEof = false →
        ∀ (retry : Bool) (m' : Mem 64),
          let fl' := if retry then (s.flags &&& ~~~0x0f#32) ||| 0x09#32
                     else (s.flags &&& ~~~0x0f#32)
          let s' := { s with flags := fl' }
          (BioObjMem ro BioInv bioPtr methPtr s' ⋆ region dstPtr ask.toNat ⋆ R) m' →
          Q (-1#32, ()) m')

/-- Byte-exact indirect spec for `BIO_METHOD.bwrite(bio, src, len)` (`[i64, i64, i32] → [i32]`). -/
def BioBwriteSpec (ro : RoState) (BioInv : BioBackingPred) : Spec [i64, i64, i32] [i32] :=
  fun (bioPtr, srcPtr, len, ()) m Q _ =>
    ∃ (methPtr : BitVec 64) (s : BioWireStream) (srcBs : List UInt8) (R : Mem 64 → Prop),
      (0#32 : BitVec 32).slt len ∧ srcBs.length = len.toNat ∧
      (BioObjMem ro BioInv bioPtr methPtr s ⋆ R) m ∧
      BioFrameBytesReadable ro m R srcPtr srcBs ∧
      (∀ (n : Nat) (m' : Mem 64),
        0 < n → n ≤ len.toNat →
        let s' := { s with tx := s.tx ++ srcBs.take n, flags := s.flags &&& ~~~0x0f#32 }
        (BioObjMem ro BioInv bioPtr methPtr s' ⋆ R) m' →
        Q (BitVec.ofNat 32 n, ()) m') ∧
      (∀ (retry : Bool) (m' : Mem 64),
        let fl' := if retry then (s.flags &&& ~~~0x0f#32) ||| 0x0a#32
                   else (s.flags &&& ~~~0x0f#32)
        let s' := { s with flags := fl' }
        (BioObjMem ro BioInv bioPtr methPtr s' ⋆ R) m' →
        Q (-1#32, ()) m')

/-- **Mandatory CSPRNG Callback Spec (`bssl_rand_fn`, `[i64, i64, i64] → [i32]`):**
Retires `[BSSL-DEV-011]`. Writes `len` bytes into `region outPtr len` and returns `1#32` on
success or `≠ 1#32` on failure; `ssl_rand_bytes_nonzero` additionally rejects all-zero output and
scrubs on failure. -/
def RandFnSpec : Spec [i64, i64, i64] [i32] :=
  fun (_ctxPtr, outPtr, len, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region outPtr len.toNat ⋆ R) m ∧
      (∀ (ent : List UInt8) (m' : Mem 64),
        ent.length = len.toNat → (Eq (ent.At outPtr) ⋆ R) m' → Q (1#32, ()) m') ∧
      (∀ (rc : BitVec 32) (junk : List UInt8) (m' : Mem 64),
        rc ≠ 1#32 → junk.length = len.toNat → (Eq (junk.At outPtr) ⋆ R) m' → Q (rc, ()) m')

/-- `Ψ` dispatch invariant for a registered `bssl_rand_fn` pointer. -/
def RandFnDispatch (Ψ : CodeSpecEnv) (fnPtr : BitVec 64) : Prop :=
  fnPtr ≠ 0#64 →
    ∀ xs m Q X, RandFnSpec xs m Q X → Ψ fnPtr [i64, i64, i64] [i32] xs m Q X

/-! ## 2. Concrete Per-Function `: Spec` Contracts (`BSSL_BIO`, CSPRNG, & `BSSL_SSL`) -/

/-- Specification of `sl_u16(p)`: reads 2 big-endian bytes `(p[0] << 8) | p[1]`. -/
def slU16Spec (ro : RoState) : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 : UInt8),
      BytesReadable ro m p [b0, b1] ∧
      Q (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat), ()) m

/-- Specification of `bssl_bio_init(bio, method, ptr)` (`crypto/bio/bio.cc:42-55`):
rejects `bio = 0 ∨ method = 0` with `0#32`; otherwise initializes `region bioPtr 56` and returns
`1#32`. -/
def bsslBioInitSpec : Spec [i64, i64, i64] [i32] :=
  fun (bioPtr, methPtr, ptr, ()) m Q _ =>
    if bioPtr = 0#64 ∨ methPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (R : Mem 64 → Prop),
        (region bioPtr 56 ⋆ R) m ∧
        ∀ m',
          (Eq ((BSSL_BIO.mk methPtr ptr 1#32 1#32 0#32 0#32 (-1#32) 0#32 0#64 0#64).At bioPtr) ⋆
            R) m' →
          Q (1#32, ()) m'

/-- Specification of `bio_mem_obj_create(b)`. -/
def bioMemObjCreateSpec : Spec [i64] [i32] :=
  fun (b, ()) m Q _ =>
    if b = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        ∀ m',
          (Eq (({ bio with init := 1#32, shutdown := 1#32, num := -1#32 }).At b) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Specification of `bio_mem_obj_destroy(b)`. -/
def bioMemObjDestroySpec : Spec [i64] [i32] :=
  fun (b, ()) m Q _ =>
    if b = 0#64 then
      Q (1#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        ∀ m',
          (Eq (({ bio with init := 0#32, ptr := 0#64 }).At b) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Specification of `bio_mem_obj_callback_ctrl(b, cmd, fp)`. -/
def bioMemObjCallbackCtrlSpec : Spec [i64, i32, i64] [i64] :=
  fun (_, _, _, ()) m Q _ => Q (0#64, ()) m

/-- Specification of `bssl_bio_s_mem_bio()`: returns `.data.rel.ro` `k_bio_mem_obj_method`. -/
def bsslBioSMemBioSpec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_bio_mem_obj_method__ro_bytes"

/-- Specification of `ssl_ct_is_all_zero(buf, len)`: branchless constant-time detector returning
`1#8` iff `isAllZeroBytes bs = true` (every byte in `bs` is `0`) and `0#8` otherwise. -/
def sslCtIsAllZeroSpec (ro : RoState) : Spec [i64, i64] [i8] :=
  fun (bufPtr, len, ()) m Q _ =>
    ∃ (bs : List UInt8),
      bs.length = len.toNat ∧ BytesReadable ro m bufPtr bs ∧
      Q (if isAllZeroBytes bs then 1#8 else 0#8, ()) m

/-- Specification of `ssl_rand_bytes_nonzero(ssl, out, len)` (retiring `BSSL-DEV-011`):
- fails closed (`0#32`, untouched memory) if `ssl = 0 ∨ out = 0 ∨ len = 0 ∨ ssl.rand_fn = 0`;
- otherwise zeroes `out`, calls `ssl->rand_fn(ssl->rand_ctx, out, len)`:
  - returns `1#32` with non-zero `ent` (`isAllZeroBytes ent = false`) in `out`, OR
  - returns `0#32` with `out` completely scrubbed to `List.replicate len 0` on error or all-zero
    draw. -/
def sslRandBytesNonzeroSpec : Spec [i64, i64, i64] [i32] :=
  fun (sslPtr, outPtr, len, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R0 : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R0) m ∧
        if ssl.rand_fn = 0#64 ∨ outPtr = 0#64 ∨ len = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (R : Mem 64 → Prop),
            (Eq (ssl.At sslPtr) ⋆ region outPtr len.toNat ⋆ R) m ∧
            (∀ (ent : List UInt8) (m' : Mem 64),
              ent.length = len.toNat → isAllZeroBytes ent = false →
              (Eq (ssl.At sslPtr) ⋆ Eq (ent.At outPtr) ⋆ R) m' →
              Q (1#32, ()) m') ∧
            (∀ (m' : Mem 64),
              (Eq (ssl.At sslPtr) ⋆ Eq ((List.replicate len.toNat 0).At outPtr) ⋆ R) m' →
              Q (0#32, ()) m')

/-- Specification of `ssl_rand_server_random(ssl, out32)`:
up to 4 draws via `ssl_rand_bytes_nonzero`, rejecting any accidental collision with RFC 8446 §4.1.3
`kHelloRetryRequest` and scrubbing `out32` on failure. -/
def sslRandServerRandomSpec (ro : RoState) : Spec [i64, i64] [i32] :=
  fun (sslPtr, out32Ptr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R0 : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R0) m ∧
        if ssl.rand_fn = 0#64 ∨ out32Ptr = 0#64 then
          Q (0#32, ()) m
        else
          ∃ (R : Mem 64 → Prop),
            m.inter ro.mem = ∅ ∧
            (Eq (ssl.At sslPtr) ⋆ region out32Ptr 32 ⋆ R) m ∧
            (∀ (ent : List UInt8) (m' : Mem 64),
              ent.length = 32 → isAllZeroBytes ent = false → ent ≠ kHelloRetryRequest →
              (Eq (ssl.At sslPtr) ⋆ Eq (ent.At out32Ptr) ⋆ R) m' →
              Q (1#32, ()) m') ∧
            (∀ (m' : Mem 64),
              (Eq (ssl.At sslPtr) ⋆ Eq ((List.replicate 32 0).At out32Ptr) ⋆ R) m' →
              Q (0#32, ()) m')

/-- Specification of `bssl_ssl_init(ssl)` (`ssl/ssl_lib.cc:481-587`):
rejects `ssl = 0` (`0#32`); otherwise zeroes all `3016` bytes, sets `max_send_fragment = 16384`,
`rwstate = 0`, and returns `1#32`. -/
def bsslSslInitSpec : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (R : Mem 64 → Prop),
        (region sslPtr 3016 ⋆ R) m ∧
        let zeroSsl := BSSL_SSL.fromBytes (List.replicate 3016 0)
        let initSsl := { zeroSsl with max_send_fragment := 16384#16, rwstate := 0#32 }
        ∀ m', (Eq (initSsl.At sslPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_ssl_set_bio(ssl, rbio, wbio)`. -/
def bsslSslSetBioSpec : Spec [i64, i64, i64] [] :=
  fun (sslPtr, rbio, wbio, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q () m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        ∀ m', (Eq (({ ssl with rbio := rbio, wbio := wbio }).At sslPtr) ⋆ R) m' → Q () m'

/-- Specification of `bssl_ssl_get_rbio(ssl)`. -/
def bsslSslGetRbioSpec : Spec [i64] [i64] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧ Q (ssl.rbio, ()) m

/-- Specification of `bssl_ssl_get_wbio(ssl)`. -/
def bsslSslGetWbioSpec : Spec [i64] [i64] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧ Q (ssl.wbio, ()) m

/-- Specification of `bssl_ssl_set_rand(ssl, fn, ctx)` (retiring `BSSL-DEV-011`):
rejects `ssl = 0 ∨ fn = 0` (`0#32`); otherwise installs `(fn, ctx)` and returns `1#32`. -/
def bsslSslSetRandSpec : Spec [i64, i64, i64] [i32] :=
  fun (sslPtr, fnPtr, ctxPtr, ()) m Q _ =>
    if sslPtr = 0#64 ∨ fnPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        ∀ m', (Eq (({ ssl with rand_fn := fnPtr, rand_ctx := ctxPtr }).At sslPtr) ⋆ R) m' →
          Q (1#32, ()) m'

/-- Specification of `bssl_ssl_set_mode(ssl, mode)`. -/
def bsslSslSetModeSpec : Spec [i64, i32] [i32] :=
  fun (sslPtr, mode, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let m' := ssl.mode ||| mode
        ∀ mem', (Eq (({ ssl with mode := m' }).At sslPtr) ⋆ R) mem' → Q (m', ()) mem'

/-- Specification of `bssl_ssl_set_max_send_fragment(ssl, max_frag)`. -/
def bsslSslSetMaxSendFragmentSpec : Spec [i64, i64] [i32] :=
  fun (sslPtr, maxFrag, ()) m Q _ =>
    if sslPtr = 0#64 ∨ maxFrag = 0#64 ∨ 16384 < maxFrag.toNat then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        ∀ m', (Eq (({ ssl with max_send_fragment := BitVec.setWidth 16 maxFrag }).At sslPtr) ⋆
          R) m' →
          Q (1#32, ()) m'

/-- Specification of `bssl_ssl_set_quiet_shutdown(ssl, mode)`. -/
def bsslSslSetQuietShutdownSpec : Spec [i64, i32] [] :=
  fun (sslPtr, mode, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q () m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let qv : BitVec 8 := if mode ≠ 0#32 then 1#8 else 0#8
        ∀ m', (Eq (({ ssl with quiet_shutdown := qv }).At sslPtr) ⋆ R) m' → Q () m'

/-- Specification of `bssl_ssl_set_verify_mode(ssl, mode)`. -/
def bsslSslSetVerifyModeSpec : Spec [i64, i32] [] :=
  fun (sslPtr, mode, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q () m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        ∀ m', (Eq (({ ssl with verify_mode := mode }).At sslPtr) ⋆ R) m' → Q () m'

/-- Partition a `BSSL_SSL` struct's 6 arena buffer descriptors across a contiguous `>= 103424`-byte
caller arena (`tr` 16384, `work` 16896, `hs` 16384, `read` 16896, `write` 20480, `app` 16384). -/
def sslWithArena (ssl : BSSL_SSL) (arena : BitVec 64) : BSSL_SSL :=
  let tr' := { ssl.srv.hs.transcript with
    buffer := arena, buffer_cap := 16384#64, buffer_len := 0#64 }
  let hs' := { ssl.srv.hs with
    transcript := tr'
    work_buf := arena + 16384#64, work_cap := 16896#64
    hs_buf := arena + 33280#64, hs_buf_cap := 16384#64, hs_buf_len := 0#64
    read_buf := arena + 49664#64, read_buf_cap := 16896#64, read_buf_len := 0#64 }
  let srv' := { ssl.srv with hs := hs' }
  { ssl with
    srv := srv'
    write_buf := arena + 66560#64, write_buf_cap := 20480#64
    write_buf_off := 0#64, write_buf_len := 0#64
    app_buf := arena + 87040#64, app_buf_cap := 16384#64
    app_buf_off := 0#64, app_buf_len := 0#64 }

/-- Specification of `bssl_ssl_set_arena(ssl, arena, arena_cap)` (`>= 103424` B). -/
def bsslSslSetArenaSpec : Spec [i64, i64, i64] [i32] :=
  fun (sslPtr, arena, cap, ()) m Q _ =>
    if sslPtr = 0#64 ∨ arena = 0#64 ∨ cap.toNat < 103424 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        ∀ m', (Eq ((sslWithArena ssl arena).At sslPtr) ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `bssl_ssl_pending(ssl)` (`ssl/ssl_lib.cc:1622-1624`). -/
def bsslSslPendingSpec : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let ans : BitVec 32 :=
          if ssl.app_buf_len.ule ssl.app_buf_off then 0#32
          else
            let rem := ssl.app_buf_len - ssl.app_buf_off
            if (2147483647#64 : BitVec 64).ult rem then 2147483647#32
            else BitVec.setWidth 32 rem
        Q (ans, ()) m

/-- Pure predicate computing `bssl_ssl_in_init(ssl)` directly from `BSSL_SSL` fields. -/
def sslInInitVal (ssl : BSSL_SSL) : BitVec 32 :=
  if ssl.mode_set = 0#8 then 1#32
  else if ssl.write_buf_off.ult ssl.write_buf_len ∧ ssl.srv.hs.in_handshake ≠ 0#8 then 1#32
  else if ssl.mode_set = 1#8 then
    if ssl.srv.hs.state ≠ 14#32 then 1#32 else 0#32
  else
    if ssl.srv.srv_state ≠ 5#32 then 1#32 else 0#32

/-- Specification of `bssl_ssl_in_init(ssl)` (`ssl/ssl_lib.cc:3043-3047`). -/
def bsslSslInInitSpec : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧ Q (sslInInitVal ssl, ()) m

/-- Specification of `bssl_ssl_is_init_finished(ssl)` (`ssl/ssl_lib.cc:3041`). -/
def bsslSslIsInitFinishedSpec : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        Q (if sslInInitVal ssl = 0#32 then 1#32 else 0#32, ()) m

/-- Specification of `bssl_ssl_get_shutdown(ssl)` (`ssl/ssl_lib.cc:2746-2756`). -/
def bsslSslGetShutdownSpec : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        let r1 : BitVec 32 := if ssl.write_shutdown = 1#8 then 1#32 else 0#32
        let r2 : BitVec 32 := if ssl.read_shutdown = 1#8 then r1 ||| 2#32 else r1
        Q (r2, ()) m

/-- Specification of `ssl_bio_retry_reason_to_error(reason)` (`ssl/ssl_lib.cc:1197-1206`). -/
def sslBioRetryReasonToErrorSpec : Spec [i32] [i32] :=
  fun (reason, ()) m Q _ =>
    let ans : BitVec 32 :=
      if reason = 2#32 then 7#32
      else if reason = 3#32 then 8#32
      else 5#32
    Q (ans, ()) m

/-- Pure helper for BIO retry flags → `SSL_ERROR_*` (matching `bssl_ssl_get_error`). -/
def bioFlagsToSslError (isWrite : Bool) (flags retryReason : BitVec 32) : BitVec 32 :=
  if (flags &&& 0x08#32) ≠ 0#32 then
    if isWrite then
      if (flags &&& 0x02#32) ≠ 0#32 then 3#32
      else if (flags &&& 0x01#32) ≠ 0#32 then 2#32
      else if (flags &&& 0x04#32) ≠ 0#32 then
        if retryReason = 2#32 then 7#32
        else if retryReason = 3#32 then 8#32
        else 5#32
      else 5#32
    else
      if (flags &&& 0x01#32) ≠ 0#32 then 2#32
      else if (flags &&& 0x02#32) ≠ 0#32 then 3#32
      else if (flags &&& 0x04#32) ≠ 0#32 then
        if retryReason = 2#32 then 7#32
        else if retryReason = 3#32 then 8#32
        else 5#32
      else 5#32
  else 5#32

/-- Direct memory-level specification of `bssl_ssl_get_error(ssl, ret_code)`
(`ssl/ssl_lib.cc:1208-1289`), handling null `ssl`, null `rbio`/`wbio`, dead/error, `ZERO_RETURN`,
and all `BIO_FLAGS_*` / `BIO_RR_*` retry branches. -/
def bsslSslGetErrorDirectSpec : Spec [i64, i32] [i32] :=
  fun (sslPtr, retCode, ()) m Q _ =>
    if (0#32 : BitVec 32).slt retCode then
      Q (0#32, ()) m
    else if sslPtr = 0#64 then
      Q (1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.err_code ≠ 0#32 ∨ ssl.srv.hs.dead ≠ 0#8 then
          Q (1#32, ()) m
        else if retCode = 0#32 then
          Q (if ssl.rwstate = 6#32 then 6#32 else 5#32, ()) m
        else if ssl.rwstate = 2#32 then
          if ssl.rbio = 0#64 then
            Q (5#32, ()) m
          else
            ∃ (bio : BSSL_BIO) (R1 : Mem 64 → Prop),
              (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.rbio) ⋆ R1) m ∧
              Q (bioFlagsToSslError false bio.flags bio.retry_reason, ()) m
        else if ssl.rwstate = 3#32 then
          if ssl.wbio = 0#64 then
            Q (5#32, ()) m
          else
            ∃ (bio : BSSL_BIO) (R1 : Mem 64 → Prop),
              (Eq (ssl.At sslPtr) ⋆ Eq (bio.At ssl.wbio) ⋆ R1) m ∧
              Q (bioFlagsToSslError true bio.flags bio.retry_reason, ()) m
        else
          Q (5#32, ()) m

/-- Direct compositional specification of `bssl_ssl_accept(ssl)`: rejects null or non-server mode
with `-1#32`, else delegates to `doHsSpec`. -/
def bsslSslAcceptSpec (doHsSpec : Spec [i64] [i32]) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.mode_set ≠ 2#8 then
          Q (-1#32, ()) m
        else
          doHsSpec (sslPtr, ()) m Q (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_connect(ssl)`: rejects null with `-1#32`,
sets connect state when `mode_set = 0`, then delegates to `doHsSpec`. -/
def bsslSslConnectSpec (setConnSpec : Spec [i64] [i32]) (doHsSpec : Spec [i64] [i32]) :
    Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.mode_set = 0#8 then
          setConnSpec (sslPtr, ()) m
            (fun (rc, ()) m1 =>
              if rc = 0#32 then Q (-1#32, ()) m1
              else doHsSpec (sslPtr, ()) m1 Q (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)
        else
          doHsSpec (sslPtr, ()) m Q (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_peek(ssl, buf, num)` parameterized by
`readImplSpec`: non-consumingly copies `min num avail` bytes from `ssl.app_buf` into `buf`. -/
def bsslSslPeekDirectSpec (readImplSpec : Spec [i64] [i32]) : Spec [i64, i64, i32] [i32] :=
  fun (sslPtr, bufPtr, num, ()) m Q _ =>
    if sslPtr = 0#64 ∨ ((0#32 : BitVec 32).slt num ∧ bufPtr = 0#64) then
      Q (-1#32, ()) m
    else
      readImplSpec (sslPtr, ()) m
        (fun (rc, ()) m1 =>
          if rc.sle 0#32 then
            Q (rc, ()) m1
          else if num.sle 0#32 then
            Q (num, ()) m1
          else
            ∃ (ssl : BSSL_SSL) (appBs : List UInt8) (R : Mem 64 → Prop),
              ssl.app_buf_off.toNat ≤ ssl.app_buf_len.toNat ∧
              ssl.app_buf_len.toNat ≤ appBs.length ∧
              appBs.length < 2 ^ 64 ∧
              let avail := ssl.app_buf_len.toNat - ssl.app_buf_off.toNat
              let take := min num.toNat avail
              (Eq (ssl.At sslPtr) ⋆ Eq (appBs.At ssl.app_buf) ⋆ region bufPtr take ⋆ R) m1 ∧
              ∀ m2,
                (Eq (ssl.At sslPtr) ⋆ Eq (appBs.At ssl.app_buf) ⋆
                  Eq (((appBs.drop ssl.app_buf_off.toNat).take take).At bufPtr) ⋆ R) m2 →
                Q (BitVec.ofNat 32 take, ()) m2)
        (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_read(ssl, buf, num)` parameterized by
`peekSpec`: delegates to `bssl_ssl_peek`, zeroes the consumed prefix of `ssl.app_buf`, advances
`app_buf_off` (resetting `off = len = 0` on full drain), and returns `rc`. -/
def bsslSslReadDirectSpec (peekSpec : Spec [i64, i64, i32] [i32]) : Spec [i64, i64, i32] [i32] :=
  fun (sslPtr, bufPtr, num, ()) m Q _ =>
    peekSpec (sslPtr, bufPtr, num, ()) m
      (fun (rc, ()) m1 =>
        if rc.sle 0#32 then
          Q (rc, ()) m1
        else
          ∃ (ssl : BSSL_SSL) (appBs : List UInt8) (R : Mem 64 → Prop),
            let taken := rc.toNat
            ssl.app_buf_off.toNat + taken ≤ ssl.app_buf_len.toNat ∧
            ssl.app_buf_len.toNat ≤ appBs.length ∧
            appBs.length < 2 ^ 64 ∧
            (Eq (ssl.At sslPtr) ⋆ Eq (appBs.At ssl.app_buf) ⋆ R) m1 ∧
            let appBs' := appBs.take ssl.app_buf_off.toNat ++
              List.replicate taken 0 ++ appBs.drop (ssl.app_buf_off.toNat + taken)
            let newOff := ssl.app_buf_off + BitVec.signExtend 64 rc
            let ssl' :=
              if ssl.app_buf_len.ule newOff then
                { ssl with app_buf_off := 0#64, app_buf_len := 0#64 }
              else
                { ssl with app_buf_off := newOff }
            ∀ m2, (Eq (ssl'.At sslPtr) ⋆ Eq (appBs'.At ssl.app_buf) ⋆ R) m2 →
              Q (rc, ()) m2)
      (fun _ _ _ _ => False)

/-! ## 3. High-Level Spatial `BSSL_SSL` Channel View & RFC 8446 BIO Contracts -/

/-- Pure logical view of a `BSSL_SSL` connection + its two `BIO` byte streams. -/
structure SslChannelView where
  modeSet : UInt8
  inInit : Bool
  cipher? : Option CipherSuite
  readKeys? : Option TrafficKeys
  writeKeys? : Option TrafficKeys
  readSeq : UInt64
  writeSeq : UInt64
  stagedRx : List UInt8
  stagedTx : List UInt8
  pendingApp : List UInt8
  readShutdown : UInt8
  writeShutdown : UInt8
  errCode : BitVec 32
  rwstate : BitVec 32
  maxSendFrag : Nat
  partialWrite : Bool
  hasRandFn : Bool
  rbio : BioWireStream
  wbio : BioWireStream
  deriving DecidableEq, Repr

/-- Virtual inbound wire stream `stagedRx ++ rbio.rx`. -/
def SslChannelView.virtualRx (v : SslChannelView) : List UInt8 :=
  v.stagedRx ++ v.rbio.rx

/-- Virtual outbound wire stream `wbio.tx ++ stagedTx`. -/
def SslChannelView.virtualTx (v : SslChannelView) : List UInt8 :=
  v.wbio.tx ++ v.stagedTx

/-- Pure multi-record RFC 8446 application-data sealing over `rfc8446AppDataRecord`. -/
def rfcSealAppChunks (cipher : CipherSuite) (keys : TrafficKeys) (seq : UInt64) :
    List (List UInt8) → Except UInt8 (List (List UInt8))
  | [] => .ok []
  | c :: cs =>
    match rfc8446AppDataRecord cipher keys seq c 0 with
    | .error ad => .error ad
    | .ok rec =>
      match rfcSealAppChunks cipher keys (seq + 1) cs with
      | .error ad => .error ad
      | .ok rest => .ok (rec :: rest)

/-- Spatial invariant owning `BSSL_SSL` (`3016` B), its 6 disjoint arena buffers, and `rbio`/`wbio`.
-/
def SslBioMem (ro : RoState) (BioInv : BioBackingPred)
    (sslPtr : BitVec 64) (v : SslChannelView) : Mem 64 → Prop :=
  fun m =>
    ∃ (ssl : BSSL_SSL) (trBuf workBuf hsBuf readBuf writeBuf appBuf : List UInt8)
      (rmeth wmeth : BitVec 64),
      trBuf.length = ssl.srv.hs.transcript.buffer_cap.toNat ∧
      workBuf.length = ssl.srv.hs.work_cap.toNat ∧ 16896 ≤ workBuf.length ∧
      hsBuf.length = ssl.srv.hs.hs_buf_cap.toNat ∧
      readBuf.length = ssl.srv.hs.read_buf_cap.toNat ∧ 16709 ≤ readBuf.length ∧
      writeBuf.length = ssl.write_buf_cap.toNat ∧ 16406 ≤ writeBuf.length ∧
      appBuf.length = ssl.app_buf_cap.toNat ∧ 16384 ≤ appBuf.length ∧
      v.modeSet = UInt8.ofBitVec ssl.mode_set ∧
      v.stagedRx = readBuf.take ssl.srv.hs.read_buf_len.toNat ∧
      v.stagedTx =
        (writeBuf.drop ssl.write_buf_off.toNat).take
          (ssl.write_buf_len.toNat - ssl.write_buf_off.toNat) ∧
      v.pendingApp =
        (appBuf.drop ssl.app_buf_off.toNat).take
          (ssl.app_buf_len.toNat - ssl.app_buf_off.toNat) ∧
      v.readShutdown = UInt8.ofBitVec ssl.read_shutdown ∧
      v.writeShutdown = UInt8.ofBitVec ssl.write_shutdown ∧
      v.errCode = ssl.err_code ∧ v.rwstate = ssl.rwstate ∧
      v.hasRandFn = (ssl.rand_fn != 0#64) ∧
      (Eq (ssl.At sslPtr) ⋆
        Eq (trBuf.At ssl.srv.hs.transcript.buffer) ⋆
        Eq (workBuf.At ssl.srv.hs.work_buf) ⋆
        Eq (hsBuf.At ssl.srv.hs.hs_buf) ⋆
        Eq (readBuf.At ssl.srv.hs.read_buf) ⋆
        Eq (writeBuf.At ssl.write_buf) ⋆
        Eq (appBuf.At ssl.app_buf) ⋆
        BioObjMem ro BioInv ssl.rbio rmeth v.rbio ⋆
        BioObjMem ro BioInv ssl.wbio wmeth v.wbio) m

/-- High-level BIO-channel specification for `bssl_ssl_do_handshake(ssl)`. -/
def bsslSslDoHandshakeSpec (ro : RoState) (BioInv : BioBackingPred) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (v : SslChannelView) (R : Mem 64 → Prop),
        (SslBioMem ro BioInv sslPtr v ⋆ R) m ∧
        (v.modeSet = 0 ∨ v.errCode ≠ 0#32 ∨ (v.inInit = true ∧ v.hasRandFn = false) →
          ∀ (v' : SslChannelView) (m' : Mem 64),
            v'.errCode ≠ 0#32 → (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
            Q (-1#32, ()) m') ∧
        (v.modeSet ≠ 0 ∧ v.errCode = 0#32 ∧ (v.inInit = false ∨ v.hasRandFn = true) →
          ∀ (rc : BitVec 32) (v' : SslChannelView) (m' : Mem 64),
            (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
            ((rc = 1#32 ∧ v'.inInit = false ∧ v'.stagedTx = [] ∧ v'.errCode = 0#32 ∧
              v'.cipher?.isSome ∧ v'.readKeys?.isSome ∧ v'.writeKeys?.isSome) ∨
             (rc = -1#32 ∧ v'.errCode = 0#32 ∧
              (v'.rwstate = 2#32 ∨ v'.rwstate = 3#32) ∧
              v.wbio.tx.isPrefixOf v'.wbio.tx) ∨
             (rc = 0#32 ∧ v'.errCode = 0#32 ∧ v'.rwstate ≠ 6#32) ∨
             (rc = -1#32 ∧ v'.errCode ≠ 0#32 ∧
              v'.readShutdown = 2 ∧ v'.writeShutdown = 2)) →
            Q (rc, ()) m')

/-- High-level BIO-channel specification for `bssl_ssl_write(ssl, buf, num)`. -/
def bsslSslWriteSpec (ro : RoState) (BioInv : BioBackingPred) :
    Spec [i64, i64, i32] [i32] :=
  fun (sslPtr, bufPtr, num, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (v : SslChannelView) (ptBs : List UInt8) (R : Mem 64 → Prop),
        (SslBioMem ro BioInv sslPtr v ⋆ R) m ∧
        (num.slt 0#32 ∨ (bufPtr = 0#64 ∧ (0#32 : BitVec 32).slt num) ∨
         v.modeSet = 0 ∨ v.writeShutdown ≠ 0 →
          ∀ (v' : SslChannelView) (m' : Mem 64),
            v'.errCode ≠ 0#32 → (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
            Q (-1#32, ()) m') ∧
        ((0#32 : BitVec 32).sle num ∧ v.modeSet ≠ 0 ∧ v.writeShutdown = 0 ∧
         v.inInit = false ∧ v.errCode = 0#32 →
          ∃ (cipher : CipherSuite) (wkeys : TrafficKeys),
            v.cipher? = some cipher ∧ v.writeKeys? = some wkeys ∧
            ptBs.length = num.toNat ∧
            BioFrameBytesReadable ro m R bufPtr ptBs ∧
            if num = 0#32 then
              Q (0#32, ()) m
            else
              let chunks :=
                if v.partialWrite then (chunkPlaintext v.maxSendFrag ptBs).take 1
                else chunkPlaintext v.maxSendFrag ptBs
              match rfcSealAppChunks cipher wkeys v.writeSeq chunks with
              | .error ad =>
                ∀ (v' : SslChannelView) (m' : Mem 64),
                  v'.errCode = BitVec.ofNat 32 ad.toNat → v'.writeShutdown = 2 →
                  (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
                  Q (-1#32, ()) m'
              | .ok sealedRecs =>
                ∀ (rc : BitVec 32) (v' : SslChannelView) (m' : Mem 64),
                  (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
                  ((rc = BitVec.ofNat 32 (chunks.flatten.length) ∧
                    v'.wbio.tx = v.virtualTx ++ sealedRecs.flatten ∧
                    v'.stagedTx = [] ∧
                    v'.writeSeq = v.writeSeq + UInt64.ofNat sealedRecs.length ∧
                    v'.errCode = 0#32) ∨
                   (rc = -1#32 ∧ v'.rwstate = 3#32 ∧ v'.errCode = 0#32 ∧
                    ∃ k ≤ sealedRecs.length,
                      v'.virtualTx = v.virtualTx ++ (sealedRecs.take k).flatten)) →
                  Q (rc, ()) m')

/-- High-level BIO-channel specification for `bssl_ssl_read(ssl, buf, num)`. -/
def bsslSslReadSpec (ro : RoState) (BioInv : BioBackingPred) :
    Spec [i64, i64, i32] [i32] :=
  fun (sslPtr, bufPtr, num, ()) m Q _ =>
    if sslPtr = 0#64 ∨ ((0#32 : BitVec 32).slt num ∧ bufPtr = 0#64) then
      Q (-1#32, ()) m
    else
      ∃ (v : SslChannelView) (R : Mem 64 → Prop),
        let outLen := if (0#32 : BitVec 32).slt num then num.toNat else 0
        (SslBioMem ro BioInv sslPtr v ⋆ region bufPtr outLen ⋆ R) m ∧
        (v.pendingApp ≠ [] ∧ (0#32 : BitVec 32).slt num →
          let take := min outLen v.pendingApp.length
          let v' := { v with pendingApp := v.pendingApp.drop take, rwstate := 0#32 }
          ∀ m',
            (SslBioMem ro BioInv sslPtr v' ⋆
              Eq ((v.pendingApp.take take).At bufPtr) ⋆
              region (bufPtr + BitVec.ofNat 64 take) (outLen - take) ⋆ R) m' →
            Q (BitVec.ofNat 32 take, ()) m') ∧
        (v.pendingApp = [] ∧ v.inInit = false ∧ v.errCode = 0#32 →
          ∀ (rc : BitVec 32) (delivered : List UInt8) (v' : SslChannelView) (m' : Mem 64),
            delivered.length ≤ outLen →
            (SslBioMem ro BioInv sslPtr v' ⋆
              Eq (delivered.At bufPtr) ⋆
              region (bufPtr + BitVec.ofNat 64 delivered.length) (outLen - delivered.length) ⋆
              R) m' →
            (((0#32 : BitVec 32).slt rc ∧ rc.toNat = delivered.length ∧
              v'.errCode = 0#32 ∧ v'.readShutdown = 0) ∨
             (rc = 0#32 ∧ delivered = [] ∧ v'.readShutdown = 1 ∧ v'.rwstate = 6#32 ∧
              v'.errCode = 0#32) ∨
             (rc = 0#32 ∧ delivered = [] ∧ v'.readShutdown = 0 ∧ v'.rwstate ≠ 6#32 ∧
              v'.errCode = 0#32) ∨
             (rc = -1#32 ∧ delivered = [] ∧ v'.errCode = 0#32 ∧
              (v'.rwstate = 2#32 ∨ v'.rwstate = 3#32)) ∨
             (rc = -1#32 ∧ delivered = [] ∧ v'.errCode ≠ 0#32 ∧
              v'.readShutdown = 2 ∧ v'.writeShutdown = 2)) →
            Q (rc, ()) m')

/-- High-level BIO-channel specification for two-stage `bssl_ssl_shutdown(ssl)`. -/
def bsslSslShutdownSpec (ro : RoState) (BioInv : BioBackingPred) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (v : SslChannelView) (R : Mem 64 → Prop),
        (SslBioMem ro BioInv sslPtr v ⋆ R) m ∧
        (v.modeSet ≠ 0 ∧ v.inInit = true → Q (1#32, ()) m) ∧
        (v.modeSet ≠ 0 ∧ v.inInit = false ∧ v.writeShutdown = 0 ∧ v.errCode = 0#32 →
          ∃ (cipher : CipherSuite) (wkeys : TrafficKeys) (cnRec : List UInt8),
            v.cipher? = some cipher ∧ v.writeKeys? = some wkeys ∧
            rfc8446CloseNotifyRecord cipher wkeys v.writeSeq = .ok cnRec ∧
            ∀ (rc : BitVec 32) (v' : SslChannelView) (m' : Mem 64),
              (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
              (((rc = 0#32 ∨ rc = 1#32) ∧
                v'.writeShutdown = 1 ∧
                v'.wbio.tx = v.virtualTx ++ cnRec ∧
                v'.stagedTx = [] ∧
                (rc = 1#32 ↔ v'.readShutdown = 1)) ∨
               (rc = -1#32 ∧ v'.rwstate = 3#32 ∧ v'.errCode = 0#32 ∧
                v'.virtualTx = v.virtualTx ++ cnRec) ∨
               (rc = -1#32 ∧ v'.errCode ≠ 0#32)) →
              Q (rc, ()) m') ∧
        (v.modeSet ≠ 0 ∧ v.inInit = false ∧ v.writeShutdown = 1 ∧ v.readShutdown = 0 →
          ∀ (rc : BitVec 32) (v' : SslChannelView) (m' : Mem 64),
            (SslBioMem ro BioInv sslPtr v' ⋆ R) m' →
            ((rc = 1#32 ∧ v'.readShutdown = 1 ∧ v'.writeShutdown = 1 ∧ v'.errCode = 0#32) ∨
             (rc = -1#32 ∧ v'.errCode = 0#32 ∧ (v'.rwstate = 2#32 ∨ v'.rwstate = 3#32)) ∨
             (rc = -1#32 ∧ v'.readShutdown ≠ 1)) →
            Q (rc, ()) m')

/-- High-level BIO-channel specification for `bssl_ssl_get_error(ssl, ret_code)`. -/
def bsslSslGetErrorSpec (ro : RoState) (BioInv : BioBackingPred) :
    Spec [i64, i32] [i32] :=
  fun (sslPtr, retCode, ()) m Q _ =>
    if (0#32 : BitVec 32).slt retCode then
      Q (0#32, ()) m
    else if sslPtr = 0#64 then
      Q (1#32, ()) m
    else
      ∃ (v : SslChannelView) (R : Mem 64 → Prop),
        (SslBioMem ro BioInv sslPtr v ⋆ R) m ∧
        let ans : BitVec 32 :=
          if v.errCode ≠ 0#32 ∨ v.readShutdown = 2 ∨ v.writeShutdown = 2 then 1#32
          else if retCode = 0#32 then
            if v.rwstate = 6#32 then 6#32 else 5#32
          else if v.rwstate = 2#32 then
            bioFlagsToSslError false v.rbio.flags v.rbio.retryReason
          else if v.rwstate = 3#32 then
            bioFlagsToSslError true v.wbio.flags v.wbio.retryReason
          else 5#32
        Q (ans, ()) m

/-! ## 4. Direct Compositional Specs for `BIO_s_mem` Adapter, Init, KeyUpdate, & Shutdown -/

/-- Direct compositional specification of `bio_mem_obj_ctrl(b, cmd, larg, parg)`
(`crypto/bio/bio_mem.cc:mem_ctrl`). -/
def bioMemObjCtrlSpec (memCtrlSpec : Spec [i64, i32, i64, i64] [i64]) :
    Spec [i64, i32, i64, i64] [i64] :=
  fun (b, cmd, larg, parg, ()) m Q _ =>
    if b = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        if cmd = 8#32 then
          Q (BitVec.signExtend 64 bio.shutdown, ()) m
        else if bio.ptr = 0#64 then
          Q (0#64, ()) m
        else if cmd = 9#32 then
          ∀ m1, (Eq (({ bio with shutdown := BitVec.setWidth 32 larg }).At b) ⋆ R) m1 →
            memCtrlSpec (bio.ptr, cmd, larg, parg, ()) m1 Q (fun _ _ _ _ => False)
        else
          memCtrlSpec (bio.ptr, cmd, larg, parg, ()) m Q (fun _ _ _ _ => False)

/-- Direct compositional specification of `bio_mem_obj_bread(b, out, len)`
(`crypto/bio/bio_mem.cc:mem_read`): clears retry flags, delegates to `bssl_bio_mem_bread`, and sets
`BIO_FLAGS_READ | BIO_FLAGS_SHOULD_RETRY` (`0x09`) when `rc < 0` on an empty non-EOF buffer. -/
def bioMemObjBreadSpec (memBreadSpec : Spec [i64, i64, i32] [i32]) :
    Spec [i64, i64, i32] [i32] :=
  fun (b, outPtr, len, ()) m Q _ =>
    if b = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        let bioClr := { bio with flags := bio.flags &&& ~~~0x0f#32 }
        ∀ m0, (Eq (bioClr.At b) ⋆ R) m0 →
          if bio.ptr = 0#64 then
            Q (-1#32, ()) m0
          else
            memBreadSpec (bio.ptr, outPtr, len, ()) m0
              (fun (rc, ()) m1 =>
                if rc.slt 0#32 then
                  ∃ (bio1 : BSSL_BIO) (bm : BSSL_BIO_MEM) (R1 : Mem 64 → Prop),
                    (Eq (bio1.At b) ⋆ Eq (bm.At bio.ptr) ⋆ R1) m1 ∧
                    if bm.eof = 0#32 ∧ bm.buf ≠ 0#64 ∧ bm.rd = bm.wr then
                      ∀ m2,
                        (Eq (({ bio1 with flags := bio1.flags ||| 0x09#32 }).At b) ⋆
                          Eq (bm.At bio.ptr) ⋆ R1) m2 →
                        Q (rc, ()) m2
                    else
                      Q (rc, ()) m1
                else
                  Q (rc, ()) m1)
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `bio_mem_obj_bwrite(b, in, len)`
(`crypto/bio/bio_mem.cc:mem_write_ex`): clears retry flags, delegates to `bssl_bio_mem_bwrite`, and
sets `BIO_FLAGS_WRITE | BIO_FLAGS_SHOULD_RETRY` (`0x0a`) when `rc < 0` on a full buffer. -/
def bioMemObjBwriteSpec (memBwriteSpec : Spec [i64, i64, i32] [i32]) :
    Spec [i64, i64, i32] [i32] :=
  fun (b, inPtr, len, ()) m Q _ =>
    if b = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        let bioClr := { bio with flags := bio.flags &&& ~~~0x0f#32 }
        ∀ m0, (Eq (bioClr.At b) ⋆ R) m0 →
          if bio.ptr = 0#64 then
            Q (-1#32, ()) m0
          else
            memBwriteSpec (bio.ptr, inPtr, len, ()) m0
              (fun (rc, ()) m1 =>
                if rc.slt 0#32 then
                  ∃ (bio1 : BSSL_BIO) (bm : BSSL_BIO_MEM) (R1 : Mem 64 → Prop),
                    (Eq (bio1.At b) ⋆ Eq (bm.At bio.ptr) ⋆ R1) m1 ∧
                    if bm.buf ≠ 0#64 ∧ bm.cap.ule bm.wr then
                      ∀ m2,
                        (Eq (({ bio1 with flags := bio1.flags ||| 0x0a#32 }).At b) ⋆
                          Eq (bm.At bio.ptr) ⋆ R1) m2 →
                        Q (rc, ()) m2
                    else
                      Q (rc, ()) m1
                else
                  Q (rc, ()) m1)
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `bio_mem_obj_bwrite_ex(b, in, len, written)`. -/
def bioMemObjBwriteExSpec (bwriteSpec : Spec [i64, i64, i32] [i32]) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (b, inPtr, len, wrPtr, ()) m Q _ =>
    if wrPtr = 0#64 then
      if (2147483647#64 : BitVec 64).ult len then
        Q (0#32, ()) m
      else
        bwriteSpec (b, inPtr, BitVec.setWidth 32 len, ()) m
          (fun (rc, ()) m1 => Q (if rc.slt 0#32 then 0#32 else 1#32, ()) m1)
          (fun _ _ _ _ => False)
    else
      ∃ (oldWr : BitVec 64) (R : Mem 64 → Prop),
        (cell64 wrPtr oldWr ⋆ R) m ∧
        ∀ m0, (cell64 wrPtr 0#64 ⋆ R) m0 →
          if (2147483647#64 : BitVec 64).ult len then
            Q (0#32, ()) m0
          else
            bwriteSpec (b, inPtr, BitVec.setWidth 32 len, ()) m0
              (fun (rc, ()) m1 =>
                if rc.slt 0#32 then
                  Q (0#32, ()) m1
                else
                  ∃ (wcur : BitVec 64) (R1 : Mem 64 → Prop),
                    (cell64 wrPtr wcur ⋆ R1) m1 ∧
                    ∀ m2, (cell64 wrPtr (BitVec.signExtend 64 rc) ⋆ R1) m2 →
                      Q (1#32, ()) m2)
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `bio_mem_obj_bgets(b, out, len)`
(`crypto/bio/bio_mem.cc:mem_gets`). -/
def bioMemObjBgetsSpec (memBgetsSpec : Spec [i64, i64, i32] [i32]) :
    Spec [i64, i64, i32] [i32] :=
  fun (b, outPtr, len, ()) m Q _ =>
    if b = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (bio : BSSL_BIO) (R : Mem 64 → Prop),
        (Eq (bio.At b) ⋆ R) m ∧
        let bioClr := { bio with flags := bio.flags &&& ~~~0x0f#32 }
        ∀ m0, (Eq (bioClr.At b) ⋆ R) m0 →
          if bio.ptr = 0#64 then
            Q (-1#32, ()) m0
          else
            memBgetsSpec (bio.ptr, outPtr, len, ()) m0
              (fun (rc, ()) m1 =>
                if rc.slt 0#32 then
                  ∃ (bio1 : BSSL_BIO) (bm : BSSL_BIO_MEM) (R1 : Mem 64 → Prop),
                    (Eq (bio1.At b) ⋆ Eq (bm.At bio.ptr) ⋆ R1) m1 ∧
                    if bm.eof = 0#32 ∧ bm.buf ≠ 0#64 ∧ bm.rd = bm.wr then
                      ∀ m2,
                        (Eq (({ bio1 with flags := bio1.flags ||| 0x09#32 }).At b) ⋆
                          Eq (bm.At bio.ptr) ⋆ R1) m2 →
                        Q (rc, ()) m2
                    else
                      Q (rc, ()) m1
                else
                  Q (rc, ()) m1)
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_set_connect_state(ssl)`:
preserves arena buffer pointers across `bssl_ssl_handshake_init` and sets `mode_set = 1`,
`init_flight_queued = 0`. -/
def bsslSslSetConnectStateSpec (hsInitSpec : Spec [i64, i16, i64, i64, i64, i64] [i32]) :
    Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.srv.hs.transcript.buffer = 0#64 then
          Q (0#32, ()) m
        else
          hsInitSpec
            (sslPtr, 0x1301#16, ssl.srv.hs.transcript.buffer,
             ssl.srv.hs.transcript.buffer_cap, 0#64, 0#64, ()) m
            (fun (rc, ()) m1 =>
              if rc = 0#32 then
                Q (0#32, ()) m1
              else
                ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                  (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                  let hs1 := { ssl1.srv.hs with
                    work_buf := ssl.srv.hs.work_buf,
                    work_cap := ssl.srv.hs.work_cap,
                    hs_buf := ssl.srv.hs.hs_buf,
                    hs_buf_cap := ssl.srv.hs.hs_buf_cap,
                    read_buf := ssl.srv.hs.read_buf,
                    read_buf_cap := ssl.srv.hs.read_buf_cap }
                  let ssl2 := { ssl1 with
                    srv := { ssl1.srv with hs := hs1 },
                    mode_set := 1#8,
                    init_flight_queued := 0#8 }
                  ∀ m2, (Eq (ssl2.At sslPtr) ⋆ R1) m2 → Q (1#32, ()) m2)
            (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_set_accept_state(ssl, cred)`:
preserves `hs_buf`/`read_buf` arena pointers across `bssl_tls13_server_init` and sets
`mode_set = 2`, `init_flight_queued = 0`. -/
def bsslSslSetAcceptStateSpec (srvInitSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64] [i32] :=
  fun (sslPtr, credPtr, ()) m Q _ =>
    if sslPtr = 0#64 ∨ credPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.srv.hs.transcript.buffer = 0#64 then
          Q (0#32, ()) m
        else
          srvInitSpec
            (sslPtr, ssl.srv.hs.transcript.buffer, ssl.srv.hs.transcript.buffer_cap,
             ssl.srv.hs.work_buf, ssl.srv.hs.work_cap, credPtr, ()) m
            (fun (rc, ()) m1 =>
              if rc = 0#32 then
                Q (0#32, ()) m1
              else
                ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                  (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                  let hs1 := { ssl1.srv.hs with
                    hs_buf := ssl.srv.hs.hs_buf,
                    hs_buf_cap := ssl.srv.hs.hs_buf_cap,
                    read_buf := ssl.srv.hs.read_buf,
                    read_buf_cap := ssl.srv.hs.read_buf_cap }
                  let ssl2 := { ssl1 with
                    srv := { ssl1.srv with hs := hs1 },
                    mode_set := 2#8,
                    init_flight_queued := 0#8 }
                  ∀ m2, (Eq (ssl2.At sslPtr) ⋆ R1) m2 → Q (1#32, ()) m2)
            (fun _ _ _ _ => False)

/-- Direct compositional specification of `ssl_read_next_record(ssl, allow_plain, out_rlen)`:
fills 5-byte TLS record header, parses `rbody` via `sl_u16`, rejects `rbody > 16704` with
`RECORD_OVERFLOW` (`22`), else fills `5 + rbody` bytes and stores `5 + rbody` into `*out_rlen`. -/
def sslReadNextRecordSpec (ro : RoState)
    (fillSpec : Spec [i64, i64] [i32])
    (abortSpec : Spec [i64, i32, i8] [i32]) : Spec [i64, i8, i64] [i32] :=
  fun (sslPtr, allowPlain, outRlenPtr, ()) m Q _ =>
    ∃ (oldLen : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 outRlenPtr oldLen ⋆ R0) m ∧
      ∀ m0, (cell64 outRlenPtr 0#64 ⋆ R0) m0 →
        fillSpec (sslPtr, 5#64, ()) m0
          (fun (hr, ()) m1 =>
            if hr.sle 0#32 then
              Q (hr, ()) m1
            else
              ∃ (ssl : BSSL_SSL) (b0 b1 : UInt8) (R1 : Mem 64 → Prop),
                (Eq (ssl.At sslPtr) ⋆ R1) m1 ∧
                BytesReadable ro m1 (ssl.srv.hs.read_buf + 3#64) [b0, b1] ∧
                let rbody : BitVec 64 := BitVec.ofNat 64 (b0.toNat * 256 + b1.toNat)
                if 16704 < b0.toNat * 256 + b1.toNat then
                  abortSpec (sslPtr, 22#32, allowPlain, ()) m1 Q (fun _ _ _ _ => False)
                else
                  let rlen : BitVec 64 := 5#64 + rbody
                  fillSpec (sslPtr, rlen, ()) m1
                    (fun (br, ()) m2 =>
                      if br.sle 0#32 then
                        Q (br, ()) m2
                      else
                        ∃ (curOut : BitVec 64) (R2 : Mem 64 → Prop),
                          (cell64 outRlenPtr curOut ⋆ R2) m2 ∧
                          ∀ m3, (cell64 outRlenPtr rlen ⋆ R2) m3 → Q (1#32, ()) m3)
                    (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_key_update(ssl, request_type)`:
rejects null, unset mode, `in_init`, or invalid `request_type ∉ {0, 1}`, flushes pending output,
emits KeyUpdate via `sendKuSpec`, and flushes the resulting record. -/
def bsslSslKeyUpdateDirectSpec
    (flushSpec : Spec [i64] [i32])
    (sendKuSpec : Spec [i64, i8, i64, i64, i64] [i32]) : Spec [i64, i32] [i32] :=
  fun (sslPtr, reqType, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.mode_set = 0#8 ∨ sslInInitVal ssl ≠ 0#32 ∨
           reqType.slt 0#32 ∨ (1#32 : BitVec 32).slt reqType then
          Q (0#32, ()) m
        else
          ∀ m0, (Eq (({ ssl with rwstate := 0#32 }).At sslPtr) ⋆ R) m0 →
            flushSpec (sslPtr, ()) m0
              (fun (fl, ()) m1 =>
                if fl.sle 0#32 then
                  Q (0#32, ()) m1
                else
                  ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                    (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                    ∀ (klenPtr : BitVec 64) (m2 : Mem 64),
                      (cell64 klenPtr 0#64 ⋆ Eq (ssl1.At sslPtr) ⋆ R1) m2 →
                      sendKuSpec
                        (sslPtr, BitVec.setWidth 8 reqType, ssl1.write_buf,
                         klenPtr, ssl1.write_buf_cap, ()) m2
                        (fun (rc, ()) m3 =>
                          ∃ (klen : BitVec 64) (ssl3 : BSSL_SSL) (R3 : Mem 64 → Prop),
                            (cell64 klenPtr klen ⋆ Eq (ssl3.At sslPtr) ⋆ R3) m3 ∧
                            if rc ≠ 1#32 then
                              let ec := if rc.slt 0#32 then 0#32 - rc else 80#32
                              ∀ m4, (Eq (({ ssl3 with err_code := ec }).At sslPtr) ⋆ R3) m4 →
                                Q (0#32, ()) m4
                            else if klen = 0#64 then
                              ∀ m4, (Eq (ssl3.At sslPtr) ⋆ R3) m4 → Q (1#32, ()) m4
                            else
                              let ssl4 := { ssl3 with
                                write_buf_off := 0#64, write_buf_len := klen }
                              ∀ m4, (cell64 klenPtr klen ⋆ Eq (ssl4.At sslPtr) ⋆ R3) m4 →
                                flushSpec (sslPtr, ()) m4
                                  (fun (fl2, ()) m5 =>
                                    ∃ R5, (region klenPtr 8 ⋆ R5) m5 ∧
                                      ∀ m6, R5 m6 →
                                        Q (if fl2.sle 0#32 then 0#32 else 1#32, ()) m6)
                                  (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)

/-- Direct compositional specification of two-stage `bssl_ssl_shutdown(ssl)`
(`ssl/ssl_lib.cc:1016-1080`), parameterized by `flushSpec`, `closeNotifySpec`, and `readImplSpec`
(reusing proved `bsslSslInInitSpec`). Captures null/mode check, `in_init` fast path (`1`),
`quiet_shutdown` fast path (`1`), Stage 1 idempotent `close_notify` emission (`0` or `1`, `-1` on
`WANT_WRITE`/error), and Stage 2 peer `close_notify` drain (`1`, `-1` on unread app data /
`WANT_READ`). -/
def bsslSslShutdownDirectSpec
    (flushSpec : Spec [i64] [i32])
    (closeNotifySpec : Spec [i64, i64, i64, i64] [i32])
    (readImplSpec : Spec [i64] [i32]) : Spec [i64] [i32] :=
  fun (sslPtr, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.mode_set = 0#8 then
          Q (-1#32, ()) m
        else
          let ssl0 := { ssl with rwstate := 0#32 }
          if sslInInitVal ssl0 ≠ 0#32 then
            ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 → Q (1#32, ()) m0
          else if ssl0.quiet_shutdown ≠ 0#8 then
            let sslQ := { ssl0 with write_shutdown := 1#8, read_shutdown := 1#8 }
            ∀ m0, (Eq (sslQ.At sslPtr) ⋆ R) m0 → Q (1#32, ()) m0
          else if ssl0.write_shutdown ≠ 1#8 then
            if ssl0.write_shutdown = 2#8 ∨ ssl0.srv.hs.dead ≠ 0#8 then
              let ec := if ssl0.err_code = 0#32 then 80#32 else ssl0.err_code
              ∀ m0, (Eq (({ ssl0 with err_code := ec }).At sslPtr) ⋆ R) m0 → Q (-1#32, ()) m0
            else
              ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
                flushSpec (sslPtr, ()) m0
                  (fun (fl, ()) m1 =>
                    if fl.sle 0#32 then
                      Q (-1#32, ()) m1
                    else
                      ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                        (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                        let postQueue : Mem 64 → Prop := fun mq =>
                          flushSpec (sslPtr, ()) mq
                            (fun (fl2, ()) m5 =>
                              if fl2.sle 0#32 then
                                Q (-1#32, ()) m5
                              else
                                ∃ (ssl5 : BSSL_SSL) (R5 : Mem 64 → Prop),
                                  (Eq (ssl5.At sslPtr) ⋆ R5) m5 ∧
                                  ∀ m6,
                                    (Eq (({ ssl5 with write_shutdown := 1#8 }).At sslPtr) ⋆ R5) m6 →
                                    Q (if ssl5.read_shutdown = 1#8 then 1#32 else 0#32, ()) m6)
                            (fun _ _ _ _ => False)
                        if ssl1.close_notify_queued = 0#8 then
                          ∀ (cnLenPtr : BitVec 64) (m2 : Mem 64),
                            (cell64 cnLenPtr 0#64 ⋆ Eq (ssl1.At sslPtr) ⋆ R1) m2 →
                            closeNotifySpec
                              (sslPtr, ssl1.write_buf, cnLenPtr, ssl1.write_buf_cap, ()) m2
                              (fun (rc, ()) m3 =>
                                ∃ (cnLen : BitVec 64) (ssl3 : BSSL_SSL) (R3 : Mem 64 → Prop),
                                  (cell64 cnLenPtr cnLen ⋆ Eq (ssl3.At sslPtr) ⋆ R3) m3 ∧
                                  if rc ≠ 1#32 then
                                    let ec := if rc.slt 0#32 then 0#32 - rc else 80#32
                                    let sslE := { ssl3 with
                                      err_code := ec, write_shutdown := 2#8 }
                                    ∀ m4, (Eq (sslE.At sslPtr) ⋆ R3) m4 → Q (-1#32, ()) m4
                                  else
                                    let sslQ := { ssl3 with
                                      write_buf_off := 0#64, write_buf_len := cnLen,
                                      close_notify_queued := 1#8 }
                                    ∀ m4, (Eq (sslQ.At sslPtr) ⋆ R3) m4 → postQueue m4)
                              (fun _ _ _ _ => False)
                        else
                          postQueue m1)
                  (fun _ _ _ _ => False)
          else if ssl0.read_shutdown ≠ 1#8 then
            if ssl0.app_buf_off.ult ssl0.app_buf_len then
              ∀ m0, (Eq (({ ssl0 with err_code := 10#32 }).At sslPtr) ⋆ R) m0 → Q (-1#32, ()) m0
            else
              ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
                readImplSpec (sslPtr, ()) m0
                  (fun (rrc, ()) m1 =>
                    ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                      (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                      if (0#32 : BitVec 32).slt rrc then
                        ∀ m2, (Eq (({ ssl1 with err_code := 10#32 }).At sslPtr) ⋆ R1) m2 →
                          Q (-1#32, ()) m2
                      else
                        Q (if ssl1.read_shutdown = 1#8 then 1#32 else -1#32, ()) m1)
                  (fun _ _ _ _ => False)
          else
            ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 → Q (1#32, ()) m0

/-- Direct compositional specification of `ssl_abort_with_alert(ssl, alert, allow_plain)`:
emits a fatal alert via `failEmitSpec`, marks server state dead if `mode_set = 2`, flushes any
generated alert bytes, sets `err_code = alert` and both shutdown halves to `ERROR` (`2`), and
returns `-1`. -/
def sslAbortWithAlertSpec
    (failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32])
    (flushSpec : Spec [i64] [i32]) : Spec [i64, i32, i8] [i32] :=
  fun (sslPtr, alert, allowPlain, ()) m Q _ =>
    ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
      (Eq (ssl.At sslPtr) ⋆ R) m ∧
      ∀ (alenPtr : BitVec 64) (m0 : Mem 64),
        (cell64 alenPtr 0#64 ⋆ Eq (ssl.At sslPtr) ⋆ R) m0 →
        failEmitSpec
          (sslPtr, alert, ssl.write_buf, alenPtr, ssl.write_buf_cap, allowPlain, ()) m0
          (fun (_, ()) m1 =>
            ∃ (alen : BitVec 64) (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
              (cell64 alenPtr alen ⋆ Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
              let ssl1' :=
                if ssl1.mode_set = 2#8 then
                  { ssl1 with srv := { ssl1.srv with srv_state := 255#32 } }
                else ssl1
              let finish : Mem 64 → Prop := fun mf =>
                ∃ (sslf : BSSL_SSL) (Rf : Mem 64 → Prop),
                  (region alenPtr 8 ⋆ Eq (sslf.At sslPtr) ⋆ Rf) mf ∧
                  let sslEnd := { sslf with
                    err_code := alert, read_shutdown := 2#8, write_shutdown := 2#8 }
                  ∀ mEnd, (Eq (sslEnd.At sslPtr) ⋆ Rf) mEnd → Q (-1#32, ()) mEnd
              if alen = 0#64 then
                ∀ m2, (cell64 alenPtr 0#64 ⋆ Eq (ssl1'.At sslPtr) ⋆ R1) m2 → finish m2
              else
                let ssl2 := { ssl1' with write_buf_off := 0#64, write_buf_len := alen }
                ∀ m2, (cell64 alenPtr alen ⋆ Eq (ssl2.At sslPtr) ⋆ R1) m2 →
                  flushSpec (sslPtr, ()) m2 (fun (_, ()) m3 => finish m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

/-- Fuel-indexed loop invariant for `bssl_ssl_write`'s `max_send_fragment` chunking loop,
supporting arbitrary `WANT_WRITE` pauses (`unreported_bytes_written`/`pending_write_pt_len`) and
`BSSL_MODE_ENABLE_PARTIAL_WRITE`. -/
def sslWriteLoopInv
    (flushSpec : Spec [i64] [i32])
    (sendRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (sslPtr bufPtr want maxFrag : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, off, m =>
      want.ule off ∧
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        ∀ m', (Eq (({ ssl with unreported_bytes_written := 0#64 }).At sslPtr) ⋆ R) m' →
          Q (BitVec.setWidth 32 off, ()) m'
  | n + 1, off, m =>
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if want.ule off then
          ∀ m', (Eq (({ ssl with unreported_bytes_written := 0#64 }).At sslPtr) ⋆ R) m' →
            Q (BitVec.setWidth 32 off, ()) m'
        else
          let rem := want - off
          let chunk := if rem.ult maxFrag then rem else maxFrag
          ∀ (recLenPtr : BitVec 64) (m1 : Mem 64),
            (cell64 recLenPtr 0#64 ⋆ Eq (ssl.At sslPtr) ⋆ R) m1 →
            sendRecSpec
              (sslPtr, bufPtr + off, chunk, ssl.write_buf, recLenPtr, ssl.write_buf_cap, ()) m1
              (fun (src, ()) m2 =>
                ∃ (recLen : BitVec 64) (ssl2 : BSSL_SSL) (R2 : Mem 64 → Prop),
                  (cell64 recLenPtr recLen ⋆ Eq (ssl2.At sslPtr) ⋆ R2) m2 ∧
                  if src ≠ 1#32 then
                    let ec := if src.slt 0#32 then 0#32 - src else 80#32
                    let sslE := { ssl2 with
                      err_code := ec, write_shutdown := 2#8,
                      unreported_bytes_written := 0#64 }
                    ∀ m3, (Eq (sslE.At sslPtr) ⋆ R2) m3 → Q (-1#32, ()) m3
                  else
                    let sslW := { ssl2 with
                      write_buf_off := 0#64, write_buf_len := recLen,
                      pending_write_pt_len := chunk }
                    ∀ m3, (cell64 recLenPtr recLen ⋆ Eq (sslW.At sslPtr) ⋆ R2) m3 →
                      flushSpec (sslPtr, ()) m3
                        (fun (fl, ()) m4 =>
                          ∃ (ssl4 : BSSL_SSL) (R4 : Mem 64 → Prop),
                            (region recLenPtr 8 ⋆ Eq (ssl4.At sslPtr) ⋆ R4) m4 ∧
                            if fl.sle 0#32 then
                              let sslU := { ssl4 with unreported_bytes_written := off }
                              ∀ m5, (Eq (sslU.At sslPtr) ⋆ R4) m5 → Q (fl, ()) m5
                            else
                              let sslN := { ssl4 with pending_write_pt_len := 0#64 }
                              let off' := off + chunk
                              if (ssl4.mode &&& 1#32) ≠ 0#32 then
                                let sslB := { sslN with unreported_bytes_written := 0#64 }
                                ∀ m5, (Eq (sslB.At sslPtr) ⋆ R4) m5 →
                                  Q (BitVec.setWidth 32 off', ()) m5
                              else
                                ∀ m5, (Eq (sslN.At sslPtr) ⋆ R4) m5 →
                                  sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                                    Q n off' m5)
                        (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)

/-- Direct compositional specification of `bssl_ssl_write(ssl, buf, num)` (`ssl_lib.cc:948-987`),
handling null/unset-mode, invalid args, dead/shutdown, auto-handshake, `num = 0`, pending-write
resume across `WANT_WRITE`, `max_send_fragment` clamping, and chunked record emission. -/
def bsslSslWriteDirectSpec
    (doHsSpec : Spec [i64] [i32])
    (flushSpec : Spec [i64] [i32])
    (sendRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i32] [i32] :=
  fun (sslPtr, bufPtr, num, ()) m Q _ =>
    if sslPtr = 0#64 then
      Q (-1#32, ()) m
    else
      ∃ (ssl : BSSL_SSL) (R : Mem 64 → Prop),
        (Eq (ssl.At sslPtr) ⋆ R) m ∧
        if ssl.mode_set = 0#8 then
          Q (-1#32, ()) m
        else
          let ssl0 := { ssl with rwstate := 0#32 }
          if num.slt 0#32 ∨ ((0#32 : BitVec 32).slt num ∧ bufPtr = 0#64) then
            ∀ m0, (Eq (({ ssl0 with err_code := 80#32 }).At sslPtr) ⋆ R) m0 → Q (-1#32, ()) m0
          else if ssl0.srv.hs.dead ≠ 0#8 ∨ ssl0.write_shutdown ≠ 0#8 then
            let ec := if ssl0.err_code = 0#32 then 80#32 else ssl0.err_code
            ∀ m0, (Eq (({ ssl0 with err_code := ec }).At sslPtr) ⋆ R) m0 → Q (-1#32, ()) m0
          else
            let postHs : Mem 64 → Prop := fun mh =>
              if num = 0#32 then
                Q (0#32, ()) mh
              else
                flushSpec (sslPtr, ()) mh
                  (fun (fl, ()) m1 =>
                    if fl.sle 0#32 then
                      Q (fl, ()) m1
                    else
                      ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                        (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧
                        let want : BitVec 64 := BitVec.signExtend 64 num
                        let off0 : BitVec 64 := ssl1.unreported_bytes_written
                        let mf0 : BitVec 64 := BitVec.setWidth 64 ssl1.max_send_fragment
                        let maxFrag : BitVec 64 :=
                          if mf0 = 0#64 ∨ (16384#64 : BitVec 64).ult mf0 then 16384#64 else mf0
                        if ssl1.pending_write_pt_len ≠ 0#64 then
                          let off1 := off0 + ssl1.pending_write_pt_len
                          if want.ule off1 ∨ (ssl1.mode &&& 1#32) ≠ 0#32 then
                            let sslDone := { ssl1 with
                              pending_write_pt_len := 0#64, unreported_bytes_written := 0#64 }
                            ∀ m2, (Eq (sslDone.At sslPtr) ⋆ R1) m2 →
                              Q (BitVec.setWidth 32 off1, ()) m2
                          else
                            let sslCont := { ssl1 with pending_write_pt_len := 0#64 }
                            ∀ m2, (Eq (sslCont.At sslPtr) ⋆ R1) m2 →
                              ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                                Q n off1 m2
                        else
                          ∃ n, sslWriteLoopInv flushSpec sendRecSpec sslPtr bufPtr want maxFrag
                            Q n off0 m1)
                  (fun _ _ _ _ => False)
            if sslInInitVal ssl0 ≠ 0#32 then
              ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
                doHsSpec (sslPtr, ()) m0
                  (fun (hrc, ()) mh =>
                    if hrc.sle 0#32 then Q (hrc, ()) mh else postHs mh)
                  (fun _ _ _ _ => False)
            else
              ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 → postHs m0

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
