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
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Shared BoringSSL Core Specification Definitions (`Spec.Core`)

Pure shared specification foundation (`0` theorems, `0` `meta import`, `0` `Proof.*` imports,
`[P-Spec]` clean) providing:
1. Pure `C0Arr (BitVec 8) n` ↔ `List UInt8` conversions (`bytesToC0Arr`, `c0ArrZero`,
   `c0ArrToByteList`).
2. Read-only / mutable byte-slice readability (`BytesReadable`), typed cell predicates, and
   `hsStateToSpec` state refinement map.
3. Spatial separation-logic memory predicates (`CbsMem`, `CbbMem`, `BioMemState`, `AeadCtxMem`,
   `TranscriptMem`, `HsStructMem`, `HsMem`, `ServerCtxMem`) and well-formedness predicates shared
   across all `Spec/{Crypto,Ssl}/**` subsystem specification modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Pure `C0Arr` ↔ `List UInt8` Helpers & State Refinement -/

/-- Convert a byte list of length `n` into `C0Arr (BitVec 8) n`. -/
def bytesToC0Arr (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    C0Arr (BitVec 8) n :=
  ⟨bs.map UInt8.toBitVec, by simp [h]⟩

/-- Zero-filled `C0Arr (BitVec 8) n`. -/
def c0ArrZero (n : Nat) : C0Arr (BitVec 8) n :=
  bytesToC0Arr n (List.replicate n 0) List.length_replicate

/-- Extract the underlying `List UInt8` of a `C0Arr (BitVec 8) n`. -/
def c0ArrToByteList {n : Nat} (xs : C0Arr (BitVec 8) n) : List UInt8 :=
  c0ArrToBytes (c0ScalarToBytes 1 8) xs

/-- Byte slice readable from either mutable heap `m` or disjoint `.rodata` `ro.mem`. -/
def BytesReadable (ro : RoState) (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∃ R, (Eq (bs.At p) ⋆ R) m) ∨ (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-- Pure refinement map from C++0 `SSL_HANDSHAKE.{state, dead}` to `Spec.ClientHsState`. -/
def hsStateToSpec (st : BitVec 32) (dead : BitVec 8) : ClientHsState :=
  if dead ≠ 0#8 || st == 255#32 then .hsDead
  else if st == 0#32 then .readHelloRetryRequest
  else if st == 1#32 || st == 2#32 then .sendSecondClientHello
  else if st == 3#32 then .readEncryptedExtensions
  else if st == 4#32 then .readCertificateRequest
  else if st == 5#32 then .readServerCertificate
  else if st == 6#32 then .readServerCertificateVerify
  else if st == 7#32 then .readServerFinished
  else if st == 14#32 then .done
  else .hsDead

/-- Pure refinement map from C++0 `SSL_SERVER_CTX.{srv_state, hs.dead}` to `ServerHsState`. -/
def srvStateToSpec (st : BitVec 32) (dead : BitVec 8) : ServerHsState :=
  if dead ≠ 0#8 || st == 255#32 then .srvDead
  else if st == 0#32 then .srvReadClientHello
  else if st == 1#32 then .srvReadClientHelloAfterHrr
  else if st == 4#32 then .srvReadClientFinished
  else if st == 5#32 then .srvDone
  else .srvDead

/-! ## 2. Shared Spatial Memory & Well-Formedness Predicates -/

def CbsMemWf (cbs : CBS) (bs : List UInt8) : Prop :=
  cbs.len = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64

def CbsMem (cbsPtr : BitVec 64) (cbs : CBS) (bs : List UInt8) : Mem 64 → Prop :=
  Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data)

def CbbMemWf (cbb : CBB) (bufPtr : BitVec 64) (buf : List UInt8) : Prop :=
  cbb.child = 0#64 ∧ cbb.is_child = 0#8 ∧ bufPtr ≠ 0#64 ∧ buf.length < 2 ^ 64

def CbbMem (cbbPtr : BitVec 64) (cbb : CBB) (bufPtr : BitVec 64)
    (buf : List UInt8) : Mem 64 → Prop :=
  Eq (cbb.At cbbPtr) ⋆ Eq (buf.At bufPtr)

def BioMemWf (bio : BSSL_BIO_MEM) (buf : List UInt8) : Prop :=
  bio.buf ≠ 0#64 ∧ bio.cap = BitVec.ofNat 64 buf.length ∧
  bio.rd.toNat ≤ bio.wr.toNat ∧ bio.wr.toNat ≤ buf.length ∧ buf.length < 2 ^ 64

def BioMemState (bioPtr : BitVec 64) (bio : BSSL_BIO_MEM) (buf : List UInt8) : Mem 64 → Prop :=
  Eq (bio.At bioPtr) ⋆ Eq (buf.At bio.buf)

def AeadCtxMem (ctxPtr : BitVec 64) (actx : SSL_AEAD_CTX) : Mem 64 → Prop :=
  Eq (actx.At ctxPtr)

def TranscriptMemWf (tr : SSL_TRANSCRIPT) (buf : List UInt8) : Prop :=
  tr.buffer_cap = BitVec.ofNat 64 buf.length ∧ tr.buffer_len.toNat ≤ buf.length ∧
  buf.length < 2 ^ 64

def TranscriptMem (trPtr : BitVec 64) (tr : SSL_TRANSCRIPT) (buf : List UInt8) : Mem 64 → Prop :=
  Eq (tr.At trPtr) ⋆ Eq (buf.At tr.buffer)

def HsStructMem (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) : Mem 64 → Prop :=
  Eq (hs.At hsPtr)

def HsMem (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (trBuf workBuf : List UInt8) : Mem 64 → Prop :=
  Eq (hs.At hsPtr) ⋆ Eq (trBuf.At hs.transcript.buffer) ⋆ Eq (workBuf.At hs.work_buf)

def ServerCtxMem (ctxPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (trBuf workBuf certDer : List UInt8) : Mem 64 → Prop :=
  Eq (ctx.At ctxPtr) ⋆ Eq (trBuf.At ctx.hs.transcript.buffer) ⋆
    Eq (workBuf.At ctx.hs.work_buf) ⋆ Eq (certDer.At ctx.cred.cert_der)

/-- Read-only symbol getter contract (`const T *fn(void)` returning `ro.addr sym`). -/
def roSymGetterSpec (ro : RoState) (sym : Sym) : Spec [] [i64] :=
  fun () m Q _ =>
    ∃ (p : BitVec 64), ro.addr sym = some p ∧ Q (p, ()) m

end

end LeanQbe.T.Examples.BoringSsl.Spec
