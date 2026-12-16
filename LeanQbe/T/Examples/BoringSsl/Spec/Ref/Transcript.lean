/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base

/-!
# BoringSSL `SSLTranscript` & `BufferedTranscript` Reference Spec (`Spec.Ref.Transcript`)

Pure `[P-Spec]` specification of cipher-suite ID mapping (`cipherFromId?`, `cipherToId`),
`BoringTranscript` (`ssl/ssl_transcript.cc`), and `BufferedTranscript` with RFC 8446 §4.4.1
HelloRetryRequest `message_hash` replacement (`0` theorems, `0` `meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec

@[expose] public section

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref

/-! ## 1. Cipher-Suite Wire-ID Mapping -/

def cipherFromId? (id : UInt16) : Option Tls13Cipher :=
  if id == tlsCipherAes128GcmSha256 then some .aes128GcmSha256
  else if id == tlsCipherAes256GcmSha384 then some .aes256GcmSha384
  else if id == tlsCipherChaCha20Poly1305Sha256 then some .chacha20Poly1305Sha256
  else none

def cipherToId : Tls13Cipher → UInt16
  | .aes128GcmSha256 => tlsCipherAes128GcmSha256
  | .aes256GcmSha384 => tlsCipherAes256GcmSha384
  | .chacha20Poly1305Sha256 => tlsCipherChaCha20Poly1305Sha256

/-! ## 2. Upstream `SSLTranscript` (`BoringTranscript`) -/

/-- Pure specification of BoringSSL `SSLTranscript` (`ssl/ssl_transcript.cc`). -/
structure BoringTranscript where
  hashAlg? : Option Tls13Hash
  messages : List UInt8
  deriving DecidableEq, Repr

def BoringTranscript.empty : BoringTranscript :=
  ⟨none, []⟩

def BoringTranscript.initHash (t : BoringTranscript) (h : Tls13Hash) : BoringTranscript :=
  { t with hashAlg? := some h }

def BoringTranscript.update (t : BoringTranscript) (msg : List UInt8) : BoringTranscript :=
  { t with messages := t.messages ++ msg }

/-- RFC 8446 §4.4.1 / `SSLTranscript::UpdateForHelloRetryRequest` (`ssl_transcript.cc:121-139`). -/
def BoringTranscript.updateForHrr (t : BoringTranscript) : Option BoringTranscript :=
  match t.hashAlg? with
  | none => none
  | some h =>
    let oldHash := h.hash t.messages
    let hdr : List UInt8 := [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen]
    some { hashAlg? := some h, messages := hdr ++ oldHash }

def BoringTranscript.getHash (t : BoringTranscript) : Option (List UInt8) :=
  t.hashAlg?.map fun h => h.hash t.messages

/-! ## 3. Buffered `SSL_TRANSCRIPT` (`BufferedTranscript`) -/

/-- Buffered representation matching `SSL_TRANSCRIPT` (`buffer` before `InitHash`, streaming
`hashedMsgs` once `md?` is bound, and sticky `err`). -/
structure BufferedTranscript where
  md? : Option Tls13Hash
  err : Bool
  buffer : List UInt8
  bufferCap : Nat
  hashedMsgs : List UInt8
  deriving DecidableEq, Repr

def BufferedTranscript.init (cap : Nat) : BufferedTranscript :=
  { md? := none, err := false, buffer := [], bufferCap := cap, hashedMsgs := [] }

def BufferedTranscript.toBoring (t : BufferedTranscript) : BoringTranscript :=
  { hashAlg? := t.md?, messages := t.hashedMsgs ++ t.buffer }

def BufferedTranscript.update (t : BufferedTranscript) (msg : List UInt8) :
    Bool × BufferedTranscript :=
  if t.err then (false, t)
  else match t.md? with
  | some _ => (true, { t with hashedMsgs := t.hashedMsgs ++ msg })
  | none =>
    if msg.length > t.bufferCap - t.buffer.length then
      (false, { t with err := true })
    else
      (true, { t with buffer := t.buffer ++ msg })

def BufferedTranscript.initHash (t : BufferedTranscript) (cid : UInt16) :
    Bool × BufferedTranscript :=
  if t.err || t.md?.isSome then (false, t)
  else match cipherFromId? cid with
  | none => (false, t)
  | some c =>
    (true, { t with
      md? := some c.hash
      hashedMsgs := t.buffer
      buffer := [] })

def BufferedTranscript.getHash (t : BufferedTranscript) : Option (List UInt8) :=
  if t.err then none
  else t.md?.map fun h => h.hash t.hashedMsgs

def BufferedTranscript.updateForHrr (t : BufferedTranscript) : Bool × BufferedTranscript :=
  if t.err then (false, t)
  else match t.md? with
  | none => (false, t)
  | some h =>
    let oldHash := h.hash t.hashedMsgs
    let hdr : List UInt8 := [tls3MtMessageHash, 0x00, 0x00, UInt8.ofNat h.digestLen]
    (true, { t with hashedMsgs := hdr ++ oldHash, buffer := [] })

end

end LeanQbe.T.Examples.BoringSsl.Spec
