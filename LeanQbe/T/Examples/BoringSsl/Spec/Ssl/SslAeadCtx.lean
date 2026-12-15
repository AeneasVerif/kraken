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
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# BoringSSL `SSL_AEAD_CTX` Interface Specifications (`Spec.Ssl.SslAeadCtx`)

Pure `[P-Spec]` functional specifications (`0` theorems, `0` `meta import`, `0` `Proof*` imports)
for the `5` C++0 functions in `Src.Ssl.SslAeadCtx` (upstream `ssl/ssl_aead_ctx.cc`):
1. Canonical `SSL_AEAD_CTX` invariant `SslAeadCtxInv` and spatial wrapper `SslAeadCtxMem` tying
   `ctx.aead`, `ctx.state` (`AeadStateMem`), `fixed_nonce`, `seq`, `cipher_id`, `secret_len`,
   `fixed_nonce_len`, `variable_nonce_len`, `xor_fixed_nonce`, and `ctx.tag_len` to TLS 1.3
   `(Tls13Cipher, Tls13TrafficKeys, UInt64)`.
2. Canonical `: Spec` contracts for `rec_zero_aead_ctx`, `rec_buffers_alias`,
   `bssl_aead_ctx_init` (deterministic!), `bssl_aead_ctx_cleanup` (`ro`-aware, preserving `ro.mem`
   vtable check when `aead ≠ 0` and zeroing all sensitive fields), and `rec_build_nonce`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. `EVP_AEAD` Symbols, Key-State Layout, & Canonical `SslAeadCtxInv` -/

/-- `.data.rel.ro` symbol name of the `EVP_AEAD` vtable for TLS 1.3 cipher suite `c`. -/
def evpAeadSym : Tls13Cipher → Sym
  | .aes128GcmSha256 => "k_aead_aes_128_gcm__ro_bytes"
  | .aes256GcmSha384 => "k_aead_aes_256_gcm__ro_bytes"
  | .chacha20Poly1305Sha256 => "k_aead_chacha20_poly1305__ro_bytes"

/-- `ro.mem` maps a valid `72`-byte `EVP_AEAD` vtable at `aeadPtr`. -/
def EvpAeadVtableRo (ro : RoState) (aeadPtr : BitVec 64) : Prop :=
  ∃ (aead : EVP_AEAD) (R_ro : Mem 64 → Prop), (Eq (aead.At aeadPtr) ⋆ R_ro) ro.mem

/-- `.data.rel.ro` `EVP_AEAD` vtable presence for cipher suite `c` in `ro`. -/
def EvpAeadCipherRo (ro : RoState) (c : Tls13Cipher) : Prop :=
  ∃ (aeadPtr : BitVec 64),
    ro.addr (evpAeadSym c) = some aeadPtr ∧ aeadPtr ≠ 0#64 ∧ EvpAeadVtableRo ro aeadPtr

/-- All three TLS 1.3 `.data.rel.ro` `EVP_AEAD` vtables present in `ro`. -/
def EvpAeadRo (ro : RoState) : Prop :=
  EvpAeadCipherRo ro .aes128GcmSha256 ∧
  EvpAeadCipherRo ro .aes256GcmSha384 ∧
  EvpAeadCipherRo ro .chacha20Poly1305Sha256

/-- Zero-filled `C0Arr (BitVec 64) n`. -/
def zeroArrU64 (n : Nat) : C0Arr (BitVec 64) n :=
  ⟨List.replicate n 0#64, List.length_replicate⟩

/-- Exact `560`-byte serialization of `EVP_AEAD_CTX.state` initialized by `aead_key_init` for
key bytes `key` (`key.length ∈ {16, 32}`, `tag_len = 16`). -/
def aeadStateBytes (key : List UInt8) : List UInt8 :=
  key ++ List.replicate (32 - key.length) 0 ++
    Int.toBytes 8 (BitVec.ofNat 64 key.length).toInt ++
    Int.toBytes 8 (16#64 : BitVec 64).toInt ++
    List.replicate 512 0

/-- `C0Arr (BitVec 64) 70` view of `aeadStateBytes key`. -/
def aeadStateWords (key : List UInt8) : C0Arr (BitVec 64) 70 :=
  c0ArrFromBytes (c0ScalarFromBytes 64) 8 70 (aeadStateBytes key)

/-- Separation-logic predicate for `EVP_AEAD_CTX.state` (`560` B) holding `key` and `tag_len = 16`.
-/
def AeadStateMem (key : List UInt8) (rawCtx : BitVec 64) : Mem 64 → Prop :=
  Eq (key.At rawCtx) ⋆
  Eq ((List.replicate (32 - key.length) 0).At (rawCtx + BitVec.ofNat 64 key.length)) ⋆
  cell64 (rawCtx + 32#64) (BitVec.ofNat 64 key.length) ⋆
  cell64 (rawCtx + 40#64) 16#64 ⋆
  Eq ((List.replicate 512 0).At (rawCtx + 48#64))

/-- Zeroed `SSL_AEAD_CTX` retaining the `7` unreachable alignment padding bytes `ctx._pad0`. -/
def zeroSslAeadCtx (pad : BitVec 56) : SSL_AEAD_CTX :=
  { cipher_id := 0#16
    version := 0#16
    secret_len := 0#8
    fixed_nonce_len := 0#8
    variable_nonce_len := 0#8
    xor_fixed_nonce := 0#8
    seq := 0#64
    ctx := { aead := 0#64, state := zeroArrU64 70, tag_len := 0#8, _pad0 := pad }
    fixed_nonce := c0ArrZero 12
    _pad0 := 0#32 }

/-- Canonical invariant tying a live `SSL_AEAD_CTX` to its TLS 1.3 cipher suite `c`, traffic
keys `keys` (`key` in `ctx.state`, `iv` in `fixed_nonce`), sequence counter `seq`, and
`.data.rel.ro` `EVP_AEAD*` vtable pointer `ctx.aead` in `ro`. -/
def SslAeadCtxInv (ro : RoState) (actx : SSL_AEAD_CTX)
    (c : Tls13Cipher) (keys : Tls13TrafficKeys) (seq : UInt64) : Prop :=
  keys.key.length = c.keyLen ∧
  keys.iv.length = 12 ∧
  ro.addr (evpAeadSym c) = some actx.ctx.aead ∧
  actx.ctx.aead ≠ 0#64 ∧
  actx.cipher_id = (cipherToId c).toBitVec ∧
  actx.version = 0x0304#16 ∧
  actx.secret_len = BitVec.ofNat 8 c.keyLen ∧
  actx.fixed_nonce_len = 12#8 ∧
  actx.variable_nonce_len = 8#8 ∧
  actx.xor_fixed_nonce = 1#8 ∧
  actx.seq = seq.toBitVec ∧
  actx.ctx.tag_len = 16#8 ∧
  c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state = aeadStateBytes keys.key ∧
  c0ArrToByteList actx.fixed_nonce = keys.iv

/-- Spatial predicate for `SSL_AEAD_CTX` at `actxPtr`: either zeroed (`none`) or live satisfying
`SslAeadCtxInv ro actx c keys seq` (`some (c, keys, seq)`). -/
def SslAeadCtxMem (ro : RoState) (actxPtr : BitVec 64)
    (st? : Option (Tls13Cipher × Tls13TrafficKeys × UInt64)) : Mem 64 → Prop :=
  fun m =>
    ∃ actx : SSL_AEAD_CTX,
      Eq (actx.At actxPtr) m ∧
      match st? with
      | none => ∃ pad : BitVec 56, actx = zeroSslAeadCtx pad
      | some (c, keys, seq) => SslAeadCtxInv ro actx c keys seq

/-- Overflow-safe half-open interval overlap predicate matching `rec_buffers_alias`. -/
def recBuffersAlias (a aLen b bLen : BitVec 64) : Bool :=
  if aLen == 0#64 || bLen == 0#64 then false
  else if a == b then true
  else if a.ult b then (b - a).ult aLen
  else (a - b).ult bLen

/-- Read-only byte slice readable from either frame `R` (disjoint from mutated destination) or
disjoint `.rodata` `ro.mem`. -/
def FrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-! ## 2. Canonical `SSL_AEAD_CTX` Specifications (`5` C++0 Functions) -/

/-- Specification of `rec_zero_aead_ctx(actx)` (`ssl_aead_ctx.cc:30-45`): zeroes every field of
`SSL_AEAD_CTX` (including `ctx.state[70]` and `fixed_nonce[12]`) while preserving the `7`
unreachable alignment padding bytes `actx.ctx._pad0`. -/
def recZeroAeadCtxSpec : Spec [i64] [] :=
  fun (actxPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ R) m ∧
      ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m' → Q () m'

/-- Specification of `rec_buffers_alias(a, a_len, b, b_len)` (`crypto/internal.h:186-195`):
pure overflow-safe interval overlap check, returning `1#32` iff `[a, a+a_len)` and `[b, b+b_len)`
overlap (and `0#32` whenever either length is `0`). -/
def recBuffersAliasSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (a, aLen, b, bLen, ()) m Q _ =>
    Q (if recBuffersAlias a aLen b bLen then 1#32 else 0#32, ()) m

/-- Deterministic specification of `bssl_aead_ctx_init(actx, cipher_id, key, key_len, iv, iv_len)`
(`ssl_aead_ctx.cc:50-136`):
- null pointers or `iv_len ≠ 12`: returns `0#32` without touching memory;
- invalid `cipher_id ∉ {0x1301, 0x1302, 0x1303}`: zeroes `actx` and returns `0#32` (no `key`/`iv`/
  `.rodata` requirements);
- mismatched `key_len ≠ c.keyLen`: zeroes `actx` and returns `0#32` (no `key`/`iv` read);
- valid `(c, key, iv)`: deterministically returns `1#32` with `SslAeadCtxInv ro actx' c ⟨keyBs,
  ivBs⟩ 0` (`ctx.aead`, `AeadStateMem keyBs`, `fixed_nonce = ivBs`, `seq = 0`, `tag_len = 16`). -/
def bsslAeadCtxInitSpec (ro : RoState) : Spec [i64, i16, i64, i64, i64, i64] [i32] :=
  fun (actxPtr, cipherId, keyPtr, keyLen, ivPtr, ivLen, ()) m Q _ =>
    if actxPtr = 0#64 ∨ keyPtr = 0#64 ∨ ivPtr = 0#64 ∨ ivLen ≠ 12#64 then
      Q (0#32, ()) m
    else
      ∃ (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop),
        (Eq (actx.At actxPtr) ⋆ R) m ∧
        match cipherFromId? (UInt16.ofBitVec cipherId) with
        | none =>
          ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m' → Q (0#32, ()) m'
        | some c =>
          m.inter ro.mem = ∅ ∧ EvpAeadCipherRo ro c ∧
          if keyLen.toNat ≠ c.keyLen then
            ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m' → Q (0#32, ()) m'
          else
            ∃ (keyBs ivBs : List UInt8),
              keyBs.length = c.keyLen ∧ ivBs.length = 12 ∧
              FrameBytesReadable ro m R keyPtr keyBs ∧
              FrameBytesReadable ro m R ivPtr ivBs ∧
              ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
                SslAeadCtxInv ro actx' c ⟨keyBs, ivBs⟩ 0 →
                actx'.ctx._pad0 = actx.ctx._pad0 →
                actx'._pad0 = 0#32 →
                (Eq (actx'.At actxPtr) ⋆ R) m' →
                Q (1#32, ()) m'

/-- `ro`-aware specification of `bssl_aead_ctx_cleanup(actx)` (`ssl_aead_ctx.cc:38-40`):
when `actx.ctx.aead ≠ 0#64`, requires `m.inter ro.mem = ∅` and `EvpAeadVtableRo ro actx.ctx.aead`
to dispatch `.callInd aead->cleanup`, then zeroes every sensitive field to
`zeroSslAeadCtx actx.ctx._pad0` (preserving `ctx._pad0`). -/
def bsslAeadCtxCleanupSpec (ro : RoState) : Spec [i64] [] :=
  fun (actxPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop),
      (Eq (actx.At actxPtr) ⋆ R) m ∧
      (actx.ctx.aead ≠ 0#64 → m.inter ro.mem = ∅ ∧ EvpAeadVtableRo ro actx.ctx.aead) ∧
      ∀ m', (Eq ((zeroSslAeadCtx actx.ctx._pad0).At actxPtr) ⋆ R) m' → Q () m'

/-- Specification of `rec_build_nonce(nonce12, fixed12, seq)` (`ssl_aead_ctx.cc:200-225`):
supports both disjoint (`region noncePtr 12` + `FrameBytesReadable` RAM/`.rodata`) and in-place
(`noncePtr = fixedPtr`) construction of `Tls13.tls13RecordNonce fixedBs seq`. -/
def recBuildNonceSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (noncePtr, fixedPtr, seq, ()) m Q _ =>
    ∃ (fixedBs : List UInt8) (R : Mem 64 → Prop),
      fixedBs.length = 12 ∧
      ((noncePtr = fixedPtr ∧ (Eq (fixedBs.At noncePtr) ⋆ R) m) ∨
       ((region noncePtr 12 ⋆ R) m ∧ FrameBytesReadable ro m R fixedPtr fixedBs)) ∧
      ∀ m',
        (Eq ((Tls13.tls13RecordNonce fixedBs (UInt64.ofBitVec seq)).At noncePtr) ⋆ R) m' →
        Q () m'

end

end LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
