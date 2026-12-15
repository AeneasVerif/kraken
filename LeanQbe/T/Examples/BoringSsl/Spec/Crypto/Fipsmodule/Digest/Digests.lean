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
public import LeanQbe.T.Examples.Crypto.Sha256.Spec
public import LeanQbe.T.Examples.Crypto.Sha384.Spec
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Src.Header

/-!
# Canonical Specifications for BoringSSL `EVP_MD` Digests (`Spec.Crypto.Fipsmodule.Digest.Digests`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `8` C++0 functions in `Src/Crypto/Fipsmodule/Digest/Digests.lean` (upstream
`crypto/fipsmodule/digest/digests.cc.inc`, `sha256.cc.inc`, `sha512.cc.inc`):
1. Exact live digest context predicates `BsslSha256CtxMem` (`112` B `SHA256_CTX`),
   `BsslSha384CtxMem` (`208` B `SHA512_CTX`), and `EVP_MD_CTX.u.md_data[240]` inline wrappers
   (`EvpMdSha256DataMem`, `EvpMdSha384DataMem`) tying inline bytes to `Sha256.Spec` / `Sha384.Spec`.
2. Canonical `: Spec` contracts for `bssl_md_sha256_{init,update,final}`,
   `bssl_md_sha384_{init,update,final}`, `bssl_evp_sha256`, and `bssl_evp_sha384` — supporting
   `len = 0` (`NULL + 0`) early return, RAM & `.rodata` input reads, uninitialized output `region`s,
   and full context zeroization on `final`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src

/-! ## 1. Streaming `SHA256_CTX` / `SHA512_CTX` & `EVP_MD_CTX.md_data[240]` Predicates -/

/-- Exact byte size of `SHA256_CTX` (`112` B). -/
def bsslSha256CtxBytes : Nat := 112

/-- Exact byte size of `SHA512_CTX` (`208` B). -/
def bsslSha512CtxBytes : Nat := 208

/-- Exact byte size of inline `EVP_MD_CTX.u.md_data[240]` (`240` B). -/
def bsslEvpMdDataBytes : Nat := 240

/-- Packed little-endian `u64` metadata word at `SHA512_CTX + 64`:
`num : u16 | (md_len : u16) << 16 | (bytes_so_far_high : u32) << 32`. -/
def packSha512CtxMeta (num mdLen high : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (num % 65536) |||
    (BitVec.ofNat 64 (mdLen % 65536) <<< 16) |||
    (BitVec.ofNat 64 (high % 2 ^ 32) <<< 32)

/-- Streaming SHA-384 chaining state after compressing all full `128`-byte blocks of `acc`. -/
def sha384Chain (acc : List UInt8) : Sha384.Spec.State512 :=
  Sha384.Spec.sha512CompressBlocks (acc.length / 128) Sha384.Spec.initState384 acc 0

/-- Trailing `< 128`-byte buffered tail of `acc` for streaming SHA-384. -/
def sha384Tail (acc : List UInt8) : List UInt8 :=
  acc.drop (128 * (acc.length / 128))

/-- Exact `112`-byte live BoringSSL `SHA256_CTX` memory predicate relating bytes at `rawCtx`
to `Sha256.Spec` / `HmacHkdf` streaming state for accumulated message `acc`. -/
def BsslSha256CtxMem (acc : List UInt8) (rawCtx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 64
  let bits := acc.length * 8
  array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
  cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 bits) ⋆
  cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (bits / 2 ^ 32)) ⋆
  Eq ((HmacHkdf.sha256Tail acc).At (rawCtx + 40#64)) ⋆
  region (rawCtx + 40#64 + BitVec.ofNat 64 r) (64 - r) ⋆
  cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
  cell (t := i32) (rawCtx + 108#64) 32#32

/-- Exact `208`-byte live BoringSSL `SHA512_CTX` (SHA-384) memory predicate relating bytes at
`rawCtx` to `Sha384.Spec` streaming state for accumulated message `acc`. -/
def BsslSha384CtxMem (acc : List UInt8) (rawCtx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 128
  let metaW := packSha512CtxMeta r 48 (acc.length / 2 ^ 64)
  let lowW := BitVec.ofNat 64 acc.length
  array64 rawCtx (sha384Chain acc).toList ⋆
  array64 (rawCtx + 64#64) [metaW, lowW] ⋆
  Eq ((sha384Tail acc).At (rawCtx + 80#64)) ⋆
  region (rawCtx + 80#64 + BitVec.ofNat 64 r) (128 - r)

/-- Full `240`-byte `EVP_MD_CTX.u.md_data[240]` inline representation for SHA-256 (`112` B live
`SHA256_CTX` prefix + `128` B trailing inline padding). -/
def EvpMdSha256DataMem (acc : List UInt8) (mdData : BitVec 64) : Mem 64 → Prop :=
  BsslSha256CtxMem acc mdData ⋆ region (mdData + 112#64) 128

/-- Full `240`-byte `EVP_MD_CTX.u.md_data[240]` inline representation for SHA-384 (`208` B live
`SHA512_CTX` prefix + `32` B trailing inline padding). -/
def EvpMdSha384DataMem (acc : List UInt8) (mdData : BitVec 64) : Mem 64 → Prop :=
  BsslSha384CtxMem acc mdData ⋆ region (mdData + 208#64) 32

/-- Read-only byte slice readable from frame `R` (disjoint from mutated context) or disjoint
`.rodata` `ro.mem` (implies `BytesReadable ro m p bs`). -/
def DigestFrameBytesReadable (ro : RoState) (m : Mem 64) (R : Mem 64 → Prop)
    (p : BitVec 64) (bs : List UInt8) : Prop :=
  (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
  (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)

/-! ## 2. Canonical `EVP_MD` Digest Function Specifications (`8` functions) -/

/-- Specification of `bssl_md_sha256_init(raw_ctx)` (`digests.cc.inc:99-115`):
zeroes `112` B at `rawCtx`, loads SHA-256 IV into `h[0..7]`, and sets `md_len := 32`,
establishing `BsslSha256CtxMem [] rawCtx`. -/
def bsslMdSha256InitSpec : Spec [i64] [] :=
  fun (rawCtx, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region rawCtx bsslSha256CtxBytes ⋆ R) m ∧
      ∀ m', (BsslSha256CtxMem [] rawCtx ⋆ R) m' → Q () m'

/-- Specification of `bssl_md_sha256_update(raw_ctx, data, len)` (`sha256.cc.inc:110-190`):
- `len = 0#64`: returns immediately with `m` untouched (permits `NULL + 0` for `rawCtx` / `data`);
- `len ≠ 0#64`: hashes `data[0..len)` (RAM in frame `R` or `.rodata`) into `BsslSha256CtxMem`,
  advancing accumulated stream `acc` to `acc ++ dataBs` and scrubbing stack `kbuf`/`wbuf`. -/
def bsslMdSha256UpdateSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (rawCtx, dataPtr, len, ()) m Q _ =>
    if len = 0#64 then
      Q () m
    else
      ∃ (acc dataBs : List UInt8) (R : Mem 64 → Prop),
        dataBs.length = len.toNat ∧
        (acc.length + dataBs.length) * 8 < 2 ^ 64 ∧
        (BsslSha256CtxMem acc rawCtx ⋆ R) m ∧
        DigestFrameBytesReadable ro m R dataPtr dataBs ∧
        ∀ m', (BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆ R) m' → Q () m'

/-- Specification of `bssl_md_sha256_final(out32, raw_ctx)` (`sha256.cc.inc:110-220`):
finalizes `BsslSha256CtxMem acc rawCtx`, writes exact `Sha256.sha256Digest acc` into uninitialized
`region out32 32`, zeroes all `112` B of `rawCtx`, and scrubs stack `kbuf`/`wbuf`. -/
def bsslMdSha256FinalSpec : Spec [i64, i64] [] :=
  fun (out32, rawCtx, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop),
      acc.length * 8 < 2 ^ 64 ∧
      (region out32 32 ⋆ BsslSha256CtxMem acc rawCtx ⋆ R) m ∧
      ∀ m',
        (Eq ((Sha256.sha256Digest acc).At out32) ⋆
          Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At rawCtx) ⋆ R) m' →
        Q () m'

/-- Specification of `bssl_md_sha384_init(raw_ctx)` (`digests.cc.inc:124-140`):
initializes `208`-byte `SHA512_CTX` for SHA-384, establishing `BsslSha384CtxMem [] rawCtx`. -/
def bsslMdSha384InitSpec : Spec [i64] [] :=
  fun (rawCtx, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region rawCtx bsslSha512CtxBytes ⋆ R) m ∧
      ∀ m', (BsslSha384CtxMem [] rawCtx ⋆ R) m' → Q () m'

/-- Specification of `bssl_md_sha384_update(raw_ctx, data, len)` (`sha512.cc.inc:145-185`):
- `len = 0#64`: returns immediately with `m` untouched (permits `NULL + 0` for `rawCtx` / `data`);
- `len ≠ 0#64`: hashes `data[0..len)` (RAM in frame `R` or `.rodata`) into `BsslSha384CtxMem`,
  advancing accumulated stream `acc` to `acc ++ dataBs` and scrubbing stack `kbuf`/`wbuf`. -/
def bsslMdSha384UpdateSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (rawCtx, dataPtr, len, ()) m Q _ =>
    if len = 0#64 then
      Q () m
    else
      ∃ (acc dataBs : List UInt8) (R : Mem 64 → Prop),
        dataBs.length = len.toNat ∧
        acc.length + dataBs.length < 2 ^ 96 ∧
        (BsslSha384CtxMem acc rawCtx ⋆ R) m ∧
        DigestFrameBytesReadable ro m R dataPtr dataBs ∧
        ∀ m', (BsslSha384CtxMem (acc ++ dataBs) rawCtx ⋆ R) m' → Q () m'

/-- Specification of `bssl_md_sha384_final(out48, raw_ctx)` (`sha512.cc.inc:145-220`):
finalizes `BsslSha384CtxMem acc rawCtx`, writes exact `Sha384.Spec.sha384 acc` into uninitialized
`region out48 48`, zeroes all `208` B of `rawCtx`, and scrubs stack `kbuf`/`wbuf`. -/
def bsslMdSha384FinalSpec : Spec [i64, i64] [] :=
  fun (out48, rawCtx, ()) m Q _ =>
    ∃ (acc : List UInt8) (R : Mem 64 → Prop),
      acc.length < 2 ^ 96 ∧
      (region out48 48 ⋆ BsslSha384CtxMem acc rawCtx ⋆ R) m ∧
      ∀ m',
        (Eq ((Sha384.Spec.sha384 acc).At out48) ⋆
          Eq ((List.replicate bsslSha512CtxBytes (0 : UInt8)).At rawCtx) ⋆ R) m' →
        Q () m'

/-- Specification of `bssl_evp_sha256()` (`digests.cc.inc:99-115`): returns `.data.rel.ro`
address of `k_evp_sha256`. -/
def bsslEvpSha256Spec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_evp_sha256__ro_bytes"

/-- Specification of `bssl_evp_sha384()` (`digests.cc.inc:124-140`): returns `.data.rel.ro`
address of `k_evp_sha384`. -/
def bsslEvpSha384Spec (ro : RoState) : Spec [] [i64] :=
  roSymGetterSpec ro "k_evp_sha384__ro_bytes"

/-! ## 3. Canonical `SpecEntry` Table (`Src/Crypto/Fipsmodule/Digest/Digests.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `8` functions in `Src.Crypto.Fipsmodule.Digest.Digests`
1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"bssl_md_sha256_init", [i64], [], bsslMdSha256InitSpec, true⟩
  , ⟨"bssl_md_sha256_update", [i64, i64, i64], [], bsslMdSha256UpdateSpec ro, true⟩
  , ⟨"bssl_md_sha256_final", [i64, i64], [], bsslMdSha256FinalSpec, true⟩
  , ⟨"bssl_md_sha384_init", [i64], [], bsslMdSha384InitSpec, true⟩
  , ⟨"bssl_md_sha384_update", [i64, i64, i64], [], bsslMdSha384UpdateSpec ro, true⟩
  , ⟨"bssl_md_sha384_final", [i64, i64], [], bsslMdSha384FinalSpec, true⟩
  , ⟨"bssl_evp_sha256", [], [i64], bsslEvpSha256Spec ro, true⟩
  , ⟨"bssl_evp_sha384", [], [i64], bsslEvpSha384Spec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
