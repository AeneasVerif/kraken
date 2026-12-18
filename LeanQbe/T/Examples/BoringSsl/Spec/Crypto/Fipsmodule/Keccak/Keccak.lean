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
public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
public import LeanQbe.T.Examples.BoringSsl.Spec.Core

/-!
# Canonical Specifications for BoringSSL Keccak-f[1600] & FIPS 202 (`Spec.Crypto.Fipsmodule.Keccak`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `12` C++0 functions in `Src/Crypto/Fipsmodule/Keccak/Keccak.lean` (upstream
`crypto/fipsmodule/keccak/keccak.cc.inc`):
1. Exact `.rodata` table layout predicate `KeccakRoMem` (`k_keccak_rc`, `k_keccak_pi_idx`,
   `k_keccak_rho_rot`).
2. Pure streaming absorb/squeeze model (`keccakStreamAbsorbState`, `keccakFinalizeState`,
   `keccakSqueezeStream`) tied directly to `Ref.MlKem768.{keccakF1600, keccakSponge}`.
3. Exact `240`-byte `BSSL_KECCAK_CTX` spatial predicates (`BsslKeccakCtxRawMem`,
   `BsslKeccakAbsorbCtxMem`, `BsslKeccakSqueezeCtxMem`).
4. Canonical `: Spec` contracts for all `12` Keccak functions (`keccak_rotl64`,
   `bssl_keccak_f1600`, `bssl_keccak_init`, `keccak_xor_bytes`, `keccak_read_bytes`,
   `bssl_keccak_absorb`, `keccak_finalize`, `bssl_keccak_squeeze`, `bssl_keccak_oneshot`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Spec

/-! ## 1. Pure Keccak Configuration, `.rodata` Bytes, & Streaming Sponge Model -/

/-- Exact byte size of `BSSL_KECCAK_CTX` (`240` B, matching `BORINGSSL_keccak_st`). -/
def bsslKeccakCtxBytes : Nat := 240

/-- Valid Keccak config IDs: `0` SHA3-256, `1` SHA3-384, `2` SHA3-512, `3` SHAKE128, `4` SHAKE256.
-/
def keccakConfigValid (cfg : Nat) : Bool := cfg < 5

/-- Sponge rate in bytes (`200 - capacity_bytes`) for config `cfg`. -/
def keccakRateBytes : Nat → Nat
  | 0 => 136
  | 1 => 104
  | 2 => 72
  | 3 => 168
  | 4 => 136
  | _ => 0

/-- Fixed required output length (`0` for XOFs `SHAKE128`/`SHAKE256`). -/
def keccakReqOutLen : Nat → Nat
  | 0 => 32
  | 1 => 48
  | 2 => 64
  | _ => 0

/-- FIPS 202 domain-separation byte (`0x1f` for SHAKE, `0x06` for SHA-3). -/
def keccakDomainSep (cfg : Nat) : UInt8 :=
  if cfg == 3 || cfg == 4 then 0x1f else 0x06

/-- Convert `List (BitVec 64)` ↔ `Ref.MlKem768.KeccakState`. -/
def bv64ToU64List (st : List (BitVec 64)) : KeccakState :=
  st.map UInt64.ofBitVec

def u64ToBv64List (st : KeccakState) : List (BitVec 64) :=
  st.map UInt64.toBitVec

/-- `Keccak-f[1600]` lifted directly to `List (BitVec 64)`. -/
def keccakF1600Bv (st : List (BitVec 64)) : List (BitVec 64) :=
  u64ToBv64List (keccakF1600 (bv64ToU64List st))

/-- Apply `keccakF1600Bv` `n` times. -/
def keccakIterF1600 : Nat → List (BitVec 64) → List (BitVec 64)
  | 0, st => st
  | n + 1, st => keccakIterF1600 n (keccakF1600Bv st)

/-- XOR one byte `b` into lane `pos / 8` at bit shift `(pos % 8) * 8`. -/
def keccakXorByteAt (st : List (BitVec 64)) (pos : Nat) (b : UInt8) : List (BitVec 64) :=
  let lane := pos / 8
  let shift := (pos % 8) * 8
  st.set lane (st.getD lane 0#64 ^^^ (BitVec.ofNat 64 b.toNat <<< shift))

/-- XOR byte slice `bs` into `st` starting at byte offset `off` (matches `keccak_xor_bytes`). -/
def keccakXorBytes (st : List (BitVec 64)) (off : Nat) (bs : List UInt8) : List (BitVec 64) :=
  (List.range bs.length).foldl (fun acc i => keccakXorByteAt acc (off + i) (bs.getD i 0)) st

/-- Extract `n` bytes from `st` starting at byte offset `off` (matches `keccak_read_bytes`). -/
def keccakReadBytes (st : List (BitVec 64)) (off n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    let pos := off + i
    let lane := pos / 8
    let shift := (pos % 8) * 8
    UInt8.ofNat (((st.getD lane 0#64 >>> shift) &&& 0xff#64).toNat)

/-- Process full `rate`-byte blocks from `bs`, bounded structurally by `fuel`. -/
def keccakAbsorbBlocksAux (rate : Nat) : Nat → List (BitVec 64) → List UInt8 → List (BitVec 64)
  | 0, st, _ => st
  | fuel + 1, st, bs =>
    if bs.length < rate then st
    else keccakAbsorbBlocksAux rate fuel (keccakF1600Bv (keccakXorBytes st 0 (bs.take rate)))
      (bs.drop rate)

/-- Streaming absorb state after absorbing message `acc` at `rate` bytes per block:
all full `rate`-byte blocks are XORed and permuted, and the trailing `acc.length % rate`
bytes are XORed into `state[0..off)` awaiting more input or finalization. -/
def keccakStreamAbsorbState (rate : Nat) (acc : List UInt8) : List (BitVec 64) :=
  let fullBlocks := acc.length / rate
  let afterFull := keccakAbsorbBlocksAux rate fullBlocks (List.replicate 25 0#64) acc
  let tail := acc.drop (fullBlocks * rate)
  keccakXorBytes afterFull 0 tail

/-- State immediately after `keccak_finalize` (`pad10*1` + `Keccak-f[1600]`). -/
def keccakFinalizeState (cfg : Nat) (acc : List UInt8) : List (BitVec 64) :=
  let rate := keccakRateBytes cfg
  let st0 := keccakStreamAbsorbState rate acc
  let off := acc.length % rate
  let st1 := keccakXorByteAt st0 off (keccakDomainSep cfg)
  let st2 := keccakXorByteAt st1 (rate - 1) 0x80
  keccakF1600Bv st2

/-- Number of post-finalize permutations already executed after squeezing `squeezed` bytes. -/
def keccakSqueezePerms (rate squeezed : Nat) : Nat :=
  if squeezed == 0 then 0 else (squeezed - 1) / rate

/-- Current `squeeze_offset ∈ [0..rate]` after squeezing `squeezed` bytes. -/
def keccakSqueezeOff (rate squeezed : Nat) : Nat :=
  if squeezed == 0 then 0 else (squeezed - 1) % rate + 1

/-- Squeeze `numBlocks` blocks of `rate` bytes from finalized state `st`. -/
def keccakSqueezeBlocksBv (rate : Nat) : Nat → List (BitVec 64) → List UInt8
  | 0, _ => []
  | n + 1, st => keccakReadBytes st 0 rate ++ keccakSqueezeBlocksBv rate n (keccakF1600Bv st)

/-- First `totalLen` bytes of the FIPS 202 squeeze stream for `(cfg, acc)`. -/
def keccakSqueezeStream (cfg : Nat) (acc : List UInt8) (totalLen : Nat) : List UInt8 :=
  let rate := keccakRateBytes cfg
  let stFin := keccakFinalizeState cfg acc
  let numBlocks := (totalLen + rate - 1) / rate
  (keccakSqueezeBlocksBv rate numBlocks stFin).take totalLen

/-- Exact `.rodata` bytes of `k_keccak_rc[24]` (`192` B little-endian). -/
def keccakRcBytes : List UInt8 :=
  (keccakRC.map storeU64LE).flatten

/-- Exact `.rodata` bytes of `k_keccak_pi_idx[24]` (`24` B). -/
def keccakPiIdxBytes : List UInt8 :=
  keccakPiIdx.map UInt8.ofNat

/-- Exact `.rodata` bytes of `k_keccak_rho_rot[24]` (`24` B). -/
def keccakRhoRotBytes : List UInt8 :=
  keccakRhoRot.map UInt8.ofNat

/-- Read-only `.rodata` assumption certifying `k_keccak_{rc,pi_idx,rho_rot}` in `ro`. -/
def KeccakRoMem (ro : RoState) : Prop :=
  (∃ p R, ro.addr "k_keccak_rc" = some p ∧ (Eq (keccakRcBytes.At p) ⋆ R) ro.mem) ∧
  (∃ p R, ro.addr "k_keccak_pi_idx" = some p ∧ (Eq (keccakPiIdxBytes.At p) ⋆ R) ro.mem) ∧
  (∃ p R, ro.addr "k_keccak_rho_rot" = some p ∧ (Eq (keccakRhoRotBytes.At p) ⋆ R) ro.mem)

/-! ## 2. Exact `240`-Byte `BSSL_KECCAK_CTX` Spatial Predicates -/

/-- Raw `240`-byte `BSSL_KECCAK_CTX` layout matching `BORINGSSL_keccak_st`. -/
def BsslKeccakCtxRawMem (ctxPtr : BitVec 64) (st : List (BitVec 64))
    (cfg phase : BitVec 32) (reqOut rate absOff sqzOff : BitVec 64) : Mem 64 → Prop :=
  array64 ctxPtr st ⋆
  cell (t := i32) (ctxPtr + 200#64) cfg ⋆
  cell (t := i32) (ctxPtr + 204#64) phase ⋆
  cell64 (ctxPtr + 208#64) reqOut ⋆
  cell64 (ctxPtr + 216#64) rate ⋆
  cell64 (ctxPtr + 224#64) absOff ⋆
  cell64 (ctxPtr + 232#64) sqzOff

/-- Live `BSSL_KECCAK_CTX` in absorb phase (`phase = 0`) for config `cfg` and message `acc`. -/
def BsslKeccakAbsorbCtxMem (cfg : Nat) (acc : List UInt8) (ctxPtr : BitVec 64) : Mem 64 → Prop :=
  let rate := keccakRateBytes cfg
  BsslKeccakCtxRawMem ctxPtr (keccakStreamAbsorbState rate acc)
    (BitVec.ofNat 32 cfg) 0#32
    (BitVec.ofNat 64 (keccakReqOutLen cfg))
    (BitVec.ofNat 64 rate)
    (BitVec.ofNat 64 (acc.length % rate))
    0#64

/-- Live `BSSL_KECCAK_CTX` in squeeze phase (`phase = 1`) after squeezing `squeezed` bytes. -/
def BsslKeccakSqueezeCtxMem (cfg : Nat) (acc : List UInt8) (squeezed : Nat)
    (ctxPtr : BitVec 64) : Mem 64 → Prop :=
  let rate := keccakRateBytes cfg
  let stCur := keccakIterF1600 (keccakSqueezePerms rate squeezed) (keccakFinalizeState cfg acc)
  BsslKeccakCtxRawMem ctxPtr stCur
    (BitVec.ofNat 32 cfg) 1#32
    (BitVec.ofNat 64 (keccakReqOutLen cfg))
    (BitVec.ofNat 64 rate)
    (BitVec.ofNat 64 (acc.length % rate))
    (BitVec.ofNat 64 (keccakSqueezeOff rate squeezed))

/-! ## 3. Canonical Keccak Function Specifications (`9` functions) -/

/-- Specification of `keccak_rotl64(x, r)` (`1 ≤ r < 64`): pure 64-bit left rotation. -/
def keccakRotl64Spec : Spec [i64, i32] [i64] :=
  fun (x, r, ()) m Q _ =>
    1 ≤ r.toNat ∧ r.toNat < 64 ∧
    Q ((rotl64 (UInt64.ofBitVec x) r.toNat).toBitVec, ()) m

/-- Specification of `keccak_col_xor(state, x)` (`x < 5`): XOR of column `x` lanes. -/
def keccakColXorSpec : Spec [i64, i64] [i64] :=
  fun (stPtr, x, ()) m Q _ =>
    ∃ (st : List (BitVec 64)) (R : Mem 64 → Prop),
      st.length = 25 ∧ x.toNat < 5 ∧ (array64 stPtr st ⋆ R) m ∧
      Q (st.getD x.toNat 0#64 ^^^ st.getD (x.toNat + 5) 0#64 ^^^
         st.getD (x.toNat + 10) 0#64 ^^^ st.getD (x.toNat + 15) 0#64 ^^^
         st.getD (x.toNat + 20) 0#64, ()) m

/-- Specification of `keccak_theta(state)`: in-place FIPS 202 `θ` step preserving frame & rodata. -/
def keccakThetaSpec (ro : RoState) : Spec [i64] [] :=
  fun (stPtr, ()) m Q _ =>
    ∃ (st : List (BitVec 64)) (R : Mem 64 → Prop),
      st.length = 25 ∧ m.inter ro.mem = ∅ ∧ (array64 stPtr st ⋆ R) m ∧
      ∀ m', (array64 stPtr (u64ToBv64List (keccakTheta (bv64ToU64List st))) ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- Specification of `keccak_chi(state)`: in-place FIPS 202 `χ` step preserving frame & rodata. -/
def keccakChiSpec (ro : RoState) : Spec [i64] [] :=
  fun (stPtr, ()) m Q _ =>
    ∃ (st : List (BitVec 64)) (R : Mem 64 → Prop),
      st.length = 25 ∧ m.inter ro.mem = ∅ ∧ (array64 stPtr st ⋆ R) m ∧
      ∀ m', (array64 stPtr (u64ToBv64List (keccakChi (bv64ToU64List st))) ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- Specification of `bssl_keccak_f1600(state)`: in-place 24-round `Keccak-f[1600]` permutation
over `array64 statePtr st` (`st.length = 25`), preserving frame `R` and `.rodata` disjointness. -/
def bsslKeccakF1600Spec (ro : RoState) : Spec [i64] [] :=
  fun (stPtr, ()) m Q _ =>
    ∃ (st : List (BitVec 64)) (R : Mem 64 → Prop),
      st.length = 25 ∧ KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (array64 stPtr st ⋆ R) m ∧
      ∀ m', (array64 stPtr (keccakF1600Bv st) ⋆ R) m' → m'.inter ro.mem = ∅ → Q () m'

/-- Specification of `bssl_keccak_init(ctx, config)`:
- returns `0#32` with `m` untouched on invalid `config ≥ 5`;
- initializes `region ctxPtr 240` to `BsslKeccakAbsorbCtxMem config.toNat [] ctxPtr` and returns
  `1#32`. -/
def bsslKeccakInitSpec : Spec [i64, i32] [i32] :=
  fun (ctxPtr, cfg, ()) m Q _ =>
    if ¬ keccakConfigValid cfg.toNat then
      Q (0#32, ()) m
    else
      ∃ (R : Mem 64 → Prop),
        (region ctxPtr bsslKeccakCtxBytes ⋆ R) m ∧
        ∀ m', (BsslKeccakAbsorbCtxMem cfg.toNat [] ctxPtr ⋆ R) m' → Q (1#32, ()) m'

/-- Specification of `keccak_xor_bytes(state, off, in, n)`:
XORs `in[0..n)` (readable from RAM frame `R` or disjoint `.rodata`) into `state` starting at byte
offset `off` (`off + n ≤ 200`), preserving frame `R`. -/
def keccakXorBytesSpec (ro : RoState) : Spec [i64, i64, i64, i64] [] :=
  fun (stPtr, off, inPtr, n, ()) m Q _ =>
    ∃ (st : List (BitVec 64)) (inBs : List UInt8) (R : Mem 64 → Prop),
      st.length = 25 ∧ inBs.length = n.toNat ∧ off.toNat + n.toNat ≤ 200 ∧
      (array64 stPtr st ⋆ R) m ∧
      ((∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr) ∨
       (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (inBs.At inPtr) ⋆ R_ro) ro.mem)) ∧
      ∀ m', (array64 stPtr (keccakXorBytes st off.toNat inBs) ⋆ R) m' →
        (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) → Q () m'

/-- Specification of `keccak_read_bytes(state, off, out, n)`:
reads `n` bytes from `state` starting at byte offset `off` (`off + n ≤ 200`) into uninitialized
`region outPtr n`, preserving `array64 stPtr st` and frame `R`. -/
def keccakReadBytesSpec : Spec [i64, i64, i64, i64] [] :=
  fun (stPtr, off, outPtr, n, ()) m Q _ =>
    ∃ (st : List (BitVec 64)) (R : Mem 64 → Prop),
      st.length = 25 ∧ off.toNat + n.toNat ≤ 200 ∧
      (region outPtr n.toNat ⋆ array64 stPtr st ⋆ R) m ∧
      ∀ m',
        (Eq ((keccakReadBytes st off.toNat n.toNat).At outPtr) ⋆ array64 stPtr st ⋆ R) m' →
        Q () m'

/-- Specification of `bssl_keccak_absorb(ctx, in, in_len)`:
on valid `BsslKeccakAbsorbCtxMem cfg acc ctxPtr`, absorbs `inBs` (readable from RAM frame `R`
or `.rodata`), advancing to `BsslKeccakAbsorbCtxMem cfg (acc ++ inBs) ctxPtr` and returning
`1#32`. -/
def bsslKeccakAbsorbSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (ctxPtr, inPtr, inLen, ()) m Q _ =>
    ∃ (cfg : Nat) (acc inBs : List UInt8) (R : Mem 64 → Prop),
      keccakConfigValid cfg = true ∧ KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      inBs.length = inLen.toNat ∧
      (BsslKeccakAbsorbCtxMem cfg acc ctxPtr ⋆ R) m ∧
      (inLen = 0#64 ∨
        (∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr) ∨
        (∃ R_ro, (Eq (inBs.At inPtr) ⋆ R_ro) ro.mem)) ∧
      ∀ m', (BsslKeccakAbsorbCtxMem cfg (acc ++ inBs) ctxPtr ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-- Specification of `keccak_finalize(ctx)`: applies `pad10*1` with `keccakDomainSep cfg` and
permutes via `bssl_keccak_f1600`, transitioning `state` from `keccakStreamAbsorbState` to
`keccakFinalizeState` while keeping `phase = 0` and metadata fields intact. -/
def keccakFinalizeSpec (ro : RoState) : Spec [i64] [] :=
  fun (ctxPtr, ()) m Q _ =>
    ∃ (cfg : Nat) (acc : List UInt8) (R : Mem 64 → Prop),
      keccakConfigValid cfg = true ∧ KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (BsslKeccakAbsorbCtxMem cfg acc ctxPtr ⋆ R) m ∧
      ∀ m',
        let rate := keccakRateBytes cfg
        (BsslKeccakCtxRawMem ctxPtr (keccakFinalizeState cfg acc)
          (BitVec.ofNat 32 cfg) 0#32
          (BitVec.ofNat 64 (keccakReqOutLen cfg))
          (BitVec.ofNat 64 rate)
          (BitVec.ofNat 64 (acc.length % rate)) 0#64 ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- Specification of `bssl_keccak_squeeze(ctx, out, out_len)`:
from absorb phase (`BsslKeccakAbsorbCtxMem cfg acc`) or squeeze phase
(`BsslKeccakSqueezeCtxMem cfg acc squeezed` for XOFs), writes exact
`(keccakSqueezeStream cfg acc (squeezed + out_len.toNat)).drop squeezed` into
`region outPtr out_len.toNat` and advances `BsslKeccakSqueezeCtxMem` by `out_len.toNat` bytes. -/
def bsslKeccakSqueezeSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (ctxPtr, outPtr, outLen, ()) m Q _ =>
    (∃ (cfg : Nat) (acc : List UInt8) (R : Mem 64 → Prop),
      keccakConfigValid cfg = true ∧ KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (keccakReqOutLen cfg = 0 ∨ outLen.toNat = keccakReqOutLen cfg) ∧
      (region outPtr outLen.toNat ⋆ BsslKeccakAbsorbCtxMem cfg acc ctxPtr ⋆ R) m ∧
      ∀ m',
        (Eq ((keccakSqueezeStream cfg acc outLen.toNat).At outPtr) ⋆
          BsslKeccakSqueezeCtxMem cfg acc outLen.toNat ctxPtr ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q (1#32, ()) m') ∨
    (∃ (cfg : Nat) (acc : List UInt8) (squeezed : Nat) (R : Mem 64 → Prop),
      keccakConfigValid cfg = true ∧ keccakReqOutLen cfg = 0 ∧
      KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (region outPtr outLen.toNat ⋆ BsslKeccakSqueezeCtxMem cfg acc squeezed ctxPtr ⋆ R) m ∧
      ∀ m',
        (Eq (((keccakSqueezeStream cfg acc (squeezed + outLen.toNat)).drop squeezed).At outPtr) ⋆
          BsslKeccakSqueezeCtxMem cfg acc (squeezed + outLen.toNat) ctxPtr ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q (1#32, ()) m')

/-- Specification of `bssl_keccak_oneshot(out, out_len, in, in_len, config)`:
one-shot FIPS 202 `SHA3-{256,384,512}` / `SHAKE{128,256}` writing exact
`keccakSponge (keccakRateBytes config) (keccakDomainSep config) out_len inBs` into
`region outPtr out_len`, scrubbing the `200`-byte stack state before returning `1#32`. -/
def bsslKeccakOneshotSpec (ro : RoState) : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (outPtr, outLen, inPtr, inLen, cfg, ()) m Q _ =>
    if ¬ keccakConfigValid cfg.toNat ∨
       (keccakReqOutLen cfg.toNat ≠ 0 ∧ outLen.toNat ≠ keccakReqOutLen cfg.toNat) then
      Q (0#32, ()) m
    else
      ∃ (inBs : List UInt8) (R : Mem 64 → Prop),
        KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
        inBs.length = inLen.toNat ∧
        (region outPtr outLen.toNat ⋆ R) m ∧
        (inLen = 0#64 ∨
          (∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr) ∨
          (∃ R_ro, (Eq (inBs.At inPtr) ⋆ R_ro) ro.mem)) ∧
        ∀ m',
          (Eq ((keccakSponge (keccakRateBytes cfg.toNat) (keccakDomainSep cfg.toNat)
            outLen.toNat inBs).At outPtr) ⋆ R) m' →
          m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-! ## 4. Canonical `SpecEntry` Table (`Src/Crypto/Fipsmodule/Keccak/Keccak.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `12` functions in
`Src.Crypto.Fipsmodule.Keccak.Keccak` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"keccak_rotl64", [i64, i32], [i64], keccakRotl64Spec, true⟩
  , ⟨"keccak_col_xor", [i64, i64], [i64], keccakColXorSpec, true⟩
  , ⟨"keccak_theta", [i64], [], keccakThetaSpec ro, true⟩
  , ⟨"keccak_chi", [i64], [], keccakChiSpec ro, true⟩
  , ⟨"bssl_keccak_f1600", [i64], [], bsslKeccakF1600Spec ro, true⟩
  , ⟨"bssl_keccak_init", [i64, i32], [i32], bsslKeccakInitSpec, true⟩
  , ⟨"keccak_xor_bytes", [i64, i64, i64, i64], [], keccakXorBytesSpec ro, true⟩
  , ⟨"keccak_read_bytes", [i64, i64, i64, i64], [], keccakReadBytesSpec, true⟩
  , ⟨"bssl_keccak_absorb", [i64, i64, i64], [i32], bsslKeccakAbsorbSpec ro, true⟩
  , ⟨"keccak_finalize", [i64], [], keccakFinalizeSpec ro, true⟩
  , ⟨"bssl_keccak_squeeze", [i64, i64, i64], [i32], bsslKeccakSqueezeSpec ro, true⟩
  , ⟨"bssl_keccak_oneshot", [i64, i64, i64, i64, i32], [i32], bsslKeccakOneshotSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
