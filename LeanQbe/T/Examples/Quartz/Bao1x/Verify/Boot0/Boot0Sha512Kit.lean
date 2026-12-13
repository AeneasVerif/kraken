/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0RomGmp
public import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Pure-GMP Tier-0 `<= std3` SHA-512 Certificate Kit for `bao1x-boot0.img` (`v0.10.0`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512Kit`)

Fast pure-`Nat` (GMP-accelerated) FIPS 180-4 SHA-512 compression kernel proved 100% equivalent to
`LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512` (`<= std3`, zero `native_decide`, zero `bv_decide`,
zero custom axioms), together with the exact `v0.10.0` (`5397e1b48`) `baobit`
(`441559d7e1984623ec0a52f60f90240c740b6c41`) audit reference digests from
`https://github.com/betrusted-io/xous-core/tree/dev/bao1x-boot#v0100`:

- `boot0 partition` (`128 KiB = 0x20000 = 131,072` B, zero-padded `bao1xBoot0Bytes`):
  `a0680a73106600c4ece34f9393fc5c8eed4885e844b1b78b58fb3a8a299a885c`
  `d794c667a5e787083bce46bf7aff8d3f4affa6a93a38ba7b507bb0d47c70fa01`
- `boot0 code only` (`92,528` B = `bao1xBoot0Bytes[0x300..93296]`):
  `563802e7f10fd0ca0a1c700c6313eff624aa57d9cd88d3c33af4b720eff548043`
  `2e01c116925a324a96e12d92953d7cb6076ea4557a22058e1a61be4c2b4dee2`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

/-! ## 1. Official `v0.10.0` `baobit` Audit Reference Constants & Byte Views -/

/-- Exact 128 KiB (`0x20000` = `131,072` B) `boot0` partition byte length. -/
@[expose] def bao1xBoot0PartitionSize : Nat := 0x20000

/-- Byte offset where `boot0` code begins after the `0x300`-byte signature/header block. -/
@[expose] def bao1xBoot0CodeOff : Nat := 0x300

/-- Exact `v0.10.0` `boot0` partition bytes (`bao1xBoot0Bytes` zero-padded to `128 KiB`). -/
@[expose] def bao1xBoot0PartitionBytes : List UInt8 :=
  bao1xBoot0Bytes.data.toList ++ List.replicate (bao1xBoot0PartitionSize - bao1xBoot0Size) 0

/-- Exact `v0.10.0` `boot0` code-only bytes (`bao1xBoot0Bytes[0x300..93296]`, `92,528` B). -/
@[expose] def bao1xBoot0CodeOnlyBytes : List UInt8 :=
  bao1xBoot0Bytes.data.toList.drop bao1xBoot0CodeOff

/-- Official `v0.10.0` (`5397e1b48`) `baobit` audit reference SHA-512 of `boot0 partition`. -/
@[expose] def boot0V0100PartitionSha512Hex : String :=
  "a0680a73106600c4ece34f9393fc5c8eed4885e844b1b78b58fb3a8a299a885c" ++
  "d794c667a5e787083bce46bf7aff8d3f4affa6a93a38ba7b507bb0d47c70fa01"

/-- Official `v0.10.0` (`5397e1b48`) `baobit` audit reference SHA-512 of `boot0 code only`. -/
@[expose] def boot0V0100CodeOnlySha512Hex : String :=
  "563802e7f10fd0ca0a1c700c6313eff624aa57d9cd88d3c33af4b720eff54804" ++
  "32e01c116925a324a96e12d92953d7cb6076ea4557a22058e1a61be4c2b4dee2"

/-- Official `baobit` toolchain git commit from `xous-core/bao1x-boot/README.md#v0100`. -/
@[expose] def boot0V0100BaobitCommit : String :=
  "441559d7e1984623ec0a52f60f90240c740b6c41"

/-- Decode one ASCII hex nibble (`0-9`, `a-f`, `A-F`). -/
@[expose] def hexNibbleBoot0 (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Decode pairwise hex characters into bytes. -/
@[expose] def hexCharsToBytesBoot0 : List Char → List UInt8
  | hi :: lo :: rest =>
    UInt8.ofNat (hexNibbleBoot0 hi * 16 + hexNibbleBoot0 lo) :: hexCharsToBytesBoot0 rest
  | _ => []

/-- Decode a 128-character SHA-512 hex digest string into its 64-byte `List UInt8`. -/
@[expose] def hexToBytes64 (hex : String) : List UInt8 :=
  hexCharsToBytesBoot0 hex.toList

/-! ## 2. Pure-`Nat` GMP SHA-512 Compression Kernel & Equivalence with `Sha512.Spec` -/

@[expose] def M64N : Nat := 18446744073709551616
@[expose] def MASK64N : Nat := 18446744073709551615

@[expose] def bsig0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (x / 268435456 + x % 268435456 * 68719476736)
                   (x / 17179869184 + x % 17179869184 * 1073741824))
          (x / 549755813888 + x % 549755813888 * 33554432)

@[expose] def bsig1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (x / 16384 + x % 16384 * 1125899906842624)
                   (x / 262144 + x % 262144 * 70368744177664))
          (x / 2199023255552 + x % 2199023255552 * 8388608)

@[expose] def ssig0N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (x / 2 + x % 2 * 9223372036854775808)
                   (x / 256 + x % 256 * 72057594037927936))
          (x / 128)

@[expose] def ssig1N (x : Nat) : Nat :=
  Nat.xor (Nat.xor (x / 524288 + x % 524288 * 35184372088832)
                   (x / 2305843009213693952 + x % 2305843009213693952 * 8))
          (x / 64)

@[expose] def chN (e f g : Nat) : Nat :=
  Nat.xor (Nat.land e f) (Nat.land (MASK64N - e) g)

@[expose] def majN (a b c : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.land a b) (Nat.land a c)) (Nat.land b c)

/-- Pure-`Nat` 8-word SHA-512 state (`< 2^64` per word). -/
structure St512N where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat
  deriving DecidableEq

/-- Exposed pure-GMP boolean equality for `St512N` (for `decide +kernel` across modules). -/
@[expose] def St512N.beq (a b : St512N) : Bool :=
  a.h0 == b.h0 && a.h1 == b.h1 && a.h2 == b.h2 && a.h3 == b.h3 &&
  a.h4 == b.h4 && a.h5 == b.h5 && a.h6 == b.h6 && a.h7 == b.h7

theorem St512N.eq_of_beq {a b : St512N} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [St512N.beq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl

/-- Pure-`Nat` 16-word SHA-512 message block (`< 2^64` per word). -/
structure Blk512N where
  w0  : Nat
  w1  : Nat
  w2  : Nat
  w3  : Nat
  w4  : Nat
  w5  : Nat
  w6  : Nat
  w7  : Nat
  w8  : Nat
  w9  : Nat
  w10 : Nat
  w11 : Nat
  w12 : Nat
  w13 : Nat
  w14 : Nat
  w15 : Nat

@[expose] def St512N.toSpec (s : St512N) : State512 where
  h0 := BitVec.ofNat 64 s.h0
  h1 := BitVec.ofNat 64 s.h1
  h2 := BitVec.ofNat 64 s.h2
  h3 := BitVec.ofNat 64 s.h3
  h4 := BitVec.ofNat 64 s.h4
  h5 := BitVec.ofNat 64 s.h5
  h6 := BitVec.ofNat 64 s.h6
  h7 := BitVec.ofNat 64 s.h7

private def St512N.ofSpec (s : State512) : St512N where
  h0 := s.h0.toNat
  h1 := s.h1.toNat
  h2 := s.h2.toNat
  h3 := s.h3.toNat
  h4 := s.h4.toNat
  h5 := s.h5.toNat
  h6 := s.h6.toNat
  h7 := s.h7.toNat

@[expose] def Blk512N.toSpec (b : Blk512N) : Block512 where
  w0  := BitVec.ofNat 64 b.w0
  w1  := BitVec.ofNat 64 b.w1
  w2  := BitVec.ofNat 64 b.w2
  w3  := BitVec.ofNat 64 b.w3
  w4  := BitVec.ofNat 64 b.w4
  w5  := BitVec.ofNat 64 b.w5
  w6  := BitVec.ofNat 64 b.w6
  w7  := BitVec.ofNat 64 b.w7
  w8  := BitVec.ofNat 64 b.w8
  w9  := BitVec.ofNat 64 b.w9
  w10 := BitVec.ofNat 64 b.w10
  w11 := BitVec.ofNat 64 b.w11
  w12 := BitVec.ofNat 64 b.w12
  w13 := BitVec.ofNat 64 b.w13
  w14 := BitVec.ofNat 64 b.w14
  w15 := BitVec.ofNat 64 b.w15

@[expose] def St512N.Valid (s : St512N) : Prop :=
  s.h0 < M64N ∧ s.h1 < M64N ∧ s.h2 < M64N ∧ s.h3 < M64N ∧
  s.h4 < M64N ∧ s.h5 < M64N ∧ s.h6 < M64N ∧ s.h7 < M64N

@[expose] def Blk512N.Valid (b : Blk512N) : Prop :=
  b.w0 < M64N ∧ b.w1 < M64N ∧ b.w2 < M64N ∧ b.w3 < M64N ∧
  b.w4 < M64N ∧ b.w5 < M64N ∧ b.w6 < M64N ∧ b.w7 < M64N ∧
  b.w8 < M64N ∧ b.w9 < M64N ∧ b.w10 < M64N ∧ b.w11 < M64N ∧
  b.w12 < M64N ∧ b.w13 < M64N ∧ b.w14 < M64N ∧ b.w15 < M64N

@[expose] def K512N : List Nat :=
  [ 0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc
  , 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118
  , 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2
  , 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694
  , 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65
  , 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5
  , 0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4
  , 0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70
  , 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df
  , 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b
  , 0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30
  , 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8
  , 0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8
  , 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3
  , 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec
  , 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b
  , 0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178
  , 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b
  , 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c
  , 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817 ]

@[expose] def sha512RoundsN : List Nat → St512N → Blk512N → St512N
  | [], s, _ => s
  | kt :: ks, ⟨a, b, c, d, e, f, g, h⟩,
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ =>
    let t1 := (h + bsig1N e + chN e f g + kt + w0) % M64N
    let t2 := (bsig0N a + majN a b c) % M64N
    let wn := (ssig1N w14 + w9 + ssig0N w1 + w0) % M64N
    sha512RoundsN ks ⟨(t1 + t2) % M64N, a, b, c, (d + t1) % M64N, e, f, g⟩
      ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, wn⟩

@[expose] def sha512CompressN (h : St512N) (b : Blk512N) : St512N :=
  let r := sha512RoundsN K512N h b
  ⟨(h.h0 + r.h0) % M64N, (h.h1 + r.h1) % M64N, (h.h2 + r.h2) % M64N, (h.h3 + r.h3) % M64N,
   (h.h4 + r.h4) % M64N, (h.h5 + r.h5) % M64N, (h.h6 + r.h6) % M64N, (h.h7 + r.h7) % M64N⟩

@[expose] def initState512N : St512N :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

@[expose] def zeroBlk512N : Blk512N :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] def bswap64N (x : Nat) : Nat :=
  let b0 := x % 256;       let x1 := x / 256
  let b1 := x1 % 256;      let x2 := x1 / 256
  let b2 := x2 % 256;      let x3 := x2 / 256
  let b3 := x3 % 256;      let x4 := x3 / 256
  let b4 := x4 % 256;      let x5 := x4 / 256
  let b5 := x5 % 256;      let x6 := x5 / 256
  let b6 := x6 % 256;      let b7 := (x6 / 256) % 256
  b7 + 256 * (b6 + 256 * (b5 + 256 * (b4 + 256 * (b3 + 256 * (b2 + 256 * (b1 + 256 * b0))))))

/-- Convert one 1024-bit (`128`-byte) little-endian `boot0ChunkTree` leaf into a big-endian
16-word SHA-512 block `Blk512N`. -/
@[expose] def blkOfChunk1024 (c : Nat) : Blk512N :=
  let w0  := bswap64N (c % M64N);  let c1  := c / M64N
  let w1  := bswap64N (c1 % M64N); let c2  := c1 / M64N
  let w2  := bswap64N (c2 % M64N); let c3  := c2 / M64N
  let w3  := bswap64N (c3 % M64N); let c4  := c3 / M64N
  let w4  := bswap64N (c4 % M64N); let c5  := c4 / M64N
  let w5  := bswap64N (c5 % M64N); let c6  := c5 / M64N
  let w6  := bswap64N (c6 % M64N); let c7  := c6 / M64N
  let w7  := bswap64N (c7 % M64N); let c8  := c7 / M64N
  let w8  := bswap64N (c8 % M64N); let c9  := c8 / M64N
  let w9  := bswap64N (c9 % M64N); let c10 := c9 / M64N
  let w10 := bswap64N (c10 % M64N); let c11 := c10 / M64N
  let w11 := bswap64N (c11 % M64N); let c12 := c11 / M64N
  let w12 := bswap64N (c12 % M64N); let c13 := c12 / M64N
  let w13 := bswap64N (c13 % M64N); let c14 := c13 / M64N
  let w14 := bswap64N (c14 % M64N); let c15 := c14 / M64N
  let w15 := bswap64N (c15 % M64N)
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

/-- Generic indexed loop combinator (keeps `sha512CompressN` opaque in structural proofs). -/
@[expose] def iterateIdx {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, s => s
  | n + 1, idx, s => iterateIdx f n (idx + 1) (f idx s)

/-- Generic constant-step loop combinator. -/
@[expose] def iterateConst {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iterateConst f n (f s)

/-- Compress `n` consecutive `boot0ChunkTree` leaves starting at leaf index `start`. -/
@[expose] def compressBoot0ChunksN (n idx : Nat) (st : St512N) : St512N :=
  iterateIdx (fun i s => sha512CompressN s (blkOfChunk1024 (boot0ChunkAt i))) n idx st

/-- Compress `n` all-zero 128-byte blocks. -/
@[expose] def compressZeroBlocksN (n : Nat) (st : St512N) : St512N :=
  iterateConst (fun s => sha512CompressN s zeroBlk512N) n st

/-! ## 3. Exact Arithmetic Equivalence Proofs (`<= std3`) -/

private theorem bv64_rotr_toNat (x : Word64) (r : Nat) (hr : 0 < r) (hr64 : r < 64) :
    (x.rotateRight r).toNat = x.toNat / 2 ^ r + x.toNat % 2 ^ r * 2 ^ (64 - r) := by
  have hMod : r % 64 = r := Nat.mod_eq_of_lt hr64
  have h1 : x.rotateRight r = (x >>> r) ||| (x <<< (64 - r)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hGe : ∀ (y : Word64) (k : Nat), 64 ≤ k → y.getLsbD k = false := fun y k hk => by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hk))
    rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hlt : i < 64 - r
    · simp only [hMod, hlt, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    · have h3' : x.getLsbD (r + i) = false := hGe x (r + i) (by omega)
      simp only [hMod, hlt, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and,
        h3', Bool.false_or]
  have hAnd : ((x >>> r) &&& (x <<< (64 - r))) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hGe : ∀ (y : Word64) (k : Nat), 64 ≤ k → y.getLsbD k = false := fun y k hk => by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hk))
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hlt : i < 64 - r
    · have h2' : ¬ (64 - r ≤ i) := by omega
      simp [h2']
    · rw [hGe x (r + i) (by omega)]; simp
  have hAdd := BitVec.add_eq_or_of_and_eq_zero (x >>> r) (x <<< (64 - r)) hAnd
  rw [h1, ← hAdd, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hPow : (2 : Nat) ^ r * 2 ^ (64 - r) = 2 ^ 64 := by
    rw [← Nat.pow_add, show r + (64 - r) = 64 by omega]
  have hMulMod : x.toNat * 2 ^ (64 - r) % 2 ^ 64 = x.toNat % 2 ^ r * 2 ^ (64 - r) := by
    rw [← hPow, Nat.mul_mod_mul_right]
  rw [hMulMod]
  have hDivLt : x.toNat / 2 ^ r < 2 ^ (64 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), Nat.mul_comm, hPow]; exact x.isLt
  have hModLt : x.toNat % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have hSumLt : x.toNat / 2 ^ r + x.toNat % 2 ^ r * 2 ^ (64 - r) < 2 ^ 64 := by
    have h1' : x.toNat % 2 ^ r ≤ 2 ^ r - 1 := by omega
    have h2' := Nat.mul_le_mul_right (2 ^ (64 - r)) h1'
    rw [Nat.sub_mul, Nat.one_mul, hPow] at h2'
    have hPos : 2 ^ (64 - r) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.mod_eq_of_lt hSumLt

private theorem bv64_not_toNat (x : Word64) : (~~~x).toNat = MASK64N - x.toNat := by
  have h := x.isLt
  have hAdd : (~~~x) + x = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hAnd : ((~~~x) &&& x) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hAnd]; simp [hi]
  have hT := congrArg BitVec.toNat hAdd
  rw [BitVec.toNat_add, BitVec.toNat_allOnes] at hT
  have hLt : (~~~x).toNat < 2 ^ 64 := (~~~x).isLt
  have hM : MASK64N = 2 ^ 64 - 1 := rfl
  rw [hM]
  by_cases hSum : (~~~x).toNat + x.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hSum] at hT; omega
  · have hWrap : ((~~~x).toNat + x.toNat) % 2 ^ 64 = (~~~x).toNat + x.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hWrap] at hT; omega

private theorem bv64_bigSigma0_toNat (x : Word64) : (bigSigma0 x).toNat = bsig0N x.toNat := by
  unfold bigSigma0 bsig0N
  simp only [BitVec.toNat_xor, bv64_rotr_toNat x 28 (by decide) (by decide),
    bv64_rotr_toNat x 34 (by decide) (by decide), bv64_rotr_toNat x 39 (by decide) (by decide)]
  rfl

private theorem bv64_bigSigma1_toNat (x : Word64) : (bigSigma1 x).toNat = bsig1N x.toNat := by
  unfold bigSigma1 bsig1N
  simp only [BitVec.toNat_xor, bv64_rotr_toNat x 14 (by decide) (by decide),
    bv64_rotr_toNat x 18 (by decide) (by decide), bv64_rotr_toNat x 41 (by decide) (by decide)]
  rfl

private theorem bv64_smallSigma0_toNat (x : Word64) : (smallSigma0 x).toNat = ssig0N x.toNat := by
  unfold smallSigma0 ssig0N
  simp only [BitVec.toNat_xor, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    bv64_rotr_toNat x 1 (by decide) (by decide), bv64_rotr_toNat x 8 (by decide) (by decide)]
  rfl

private theorem bv64_smallSigma1_toNat (x : Word64) : (smallSigma1 x).toNat = ssig1N x.toNat := by
  unfold smallSigma1 ssig1N
  simp only [BitVec.toNat_xor, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    bv64_rotr_toNat x 19 (by decide) (by decide), bv64_rotr_toNat x 61 (by decide) (by decide)]
  rfl

private theorem bv64_ch_toNat (e f g : Word64) :
    (ch e f g).toNat = chN e.toNat f.toNat g.toNat := by
  unfold ch chN; simp only [BitVec.toNat_xor, BitVec.toNat_and, bv64_not_toNat]; rfl

private theorem bv64_maj_toNat (a b c : Word64) :
    (maj a b c).toNat = majN a.toNat b.toNat c.toNat := by
  unfold maj majN; simp only [BitVec.toNat_xor, BitVec.toNat_and]; rfl

private theorem bv64_ofNat_toNat_of_lt {x : Nat} (hx : x < M64N) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx

private theorem bv64_add5_mod (a b c d e : Nat) :
    BitVec.ofNat 64 ((a + b + c + d + e) % M64N) =
      BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c +
      BitVec.ofNat 64 d + BitVec.ofNat 64 e := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, M64N]
  have hP : (18446744073709551616 : Nat) = 2 ^ 64 := rfl
  rw [hP, Nat.mod_mod]
  simp only [Nat.add_mod, Nat.mod_mod]

private theorem bv64_add4_mod (a b c d : Nat) :
    BitVec.ofNat 64 ((a + b + c + d) % M64N) =
      BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c + BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, M64N]
  have hP : (18446744073709551616 : Nat) = 2 ^ 64 := rfl
  rw [hP, Nat.mod_mod]
  simp only [Nat.add_mod, Nat.mod_mod]

private theorem bv64_add2_mod (a b : Nat) :
    BitVec.ofNat 64 ((a + b) % M64N) = BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, M64N]
  have hP : (18446744073709551616 : Nat) = 2 ^ 64 := rfl
  rw [hP, Nat.mod_mod, Nat.add_mod]

private theorem k512N_eq_k512 :
    (List.range 80).all (fun t => K512N.getD t 0 == (k512 t).toNat) = true := by
  decide

private theorem k512N_drop_eq (t : Nat) (ht : t ≤ 80) :
    K512N.drop t = (List.range (80 - t)).map (fun i => (k512 (t + i)).toNat) := by
  apply List.ext_getElem
  · simp [K512N]
  · intro i h1 h2
    have hLen : K512N.length = 80 := rfl
    have hi : t + i < 80 := by simp [hLen] at h1; omega
    have hAll := List.all_eq_true.mp k512N_eq_k512 (t + i) (List.mem_range.mpr hi)
    simp only [beq_iff_eq] at hAll
    rw [List.getElem_drop, List.getElem_map, List.getElem_range]
    have hGetD : K512N.getD (t + i) 0 = K512N[t + i]'(by rw [hLen]; exact hi) := by
      simp [List.getD, List.getElem?_eq_getElem (by rw [hLen]; exact hi)]
    rw [← hGetD, hAll]

private theorem sha512RoundsN_eq_rolling :
    ∀ (n t : Nat) (s : St512N) (b : Blk512N),
      t + n = 80 → s.Valid → b.Valid →
      (sha512RoundsN (K512N.drop t) s b).toSpec =
        sha512RoundsRolling n t s.toSpec b.toSpec
  | 0, t, s, b, htn, _, _ => by
    have ht80 : t = 80 := by omega
    subst ht80; rfl
  | n + 1, t, ⟨a, b0, c, d, e, f, g, h⟩,
      ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩,
      htn, hsV, hbV => by
    have htLt : t < 80 := by omega
    have hDrop : K512N.drop t = (k512 t).toNat :: K512N.drop (t + 1) := by
      rw [k512N_drop_eq t (by omega), k512N_drop_eq (t + 1) (by omega)]
      have hSub : 80 - t = (80 - (t + 1)) + 1 := by omega
      rw [hSub, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
      congr 1; apply List.map_congr_left; intro x _
      dsimp only [Function.comp_def]; rw [Nat.add_assoc, Nat.add_comm 1 x]
    rw [hDrop]
    dsimp only [sha512RoundsN, sha512RoundsRolling]
    dsimp only [St512N.Valid] at hsV; dsimp only [Blk512N.Valid] at hbV
    rcases hsV with ⟨ha, hb0, hc, hd, he, hf, hg, hh⟩
    rcases hbV with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13,
      hw14, hw15⟩
    have hsV' : St512N.Valid
        ⟨((h + bsig1N e + chN e f g + (k512 t).toNat + w0) % M64N +
          (bsig0N a + majN a b0 c) % M64N) % M64N, a, b0, c,
         (d + (h + bsig1N e + chN e f g + (k512 t).toNat + w0) % M64N) % M64N, e, f, g⟩ :=
      ⟨Nat.mod_lt _ (by decide), ha, hb0, hc, Nat.mod_lt _ (by decide), he, hf, hg⟩
    have hbV' : Blk512N.Valid
        ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
         (ssig1N w14 + w9 + ssig0N w1 + w0) % M64N⟩ :=
      ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15,
       Nat.mod_lt _ (by decide)⟩
    rw [sha512RoundsN_eq_rolling n (t + 1) _ _ (by omega) hsV' hbV']
    congr 1
    · dsimp only [St512N.toSpec, Blk512N.toSpec, sha512Round]
      have hOf : ∀ {x : Word64} {m : Nat}, x.toNat = m → BitVec.ofNat 64 m = x :=
        fun {x _} h => by rw [← h]; exact BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
      have hkt : BitVec.ofNat 64 (k512 t).toNat = k512 t := hOf rfl
      have hbs1 : BitVec.ofNat 64 (bsig1N e) = bigSigma1 (BitVec.ofNat 64 e) :=
        hOf (by rw [bv64_bigSigma1_toNat, bv64_ofNat_toNat_of_lt he])
      have hbs0 : BitVec.ofNat 64 (bsig0N a) = bigSigma0 (BitVec.ofNat 64 a) :=
        hOf (by rw [bv64_bigSigma0_toNat, bv64_ofNat_toNat_of_lt ha])
      have hch : BitVec.ofNat 64 (chN e f g) =
          ch (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 g) :=
        hOf (by rw [bv64_ch_toNat, bv64_ofNat_toNat_of_lt he, bv64_ofNat_toNat_of_lt hf,
          bv64_ofNat_toNat_of_lt hg])
      have hmaj : BitVec.ofNat 64 (majN a b0 c) =
          maj (BitVec.ofNat 64 a) (BitVec.ofNat 64 b0) (BitVec.ofNat 64 c) :=
        hOf (by rw [bv64_maj_toNat, bv64_ofNat_toNat_of_lt ha, bv64_ofNat_toNat_of_lt hb0,
          bv64_ofNat_toNat_of_lt hc])
      have ht1 : BitVec.ofNat 64 ((h + bsig1N e + chN e f g + (k512 t).toNat + w0) % M64N) =
          BitVec.ofNat 64 h + bigSigma1 (BitVec.ofNat 64 e) +
          ch (BitVec.ofNat 64 e) (BitVec.ofNat 64 f) (BitVec.ofNat 64 g) +
          k512 t + BitVec.ofNat 64 w0 := by
        rw [bv64_add5_mod, hbs1, hch, hkt]
      have ht2 : BitVec.ofNat 64 ((bsig0N a + majN a b0 c) % M64N) =
          bigSigma0 (BitVec.ofNat 64 a) +
          maj (BitVec.ofNat 64 a) (BitVec.ofNat 64 b0) (BitVec.ofNat 64 c) := by
        rw [bv64_add2_mod, hbs0, hmaj]
      simp only [bv64_add2_mod, ht1, ht2]
    · dsimp only [Blk512N.toSpec, schedStep, schedShift, schedNext]
      have hOf : ∀ {x : Word64} {m : Nat}, x.toNat = m → BitVec.ofNat 64 m = x :=
        fun {x _} h => by rw [← h]; exact BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
      have hss1 : BitVec.ofNat 64 (ssig1N w14) = smallSigma1 (BitVec.ofNat 64 w14) :=
        hOf (by rw [bv64_smallSigma1_toNat, bv64_ofNat_toNat_of_lt hw14])
      have hss0 : BitVec.ofNat 64 (ssig0N w1) = smallSigma0 (BitVec.ofNat 64 w1) :=
        hOf (by rw [bv64_smallSigma0_toNat, bv64_ofNat_toNat_of_lt hw1])
      simp only [bv64_add4_mod, hss1, hss0]

/-- Pure-`Nat` GMP `sha512CompressN` agrees identically with FIPS 180-4 `sha512Compress`. -/
theorem sha512CompressN_eq (s : St512N) (b : Blk512N) (hs : s.Valid) (hb : b.Valid) :
    (sha512CompressN s b).toSpec = sha512Compress s.toSpec b.toSpec := by
  have hRoll := sha512RoundsN_eq_rolling 80 0 s b rfl hs hb
  rw [List.drop_zero] at hRoll
  rw [← sha512Compress_rolling_eq, ← hRoll]
  dsimp only [sha512CompressN, St512N.toSpec, State512.add]
  simp only [bv64_add2_mod]

theorem sha512CompressN_valid (s : St512N) (b : Blk512N) : (sha512CompressN s b).Valid :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
   Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem initState512N_toSpec : initState512N.toSpec = initState512 := rfl

theorem initState512N_valid : initState512N.Valid := by
  unfold St512N.Valid initState512N M64N; decide

private theorem zeroBlk512N_valid : zeroBlk512N.Valid := by
  unfold Blk512N.Valid zeroBlk512N M64N; decide

private theorem mul256_add_lt {a b k : Nat} (ha : a < 256) (hb : b < k) :
    a + 256 * b < 256 * k := by
  have hb' : b + 1 ≤ k := hb
  have hmul : 256 * (b + 1) ≤ 256 * k := Nat.mul_le_mul_left 256 hb'
  rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private theorem bswap64N_lt (x : Nat) : bswap64N x < M64N := by
  unfold bswap64N M64N
  dsimp only
  have h0 : x % 256 < 256 := Nat.mod_lt _ (by decide)
  have h1 : x / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : x / 256 / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h3 : x / 256 / 256 / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h4 : x / 256 / 256 / 256 / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h5 : x / 256 / 256 / 256 / 256 / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h6 : x / 256 / 256 / 256 / 256 / 256 / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h7 : x / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have g1 := mul256_add_lt h1 h0
  have g2 := mul256_add_lt h2 g1
  have g3 := mul256_add_lt h3 g2
  have g4 := mul256_add_lt h4 g3
  have g5 := mul256_add_lt h5 g4
  have g6 := mul256_add_lt h6 g5
  have g7 := mul256_add_lt h7 g6
  exact g7

private theorem blkOfChunk1024_valid (c : Nat) : (blkOfChunk1024 c).Valid :=
  ⟨bswap64N_lt _, bswap64N_lt _, bswap64N_lt _, bswap64N_lt _,
   bswap64N_lt _, bswap64N_lt _, bswap64N_lt _, bswap64N_lt _,
   bswap64N_lt _, bswap64N_lt _, bswap64N_lt _, bswap64N_lt _,
   bswap64N_lt _, bswap64N_lt _, bswap64N_lt _, bswap64N_lt _⟩

private theorem iterateIdx_valid {α : Type} (P : α → Prop) (f : Nat → α → α)
    (hf : ∀ idx s, P s → P (f idx s)) :
    ∀ (n idx : Nat) (s : α), P s → P (iterateIdx f n idx s)
  | 0, _, _, h => h
  | n + 1, idx, s, h => iterateIdx_valid P f hf n (idx + 1) (f idx s) (hf idx s h)

private theorem iterateConst_valid {α : Type} (P : α → Prop) (f : α → α)
    (hf : ∀ s, P s → P (f s)) :
    ∀ (n : Nat) (s : α), P s → P (iterateConst f n s)
  | 0, _, h => h
  | n + 1, s, h => iterateConst_valid P f hf n (f s) (hf s h)

private theorem iterateIdx_add {α : Type} (f : Nat → α → α) :
    ∀ (n1 n2 idx : Nat) (s : α),
      iterateIdx f (n1 + n2) idx s = iterateIdx f n2 (idx + n1) (iterateIdx f n1 idx s)
  | 0, _, _, _ => by simp only [Nat.zero_add, Nat.add_zero]; rfl
  | n1 + 1, n2, idx, s => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
    dsimp only [iterateIdx]
    rw [iterateIdx_add f n1 n2 (idx + 1) (f idx s), show idx + 1 + n1 = idx + (n1 + 1) by omega]

private theorem iterateConst_add {α : Type} (f : α → α) :
    ∀ (n1 n2 : Nat) (s : α),
      iterateConst f (n1 + n2) s = iterateConst f n2 (iterateConst f n1 s)
  | 0, _, _ => by simp only [Nat.zero_add]; rfl
  | n1 + 1, n2, s => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
    dsimp only [iterateConst]
    exact iterateConst_add f n1 n2 (f s)

theorem compressBoot0ChunksN_valid (n idx : Nat) (st : St512N) (h : st.Valid) :
    (compressBoot0ChunksN n idx st).Valid :=
  iterateIdx_valid St512N.Valid _ (fun _ _ _ => sha512CompressN_valid _ _) n idx st h

theorem compressZeroBlocksN_valid (n : Nat) (st : St512N) (h : st.Valid) :
    (compressZeroBlocksN n st).Valid :=
  iterateConst_valid St512N.Valid _ (fun _ _ => sha512CompressN_valid _ _) n st h

theorem compressBoot0ChunksN_add (n1 n2 idx : Nat) (st : St512N) :
    compressBoot0ChunksN (n1 + n2) idx st =
      compressBoot0ChunksN n2 (idx + n1) (compressBoot0ChunksN n1 idx st) :=
  iterateIdx_add _ n1 n2 idx st

theorem compressZeroBlocksN_add (n1 n2 : Nat) (st : St512N) :
    compressZeroBlocksN (n1 + n2) st = compressZeroBlocksN n2 (compressZeroBlocksN n1 st) :=
  iterateConst_add _ n1 n2 st

/-! ## 4. Chunk-to-`Block512.ofBytesBE` Equivalence for `bao1xBoot0Bytes` -/

private def pow2_896 : Nat := pow2_512 * (pow2_256 * (2 ^ 128))

set_option exponentiation.threshold 1024 in
private theorem pow2_896_eq : pow2_896 = 2 ^ (112 * 8) := by
  unfold pow2_896 pow2_512
  rw [pow2_256_eq, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

private theorem chunk728_tail_zero_fast : boot0ChunkAt 728 / pow2_896 = 0 := by decide

private theorem chunk728_tail_zero : boot0ChunkAt 728 / 2 ^ (112 * 8) = 0 := by
  rw [← pow2_896_eq]; exact chunk728_tail_zero_fast

private theorem boot0Chunks_729_to_767_zero :
    (List.range 39).all (fun i => boot0ChunkAt (729 + i) == 0) = true := by decide

private theorem boot0ChunkAt_zero_ge768 {k : Nat} (h1 : 768 ≤ k) (h2 : k < 1024) :
    boot0ChunkAt k = 0 := by
  unfold boot0ChunkAt boot0ChunkTree getChunkFast
  have hq : (k / 256) % 4 = 3 := by omega
  simp only [show (4 : Nat) ^ 4 = 256 by rfl, hq]
  have hne0 : (3 == 0) = false := rfl
  have hne1 : (3 == 1) = false := rfl
  have hne2 : (3 == 2) = false := rfl
  simp only [hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
  unfold getChunkFast
  dsimp only [boot0Bank12, boot0Bank13, boot0Bank14, boot0Bank15, getChunkFast]
  simp only [ite_self]

private theorem boot0ChunkAt_zero_of_ge729 {k : Nat} (h1 : 729 ≤ k) (h2 : k < 1024) :
    boot0ChunkAt k = 0 := by
  by_cases hlt : k < 768
  · have hmem : k - 729 ∈ List.range 39 := List.mem_range.mpr (by omega)
    have hEq := List.all_eq_true.mp boot0Chunks_729_to_767_zero (k - 729) hmem
    simp only [beq_iff_eq] at hEq
    rwa [show 729 + (k - 729) = k by omega] at hEq
  · exact boot0ChunkAt_zero_ge768 (by omega) h2

set_option exponentiation.threshold 1024 in
private theorem boot0ByteAt_toNat_chunk (k r : Nat) (hk : k < 1024) (hr : r < 128) :
    (boot0ByteAt (128 * k + r)).toNat = (boot0ChunkAt k / 2 ^ (r * 8)) % 256 := by
  by_cases hlt : 128 * k + r < bao1xBoot0Size
  · have h := boot0ByteAt_toNat_lt (128 * k + r) hlt
    have hdiv : (128 * k + r) / 128 = k := by omega
    have hmod : (128 * k + r) % 128 = r := by omega
    rwa [hdiv, hmod] at h
  · have hByte : boot0ByteAt (128 * k + r) = 0 := by
      unfold boot0ByteAt; simp [hlt]
    rw [hByte]; change 0 = (boot0ChunkAt k / 2 ^ (r * 8)) % 256
    by_cases hk728 : k = 728
    · subst hk728
      have hr112 : 112 ≤ r := by unfold bao1xBoot0Size at hlt; omega
      have hpow : 2 ^ (r * 8) = pow2_896 * 2 ^ ((r - 112) * 8) := by
        rw [pow2_896_eq, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      rw [hpow, ← Nat.div_div_eq_div_mul, chunk728_tail_zero_fast, Nat.zero_div, Nat.zero_mod]
    · have hkGe : 729 ≤ k := by unfold bao1xBoot0Size at hlt; omega
      rw [boot0ChunkAt_zero_of_ge729 hkGe hk, Nat.zero_div, Nat.zero_mod]

private theorem bswap64N_eq_bytesToU64BE (c j : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (h0 : b0.toNat = (c / 2 ^ ((8 * j + 0) * 8)) % 256)
    (h1 : b1.toNat = (c / 2 ^ ((8 * j + 1) * 8)) % 256)
    (h2 : b2.toNat = (c / 2 ^ ((8 * j + 2) * 8)) % 256)
    (h3 : b3.toNat = (c / 2 ^ ((8 * j + 3) * 8)) % 256)
    (h4 : b4.toNat = (c / 2 ^ ((8 * j + 4) * 8)) % 256)
    (h5 : b5.toNat = (c / 2 ^ ((8 * j + 5) * 8)) % 256)
    (h6 : b6.toNat = (c / 2 ^ ((8 * j + 6) * 8)) % 256)
    (h7 : b7.toNat = (c / 2 ^ ((8 * j + 7) * 8)) % 256) :
    BitVec.ofNat 64 (bswap64N ((c / M64N ^ j) % M64N)) =
      bytesToU64BE b0 b1 b2 b3 b4 b5 b6 b7 := by
  have hM : M64N = 2 ^ 64 := rfl
  have hStep : ∀ k < 8, ((c / M64N ^ j) % M64N / 256 ^ k) % 256 =
      (c / 2 ^ ((8 * j + k) * 8)) % 256 := by
    intro k hk
    have hPow1 : M64N ^ j = 2 ^ (64 * j) := by rw [hM, ← Nat.pow_mul]
    have hPow2 : (256 : Nat) ^ k = 2 ^ (8 * k) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
    have hDvd : 256 ^ k * 256 ∣ M64N := by
      rw [hM, hPow2, show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hDivMod : ∀ a d m : Nat, d * m ∣ M64N → (a % M64N / d) % m = (a / d) % m := by
      intro a d m ⟨q, hq⟩
      have h1' : a = M64N * (a / M64N) + a % M64N := (Nat.div_add_mod a M64N).symm
      have h2' : a / d = m * (q * (a / M64N)) + a % M64N / d := by
        have hPos : 0 < d := by
          by_cases hd0 : d = 0
          · subst hd0; simp at hq; omega
          · omega
        have hMul : M64N * (a / M64N) = d * (m * (q * (a / M64N))) := by
          rw [hq]; ac_rfl
        conv => lhs; rw [h1', hMul]
        rw [Nat.mul_add_div hPos]
      rw [h2', Nat.mul_add_mod]
    rw [hDivMod _ _ _ hDvd, Nat.div_div_eq_div_mul, hPow1, hPow2, ← Nat.pow_add,
      show 64 * j + 8 * k = (8 * j + k) * 8 by omega]
  have hb : ∀ (x : Nat),
      let a0 := x % 256; let a1 := x / 256 % 256; let a2 := x / 256 ^ 2 % 256
      let a3 := x / 256 ^ 3 % 256; let a4 := x / 256 ^ 4 % 256; let a5 := x / 256 ^ 5 % 256
      let a6 := x / 256 ^ 6 % 256; let a7 := x / 256 ^ 7 % 256
      bswap64N x = a7 + 256 * (a6 + 256 * (a5 + 256 * (a4 + 256 *
        (a3 + 256 * (a2 + 256 * (a1 + 256 * a0)))))) := by
    intro x; unfold bswap64N; dsimp only
    simp only [Nat.div_div_eq_div_mul]
  rw [hb, show (c / M64N ^ j) % M64N % 256 = ((c / M64N ^ j) % M64N / 256 ^ 0) % 256 by simp,
    show (c / M64N ^ j) % M64N / 256 % 256 = ((c / M64N ^ j) % M64N / 256 ^ 1) % 256 by simp,
    hStep 0 (by decide), hStep 1 (by decide), hStep 2 (by decide), hStep 3 (by decide),
    hStep 4 (by decide), hStep 5 (by decide), hStep 6 (by decide), hStep 7 (by decide),
    ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  apply BitVec.eq_of_toNat_eq
  unfold bytesToU64BE
  have hNatOrAdd : ∀ (u v : Nat), (u &&& v) = 0 → (u ||| v) = u + v := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro v h0'
      by_cases hu : u = 0
      · subst hu; simp
      · have hHalf : (u / 2) &&& (v / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun n => n.testBit (i + 1)) h0'
          simpa [Nat.testBit_and, Nat.testBit_div_two] using hi
        have hRec := ih (u / 2) (by omega) (v / 2) hHalf
        have hOrDiv : (u ||| v) / 2 = (u / 2) ||| (v / 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          simp [Nat.testBit_or, Nat.testBit_div_two]
        have hAnd0 : (u.testBit 0 && v.testBit 0) = false := by
          have hi := congrArg (fun n => n.testBit 0) h0'
          simpa [Nat.testBit_and] using hi
        have hOr0 : (u ||| v).testBit 0 = (u.testBit 0 || v.testBit 0) := Nat.testBit_or u v 0
        simp only [Nat.testBit_zero] at hAnd0 hOr0
        have hu2 : u % 2 < 2 := Nat.mod_lt _ (by decide)
        have hv2 : v % 2 < 2 := Nat.mod_lt _ (by decide)
        have huv2 : (u ||| v) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hMod : (u ||| v) % 2 = u % 2 + v % 2 := by
          have hu01 : u % 2 = 0 ∨ u % 2 = 1 := by omega
          have hv01 : v % 2 = 0 ∨ v % 2 = 1 := by omega
          have huv01 : (u ||| v) % 2 = 0 ∨ (u ||| v) % 2 = 1 := by omega
          rcases hu01 with h1 | h1 <;> rcases hv01 with h2 | h2 <;> rcases huv01 with h3 | h3 <;>
            simp [h1, h2, h3] at hAnd0 hOr0 ⊢
        rw [hRec] at hOrDiv
        omega
  have hOrAdd : ∀ (u v : Word64), (u &&& v) = 0#64 → (u ||| v).toNat = u.toNat + v.toNat := by
    intro u v h0'
    have hAnd0 : (u.toNat &&& v.toNat) = 0 := by
      have hEq := congrArg BitVec.toNat h0'; simpa [BitVec.toNat_and] using hEq
    rw [BitVec.toNat_or]
    exact hNatOrAdd u.toNat v.toNat hAnd0
  have hB : ∀ (x : UInt8) (sh : Nat), sh ≤ 56 →
      (BitVec.ofNat 64 x.toNat <<< sh).toNat = x.toNat * 2 ^ sh := by
    intro x sh hsh
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hx := x.toBitVec.isLt
    have hx' : x.toNat < 256 := hx
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
    have hPow : 256 * 2 ^ sh ≤ 2 ^ 64 := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx'
      (Nat.two_pow_pos sh)) hPow)
  have hByteAnd : ∀ (x : UInt8) (s : Nat) (y : Word64),
      (∀ i, s ≤ i → i < s + 8 → y.getLsbD i = false) →
      ((BitVec.ofNat 64 x.toNat <<< s) &&& y) = 0#64 := by
    intro x s y hy
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and]
    by_cases h1' : s ≤ i
    · by_cases h2' : i < s + 8
      · rw [hy i h1' h2', Bool.and_false]
      · have hGe : 8 ≤ i - s := by omega
        have hF : (BitVec.ofNat 64 x.toNat).getLsbD (i - s) = false := by
          rw [BitVec.getLsbD_ofNat]
          simp only [show i - s < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt
            (Nat.pow_le_pow_right (by decide) hGe))
        simp [hF]
    · simp [h1']
  have hDisjLt : ∀ (x : UInt8) (s : Nat), s ≤ 56 →
      ∀ i, s + 8 ≤ i → (BitVec.ofNat 64 x.toNat <<< s).getLsbD i = false := by
    intro x s hsh i hi
    by_cases hi64 : i < 64
    · simp only [BitVec.getLsbD_shiftLeft, hi64, decide_true, Bool.true_and,
        show ¬ (i < s) by omega, decide_false, Bool.not_false,
        BitVec.getLsbD_ofNat, show i - s < 64 by omega]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt
        (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i - s)))
    · rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.ofNat 64 x.toNat <<< s).isLt
        (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i)))
  -- Peel all 7 ORs using hOrAdd + hByteAnd
  have hGt : ∀ (a b : Word64) (k : Nat),
      (∀ i, k ≤ i → a.getLsbD i = false) → (∀ i, k ≤ i → b.getLsbD i = false) →
      ∀ i, k ≤ i → (a ||| b).getLsbD i = false := by
    intro a b k ha hb i hi; simp [BitVec.getLsbD_or, ha i hi, hb i hi]
  have hB7 : ∀ i, 8 ≤ i → (BitVec.ofNat 64 b7.toNat).getLsbD i = false := by
    intro i hi
    by_cases hi64 : i < 64
    · rw [BitVec.getLsbD_ofNat]; simp only [hi64, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b7.toBitVec.isLt
        (Nat.pow_le_pow_right (by decide) hi))
    · rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.ofNat 64 b7.toNat).isLt
        (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i)))
  have h10 : ((BitVec.ofNat 64 b6.toNat <<< 8) &&& BitVec.ofNat 64 b7.toNat) = 0#64 :=
    hByteAnd b6 8 _ (fun i h1 _ => hB7 i h1)
  have h20 : ((BitVec.ofNat 64 b5.toNat <<< 16) &&&
      ((BitVec.ofNat 64 b6.toNat <<< 8) ||| BitVec.ofNat 64 b7.toNat)) = 0#64 :=
    hByteAnd b5 16 _ (fun i h1 _ => hGt _ _ 16 (hDisjLt b6 8 (by decide))
      (fun j hj => hB7 j (by omega)) i h1)
  have h30 : ((BitVec.ofNat 64 b4.toNat <<< 24) &&&
      ((BitVec.ofNat 64 b5.toNat <<< 16) |||
       ((BitVec.ofNat 64 b6.toNat <<< 8) ||| BitVec.ofNat 64 b7.toNat))) = 0#64 :=
    hByteAnd b4 24 _ (fun i h1 _ => hGt _ _ 24 (hDisjLt b5 16 (by decide))
      (hGt _ _ 24 (fun j hj => hDisjLt b6 8 (by decide) j (by omega))
        (fun j hj => hB7 j (by omega))) i h1)
  have h40 : ((BitVec.ofNat 64 b3.toNat <<< 32) &&&
      ((BitVec.ofNat 64 b4.toNat <<< 24) |||
       ((BitVec.ofNat 64 b5.toNat <<< 16) |||
        ((BitVec.ofNat 64 b6.toNat <<< 8) ||| BitVec.ofNat 64 b7.toNat)))) = 0#64 :=
    hByteAnd b3 32 _ (fun i h1 _ => hGt _ _ 32 (hDisjLt b4 24 (by decide))
      (hGt _ _ 32 (fun j hj => hDisjLt b5 16 (by decide) j (by omega))
        (hGt _ _ 32 (fun j hj => hDisjLt b6 8 (by decide) j (by omega))
          (fun j hj => hB7 j (by omega)))) i h1)
  have h50 : ((BitVec.ofNat 64 b2.toNat <<< 40) &&&
      ((BitVec.ofNat 64 b3.toNat <<< 32) |||
       ((BitVec.ofNat 64 b4.toNat <<< 24) |||
        ((BitVec.ofNat 64 b5.toNat <<< 16) |||
         ((BitVec.ofNat 64 b6.toNat <<< 8) ||| BitVec.ofNat 64 b7.toNat))))) = 0#64 :=
    hByteAnd b2 40 _ (fun i h1 _ => hGt _ _ 40 (hDisjLt b3 32 (by decide))
      (hGt _ _ 40 (fun j hj => hDisjLt b4 24 (by decide) j (by omega))
        (hGt _ _ 40 (fun j hj => hDisjLt b5 16 (by decide) j (by omega))
          (hGt _ _ 40 (fun j hj => hDisjLt b6 8 (by decide) j (by omega))
            (fun j hj => hB7 j (by omega))))) i h1)
  have h60 : ((BitVec.ofNat 64 b1.toNat <<< 48) &&&
      ((BitVec.ofNat 64 b2.toNat <<< 40) |||
       ((BitVec.ofNat 64 b3.toNat <<< 32) |||
        ((BitVec.ofNat 64 b4.toNat <<< 24) |||
         ((BitVec.ofNat 64 b5.toNat <<< 16) |||
          ((BitVec.ofNat 64 b6.toNat <<< 8) ||| BitVec.ofNat 64 b7.toNat)))))) = 0#64 :=
    hByteAnd b1 48 _ (fun i h1 _ => hGt _ _ 48 (hDisjLt b2 40 (by decide))
      (hGt _ _ 48 (fun j hj => hDisjLt b3 32 (by decide) j (by omega))
        (hGt _ _ 48 (fun j hj => hDisjLt b4 24 (by decide) j (by omega))
          (hGt _ _ 48 (fun j hj => hDisjLt b5 16 (by decide) j (by omega))
            (hGt _ _ 48 (fun j hj => hDisjLt b6 8 (by decide) j (by omega))
              (fun j hj => hB7 j (by omega)))))) i h1)
  have h70 : ((BitVec.ofNat 64 b0.toNat <<< 56) &&&
      ((BitVec.ofNat 64 b1.toNat <<< 48) |||
       ((BitVec.ofNat 64 b2.toNat <<< 40) |||
        ((BitVec.ofNat 64 b3.toNat <<< 32) |||
         ((BitVec.ofNat 64 b4.toNat <<< 24) |||
          ((BitVec.ofNat 64 b5.toNat <<< 16) |||
           ((BitVec.ofNat 64 b6.toNat <<< 8) ||| BitVec.ofNat 64 b7.toNat))))))) = 0#64 :=
    hByteAnd b0 56 _ (fun i h1 _ => hGt _ _ 56 (hDisjLt b1 48 (by decide))
      (hGt _ _ 56 (fun j hj => hDisjLt b2 40 (by decide) j (by omega))
        (hGt _ _ 56 (fun j hj => hDisjLt b3 32 (by decide) j (by omega))
          (hGt _ _ 56 (fun j hj => hDisjLt b4 24 (by decide) j (by omega))
            (hGt _ _ 56 (fun j hj => hDisjLt b5 16 (by decide) j (by omega))
              (hGt _ _ 56 (fun j hj => hDisjLt b6 8 (by decide) j (by omega))
                (fun j hj => hB7 j (by omega))))))) i h1)
  -- Reassociate ORs to right-associated form
  have hAssoc : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : Word64),
      x0 ||| x1 ||| x2 ||| x3 ||| x4 ||| x5 ||| x6 ||| x7 =
      x0 ||| (x1 ||| (x2 ||| (x3 ||| (x4 ||| (x5 ||| (x6 ||| x7)))))) := by
    intros; simp only [BitVec.or_assoc]
  rw [hAssoc, hOrAdd _ _ h70, hOrAdd _ _ h60, hOrAdd _ _ h50, hOrAdd _ _ h40,
    hOrAdd _ _ h30, hOrAdd _ _ h20, hOrAdd _ _ h10,
    hB b0 56 (by decide), hB b1 48 (by decide), hB b2 40 (by decide), hB b3 32 (by decide),
    hB b4 24 (by decide), hB b5 16 (by decide), hB b6 8 (by decide), BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have h7Lt : b7.toNat < 2 ^ 64 := Nat.lt_trans b7.toBitVec.isLt (by decide)
  rw [Nat.mod_eq_of_lt h7Lt]
  have h0' : b0.toNat < 256 := b0.toBitVec.isLt
  have h1' : b1.toNat < 256 := b1.toBitVec.isLt
  have h2' : b2.toNat < 256 := b2.toBitVec.isLt
  have h3' : b3.toNat < 256 := b3.toBitVec.isLt
  have h4' : b4.toNat < 256 := b4.toBitVec.isLt
  have h5' : b5.toNat < 256 := b5.toBitVec.isLt
  have h6' : b6.toNat < 256 := b6.toBitVec.isLt
  have h7' : b7.toNat < 256 := b7.toBitVec.isLt
  have hSumLt : b7.toNat + 256 * (b6.toNat + 256 * (b5.toNat + 256 * (b4.toNat + 256 *
      (b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat)))))) < 2 ^ 64 := by
    exact mul256_add_lt h7' (mul256_add_lt h6' (mul256_add_lt h5' (mul256_add_lt h4'
      (mul256_add_lt h3' (mul256_add_lt h2' (mul256_add_lt h1' h0'))))))
  rw [Nat.mod_eq_of_lt hSumLt]
  have hPoly : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Nat),
      a7 + 256 * (a6 + 256 * (a5 + 256 * (a4 + 256 *
        (a3 + 256 * (a2 + 256 * (a1 + 256 * a0)))))) =
      a0 * 2 ^ 56 + (a1 * 2 ^ 48 + (a2 * 2 ^ 40 + (a3 * 2 ^ 32 +
        (a4 * 2 ^ 24 + (a5 * 2 ^ 16 + (a6 * 2 ^ 8 + a7)))))) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    simp only [Nat.mul_add]
    have c1 : 256 * a6 = a6 * 2 ^ 8 := Nat.mul_comm _ _
    have c2 : 256 * (256 * a5) = a5 * 2 ^ 16 := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have c3 : 256 * (256 * (256 * a4)) = a4 * 2 ^ 24 := by
      simp only [← Nat.mul_assoc]; rw [Nat.mul_comm]
    have c4 : 256 * (256 * (256 * (256 * a3))) = a3 * 2 ^ 32 := by
      simp only [← Nat.mul_assoc]; rw [Nat.mul_comm]
    have c5 : 256 * (256 * (256 * (256 * (256 * a2)))) = a2 * 2 ^ 40 := by
      simp only [← Nat.mul_assoc]; rw [Nat.mul_comm]
    have c6 : 256 * (256 * (256 * (256 * (256 * (256 * a1))))) = a1 * 2 ^ 48 := by
      simp only [← Nat.mul_assoc]; rw [Nat.mul_comm]
    have c7 : 256 * (256 * (256 * (256 * (256 * (256 * (256 * a0)))))) = a0 * 2 ^ 56 := by
      simp only [← Nat.mul_assoc]; rw [Nat.mul_comm]
    rw [c1, c2, c3, c4, c5, c6, c7]
    have hRev : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : Nat),
        x7 + (x6 + (x5 + (x4 + (x3 + (x2 + (x1 + x0)))))) =
        x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + x7)))))) := by
      intro x0 x1 x2 x3 x4 x5 x6 x7; omega
    exact hRev _ _ _ _ _ _ _ _
  exact hPoly _ _ _ _ _ _ _ _

private theorem div_pow_succ (c m n : Nat) : c / m ^ n / m = c / m ^ (n + 1) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem blkOfChunk1024_eq_ofBytesBE (bs : List UInt8) (off k : Nat) (hk : k < 1024)
    (hBytes : ∀ r < 128, bs.getD (off + r) 0 = boot0ByteAt (128 * k + r)) :
    (blkOfChunk1024 (boot0ChunkAt k)).toSpec = Block512.ofBytesBE bs off := by
  have hWord : ∀ j < 16,
      BitVec.ofNat 64 (bswap64N ((boot0ChunkAt k / M64N ^ j) % M64N)) =
        readU64BE bs (off + 8 * j) := by
    intro j hj
    unfold readU64BE
    refine bswap64N_eq_bytesToU64BE (boot0ChunkAt k) j _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hBytes (8 * j) (by omega)]
      exact boot0ByteAt_toNat_chunk k (8 * j) hk (by omega)
    all_goals
      rw [Nat.add_assoc, hBytes _ (by omega)]
      exact boot0ByteAt_toNat_chunk k _ hk (by omega)
  generalize boot0ChunkAt k = c at hWord ⊢
  have hc0 : c = c / M64N ^ 0 := (Nat.div_one c).symm
  have hc1 : c / M64N = c / M64N ^ 1 := by rw [Nat.pow_one]
  have hStep : ∀ n, c / M64N ^ n / M64N = c / M64N ^ (n + 1) := div_pow_succ c M64N
  dsimp only [blkOfChunk1024, Blk512N.toSpec, Block512.ofBytesBE]
  rw [hc1, hStep 1, hStep 2, hStep 3, hStep 4, hStep 5, hStep 6, hStep 7, hStep 8, hStep 9,
      hStep 10, hStep 11, hStep 12, hStep 13, hStep 14]
  have h0 := hWord 0 (by decide); rw [Nat.pow_zero, Nat.div_one, Nat.mul_zero] at h0
  rw [show off + 0 = off by rfl] at h0 ⊢
  rw [h0, hWord 1 (by decide), hWord 2 (by decide), hWord 3 (by decide), hWord 4 (by decide),
      hWord 5 (by decide), hWord 6 (by decide), hWord 7 (by decide), hWord 8 (by decide),
      hWord 9 (by decide), hWord 10 (by decide), hWord 11 (by decide), hWord 12 (by decide),
      hWord 13 (by decide), hWord 14 (by decide), hWord 15 (by decide)]

private theorem iterateIdx_eq_sha512CompressBlocks (f : Nat → St512N → St512N) (padded : List UInt8)
    (hfV : ∀ idx st, st.Valid → (f idx st).Valid) :
    ∀ (n start off : Nat) (st : St512N),
      st.Valid →
      (∀ i < n, ∀ s : St512N, s.Valid →
        (f (start + i) s).toSpec =
          sha512Compress s.toSpec (Block512.ofBytesBE padded (off + 128 * i))) →
      (iterateIdx f n start st).toSpec = sha512CompressBlocks n st.toSpec padded off
  | 0, _, _, _, _, _ => rfl
  | n + 1, start, off, st, hV, hStep => by
    dsimp only [iterateIdx, sha512CompressBlocks]
    have h0 := hStep 0 (by omega) st hV
    simp only [Nat.add_zero, Nat.mul_zero] at h0
    rw [iterateIdx_eq_sha512CompressBlocks f padded hfV n (start + 1) (off + 128) (f start st)
          (hfV start st hV)
          (fun i hi s hs => by
            have h1 := hStep (i + 1) (by omega) s hs
            rw [show start + 1 + i = start + (i + 1) by omega,
                show off + 128 + 128 * i = off + 128 * (i + 1) by omega]
            exact h1), h0]

/-- Bridge `compressBoot0ChunksN` to `Sha512.Spec.sha512CompressBlocks` on any padded list
agreeing with `boot0ByteAt` on `[128 * start .. 128 * (start + n))`. -/
theorem compressBoot0ChunksN_eq_spec (padded : List UInt8)
    (n start off : Nat) (st : St512N)
    (hLe : start + n ≤ 1024) (hV : st.Valid)
    (hAgree : ∀ i < 128 * n, padded.getD (off + i) 0 = boot0ByteAt (128 * start + i)) :
    (compressBoot0ChunksN n start st).toSpec =
      sha512CompressBlocks n st.toSpec padded off := by
  unfold compressBoot0ChunksN
  refine iterateIdx_eq_sha512CompressBlocks _ padded (fun _ _ _ => sha512CompressN_valid _ _)
    n start off st hV (fun i hi s hs => ?_)
  have hBlk : (blkOfChunk1024 (boot0ChunkAt (start + i))).toSpec =
      Block512.ofBytesBE padded (off + 128 * i) :=
    blkOfChunk1024_eq_ofBytesBE padded (off + 128 * i) (start + i) (by omega)
      (fun r hr => by
        rw [Nat.add_assoc, show 128 * (start + i) + r = 128 * start + (128 * i + r) by omega]
        exact hAgree (128 * i + r) (by omega))
  rw [sha512CompressN_eq s _ hs (blkOfChunk1024_valid _), hBlk]

private theorem iterateIdx_shift_const {α : Type} (f : α → α) :
    ∀ (m a b : Nat) (x : α), iterateIdx (fun _ y => f y) m a x = iterateIdx (fun _ y => f y) m b x
  | 0, _, _, _ => rfl
  | m + 1, a, b, x => iterateIdx_shift_const f m (a + 1) (b + 1) (f x)

private theorem iterateConst_eq_iterateIdx {α : Type} (f : α → α) :
    ∀ (k : Nat) (s : α), iterateConst f k s = iterateIdx (fun _ x => f x) k 0 s
  | 0, _ => rfl
  | k + 1, s => by
    dsimp only [iterateConst, iterateIdx]
    rw [iterateConst_eq_iterateIdx f k (f s), iterateIdx_shift_const f k 0 1 (f s)]

/-- Bridge `compressZeroBlocksN` to `Sha512.Spec.sha512CompressBlocks` on any all-zero slice. -/
theorem compressZeroBlocksN_eq_spec (padded : List UInt8)
    (n off : Nat) (st : St512N) (hV : st.Valid)
    (hZero : ∀ i < 128 * n, padded.getD (off + i) 0 = 0) :
    (compressZeroBlocksN n st).toSpec =
      sha512CompressBlocks n st.toSpec padded off := by
  unfold compressZeroBlocksN
  rw [iterateConst_eq_iterateIdx (fun x => sha512CompressN x zeroBlk512N) n st]
  refine iterateIdx_eq_sha512CompressBlocks _ padded (fun _ _ _ => sha512CompressN_valid _ _)
    n 0 off st hV (fun i hi s hs => ?_)
  have hBlk : zeroBlk512N.toSpec = Block512.ofBytesBE padded (off + 128 * i) := by
    have hRead0 : ∀ j < 16, readU64BE padded (off + 128 * i + 8 * j) = 0#64 := by
      intro j hj; unfold readU64BE
      have hb : ∀ d < 8, padded.getD (off + 128 * i + 8 * j + d) 0 = 0 := fun d hd => by
        rw [show off + 128 * i + 8 * j + d = off + (128 * i + 8 * j + d) by omega]
        exact hZero _ (by omega)
      have hb0 : padded.getD (off + 128 * i + 8 * j) 0 = 0 := by
        simpa [Nat.add_zero] using hb 0 (by decide)
      rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
          hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
      rfl
    dsimp only [zeroBlk512N, Blk512N.toSpec, Block512.ofBytesBE]
    have h0 := hRead0 0 (by decide); have h1 := hRead0 1 (by decide)
    have h2 := hRead0 2 (by decide); have h3 := hRead0 3 (by decide)
    have h4 := hRead0 4 (by decide); have h5 := hRead0 5 (by decide)
    have h6 := hRead0 6 (by decide); have h7 := hRead0 7 (by decide)
    have h8 := hRead0 8 (by decide); have h9 := hRead0 9 (by decide)
    have h10 := hRead0 10 (by decide); have h11 := hRead0 11 (by decide)
    have h12 := hRead0 12 (by decide); have h13 := hRead0 13 (by decide)
    have h14 := hRead0 14 (by decide); have h15 := hRead0 15 (by decide)
    rw [show off + 128 * i + 0 = off + 128 * i + 8 * 0 by rfl, h0,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  rw [sha512CompressN_eq s _ hs zeroBlk512N_valid, hBlk]

/-- Split `sha512CompressBlocks (n1 + n2)` into two sequential stages. -/
theorem sha512CompressBlocks_add (n1 n2 : Nat) (st : State512) (padded : List UInt8) (off : Nat) :
    sha512CompressBlocks (n1 + n2) st padded off =
      sha512CompressBlocks n2 (sha512CompressBlocks n1 st padded off) padded (off + 128 * n1) := by
  induction n1 generalizing st off with
  | zero => simp [sha512CompressBlocks]
  | succ n1 ih =>
    rw [Nat.succ_add, sha512CompressBlocks, sha512CompressBlocks, ih]
    congr 1; omega

private theorem mkBytesOfFn_toList_length (n : Nat) (f : Nat → UInt8) :
    (mkBytesOfFn n f).data.toList.length = n := by
  simp [mkBytesOfFn]

private theorem mkBytesOfFn_toList_getD (n : Nat) (f : Nat → UInt8) (i : Nat) (hi : i < n) :
    (mkBytesOfFn n f).data.toList.getD i 0 = f i := by
  have hi' : i < (mkBytesOfFn n f).data.toList.length := by rwa [mkBytesOfFn_toList_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  dsimp only [Option.getD]
  rw [Array.getElem_toList]
  have hi'' : i < (Array.ofFn fun j : Fin n => f j.val).size := by
    simpa [Array.size_ofFn] using hi
  change (Array.ofFn fun j : Fin n => f j.val)[i]'hi'' = f i
  exact Array.getElem_ofFn hi''

private theorem append_replicate_zero_length (xs : List UInt8) (n m : Nat) (hLen : xs.length = n) :
    (xs ++ List.replicate m (0 : UInt8)).length = n + m := by
  rw [List.length_append, hLen, List.length_replicate]

private theorem append_replicate_zero_getD (xs : List UInt8) (n m i : Nat) (f : Nat → UInt8)
    (hLen : xs.length = n) (hIn : ∀ j < n, xs.getD j 0 = f j) (hOut : ∀ j, n ≤ j → f j = 0)
    (hi : i < n + m) :
    (xs ++ List.replicate m (0 : UInt8)).getD i 0 = f i := by
  by_cases hlt : i < n
  · have hlt' : i < xs.length := by rwa [hLen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt', ← List.getD_eq_getElem?_getD]
    exact hIn i hlt
  · have hge : xs.length ≤ i := by rw [hLen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.getElem?_replicate]
    have hlt2 : i - xs.length < m := by rw [hLen]; omega
    simp only [hlt2, ↓reduceIte, Option.getD]
    exact (hOut i (by omega)).symm

private theorem drop_list_getD (xs : List UInt8) (k i : Nat) :
    (xs.drop k).getD i 0 = xs.getD (k + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- Helper: `bao1xBoot0Bytes.data.toList.length = 93296`. -/
private theorem bao1xBoot0Bytes_toList_length :
    bao1xBoot0Bytes.data.toList.length = bao1xBoot0Size :=
  mkBytesOfFn_toList_length bao1xBoot0Size boot0ByteAt

/-- Helper: `bao1xBoot0Bytes.data.toList.getD i 0 = boot0ByteAt i` for all `i < 93296`. -/
private theorem bao1xBoot0Bytes_toList_getD (i : Nat) (hi : i < bao1xBoot0Size) :
    bao1xBoot0Bytes.data.toList.getD i 0 = boot0ByteAt i :=
  mkBytesOfFn_toList_getD bao1xBoot0Size boot0ByteAt i hi

theorem bao1xBoot0PartitionBytes_length :
    bao1xBoot0PartitionBytes.length = bao1xBoot0PartitionSize := by
  rw [bao1xBoot0PartitionBytes,
    append_replicate_zero_length _ _ _ bao1xBoot0Bytes_toList_length]
  unfold bao1xBoot0PartitionSize bao1xBoot0Size; decide

theorem bao1xBoot0PartitionBytes_getD (i : Nat) (hi : i < bao1xBoot0PartitionSize) :
    bao1xBoot0PartitionBytes.getD i 0 = boot0ByteAt i := by
  have hi' : i < bao1xBoot0Size + (bao1xBoot0PartitionSize - bao1xBoot0Size) := by
    unfold bao1xBoot0PartitionSize at hi; unfold bao1xBoot0PartitionSize bao1xBoot0Size; omega
  exact append_replicate_zero_getD bao1xBoot0Bytes.data.toList bao1xBoot0Size
    (bao1xBoot0PartitionSize - bao1xBoot0Size) i boot0ByteAt
    bao1xBoot0Bytes_toList_length bao1xBoot0Bytes_toList_getD
    (fun j hj => by unfold boot0ByteAt; simp [show ¬ j < bao1xBoot0Size by omega]) hi'

theorem bao1xBoot0CodeOnlyBytes_length : bao1xBoot0CodeOnlyBytes.length = 92528 := by
  unfold bao1xBoot0CodeOnlyBytes bao1xBoot0CodeOff
  rw [List.length_drop, bao1xBoot0Bytes_toList_length]
  unfold bao1xBoot0Size; decide

theorem bao1xBoot0CodeOnlyBytes_getD (i : Nat) (hi : i < 92528) :
    bao1xBoot0CodeOnlyBytes.getD i 0 = boot0ByteAt (0x300 + i) := by
  unfold bao1xBoot0CodeOnlyBytes bao1xBoot0CodeOff
  rw [drop_list_getD]
  exact bao1xBoot0Bytes_toList_getD (0x300 + i) (by unfold bao1xBoot0Size; omega)

/-- Parametric length of `sha512Pad msg` (never unfolds `msg`). -/
theorem sha512Pad_length (msg : List UInt8) (len : Nat) (hLen : msg.length = len) :
    (sha512Pad msg).length = len + 1 + sha512ZeroPadCount len + 16 := by
  unfold sha512Pad
  have hu : (u128ToBytesBE (8 * len)).length = 16 := rfl
  simp only [List.length_append, List.length_singleton, List.length_replicate, hLen, hu]

/-- Parametric prefix byte read of `sha512Pad msg` (never unfolds `msg`). -/
theorem sha512Pad_getD_left (msg : List UInt8) (i : Nat) (hi : i < msg.length) :
    (sha512Pad msg).getD i 0 = msg.getD i 0 := by
  unfold sha512Pad
  simp only [List.append_assoc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

/-- Parametric suffix byte read of `sha512Pad msg` (never unfolds `msg`). -/
theorem sha512Pad_getD_right (msg : List UInt8) (len i : Nat) (hLen : msg.length = len)
    (hi : len ≤ i) :
    (sha512Pad msg).getD i 0 =
      ([0x80] ++ List.replicate (sha512ZeroPadCount len) 0 ++ u128ToBytesBE (8 * len)).getD
        (i - len) 0 := by
  unfold sha512Pad
  simp only [List.append_assoc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      hLen, ← List.getD_eq_getElem?_getD]

/-- Parametric top-level `sha512` assembly (never unfolds `msg`). -/
theorem sha512_of_blocks (msg : List UInt8) (n : Nat)
    (hPadLen : (sha512Pad msg).length / 128 = n)
    (st : State512) (hComp : sha512CompressBlocks n initState512 (sha512Pad msg) 0 = st)
    (out : List UInt8) (hOut : st.toBytesBE = out) :
    sha512 msg = out := by
  unfold sha512; dsimp only; rw [hPadLen, hComp, hOut]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
