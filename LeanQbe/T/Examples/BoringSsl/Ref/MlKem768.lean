/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure FIPS 202 Keccak / FIPS 203 ML-KEM-768 & RFC 10024 `X25519MLKEM768` (`BoringSsl.Ref.MlKem768`)

Self-contained, pure `[P-Ref]` specification (`0` theorems/tactics, `0` `meta import`, `0`
`Src`/`Spec`/`Proof`/`Kraken` imports) written to read top-to-bottom like **FIPS 202**,
**FIPS 203 (ML-KEM-768)**, and **RFC 10024 (`X25519MLKEM768`, NamedGroup `0x11EC`)**:

1. **Parameters & Wire Constants**: `q = 3329`, `n = 256`, `k = 3`, `η₁ = η₂ = 2`,
   `d_u = 10`, `d_v = 4`, `MLKEM768` key/ciphertext sizes (`1184` / `2400` / `1088` / `32` B),
   and `X25519MLKEM768` hybrid sizes (`1216` B client share, `1120` B server share, `64` B secret).
2. **FIPS 202 Keccak-f[1600] & Sponge**: `keccakTheta`, `keccakRhoPi`, `keccakChi`, `keccakIota`,
   `keccakF1600`, `keccakSponge`, `sha3_256` (`H`), `sha3_512` (`G`), `shake128` (`XOF`), and
   `shake256` (`PRF` / `J`).
3. **ML-KEM Ring Arithmetic & NTT (FIPS 203 §4.2–§4.3)**: `bitRev7`, `nttRoot`, `invNttRoot`,
   `modRoot`, `reduceBarrettPartial`/`reduceBarrett`, `ntt` (Alg. 9), `invNtt` (Alg. 10),
   `baseCaseMultiply` / `multiplyNTTs` (Algs. 11–12), and module matrix/vector products.
4. **Compression, Serialization, & Sampling (FIPS 203 §4.2.1–§4.2.2)**: `compress`, `decompress`,
   `byteEncode` (Alg. 5), `byteDecode` (Alg. 6), `byteDecode12Checked` (encapsulation-key modulus
   check `< 3329`), `sampleNTT` (Alg. 7), and `samplePolyCBD2` (Alg. 8).
5. **K-PKE & ML-KEM-768 (FIPS 203 Algs. 13–18)**: `kpkeKeyGen`, `kpkeEncrypt`, `kpkeDecrypt`,
   `mlkem768KeyGenInternal`, `mlkem768EncapsInternal`, and `mlkem768DecapsInternal` (with FO
   implicit rejection `J(z || c)`).
6. **RFC 10024 `X25519MLKEM768` (`0x11EC`) Hybrid Combiner (`ssl/ssl_key_share.cc:196-286`)**:
   Exact BoringSSL / RFC 10024 wire concatenation order:
   - Client `key_share` (`1216` B): `mlkem768_ek (1184 B) || x25519_pub (32 B)`
   - Server `key_share` (`1120` B): `mlkem768_ct (1088 B) || x25519_pub (32 B)`
   - Shared secret (`64` B): `mlkem768_ss (32 B) || x25519_ss (32 B)`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. FIPS 203 ML-KEM-768 & RFC 10024 Constants -/

/-- TLS 1.3 `NamedGroup` codepoint for `X25519MLKEM768` (`include/openssl/ssl.h`). -/
def namedGroupX25519MlKem768 : UInt16 := 0x11ec

def mlkemQ : Nat := 3329
def mlkemHalfQ : Nat := 1664
def mlkemN : Nat := 256
def mlkemK : Nat := 3
def mlkemEta1 : Nat := 2
def mlkemEta2 : Nat := 2
def mlkemDu : Nat := 10
def mlkemDv : Nat := 4
def mlkemZeta : Nat := 17
def mlkemInv128 : Nat := 3303
def mlkemBarrettMult : Nat := 1290167

def mlkemSeedBytes : Nat := 64
def mlkemEntropyBytes : Nat := 32
def mlkemSharedSecretBytes : Nat := 32
def mlkem768EkBytes : Nat := 1184
def mlkem768DkPkeBytes : Nat := 1152
def mlkem768DkBytes : Nat := 2400
def mlkem768CtBytes : Nat := 1088

def x25519KeyBytes : Nat := 32
def x25519MlKem768ClientShareBytes : Nat := 1216
def x25519MlKem768ServerShareBytes : Nat := 1120
def x25519MlKem768SharedBytes : Nat := 64

/-! ## 2. FIPS 202 Keccak-f[1600] & Sponge (`SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256`) -/

/-- 25-lane `Keccak-f[1600]` state stored in row-major order `state[5 * y + x]`. -/
abbrev KeccakState := List UInt64

def keccakZeroState : KeccakState := List.replicate 25 0

/-- Exact 24-round `ι` step constants (`crypto/fipsmodule/keccak/keccak.cc.inc:139-148`). -/
def keccakRC : List UInt64 :=
  [ 0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008 ]

/-- `ρ` rotation offsets indexed by row-major lane `5 * y + x` (FIPS 202 Table 2). -/
def keccakRhoOffsets : List Nat :=
  [  0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14 ]

/-- 64-bit left rotation `ROTL64(x, r)` for `0 ≤ r < 64`. -/
def rotl64 (x : UInt64) (r : Nat) : UInt64 :=
  let s := r % 64
  if s == 0 then x
  else (x <<< UInt64.ofNat s) ||| (x >>> UInt64.ofNat (64 - s))

/-- Read lane `(x, y)` from row-major `KeccakState`. -/
def laneAt (st : KeccakState) (x y : Nat) : UInt64 :=
  st.getD (5 * (y % 5) + (x % 5)) 0

/-- Keccak `θ` step (FIPS 202 §3.2.1). -/
def keccakTheta (st : KeccakState) : KeccakState :=
  let c : Nat → UInt64 := fun x =>
    laneAt st x 0 ^^^ laneAt st x 1 ^^^ laneAt st x 2 ^^^ laneAt st x 3 ^^^ laneAt st x 4
  let d : Nat → UInt64 := fun x =>
    c ((x + 4) % 5) ^^^ rotl64 (c ((x + 1) % 5)) 1
  (List.range 25).map fun idx =>
    let x := idx % 5
    st.getD idx 0 ^^^ d x

/-- Keccak combined `ρ` and `π` steps (FIPS 202 §3.2.2–§3.2.3):
forward map `(x, y) ↦ (y, (2*x + 3*y) % 5)` has inverse `(x', y') ↦ ((x' + 3*y') % 5, x')`
since `2 * 3 ≡ 1 (mod 5)`. -/
def keccakRhoPi (st : KeccakState) : KeccakState :=
  (List.range 25).map fun dstIdx =>
    let x' := dstIdx % 5
    let y' := dstIdx / 5
    let srcX := (x' + 3 * y') % 5
    let srcY := x'
    let srcIdx := 5 * srcY + srcX
    rotl64 (st.getD srcIdx 0) (keccakRhoOffsets.getD srcIdx 0)

/-- Keccak `χ` step (FIPS 202 §3.2.4). -/
def keccakChi (st : KeccakState) : KeccakState :=
  (List.range 25).map fun idx =>
    let x := idx % 5
    let y := idx / 5
    let a0 := laneAt st x y
    let a1 := laneAt st ((x + 1) % 5) y
    let a2 := laneAt st ((x + 2) % 5) y
    a0 ^^^ ((~~~a1) &&& a2)

/-- Keccak `ι` step (FIPS 202 §3.2.5). -/
def keccakIota (round : Nat) (st : KeccakState) : KeccakState :=
  match st with
  | s0 :: rest => (s0 ^^^ keccakRC.getD round 0) :: rest
  | [] => []

/-- Single `Keccak-f[1600]` round `ι ∘ χ ∘ π ∘ ρ ∘ θ`. -/
def keccakRound (round : Nat) (st : KeccakState) : KeccakState :=
  keccakIota round (keccakChi (keccakRhoPi (keccakTheta st)))

/-- Full 24-round `Keccak-f[1600]` permutation (FIPS 202 §3.3). -/
def keccakF1600 (st : KeccakState) : KeccakState :=
  (List.range 24).foldl (fun acc r => keccakRound r acc) st

/-- BoringSSL 24-step in-place `π` destination lane cycle (`keccak.cc.inc:73-77`). -/
def keccakPiIdx : List Nat :=
  [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
   15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1]

/-- BoringSSL 24-step in-place `ρ` rotation offsets (`keccak.cc.inc:79-83`). -/
def keccakRhoRot : List Nat :=
  [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
   27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44]

/-- BoringSSL 24-step in-place `ρ`/`π` cycle (`keccak.cc.inc:85-92`). -/
def keccakRhoPiInPlace (st : KeccakState) : KeccakState :=
  ((List.range 24).foldl (fun (acc : KeccakState × UInt64) step =>
    let idx := keccakPiIdx.getD step 0
    let rot := keccakRhoRot.getD step 0
    let cur := acc.1.getD idx 0
    (acc.1.set idx (rotl64 acc.2 rot), cur)) (st, st.getD 1 0)).1

/-- Single `Keccak-f[1600]` round using BoringSSL's in-place `ρ`/`π` cycle. -/
def keccakRoundInPlace (round : Nat) (st : KeccakState) : KeccakState :=
  keccakIota round (keccakChi (keccakRhoPiInPlace (keccakTheta st)))

/-- Full 24-round `Keccak-f[1600]` permutation using BoringSSL's in-place `ρ`/`π` cycle. -/
def keccakF1600InPlace (st : KeccakState) : KeccakState :=
  (List.range 24).foldl (fun acc r => keccakRoundInPlace r acc) st

/-- Decode 8 little-endian bytes starting at offset `off` into a `UInt64` lane. -/
def loadU64LE (bs : List UInt8) (off : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc j => acc ||| (UInt64.ofNat (bs.getD (off + j) 0).toNat <<< UInt64.ofNat (8 * j)))
    0

/-- Encode a `UInt64` lane into 8 little-endian bytes. -/
def storeU64LE (w : UInt64) : List UInt8 :=
  (List.range 8).map fun j => UInt8.ofNat ((w >>> UInt64.ofNat (8 * j)).toNat % 256)

/-- XOR a `rate`-byte block (little-endian lanes) into the first `rate / 8` lanes of `st`. -/
def xorRateBlock (st : KeccakState) (blk : List UInt8) (rate : Nat) : KeccakState :=
  let rateLanes := rate / 8
  (List.range 25).map fun i =>
    if i < rateLanes then st.getD i 0 ^^^ loadU64LE blk (8 * i)
    else st.getD i 0

/-- Pad `msg` using `pad10*1` with domain-separation byte `domainSep` (`0x06` SHA-3, `0x1f` SHAKE)
to an exact multiple of `rate` bytes (`rate > 0`). -/
def keccakPad (rate : Nat) (domainSep : UInt8) (msg : List UInt8) : List UInt8 :=
  let rem := msg.length % rate
  let padLen := rate - rem
  if padLen == 1 then
    msg ++ [domainSep ||| 0x80]
  else
    msg ++ [domainSep] ++ List.replicate (padLen - 2) 0 ++ [0x80]

/-- Absorb padded blocks of length `rate` into `st`, bounded structurally by `fuel`. -/
def keccakAbsorbAux (rate : Nat) : Nat → KeccakState → List UInt8 → KeccakState
  | 0, st, _ => st
  | fuel + 1, st, bs =>
    if bs.isEmpty then st
    else
      let st' := keccakF1600 (xorRateBlock st (bs.take rate) rate)
      keccakAbsorbAux rate fuel st' (bs.drop rate)

/-- Squeeze `numBlocks` blocks of `rate` bytes from `st`. -/
def keccakSqueezeAux (rate : Nat) : Nat → KeccakState → List UInt8
  | 0, _ => []
  | n + 1, st =>
    let rateLanes := rate / 8
    let blk := ((List.range rateLanes).map fun i => storeU64LE (st.getD i 0)).flatten
    blk ++ keccakSqueezeAux rate n (keccakF1600 st)

/-- FIPS 202 sponge construction `Keccak[c](msg || dom, outLen)`. -/
def keccakSponge (rate : Nat) (domainSep : UInt8) (outLen : Nat)
    (msg : List UInt8) : List UInt8 :=
  let padded := keccakPad rate domainSep msg
  let numInBlocks := padded.length / rate
  let st := keccakAbsorbAux rate numInBlocks keccakZeroState padded
  let numOutBlocks := (outLen + rate - 1) / rate
  (keccakSqueezeAux rate numOutBlocks st).take outLen

/-- FIPS 202 `SHA3-256` (`H` in FIPS 203 §4.1; rate `136`, domain `0x06`, output `32` B). -/
def sha3_256 (msg : List UInt8) : List UInt8 :=
  keccakSponge 136 0x06 32 msg

/-- FIPS 202 `SHA3-512` (`G` in FIPS 203 §4.1; rate `72`, domain `0x06`, output `64` B). -/
def sha3_512 (msg : List UInt8) : List UInt8 :=
  keccakSponge 72 0x06 64 msg

/-- FIPS 202 `SHAKE128` (`XOF` in FIPS 203 §4.1; rate `168`, domain `0x1f`). -/
def shake128 (outLen : Nat) (msg : List UInt8) : List UInt8 :=
  keccakSponge 168 0x1f outLen msg

/-- FIPS 202 `SHAKE256` (`PRF` / `J` in FIPS 203 §4.1; rate `136`, domain `0x1f`). -/
def shake256 (outLen : Nat) (msg : List UInt8) : List UInt8 :=
  keccakSponge 136 0x1f outLen msg

/-- FIPS 203 §4.1 `PRF_2(s, b) = SHAKE256(s || [b], 128)`. -/
def prfEta2 (seed32 : List UInt8) (ctr : UInt8) : List UInt8 :=
  shake256 128 (seed32 ++ [ctr])

/-- FIPS 203 §4.1 `J(s) = SHAKE256(s, 32)`. -/
def kdfJ (input : List UInt8) : List UInt8 :=
  shake256 32 input

/-! ## 3. ML-KEM Ring $\mathbb{Z}_{3329}[X]/(X^{256}+1)$ & NTT (FIPS 203 §4.2–§4.3) -/

/-- Degree-256 polynomial over $\mathbb{Z}_{3329}$ (list of 256 canonical `Nat` coefficients). -/
abbrev Poly := List Nat

/-- Length-3 module vector (`RANK = 3` for ML-KEM-768). -/
abbrev PolyVec := List Poly

/-- `3 × 3` module matrix stored row-major (`A_hat[row][col]`). -/
abbrev PolyMat := List PolyVec

/-- 7-bit bit-reversal `BitRev_7(i)` (FIPS 203 §4.3). -/
def bitRev7 (i : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc * 2 + ((i / (2 ^ b)) % 2)) 0

/-- Total modular exponentiation `base^exp mod m` via structural recursion on `exp`. -/
def powMod (base : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | exp + 1, m => (base * powMod base exp m) % m

/-- Forward NTT twiddle factor `ζ^{BitRev_7(i)} mod 3329` (`kNTTRoots[i]`). -/
def nttRoot (i : Nat) : Nat :=
  powMod mlkemZeta (bitRev7 i) mlkemQ

/-- Inverse NTT twiddle factor `ζ^{-BitRev_7(i)} ≡ ζ^{256 - BitRev_7(i)} mod 3329`. -/
def invNttRoot (i : Nat) : Nat :=
  powMod mlkemZeta (256 - bitRev7 i) mlkemQ

/-- Base-case quadratic-factor root `ζ^{2·BitRev_7(i) + 1} mod 3329` (`kModRoots[i]`). -/
def modRoot (i : Nat) : Nat :=
  powMod mlkemZeta (2 * bitRev7 i + 1) mlkemQ

/-- BoringSSL `reduce_partial` (`mlkem.cc.inc:230-235`): Barrett step `< 2 * q`. -/
def reduceBarrettPartial (x : Nat) : Nat :=
  let quot := (x * mlkemBarrettMult) / (2 ^ 32)
  x - quot * mlkemQ

/-- BoringSSL `reduce_once` (`mlkem.cc.inc:212-226`): conditional subtraction for `x < 2 * q`. -/
def reduceOnce (x : Nat) : Nat :=
  if x < mlkemQ then x else x - mlkemQ

/-- BoringSSL `reduce` (`mlkem.cc.inc:239`): constant-time Barrett reduction mod `3329`. -/
def reduceBarrett (x : Nat) : Nat :=
  reduceOnce (reduceBarrettPartial x)

/-- Coefficient-wise modular addition `(a + b) mod q`. -/
def polyAdd (a b : Poly) : Poly :=
  (List.range mlkemN).map fun i => (a.getD i 0 + b.getD i 0) % mlkemQ

/-- Coefficient-wise modular subtraction `(a - b) mod q`. -/
def polySub (a b : Poly) : Poly :=
  (List.range mlkemN).map fun i => (a.getD i 0 + mlkemQ - (b.getD i 0 % mlkemQ)) % mlkemQ

/-- Single Cooley-Tukey butterfly layer of `NTT`
(`step ∈ {1,2,4,8,16,32,64}`, `offset = 128/step`). -/
def nttLayer (f : Poly) (step offset : Nat) : Poly :=
  (List.range mlkemN).map fun idx =>
    let blockSize := 2 * offset
    let blk := idx / blockSize
    let pos := idx % blockSize
    let root := nttRoot (step + blk)
    if pos < offset then
      let a := f.getD idx 0
      let b := f.getD (idx + offset) 0
      (a + root * b) % mlkemQ
    else
      let a := f.getD (idx - offset) 0
      let b := f.getD idx 0
      (a + mlkemQ - (root * b) % mlkemQ) % mlkemQ

/-- FIPS 203 Algorithm 9 (`NTT`): maps `R_q` to `T_q` (128 quadratic factors in `GF(3329^2)`). -/
def ntt (f : Poly) : Poly :=
  let layers := [(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2)]
  layers.foldl (fun acc (step, off) => nttLayer acc step off) (f.map (· % mlkemQ))

/-- Single Gentleman-Sande butterfly layer of `NTT⁻¹` (`mlkem.cc.inc:313-340`). -/
def invNttLayer (f : Poly) (step offset : Nat) : Poly :=
  (List.range mlkemN).map fun idx =>
    let blockSize := 2 * offset
    let blk := idx / blockSize
    let pos := idx % blockSize
    let root := invNttRoot (step + blk)
    if pos < offset then
      let even := f.getD idx 0
      let odd := f.getD (idx + offset) 0
      (even + odd) % mlkemQ
    else
      let even := f.getD (idx - offset) 0
      let odd := f.getD idx 0
      (root * ((even + mlkemQ - (odd % mlkemQ)) % mlkemQ)) % mlkemQ

/-- FIPS 203 Algorithm 10 (`NTT⁻¹`): inverse NTT scaled by `128⁻¹ ≡ 3303 (mod 3329)`. -/
def invNtt (f : Poly) : Poly :=
  let layers := [(64, 2), (32, 4), (16, 8), (8, 16), (4, 32), (2, 64), (1, 128)]
  let raw := layers.foldl (fun acc (step, off) => invNttLayer acc step off) (f.map (· % mlkemQ))
  raw.map fun c => (c * mlkemInv128) % mlkemQ

/-- FIPS 203 Algorithm 12 (`BaseCaseMultiply`) in `GF(3329)[X] / (X^2 - γ)`. -/
def baseCaseMultiply (a0 a1 b0 b1 gamma : Nat) : Nat × Nat :=
  ((a0 * b0 + a1 * b1 * gamma) % mlkemQ, (a0 * b1 + a1 * b0) % mlkemQ)

/-- FIPS 203 Algorithm 11 (`MultiplyNTTs`): pointwise product of two NTT-domain polynomials. -/
def multiplyNTTs (f g : Poly) : Poly :=
  ((List.range 128).map fun i =>
    let (c0, c1) := baseCaseMultiply
      (f.getD (2 * i) 0) (f.getD (2 * i + 1) 0)
      (g.getD (2 * i) 0) (g.getD (2 * i + 1) 0) (modRoot i)
    [c0, c1]).flatten

/-- Negacyclic polynomial multiplication in $\mathbb{Z}_{3329}[X]/(X^{256}+1)$. -/
def negacyclicMul (f g : Poly) : Poly :=
  (List.range mlkemN).map fun k =>
    let pos := (List.range (k + 1)).foldl
      (fun acc i => (acc + f.getD i 0 * g.getD (k - i) 0) % mlkemQ) 0
    let neg := (List.range (mlkemN - 1 - k)).foldl
      (fun acc j =>
        let i := k + 1 + j
        (acc + f.getD i 0 * g.getD (mlkemN + k - i) 0) % mlkemQ) 0
    (pos + mlkemQ - neg) % mlkemQ

/-- Zero polynomial `0 ∈ R_q`. -/
def polyZero : Poly := List.replicate mlkemN 0

/-- Vector NTT / inverse-NTT / addition. -/
def vecNtt (v : PolyVec) : PolyVec := v.map ntt
def vecInvNtt (v : PolyVec) : PolyVec := v.map invNtt

def vecAdd (a b : PolyVec) : PolyVec :=
  (List.range mlkemK).map fun i => polyAdd (a.getD i polyZero) (b.getD i polyZero)

/-- NTT-domain inner product `⟨u, v⟩ = ∑_{i=0}^{k-1} u[i] ∘ v[i]`. -/
def vecInnerProdNTT (u v : PolyVec) : Poly :=
  (List.range mlkemK).foldl
    (fun acc i => polyAdd acc (multiplyNTTs (u.getD i polyZero) (v.getD i polyZero)))
    polyZero

/-- NTT-domain matrix-vector product `(A · s)[i] = ∑_j A[i][j] ∘ s[j]`. -/
def matVecMulNTT (a : PolyMat) (s : PolyVec) : PolyVec :=
  (List.range mlkemK).map fun i =>
    let row := a.getD i []
    vecInnerProdNTT row s

/-- NTT-domain transposed matrix-vector product `(Aᵀ · r)[i] = ∑_j A[j][i] ∘ r[j]`. -/
def matTransVecMulNTT (a : PolyMat) (r : PolyVec) : PolyVec :=
  (List.range mlkemK).map fun i =>
    let col := (List.range mlkemK).map fun j => (a.getD j []).getD i polyZero
    vecInnerProdNTT col r

/-! ## 4. Compression, Bit/Byte Codecs, & Sampling (FIPS 203 §4.2.1–§4.2.2) -/

/-- FIPS 203 §4.2.1 `Compress_d(x) = ⌈(2^d / q) · x⌋ mod 2^d`. -/
def compress (d x : Nat) : Nat :=
  ((x * (2 ^ (d + 1)) + mlkemQ) / (2 * mlkemQ)) % (2 ^ d)

/-- BoringSSL constant-time Barrett compression (`mlkem.cc.inc:1058-1072`). -/
def compressBarrett (d x : Nat) : Nat :=
  let shifted := x * (2 ^ d)
  let quot := (shifted * mlkemBarrettMult) / (2 ^ 32)
  let rem := shifted - quot * mlkemQ
  let quot1 := quot + (if rem > mlkemHalfQ then 1 else 0)
  let quot2 := quot1 + (if rem > mlkemQ + mlkemHalfQ then 1 else 0)
  quot2 % (2 ^ d)

/-- FIPS 203 §4.2.1 `Decompress_d(y) = ⌈(q / 2^d) · y⌋`. -/
def decompress (d y : Nat) : Nat :=
  (y * mlkemQ + 2 ^ (d - 1)) / (2 ^ d)

def polyCompress (d : Nat) (f : Poly) : Poly := f.map (compress d)
def polyDecompress (d : Nat) (f : Poly) : Poly := f.map (decompress d)
def vecCompress (d : Nat) (v : PolyVec) : PolyVec := v.map (polyCompress d)
def vecDecompress (d : Nat) (v : PolyVec) : PolyVec := v.map (polyDecompress d)

/-- FIPS 203 Algorithm 3 (`BytesToBits`): LSB-first bit unpacking. -/
def bytesToBits (bs : List UInt8) : List Nat :=
  (bs.map fun b => (List.range 8).map fun j => (b.toNat / (2 ^ j)) % 2).flatten

/-- FIPS 203 Algorithm 4 (`BitsToBytes`): LSB-first bit packing into bytes. -/
def bitsToBytes (bits : List Nat) : List UInt8 :=
  let numBytes := bits.length / 8
  (List.range numBytes).map fun i =>
    let byteVal := (List.range 8).foldl
      (fun acc j => acc + (bits.getD (8 * i + j) 0 % 2) * (2 ^ j)) 0
    UInt8.ofNat byteVal

/-- FIPS 203 Algorithm 5 (`ByteEncode_d`): encodes 256 `d`-bit integers into `32 * d` bytes. -/
def byteEncode (d : Nat) (f : Poly) : List UInt8 :=
  let bits := ((List.range mlkemN).map fun i =>
    let x := f.getD i 0
    (List.range d).map fun j => (x / (2 ^ j)) % 2).flatten
  bitsToBytes bits

/-- FIPS 203 Algorithm 6 (`ByteDecode_d`): decodes `32 * d` bytes into 256 `d`-bit integers
(reduced mod `q` when `d = 12`). -/
def byteDecode (d : Nat) (bs : List UInt8) : Poly :=
  let bits := bytesToBits (bs.take (32 * d))
  let m := if d == 12 then mlkemQ else 2 ^ d
  (List.range mlkemN).map fun i =>
    let v := (List.range d).foldl
      (fun acc j => acc + bits.getD (d * i + j) 0 * (2 ^ j)) 0
    v % m

/-- Strict 12-bit decoding used by FIPS 203 §7.2 encapsulation-key modulus check:
returns `none` if `bs.length ≠ 384` or any 12-bit coefficient is `≥ 3329`. -/
def byteDecode12Checked (bs : List UInt8) : Option Poly :=
  if bs.length != 384 then none
  else
    let bits := bytesToBits bs
    let raw := (List.range mlkemN).map fun i =>
      (List.range 12).foldl (fun acc j => acc + bits.getD (12 * i + j) 0 * (2 ^ j)) 0
    if raw.all (· < mlkemQ) then some raw else none

def vecByteEncode (d : Nat) (v : PolyVec) : List UInt8 :=
  ((List.range mlkemK).map fun i => byteEncode d (v.getD i polyZero)).flatten

def vecByteDecode (d : Nat) (bs : List UInt8) : PolyVec :=
  let step := 32 * d
  (List.range mlkemK).map fun i => byteDecode d ((bs.drop (i * step)).take step)

def vecByteDecode12Checked (bs : List UInt8) : Option PolyVec :=
  if bs.length != mlkemK * 384 then none
  else
    let p0 := byteDecode12Checked (bs.take 384)
    let p1 := byteDecode12Checked ((bs.drop 384).take 384)
    let p2 := byteDecode12Checked ((bs.drop 768).take 384)
    match p0, p1, p2 with
    | some v0, some v1, some v2 => some [v0, v1, v2]
    | _, _, _ => none

/-- Structural recursion for FIPS 203 Algorithm 7 (`SampleNTT`) over 3-byte chunks. -/
def sampleNTTScan : List UInt8 → List Nat → Option Poly
  | b0 :: b1 :: b2 :: rest, acc =>
    if acc.length >= mlkemN then some (acc.take mlkemN).reverse
    else
      let d1 := b0.toNat + 256 * (b1.toNat % 16)
      let d2 := (b1.toNat / 16) + 16 * b2.toNat
      let acc1 := if d1 < mlkemQ then d1 :: acc else acc
      if acc1.length >= mlkemN then some (acc1.take mlkemN).reverse
      else
        let acc2 := if d2 < mlkemQ then d2 :: acc1 else acc1
        sampleNTTScan rest acc2
  | _, acc =>
    if acc.length >= mlkemN then some (acc.take mlkemN).reverse else none

/-- FIPS 203 Algorithm 7 (`SampleNTT`) from `SHAKE128(rho || b0 || b1)`.
`maxBlocks = 16` squeezes `2688` bytes (`1792` 12-bit candidates; failure prob `< 2⁻⁸⁰⁰`). -/
def sampleNTT (rho : List UInt8) (b0 b1 : UInt8) (maxBlocks : Nat := 16) : Option Poly :=
  let stream := shake128 (maxBlocks * 168) (rho ++ [b0, b1])
  sampleNTTScan stream []

/-- Expand public matrix `Â` where `Â[i][j] = SampleNTT(rho || j || i)` (FIPS 203 Alg. 13).
Note: BoringSSL `mlkem.cc.inc:706-707` stores the transpose `m[r][c] = SampleNTT(rho || r || c)`
and compensates with `matrix_mult_transpose` in KeyGen and `matrix_mult` in Encrypt. -/
def expandMatrixA (rho : List UInt8) : Option PolyMat :=
  let row := fun (i : Nat) =>
    match sampleNTT rho 0 (UInt8.ofNat i),
          sampleNTT rho 1 (UInt8.ofNat i),
          sampleNTT rho 2 (UInt8.ofNat i) with
    | some c0, some c1, some c2 => some [c0, c1, c2]
    | _, _, _ => none
  match row 0, row 1, row 2 with
  | some r0, some r1, some r2 => some [r0, r1, r2]
  | _, _, _ => none

/-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`, `η = 2`, 128-byte input). -/
def samplePolyCBD2 (bs : List UInt8) : Poly :=
  let bits := bytesToBits (bs.take 128)
  (List.range mlkemN).map fun i =>
    let x := bits.getD (4 * i) 0 + bits.getD (4 * i + 1) 0
    let y := bits.getD (4 * i + 2) 0 + bits.getD (4 * i + 3) 0
    (x + mlkemQ - y) % mlkemQ

/-! ## 5. K-PKE & ML-KEM-768 Algorithms (FIPS 203 Algorithms 13–18) -/

/-- FIPS 203 Algorithm 13 (`K-PKE.KeyGen`, ML-KEM-768: `k = 3, η₁ = 2`). -/
def kpkeKeyGen (d : List UInt8) : Option (List UInt8 × List UInt8) :=
  if d.length != 32 then none
  else
    let g := sha3_512 (d ++ [UInt8.ofNat mlkemK])
    let rho := g.take 32
    let sigma := g.drop 32
    match expandMatrixA rho with
    | none => none
    | some matA =>
      let s := (List.range mlkemK).map fun i =>
        samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat i))
      let e := (List.range mlkemK).map fun i =>
        samplePolyCBD2 (prfEta2 sigma (UInt8.ofNat (mlkemK + i)))
      let sHat := vecNtt s
      let eHat := vecNtt e
      let tHat := vecAdd (matVecMulNTT matA sHat) eHat
      let ekPke := vecByteEncode 12 tHat ++ rho
      let dkPke := vecByteEncode 12 sHat
      some (ekPke, dkPke)

/-- FIPS 203 Algorithm 14 (`K-PKE.Encrypt`, ML-KEM-768: `d_u = 10, d_v = 4`). -/
def kpkeEncrypt (ekPke msg32 rand32 : List UInt8) : Option (List UInt8) :=
  if ekPke.length != mlkem768EkBytes || msg32.length != 32 || rand32.length != 32 then none
  else
    match vecByteDecode12Checked (ekPke.take mlkem768DkPkeBytes) with
    | none => none
    | some tHat =>
      let rho := ekPke.drop mlkem768DkPkeBytes
      match expandMatrixA rho with
      | none => none
      | some matA =>
        let r := (List.range mlkemK).map fun i =>
          samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat i))
        let e1 := (List.range mlkemK).map fun i =>
          samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (mlkemK + i)))
        let e2 := samplePolyCBD2 (prfEta2 rand32 (UInt8.ofNat (2 * mlkemK)))
        let rHat := vecNtt r
        let u := vecAdd (vecInvNtt (matTransVecMulNTT matA rHat)) e1
        let mu := polyDecompress 1 (byteDecode 1 msg32)
        let v := polyAdd (polyAdd (invNtt (vecInnerProdNTT tHat rHat)) e2) mu
        let c1 := vecByteEncode mlkemDu (vecCompress mlkemDu u)
        let c2 := byteEncode mlkemDv (polyCompress mlkemDv v)
        some (c1 ++ c2)

/-- FIPS 203 Algorithm 15 (`K-PKE.Decrypt`, ML-KEM-768). -/
def kpkeDecrypt (dkPke ct : List UInt8) : Option (List UInt8) :=
  if dkPke.length != mlkem768DkPkeBytes || ct.length != mlkem768CtBytes then none
  else
    let c1Len := 32 * mlkemDu * mlkemK
    let u := vecDecompress mlkemDu (vecByteDecode mlkemDu (ct.take c1Len))
    let v := polyDecompress mlkemDv (byteDecode mlkemDv (ct.drop c1Len))
    let sHat := vecByteDecode 12 dkPke
    let w := polySub v (invNtt (vecInnerProdNTT sHat (vecNtt u)))
    some (byteEncode 1 (polyCompress 1 w))

/-- FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`): returns `(ek : 1184 B, dk : 2400 B)`. -/
def mlkem768KeyGenInternal (d z : List UInt8) : Option (List UInt8 × List UInt8) :=
  if d.length != 32 || z.length != 32 then none
  else
    match kpkeKeyGen d with
    | none => none
    | some (ek, dkPke) =>
      let dk := dkPke ++ ek ++ sha3_256 ek ++ z
      some (ek, dk)

/-- FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`): validates `ek` (length `1184` and all
coefficients `< 3329`) and returns `(ct : 1088 B, ss : 32 B)`. -/
def mlkem768EncapsInternal (ek m : List UInt8) : Option (List UInt8 × List UInt8) :=
  if ek.length != mlkem768EkBytes || m.length != 32 then none
  else
    let kr := sha3_512 (m ++ sha3_256 ek)
    let k := kr.take 32
    let r := kr.drop 32
    match kpkeEncrypt ek m r with
    | none => none
    | some ct => some (ct, k)

/-- FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`): deterministic FO transform with
constant-time implicit rejection `J(z || ct)` on re-encryption mismatch. -/
def mlkem768DecapsInternal (dk ct : List UInt8) : Option (List UInt8) :=
  if dk.length != mlkem768DkBytes || ct.length != mlkem768CtBytes then none
  else
    let dkPke := dk.take mlkem768DkPkeBytes
    let ekPke := (dk.drop mlkem768DkPkeBytes).take mlkem768EkBytes
    let h := (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32
    let z := dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes + 32)
    match kpkeDecrypt dkPke ct with
    | none => none
    | some m' =>
      let kr' := sha3_512 (m' ++ h)
      let k' := kr'.take 32
      let r' := kr'.drop 32
      let kBar := kdfJ (z ++ ct)
      match kpkeEncrypt ekPke m' r' with
      | none => some kBar
      | some ct' => some (if ct == ct' then k' else kBar)

/-! ## 6. RFC 10024 `X25519MLKEM768` (`0x11EC`) Hybrid Combiner (`ssl/ssl_key_share.cc:196-286`) -/

/-- Client hybrid private state (`ML-KEM-768 dk || X25519 priv`). -/
structure X25519MlKem768Priv where
  mlkemDk : List UInt8
  x25519Priv : List UInt8
  deriving DecidableEq, Repr

/-- RFC 10024 client `key_share` generation (`ssl/ssl_key_share.cc:202-216`):
produces `1216`-byte client share `mlkem768_ek (1184 B) || x25519_pub (32 B)`. -/
def x25519MlKem768KeyGen
    (x25519Base : List UInt8 → List UInt8)
    (mlkemD mlkemZ x25519Priv : List UInt8) : Option (List UInt8 × X25519MlKem768Priv) :=
  if x25519Priv.length != x25519KeyBytes then none
  else
    match mlkem768KeyGenInternal mlkemD mlkemZ with
    | none => none
    | some (ek, dk) =>
      let xPub := x25519Base x25519Priv
      if xPub.length != x25519KeyBytes then none
      else some (ek ++ xPub, ⟨dk, x25519Priv⟩)

/-- RFC 10024 server encapsulation (`ssl/ssl_key_share.cc:218-256`):
validates `peerShare.length = 1216`, rejects non-canonical ML-KEM `ek` (`coeff ≥ 3329`) and
low-order X25519 points (`x25519Dh = none`), and outputs:
- `serverShare` (`1120` B): `mlkem768_ct (1088 B) || x25519_pub (32 B)`
- `sharedSecret` (`64` B): `mlkem768_ss (32 B) || x25519_ss (32 B)` -/
def x25519MlKem768Encaps
    (x25519Base : List UInt8 → List UInt8)
    (x25519Dh : List UInt8 → List UInt8 → Option (List UInt8))
    (peerShare mlkemEntropy x25519Priv : List UInt8) : Option (List UInt8 × List UInt8) :=
  if peerShare.length != x25519MlKem768ClientShareBytes ||
     x25519Priv.length != x25519KeyBytes then none
  else
    let peerEk := peerShare.take mlkem768EkBytes
    let peerXPub := peerShare.drop mlkem768EkBytes
    match mlkem768EncapsInternal peerEk mlkemEntropy, x25519Dh x25519Priv peerXPub with
    | some (ct, kemSs), some xSs =>
      let srvXPub := x25519Base x25519Priv
      if srvXPub.length != x25519KeyBytes || xSs.length != x25519KeyBytes then none
      else some (ct ++ srvXPub, kemSs ++ xSs)
    | _, _ => none

/-- RFC 10024 client decapsulation (`ssl/ssl_key_share.cc:258-281`):
validates `serverShare.length = 1120`, rejects low-order X25519 peer keys, and returns
`64`-byte `sharedSecret = mlkem768_ss (32 B) || x25519_ss (32 B)`. -/
def x25519MlKem768Decaps
    (x25519Dh : List UInt8 → List UInt8 → Option (List UInt8))
    (priv : X25519MlKem768Priv) (serverShare : List UInt8) : Option (List UInt8) :=
  if serverShare.length != x25519MlKem768ServerShareBytes then none
  else
    let ct := serverShare.take mlkem768CtBytes
    let peerXPub := serverShare.drop mlkem768CtBytes
    match mlkem768DecapsInternal priv.mlkemDk ct, x25519Dh priv.x25519Priv peerXPub with
    | some kemSs, some xSs =>
      if xSs.length != x25519KeyBytes then none else some (kemSs ++ xSs)
    | _, _ => none

end

end LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
