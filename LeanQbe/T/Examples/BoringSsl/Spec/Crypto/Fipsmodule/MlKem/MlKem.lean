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
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak

/-!
# Canonical Specifications for ML-KEM-768 & `X25519MLKEM768` (`Spec.Crypto.Fipsmodule.MlKem`)

Pure `[P-Spec]` specification module (`0` theorems, `0` `meta import`, `0` `Proof.*`/`Src.Crypto.*`
imports) for all `38` C++0 functions in `Src/Crypto/Fipsmodule/MlKem/MlKem.lean` (upstream
`crypto/fipsmodule/mlkem/mlkem.cc.inc` & `ssl/ssl_key_share.cc:X25519MLKEM768KeyShare`):
1. Exact `.rodata` root-table layout `MlKemRoMem` (`k_mlkem_{ntt,inv_ntt,mod}_roots`) and
   combined `MlKemFullRoMem` (`MlKemRoMem ∧ KeccakRoMem`).
2. Exact zero-padding spatial predicates `ScalarMem` (`512` B), `VecMem` (`1536` B),
   `MatMem` (`4608` B), `MulcacheMem` (`768` B), `MlKemPubMem` (`6208` B), `MlKemPrivMem`
   (`7776` B), and `X25519MlKem768PrivMem` (`7808` B).
3. Canonical `: Spec` contracts for all `38` functions, from constant-time Barrett reduction &
   NTT butterflies up to `bssl_mlkem768_{generate_key_seed,parse_public_key,encap_entropy,decap}`
   and RFC 10024 `bssl_x25519_mlkem768_{keygen,encap,decap}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak

/-! ## 1. Pure Polynomial/Matrix Representations & `.rodata` Tables -/

/-- Exact byte sizes of ML-KEM-768 LP64 structures. -/
def bsslMlKemScalarBytes : Nat := 512
def bsslMlKemVecBytes : Nat := 1536
def bsslMlKemMatBytes : Nat := 4608
def bsslMlKemMulcacheBytes : Nat := 768
def bsslMlKemPubBytes : Nat := 6208
def bsslMlKemPrivBytes : Nat := 7776
def bsslX25519MlKemPrivBytes : Nat := 7808

/-- Convert a `Poly` (`List Nat`) into `List (BitVec 16)` for `array (t := i16)`. -/
def polyToBv16 (f : Poly) : List (BitVec 16) :=
  f.map (BitVec.ofNat 16)

/-- Convert a `Poly` (`List Nat`) into `List (BitVec 32)` for `array (t := i32)`. -/
def polyToBv32 (f : Poly) : List (BitVec 32) :=
  f.map (BitVec.ofNat 32)

/-- Strict boundedness predicate for a degree-256 polynomial (`∀ c ∈ f, c < bound`). -/
def polyBound (bound : Nat) (f : Poly) : Prop :=
  f.length = mlkemN ∧ ∀ i < mlkemN, f.getD i 0 < bound

/-- Canonical ML-KEM polynomial predicate (`length = 256` and all coeffs `< 3329`). -/
def polyCanonical (f : Poly) : Prop := polyBound mlkemQ f

/-- Canonical ML-KEM vector (`3` canonical polynomials). -/
def vecCanonical (v : PolyVec) : Prop :=
  v.length = mlkemK ∧ ∀ r < mlkemK, polyCanonical (v.getD r polyZero)

/-- Canonical ML-KEM matrix (`3 × 3` canonical polynomials). -/
def matCanonical (m : PolyMat) : Prop :=
  m.length = mlkemK ∧ ∀ r < mlkemK, vecCanonical (m.getD r [])

/-- Coefficient-wise congruence modulo `q = 3329`. -/
def polyModEq (f g : Poly) : Prop :=
  f.length = mlkemN ∧ g.length = mlkemN ∧
  ∀ i < mlkemN, f.getD i 0 % mlkemQ = g.getD i 0 % mlkemQ

/-- BoringSSL transposed public matrix layout (`m[r][c] = SampleNTT(rho || r || c)`). -/
def expandMatrixABssl (rho : List UInt8) : Option PolyMat :=
  let row := fun (r : Nat) =>
    match sampleNTT rho (UInt8.ofNat r) 0,
          sampleNTT rho (UInt8.ofNat r) 1,
          sampleNTT rho (UInt8.ofNat r) 2 with
    | some c0, some c1, some c2 => some [c0, c1, c2]
    | _, _, _ => none
  match row 0, row 1, row 2 with
  | some r0, some r1, some r2 => some [r0, r1, r2]
  | _, _, _ => none

/-- BoringSSL asymmetric `mulcache` for a single scalar (`c[i] = f[2*i+1] * modRoot i % q`). -/
def scalarMulcache (f : Poly) : List (BitVec 16) :=
  (List.range 128).map fun i => BitVec.ofNat 16 ((f.getD (2 * i + 1) 0 * modRoot i) % mlkemQ)

/-- BoringSSL asymmetric `mulcache` for a length-3 vector. -/
def vecMulcache (v : PolyVec) : List (List (BitVec 16)) :=
  (List.range mlkemK).map fun r => scalarMulcache (v.getD r polyZero)

/-- Single-block FIPS 203 `SampleNTT` scan matching `mlkem_sample_ntt_block`. -/
def sampleNTTBlockStep (out : Poly) (pos : Nat) (blk : List UInt8) : Poly × Nat :=
  (List.range 56).foldl (fun (acc : Poly × Nat) j =>
    if acc.2 >= mlkemN then acc
    else
      let off := 3 * j
      let b0 := (blk.getD off 0).toNat
      let b1 := (blk.getD (off + 1) 0).toNat
      let b2 := (blk.getD (off + 2) 0).toNat
      let d1 := b0 + 256 * (b1 % 16)
      let d2 := (b1 / 16) + 16 * b2
      let (p1, n1) :=
        if d1 < mlkemQ then (acc.1.set acc.2 d1, acc.2 + 1) else acc
      if d2 < mlkemQ && n1 < mlkemN then (p1.set n1 d2, n1 + 1) else (p1, n1))
    (out, pos)

/-- Encode a list of `Nat` values as contiguous little-endian `u16` bytes. -/
def u16ListToLeBytes (xs : List Nat) : List UInt8 :=
  (xs.map fun w => [UInt8.ofNat (w % 256), UInt8.ofNat ((w / 256) % 256)]).flatten

/-- Exact `.rodata` bytes of `k_mlkem_{ntt,inv_ntt,mod}_roots[128]` (`256` B each). -/
def mlkemNttRootsBytes : List UInt8 := u16ListToLeBytes ((List.range 128).map nttRoot)
def mlkemInvNttRootsBytes : List UInt8 := u16ListToLeBytes ((List.range 128).map invNttRoot)
def mlkemModRootsBytes : List UInt8 := u16ListToLeBytes ((List.range 128).map modRoot)

/-- Read-only `.rodata` assumption certifying the 3 ML-KEM NTT root tables in `ro`. -/
def MlKemRoMem (ro : RoState) : Prop :=
  (∃ p R, ro.addr "k_mlkem_ntt_roots" = some p ∧ (Eq (mlkemNttRootsBytes.At p) ⋆ R) ro.mem) ∧
  (∃ p R, ro.addr "k_mlkem_inv_ntt_roots" = some p ∧
    (Eq (mlkemInvNttRootsBytes.At p) ⋆ R) ro.mem) ∧
  (∃ p R, ro.addr "k_mlkem_mod_roots" = some p ∧ (Eq (mlkemModRootsBytes.At p) ⋆ R) ro.mem)

/-- Combined `.rodata` assumption for ML-KEM + Keccak tables. -/
def MlKemFullRoMem (ro : RoState) : Prop :=
  MlKemRoMem ro ∧ KeccakRoMem ro

/-- Pure RFC 7748 X25519 helpers matching `Spec.Ssl.Tls13Server` (`[P-Spec]` clean). -/
def mlkemX25519PubFromPriv (priv32 : List UInt8) : List UInt8 :=
  X25519.encodeUCoordinate (X25519.x25519Nat (LeanQbe.T.Native.littleEndian priv32) 9)

def mlkemX25519Ecdh (priv32 peer32 : List UInt8) : Option (List UInt8) :=
  if priv32.length != 32 || peer32.length != 32 then none
  else
    let out := X25519.x25519Spec priv32 peer32
    if out.all (· == 0) then none else some out

/-! ## 2. Exact Zero-Padding Spatial Memory Predicates -/

/-- `512`-byte `BSSL_MLKEM_SCALAR` (`u16 c[256]`). -/
def ScalarMem (p : BitVec 64) (f : Poly) : Mem 64 → Prop :=
  array (t := i16) p (polyToBv16 f)

/-- `1536`-byte `BSSL_MLKEM768_VEC` (`BSSL_MLKEM_SCALAR v[3]`). -/
def VecMem (p : BitVec 64) (v : PolyVec) : Mem 64 → Prop :=
  ScalarMem p (v.getD 0 polyZero) ⋆
  ScalarMem (p + 512#64) (v.getD 1 polyZero) ⋆
  ScalarMem (p + 1024#64) (v.getD 2 polyZero)

/-- `4608`-byte `BSSL_MLKEM768_MAT` (`BSSL_MLKEM_SCALAR v[3][3]`). -/
def MatMem (p : BitVec 64) (mat : PolyMat) : Mem 64 → Prop :=
  VecMem p (mat.getD 0 []) ⋆
  VecMem (p + 1536#64) (mat.getD 1 []) ⋆
  VecMem (p + 3072#64) (mat.getD 2 [])

/-- `768`-byte `BSSL_MLKEM768_MULCACHE` (`u16 c[3][128]`). -/
def MulcacheMem (p : BitVec 64) (mc : List (List (BitVec 16))) : Mem 64 → Prop :=
  array (t := i16) p (mc.getD 0 []) ⋆
  array (t := i16) (p + 256#64) (mc.getD 1 []) ⋆
  array (t := i16) (p + 512#64) (mc.getD 2 [])

/-- `6208`-byte `BSSL_MLKEM768_PUB` (`t || rho || public_key_hash || m`). -/
def MlKemPubMem (p : BitVec 64) (t : PolyVec) (rho pkHash : List UInt8)
    (mat : PolyMat) : Mem 64 → Prop :=
  VecMem p t ⋆
  Eq (rho.At (p + 1536#64)) ⋆
  Eq (pkHash.At (p + 1568#64)) ⋆
  MatMem (p + 1600#64) mat

/-- `7776`-byte `BSSL_MLKEM768_PRIV` (`pub || s || fo_failure_secret`). -/
def MlKemPrivMem (p : BitVec 64) (t : PolyVec) (rho pkHash : List UInt8)
    (mat : PolyMat) (s : PolyVec) (fo : List UInt8) : Mem 64 → Prop :=
  MlKemPubMem p t rho pkHash mat ⋆
  VecMem (p + 6208#64) s ⋆
  Eq (fo.At (p + 7744#64))

/-- `7808`-byte `BSSL_X25519_MLKEM768_PRIV` (`mlkem_priv || x25519_priv`). -/
def X25519MlKem768PrivMem (p : BitVec 64) (t : PolyVec) (rho pkHash : List UInt8)
    (mat : PolyMat) (s : PolyVec) (fo xPriv : List UInt8) : Mem 64 → Prop :=
  MlKemPrivMem p t rho pkHash mat s fo ⋆ Eq (xPriv.At (p + 7776#64))

/-- Read-only RAM-frame readability helper (`MemBytesReadable`). -/
def MlKemRamReadable (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Prop :=
  ∃ R, (Eq (bs.At p) ⋆ R) m

/-- Well-formed decoded `BSSL_MLKEM768_PUB` matching a canonical encapsulation key `ek`. -/
def MlKemPubMatchesEk (ek : List UInt8) (t : PolyVec) (rho pkHash : List UInt8)
    (mat : PolyMat) : Prop :=
  ek.length = mlkem768EkBytes ∧
  vecByteDecode12Checked (ek.take mlkem768DkPkeBytes) = some t ∧
  rho = ek.drop mlkem768DkPkeBytes ∧
  pkHash = sha3_256 ek ∧
  expandMatrixABssl rho = some mat

/-- Well-formed `BSSL_MLKEM768_PRIV` matching a canonical decapsulation key `dk`. -/
def MlKemPrivMatchesDk (dk : List UInt8) (t : PolyVec) (rho pkHash : List UInt8)
    (mat : PolyMat) (s : PolyVec) (fo : List UInt8) : Prop :=
  dk.length = mlkem768DkBytes ∧
  vecCanonical s ∧
  vecByteEncode 12 s = dk.take mlkem768DkPkeBytes ∧
  MlKemPubMatchesEk ((dk.drop mlkem768DkPkeBytes).take mlkem768EkBytes) t rho pkHash mat ∧
  pkHash = (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32 ∧
  fo = dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes + 32)

/-! ## 3. Constant-Time Leaf & Barrett Specifications (`#1–#5`, `#20–#21`) -/

/-- `#1`: `mlkem_ct_memeq_mask(a, b, n)` returns `0xff#8` iff `xs = ys`, else `0x00#8`. -/
def mlkemCtMemeqMaskSpec (ro : RoState) : Spec [i64, i64, i64] [i8] :=
  fun (aPtr, bPtr, n, ()) m Q _ =>
    ∃ (xs ys : List UInt8), xs.length = n.toNat ∧ ys.length = n.toNat ∧
      BytesReadable ro m aPtr xs ∧ BytesReadable ro m bPtr ys ∧
      Q (if xs = ys then 0xff#8 else 0x00#8, ()) m

/-- `#2`: `mlkem_ct_gt_u32(a, b)` returns `1#32` iff `a.toNat > b.toNat`, else `0#32`. -/
def mlkemCtGtU32Spec : Spec [i32, i32] [i32] :=
  fun (a, b, ()) m Q _ =>
    Q (if a.toNat > b.toNat then 1#32 else 0#32, ()) m

/-- `#3`: `mlkem_reduce_once(x)` reduces `x < 2 * 3329` to `x % 3329` branchlessly. -/
def mlkemReduceOnceSpec : Spec [i16] [i16] :=
  fun (x, ()) m Q _ =>
    x.toNat < 2 * mlkemQ ∧ Q (BitVec.ofNat 16 (reduceOnce x.toNat), ()) m

/-- `#4`: `mlkem_reduce_partial(x)` computes Barrett partial reduction `< 2 * 3329`. -/
def mlkemReducePartialSpec : Spec [i32] [i32] :=
  fun (x, ()) m Q _ =>
    Q (BitVec.ofNat 32 (reduceBarrettPartial x.toNat), ()) m

/-- `#5`: `mlkem_reduce(x)` computes exact `x.toNat % 3329` via Barrett + `reduce_once`. -/
def mlkemReduceSpec : Spec [i32] [i16] :=
  fun (x, ()) m Q _ =>
    Q (BitVec.ofNat 16 (x.toNat % mlkemQ), ()) m

/-! ## 4. NTT, Inverse NTT, & Ring Algebra Specifications (`#6–#16`) -/

/-- `#6`: `mlkem_ntt_layer(s, step, offset)` executes one lazy Cooley-Tukey butterfly layer,
increasing coefficient bound by `6658` while preserving exact congruence to `nttLayer`. -/
def mlkemNttLayerSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (sPtr, step, offset, ()) m Q _ =>
    ∃ (f : Poly) (bound : Nat) (R : Mem 64 → Prop),
      0 < offset.toNat ∧ step.toNat ≤ 64 ∧ step.toNat * (2 * offset.toNat) = mlkemN ∧
      bound + 2 * mlkemQ ≤ 65536 ∧ polyBound bound f ∧
      MlKemRoMem ro ∧ m.inter ro.mem = ∅ ∧ (ScalarMem sPtr f ⋆ R) m ∧
      ∀ (f' : Poly) m', polyBound (bound + 2 * mlkemQ) f' →
        polyModEq f' (nttLayer f step.toNat offset.toNat) →
        (ScalarMem sPtr f' ⋆ R) m' → m'.inter ro.mem = ∅ → Q () m'

/-- `#7`: `bssl_mlkem_scalar_ntt(s)` transforms canonical `f` in-place to exact `ntt f`. -/
def bsslMlkemScalarNttSpec (ro : RoState) : Spec [i64] [] :=
  fun (sPtr, ()) m Q _ =>
    ∃ (f : Poly) (R : Mem 64 → Prop),
      polyCanonical f ∧ MlKemRoMem ro ∧ m.inter ro.mem = ∅ ∧ (ScalarMem sPtr f ⋆ R) m ∧
      ∀ m', (ScalarMem sPtr (ntt f) ⋆ R) m' → m'.inter ro.mem = ∅ → Q () m'

/-- `#8`: `mlkem_inv_ntt_layer(c, step, offset)` executes one Gentleman-Sande butterfly layer on
`u32 c[256]`, doubling coefficient bound (`≤ 213056`) while preserving congruence to `invNttLayer`.
-/
def mlkemInvNttLayerSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (cPtr, step, offset, ()) m Q _ =>
    ∃ (f : Poly) (bound : Nat) (R : Mem 64 → Prop),
      0 < offset.toNat ∧ step.toNat ≤ 64 ∧ step.toNat * (2 * offset.toNat) = mlkemN ∧
      mlkemQ ≤ bound ∧ bound ≤ 64 * mlkemQ ∧ polyBound bound f ∧
      MlKemRoMem ro ∧ m.inter ro.mem = ∅ ∧ (array (t := i32) cPtr (polyToBv32 f) ⋆ R) m ∧
      ∀ (f' : Poly) m', polyBound (2 * bound) f' →
        polyModEq f' (invNttLayer f step.toNat offset.toNat) →
        (array (t := i32) cPtr (polyToBv32 f') ⋆ R) m' → m'.inter ro.mem = ∅ → Q () m'

/-- `#9`: `bssl_mlkem_scalar_inverse_ntt(s)` transforms canonical `f` in-place to exact `invNtt f`
and scrubs its `1024`-byte stack buffer. -/
def bsslMlkemScalarInverseNttSpec (ro : RoState) : Spec [i64] [] :=
  fun (sPtr, ()) m Q _ =>
    ∃ (f : Poly) (R : Mem 64 → Prop),
      polyCanonical f ∧ MlKemRoMem ro ∧ m.inter ro.mem = ∅ ∧ (ScalarMem sPtr f ⋆ R) m ∧
      ∀ m', (ScalarMem sPtr (invNtt f) ⋆ R) m' → m'.inter ro.mem = ∅ → Q () m'

/-- `#10`: `mlkem_scalar_add(lhs, rhs)` updates `lhs` in-place to `polyAdd lhs rhs`. -/
def mlkemScalarAddSpec : Spec [i64, i64] [] :=
  fun (lhsPtr, rhsPtr, ()) m Q _ =>
    ∃ (a b : Poly) (R : Mem 64 → Prop),
      polyCanonical a ∧ polyCanonical b ∧
      (ScalarMem lhsPtr a ⋆ ScalarMem rhsPtr b ⋆ R) m ∧
      ∀ m', (ScalarMem lhsPtr (polyAdd a b) ⋆ ScalarMem rhsPtr b ⋆ R) m' → Q () m'

/-- `#11`: `mlkem_scalar_sub(lhs, rhs)` updates `lhs` in-place to `polySub lhs rhs`. -/
def mlkemScalarSubSpec : Spec [i64, i64] [] :=
  fun (lhsPtr, rhsPtr, ()) m Q _ =>
    ∃ (a b : Poly) (R : Mem 64 → Prop),
      polyCanonical a ∧ polyCanonical b ∧
      (ScalarMem lhsPtr a ⋆ ScalarMem rhsPtr b ⋆ R) m ∧
      ∀ m', (ScalarMem lhsPtr (polySub a b) ⋆ ScalarMem rhsPtr b ⋆ R) m' → Q () m'

/-- `#12`: `mlkem_vec_mulcache_compute(out, b)` populates `MulcacheMem outPtr (vecMulcache b)`. -/
def mlkemVecMulcacheComputeSpec (ro : RoState) : Spec [i64, i64] [] :=
  fun (outPtr, bPtr, ()) m Q _ =>
    ∃ (b : PolyVec) (R : Mem 64 → Prop),
      vecCanonical b ∧ MlKemRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (region outPtr bsslMlKemMulcacheBytes ⋆ VecMem bPtr b ⋆ R) m ∧
      ∀ m', (MulcacheMem outPtr (vecMulcache b) ⋆ VecMem bPtr b ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- `#13`: `mlkem_scalar_mult_acc(acc, lhs, rhs, rhs_cache)` adds `multiplyNTTs lhs rhs` (mod `q`)
into `u32 acc[256]`, increasing each accumulator entry by at most `2 * 3328 * 3328`. -/
def mlkemScalarMultAccSpec : Spec [i64, i64, i64, i64] [] :=
  fun (accPtr, lhsPtr, rhsPtr, rcPtr, ()) m Q _ =>
    ∃ (acc lhs rhs : Poly) (bound : Nat) (R : Mem 64 → Prop),
      polyBound bound acc ∧ bound + 2 * mlkemQ * mlkemQ < 2 ^ 32 ∧
      polyCanonical lhs ∧ polyCanonical rhs ∧
      (array (t := i32) accPtr (polyToBv32 acc) ⋆ ScalarMem lhsPtr lhs ⋆
        ScalarMem rhsPtr rhs ⋆ array (t := i16) rcPtr (scalarMulcache rhs) ⋆ R) m ∧
      ∀ (acc' : Poly) m',
        polyBound (bound + 2 * mlkemQ * mlkemQ) acc' →
        polyModEq acc' (polyAdd acc (multiplyNTTs lhs rhs)) →
        (array (t := i32) accPtr (polyToBv32 acc') ⋆ ScalarMem lhsPtr lhs ⋆
          ScalarMem rhsPtr rhs ⋆ array (t := i16) rcPtr (scalarMulcache rhs) ⋆ R) m' →
        Q () m'

/-- `#14`: `mlkem_scalar_from_acc(out, acc)` reduces `u32 acc[256]` mod `3329` into `out`. -/
def mlkemScalarFromAccSpec : Spec [i64, i64] [] :=
  fun (outPtr, accPtr, ()) m Q _ =>
    ∃ (acc : Poly) (R : Mem 64 → Prop),
      polyBound (2 ^ 32) acc ∧
      (region outPtr bsslMlKemScalarBytes ⋆ array (t := i32) accPtr (polyToBv32 acc) ⋆ R) m ∧
      ∀ m',
        (ScalarMem outPtr (acc.map (· % mlkemQ)) ⋆
          array (t := i32) accPtr (polyToBv32 acc) ⋆ R) m' →
        Q () m'

/-- `#15`: `mlkem_matrix_mult(out, m, a, ac, transpose)` computes `matVecMulNTT m a`
(`transpose = 0`) or `matTransVecMulNTT m a` (`transpose ≠ 0`) and scrubs stack `acc`. -/
def mlkemMatrixMultSpec : Spec [i64, i64, i64, i64, i8] [] :=
  fun (outPtr, matPtr, aPtr, acPtr, transp, ()) m Q _ =>
    ∃ (mat : PolyMat) (a : PolyVec) (R : Mem 64 → Prop),
      matCanonical mat ∧ vecCanonical a ∧
      (region outPtr bsslMlKemVecBytes ⋆ MatMem matPtr mat ⋆ VecMem aPtr a ⋆
        MulcacheMem acPtr (vecMulcache a) ⋆ R) m ∧
      ∀ m',
        let res := if transp = 0#8 then matVecMulNTT mat a else matTransVecMulNTT mat a
        (VecMem outPtr res ⋆ MatMem matPtr mat ⋆ VecMem aPtr a ⋆
          MulcacheMem acPtr (vecMulcache a) ⋆ R) m' →
        Q () m'

/-- `#16`: `mlkem_scalar_inner_product(out, lhs, rhs, rc)` computes `vecInnerProdNTT lhs rhs`
and scrubs stack `acc`. -/
def mlkemScalarInnerProductSpec : Spec [i64, i64, i64, i64] [] :=
  fun (outPtr, lhsPtr, rhsPtr, rcPtr, ()) m Q _ =>
    ∃ (lhs rhs : PolyVec) (R : Mem 64 → Prop),
      vecCanonical lhs ∧ vecCanonical rhs ∧
      (region outPtr bsslMlKemScalarBytes ⋆ VecMem lhsPtr lhs ⋆ VecMem rhsPtr rhs ⋆
        MulcacheMem rcPtr (vecMulcache rhs) ⋆ R) m ∧
      ∀ m',
        (ScalarMem outPtr (vecInnerProdNTT lhs rhs) ⋆ VecMem lhsPtr lhs ⋆ VecMem rhsPtr rhs ⋆
          MulcacheMem rcPtr (vecMulcache rhs) ⋆ R) m' →
        Q () m'

/-! ## 5. Sampling, Compression, & Codec Specifications (`#17–#29`) -/

/-- `#17`: `mlkem_sample_ntt_block(out, pos, block)` scans `56` 3-byte chunks of `168`-byte
SHAKE128 block `blk`, advancing `(out, pos)` per `sampleNTTBlockStep`. -/
def mlkemSampleNttBlockSpec : Spec [i64, i64, i64] [i64] :=
  fun (outPtr, pos, blkPtr, ()) m Q _ =>
    ∃ (out0 : Poly) (blk : List UInt8) (R : Mem 64 → Prop),
      polyBound 65536 out0 ∧ pos.toNat ≤ mlkemN ∧ blk.length = 168 ∧
      (ScalarMem outPtr out0 ⋆ Eq (blk.At blkPtr) ⋆ R) m ∧
      let (out1, pos1) := sampleNTTBlockStep out0 pos.toNat blk
      ∀ m', (ScalarMem outPtr out1 ⋆ Eq (blk.At blkPtr) ⋆ R) m' →
        Q (BitVec.ofNat 64 pos1, ()) m'

/-- `#18`: `mlkem_matrix_expand(out, rho)` expands `rho` (`32` B) into `MatMem outPtr mat`
matching `expandMatrixABssl rho = some mat`. -/
def mlkemMatrixExpandSpec (ro : RoState) : Spec [i64, i64] [] :=
  fun (outPtr, rhoPtr, ()) m Q _ =>
    ∃ (rho : List UInt8) (mat : PolyMat) (R : Mem 64 → Prop),
      rho.length = 32 ∧ expandMatrixABssl rho = some mat ∧
      KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (region outPtr bsslMlKemMatBytes ⋆ Eq (rho.At rhoPtr) ⋆ R) m ∧
      ∀ m', (MatMem outPtr mat ⋆ Eq (rho.At rhoPtr) ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- `#19`: `mlkem_cbd_eta2_prf(out, seed32, counter)` computes `samplePolyCBD2 (prfEta2 seed ctr)`
into `out` and scrubs stack `input`/`entropy`. -/
def mlkemCbdEta2PrfSpec (ro : RoState) : Spec [i64, i64, i8] [] :=
  fun (outPtr, seedPtr, ctr, ()) m Q _ =>
    ∃ (seed32 : List UInt8) (R : Mem 64 → Prop),
      seed32.length = 32 ∧ KeccakRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R) m ∧
      ∀ m',
        (ScalarMem outPtr (samplePolyCBD2 (prfEta2 seed32 (UInt8.ofBitVec ctr))) ⋆
          Eq (seed32.At seedPtr) ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- `#20`: `mlkem_compress(x, bits)` computes exact FIPS 203 `compress bits x` for
`bits ∈ {1, 4, 10}` and `x < 3329`. -/
def mlkemCompressSpec : Spec [i16, i32] [i16] :=
  fun (x, bits, ()) m Q _ =>
    (bits.toNat = 1 ∨ bits.toNat = 4 ∨ bits.toNat = 10) ∧ x.toNat < mlkemQ ∧
    Q (BitVec.ofNat 16 (compress bits.toNat x.toNat), ()) m

/-- `#21`: `mlkem_decompress(x, bits)` computes exact FIPS 203 `decompress bits x` for
`bits ∈ {1, 4, 10}` and `x < 2 ^ bits`. -/
def mlkemDecompressSpec : Spec [i16, i32] [i16] :=
  fun (x, bits, ()) m Q _ =>
    (bits.toNat = 1 ∨ bits.toNat = 4 ∨ bits.toNat = 10) ∧ x.toNat < 2 ^ bits.toNat ∧
    Q (BitVec.ofNat 16 (decompress bits.toNat x.toNat), ()) m

/-- `#22`: `mlkem_scalar_encode_12(out384, s)` writes `byteEncode 12 f` (`384` B). -/
def mlkemScalarEncode12Spec : Spec [i64, i64] [] :=
  fun (outPtr, sPtr, ()) m Q _ =>
    ∃ (f : Poly) (R : Mem 64 → Prop),
      polyBound 4096 f ∧ (region outPtr 384 ⋆ ScalarMem sPtr f ⋆ R) m ∧
      ∀ m', (Eq ((byteEncode 12 f).At outPtr) ⋆ ScalarMem sPtr f ⋆ R) m' → Q () m'

/-- `#23`: `mlkem_scalar_decode_12(out, in384)` enforces FIPS 203 §7.2 `< 3329` modulus check:
returns `1#32` with `ScalarMem outPtr f` iff `byteDecode12Checked bs = some f`, else `0#32`. -/
def mlkemScalarDecode12Spec : Spec [i64, i64] [i32] :=
  fun (outPtr, inPtr, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = 384 ∧ (region outPtr bsslMlKemScalarBytes ⋆ Eq (bs.At inPtr) ⋆ R) m ∧
      match byteDecode12Checked bs with
      | some f => ∀ m', (ScalarMem outPtr f ⋆ Eq (bs.At inPtr) ⋆ R) m' → Q (1#32, ()) m'
      | none => ∀ m', (region outPtr bsslMlKemScalarBytes ⋆ Eq (bs.At inPtr) ⋆ R) m' →
          Q (0#32, ()) m'

/-- `#24`: `mlkem_scalar_encode_10(out320, s)` writes `byteEncode 10 f` (`320` B). -/
def mlkemScalarEncode10Spec : Spec [i64, i64] [] :=
  fun (outPtr, sPtr, ()) m Q _ =>
    ∃ (f : Poly) (R : Mem 64 → Prop),
      polyBound 1024 f ∧ (region outPtr 320 ⋆ ScalarMem sPtr f ⋆ R) m ∧
      ∀ m', (Eq ((byteEncode 10 f).At outPtr) ⋆ ScalarMem sPtr f ⋆ R) m' → Q () m'

/-- `#25`: `mlkem_scalar_decode_10(out, in320)` writes `ScalarMem outPtr (byteDecode 10 bs)`. -/
def mlkemScalarDecode10Spec : Spec [i64, i64] [] :=
  fun (outPtr, inPtr, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = 320 ∧ (region outPtr bsslMlKemScalarBytes ⋆ Eq (bs.At inPtr) ⋆ R) m ∧
      ∀ m', (ScalarMem outPtr (byteDecode 10 bs) ⋆ Eq (bs.At inPtr) ⋆ R) m' → Q () m'

/-- `#26`: `mlkem_scalar_encode_4(out128, s)` writes `byteEncode 4 f` (`128` B). -/
def mlkemScalarEncode4Spec : Spec [i64, i64] [] :=
  fun (outPtr, sPtr, ()) m Q _ =>
    ∃ (f : Poly) (R : Mem 64 → Prop),
      polyBound 16 f ∧ (region outPtr 128 ⋆ ScalarMem sPtr f ⋆ R) m ∧
      ∀ m', (Eq ((byteEncode 4 f).At outPtr) ⋆ ScalarMem sPtr f ⋆ R) m' → Q () m'

/-- `#27`: `mlkem_scalar_decode_4(out, in128)` writes `ScalarMem outPtr (byteDecode 4 bs)`. -/
def mlkemScalarDecode4Spec : Spec [i64, i64] [] :=
  fun (outPtr, inPtr, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = 128 ∧ (region outPtr bsslMlKemScalarBytes ⋆ Eq (bs.At inPtr) ⋆ R) m ∧
      ∀ m', (ScalarMem outPtr (byteDecode 4 bs) ⋆ Eq (bs.At inPtr) ⋆ R) m' → Q () m'

/-- `#28`: `mlkem_scalar_encode_1(out32, s)` writes `byteEncode 1 f` (`32` B). -/
def mlkemScalarEncode1Spec : Spec [i64, i64] [] :=
  fun (outPtr, sPtr, ()) m Q _ =>
    ∃ (f : Poly) (R : Mem 64 → Prop),
      polyBound 2 f ∧ (region outPtr 32 ⋆ ScalarMem sPtr f ⋆ R) m ∧
      ∀ m', (Eq ((byteEncode 1 f).At outPtr) ⋆ ScalarMem sPtr f ⋆ R) m' → Q () m'

/-- `#29`: `mlkem_scalar_decode_1(out, in32)` writes `ScalarMem outPtr (byteDecode 1 bs)`. -/
def mlkemScalarDecode1Spec : Spec [i64, i64] [] :=
  fun (outPtr, inPtr, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = 32 ∧ (region outPtr bsslMlKemScalarBytes ⋆ Eq (bs.At inPtr) ⋆ R) m ∧
      ∀ m', (ScalarMem outPtr (byteDecode 1 bs) ⋆ Eq (bs.At inPtr) ⋆ R) m' → Q () m'

/-! ## 6. K-PKE, ML-KEM-768, & RFC 10024 `X25519MLKEM768` Specifications (`#30–#38`) -/

/-- `#30`: `mlkem_encrypt_cpa(out_ct, pub, msg32, rand32)` computes exact FIPS 203 Alg. 14
`kpkeEncrypt ek msg32 rand32` (`1088` B) and scrubs all `5` stack temporaries. -/
def mlkemEncryptCpaSpec (ro : RoState) : Spec [i64, i64, i64, i64] [] :=
  fun (outCtPtr, pubPtr, msgPtr, randPtr, ()) m Q _ =>
    ∃ (ek msg32 rand32 ct : List UInt8) (t : PolyVec) (rho pkHash : List UInt8) (mat : PolyMat)
      (R : Mem 64 → Prop),
      MlKemPubMatchesEk ek t rho pkHash mat ∧
      msg32.length = 32 ∧ rand32.length = 32 ∧
      kpkeEncrypt ek msg32 rand32 = some ct ∧
      MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (region outCtPtr mlkem768CtBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆ R) m ∧
      (∀ mr, R mr → MlKemRamReadable mr msgPtr msg32) ∧
      (∀ mr, R mr → MlKemRamReadable mr randPtr rand32) ∧
      ∀ m', (Eq (ct.At outCtPtr) ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- `#31`: `mlkem_decrypt_cpa(out32, priv, ct)` computes exact FIPS 203 Alg. 15
`kpkeDecrypt dkPke ct` (`32` B) and scrubs all `4` stack temporaries. -/
def mlkemDecryptCpaSpec (ro : RoState) : Spec [i64, i64, i64] [] :=
  fun (outPtr, privPtr, ctPtr, ()) m Q _ =>
    ∃ (dk ct pt : List UInt8) (t : PolyVec) (rho pkHash : List UInt8) (mat : PolyMat)
      (s : PolyVec) (fo : List UInt8) (R : Mem 64 → Prop),
      MlKemPrivMatchesDk dk t rho pkHash mat s fo ∧
      ct.length = mlkem768CtBytes ∧
      kpkeDecrypt (dk.take mlkem768DkPkeBytes) ct = some pt ∧
      MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
      (region outPtr 32 ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆ R) m ∧
      ∀ m',
        (Eq (pt.At outPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ Eq (ct.At ctPtr) ⋆ R) m' →
        m'.inter ro.mem = ∅ → Q () m'

/-- `#32`: `bssl_mlkem768_generate_key_seed(out_pk, priv, seed64)` computes exact FIPS 203 Alg. 16
`mlkem768KeyGenInternal (seed64.take 32) (seed64.drop 32)`, writing `ek` (`1184` B) and
`MlKemPrivMem privPtr` matching `dk`. -/
def bsslMlkem768GenerateKeySeedSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (outPkPtr, privPtr, seedPtr, ()) m Q _ =>
    if outPkPtr = 0#64 ∨ privPtr = 0#64 ∨ seedPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (seed64 ek dk : List UInt8) (R : Mem 64 → Prop),
        seed64.length = mlkemSeedBytes ∧
        mlkem768KeyGenInternal (seed64.take 32) (seed64.drop 32) = some (ek, dk) ∧
        MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region outPkPtr mlkem768EkBytes ⋆ region privPtr bsslMlKemPrivBytes ⋆
          Eq (seed64.At seedPtr) ⋆ R) m ∧
        ∀ (t : PolyVec) (rho pkHash : List UInt8) (mat : PolyMat) (s : PolyVec)
          (fo : List UInt8) m',
          MlKemPrivMatchesDk dk t rho pkHash mat s fo →
          (Eq (ek.At outPkPtr) ⋆ MlKemPrivMem privPtr t rho pkHash mat s fo ⋆
            Eq (seed64.At seedPtr) ⋆ R) m' →
          m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-- `#33`: `bssl_mlkem768_parse_public_key(pub, in, in_len)` validates length `1184` and FIPS 203
§7.2 coefficient modulus `< 3329`; on success writes `MlKemPubMem pubPtr` matching `inBs` and
returns `1#32`. -/
def bsslMlkem768ParsePublicKeySpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (pubPtr, inPtr, inLen, ()) m Q _ =>
    if pubPtr = 0#64 ∨ inPtr = 0#64 ∨ inLen ≠ BitVec.ofNat 64 mlkem768EkBytes then
      Q (0#32, ()) m
    else
      ∃ (ek : List UInt8) (R : Mem 64 → Prop),
        ek.length = mlkem768EkBytes ∧ MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region pubPtr bsslMlKemPubBytes ⋆ Eq (ek.At inPtr) ⋆ R) m ∧
        match vecByteDecode12Checked (ek.take mlkem768DkPkeBytes) with
        | none =>
          ∀ m', (region pubPtr bsslMlKemPubBytes ⋆ Eq (ek.At inPtr) ⋆ R) m' →
            m'.inter ro.mem = ∅ → Q (0#32, ()) m'
        | some t =>
          ∃ mat, expandMatrixABssl (ek.drop mlkem768DkPkeBytes) = some mat ∧
          ∀ m',
            (MlKemPubMem pubPtr t (ek.drop mlkem768DkPkeBytes) (sha3_256 ek) mat ⋆
              Eq (ek.At inPtr) ⋆ R) m' →
            m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-- `#34`: `bssl_mlkem768_encap_entropy(out_ct, out_ss, pub, ent32)` computes exact FIPS 203 Alg. 17
`mlkem768EncapsInternal ek ent32`, writing `ct` (`1088` B) and `ss` (`32` B). -/
def bsslMlkem768EncapEntropySpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (outCtPtr, outSsPtr, pubPtr, entPtr, ()) m Q _ =>
    if outCtPtr = 0#64 ∨ outSsPtr = 0#64 ∨ pubPtr = 0#64 ∨ entPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (ek ent32 ct ss : List UInt8) (t : PolyVec) (rho pkHash : List UInt8) (mat : PolyMat)
        (R : Mem 64 → Prop),
        MlKemPubMatchesEk ek t rho pkHash mat ∧ ent32.length = 32 ∧
        mlkem768EncapsInternal ek ent32 = some (ct, ss) ∧
        MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region outCtPtr mlkem768CtBytes ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq (ent32.At entPtr) ⋆ R) m ∧
        ∀ m',
          (Eq (ct.At outCtPtr) ⋆ Eq (ss.At outSsPtr) ⋆
            MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq (ent32.At entPtr) ⋆ R) m' →
          m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-- `#35`: `bssl_mlkem768_decap(out_ss, ct, ct_len, priv)` computes exact FIPS 203 Alg. 18
`mlkem768DecapsInternal dk ct` (with branchless FO implicit rejection `J(z || ct)`), scrubbing all
`5` stack buffers before returning `1#32`. -/
def bsslMlkem768DecapSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (outSsPtr, ctPtr, ctLen, privPtr, ()) m Q _ =>
    if outSsPtr = 0#64 ∨ ctPtr = 0#64 ∨ privPtr = 0#64 ∨
       ctLen ≠ BitVec.ofNat 64 mlkem768CtBytes then
      Q (0#32, ()) m
    else
      ∃ (dk ct ss : List UInt8) (t : PolyVec) (rho pkHash : List UInt8) (mat : PolyMat)
        (s : PolyVec) (fo : List UInt8) (R : Mem 64 → Prop),
        MlKemPrivMatchesDk dk t rho pkHash mat s fo ∧ ct.length = mlkem768CtBytes ∧
        mlkem768DecapsInternal dk ct = some ss ∧
        MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region outSsPtr mlkemSharedSecretBytes ⋆ Eq (ct.At ctPtr) ⋆
          MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R) m ∧
        ∀ m',
          (Eq (ss.At outSsPtr) ⋆ Eq (ct.At ctPtr) ⋆
            MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R) m' →
          m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-- `#36`: `bssl_x25519_mlkem768_keygen(out_share1216, out_priv, seed96)` computes RFC 10024
client share `mlkem768_ek (1184 B) || x25519_pub (32 B)` per `x25519MlKem768KeyGen`. -/
def bsslX25519Mlkem768KeygenSpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (outSharePtr, outPrivPtr, seedPtr, ()) m Q _ =>
    if outSharePtr = 0#64 ∨ outPrivPtr = 0#64 ∨ seedPtr = 0#64 then
      Q (0#32, ()) m
    else
      ∃ (seed96 share1216 : List UInt8) (privRef : X25519MlKem768Priv) (R : Mem 64 → Prop),
        seed96.length = 96 ∧
        x25519MlKem768KeyGen mlkemX25519PubFromPriv
          (seed96.take 32) ((seed96.drop 32).take 32) (seed96.drop 64) =
          some (share1216, privRef) ∧
        MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region outSharePtr x25519MlKem768ClientShareBytes ⋆
          region outPrivPtr bsslX25519MlKemPrivBytes ⋆ Eq (seed96.At seedPtr) ⋆ R) m ∧
        ∀ (t : PolyVec) (rho pkHash : List UInt8) (mat : PolyMat) (s : PolyVec)
          (fo : List UInt8) m',
          MlKemPrivMatchesDk privRef.mlkemDk t rho pkHash mat s fo →
          (Eq (share1216.At outSharePtr) ⋆
            X25519MlKem768PrivMem outPrivPtr t rho pkHash mat s fo privRef.x25519Priv ⋆
            Eq (seed96.At seedPtr) ⋆ R) m' →
          m'.inter ro.mem = ∅ → Q (1#32, ()) m'

/-- `#37`: `bssl_x25519_mlkem768_encap(out_share1120, out_shared64, scratch_pub, peer, len, ent64)`
computes RFC 10024 server encapsulation (`ct || xPub`, `kemSs || xSs`), rejecting non-canonical `ek`
and low-order X25519 points with `0#32`. -/
def bsslX25519Mlkem768EncapSpec (ro : RoState) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (outSharePtr, outSharedPtr, pubPtr, peerPtr, peerLen, entPtr, ()) m Q _ =>
    if outSharePtr = 0#64 ∨ outSharedPtr = 0#64 ∨ pubPtr = 0#64 ∨ peerPtr = 0#64 ∨
       entPtr = 0#64 ∨ peerLen ≠ BitVec.ofNat 64 x25519MlKem768ClientShareBytes then
      Q (0#32, ()) m
    else
      ∃ (peerShare ent64 : List UInt8) (R : Mem 64 → Prop),
        peerShare.length = x25519MlKem768ClientShareBytes ∧ ent64.length = 64 ∧
        (∀ t, vecByteDecode12Checked ((peerShare.take mlkem768EkBytes).take mlkem768DkPkeBytes) =
            some t →
          ∃ mat, expandMatrixABssl ((peerShare.take mlkem768EkBytes).drop mlkem768DkPkeBytes) =
            some mat) ∧
        MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region outSharePtr x25519MlKem768ServerShareBytes ⋆
          region outSharedPtr x25519MlKem768SharedBytes ⋆
          region pubPtr bsslMlKemPubBytes ⋆
          Eq (peerShare.At peerPtr) ⋆ Eq (ent64.At entPtr) ⋆ R) m ∧
        match x25519MlKem768Encaps mlkemX25519PubFromPriv mlkemX25519Ecdh
            peerShare (ent64.take 32) (ent64.drop 32) with
        | some (srvShare, shared64) =>
          ∀ m',
            (Eq (srvShare.At outSharePtr) ⋆ Eq (shared64.At outSharedPtr) ⋆
              region pubPtr bsslMlKemPubBytes ⋆
              Eq (peerShare.At peerPtr) ⋆ Eq (ent64.At entPtr) ⋆ R) m' →
            m'.inter ro.mem = ∅ → Q (1#32, ()) m'
        | none =>
          ∀ m',
            (region outSharePtr x25519MlKem768ServerShareBytes ⋆
              region outSharedPtr x25519MlKem768SharedBytes ⋆
              region pubPtr bsslMlKemPubBytes ⋆
              Eq (peerShare.At peerPtr) ⋆ Eq (ent64.At entPtr) ⋆ R) m' →
            m'.inter ro.mem = ∅ → Q (0#32, ()) m'

/-- `#38`: `bssl_x25519_mlkem768_decap(out_shared64, srv_share, share_len, priv)` computes RFC 10024
client decapsulation (`kemSs || xSs`), zeroing `out_shared64` and returning `0#32` on low-order
X25519 peer points. -/
def bsslX25519Mlkem768DecapSpec (ro : RoState) : Spec [i64, i64, i64, i64] [i32] :=
  fun (outSharedPtr, sharePtr, shareLen, privPtr, ()) m Q _ =>
    if outSharedPtr = 0#64 ∨ sharePtr = 0#64 ∨ privPtr = 0#64 ∨
       shareLen ≠ BitVec.ofNat 64 x25519MlKem768ServerShareBytes then
      Q (0#32, ()) m
    else
      ∃ (srvShare : List UInt8) (privRef : X25519MlKem768Priv) (t : PolyVec)
        (rho pkHash : List UInt8) (mat : PolyMat) (s : PolyVec) (fo : List UInt8)
        (R : Mem 64 → Prop),
        srvShare.length = x25519MlKem768ServerShareBytes ∧
        privRef.x25519Priv.length = 32 ∧
        MlKemPrivMatchesDk privRef.mlkemDk t rho pkHash mat s fo ∧
        MlKemFullRoMem ro ∧ m.inter ro.mem = ∅ ∧
        (region outSharedPtr x25519MlKem768SharedBytes ⋆ Eq (srvShare.At sharePtr) ⋆
          X25519MlKem768PrivMem privPtr t rho pkHash mat s fo privRef.x25519Priv ⋆ R) m ∧
        match x25519MlKem768Decaps mlkemX25519Ecdh privRef srvShare with
        | some shared64 =>
          ∀ m',
            (Eq (shared64.At outSharedPtr) ⋆ Eq (srvShare.At sharePtr) ⋆
              X25519MlKem768PrivMem privPtr t rho pkHash mat s fo privRef.x25519Priv ⋆ R) m' →
            m'.inter ro.mem = ∅ → Q (1#32, ()) m'
        | none =>
          ∀ m',
            (Eq ((List.replicate x25519MlKem768SharedBytes (0 : UInt8)).At outSharedPtr) ⋆
              Eq (srvShare.At sharePtr) ⋆
              X25519MlKem768PrivMem privPtr t rho pkHash mat s fo privRef.x25519Priv ⋆ R) m' →
            m'.inter ro.mem = ∅ → Q (0#32, ()) m'

/-! ## 7. Canonical `SpecEntry` Table (`Src/Crypto/Fipsmodule/MlKem/MlKem.lean` 1-to-1) -/

/-- Canonical `SpecEntry` table matching all `38` functions in
`Src.Crypto.Fipsmodule.MlKem.MlKem` 1-to-1. -/
def specs (ro : RoState) : List SpecEntry :=
  [ ⟨"mlkem_ct_memeq_mask", [i64, i64, i64], [i8], mlkemCtMemeqMaskSpec ro, true⟩
  , ⟨"mlkem_ct_gt_u32", [i32, i32], [i32], mlkemCtGtU32Spec, true⟩
  , ⟨"mlkem_reduce_once", [i16], [i16], mlkemReduceOnceSpec, true⟩
  , ⟨"mlkem_reduce_partial", [i32], [i32], mlkemReducePartialSpec, true⟩
  , ⟨"mlkem_reduce", [i32], [i16], mlkemReduceSpec, true⟩
  , ⟨"mlkem_ntt_layer", [i64, i64, i64], [], mlkemNttLayerSpec ro, true⟩
  , ⟨"bssl_mlkem_scalar_ntt", [i64], [], bsslMlkemScalarNttSpec ro, true⟩
  , ⟨"mlkem_inv_ntt_layer", [i64, i64, i64], [], mlkemInvNttLayerSpec ro, true⟩
  , ⟨"bssl_mlkem_scalar_inverse_ntt", [i64], [], bsslMlkemScalarInverseNttSpec ro, true⟩
  , ⟨"mlkem_scalar_add", [i64, i64], [], mlkemScalarAddSpec, true⟩
  , ⟨"mlkem_scalar_sub", [i64, i64], [], mlkemScalarSubSpec, true⟩
  , ⟨"mlkem_vec_mulcache_compute", [i64, i64], [], mlkemVecMulcacheComputeSpec ro, true⟩
  , ⟨"mlkem_scalar_mult_acc", [i64, i64, i64, i64], [], mlkemScalarMultAccSpec, true⟩
  , ⟨"mlkem_scalar_from_acc", [i64, i64], [], mlkemScalarFromAccSpec, true⟩
  , ⟨"mlkem_matrix_mult", [i64, i64, i64, i64, i8], [], mlkemMatrixMultSpec, true⟩
  , ⟨"mlkem_scalar_inner_product", [i64, i64, i64, i64], [], mlkemScalarInnerProductSpec, true⟩
  , ⟨"mlkem_sample_ntt_block", [i64, i64, i64], [i64], mlkemSampleNttBlockSpec, true⟩
  , ⟨"mlkem_matrix_expand", [i64, i64], [], mlkemMatrixExpandSpec ro, true⟩
  , ⟨"mlkem_cbd_eta2_prf", [i64, i64, i8], [], mlkemCbdEta2PrfSpec ro, true⟩
  , ⟨"mlkem_compress", [i16, i32], [i16], mlkemCompressSpec, true⟩
  , ⟨"mlkem_decompress", [i16, i32], [i16], mlkemDecompressSpec, true⟩
  , ⟨"mlkem_scalar_encode_12", [i64, i64], [], mlkemScalarEncode12Spec, true⟩
  , ⟨"mlkem_scalar_decode_12", [i64, i64], [i32], mlkemScalarDecode12Spec, true⟩
  , ⟨"mlkem_scalar_encode_10", [i64, i64], [], mlkemScalarEncode10Spec, true⟩
  , ⟨"mlkem_scalar_decode_10", [i64, i64], [], mlkemScalarDecode10Spec, true⟩
  , ⟨"mlkem_scalar_encode_4", [i64, i64], [], mlkemScalarEncode4Spec, true⟩
  , ⟨"mlkem_scalar_decode_4", [i64, i64], [], mlkemScalarDecode4Spec, true⟩
  , ⟨"mlkem_scalar_encode_1", [i64, i64], [], mlkemScalarEncode1Spec, true⟩
  , ⟨"mlkem_scalar_decode_1", [i64, i64], [], mlkemScalarDecode1Spec, true⟩
  , ⟨"mlkem_encrypt_cpa", [i64, i64, i64, i64], [], mlkemEncryptCpaSpec ro, true⟩
  , ⟨"mlkem_decrypt_cpa", [i64, i64, i64], [], mlkemDecryptCpaSpec ro, true⟩
  , ⟨"bssl_mlkem768_generate_key_seed", [i64, i64, i64], [i32],
      bsslMlkem768GenerateKeySeedSpec ro, true⟩
  , ⟨"bssl_mlkem768_parse_public_key", [i64, i64, i64], [i32],
      bsslMlkem768ParsePublicKeySpec ro, true⟩
  , ⟨"bssl_mlkem768_encap_entropy", [i64, i64, i64, i64], [i32],
      bsslMlkem768EncapEntropySpec ro, true⟩
  , ⟨"bssl_mlkem768_decap", [i64, i64, i64, i64], [i32], bsslMlkem768DecapSpec ro, true⟩
  , ⟨"bssl_x25519_mlkem768_keygen", [i64, i64, i64], [i32],
      bsslX25519Mlkem768KeygenSpec ro, true⟩
  , ⟨"bssl_x25519_mlkem768_encap", [i64, i64, i64, i64, i64, i64], [i32],
      bsslX25519Mlkem768EncapSpec ro, true⟩
  , ⟨"bssl_x25519_mlkem768_decap", [i64, i64, i64, i64], [i32],
      bsslX25519Mlkem768DecapSpec ro, true⟩ ]

end

end LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
