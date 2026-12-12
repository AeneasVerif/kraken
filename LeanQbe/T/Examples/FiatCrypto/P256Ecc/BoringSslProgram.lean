module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Program
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.FlatLemmas

/-!
# BoringSSL-Fidelity NIST P-256 ECC Spec & Hardened PHOAS IR (`P256Ecc.BoringSslProgram`)

Upstream-faithful BoringSSL (`crypto/fipsmodule/ec/oct.cc.inc`, `ec_GFp_simple_is_on_curve`,
`EC_KEY_check_key`, `ECDH_compute_key`) pure mathematical specification, kernel-verified RFC 5903 /
Wycheproof KATs (positive & negative), and 100% DOIT-safe PHOAS / `tqbe` IR extending `p256EccMod`:
1. Exact 4-limb constants for `b256Mont`, `n256`, `Gx`, `Gy`, scalar/curve validity predicates
   (`p256ScalarValid`, `p256OnCurveB`), Montgomery-domain curve check equivalence
   (`p256OnCurveMont_eq`), and 32-byte big-endian (`bigEndian32`, `encodeBE32`, 4×`bswap64`) +
   SEC1 uncompressed (`0x04 || BE32(x) || BE32(y)`) codecs.
2. Hardened pure specifications (`p256ScalarMulChecked`, `p256EcdhSec1Spec`, `p256KeygenSec1Spec`,
   `p256ScalarMulBytesChecked`) rejecting `d = 0`, `d ≥ n256`, off-curve points, `(0, 0)`,
   out-of-range coordinates `≥ p256`, invalid SEC1 prefixes, and infinity outputs (`Z = 0`).
3. Ten new DOIT-safe IR functions (`p256_point_on_curve`, `p256_scalar_valid`, `p256_be32_swap`,
   `p256_memzero`, `p256_scalarmult_checked`, `p256_scalarmult_bytes_checked`,
   `p256_ecdh_sec1_ws`, `p256_ecdh_sec1`, `p256_keygen_sec1_ws`, `p256_keygen_sec1`) with
   `Expr.stackalloc 896 16` + unconditional stack zeroization on the SEC1 entrypoints, extending
   `p256EccMod` into the 23-function acyclic, DOIT-safe `p256BsslMod`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.P256

/-! ## 1. Montgomery Curve Constant, Order, & Generator Limbs -/

/-- Montgomery representation of Weierstrass coefficient `b`: `(b256 * R) mod p256`. -/
@[expose] public def b256Mont : Nat := toMont b256

/-- 64-bit little-endian limbs of `b256Mont = toMont b256`. -/
@[expose] public def b256Mont_0 : BitVec 64 := 0xd89cdf6229c4bddf#64
@[expose] public def b256Mont_1 : BitVec 64 := 0xacf005cd78843090#64
@[expose] public def b256Mont_2 : BitVec 64 := 0xe5a220abf7212ed6#64
@[expose] public def b256Mont_3 : BitVec 64 := 0xdc30061d04874834#64

/-- 64-bit little-endian limbs of subgroup order `n256`. -/
@[expose] public def n256_0 : BitVec 64 := 0xf3b9cac2fc632551#64
@[expose] public def n256_1 : BitVec 64 := 0xbce6faada7179e84#64
@[expose] public def n256_2 : BitVec 64 := 0xffffffffffffffff#64
@[expose] public def n256_3 : BitVec 64 := 0xffffffff00000000#64

/-- 64-bit little-endian limbs of generator x-coordinate `Gx`. -/
@[expose] public def gx_0 : BitVec 64 := 0xf4a13945d898c296#64
@[expose] public def gx_1 : BitVec 64 := 0x77037d812deb33a0#64
@[expose] public def gx_2 : BitVec 64 := 0xf8bce6e563a440f2#64
@[expose] public def gx_3 : BitVec 64 := 0x6b17d1f2e12c4247#64

/-- 64-bit little-endian limbs of generator y-coordinate `Gy`. -/
@[expose] public def gy_0 : BitVec 64 := 0xcbb6406837bf51f5#64
@[expose] public def gy_1 : BitVec 64 := 0x2bce33576b315ece#64
@[expose] public def gy_2 : BitVec 64 := 0x8ee7eb4a7c0f9e16#64
@[expose] public def gy_3 : BitVec 64 := 0x4fe342e2fe1a7f9b#64

public theorem b256Mont_limbs_val :
    limbsVal [b256Mont_0, b256Mont_1, b256Mont_2, b256Mont_3] = b256Mont := by decide

public theorem b256Mont_lt : b256Mont < p256 := by decide

public theorem b256_lt : b256 < p256 := by decide

public theorem n256_limbs_val :
    limbsVal [n256_0, n256_1, n256_2, n256_3] = n256 := by decide

public theorem n256_lt_pow256 : n256 < 2 ^ 256 := by decide

public theorem gx_limbs_val :
    limbsVal [gx_0, gx_1, gx_2, gx_3] = Gx := by decide

public theorem gy_limbs_val :
    limbsVal [gy_0, gy_1, gy_2, gy_3] = Gy := by decide

public theorem gx_lt : Gx < p256 := by decide

public theorem gy_lt : Gy < p256 := by decide

/-! ## 2. Security Predicates & Montgomery Curve Check Equivalence -/

/-- Valid NIST P-256 private scalar predicate: `1 ≤ d < n256` (BoringSSL `EC_KEY_check_key`). -/
@[expose] public def p256ScalarValid (d : Nat) : Bool :=
  decide (1 ≤ d ∧ d < n256)

/-- Decidable affine NIST P-256 curve-membership predicate (`x < p256`, `y < p256`, and
`y^2 ≡ x^3 - 3x + b (mod p256)`), matching BoringSSL `ec_GFp_simple_is_on_curve`. -/
@[expose] public def p256OnCurveB (x y : Nat) : Bool :=
  decide (x < p256 ∧ y < p256 ∧
    fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256)

public theorem p256OnCurveB_iff_onCurve (x y : Nat) :
    p256OnCurveB x y = true ↔ AffPt.onCurve (.pt x y) := by
  simp [p256OnCurveB, AffPt.onCurve]

public theorem p256OnCurveB_zero_zero : p256OnCurveB 0 0 = false := by decide

public theorem p256OnCurveB_G : p256OnCurveB Gx Gy = true := by decide

private theorem fromMont_eq_iff {a b : Nat} (ha : a < p256) (hb : b < p256) :
    fromMont a = fromMont b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg toMont h
    rwa [toMont_fromMont, toMont_fromMont, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  · intro h
    rw [h]

public theorem fpSub_eq_zero_iff {a b : Nat} (ha : a < p256) (hb : b < p256) :
    fpSub a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hi : ((fpSub a b : Nat) : Int) % (p256 : Int) = ((a : Int) - (b : Int)) % (p256 : Int) :=
      fpSub_int_cast a b
    rw [h] at hi
    have h0 : ((a : Int) - (b : Int)) % (p256 : Int) = 0 := by simpa using hi.symm
    have h1 : (a : Int) % (p256 : Int) = (b : Int) % (p256 : Int) := by
      have ha' : (a : Int) = ((a : Int) - (b : Int)) + (b : Int) := by omega
      rw [ha', Int.add_emod, h0, Int.zero_add, Int.emod_emod]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
    exact Int.ofNat.inj h1
  · intro h
    subst h
    have hi : ((fpSub a a : Nat) : Int) % (p256 : Int) = 0 := by
      rw [fpSub_int_cast]; simp
    have hlt := fpSub_lt a a
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hi
    exact Int.ofNat.inj hi

/-- Montgomery-domain Weierstrass check `yR^2 = (xR^2 - 3R)*xR + bR` is equivalent to the
standard-domain curve equation `y^2 = x^3 + a*x + b (mod p256)` for canonical `x, y < p256`. -/
public theorem p256OnCurveMont_eq (x y : Nat) (hx : x < p256) (hy : y < p256) :
    montSqr (toMont y) =
      fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p256RMod p256RMod) p256RMod))
        (toMont x)) b256Mont ↔
    fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 := by
  rw [← fromMont_eq_iff (montSqr_lt _) (fpAdd_lt _ _)]
  have hL : fromMont (montSqr (toMont y)) = fpSqr y := by
    rw [fromMont_montSqr, fromMont_toMont, Nat.mod_eq_of_lt hy]
  have hB : fromMont b256Mont = b256 := by
    unfold b256Mont
    rw [fromMont_toMont, Nat.mod_eq_of_lt b256_lt]
  have h3 : fpAdd (fpAdd 1 1) 1 = 3 := by decide
  have hR : fromMont
      (fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p256RMod p256RMod) p256RMod))
        (toMont x)) b256Mont) =
      fpAdd (fpMul (fpSub (fpSqr x) 3) x) b256 := by
    rw [fromMont_fpAdd, fromMont_montMul, fromMont_fpSub, fromMont_montSqr,
      fromMont_fpAdd, fromMont_fpAdd, fromMont_RMod, fromMont_toMont, Nat.mod_eq_of_lt hx,
      hB, h3]
  rw [hL, hR]
  have hRhsEq : fpAdd (fpMul (fpSub (fpSqr x) 3) x) b256 =
      fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 := by
    have hlt1 := fpAdd_lt (fpMul (fpSub (fpSqr x) 3) x) b256
    have hlt2 := fpAdd_lt (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256
    have hmod_mul : ∀ u v : Int, (u % (p256 : Int) * v) % (p256 : Int) = (u * v) % (p256 : Int) :=
      fun u v => by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hmod_add_l : ∀ u v : Int,
        (u % (p256 : Int) + v) % (p256 : Int) = (u + v) % (p256 : Int) :=
      fun u v => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have ha3 : (a256 : Int) % (p256 : Int) = (-3 : Int) % (p256 : Int) := by decide
    have h1 : ((fpAdd (fpMul (fpSub (fpSqr x) 3) x) b256 : Nat) : Int) % (p256 : Int) =
        (((x : Int) * x - 3) * x + b256) % (p256 : Int) := by
      rw [fpAdd_int_cast, ← hmod_add_l, fpMul_int_cast, ← hmod_mul, fpSub_int_cast]
      have hsq : ((fpSqr x : Nat) : Int) % (p256 : Int) = ((x : Int) * x) % (p256 : Int) :=
        fpSqr_int_cast x
      have hsub : (((fpSqr x : Nat) : Int) - ((3 : Nat) : Int)) % (p256 : Int) =
          ((x : Int) * x - 3) % (p256 : Int) := by
        rw [Int.sub_emod, hsq, ← Int.sub_emod]; rfl
      rw [hsub, hmod_mul, hmod_add_l]
    have h2 : ((fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 : Nat) : Int) % (p256 : Int) =
        (((x : Int) * x * x + (-3 : Int) * x) + b256) % (p256 : Int) := by
      rw [fpAdd_int_cast, ← hmod_add_l, fpAdd_int_cast]
      have hmx : ((fpMul (fpSqr x) x : Nat) : Int) % (p256 : Int) =
          ((x : Int) * x * x) % (p256 : Int) := by
        rw [fpMul_int_cast, ← hmod_mul, fpSqr_int_cast, hmod_mul]
      have hma : ((fpMul a256 x : Nat) : Int) % (p256 : Int) =
          ((-3 : Int) * x) % (p256 : Int) := by
        rw [fpMul_int_cast, ← hmod_mul, ha3, hmod_mul]
      have hsum :
          (((fpMul (fpSqr x) x : Nat) : Int) + ((fpMul a256 x : Nat) : Int)) % (p256 : Int) =
          ((x : Int) * x * x + (-3 : Int) * x) % (p256 : Int) := by
        rw [Int.add_emod, hmx, hma, ← Int.add_emod]
      rw [hsum, hmod_add_l]
    have hpoly : ((x : Int) * x - 3) * x + b256 = ((x : Int) * x * x + (-3 : Int) * x) + b256 := by
      grind
    have heqInt : ((fpAdd (fpMul (fpSub (fpSqr x) 3) x) b256 : Nat) : Int) % (p256 : Int) =
        ((fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 : Nat) : Int) % (p256 : Int) := by
      rw [h1, h2, hpoly]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at heqInt
    exact Int.ofNat.inj heqInt
  rw [hRhsEq]

/-! ## 3. Big-Endian 32-Byte Codec & 4×`bswap64` Word-Reversal Lemmas -/

/-- Big-endian natural number value of a byte list (defined as `littleEndian bs.reverse`). -/
@[expose] public def bigEndian32 (bs : List UInt8) : Nat :=
  littleEndian bs.reverse

/-- Big-endian 32-byte encoding of `n mod 2^256`. -/
@[expose] public def encodeBE32 (n : Nat) : List UInt8 :=
  (decodeBytesAux n 32).reverse

public theorem encodeBE32_length (n : Nat) : (encodeBE32 n).length = 32 := by
  simp [encodeBE32, decodeBytesAux_length]

public theorem bigEndian32_lt (bs : List UInt8) : bigEndian32 bs < 2 ^ (8 * bs.length) := by
  simpa [bigEndian32, List.length_reverse] using littleEndian_lt bs.reverse

public theorem bigEndian32_encodeBE32 (n : Nat) : bigEndian32 (encodeBE32 n) = n % 2 ^ 256 := by
  unfold bigEndian32 encodeBE32
  rw [List.reverse_reverse]
  have hlen : (decodeBytesAux n 32).length = 32 := decodeBytesAux_length n 32
  have hle := (decodeBytesAux_eq_iff n (decodeBytesAux n 32)).mp (by rw [hlen])
  simpa [hlen] using hle.symm

public theorem encodeBE32_bigEndian32 {bs : List UInt8} (h : bs.length = 32) :
    encodeBE32 (bigEndian32 bs) = bs := by
  unfold encodeBE32 bigEndian32
  have hlen : bs.reverse.length = 32 := by simp [h]
  have hdec : decodeBytesAux (littleEndian bs.reverse) 32 = bs.reverse := by
    have := (decodeBytesAux_eq_iff (littleEndian bs.reverse) bs.reverse).mpr
      (Nat.mod_eq_of_lt (littleEndian_lt bs.reverse))
    rwa [hlen] at this
  rw [hdec, List.reverse_reverse]

public theorem encodeBE32_zero : encodeBE32 0 = List.replicate 32 0 := by decide

private theorem bswapBits_go_getLsbD {w : Nat} (x : BitVec w) :
    ∀ (n j : Nat), j < 8 * n →
      (bswapBits.go x n).getLsbD j = x.getLsbD (8 * (n - 1 - j / 8) + j % 8)
  | 0, _, hj => absurd hj (by omega)
  | n + 1, j, hj => by
    simp only [bswapBits.go, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      congr 1; omega
    · simp only [h8, ↓reduceIte, bswapBits_go_getLsbD x n (j - 8) (by omega)]
      congr 1; omega

public theorem bswapBits64_getLsbD (w : BitVec 64) (j : Nat) (hj : j < 64) :
    (bswapBits w).getLsbD j = w.getLsbD (8 * (7 - j / 8) + j % 8) := by
  rw [bswapBits, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
  exact bswapBits_go_getLsbD w 8 j hj

public theorem bswapBits64_bswapBits64 (w : BitVec 64) : bswapBits (bswapBits w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bswapBits64_getLsbD _ j hj, bswapBits64_getLsbD _ _ (by omega)]
  congr 1
  omega

private theorem getElem_decodeBytesAux {n k i : Nat} (hi : i < k) :
    (decodeBytesAux n k)[i]'(by rw [decodeBytesAux_length]; exact hi) =
      UInt8.ofNat ((n / 2 ^ (8 * i)) % 256) := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [decodeBytesAux]
    | succ i =>
      simp only [decodeBytesAux, List.getElem_cons_succ]
      rw [ih (by omega)]
      congr 2
      rw [Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add, Nat.mul_comm]

private theorem int_toBytes8_eq_decodeBytesAux (w : BitVec 64) :
    Int.toBytes 8 w.toInt = decodeBytesAux w.toNat 8 := by
  have hlen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
  have hle : littleEndian (Int.toBytes 8 w.toInt) = w.toNat := by
    have h := littleEndian_bytes64 [w]
    simpa [bytes64, limbsVal] using h
  have hdec := (decodeBytesAux_eq_iff w.toNat (Int.toBytes 8 w.toInt)).mpr
    (by rw [hlen, hle, Nat.mod_eq_of_lt w.isLt])
  rw [hlen] at hdec
  exact hdec.symm

/-- Reversing the 8 little-endian bytes of a `BitVec 64` equals the 8 bytes of `bswapBits w`. -/
public theorem int_toBytes8_bswapBits (w : BitVec 64) :
    Int.toBytes 8 (bswapBits w).toInt = (Int.toBytes 8 w.toInt).reverse := by
  rw [int_toBytes8_eq_decodeBytesAux, int_toBytes8_eq_decodeBytesAux]
  refine List.ext_getElem (by simp [decodeBytesAux_length]) fun i h1 h2 => ?_
  have hi : i < 8 := by simpa [decodeBytesAux_length] using h1
  rw [List.getElem_reverse, getElem_decodeBytesAux hi,
    getElem_decodeBytesAux (by rw [decodeBytesAux_length]; omega)]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hbyte : ∀ (v : BitVec 64) (s : Nat), s < 8 →
      (UInt8.ofNat ((v.toNat / 2 ^ (8 * s)) % 256)).toBitVec.getLsbD j =
        v.getLsbD (8 * s + j) := fun v s hs => by
    change (BitVec.ofNat 8 ((v.toNat / 2 ^ (8 * s)) % 256)).getLsbD j = v.getLsbD (8 * s + j)
    rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
      show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
      decide_eq_true hj, Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.add_comm]
  rw [hbyte (bswapBits w) i hi, hbyte w _ (by rw [decodeBytesAux_length]; omega),
    bswapBits64_getLsbD w (8 * i + j) (by omega)]
  congr 1
  rw [decodeBytesAux_length]
  omega

/-- Generic byte-reversal bridge: `bswapBits` each 64-bit word and reverse the word list equals
reversing the concatenated byte stream. -/
public theorem bytes64_map_bswap_reverse (xs : List (BitVec 64)) :
    bytes64 (xs.map bswapBits).reverse = (bytes64 xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.reverse_cons, bytes64_append]
    change bytes64 (rest.map bswapBits).reverse ++ (Int.toBytes 8 (bswapBits x).toInt ++ []) =
      (Int.toBytes 8 x.toInt ++ bytes64 rest).reverse
    rw [ih, List.append_nil, int_toBytes8_bswapBits, List.reverse_append]

/-- 4-word specialization matching `p256_be32_swap`: storing `[bswap w3, bswap w2, bswap w1,
bswap w0]` produces the exact byte-reversal of `bytes64 [w0, w1, w2, w3]`. -/
public theorem bytes64_bswap4_eq_reverse (w0 w1 w2 w3 : BitVec 64) :
    bytes64 [bswapBits w3, bswapBits w2, bswapBits w1, bswapBits w0] =
      (bytes64 [w0, w1, w2, w3]).reverse := by
  simpa using bytes64_map_bswap_reverse [w0, w1, w2, w3]

/-- Arithmetic specialization matching `p256_be32_swap`: the little-endian limb value of the
4×`bswap64`-reversed words equals `bigEndian32` of the original 32 bytes. -/
public theorem limbsVal_bswap4_eq_bigEndian32 (w0 w1 w2 w3 : BitVec 64) :
    limbsVal [bswapBits w3, bswapBits w2, bswapBits w1, bswapBits w0] =
      bigEndian32 (bytes64 [w0, w1, w2, w3]) := by
  rw [← littleEndian_bytes64, bytes64_bswap4_eq_reverse]; rfl

/-! ## 4. SEC1 Uncompressed Point Codec & Hardened BoringSSL Specifications -/

/-- Lift an affine point to standard-domain Jacobian coordinates (`(0, 0) ↦ inf`). -/
@[expose] public def JacPt.ofAff : AffPt → JacPt
  | .inf => JacPt.inf
  | .pt x y => ⟨x % p256, y % p256, if x % p256 = 0 ∧ y % p256 = 0 then 0 else 1⟩

/-- Standard-domain 256-bit constant-time Jacobian scalar multiplication `d * P`. -/
@[expose] public def jacScalarMul (d : Nat) (P : JacPt) : JacPt :=
  jacScalarMulLoop d P 256 JacPt.inf

public theorem jacToAffPair_jacScalarMul_eq (d x y : Nat) :
    jacToAffPair (jacScalarMul d (JacPt.ofAff (.pt x y))) = p256ScalarMul d x y := rfl

public theorem jacScalarMulLoopMont_canonical (k : Nat) (P : JacPt) :
    ∀ rem acc, P.canonical → acc.canonical → (jacScalarMulLoopMont k P rem acc).canonical
  | 0, acc, _, hacc => hacc
  | rem + 1, acc, hP, hacc => by
    rw [jacScalarMulLoopMont_succ]
    refine jacScalarMulLoopMont_canonical k P rem _ hP ?_
    unfold jacScalarStepMont
    split
    · exact jacDoubleMont_canonical acc
    · exact jacAddMont_canonical (jacDoubleMont acc) P

/-- Decode a 65-byte SEC1 uncompressed NIST P-256 point (`0x04 || BE32(x) || BE32(y)`),
verifying exact length, tag `0x04`, canonical coordinates `< p256`, and curve membership. -/
@[expose] public def sec1DecodeUncompressed (bs : List UInt8) : Option (Nat × Nat) :=
  if bs.length == 65 && bs[0]? == some 0x04 then
    let x := bigEndian32 ((bs.drop 1).take 32)
    let y := bigEndian32 (bs.drop 33)
    if p256OnCurveB x y then some (x, y) else none
  else none

/-- Encode affine `(x, y)` as a 65-byte SEC1 uncompressed point `0x04 || BE32(x) || BE32(y)`. -/
@[expose] public def sec1EncodeUncompressed (x y : Nat) : List UInt8 :=
  0x04 :: encodeBE32 x ++ encodeBE32 y

public theorem sec1EncodeUncompressed_length (x y : Nat) :
    (sec1EncodeUncompressed x y).length = 65 := by
  simp [sec1EncodeUncompressed, encodeBE32_length]

public theorem sec1DecodeUncompressed_encode {x y : Nat} (h : p256OnCurveB x y = true) :
    sec1DecodeUncompressed (sec1EncodeUncompressed x y) = some (x, y) := by
  have hxy : x < p256 ∧ y < p256 := by
    have := (p256OnCurveB_iff_onCurve x y).mp h
    exact ⟨this.1, this.2.1⟩
  have hlt256 : p256 < 2 ^ 256 := by decide
  have hxMod : x % 2 ^ 256 = x := Nat.mod_eq_of_lt (Nat.lt_trans hxy.1 hlt256)
  have hyMod : y % 2 ^ 256 = y := Nat.mod_eq_of_lt (Nat.lt_trans hxy.2 hlt256)
  unfold sec1DecodeUncompressed sec1EncodeUncompressed
  have hlen : (0x04 :: encodeBE32 x ++ encodeBE32 y).length = 65 := by
    simp [encodeBE32_length]
  have hhead : (0x04 :: encodeBE32 x ++ encodeBE32 y)[0]? = some 0x04 := by
    rw [List.cons_append]; rfl
  have hdrop1 : ((0x04 :: encodeBE32 x ++ encodeBE32 y).drop 1).take 32 = encodeBE32 x := by
    simp [encodeBE32_length]
  have hdrop33 : (0x04 :: encodeBE32 x ++ encodeBE32 y).drop 33 = encodeBE32 y := by
    simp [encodeBE32_length]
  simp only [hlen, hhead, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    hdrop1, hdrop33, bigEndian32_encodeBE32, hxMod, hyMod, h]

/-- Checked scalar multiplication enforcing BoringSSL's 3 security invariants:
`1 ≤ d < n256`, `(x, y)` on P-256 (`x, y < p256`, rejecting `(0, 0)`), and output `Z ≠ 0`. -/
@[expose] public def p256ScalarMulChecked (d x y : Nat) : Option (Nat × Nat) :=
  if p256ScalarValid d && p256OnCurveB x y then
    let Q := jacScalarMul d (JacPt.ofAff (.pt x y))
    if Q.Z != 0 then some (jacToAffPair Q) else none
  else none

public theorem p256ScalarMulChecked_eq_some_iff (d x y ox oy : Nat) :
    p256ScalarMulChecked d x y = some (ox, oy) ↔
      p256ScalarValid d = true ∧ p256OnCurveB x y = true ∧
      (jacScalarMul d (JacPt.ofAff (.pt x y))).Z ≠ 0 ∧
      p256ScalarMul d x y = (ox, oy) := by
  unfold p256ScalarMulChecked
  dsimp only
  by_cases hvalid : p256ScalarValid d = true ∧ p256OnCurveB x y = true
  · simp only [hvalid.1, hvalid.2, Bool.and_self, ↓reduceIte]
    by_cases hz : (jacScalarMul d (JacPt.ofAff (.pt x y))).Z = 0
    · simp [hz]
    · have hne : ((jacScalarMul d (JacPt.ofAff (.pt x y))).Z != 0) = true := by
        simp [bne_iff_ne, hz]
      simp only [hne, ↓reduceIte, Option.some.injEq, ne_eq, hz,
        not_false_eq_true, true_and]
      rfl
  · have hf : (p256ScalarValid d && p256OnCurveB x y) = false := by
      cases hd : p256ScalarValid d <;> cases hp : p256OnCurveB x y <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hd, hp, _⟩
    exact hvalid ⟨hd, hp⟩

/-- BoringSSL / TLS 1.3 ECDHE pure spec: 32-byte BE scalar + 65-byte SEC1 uncompressed peer
public key ↦ 32-byte BE shared `X`-coordinate (`ECDH_compute_key`). -/
@[expose] public def p256EcdhSec1Spec (scalarBE32 peerSEC1 : List UInt8) : Option (List UInt8) :=
  if scalarBE32.length == 32 then
    match sec1DecodeUncompressed peerSEC1 with
    | some (x, y) =>
        match p256ScalarMulChecked (bigEndian32 scalarBE32) x y with
        | some (ox, _) => some (encodeBE32 ox)
        | none => none
    | none => none
  else none

/-- BoringSSL / TLS 1.3 P-256 keygen pure spec: 32-byte BE private scalar ↦ 65-byte SEC1
uncompressed public key `0x04 || BE32(ox) || BE32(oy)`. -/
@[expose] public def p256KeygenSec1Spec (scalarBE32 : List UInt8) : Option (List UInt8) :=
  if scalarBE32.length == 32 then
    match p256ScalarMulChecked (bigEndian32 scalarBE32) Gx Gy with
    | some (ox, oy) => some (sec1EncodeUncompressed ox oy)
    | none => none
  else none

/-- Hardened little-endian byte-buffer spec checking `slen = 32`, `plen = 64`, `1 ≤ d < n256`,
`p256OnCurveB x y`, and output `Z ≠ 0`. -/
@[expose] public def p256ScalarMulBytesChecked (sLE32 ptLE64 : List UInt8) : Option (List UInt8) :=
  if sLE32.length == 32 && ptLE64.length == 64 then
    let d := littleEndian sLE32
    let x := littleEndian (ptLE64.take 32)
    let y := littleEndian (ptLE64.drop 32)
    match p256ScalarMulChecked d x y with
    | some (ox, oy) => some (decodeBytesAux ox 32 ++ decodeBytesAux oy 32)
    | none => none
  else none

/-! ## 5. Kernel-Verified RFC 5903 Group 19 & Wycheproof Positive / Negative KATs -/

public theorem rfc5903_keygen_i_sec1 :
    p256KeygenSec1Spec (encodeBE32 rfc5903_i_priv) =
      some (sec1EncodeUncompressed rfc5903_i_pubx rfc5903_i_puby) := by t_kernel_rfl

public theorem rfc5903_keygen_r_sec1 :
    p256KeygenSec1Spec (encodeBE32 rfc5903_r_priv) =
      some (sec1EncodeUncompressed rfc5903_r_pubx rfc5903_r_puby) := by t_kernel_rfl

public theorem rfc5903_ecdh_ir_sec1 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (sec1EncodeUncompressed rfc5903_r_pubx rfc5903_r_puby) =
      some (encodeBE32 rfc5903_shared_x) := by t_kernel_rfl

public theorem rfc5903_ecdh_ri_sec1 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_r_priv)
        (sec1EncodeUncompressed rfc5903_i_pubx rfc5903_i_puby) =
      some (encodeBE32 rfc5903_shared_x) := by t_kernel_rfl

public theorem wycheproof1_ecdh_sec1 :
    p256EcdhSec1Spec (encodeBE32 wycheproof1_priv)
        (sec1EncodeUncompressed wycheproof1_pubx wycheproof1_puby) =
      some (encodeBE32 wycheproof1_shared_x) := by t_kernel_rfl

public theorem wycheproof_reject_invalid_curve_gy1 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (sec1EncodeUncompressed Gx (Gy + 1)) = none := by decide

public theorem wycheproof_reject_invalid_curve_1_1 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (sec1EncodeUncompressed 1 1) = none := by decide

public theorem wycheproof_reject_infinity_0_0 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (sec1EncodeUncompressed 0 0) = none := by decide

public theorem wycheproof_reject_sec1_prefix_02 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (0x02 :: encodeBE32 Gx ++ encodeBE32 Gy) = none := by decide

public theorem wycheproof_reject_sec1_prefix_03 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (0x03 :: encodeBE32 Gx ++ encodeBE32 Gy) = none := by decide

public theorem wycheproof_reject_sec1_prefix_00 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (0x00 :: encodeBE32 Gx ++ encodeBE32 Gy) = none := by decide

public theorem wycheproof_reject_x_eq_p256 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (sec1EncodeUncompressed p256 Gy) = none := by decide

public theorem wycheproof_reject_y_eq_p256 :
    p256EcdhSec1Spec (encodeBE32 rfc5903_i_priv)
        (sec1EncodeUncompressed Gx p256) = none := by decide

public theorem wycheproof_reject_scalar_0 :
    p256EcdhSec1Spec (encodeBE32 0) (sec1EncodeUncompressed Gx Gy) = none := by decide

public theorem wycheproof_reject_scalar_n256 :
    p256EcdhSec1Spec (encodeBE32 n256) (sec1EncodeUncompressed Gx Gy) = none := by decide

public theorem wycheproof_reject_scalar_n256_plus_1 :
    p256EcdhSec1Spec (encodeBE32 (n256 + 1)) (sec1EncodeUncompressed Gx Gy) = none := by decide

public theorem wycheproof_keygen_reject_scalar_0 :
    p256KeygenSec1Spec (encodeBE32 0) = none := by decide

public theorem wycheproof_keygen_reject_scalar_n256 :
    p256KeygenSec1Spec (encodeBE32 n256) = none := by decide

public theorem wycheproof_le_reject_0_0 :
    p256ScalarMulBytesChecked (decodeBytesAux rfc5903_i_priv 32)
        (List.replicate 64 0) = none := by decide

/-! ## 6. DOIT-Safe Hardened PHOAS / `tqbe` IR Functions -/

/-- `p256_point_on_curve(ppt, ws) -> rc`: branchless (`0` branches) Montgomery-domain Weierstrass
curve check for canonical `x, y < p256` at `ppt[0..32)`, `ppt[32..64)` using `ws` = 192 B
(6 slots `s0..s5`). Returns `1#64` iff `y^2 ≡ x^3 - 3x + b (mod p256)`, else `0#64`. -/
@[expose] public def p256PointOnCurveBody : Func [i64, i64] [i64] :=
  tqbe(%ppt:l, %ws:l) -> l {
    %pptY:l = add %ppt, 32
    %s1:l   = add %ws, 32
    %s2:l   = add %ws, 64
    %s3:l   = add %ws, 96
    %s4:l   = add %ws, 128
    %s5:l   = add %ws, 160
    -- s0 = xR = toMont x, s1 = yR = toMont y
    use storeConst4K(%s5, ⟨r2Mod_0⟩, ⟨r2Mod_1⟩, ⟨r2Mod_2⟩, ⟨r2Mod_3⟩)
    call $p256_mul(%ws, %ppt, %s5)
    call $p256_mul(%s1, %pptY, %s5)
    -- s2 = lhs = yR^2
    call $p256_sqr(%s2, %s1)
    -- s3 = 3R = (R mod p) + (R mod p) + (R mod p)
    use storeConst4K(%s5, ⟨rMod_0⟩, ⟨rMod_1⟩, ⟨rMod_2⟩, ⟨rMod_3⟩)
    call $p256_add(%s3, %s5, %s5)
    call $p256_add(%s3, %s3, %s5)
    -- s4 = rhs = (xR^2 - 3R) * xR + b256Mont
    call $p256_sqr(%s4, %ws)
    call $p256_sub(%s4, %s4, %s3)
    call $p256_mul(%s4, %s4, %ws)
    use storeConst4K(%s5, ⟨b256Mont_0⟩, ⟨b256Mont_1⟩, ⟨b256Mont_2⟩, ⟨b256Mont_3⟩)
    call $p256_add(%s4, %s4, %s5)
    -- diff = lhs - rhs; return isZero4K(diff)
    call $p256_sub(%s2, %s2, %s4)
    %rc:l <- isZero4K(%s2)
    ret %rc
  }

/-- `p256_scalar_valid(pscalar_le) -> rc`: branchless (`0` branches, 100% constant-time) check
that the 4 little-endian limbs at `pscalar_le` satisfy `1 ≤ d < n256`. Returns `1#64` iff valid,
else `0#64`. -/
@[expose] public def p256ScalarValidBody : Func [i64] [i64] :=
  tqbe(%pscalar:l) -> l {
    %d0:l, %d1:l, %d2:l, %d3:l <- load4K(%pscalar)
    %o01:l = or %d0, %d1
    %o23:l = or %d2, %d3
    %oall:l = or %o01, %o23
    %nz:b = cnel %oall, 0
    %s0:l, %w0:b = subb %d0, imm ⟨n256_0⟩, false
    %s1:l, %w1:b = subb %d1, imm ⟨n256_1⟩, %w0
    %s2:l, %w2:b = subb %d2, imm ⟨n256_2⟩, %w1
    %s3:l, %w3:b = subb %d3, imm ⟨n256_3⟩, %w2
    %ok:b = and %nz, %w3
    %rc:l = select %ok, 1, 0
    ret %rc
  }

/-- `p256_be32_swap(dst, src)`: branchless (`0` branches) 32-byte endianness swap via 4×`bswap`
word reversal. Supports both disjoint buffers and in-place `dst = src`. -/
@[expose] public def p256Be32SwapBody : Func [i64, i64] [] :=
  tqbe(%dst:l, %src:l) -> () {
    %w0:l, %w1:l, %w2:l, %w3:l <- load4K(%src)
    %b0:l = bswap %w0
    %b1:l = bswap %w1
    %b2:l = bswap %w2
    %b3:l = bswap %w3
    use store4K(%dst, %b3, %b2, %b1, %b0)
    ret
  }

/-- `p256_memzero(buf, len)`: byte-loop zeroizer wiping `buf[0..len)` (`len` is public). -/
@[expose] public def p256MemzeroBody : Func [i64, i64] [] :=
  tqbe(%buf:l, %len:l) -> () {
    %empty:b = ceql %len, 0
    jnz %empty, { ret }, {
      loop @lp(%i:l = 0) -> @done() {
        %p:l = add %buf, %i
        store (0:i8), %p
        %i1:l = add %i, 1
        %more:b = cultl %i1, %len
        jnz %more, continue @lp(%i1), break @done()
      }
      ret
    }
  }

/-- `p256_scalarmult_checked(out64, pscalar_le, ppt_le64, ws704) -> rc`: constant-time 256-bit
double-and-add scalar multiplication returning `1#64` iff output `Z ≠ 0` and `0#64` iff output is
the point at infinity, branchlessly masking `out64` to `(0, 0)` when `Z = 0`. -/
@[expose] public def p256ScalarmultCheckedBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %pscalar:l, %ppt:l, %ws:l) -> l {
    %k0:l, %k1:l, %k2:l, %k3:l <- load4K(%pscalar)
    %pP:l   = add %ws, 384
    %pAcc:l = add %ws, 480
    %pTmp:l = add %ws, 576
    %pCst:l = add %ws, 672
    -- Convert affine input (x, y) to Montgomery Jacobian P = (x*R, y*R, if x=y=0 then 0 else R)
    use storeConst4K(%pCst, ⟨r2Mod_0⟩, ⟨r2Mod_1⟩, ⟨r2Mod_2⟩, ⟨r2Mod_3⟩)
    call $p256_mul(%pP, %ppt, %pCst)
    %pPy:l  = add %pP, 32
    %pptY:l = add %ppt, 32
    call $p256_mul(%pPy, %pptY, %pCst)
    %isInf:l <- isZero8K(%ppt)
    use storeConst4K(%pCst, ⟨rMod_0⟩, ⟨rMod_1⟩, ⟨rMod_2⟩, ⟨rMod_3⟩)
    use storeConst4K(%ws, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %pPz:l  = add %pP, 64
    call $p256_selectznz(%pPz, %isInf, %pCst, %ws)
    -- Initialize acc = (0, 0, 0)
    use storeConst4K(%pAcc, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %pAccY:l = add %pAcc, 32
    use storeConst4K(%pAccY, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %pAccZ:l = add %pAcc, 64
    use storeConst4K(%pAccZ, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    -- Constant-time 256-iteration MSB-first double-and-add loop
    loop @lp(%rem:l = 256) -> @done() {
      %t:l = sub %rem, 1
      %bit:l <- extractBit4K(%k0, %k1, %k2, %k3, %t)
      call $p256_point_double(%pAcc, %pAcc, %ws)
      call $p256_point_add(%pTmp, %pAcc, %pP, %ws)
      use pointSelectK(%pAcc, %bit, %pAcc, %pTmp)
      %more:b = cnel %t, 0
      jnz %more, continue @lp(%t), break @done()
    }
    -- Branchless output-infinity check (Z != 0) BEFORE affine conversion
    %zZero:l <- isZero4K(%pAccZ)
    %zNz:b = ceql %zZero, 0
    %nonInf:l = select %zNz, 1, 0
    -- Affine conversion into tmpOut at ws[0..64) and branchless zero masking into out64
    call $p256_fe_inv(%pTmp, %pAccZ, %ws)
    %pTmpY:l = add %pTmp, 32
    %pTmpZ:l = add %pTmp, 64
    call $p256_sqr(%pTmpY, %pTmp)
    call $p256_mul(%pTmpZ, %pTmpY, %pTmp)
    call $p256_mul(%pTmpY, %pAcc, %pTmpY)
    call $p256_mul(%pTmpZ, %pAccY, %pTmpZ)
    use storeConst4K(%pCst, ⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    call $p256_mul(%ws, %pTmpY, %pCst)
    %tmpOutY:l = add %ws, 32
    call $p256_mul(%tmpOutY, %pTmpZ, %pCst)
    %pZero:l = add %ws, 64
    use storeConst4K(%pZero, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    call $p256_selectznz(%out, %nonInf, %pZero, %ws)
    %outY:l = add %out, 32
    call $p256_selectznz(%outY, %nonInf, %pZero, %tmpOutY)
    ret %nonInf
  }

/-- `p256_scalarmult_bytes_checked(pscalar, slen, ppt, plen, pout, olen) -> rc`: hardened 6-arg
LE byte-buffer wrapper checking `olen = 768`, `slen = 32`, `plen = 64`, `x, y < p256`,
`p256_point_on_curve(ppt, pws) = 1`, branchless `1 ≤ d < n256`, branchless output `Z ≠ 0`,
branchless output masking on failure, and unconditional workspace wiping (`pws[0..704)`). -/
@[expose] public def p256ScalarmultBytesCheckedBody :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pscalar:l, %slen:l, %ppt:l, %plen:l, %pout:l, %olen:l) -> l {
    %oko:b = ceql %olen, 768
    jnz %oko, {
      %oks:b = ceql %slen, 32
      %okp:b = ceql %plen, 64
      %oksp:b = and %oks, %okp
      jnz %oksp, {
        %x0:l, %x1:l, %x2:l, %x3:l <- load4K(%ppt)
        %ltx:b <- ltP256EccK(%x0, %x1, %x2, %x3)
        %pptY:l = add %ppt, 32
        %y0:l, %y1:l, %y2:l, %y3:l <- load4K(%pptY)
        %lty:b <- ltP256EccK(%y0, %y1, %y2, %y3)
        %inRange:b = and %ltx, %lty
        jnz %inRange, {
          %pws:l = add %pout, 64
          %onC:l = call $p256_point_on_curve(%ppt, %pws)
          %onCB:b = ceql %onC, 1
          jnz %onCB, {
            %dOk:l = call $p256_scalar_valid(%pscalar)
            %nonInf:l = call $p256_scalarmult_checked(%pout, %pscalar, %ppt, %pws)
            %ok:l = and %dOk, %nonInf
            use storeConst4K(%pws, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
            call $p256_selectznz(%pout, %ok, %pws, %pout)
            %poutY:l = add %pout, 32
            call $p256_selectznz(%poutY, %ok, %pws, %poutY)
            call $p256_memzero(%pws, (704:l))
            ret %ok
          }, {
            call $p256_memzero(%pout, (768:l))
            ret 0
          }
        }, {
          call $p256_memzero(%pout, (64:l))
          ret 0
        }
      }, {
        call $p256_memzero(%pout, (64:l))
        ret 0
      }
    }, { ret 0 }
  }

/-- `p256_ecdh_sec1_ws(pout_x_be32, pscalar_be32, ppeer_sec1_65, ws896) -> rc`:
SEC1 uncompressed ECDH worker using an 896-byte caller/stack workspace (`[0..704)` sub-ws,
`[704..768)` `pt_le64`, `[768..800)` `d_le32`, `[800..864)` `res_le64`, `[864..896)` `zero32`).
Validates public peer (`tag = 0x04`, `x, y < p256`, on-curve), runs constant-time scalar
validation + checked scalar multiplication with 0 branches on secret `pscalar_be32`, and writes
branchlessly masked `BE32(ox)` (or 32 zero bytes on failure) to `pout_x_be32`. -/
@[expose] public def p256EcdhSec1WsBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%pout:l, %pscalar:l, %ppeer:l, %ws:l) -> l {
    %tag:i8 = load %ppeer
    %is04:b = eq %tag, 4
    jnz %is04, {
      %pPeerX:l = add %ppeer, 1
      %pPeerY:l = add %ppeer, 33
      %pPt:l    = add %ws, 704
      %pPtY:l   = add %ws, 736
      call $p256_be32_swap(%pPt, %pPeerX)
      call $p256_be32_swap(%pPtY, %pPeerY)
      %x0:l, %x1:l, %x2:l, %x3:l <- load4K(%pPt)
      %ltx:b <- ltP256EccK(%x0, %x1, %x2, %x3)
      %y0:l, %y1:l, %y2:l, %y3:l <- load4K(%pPtY)
      %lty:b <- ltP256EccK(%y0, %y1, %y2, %y3)
      %inRange:b = and %ltx, %lty
      jnz %inRange, {
        %onC:l = call $p256_point_on_curve(%pPt, %ws)
        %onCB:b = ceql %onC, 1
        jnz %onCB, {
          %pD:l    = add %ws, 768
          %pRes:l  = add %ws, 800
          %pXbe:l  = add %ws, 832
          %pZero:l = add %ws, 864
          call $p256_be32_swap(%pD, %pscalar)
          %dOk:l = call $p256_scalar_valid(%pD)
          %nonInf:l = call $p256_scalarmult_checked(%pRes, %pD, %pPt, %ws)
          %ok:l = and %dOk, %nonInf
          call $p256_be32_swap(%pXbe, %pRes)
          use storeConst4K(%pZero, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
          call $p256_selectznz(%pout, %ok, %pZero, %pXbe)
          ret %ok
        }, {
          call $p256_memzero(%pout, (32:l))
          ret 0
        }
      }, {
        call $p256_memzero(%pout, (32:l))
        ret 0
      }
    }, {
      call $p256_memzero(%pout, (32:l))
      ret 0
    }
  }

/-- Stack-allocated 896-byte RAII frame calling `p256_ecdh_sec1_ws` and unconditionally wiping
all 896 bytes via `p256_memzero` before releasing the frame. -/
@[expose] public def ecdhStackAlloc896K {V : Ty → Type} {L : List Ty → Type}
    (pout pscalar ppeer : V i64) : Expr V L [i64] :=
  Expr.stackalloc 896 16 (ts := [i64])
    (fun pws done =>
      .call "p256_ecdh_sec1_ws" (as := [i64, i64, i64, i64]) (bs := [i64])
        (.var pout, .var pscalar, .var ppeer, .var pws, ())
        fun (rc, ()) =>
          .call "p256_memzero" (as := [i64, i64]) (bs := [])
            (.var pws, .imm 896#64, ())
            fun _ =>
              .jump done (.var rc, ()))
    (fun (rc, ()) => .ret (.var rc, ()))

/-- `p256_ecdh_sec1(pscalar, slen, ppeer, plen, pout, olen) -> rc`: exported BoringSSL /
TLS 1.3 ECDHE entry (`slen = 32`, `plen = 65`, `olen = 32` — zero caller workspace!) allocating
its 896-byte scratch via `Expr.stackalloc 896 16` and wiping it before returning. -/
@[expose] public def p256EcdhSec1Body : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ _ (pscalar, slen, ppeer, plen, pout, olen, ()) =>
    tqbe {
      %oko:b = ceql %olen, 32
      jnz %oko, {
        %oks:b = ceql %slen, 32
        %okp:b = ceql %plen, 65
        %oksp:b = and %oks, %okp
        jnz %oksp, {
          ⟨ecdhStackAlloc896K pout pscalar ppeer⟩
        }, {
          call $p256_memzero(%pout, (32:l))
          ret 0
        }
      }, { ret 0 }
    }

/-- `p256_keygen_sec1_ws(pout_sec1_65, pscalar_be32, ws896) -> rc`: branchless (`0` branches
outside the fixed 256-iteration scalar loop) SEC1 uncompressed P-256 keygen worker using an
896-byte workspace (`[0..704)` sub-ws, `[704..768)` generator `G`, `[768..800)` `d_le32`,
`[800..864)` `res_le64`, `[864..896)` `zero32`). Writes `0x04 || BE32(ox) || BE32(oy)` when
valid, or 65 zero bytes when invalid. -/
@[expose] public def p256KeygenSec1WsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%pout:l, %pscalar:l, %ws:l) -> l {
    %pPt:l   = add %ws, 704
    %pPtY:l  = add %ws, 736
    %pD:l    = add %ws, 768
    %pResX:l = add %ws, 800
    %pResY:l = add %ws, 832
    %pZero:l = add %ws, 864
    use storeConst4K(%pPt, ⟨gx_0⟩, ⟨gx_1⟩, ⟨gx_2⟩, ⟨gx_3⟩)
    use storeConst4K(%pPtY, ⟨gy_0⟩, ⟨gy_1⟩, ⟨gy_2⟩, ⟨gy_3⟩)
    call $p256_be32_swap(%pD, %pscalar)
    %dOk:l = call $p256_scalar_valid(%pD)
    %nonInf:l = call $p256_scalarmult_checked(%pResX, %pD, %pPt, %ws)
    %ok:l = and %dOk, %nonInf
    call $p256_be32_swap(%ws, %pResX)
    %pYbe:l = add %ws, 32
    call $p256_be32_swap(%pYbe, %pResY)
    use storeConst4K(%pZero, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %okB:b = ceql %ok, 1
    %tag:i8 = select %okB, 4, 0
    store %tag, %pout
    %pOutX:l = add %pout, 1
    %pOutY:l = add %pout, 33
    call $p256_selectznz(%pOutX, %ok, %pZero, %ws)
    call $p256_selectznz(%pOutY, %ok, %pZero, %pYbe)
    ret %ok
  }

/-- Stack-allocated 896-byte RAII frame calling `p256_keygen_sec1_ws` and unconditionally wiping
all 896 bytes via `p256_memzero` before releasing the frame. -/
@[expose] public def keygenStackAlloc896K {V : Ty → Type} {L : List Ty → Type}
    (pout pscalar : V i64) : Expr V L [i64] :=
  Expr.stackalloc 896 16 (ts := [i64])
    (fun pws done =>
      .call "p256_keygen_sec1_ws" (as := [i64, i64, i64]) (bs := [i64])
        (.var pout, .var pscalar, .var pws, ())
        fun (rc, ()) =>
          .call "p256_memzero" (as := [i64, i64]) (bs := [])
            (.var pws, .imm 896#64, ())
            fun _ =>
              .jump done (.var rc, ()))
    (fun (rc, ()) => .ret (.var rc, ()))

/-- `p256_keygen_sec1(pscalar_be32, slen, pout_sec1_65, olen) -> rc`: exported BoringSSL /
TLS 1.3 P-256 keygen entry (`slen = 32`, `olen = 65` — zero caller workspace!) allocating its
896-byte scratch via `Expr.stackalloc 896 16` and wiping it before returning. -/
@[expose] public def p256KeygenSec1Body : Func [i64, i64, i64, i64] [i64] :=
  fun _ _ (pscalar, slen, pout, olen, ()) =>
    tqbe {
      %oko:b = ceql %olen, 65
      jnz %oko, {
        %oks:b = ceql %slen, 32
        jnz %oks, {
          ⟨keygenStackAlloc896K pout pscalar⟩
        }, {
          call $p256_memzero(%pout, (65:l))
          ret 0
        }
      }, { ret 0 }
    }

/-! ## 7. Named `Fn`s, 23-Function Acyclic `p256BsslMod`, `.Wf`, & DOIT Safety -/

@[expose] public def p256PointOnCurveFn : Fn :=
  ⟨"p256_point_on_curve", [i64, i64], [i64], p256PointOnCurveBody⟩

@[expose] public def p256ScalarValidFn : Fn :=
  ⟨"p256_scalar_valid", [i64], [i64], p256ScalarValidBody⟩

@[expose] public def p256Be32SwapFn : Fn :=
  ⟨"p256_be32_swap", [i64, i64], [], p256Be32SwapBody⟩

@[expose] public def p256MemzeroFn : Fn :=
  ⟨"p256_memzero", [i64, i64], [], p256MemzeroBody⟩

@[expose] public def p256ScalarmultCheckedFn : Fn :=
  ⟨"p256_scalarmult_checked", [i64, i64, i64, i64], [i64], p256ScalarmultCheckedBody⟩

@[expose] public def p256ScalarmultBytesCheckedFn : Fn :=
  ⟨"p256_scalarmult_bytes_checked", [i64, i64, i64, i64, i64, i64], [i64],
    p256ScalarmultBytesCheckedBody⟩

@[expose] public def p256EcdhSec1WsFn : Fn :=
  ⟨"p256_ecdh_sec1_ws", [i64, i64, i64, i64], [i64], p256EcdhSec1WsBody⟩

@[expose] public def p256EcdhSec1Fn : Fn :=
  ⟨"p256_ecdh_sec1", [i64, i64, i64, i64, i64, i64], [i64], p256EcdhSec1Body⟩

@[expose] public def p256KeygenSec1WsFn : Fn :=
  ⟨"p256_keygen_sec1_ws", [i64, i64, i64], [i64], p256KeygenSec1WsBody⟩

@[expose] public def p256KeygenSec1Fn : Fn :=
  ⟨"p256_keygen_sec1", [i64, i64, i64, i64], [i64], p256KeygenSec1Body⟩

/-- All 23 functions in topological call order extending `p256EccMod.fns`. -/
@[expose] public def p256BsslFns : List Fn :=
  p256EccMod.fns ++
    [p256PointOnCurveFn, p256ScalarValidFn, p256Be32SwapFn, p256MemzeroFn,
     p256ScalarmultCheckedFn, p256ScalarmultBytesCheckedFn,
     p256EcdhSec1WsFn, p256EcdhSec1Fn, p256KeygenSec1WsFn, p256KeygenSec1Fn]

/-- Complete 23-function BoringSSL-fidelity acyclic NIST P-256 ECC module. -/
@[expose] public def p256BsslMod : Module :=
  ⟨p256BsslFns, [], [], []⟩

public theorem p256PointOnCurveFn_wf : p256PointOnCurveFn.Wf := by t_wf_reify
public theorem p256ScalarValidFn_wf : p256ScalarValidFn.Wf := by t_wf_reify
public theorem p256Be32SwapFn_wf : p256Be32SwapFn.Wf := by t_wf_reify
public theorem p256MemzeroFn_wf : p256MemzeroFn.Wf := by t_wf_reify
public theorem p256ScalarmultCheckedFn_wf : p256ScalarmultCheckedFn.Wf := by t_wf_reify
public theorem p256ScalarmultBytesCheckedFn_wf : p256ScalarmultBytesCheckedFn.Wf := by t_wf_reify
public theorem p256EcdhSec1WsFn_wf : p256EcdhSec1WsFn.Wf := by t_wf_reify
public theorem p256EcdhSec1Fn_wf : p256EcdhSec1Fn.Wf := by t_wf_reify
public theorem p256KeygenSec1WsFn_wf : p256KeygenSec1WsFn.Wf := by t_wf_reify
public theorem p256KeygenSec1Fn_wf : p256KeygenSec1Fn.Wf := by t_wf_reify

public theorem p256BsslMod_checkAcyclic : p256BsslMod.checkAcyclic = true := by t_kernel_rfl

public theorem p256BsslMod_doitSafe : p256BsslMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
