module

public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.Program
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbNative
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL-Fidelity NIST P-384 ECC Spec & Hardened PHOAS IR (`P384Ecc.BoringSslProgram`)

Upstream-faithful BoringSSL (`crypto/fipsmodule/ec/oct.cc.inc`, `ec_GFp_simple_is_on_curve`,
`EC_KEY_check_key`, `ECDH_compute_key`) pure mathematical specification, kernel-verified RFC 5903
§8.2 Group 20 positive & negative KATs, and 100% DOIT-safe PHOAS / `tqbe` IR extending `p384EccMod`:
1. Exact 6-limb constants for `b384Mont`, `n384`, `Gx`, `Gy`, scalar/curve validity predicates
   (`p384ScalarValid`, `p384OnCurveB`), Montgomery-domain curve check equivalence
   (`p384OnCurveMont_eq`), and 48-byte big-endian (`bigEndian48`, `encodeBE48`, 6×`bswap64`) +
   SEC1 uncompressed (`0x04 || BE48(x) || BE48(y)`, `97` B) codecs.
2. Hardened pure specifications (`p384ScalarMulChecked`, `p384EcdhSec1Spec`, `p384KeygenSec1Spec`,
   `p384ScalarMulBytesChecked`) rejecting `d = 0`, `d ≥ n384`, off-curve points, `(0, 0)`,
   out-of-range coordinates `≥ p384`, invalid SEC1 prefixes, and infinity outputs (`Z = 0`).
3. Ten new DOIT-safe IR functions (`p384_point_on_curve`, `p384_scalar_valid`, `p384_be48_swap`,
   `p384_memzero`, `p384_scalarmult_checked`, `p384_scalarmult_bytes_checked`,
   `p384_ecdh_sec1_ws`, `p384_ecdh_sec1`, `p384_keygen_sec1_ws`, `p384_keygen_sec1`) with
   `Expr.stackalloc 1344 16` + unconditional stack zeroization on the SEC1 entrypoints, extending
   `p384EccMod` into the 23-function acyclic, DOIT-safe `p384BsslMod`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P384Ecc

open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.WideMath
open LeanQbe.T.Examples.FiatCrypto.P384Curve448

/-! ## 1. Montgomery Curve Constant, Order, & Generator Limbs -/

/-- Montgomery representation of Weierstrass coefficient `b384`: `(b384 * R384) mod p384`. -/
@[expose] public def b384Mont : Nat := toMont b384

/-- 64-bit little-endian limbs of `b384Mont = toMont b384`. -/
@[expose] public def b384Mont_0 : BitVec 64 := 0x081188719d412dcc#64
@[expose] public def b384Mont_1 : BitVec 64 := 0xf729add87a4c32ec#64
@[expose] public def b384Mont_2 : BitVec 64 := 0x77f2209b1920022e#64
@[expose] public def b384Mont_3 : BitVec 64 := 0xe3374bee94938ae2#64
@[expose] public def b384Mont_4 : BitVec 64 := 0xb62b21f41f022094#64
@[expose] public def b384Mont_5 : BitVec 64 := 0xcd08114b604fbff9#64

/-- 64-bit little-endian limbs of subgroup order `n384`. -/
@[expose] public def n384_0 : BitVec 64 := 0xecec196accc52973#64
@[expose] public def n384_1 : BitVec 64 := 0x581a0db248b0a77a#64
@[expose] public def n384_2 : BitVec 64 := 0xc7634d81f4372ddf#64
@[expose] public def n384_3 : BitVec 64 := 0xffffffffffffffff#64
@[expose] public def n384_4 : BitVec 64 := 0xffffffffffffffff#64
@[expose] public def n384_5 : BitVec 64 := 0xffffffffffffffff#64

/-- 64-bit little-endian limbs of generator x-coordinate `Gx`. -/
@[expose] public def gx_0 : BitVec 64 := 0x3a545e3872760ab7#64
@[expose] public def gx_1 : BitVec 64 := 0x5502f25dbf55296c#64
@[expose] public def gx_2 : BitVec 64 := 0x59f741e082542a38#64
@[expose] public def gx_3 : BitVec 64 := 0x6e1d3b628ba79b98#64
@[expose] public def gx_4 : BitVec 64 := 0x8eb1c71ef320ad74#64
@[expose] public def gx_5 : BitVec 64 := 0xaa87ca22be8b0537#64

/-- 64-bit little-endian limbs of generator y-coordinate `Gy`. -/
@[expose] public def gy_0 : BitVec 64 := 0x7a431d7c90ea0e5f#64
@[expose] public def gy_1 : BitVec 64 := 0x0a60b1ce1d7e819d#64
@[expose] public def gy_2 : BitVec 64 := 0xe9da3113b5f0b8c0#64
@[expose] public def gy_3 : BitVec 64 := 0xf8f41dbd289a147c#64
@[expose] public def gy_4 : BitVec 64 := 0x5d9e98bf9292dc29#64
@[expose] public def gy_5 : BitVec 64 := 0x3617de4a96262c6f#64

public theorem b384Mont_limbs_val :
    limbsVal [b384Mont_0, b384Mont_1, b384Mont_2, b384Mont_3, b384Mont_4, b384Mont_5] =
      b384Mont := by decide

public theorem b384Mont_lt : b384Mont < p384 := by decide

public theorem b384_lt : b384 < p384 := by decide

public theorem n384_limbs_val :
    limbsVal [n384_0, n384_1, n384_2, n384_3, n384_4, n384_5] = n384 := by decide

public theorem n384_lt_pow384 : n384 < 2 ^ 384 := by decide

public theorem gx_limbs_val :
    limbsVal [gx_0, gx_1, gx_2, gx_3, gx_4, gx_5] = Gx := by decide

public theorem gy_limbs_val :
    limbsVal [gy_0, gy_1, gy_2, gy_3, gy_4, gy_5] = Gy := by decide

public theorem gx_lt : Gx < p384 := by decide

public theorem gy_lt : Gy < p384 := by decide

/-! ## 2. Security Predicates & Montgomery Curve Check Equivalence -/

/-- Valid NIST P-384 private scalar predicate: `1 ≤ d < n384` (BoringSSL `EC_KEY_check_key`). -/
@[expose] public def p384ScalarValid (d : Nat) : Bool :=
  decide (1 ≤ d ∧ d < n384)

/-- Decidable affine NIST P-384 curve-membership predicate (`x < p384`, `y < p384`, and
`y^2 ≡ x^3 - 3x + b384 (mod p384)`), matching BoringSSL `ec_GFp_simple_is_on_curve`. -/
@[expose] public def p384OnCurveB (x y : Nat) : Bool :=
  decide (x < p384 ∧ y < p384 ∧
    fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384)

public theorem p384OnCurveB_iff_onCurve (x y : Nat) :
    p384OnCurveB x y = true ↔ AffPt.onCurve (.pt x y) := by
  simp [p384OnCurveB, AffPt.onCurve]

public theorem p384OnCurveB_zero_zero : p384OnCurveB 0 0 = false := by decide

public theorem p384OnCurveB_G : p384OnCurveB Gx Gy = true := by decide

private theorem fromMont_eq_iff {a b : Nat} (ha : a < p384) (hb : b < p384) :
    fromMont a = fromMont b ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg toMont h
    rwa [toMont_fromMont, toMont_fromMont, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  · intro h
    rw [h]

public theorem fpSub_eq_zero_iff {a b : Nat} (ha : a < p384) (hb : b < p384) :
    fpSub a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hi : ((fpSub a b : Nat) : Int) % (p384 : Int) = ((a : Int) - (b : Int)) % (p384 : Int) :=
      fpSub_int_cast a b
    rw [h] at hi
    have h0 : ((a : Int) - (b : Int)) % (p384 : Int) = 0 := by simpa using hi.symm
    have h1 : (a : Int) % (p384 : Int) = (b : Int) % (p384 : Int) := by
      have ha' : (a : Int) = ((a : Int) - (b : Int)) + (b : Int) := by omega
      rw [ha', Int.add_emod, h0, Int.zero_add, Int.emod_emod]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
    exact Int.ofNat.inj h1
  · intro h
    subst h
    have hi : ((fpSub a a : Nat) : Int) % (p384 : Int) = 0 := by
      rw [fpSub_int_cast]; simp
    have hlt := fpSub_lt a a
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hi
    exact Int.ofNat.inj hi

/-- Montgomery-domain Weierstrass check `yR^2 = (xR^2 - 3R)*xR + bR` is equivalent to the
standard-domain curve equation `y^2 = x^3 + a*x + b (mod p384)` for canonical `x, y < p384`. -/
public theorem p384OnCurveMont_eq (x y : Nat) (hx : x < p384) (hy : y < p384) :
    montSqr (toMont y) =
      fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p384RMod p384RMod) p384RMod))
        (toMont x)) b384Mont ↔
    fpSqr y = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384 := by
  rw [← fromMont_eq_iff (montSqr_lt _) (fpAdd_lt _ _)]
  have hL : fromMont (montSqr (toMont y)) = fpSqr y := by
    rw [fromMont_montSqr, fromMont_toMont, Nat.mod_eq_of_lt hy]
  have hB : fromMont b384Mont = b384 := by
    unfold b384Mont
    rw [fromMont_toMont, Nat.mod_eq_of_lt b384_lt]
  have h3 : fpAdd (fpAdd 1 1) 1 = 3 := by decide
  have hR : fromMont
      (fpAdd (montMul (fpSub (montSqr (toMont x)) (fpAdd (fpAdd p384RMod p384RMod) p384RMod))
        (toMont x)) b384Mont) =
      fpAdd (fpMul (fpSub (fpSqr x) 3) x) b384 := by
    rw [fromMont_fpAdd, fromMont_montMul, fromMont_fpSub, fromMont_montSqr,
      fromMont_fpAdd, fromMont_fpAdd, fromMont_RMod, fromMont_toMont, Nat.mod_eq_of_lt hx,
      hB, h3]
  rw [hL, hR]
  have hRhsEq : fpAdd (fpMul (fpSub (fpSqr x) 3) x) b384 =
      fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384 := by
    have hlt1 := fpAdd_lt (fpMul (fpSub (fpSqr x) 3) x) b384
    have hlt2 := fpAdd_lt (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384
    have hmod_mul : ∀ u v : Int, (u % (p384 : Int) * v) % (p384 : Int) = (u * v) % (p384 : Int) :=
      fun u v => by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hmod_add_l : ∀ u v : Int,
        (u % (p384 : Int) + v) % (p384 : Int) = (u + v) % (p384 : Int) :=
      fun u v => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have ha3 : (a384 : Int) % (p384 : Int) = (-3 : Int) % (p384 : Int) := by decide
    have h1 : ((fpAdd (fpMul (fpSub (fpSqr x) 3) x) b384 : Nat) : Int) % (p384 : Int) =
        (((x : Int) * x - 3) * x + b384) % (p384 : Int) := by
      rw [fpAdd_int_cast, ← hmod_add_l, fpMul_int_cast, ← hmod_mul, fpSub_int_cast]
      have hsq : ((fpSqr x : Nat) : Int) % (p384 : Int) = ((x : Int) * x) % (p384 : Int) :=
        fpSqr_int_cast x
      have hsub : (((fpSqr x : Nat) : Int) - ((3 : Nat) : Int)) % (p384 : Int) =
          ((x : Int) * x - 3) % (p384 : Int) := by
        rw [Int.sub_emod, hsq, ← Int.sub_emod]; rfl
      rw [hsub, hmod_mul, hmod_add_l]
    have h2 : ((fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384 : Nat) : Int) % (p384 : Int) =
        (((x : Int) * x * x + (-3 : Int) * x) + b384) % (p384 : Int) := by
      rw [fpAdd_int_cast, ← hmod_add_l, fpAdd_int_cast]
      have hmx : ((fpMul (fpSqr x) x : Nat) : Int) % (p384 : Int) =
          ((x : Int) * x * x) % (p384 : Int) := by
        rw [fpMul_int_cast, ← hmod_mul, fpSqr_int_cast, hmod_mul]
      have hma : ((fpMul a384 x : Nat) : Int) % (p384 : Int) =
          ((-3 : Int) * x) % (p384 : Int) := by
        rw [fpMul_int_cast, ← hmod_mul, ha3, hmod_mul]
      have hsum :
          (((fpMul (fpSqr x) x : Nat) : Int) + ((fpMul a384 x : Nat) : Int)) % (p384 : Int) =
          ((x : Int) * x * x + (-3 : Int) * x) % (p384 : Int) := by
        rw [Int.add_emod, hmx, hma, ← Int.add_emod]
      rw [hsum, hmod_add_l]
    have hpoly : ((x : Int) * x - 3) * x + b384 = ((x : Int) * x * x + (-3 : Int) * x) + b384 := by
      grind
    have heqInt : ((fpAdd (fpMul (fpSub (fpSqr x) 3) x) b384 : Nat) : Int) % (p384 : Int) =
        ((fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a384 x)) b384 : Nat) : Int) % (p384 : Int) := by
      rw [h1, h2, hpoly]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at heqInt
    exact Int.ofNat.inj heqInt
  rw [hRhsEq]

/-! ## 3. Big-Endian 48-Byte Codec & 6×`bswap64` Word-Reversal Lemmas -/

/-- Big-endian natural number value of a byte list (`littleEndian bs.reverse`). -/
@[expose] public def bigEndian48 (bs : List UInt8) : Nat :=
  littleEndian bs.reverse

/-- Big-endian 48-byte encoding of `n mod 2^384`. -/
@[expose] public def encodeBE48 (n : Nat) : List UInt8 :=
  (decodeBytesAux n 48).reverse

public theorem encodeBE48_length (n : Nat) : (encodeBE48 n).length = 48 := by
  simp [encodeBE48, decodeBytesAux_length]

public theorem bigEndian48_lt (bs : List UInt8) : bigEndian48 bs < 2 ^ (8 * bs.length) := by
  simpa [bigEndian48, List.length_reverse] using littleEndian_lt bs.reverse

public theorem bigEndian48_encodeBE48 (n : Nat) : bigEndian48 (encodeBE48 n) = n % 2 ^ 384 := by
  unfold bigEndian48 encodeBE48
  rw [List.reverse_reverse]
  have hlen : (decodeBytesAux n 48).length = 48 := decodeBytesAux_length n 48
  have hle := (decodeBytesAux_eq_iff n (decodeBytesAux n 48)).mp (by rw [hlen])
  simpa [hlen] using hle.symm

public theorem encodeBE48_bigEndian48 {bs : List UInt8} (h : bs.length = 48) :
    encodeBE48 (bigEndian48 bs) = bs := by
  unfold encodeBE48 bigEndian48
  have hlen : bs.reverse.length = 48 := by simp [h]
  have hdec : decodeBytesAux (littleEndian bs.reverse) 48 = bs.reverse := by
    have := (decodeBytesAux_eq_iff (littleEndian bs.reverse) bs.reverse).mpr
      (Nat.mod_eq_of_lt (littleEndian_lt bs.reverse))
    rwa [hlen] at this
  rw [hdec, List.reverse_reverse]

public theorem encodeBE48_zero : encodeBE48 0 = List.replicate 48 0 := by decide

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

/-- 6-word specialization matching `p384_be48_swap`: storing `[bswap w5, ..., bswap w0]`
produces the exact byte-reversal of `bytes64 [w0, w1, w2, w3, w4, w5]`. -/
public theorem bytes64_bswap6_eq_reverse (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    bytes64 [bswapBits w5, bswapBits w4, bswapBits w3, bswapBits w2, bswapBits w1, bswapBits w0] =
      (bytes64 [w0, w1, w2, w3, w4, w5]).reverse := by
  simpa using bytes64_map_bswap_reverse [w0, w1, w2, w3, w4, w5]

/-- Arithmetic specialization matching `p384_be48_swap`: the little-endian limb value of the
6×`bswap64`-reversed words equals `bigEndian48` of the original 48 bytes. -/
public theorem limbsVal_bswap6_eq_bigEndian48 (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    limbsVal [bswapBits w5, bswapBits w4, bswapBits w3, bswapBits w2, bswapBits w1, bswapBits w0] =
      bigEndian48 (bytes64 [w0, w1, w2, w3, w4, w5]) := by
  rw [← littleEndian_bytes64, bytes64_bswap6_eq_reverse]; rfl

/-! ## 4. SEC1 Uncompressed Point Codec (`97` B) & Hardened BoringSSL Specifications -/

/-- Lift an affine point to standard-domain Jacobian coordinates (`(0, 0) ↦ inf`). -/
@[expose] public def JacPt.ofAff : AffPt → JacPt
  | .inf => JacPt.inf
  | .pt x y => ⟨x % p384, y % p384, if x % p384 = 0 ∧ y % p384 = 0 then 0 else 1⟩

/-- Standard-domain 384-bit constant-time Jacobian scalar multiplication `d * P`. -/
@[expose] public def jacScalarMul (d : Nat) (P : JacPt) : JacPt :=
  jacScalarMulLoop d P 384 JacPt.inf

public theorem jacToAffPair_jacScalarMul_eq (d x y : Nat) :
    jacToAffPair (jacScalarMul d (JacPt.ofAff (.pt x y))) = p384ScalarMul d x y := rfl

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

/-- Decode a 97-byte SEC1 uncompressed NIST P-384 point (`0x04 || BE48(x) || BE48(y)`),
verifying exact length, tag `0x04`, canonical coordinates `< p384`, and curve membership. -/
@[expose] public def sec1DecodeUncompressed (bs : List UInt8) : Option (Nat × Nat) :=
  if bs.length == 97 && bs[0]? == some 0x04 then
    let x := bigEndian48 ((bs.drop 1).take 48)
    let y := bigEndian48 (bs.drop 49)
    if p384OnCurveB x y then some (x, y) else none
  else none

/-- Encode affine `(x, y)` as a 97-byte SEC1 uncompressed point `0x04 || BE48(x) || BE48(y)`. -/
@[expose] public def sec1EncodeUncompressed (x y : Nat) : List UInt8 :=
  0x04 :: encodeBE48 x ++ encodeBE48 y

public theorem sec1EncodeUncompressed_length (x y : Nat) :
    (sec1EncodeUncompressed x y).length = 97 := by
  simp [sec1EncodeUncompressed, encodeBE48_length]

public theorem sec1DecodeUncompressed_encode {x y : Nat} (h : p384OnCurveB x y = true) :
    sec1DecodeUncompressed (sec1EncodeUncompressed x y) = some (x, y) := by
  have hxy : x < p384 ∧ y < p384 := by
    have := (p384OnCurveB_iff_onCurve x y).mp h
    exact ⟨this.1, this.2.1⟩
  have hlt384 : p384 < 2 ^ 384 := by decide
  have hxMod : x % 2 ^ 384 = x := Nat.mod_eq_of_lt (Nat.lt_trans hxy.1 hlt384)
  have hyMod : y % 2 ^ 384 = y := Nat.mod_eq_of_lt (Nat.lt_trans hxy.2 hlt384)
  unfold sec1DecodeUncompressed sec1EncodeUncompressed
  have hlen : (0x04 :: encodeBE48 x ++ encodeBE48 y).length = 97 := by
    simp [encodeBE48_length]
  have hhead : (0x04 :: encodeBE48 x ++ encodeBE48 y)[0]? = some 0x04 := by
    rw [List.cons_append]; rfl
  have hdrop1 : ((0x04 :: encodeBE48 x ++ encodeBE48 y).drop 1).take 48 = encodeBE48 x := by
    simp [encodeBE48_length]
  have hdrop49 : (0x04 :: encodeBE48 x ++ encodeBE48 y).drop 49 = encodeBE48 y := by
    simp [encodeBE48_length]
  simp only [hlen, hhead, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    hdrop1, hdrop49, bigEndian48_encodeBE48, hxMod, hyMod, h]

/-- Checked scalar multiplication enforcing BoringSSL's 3 security invariants:
`1 ≤ d < n384`, `(x, y)` on P-384 (`x, y < p384`, rejecting `(0, 0)`), and output `Z ≠ 0`. -/
@[expose] public def p384ScalarMulChecked (d x y : Nat) : Option (Nat × Nat) :=
  if p384ScalarValid d && p384OnCurveB x y then
    let Q := jacScalarMul d (JacPt.ofAff (.pt x y))
    if Q.Z != 0 then some (jacToAffPair Q) else none
  else none

public theorem p384ScalarMulChecked_eq_some_iff (d x y ox oy : Nat) :
    p384ScalarMulChecked d x y = some (ox, oy) ↔
      p384ScalarValid d = true ∧ p384OnCurveB x y = true ∧
      (jacScalarMul d (JacPt.ofAff (.pt x y))).Z ≠ 0 ∧
      p384ScalarMul d x y = (ox, oy) := by
  unfold p384ScalarMulChecked
  dsimp only
  by_cases hvalid : p384ScalarValid d = true ∧ p384OnCurveB x y = true
  · simp only [hvalid.1, hvalid.2, Bool.and_self, ↓reduceIte]
    by_cases hz : (jacScalarMul d (JacPt.ofAff (.pt x y))).Z = 0
    · simp [hz]
    · have hne : ((jacScalarMul d (JacPt.ofAff (.pt x y))).Z != 0) = true := by
        simp [bne_iff_ne, hz]
      simp only [hne, ↓reduceIte, Option.some.injEq, ne_eq, hz,
        not_false_eq_true, true_and]
      rfl
  · have hf : (p384ScalarValid d && p384OnCurveB x y) = false := by
      cases hd : p384ScalarValid d <;> cases hp : p384OnCurveB x y <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hd, hp, _⟩
    exact hvalid ⟨hd, hp⟩

/-- BoringSSL / TLS 1.3 ECDHE pure spec: 48-byte BE scalar + 97-byte SEC1 uncompressed peer
public key ↦ 48-byte BE shared `X`-coordinate (`ECDH_compute_key`). -/
@[expose] public def p384EcdhSec1Spec (scalarBE48 peerSEC1 : List UInt8) : Option (List UInt8) :=
  if scalarBE48.length == 48 then
    match sec1DecodeUncompressed peerSEC1 with
    | some (x, y) =>
        match p384ScalarMulChecked (bigEndian48 scalarBE48) x y with
        | some (ox, _) => some (encodeBE48 ox)
        | none => none
    | none => none
  else none

/-- BoringSSL / TLS 1.3 P-384 keygen pure spec: 48-byte BE private scalar ↦ 97-byte SEC1
uncompressed public key `0x04 || BE48(ox) || BE48(oy)`. -/
@[expose] public def p384KeygenSec1Spec (scalarBE48 : List UInt8) : Option (List UInt8) :=
  if scalarBE48.length == 48 then
    match p384ScalarMulChecked (bigEndian48 scalarBE48) Gx Gy with
    | some (ox, oy) => some (sec1EncodeUncompressed ox oy)
    | none => none
  else none

/-- Hardened little-endian byte-buffer spec checking `slen = 48`, `plen = 96`, `1 ≤ d < n384`,
`p384OnCurveB x y`, and output `Z ≠ 0`. -/
@[expose] public def p384ScalarMulBytesChecked (sLE48 ptLE96 : List UInt8) : Option (List UInt8) :=
  if sLE48.length == 48 && ptLE96.length == 96 then
    let d := littleEndian sLE48
    let x := littleEndian (ptLE96.take 48)
    let y := littleEndian (ptLE96.drop 48)
    match p384ScalarMulChecked d x y with
    | some (ox, oy) => some (decodeBytesAux ox 48 ++ decodeBytesAux oy 48)
    | none => none
  else none

/-! ## 5. Kernel-Verified RFC 5903 §8.2 Group 20 Positive / Negative KATs -/

public theorem rfc5903_p384_keygen_i_sec1 :
    p384KeygenSec1Spec (encodeBE48 rfc5903_i_priv) =
      some (sec1EncodeUncompressed rfc5903_i_pubx rfc5903_i_puby) := by t_kernel_rfl

public theorem rfc5903_p384_keygen_r_sec1 :
    p384KeygenSec1Spec (encodeBE48 rfc5903_r_priv) =
      some (sec1EncodeUncompressed rfc5903_r_pubx rfc5903_r_puby) := by t_kernel_rfl

public theorem rfc5903_p384_ecdh_ir_sec1 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (sec1EncodeUncompressed rfc5903_r_pubx rfc5903_r_puby) =
      some (encodeBE48 rfc5903_shared_x) := by t_kernel_rfl

public theorem rfc5903_p384_ecdh_ri_sec1 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_r_priv)
        (sec1EncodeUncompressed rfc5903_i_pubx rfc5903_i_puby) =
      some (encodeBE48 rfc5903_shared_x) := by t_kernel_rfl

public theorem p384_reject_invalid_curve_gy1 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (sec1EncodeUncompressed Gx (Gy + 1)) = none := by t_kernel_rfl

public theorem p384_reject_invalid_curve_1_1 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (sec1EncodeUncompressed 1 1) = none := by t_kernel_rfl

public theorem p384_reject_infinity_0_0 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (sec1EncodeUncompressed 0 0) = none := by t_kernel_rfl

public theorem p384_reject_sec1_prefix_02 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (0x02 :: encodeBE48 Gx ++ encodeBE48 Gy) = none := by t_kernel_rfl

public theorem p384_reject_sec1_prefix_03 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (0x03 :: encodeBE48 Gx ++ encodeBE48 Gy) = none := by t_kernel_rfl

public theorem p384_reject_sec1_prefix_00 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (0x00 :: encodeBE48 Gx ++ encodeBE48 Gy) = none := by t_kernel_rfl

public theorem p384_reject_x_eq_p384 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (sec1EncodeUncompressed p384 Gy) = none := by t_kernel_rfl

public theorem p384_reject_y_eq_p384 :
    p384EcdhSec1Spec (encodeBE48 rfc5903_i_priv)
        (sec1EncodeUncompressed Gx p384) = none := by t_kernel_rfl

public theorem p384_reject_scalar_0 :
    p384EcdhSec1Spec (encodeBE48 0) (sec1EncodeUncompressed Gx Gy) = none := by t_kernel_rfl

public theorem p384_reject_scalar_n384 :
    p384EcdhSec1Spec (encodeBE48 n384) (sec1EncodeUncompressed Gx Gy) = none := by t_kernel_rfl

public theorem p384_reject_scalar_n384_plus_1 :
    p384EcdhSec1Spec (encodeBE48 (n384 + 1)) (sec1EncodeUncompressed Gx Gy) = none := by
  t_kernel_rfl

public theorem p384_keygen_reject_scalar_0 :
    p384KeygenSec1Spec (encodeBE48 0) = none := by t_kernel_rfl

public theorem p384_keygen_reject_scalar_n384 :
    p384KeygenSec1Spec (encodeBE48 n384) = none := by t_kernel_rfl

public theorem p384_le_reject_0_0 :
    p384ScalarMulBytesChecked (decodeBytesAux rfc5903_i_priv 48)
        (List.replicate 96 0) = none := by t_kernel_rfl

/-! ## 6. DOIT-Safe Hardened PHOAS / `tqbe` IR Functions -/

/-- `p384_point_on_curve(ppt, ws) -> rc`: branchless (`0` branches) Montgomery-domain Weierstrass
curve check for canonical `x, y < p384` at `ppt[0..48)`, `ppt[48..96)` using `ws` = 288 B
(6 slots `s0..s5`). Returns `1#64` iff `y^2 ≡ x^3 - 3x + b384 (mod p384)`, else `0#64`. -/
@[expose] public def p384PointOnCurveBody : Func [i64, i64] [i64] :=
  tqbe(%ppt:l, %ws:l) -> l {
    %pptY:l = add %ppt, 48
    %s1:l   = add %ws, 48
    %s2:l   = add %ws, 96
    %s3:l   = add %ws, 144
    %s4:l   = add %ws, 192
    %s5:l   = add %ws, 240
    -- s0 = xR = toMont x, s1 = yR = toMont y
    use storeConst6K(%s5, ⟨r2Mod_0⟩, ⟨r2Mod_1⟩, ⟨r2Mod_2⟩, ⟨r2Mod_3⟩, ⟨r2Mod_4⟩, ⟨r2Mod_5⟩)
    call $p384_mul(%ws, %ppt, %s5)
    call $p384_mul(%s1, %pptY, %s5)
    -- s2 = lhs = yR^2
    call $p384_sqr(%s2, %s1)
    -- s3 = 3R = (R mod p) + (R mod p) + (R mod p)
    use storeConst6K(%s5, ⟨rMod_0⟩, ⟨rMod_1⟩, ⟨rMod_2⟩, ⟨rMod_3⟩, ⟨rMod_4⟩, ⟨rMod_5⟩)
    call $p384_add(%s3, %s5, %s5)
    call $p384_add(%s3, %s3, %s5)
    -- s4 = rhs = (xR^2 - 3R) * xR + b384Mont
    call $p384_sqr(%s4, %ws)
    call $p384_sub(%s4, %s4, %s3)
    call $p384_mul(%s4, %s4, %ws)
    use storeConst6K(%s5, ⟨b384Mont_0⟩, ⟨b384Mont_1⟩, ⟨b384Mont_2⟩,
      ⟨b384Mont_3⟩, ⟨b384Mont_4⟩, ⟨b384Mont_5⟩)
    call $p384_add(%s4, %s4, %s5)
    -- diff = lhs - rhs; return isZero6K(diff)
    call $p384_sub(%s2, %s2, %s4)
    %rc:l <- isZero6K(%s2)
    ret %rc
  }

/-- `p384_scalar_valid(pscalar_le) -> rc`: branchless (`0` branches, 100% constant-time) check
that the 6 little-endian limbs at `pscalar_le` satisfy `1 ≤ d < n384`. Returns `1#64` iff valid,
else `0#64`. -/
@[expose] public def p384ScalarValidBody : Func [i64] [i64] :=
  tqbe(%pscalar:l) -> l {
    %d0:l, %d1:l, %d2:l, %d3:l, %d4:l, %d5:l <- load6K(%pscalar)
    %o01:l = or %d0, %d1
    %o23:l = or %d2, %d3
    %o45:l = or %d4, %d5
    %o03:l = or %o01, %o23
    %oall:l = or %o03, %o45
    %nz:b = cnel %oall, 0
    %lt:b <- ltLimbs6K(⟨n384_0⟩, ⟨n384_1⟩, ⟨n384_2⟩, ⟨n384_3⟩, ⟨n384_4⟩, ⟨n384_5⟩,
      %d0, %d1, %d2, %d3, %d4, %d5)
    %ok:b = and %nz, %lt
    %rc:l = select %ok, 1, 0
    ret %rc
  }

/-- `p384_be48_swap(dst, src)`: branchless (`0` branches) 48-byte endianness swap via 6×`bswap`
word reversal. Supports both disjoint buffers and in-place `dst = src`. -/
@[expose] public def p384Be48SwapBody : Func [i64, i64] [] :=
  tqbe(%dst:l, %src:l) -> () {
    %w0:l, %w1:l, %w2:l, %w3:l, %w4:l, %w5:l <- load6K(%src)
    %b0:l = bswap %w0
    %b1:l = bswap %w1
    %b2:l = bswap %w2
    %b3:l = bswap %w3
    %b4:l = bswap %w4
    %b5:l = bswap %w5
    use store6K(%dst, %b5, %b4, %b3, %b2, %b1, %b0)
    ret
  }

/-- `p384_memzero(buf, len)`: byte-loop zeroizer wiping `buf[0..len)` (`len` is public). -/
@[expose] public def p384MemzeroBody : Func [i64, i64] [] :=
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

/-- `p384_scalarmult_checked(out96, pscalar_le, ppt_le96, ws1056) -> rc`: constant-time 384-bit
double-and-add scalar multiplication returning `1#64` iff output `Z ≠ 0` and `0#64` iff output is
the point at infinity, branchlessly masking `out96` to `(0, 0)` when `Z = 0`. -/
@[expose] public def p384ScalarmultCheckedBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %pscalar:l, %ppt:l, %ws:l) -> l {
    %k0:l, %k1:l, %k2:l, %k3:l, %k4:l, %k5:l <- load6K(%pscalar)
    %pP:l   = add %ws, 576
    %pAcc:l = add %ws, 720
    %pTmp:l = add %ws, 864
    %pCst:l = add %ws, 1008
    -- Convert affine input (x, y) to Montgomery Jacobian P = (x*R, y*R, if x=y=0 then 0 else R)
    use storeConst6K(%pCst, ⟨r2Mod_0⟩, ⟨r2Mod_1⟩, ⟨r2Mod_2⟩, ⟨r2Mod_3⟩, ⟨r2Mod_4⟩, ⟨r2Mod_5⟩)
    call $p384_mul(%pP, %ppt, %pCst)
    %pPy:l  = add %pP, 48
    %pptY:l = add %ppt, 48
    call $p384_mul(%pPy, %pptY, %pCst)
    %isInf:l <- isZero12K(%ppt)
    use storeConst6K(%pCst, ⟨rMod_0⟩, ⟨rMod_1⟩, ⟨rMod_2⟩, ⟨rMod_3⟩, ⟨rMod_4⟩, ⟨rMod_5⟩)
    use storeConst6K(%ws, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %pPz:l  = add %pP, 96
    call $p384_selectznz(%pPz, %isInf, %pCst, %ws)
    -- Initialize acc = (0, 0, 0)
    use storeConst6K(%pAcc, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %pAccY:l = add %pAcc, 48
    use storeConst6K(%pAccY, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %pAccZ:l = add %pAcc, 96
    use storeConst6K(%pAccZ, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    -- Constant-time 384-iteration MSB-first double-and-add loop
    loop @lp(%rem:l = 384) -> @done() {
      %t:l = sub %rem, 1
      %bit:l <- extractBit6K(%k0, %k1, %k2, %k3, %k4, %k5, %t)
      call $p384_point_double(%pAcc, %pAcc, %ws)
      call $p384_point_add(%pTmp, %pAcc, %pP, %ws)
      use pointSelectK(%pAcc, %bit, %pAcc, %pTmp)
      %more:b = cnel %t, 0
      jnz %more, continue @lp(%t), break @done()
    }
    -- Branchless output-infinity check (Z != 0) BEFORE affine conversion
    %zZero:l <- isZero6K(%pAccZ)
    %zNz:b = ceql %zZero, 0
    %nonInf:l = select %zNz, 1, 0
    -- Affine conversion into tmpOut at ws[0..96) and branchless zero masking into out96
    call $p384_fe_inv(%pTmp, %pAccZ, %ws)
    %pTmpY:l = add %pTmp, 48
    %pTmpZ:l = add %pTmp, 96
    call $p384_sqr(%pTmpY, %pTmp)
    call $p384_mul(%pTmpZ, %pTmpY, %pTmp)
    call $p384_mul(%pTmpY, %pAcc, %pTmpY)
    call $p384_mul(%pTmpZ, %pAccY, %pTmpZ)
    use storeConst6K(%pCst, ⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    call $p384_mul(%ws, %pTmpY, %pCst)
    %tmpOutY:l = add %ws, 48
    call $p384_mul(%tmpOutY, %pTmpZ, %pCst)
    %pZero:l = add %ws, 96
    use storeConst6K(%pZero, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    call $p384_selectznz(%out, %nonInf, %pZero, %ws)
    %outY:l = add %out, 48
    call $p384_selectznz(%outY, %nonInf, %pZero, %tmpOutY)
    ret %nonInf
  }

/-- `p384_scalarmult_bytes_checked(pscalar, slen, ppt, plen, pout, olen) -> rc`: hardened 6-arg
LE byte-buffer wrapper checking `olen = 1152`, `slen = 48`, `plen = 96`, `x, y < p384`,
`p384_point_on_curve(ppt, pws) = 1`, branchless `1 ≤ d < n384`, branchless output `Z ≠ 0`,
branchless output masking on failure, and unconditional workspace wiping (`pws[0..1056)`). -/
@[expose] public def p384ScalarmultBytesCheckedBody :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pscalar:l, %slen:l, %ppt:l, %plen:l, %pout:l, %olen:l) -> l {
    %oko:b = ceql %olen, 1152
    jnz %oko, {
      %oks:b = ceql %slen, 48
      %okp:b = ceql %plen, 96
      %oksp:b = and %oks, %okp
      jnz %oksp, {
        %x0:l, %x1:l, %x2:l, %x3:l, %x4:l, %x5:l <- load6K(%ppt)
        %ltx:b <- ltP384EccK(%x0, %x1, %x2, %x3, %x4, %x5)
        %pptY:l = add %ppt, 48
        %y0:l, %y1:l, %y2:l, %y3:l, %y4:l, %y5:l <- load6K(%pptY)
        %lty:b <- ltP384EccK(%y0, %y1, %y2, %y3, %y4, %y5)
        %inRange:b = and %ltx, %lty
        jnz %inRange, {
          %pws:l = add %pout, 96
          %onC:l = call $p384_point_on_curve(%ppt, %pws)
          %onCB:b = ceql %onC, 1
          jnz %onCB, {
            %dOk:l = call $p384_scalar_valid(%pscalar)
            %nonInf:l = call $p384_scalarmult_checked(%pout, %pscalar, %ppt, %pws)
            %ok:l = and %dOk, %nonInf
            use storeConst6K(%pws, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
            call $p384_selectznz(%pout, %ok, %pws, %pout)
            %poutY:l = add %pout, 48
            call $p384_selectznz(%poutY, %ok, %pws, %poutY)
            call $p384_memzero(%pws, (1056:l))
            ret %ok
          }, {
            call $p384_memzero(%pout, (1152:l))
            ret 0
          }
        }, {
          call $p384_memzero(%pout, (96:l))
          ret 0
        }
      }, {
        call $p384_memzero(%pout, (96:l))
        ret 0
      }
    }, { ret 0 }
  }

/-- `p384_ecdh_sec1_ws(pout_x_be48, pscalar_be48, ppeer_sec1_97, ws1344) -> rc`:
SEC1 uncompressed ECDH worker using a 1344-byte caller/stack workspace (`[0..1056)` sub-ws,
`[1056..1152)` `pt_le96`, `[1152..1200)` `d_le48`, `[1200..1296)` `res_le96`,
`[1296..1344)` `zero48`). Validates public peer (`tag = 0x04`, `x, y < p384`, on-curve), runs
constant-time scalar validation + checked scalar multiplication with 0 branches on secret
`pscalar_be48`, and writes branchlessly masked `BE48(ox)` (or 48 zero bytes on failure) to
`pout_x_be48`. -/
@[expose] public def p384EcdhSec1WsBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%pout:l, %pscalar:l, %ppeer:l, %ws:l) -> l {
    %tag:i8 = load %ppeer
    %is04:b = eq %tag, 4
    jnz %is04, {
      %pPeerX:l = add %ppeer, 1
      %pPeerY:l = add %ppeer, 49
      %pPt:l    = add %ws, 1056
      %pPtY:l   = add %ws, 1104
      call $p384_be48_swap(%pPt, %pPeerX)
      call $p384_be48_swap(%pPtY, %pPeerY)
      %x0:l, %x1:l, %x2:l, %x3:l, %x4:l, %x5:l <- load6K(%pPt)
      %ltx:b <- ltP384EccK(%x0, %x1, %x2, %x3, %x4, %x5)
      %y0:l, %y1:l, %y2:l, %y3:l, %y4:l, %y5:l <- load6K(%pPtY)
      %lty:b <- ltP384EccK(%y0, %y1, %y2, %y3, %y4, %y5)
      %inRange:b = and %ltx, %lty
      jnz %inRange, {
        %onC:l = call $p384_point_on_curve(%pPt, %ws)
        %onCB:b = ceql %onC, 1
        jnz %onCB, {
          %pD:l    = add %ws, 1152
          %pRes:l  = add %ws, 1200
          %pXbe:l  = add %ws, 1248
          %pZero:l = add %ws, 1296
          call $p384_be48_swap(%pD, %pscalar)
          %dOk:l = call $p384_scalar_valid(%pD)
          %nonInf:l = call $p384_scalarmult_checked(%pRes, %pD, %pPt, %ws)
          %ok:l = and %dOk, %nonInf
          call $p384_be48_swap(%pXbe, %pRes)
          use storeConst6K(%pZero, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
          call $p384_selectznz(%pout, %ok, %pZero, %pXbe)
          ret %ok
        }, {
          call $p384_memzero(%pout, (48:l))
          ret 0
        }
      }, {
        call $p384_memzero(%pout, (48:l))
        ret 0
      }
    }, {
      call $p384_memzero(%pout, (48:l))
      ret 0
    }
  }

/-- Stack-allocated 1344-byte RAII frame calling `p384_ecdh_sec1_ws` and unconditionally wiping
all 1344 bytes via `p384_memzero` before releasing the frame. -/
@[expose] public def ecdhStackAlloc1344K {V : Ty → Type} {L : List Ty → Type}
    (pout pscalar ppeer : V i64) : Expr V L [i64] :=
  Expr.stackalloc 1344 16 (ts := [i64])
    (fun pws done =>
      .call "p384_ecdh_sec1_ws" (as := [i64, i64, i64, i64]) (bs := [i64])
        (.var pout, .var pscalar, .var ppeer, .var pws, ())
        fun (rc, ()) =>
          .call "p384_memzero" (as := [i64, i64]) (bs := [])
            (.var pws, .imm 1344#64, ())
            fun _ =>
              .jump done (.var rc, ()))
    (fun (rc, ()) => .ret (.var rc, ()))

/-- `p384_ecdh_sec1(pscalar, slen, ppeer, plen, pout, olen) -> rc`: exported BoringSSL /
TLS 1.3 ECDHE entry (`slen = 48`, `plen = 97`, `olen = 48` — zero caller workspace!) allocating
its 1344-byte scratch via `Expr.stackalloc 1344 16` and wiping it before returning. -/
@[expose] public def p384EcdhSec1Body : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ _ (pscalar, slen, ppeer, plen, pout, olen, ()) =>
    tqbe {
      %oko:b = ceql %olen, 48
      jnz %oko, {
        %oks:b = ceql %slen, 48
        %okp:b = ceql %plen, 97
        %oksp:b = and %oks, %okp
        jnz %oksp, {
          ⟨ecdhStackAlloc1344K pout pscalar ppeer⟩
        }, {
          call $p384_memzero(%pout, (48:l))
          ret 0
        }
      }, { ret 0 }
    }

/-- `p384_keygen_sec1_ws(pout_sec1_97, pscalar_be48, ws1344) -> rc`: branchless (`0` branches
outside the fixed 384-iteration scalar loop) SEC1 uncompressed P-384 keygen worker using a
1344-byte workspace (`[0..1056)` sub-ws, `[1056..1152)` generator `G384`, `[1152..1200)` `d_le48`,
`[1200..1296)` `res_le96`, `[1296..1344)` `zero48`). Writes `0x04 || BE48(ox) || BE48(oy)` when
valid, or 97 zero bytes when invalid. -/
@[expose] public def p384KeygenSec1WsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%pout:l, %pscalar:l, %ws:l) -> l {
    %pPt:l   = add %ws, 1056
    %pPtY:l  = add %ws, 1104
    %pD:l    = add %ws, 1152
    %pResX:l = add %ws, 1200
    %pResY:l = add %ws, 1248
    %pZero:l = add %ws, 1296
    use storeConst6K(%pPt, ⟨gx_0⟩, ⟨gx_1⟩, ⟨gx_2⟩, ⟨gx_3⟩, ⟨gx_4⟩, ⟨gx_5⟩)
    use storeConst6K(%pPtY, ⟨gy_0⟩, ⟨gy_1⟩, ⟨gy_2⟩, ⟨gy_3⟩, ⟨gy_4⟩, ⟨gy_5⟩)
    call $p384_be48_swap(%pD, %pscalar)
    %dOk:l = call $p384_scalar_valid(%pD)
    %nonInf:l = call $p384_scalarmult_checked(%pResX, %pD, %pPt, %ws)
    %ok:l = and %dOk, %nonInf
    call $p384_be48_swap(%ws, %pResX)
    %pYbe:l = add %ws, 48
    call $p384_be48_swap(%pYbe, %pResY)
    use storeConst6K(%pZero, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    %okB:b = ceql %ok, 1
    %tag:i8 = select %okB, 4, 0
    store %tag, %pout
    %pOutX:l = add %pout, 1
    %pOutY:l = add %pout, 49
    call $p384_selectznz(%pOutX, %ok, %pZero, %ws)
    call $p384_selectznz(%pOutY, %ok, %pZero, %pYbe)
    ret %ok
  }

/-- Stack-allocated 1344-byte RAII frame calling `p384_keygen_sec1_ws` and unconditionally wiping
all 1344 bytes via `p384_memzero` before releasing the frame. -/
@[expose] public def keygenStackAlloc1344K {V : Ty → Type} {L : List Ty → Type}
    (pout pscalar : V i64) : Expr V L [i64] :=
  Expr.stackalloc 1344 16 (ts := [i64])
    (fun pws done =>
      .call "p384_keygen_sec1_ws" (as := [i64, i64, i64]) (bs := [i64])
        (.var pout, .var pscalar, .var pws, ())
        fun (rc, ()) =>
          .call "p384_memzero" (as := [i64, i64]) (bs := [])
            (.var pws, .imm 1344#64, ())
            fun _ =>
              .jump done (.var rc, ()))
    (fun (rc, ()) => .ret (.var rc, ()))

/-- `p384_keygen_sec1(pscalar_be48, slen, pout_sec1_97, olen) -> rc`: exported BoringSSL /
TLS 1.3 P-384 keygen entry (`slen = 48`, `olen = 97` — zero caller workspace!) allocating its
1344-byte scratch via `Expr.stackalloc 1344 16` and wiping it before returning. -/
@[expose] public def p384KeygenSec1Body : Func [i64, i64, i64, i64] [i64] :=
  fun _ _ (pscalar, slen, pout, olen, ()) =>
    tqbe {
      %oko:b = ceql %olen, 97
      jnz %oko, {
        %oks:b = ceql %slen, 48
        jnz %oks, {
          ⟨keygenStackAlloc1344K pout pscalar⟩
        }, {
          call $p384_memzero(%pout, (97:l))
          ret 0
        }
      }, { ret 0 }
    }

/-! ## 7. Named `Fn`s, 23-Function Acyclic `p384BsslMod`, `.Wf`, & DOIT Safety -/

@[expose] public def p384PointOnCurveFn : Fn :=
  ⟨"p384_point_on_curve", [i64, i64], [i64], p384PointOnCurveBody⟩

@[expose] public def p384ScalarValidFn : Fn :=
  ⟨"p384_scalar_valid", [i64], [i64], p384ScalarValidBody⟩

@[expose] public def p384Be48SwapFn : Fn :=
  ⟨"p384_be48_swap", [i64, i64], [], p384Be48SwapBody⟩

@[expose] public def p384MemzeroFn : Fn :=
  ⟨"p384_memzero", [i64, i64], [], p384MemzeroBody⟩

@[expose] public def p384ScalarmultCheckedFn : Fn :=
  ⟨"p384_scalarmult_checked", [i64, i64, i64, i64], [i64], p384ScalarmultCheckedBody⟩

@[expose] public def p384ScalarmultBytesCheckedFn : Fn :=
  ⟨"p384_scalarmult_bytes_checked", [i64, i64, i64, i64, i64, i64], [i64],
    p384ScalarmultBytesCheckedBody⟩

@[expose] public def p384EcdhSec1WsFn : Fn :=
  ⟨"p384_ecdh_sec1_ws", [i64, i64, i64, i64], [i64], p384EcdhSec1WsBody⟩

@[expose] public def p384EcdhSec1Fn : Fn :=
  ⟨"p384_ecdh_sec1", [i64, i64, i64, i64, i64, i64], [i64], p384EcdhSec1Body⟩

@[expose] public def p384KeygenSec1WsFn : Fn :=
  ⟨"p384_keygen_sec1_ws", [i64, i64, i64], [i64], p384KeygenSec1WsBody⟩

@[expose] public def p384KeygenSec1Fn : Fn :=
  ⟨"p384_keygen_sec1", [i64, i64, i64, i64], [i64], p384KeygenSec1Body⟩

/-- All 23 functions in topological call order extending `p384EccMod.fns`. -/
@[expose] public def p384BsslFns : List Fn :=
  p384EccMod.fns ++
    [p384PointOnCurveFn, p384ScalarValidFn, p384Be48SwapFn, p384MemzeroFn,
     p384ScalarmultCheckedFn, p384ScalarmultBytesCheckedFn,
     p384EcdhSec1WsFn, p384EcdhSec1Fn, p384KeygenSec1WsFn, p384KeygenSec1Fn]

/-- Complete 23-function BoringSSL-fidelity acyclic NIST P-384 ECC module. -/
@[expose] public def p384BsslMod : Module :=
  ⟨p384BsslFns, [], [], []⟩

public theorem p384PointOnCurveFn_wf : p384PointOnCurveFn.Wf := by t_wf_reify
public theorem p384ScalarValidFn_wf : p384ScalarValidFn.Wf := by t_wf_reify
public theorem p384Be48SwapFn_wf : p384Be48SwapFn.Wf := by t_wf_reify
public theorem p384MemzeroFn_wf : p384MemzeroFn.Wf := by t_wf_reify
public theorem p384ScalarmultCheckedFn_wf : p384ScalarmultCheckedFn.Wf := by t_wf_reify
public theorem p384ScalarmultBytesCheckedFn_wf : p384ScalarmultBytesCheckedFn.Wf := by t_wf_reify
public theorem p384EcdhSec1WsFn_wf : p384EcdhSec1WsFn.Wf := by t_wf_reify
public theorem p384EcdhSec1Fn_wf : p384EcdhSec1Fn.Wf := by t_wf_reify
public theorem p384KeygenSec1WsFn_wf : p384KeygenSec1WsFn.Wf := by t_wf_reify
public theorem p384KeygenSec1Fn_wf : p384KeygenSec1Fn.Wf := by t_wf_reify

public theorem p384BsslMod_checkAcyclic : p384BsslMod.checkAcyclic = true := by t_kernel_rfl

public theorem p384BsslMod_doitSafe : p384BsslMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

#assert_std3 rfc5903_p384_keygen_i_sec1
#assert_std3 rfc5903_p384_keygen_r_sec1
#assert_std3 rfc5903_p384_ecdh_ir_sec1
#assert_std3 rfc5903_p384_ecdh_ri_sec1
#assert_std3 p384OnCurveMont_eq
#assert_std3 p384BsslMod_checkAcyclic
#assert_std3 p384BsslMod_doitSafe

end LeanQbe.T.Examples.FiatCrypto.P384Ecc
