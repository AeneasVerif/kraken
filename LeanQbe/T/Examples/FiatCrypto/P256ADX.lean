module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.WeightStream
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Arith

/-!
# Verified NIST P-256 Montgomery ADX Multiplication & Squaring (`P256ADX`)

Port of Andres Erbsen's `P256ADX.v` (`erbsen_543bbc4a.patch`) to LeanQbe IR using `WeightStream`:
- `twoStepsP256Red6K` (`6 -> 5` limbs, `2` `umulw`s) & `twoStepsP256Red8K` (`8 -> 6` limbs),
  folding `%c0` into `%h0` before splitting `2^32 * x'` so `0` flags are live across shifts.
- `p256MulFn` (`"p256_mul"`, `20` `umulw`s, `0` branches — eliminating all `11` Coq checks!).
- `p256SqrFn` (`"p256_sqr"`, `14` `umulw`s, `0` branches — interleaved diagonal `umulw`+`addc`!).
- Full `<= std3` functional correctness (`limbsVal rs = (limbsVal as * limbsVal bs * RInv) % p256`,
  `(2^256 * limbsVal rs) % p256 = (limbsVal as * limbsVal bs) % p256`, `limbsVal rs < p256`),
  disjoint + ALL in-place aliasing specs (`out = pa`, `out = pb`, `out = pa = pb`, `pa = pb`),
  `ModuleOk`, `fnIsDoitSafe = true`, and `Func.IsCT` (`ObsSem.ct` noninterference).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256ADX

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.FiatCrypto.WeightStream

/-! ## 1. NIST P-256 Prime & Montgomery Constants -/

@[expose] public section

/-- NIST P-256 prime `p256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
def p256 : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- Top 64-bit limb of `p256`: `p3 = 2^64 - 2^32 + 1 = 0xffffffff00000001`. -/
def p256_0 : BitVec 64 := 0xffffffffffffffff#64
def p256_1 : BitVec 64 := 0x00000000ffffffff#64
def p256_2 : BitVec 64 := 0x0000000000000000#64
def p256_3 : BitVec 64 := 0xffffffff00000001#64

/-- Montgomery radix `R = 2^256` and exact modular inverse `R⁻¹ mod p256`. -/
def p256R : Nat := 2 ^ 256
def p256RInv : Nat := 0xfffffffe00000003fffffffd0000000200000001fffffffe0000000300000000

/-- Canonical Montgomery multiplication specification `(a * b * R⁻¹) mod p256`. -/
def p256MontMul (a b : Nat) : Nat := (a * b * p256RInv) % p256

/-- Canonical Montgomery squaring specification `(a * a * R⁻¹) mod p256`. -/
def p256MontSqr (a : Nat) : Nat := (a * a * p256RInv) % p256

/-! ## 2. Parametric Straight-Line IR Kernels (0 Branches, 20 / 14 `umulw`) -/

/-- Store 4 `Arg V i64` limbs to `[p, p+8, p+16, p+24]`. -/
def store4ArgK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (x0 x1 x2 x3 : Arg V i64) (k : Expr V L rs) : Expr V L rs :=
  .store x0 (.var p) <|
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (p1, ()) =>
      .store x1 (.var p1) <|
        .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (p2, ()) =>
          .store x2 (.var p2) <|
            .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (p3, ()) =>
              .store x3 (.var p3) k

/-- Shared setup for `two_steps_of_p256_montgomery_reduction`:
splits `2^32 * x = x't + 2^64 * h0`, computes `(x', c0) = addc y, x't, false`,
and folds `c0` into `h0c = h0 + c0` (`h0 < 2^32`, so provably overflow-free!), leaving `0` live
flags before the subsequent `shl`/`lshr` on `x'`. -/
def twoStepsP256SetupK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x y : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (.shl i64) (x, .imm 32#64, ())) fun (xt, ()) =>
    .let_ (Op.mk (.lshr i64) (x, .imm 32#64, ())) fun (h0, ()) =>
      .let_ (Op.mk (.addc 64) (y, .var xt, .imm false, ())) fun (xp, c0, ()) =>
        .let_ (Op.mk (.addc 64) (.var h0, .imm 0#64, .var c0, ())) fun (h0c, _, ()) =>
          k (.var xp) (.var h0c)

/-- Two steps of P-256 Montgomery reduction (`6 -> 5` limbs, `2` `umulw`s, `0` branches). -/
def twoStepsP256Red6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x y a2 a3 a4 a5 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  twoStepsP256SetupK x y fun xp h0c =>
    productScanK [a2, a3, a4, a5]
      [.shl32 xp, .mul x (.imm p256_3), .mul xp (.imm p256_3), .zero]
      h0c (.imm false) (.imm false) fun zs top _ _ =>
        k (zs ++ [top])

/-- Two steps of P-256 Montgomery reduction (`8 -> 6` limbs, `2` `umulw`s, `0` branches). -/
def twoStepsP256Red8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (s0 s1 s2 s3 s4 s5 s6 s7 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  twoStepsP256SetupK s0 s1 fun xp h0c =>
    productScanRawK [s2, s3, s4, s5, s6, s7]
      [.shl32 xp, .mul s0 (.imm p256_3), .mul xp (.imm p256_3), .zero, .zero, .zero]
      h0c (.imm false) (.imm false) fun zs _ _ _ =>
        k zs

/-- `2×4 -> 6` limb multiply `[x0, x1] * [y0, y1, y2, y3]` (`8` `umulw`s, dual-carry scan). -/
def mul2x4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 y0 y1 y2 y3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) :
    Expr V L rs :=
  productScanK [] [.mul y0 x0, .mul y1 x0, .mul y2 x0, .mul y3 x0]
    (.imm 0#64) (.imm false) (.imm false) fun row0 t4 _ _ =>
    match row0 with
    | [r0, t1, t2, t3] =>
      productScanK [t1, t2, t3, t4] [.mul y0 x1, .mul y1 x1, .mul y2 x1, .mul y3 x1]
        (.imm 0#64) (.imm false) (.imm false) fun row1 a5 _ _ =>
        match row1 with
        | [r1, a2, a3, a4] => k r0 r1 a2 a3 a4 a5
        | _ => .hlt
    | _ => .hlt

/-- `acc5 + [x2, x3] * [y0, y1, y2, y3]` (`6` limbs out, `8` `umulw`s, dual-carry scan). -/
def addMul2x4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) :
    Expr V L rs :=
  productScanRawK [u0, u1, u2, u3, u4]
    [.mul y0 x2, .mul y1 x2, .mul y2 x2, .mul y3 x2, .zero]
    (.imm 0#64) (.imm false) (.imm false) fun row2 _ _ _ =>
    match row2 with
    | [v0, q1, q2, q3, q4] =>
      productScanK [q1, q2, q3, q4] [.mul y0 x3, .mul y1 x3, .mul y2 x3, .mul y3 x3]
        (.imm 0#64) (.imm false) (.imm false) fun row3 b5 _ _ =>
        match row3 with
        | [v1, b2, b3, b4] => k v0 v1 b2 b3 b4 b5
        | _ => .hlt
    | _ => .hlt

/-- Branchless 5-limb conditional subtraction of `p256` returning 4 canonical limbs `< p256`. -/
def condSubP256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w5 : List (Arg V i64)) (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  condSubK 4 w5 [.imm p256_0, .imm p256_1, .imm p256_2, .imm p256_3, .imm 0#64] k

/-- Pure register-to-register `P256ADX` Montgomery multiply core (`20` `umulw`s, `0` branches). -/
def p256MulCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 y0 y1 y2 y3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  mul2x4K x0 x1 y0 y1 y2 y3 fun r0 r1 a2 a3 a4 a5 =>
    twoStepsP256Red6K r0 r1 a2 a3 a4 a5 fun u5 =>
      match u5 with
      | [u0, u1, u2, u3, u4] =>
        addMul2x4K u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 fun v0 v1 b2 b3 b4 b5 =>
          twoStepsP256Red6K v0 v1 b2 b3 b4 b5 fun w5 =>
            condSubP256K w5 fun out4 =>
              match out4 with
              | [z0, z1, z2, z3] => k z0 z1 z2 z3
              | _ => .hlt
      | _ => .hlt

/-- 4-limb squaring `sqr4` (`10` `umulw`s: `6` off-diagonal + `4` interleaved diagonal). -/
def sqr4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 →
         Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (.umulw 64) (x1, x2, ())) fun (l12, h12, ()) =>
    productScanK [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64]
      [.mul x0 x1, .mul x0 x2, .mul x0 x3, .mul x1 x3, .mul x2 x3]
      (.imm 0#64) (.imm false) (.imm false) fun off5 o6 _ _ =>
      let off6 := off5 ++ [o6]
      addK off6 off6 fun dbl6 c6 =>
        .let_ (Op.mk (.ofBool 64) (c6, ())) fun (d7, ()) =>
          addDiagonalK (.imm 0#64 :: (dbl6 ++ [.var d7])) [x0, x1, x2, x3] (.imm false)
            fun s8 _ =>
              match s8 with
              | [s0, s1, s2, s3, s4, s5, s6, s7] => k s0 s1 s2 s3 s4 s5 s6 s7
              | _ => .hlt

/-- Pure register-to-register `P256ADX` Montgomery square core (`14` `umulw`s, `0` branches). -/
def p256SqrCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  sqr4K x0 x1 x2 x3 fun s0 s1 s2 s3 s4 s5 s6 s7 =>
    twoStepsP256Red8K s0 s1 s2 s3 s4 s5 s6 s7 fun u6 =>
      match u6 with
      | [u0, u1, u2, u3, u4, u5] =>
        twoStepsP256Red6K u0 u1 u2 u3 u4 u5 fun w5 =>
          condSubP256K w5 fun out4 =>
            match out4 with
            | [z0, z1, z2, z3] => k z0 z1 z2 z3
            | _ => .hlt
      | _ => .hlt

/-- `p256_mul(out, a, b)`: straight-line P-256 Montgomery multiply (`20` `umulw`, `0` branches). -/
def p256Mul : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      p256MulCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun z0 z1 z2 z3 =>
        store4ArgK out z0 z1 z2 z3 (.ret ())

/-- `p256_sqr(out, a)`: straight-line P-256 Montgomery square (`14` `umulw`, `0` branches). -/
def p256Sqr : Func [i64, i64] [] := fun _ _ (out, pa, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    p256SqrCoreK (.var a0) (.var a1) (.var a2) (.var a3) fun z0 z1 z2 z3 =>
      store4ArgK out z0 z1 z2 z3 (.ret ())

def p256MulFn : Fn := ⟨"p256_mul", [i64, i64, i64], [], p256Mul⟩
def p256SqrFn : Fn := ⟨"p256_sqr", [i64, i64], [], p256Sqr⟩

/-- Standalone 2-function module exporting `p256_mul` and `p256_sqr`. -/
def p256Mod : Module := ⟨[p256MulFn, p256SqrFn], [], []⟩

/-! ## 3. Specifications (Disjoint & In-Place Aliasing) & Public CT Leakage Traces -/

/-- Disjoint-buffer `Spec` for `p256_mul(out, pa, pb)`. -/
def p256MulSpec : Spec [i64, i64, i64] [] := fun (out, pa, pb, ()) m Q _ =>
  ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
    as.length = 4 ∧ bs.length = 4 ∧ out0.length = 4 ∧
    limbsVal as < p256 ∧ limbsVal bs < p256 ∧
    (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
    ∀ (rs : List (BitVec 64)) m',
      rs.length = 4 →
      limbsVal rs = p256MontMul (limbsVal as) (limbsVal bs) →
      (p256R * limbsVal rs) % p256 = (limbsVal as * limbsVal bs) % p256 →
      limbsVal rs < p256 →
      (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m'

/-- Disjoint-buffer `Spec` for `p256_sqr(out, pa)`. -/
def p256SqrSpec : Spec [i64, i64] [] := fun (out, pa, ()) m Q _ =>
  ∃ (as out0 : List (BitVec 64)) (R : Mem 64 → Prop),
    as.length = 4 ∧ out0.length = 4 ∧
    limbsVal as < p256 ∧
    (array64 out out0 ⋆ array64 pa as ⋆ R) m ∧
    ∀ (rs : List (BitVec 64)) m',
      rs.length = 4 →
      limbsVal rs = p256MontSqr (limbsVal as) →
      (p256R * limbsVal rs) % p256 = (limbsVal as * limbsVal as) % p256 →
      limbsVal rs < p256 →
      (array64 out rs ⋆ array64 pa as ⋆ R) m' → Q () m'

/-- Contract environment for `p256Mod`. -/
def p256Env : Env
  | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => p256MulSpec
  | "p256_sqr", [.bits 64, .bits 64], [] => p256SqrSpec
  | _, _, _ => fun _ _ _ _ => False

/-- Public 4-load leakage trace for `load4K p`. -/
def load4Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64), .load i64 (p + 24#64)]

/-- Public 4-store leakage trace for `store4ArgK p`. -/
def store4Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64)]

/-- Public leakage trace of `p256_mul(out, pa, pb)`: 8 loads + 4 stores, `0` branches. -/
def p256MulLeak (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  load4Leak pub.2.1 ++ load4Leak pub.2.2 ++ store4Leak pub.1

/-- Public leakage trace of `p256_sqr(out, pa)`: 4 loads + 4 stores, `0` branches. -/
def p256SqrLeak (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  load4Leak pub.2 ++ store4Leak pub.1

end

/-! ## 4. Algebraic & Modular Arithmetic Lemmas (`<= std3`) -/

public section

theorem p256_pos : 0 < p256 := by decide
theorem p256_lt_pow256 : p256 < 2 ^ 256 := by decide
theorem p256_lt_sqr_bound : p256 < 2 ^ 256 - 2 ^ 223 := by decide
theorem p256R_mul_RInv_mod : (p256R * p256RInv) % p256 = 1 := by decide

theorem limbsVal_p256 :
    limbsVal [p256_0, p256_1, p256_2, p256_3] = p256 := by decide

theorem limbsArg_p256_5 :
    limbsArg [.imm p256_0, .imm p256_1, .imm p256_2, .imm p256_3, .imm 0#64] = p256 := by decide

/-- Exact Montgomery reduction identity: if `2^256 * r ≡ prod (mod p256)` and `r < p256`,
then `r = (prod * p256RInv) % p256`. -/
theorem mont_eq_of_cong {r prod : Nat} (hlt : r < p256)
    (hcong : (p256R * r) % p256 = prod % p256) :
    r = (prod * p256RInv) % p256 := by
  calc r = r % p256 := (Nat.mod_eq_of_lt hlt).symm
    _ = (1 * r) % p256 := by rw [Nat.one_mul]
    _ = (((p256R * p256RInv) % p256) * r) % p256 := by rw [p256R_mul_RInv_mod]
    _ = ((p256R * p256RInv) * r) % p256 := by rw [Nat.mod_mul_mod]
    _ = ((p256R * r) * p256RInv) % p256 := by congr 1; ac_rfl
    _ = (((p256R * r) % p256) * p256RInv) % p256 := by rw [Nat.mod_mul_mod]
    _ = ((prod % p256) * p256RInv) % p256 := by rw [hcong]
    _ = (prod * p256RInv) % p256 := by rw [Nat.mod_mul_mod]

/-- Division-free `Nat` identity for `two_steps_of_p256_montgomery_reduction`. -/
theorem two_steps_p256_identity
    {xs_val rest x y xt h0 xp c0 z : Nat}
    (hxs : xs_val = x + 2 ^ 64 * y + 2 ^ 128 * rest)
    (hmul : h0 * 2 ^ 64 + xt = 2 ^ 32 * x)
    (hadd : c0 * 2 ^ 64 + xp = y + xt)
    (hz : z = rest + (h0 + c0) + 2 ^ 32 * xp +
      2 ^ 64 * (x * p256_3.toNat) + 2 ^ 128 * (xp * p256_3.toNat)) :
    2 ^ 128 * z = xs_val + (x + 2 ^ 64 * xp) * p256 := by
  have hp : p256 + 1 = 2 ^ 96 + 2 ^ 192 * p256_3.toNat := by decide
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
  have h96 : (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 := by decide
  have h160 : (2 : Nat) ^ 160 = 2 ^ 128 * 2 ^ 32 := by decide
  have h160' : (2 : Nat) ^ 160 = 2 ^ 64 * 2 ^ 96 := by decide
  have h192 : (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 := by decide
  have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
  have h256' : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by decide
  grind

/-- Exact range bounds for all three P-256 Montgomery reduction regimes. -/
theorem two_steps_p256_bounds {xs_val x xp z : Nat}
    (hx : x < 2 ^ 64) (hxp : xp < 2 ^ 64)
    (hid : 2 ^ 128 * z = xs_val + (x + 2 ^ 64 * xp) * p256) :
    (xs_val ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) → z < 2 * p256) ∧
    (xs_val ≤ (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) → z < 2 ^ 128 * p256) := by
  have hq : x + 2 ^ 64 * xp ≤ 2 ^ 128 - 1 := by
    have h1 : x ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt hx
    have h2 : 2 ^ 64 * xp ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
      Nat.mul_le_mul_left _ (Nat.le_pred_of_lt hxp)
    have h3 : (2 ^ 64 - 1) + 2 ^ 64 * (2 ^ 64 - 1) = 2 ^ 128 - 1 := by decide
    omega
  have hmulq : (x + 2 ^ 64 * xp) * p256 ≤ (2 ^ 128 - 1) * p256 := Nat.mul_le_mul_right _ hq
  refine ⟨fun hxs => ?_, fun hxs => ?_⟩
  · have hlt : (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) + (2 ^ 128 - 1) * p256 <
        2 ^ 128 * (2 * p256) := by decide
    exact Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ 128 * z < 2 ^ 128 * (2 * p256))
  · have hlt : (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) + (2 ^ 128 - 1) * p256 <
        2 ^ 128 * (2 ^ 128 * p256) := by decide
    exact Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ 128 * z < 2 ^ 128 * (2 ^ 128 * p256))

private theorem list4_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem list5_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 5) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, rfl⟩

private theorem list6_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 6) :
    ∃ x0 x1 x2 x3 x4 x5, xs = [x0, x1, x2, x3, x4, x5] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩

private theorem list8_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases xs with
    _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private theorem limbsArg_lt_pow (xs : List (Arg Val i64)) :
    limbsArg xs < 2 ^ (64 * xs.length) := by
  rw [limbsArg_eq_limbsVal]
  simpa [List.length_map] using limbsVal_lt_pow (xs.map Arg.val)

/-! ## 5. Compositional `WP.wp` Proofs for Every `P256ADX` Stage -/

theorem twoStepsP256SetupK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x y : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ (xp h0c : Arg Val i64) (xt h0 : BitVec 64) (c0 : Bool),
      h0.toNat * 2 ^ 64 + xt.toNat = 2 ^ 32 * x.val.toNat →
      c0.toNat * 2 ^ 64 + xp.val.toNat = y.val.toNat + xt.toNat →
      h0c.val.toNat = h0.toNat + c0.toNat →
      wp Γ Q X (k xp h0c) m) :
    wp Γ Q X (twoStepsP256SetupK x y k) m := by
  dsimp only [twoStepsP256SetupK, i64]
  t_wp_unfold
  refine wp_addc_mk y (.var (x.val <<< (32 : Nat))) (.imm false) _ fun xp c0 hc0 => ?_
  refine wp_addc_mk (.var (x.val >>> (32 : Nat))) (.imm 0#64) (.var c0) _ fun h0c c0' hc0' => ?_
  have hsplit := shl32_lshr32_split x.val
  have h0_lt : (x.val >>> (32 : Nat)).toNat < 2 ^ 32 := by
    have hx : x.val.toNat < 2 ^ 64 := x.val.isLt
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hc0_le : c0.toNat ≤ 1 := by cases c0 <;> decide
  have hzero : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  have hfalse : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hxt_val : (Arg.var (x.val <<< (32 : Nat)) : Arg Val i64).val.toNat =
      (x.val <<< (32 : Nat)).toNat := rfl
  have hh0_val : (Arg.var (x.val >>> (32 : Nat)) : Arg Val i64).val.toNat =
      (x.val >>> (32 : Nat)).toNat := rfl
  have hc0_val : (Arg.var c0 : Arg Val .bool).val.toNat = c0.toNat := rfl
  rw [hfalse, Nat.add_zero, hxt_val] at hc0
  rw [hzero, Nat.add_zero, hh0_val, hc0_val] at hc0'
  have hh0c_eq : h0c.toNat = (x.val >>> (32 : Nat)).toNat + c0.toNat :=
    drop_high_carry hc0' (by omega)
  exact hk (.var xp) (.var h0c) (x.val <<< (32 : Nat)) (x.val >>> (32 : Nat)) c0
    (by rw [Nat.mul_comm, Nat.add_comm]; exact hsplit) hc0 hh0c_eq

private theorem pow2_256_mul_64 : (2 : Nat) ^ 256 * 2 ^ 64 = 2 ^ (64 * 5) := by
  rw [← Nat.pow_add]

private theorem pow2_256_mul_128 : (2 : Nat) ^ 256 * 2 ^ 128 = 2 ^ (64 * 6) := by
  rw [← Nat.pow_add]

private theorem pow2_256_mul_256 : (2 : Nat) ^ 256 * 2 ^ 256 = 2 ^ (128 * 4) := by
  rw [← Nat.pow_add]

private theorem limbsArg2_lt (a0 a1 : Arg Val i64) : limbsArg [a0, a1] < 2 ^ 128 :=
  (congrArg (2 ^ ·) (rfl : 64 * ([a0, a1] : List (Arg Val i64)).length = 128)) ▸
    limbsArg_lt_pow [a0, a1]

private theorem limbsArg4_lt (a0 a1 a2 a3 : Arg Val i64) :
    limbsArg [a0, a1, a2, a3] < 2 ^ 256 :=
  (congrArg (2 ^ ·) (rfl : 64 * ([a0, a1, a2, a3] : List (Arg Val i64)).length = 256)) ▸
    limbsArg_lt_pow [a0, a1, a2, a3]

private theorem two_p256_lt_pow320 : 2 * p256 < 2 ^ (64 * 5) := by
  have h1 : 2 * p256 < 2 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left p256_lt_pow256 (by decide)
  have h2 : (2 : Nat) * 2 ^ 256 ≤ 2 ^ 256 * 2 ^ 64 := by
    rw [Nat.mul_comm 2 (2 ^ 256)]
    exact Nat.mul_le_mul_left _ (by decide : 2 ≤ 2 ^ 64)
  rw [pow2_256_mul_64] at h2
  exact Nat.lt_of_lt_of_le h1 h2

private theorem mid_p256_lt_pow384 : 2 ^ 128 * p256 < 2 ^ (64 * 6) := by
  have h1 : 2 ^ 128 * p256 < 2 ^ 128 * 2 ^ 256 :=
    Nat.mul_lt_mul_of_pos_left p256_lt_pow256 (by decide)
  rw [Nat.mul_comm, pow2_256_mul_128] at h1
  exact h1

theorem twoStepsP256Red6K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x y a2 a3 a4 a5 : Arg Val i64)
    (hbound : limbsArg [x, y, a2, a3, a4, a5] ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1))
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ u5, u5.length = 5 →
      (∃ q, 2 ^ 128 * limbsArg u5 = limbsArg [x, y, a2, a3, a4, a5] + q * p256) →
      limbsArg u5 < 2 * p256 →
      wp Γ Q X (k u5) m) :
    wp Γ Q X (twoStepsP256Red6K x y a2 a3 a4 a5 k) m := by
  unfold twoStepsP256Red6K
  refine twoStepsP256SetupK_spec x y _ fun xp h0c xt h0 c0 hmul hadd hh0c => ?_
  refine productScanK_spec [a2, a3, a4, a5]
    [.shl32 xp, .mul x (.imm p256_3), .mul xp (.imm p256_3), .zero]
    h0c (.imm false) (.imm false) _ fun zs top c1 c2 hlen hscan => ?_
  have htake : ([a2, a3, a4, a5] : List (Arg Val i64)).take 4 = [a2, a3, a4, a5] := rfl
  have hfalse : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hp3 : (Arg.imm p256_3 : Arg Val i64).val.toNat = p256_3.toNat := rfl
  have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  have hxs_split : limbsArg [x, y, a2, a3, a4, a5] =
      x.val.toNat + 2 ^ 64 * y.val.toNat + 2 ^ 128 * limbsArg [a2, a3, a4, a5] := by
    simp only [limbsArg_cons, limbsArg_nil]; grind
  let z_full := limbsArg (zs ++ [top]) + (c1.val.toNat + c2.val.toNat) * 2 ^ (64 * 5)
  have hz_eq : z_full = limbsArg [a2, a3, a4, a5] + (h0.toNat + c0.toNat) +
      2 ^ 32 * xp.val.toNat + 2 ^ 64 * (x.val.toNat * p256_3.toNat) +
      2 ^ 128 * (xp.val.toNat * p256_3.toNat) := by
    dsimp only [z_full]
    simp only [List.length_cons, List.length_nil] at hscan
    rw [htake, hfalse, hh0c] at hscan
    simp only [evalPairs, ProdPair.val, hp3, Nat.add_zero, Nat.mul_zero] at hscan
    have hpow : (64 * (0 + 1 + 1 + 1 + 1 + 1) : Nat) = 64 * 5 := rfl
    rw [hpow] at hscan
    rw [hscan]; grind
  have hid := two_steps_p256_identity hxs_split hmul hadd hz_eq
  have hlt_2p : z_full < 2 * p256 := (two_steps_p256_bounds x.val.isLt xp.val.isLt hid).1 hbound
  have hdrop : limbsArg (zs ++ [top]) = z_full :=
    drop_high_carry (k := c1.val.toNat + c2.val.toNat) (B := 2 ^ (64 * 5))
      (s := limbsArg (zs ++ [top])) (rhs := z_full)
      (by dsimp only [z_full]; exact Nat.add_comm _ _) (Nat.lt_trans hlt_2p two_p256_lt_pow320)
  rw [← hdrop] at hid hlt_2p
  exact hk (zs ++ [top]) (by simp [hlen]) ⟨x.val.toNat + 2 ^ 64 * xp.val.toNat, hid⟩ hlt_2p

theorem twoStepsP256Red8K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (s0 s1 s2 s3 s4 s5 s6 s7 : Arg Val i64)
    (hbound : limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] ≤
      (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223))
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ u6, u6.length = 6 →
      (∃ q, 2 ^ 128 * limbsArg u6 = limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] + q * p256) →
      limbsArg u6 < 2 ^ 128 * p256 →
      wp Γ Q X (k u6) m) :
    wp Γ Q X (twoStepsP256Red8K s0 s1 s2 s3 s4 s5 s6 s7 k) m := by
  unfold twoStepsP256Red8K
  refine twoStepsP256SetupK_spec s0 s1 _ fun xp h0c xt h0 c0 hmul hadd hh0c => ?_
  refine productScanRawK_spec [s2, s3, s4, s5, s6, s7]
    [.shl32 xp, .mul s0 (.imm p256_3), .mul xp (.imm p256_3), .zero, .zero, .zero]
    h0c (.imm false) (.imm false) _ fun zs h' c' o' hlen hscan => ?_
  have htake : ([s2, s3, s4, s5, s6, s7] : List (Arg Val i64)).take 6 =
      [s2, s3, s4, s5, s6, s7] := rfl
  have hfalse : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hp3 : (Arg.imm p256_3 : Arg Val i64).val.toNat = p256_3.toNat := rfl
  have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  have hxs_split : limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] =
      s0.val.toNat + 2 ^ 64 * s1.val.toNat + 2 ^ 128 * limbsArg [s2, s3, s4, s5, s6, s7] := by
    simp only [limbsArg_cons, limbsArg_nil]; grind
  let z_full := limbsArg zs + (h'.val.toNat + c'.val.toNat + o'.val.toNat) * 2 ^ (64 * 6)
  have hz_eq : z_full = limbsArg [s2, s3, s4, s5, s6, s7] + (h0.toNat + c0.toNat) +
      2 ^ 32 * xp.val.toNat + 2 ^ 64 * (s0.val.toNat * p256_3.toNat) +
      2 ^ 128 * (xp.val.toNat * p256_3.toNat) := by
    dsimp only [z_full]
    simp only [List.length_cons, List.length_nil] at hscan
    rw [htake, hfalse, hh0c] at hscan
    simp only [evalPairs, ProdPair.val, hp3, Nat.add_zero, Nat.mul_zero] at hscan
    have hpow : (64 * (0 + 1 + 1 + 1 + 1 + 1 + 1) : Nat) = 64 * 6 := rfl
    rw [hpow] at hscan
    rw [hscan]; grind
  have hid := two_steps_p256_identity hxs_split hmul hadd hz_eq
  have hlt_mid : z_full < 2 ^ 128 * p256 :=
    (two_steps_p256_bounds s0.val.isLt xp.val.isLt hid).2 hbound
  have hdrop : limbsArg zs = z_full :=
    drop_high_carry (k := h'.val.toNat + c'.val.toNat + o'.val.toNat) (B := 2 ^ (64 * 6))
      (s := limbsArg zs) (rhs := z_full)
      (by dsimp only [z_full]; exact Nat.add_comm _ _) (Nat.lt_trans hlt_mid mid_p256_lt_pow384)
  rw [← hdrop] at hid hlt_mid
  exact hk zs hlen ⟨s0.val.toNat + 2 ^ 64 * xp.val.toNat, hid⟩ hlt_mid

theorem mul2x4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 y0 y1 y2 y3 : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 →
      Expr Val Cont rs)
    (hk : ∀ r0 r1 a2 a3 a4 a5,
      limbsArg [r0, r1, a2, a3, a4, a5] = limbsArg [x0, x1] * limbsArg [y0, y1, y2, y3] →
      wp Γ Q X (k r0 r1 a2 a3 a4 a5) m) :
    wp Γ Q X (mul2x4K x0 x1 y0 y1 y2 y3 k) m := by
  unfold mul2x4K
  refine productScanK_spec [] [.mul y0 x0, .mul y1 x0, .mul y2 x0, .mul y3 x0]
    (.imm 0#64) (.imm false) (.imm false) _ fun row0 t4 c01 c02 hlen0 hscan0 => ?_
  obtain ⟨r0, t1, t2, t3, rfl⟩ := list4_arg_eq hlen0
  have h0_zero : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  have hf_zero : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hpow5 : (64 * (0 + 1 + 1 + 1 + 1 + 1) : Nat) = 64 * 5 := rfl
  have hrow0_rhs :
      (c01.val.toNat + c02.val.toNat) * 2 ^ (64 * 5) + limbsArg [r0, t1, t2, t3, t4] =
      limbsArg [y0, y1, y2, y3] * x0.val.toNat := by
    simp only [List.length_cons, List.length_nil, List.take_nil, limbsArg_nil,
      evalPairs, ProdPair.val, List.cons_append, List.nil_append, h0_zero, hf_zero,
      hpow5] at hscan0
    rw [Nat.add_comm, hscan0]
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hrow0_lt : limbsArg [y0, y1, y2, y3] * x0.val.toNat < 2 ^ (64 * 5) := by
    rw [← pow2_256_mul_64]
    exact Nat.mul_lt_mul_of_lt_of_lt (limbsArg4_lt y0 y1 y2 y3) x0.val.isLt
  have hrow0_eq : limbsArg [r0, t1, t2, t3, t4] = limbsArg [y0, y1, y2, y3] * x0.val.toNat :=
    drop_high_carry hrow0_rhs hrow0_lt
  refine productScanK_spec [t1, t2, t3, t4] [.mul y0 x1, .mul y1 x1, .mul y2 x1, .mul y3 x1]
    (.imm 0#64) (.imm false) (.imm false) _ fun row1 a5 c11 c12 hlen1 hscan1 => ?_
  obtain ⟨r1, a2, a3, a4, rfl⟩ := list4_arg_eq hlen1
  have htake4 : ([t1, t2, t3, t4] : List (Arg Val i64)).take 4 = [t1, t2, t3, t4] := rfl
  have hrow1_rhs :
      (c11.val.toNat + c12.val.toNat) * 2 ^ (64 * 5) + limbsArg [r1, a2, a3, a4, a5] =
      limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat := by
    simp only [List.length_cons, List.length_nil, htake4, evalPairs, ProdPair.val,
      List.cons_append, List.nil_append, h0_zero, hf_zero, hpow5] at hscan1
    rw [Nat.add_comm, hscan1]
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hrow1_lt :
      limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat < 2 ^ (64 * 5) := by
    have ht : limbsArg [t1, t2, t3, t4] < 2 ^ 256 := limbsArg4_lt t1 t2 t3 t4
    have hy : limbsArg [y0, y1, y2, y3] < 2 ^ 256 := limbsArg4_lt y0 y1 y2 y3
    have hmul : limbsArg [y0, y1, y2, y3] * x1.val.toNat ≤ 2 ^ 256 * x1.val.toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hy)
    have hsum : limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat <
        2 ^ 256 * (x1.val.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 ^ 256 * x1.val.toNat)]
      exact Nat.add_lt_add_of_lt_of_le ht hmul
    have hx1 : x1.val.toNat + 1 ≤ 2 ^ 64 := x1.val.isLt
    rw [← pow2_256_mul_64]
    exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_left _ hx1)
  have hrow1_eq : limbsArg [r1, a2, a3, a4, a5] =
      limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat :=
    drop_high_carry hrow1_rhs hrow1_lt
  refine hk r0 r1 a2 a3 a4 a5 ?_
  simp only [limbsArg_cons, limbsArg_nil] at hrow0_eq hrow1_eq ⊢
  grind

theorem addMul2x4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 : Arg Val i64)
    (hu : limbsArg [u0, u1, u2, u3, u4] < 2 * p256)
    (hy : limbsArg [y0, y1, y2, y3] < p256)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 →
      Expr Val Cont rs)
    (hk : ∀ v0 v1 b2 b3 b4 b5,
      limbsArg [v0, v1, b2, b3, b4, b5] =
        limbsArg [u0, u1, u2, u3, u4] + limbsArg [x2, x3] * limbsArg [y0, y1, y2, y3] →
      wp Γ Q X (k v0 v1 b2 b3 b4 b5) m) :
    wp Γ Q X (addMul2x4K u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 k) m := by
  unfold addMul2x4K
  refine productScanRawK_spec [u0, u1, u2, u3, u4]
    [.mul y0 x2, .mul y1 x2, .mul y2 x2, .mul y3 x2, .zero]
    (.imm 0#64) (.imm false) (.imm false) _ fun row2 h2 c2 o2 hlen2 hscan2 => ?_
  obtain ⟨v0, q1, q2, q3, q4, rfl⟩ := list5_arg_eq hlen2
  have h0_zero : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  have hf_zero : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hpow5 : (64 * (0 + 1 + 1 + 1 + 1 + 1) : Nat) = 64 * 5 := rfl
  have htake5 : ([u0, u1, u2, u3, u4] : List (Arg Val i64)).take 5 = [u0, u1, u2, u3, u4] := rfl
  have hrow2_rhs :
      (h2.val.toNat + c2.val.toNat + o2.val.toNat) * 2 ^ (64 * 5) +
        limbsArg [v0, q1, q2, q3, q4] =
      limbsArg [u0, u1, u2, u3, u4] + limbsArg [y0, y1, y2, y3] * x2.val.toNat := by
    simp only [List.length_cons, List.length_nil, htake5, evalPairs, ProdPair.val,
      h0_zero, hf_zero, hpow5] at hscan2
    rw [Nat.add_comm, hscan2]
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hrow2_lt : limbsArg [u0, u1, u2, u3, u4] + limbsArg [y0, y1, y2, y3] * x2.val.toNat <
      2 ^ (64 * 5) := by
    have hmul : limbsArg [y0, y1, y2, y3] * x2.val.toNat ≤ p256 * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_of_lt hy) (Nat.le_pred_of_lt x2.val.isLt)
    have hsum : limbsArg [u0, u1, u2, u3, u4] + limbsArg [y0, y1, y2, y3] * x2.val.toNat <
        p256 * (2 ^ 64 + 1) := by
      have h1 := Nat.add_lt_add_of_lt_of_le hu hmul
      have h2 : 2 * p256 + p256 * (2 ^ 64 - 1) = p256 * (2 ^ 64 + 1) := by
        rw [Nat.mul_comm 2 p256, ← Nat.mul_add]
      rwa [h2] at h1
    have hgap : p256 * (2 ^ 64 + 1) ≤ 2 ^ 256 * 2 ^ 64 := by
      have hp1 : p256 ≤ 2 ^ 256 - 2 ^ 223 := Nat.le_of_lt p256_lt_sqr_bound
      have hle := Nat.mul_le_mul_right (2 ^ 64 + 1) hp1
      have hnum : (2 ^ 256 - 2 ^ 223) * (2 ^ 64 + 1) ≤ 2 ^ 256 * 2 ^ 64 := by
        have hsub : 2 ^ 256 - 2 ^ 223 = (2 ^ 33 - 1) * 2 ^ 223 := by
          rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
        have h256 : (2 : Nat) ^ 256 = 2 ^ 33 * 2 ^ 223 := by rw [← Nat.pow_add]
        rw [hsub, h256, Nat.mul_right_comm (2 ^ 33 - 1) (2 ^ 223),
            Nat.mul_right_comm (2 ^ 33) (2 ^ 223)]
        exact Nat.mul_le_mul_right _ (by decide : (2 ^ 33 - 1) * (2 ^ 64 + 1) ≤ 2 ^ 33 * 2 ^ 64)
      exact Nat.le_trans hle hnum
    rw [pow2_256_mul_64] at hgap
    exact Nat.lt_of_lt_of_le hsum hgap
  have hrow2_eq : limbsArg [v0, q1, q2, q3, q4] =
      limbsArg [u0, u1, u2, u3, u4] + limbsArg [y0, y1, y2, y3] * x2.val.toNat :=
    drop_high_carry hrow2_rhs hrow2_lt
  refine productScanK_spec [q1, q2, q3, q4] [.mul y0 x3, .mul y1 x3, .mul y2 x3, .mul y3 x3]
    (.imm 0#64) (.imm false) (.imm false) _ fun row3 b5 c31 c32 hlen3 hscan3 => ?_
  obtain ⟨v1, b2, b3, b4, rfl⟩ := list4_arg_eq hlen3
  have htake4 : ([q1, q2, q3, q4] : List (Arg Val i64)).take 4 = [q1, q2, q3, q4] := rfl
  have hrow3_rhs :
      (c31.val.toNat + c32.val.toNat) * 2 ^ (64 * 5) + limbsArg [v1, b2, b3, b4, b5] =
      limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat := by
    simp only [List.length_cons, List.length_nil, htake4, evalPairs, ProdPair.val,
      List.cons_append, List.nil_append, h0_zero, hf_zero, hpow5] at hscan3
    rw [Nat.add_comm, hscan3]
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hrow3_lt : limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat <
      2 ^ (64 * 5) := by
    have hq : limbsArg [q1, q2, q3, q4] < 2 ^ 256 := limbsArg4_lt q1 q2 q3 q4
    have hy' : limbsArg [y0, y1, y2, y3] < 2 ^ 256 := Nat.lt_trans hy p256_lt_pow256
    have hmul : limbsArg [y0, y1, y2, y3] * x3.val.toNat ≤ 2 ^ 256 * x3.val.toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hy')
    have hsum : limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat <
        2 ^ 256 * (x3.val.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 ^ 256 * x3.val.toNat)]
      exact Nat.add_lt_add_of_lt_of_le hq hmul
    rw [← pow2_256_mul_64]
    exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_left _ x3.val.isLt)
  have hrow3_eq : limbsArg [v1, b2, b3, b4, b5] =
      limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat :=
    drop_high_carry hrow3_rhs hrow3_lt
  refine hk v0 v1 b2 b3 b4 b5 ?_
  simp only [limbsArg_cons, limbsArg_nil] at hrow2_eq hrow3_eq ⊢
  grind

theorem condSubP256K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w5 : List (Arg Val i64)) (hlen : w5.length = 5) (hlt : limbsArg w5 < 2 * p256)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ out4, out4.length = 4 →
      limbsArg out4 < p256 →
      limbsArg out4 % p256 = limbsArg w5 % p256 →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (condSubP256K w5 k) m := by
  unfold condSubP256K
  have h256 : p256 < 2 ^ (64 * 4) := p256_lt_pow256
  have hsub_lt : limbsArg w5 < p256 + 2 ^ (64 * 4) := by
    have h1 : 2 * p256 ≤ p256 + 2 ^ (64 * 4) := by
      rw [Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_of_lt h256) p256
    exact Nat.lt_of_lt_of_le hlt h1
  refine condSubK_spec 4 w5 [.imm p256_0, .imm p256_1, .imm p256_2, .imm p256_3, .imm 0#64]
    (by omega) (by simp [hlen]) (by rw [limbsArg_p256_5]; exact h256)
    (by rw [limbsArg_p256_5]; exact hsub_lt) k fun out4 hout hval => ?_
  rw [limbsArg_p256_5] at hval
  refine hk out4 hout ?_ ?_
  · split at hval
    · rename_i hltp; rwa [hval]
    · rename_i hge; rw [hval]
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (by rwa [← Nat.two_mul])
  · split at hval
    · rw [hval]
    · rename_i hge
      have hge' : p256 ≤ limbsArg w5 := Nat.le_of_not_lt hge
      have heq : limbsArg w5 = limbsArg out4 + p256 := by
        rw [hval, Nat.sub_add_cancel hge']
      rw [heq, Nat.add_mod_right]

theorem p256MulCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 y0 y1 y2 y3 : Arg Val i64)
    (hx : limbsArg [x0, x1, x2, x3] < p256) (hy : limbsArg [y0, y1, y2, y3] < p256)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3,
      limbsArg [z0, z1, z2, z3] =
        p256MontMul (limbsArg [x0, x1, x2, x3]) (limbsArg [y0, y1, y2, y3]) →
      (p256R * limbsArg [z0, z1, z2, z3]) % p256 =
        (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % p256 →
      limbsArg [z0, z1, z2, z3] < p256 →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256MulCoreK x0 x1 x2 x3 y0 y1 y2 y3 k) m := by
  unfold p256MulCoreK
  refine mul2x4K_spec x0 x1 y0 y1 y2 y3 _ fun r0 r1 a2 a3 a4 a5 hm1 => ?_
  have hb1 : limbsArg [r0, r1, a2, a3, a4, a5] ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    rw [hm1]
    have hlo : limbsArg [x0, x1] ≤ 2 ^ 128 - 1 := Nat.le_pred_of_lt (limbsArg2_lt x0 x1)
    have hy' : limbsArg [y0, y1, y2, y3] ≤ p256 + 2 ^ 129 - 2 ^ 97 :=
      Nat.le_trans (Nat.le_of_lt hy) (by decide : p256 ≤ p256 + 2 ^ 129 - 2 ^ 97)
    have := Nat.mul_le_mul hlo hy'
    rwa [Nat.mul_comm (p256 + 2 ^ 129 - 2 ^ 97)]
  refine twoStepsP256Red6K_spec r0 r1 a2 a3 a4 a5 hb1 _ fun u5 hu5len ⟨q1, hq1⟩ hu5lt => ?_
  obtain ⟨u0, u1, u2, u3, u4, rfl⟩ := list5_arg_eq hu5len
  refine addMul2x4K_spec u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 hu5lt hy _
    fun v0 v1 b2 b3 b4 b5 hm2 => ?_
  have hx_split : limbsArg [x0, x1, x2, x3] =
      limbsArg [x0, x1] + 2 ^ 128 * limbsArg [x2, x3] := by
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hxhi_le : limbsArg [x2, x3] ≤ 2 ^ 128 - 2 ^ 96 + 2 ^ 64 := by
    have hdiv : p256 ≤ 2 ^ 128 * (2 ^ 128 - 2 ^ 96 + 2 ^ 64 + 1) := by decide
    have h1 : 2 ^ 128 * limbsArg [x2, x3] < 2 ^ 128 * (2 ^ 128 - 2 ^ 96 + 2 ^ 64 + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by rw [hx_split]; exact Nat.le_add_left _ _) hx) hdiv
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h1)
  have hb2 : limbsArg [v0, v1, b2, b3, b4, b5] ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    rw [hm2]
    have hprod : limbsArg [x2, x3] * limbsArg [y0, y1, y2, y3] ≤
        (2 ^ 128 - 2 ^ 96 + 2 ^ 64) * (p256 - 1) :=
      Nat.mul_le_mul hxhi_le (Nat.le_pred_of_lt hy)
    have hconst : 2 * p256 + (2 ^ 128 - 2 ^ 96 + 2 ^ 64) * (p256 - 1) ≤
        (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by decide
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hu5lt) hprod) hconst
  refine twoStepsP256Red6K_spec v0 v1 b2 b3 b4 b5 hb2 _ fun w5 hw5len ⟨q2, hq2⟩ hw5lt => ?_
  refine condSubP256K_spec w5 hw5len hw5lt _ fun out4 hout4 hlt4 hmod4 => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_arg_eq hout4
  have hcong_w5 : (p256R * limbsArg w5) % p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % p256 := by
    have hR : p256R = 2 ^ 128 * 2 ^ 128 := by decide
    have h256_eq : p256R * limbsArg w5 =
        limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3] +
          (q1 + 2 ^ 128 * q2) * p256 := by
      rw [hR, Nat.mul_assoc, hq2, hm2, Nat.mul_add, Nat.mul_add, hq1, hm1]
      grind
    rw [h256_eq, Nat.add_mul_mod_self_right]
  have hcong_z : (p256R * limbsArg [z0, z1, z2, z3]) % p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % p256 := by
    calc (p256R * limbsArg [z0, z1, z2, z3]) % p256
        = (p256R * (limbsArg [z0, z1, z2, z3] % p256)) % p256 := by rw [Nat.mul_mod_mod]
      _ = (p256R * (limbsArg w5 % p256)) % p256 := by rw [hmod4]
      _ = (p256R * limbsArg w5) % p256 := by rw [Nat.mul_mod_mod]
      _ = (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % p256 := hcong_w5
  exact hk z0 z1 z2 z3 (mont_eq_of_cong hlt4 hcong_z) hcong_z hlt4

private theorem sqr4_offdiag_poly_lt {B : Nat} (hB : 4 ≤ B) :
    let M := (B - 1) * (B - 1)
    M + B * (M + B * (M + M + B * (M + B * M))) < B ^ 6 := by
  intro M
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  have hM : M = k * k := by simp [M]
  have hid : M + (k + 1) * (M + (k + 1) * (M + M + (k + 1) * (M + (k + 1) * M))) +
      (k + 1) ^ 5 + 2 * (k + 1) ^ 3 + (k + 1) =
      (k + 1) ^ 6 + (k + 1) ^ 4 + (k + 1) ^ 2 + 1 := by
    rw [hM]
    have hp2 : (k + 1) ^ 2 = (k + 1) * (k + 1) := by rw [Nat.pow_succ, Nat.pow_one]
    have hp3 : (k + 1) ^ 3 = (k + 1) ^ 2 * (k + 1) := Nat.pow_succ _ 2
    have hp4 : (k + 1) ^ 4 = (k + 1) ^ 3 * (k + 1) := Nat.pow_succ _ 3
    have hp5 : (k + 1) ^ 5 = (k + 1) ^ 4 * (k + 1) := Nat.pow_succ _ 4
    have hp6 : (k + 1) ^ 6 = (k + 1) ^ 5 * (k + 1) := Nat.pow_succ _ 5
    grind
  have hB2_le : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB4_lt : (k + 1) ^ 4 + (k + 1) ^ 2 + 1 < (k + 1) ^ 5 := by
    have h1 : 4 * (k + 1) ^ 4 ≤ (k + 1) * (k + 1) ^ 4 := Nat.mul_le_mul_right _ hB
    have h2 : (k + 1) * (k + 1) ^ 4 = (k + 1) ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have h3 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
    omega
  omega

private theorem sqr4_offdiag_combine {B x0 x1 x2 x3 l12 h12 : Nat}
    (hm12 : h12 * B + l12 = x1 * x2) :
    0 + B * (0 + B * (l12 + B * (h12 + B * 0))) + 0 + 0 + 0 +
      (x0 * x1 + B * (x0 * x2 + B * (x0 * x3 + B * (x1 * x3 + B * (x2 * x3 + B * 0))))) =
    x0 * x1 + B * (x0 * x2 + B * (x0 * x3 + x1 * x2 + B * (x1 * x3 + B * (x2 * x3)))) := by
  grind

private theorem sqr4_alg_id {B x0 x1 x2 x3 : Nat} :
    let U := x0 * x1 + B * (x0 * x2 + B * (x0 * x3 + x1 * x2 + B * (x1 * x3 + B * (x2 * x3))))
    B * (2 * U) + (x0 * x0 + B * B * (x1 * x1 + B * B * (x2 * x2 + B * B * (x3 * x3)))) =
      (x0 + B * (x1 + B * (x2 + B * x3))) * (x0 + B * (x1 + B * (x2 + B * x3))) := by
  intro U; dsimp only [U]; grind

theorem sqr4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 →
         Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ s0 s1 s2 s3 s4 s5 s6 s7,
      limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] =
        limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] →
      wp Γ Q X (k s0 s1 s2 s3 s4 s5 s6 s7) m) :
    wp Γ Q X (sqr4K x0 x1 x2 x3 k) m := by
  unfold sqr4K
  refine wp_umulw_mk x1 x2 _ fun l12 h12 hm12 => ?_
  refine productScanK_spec [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64]
    [.mul x0 x1, .mul x0 x2, .mul x0 x3, .mul x1 x3, .mul x2 x3]
    (.imm 0#64) (.imm false) (.imm false) _ fun off5 o6 c1 c2 hlen5 hscan => ?_
  have h0_zero : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  have hf_zero : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hl12' : (Arg.var l12 : Arg Val i64).val.toNat = l12.toNat := rfl
  have hh12' : (Arg.var h12 : Arg Val i64).val.toNat = h12.toNat := rfl
  have htake5 :
      ([.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64] : List (Arg Val i64)).take 5 =
      [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64] := rfl
  have hpow6 : (64 * (0 + 1 + 1 + 1 + 1 + 1 + 1) : Nat) = 64 * 6 := rfl
  let B : Nat := 2 ^ 64
  let U : Nat := x0.val.toNat * x1.val.toNat +
      B * (x0.val.toNat * x2.val.toNat +
        B * (x0.val.toNat * x3.val.toNat + x1.val.toNat * x2.val.toNat +
          B * (x1.val.toNat * x3.val.toNat + B * (x2.val.toNat * x3.val.toNat))))
  have hoff_rhs :
      (c1.val.toNat + c2.val.toNat) * 2 ^ (64 * 6) + limbsArg (off5 ++ [o6]) = U := by
    simp only [List.length_cons, List.length_nil, htake5, h0_zero, hf_zero,
      evalPairs, ProdPair.val, hpow6] at hscan
    simp only [limbsArg_cons, limbsArg_nil, h0_zero, hl12', hh12'] at hscan
    rw [Nat.add_comm, hscan]
    exact sqr4_offdiag_combine (B := B) hm12
  have hU_lt : U < 2 ^ (64 * 6) := by
    have h0 : x0.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x0.val.isLt
    have h1 : x1.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x1.val.isLt
    have h2 : x2.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x2.val.isLt
    have h3 : x3.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x3.val.isLt
    let M : Nat := (B - 1) * (B - 1)
    have hle1 : U ≤ M + B * (M + B * (M + M + B * (M + B * M))) := by
      dsimp only [U, M]
      exact Nat.add_le_add (Nat.mul_le_mul h0 h1) (Nat.mul_le_mul_left B
        (Nat.add_le_add (Nat.mul_le_mul h0 h2) (Nat.mul_le_mul_left B
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 h3) (Nat.mul_le_mul h1 h2))
            (Nat.mul_le_mul_left B
              (Nat.add_le_add (Nat.mul_le_mul h1 h3)
                (Nat.mul_le_mul_left B (Nat.mul_le_mul h2 h3))))))))
    have hB_eq : B ^ 6 = 2 ^ (64 * 6) := (Nat.pow_mul 2 64 6).symm
    rw [← hB_eq]
    exact Nat.lt_of_le_of_lt hle1 (sqr4_offdiag_poly_lt (by dsimp only [B]; decide))
  have hoff_eq : limbsArg (off5 ++ [o6]) = U := drop_high_carry hoff_rhs hU_lt
  have hoff6_len : (off5 ++ [o6]).length = 6 := by simp [hlen5]
  refine addK_spec (off5 ++ [o6]) (off5 ++ [o6]) _ fun dbl6 c6 hdbl_len hdbl => ?_
  have htake6 : (off5 ++ [o6]).take (off5 ++ [o6]).length = off5 ++ [o6] :=
    List.take_of_length_le (Nat.le_refl _)
  rw [htake6, hoff6_len, hoff_eq] at hdbl
  refine wp_ofBool_toNat (by decide : 0 < 64) c6 _ fun d7 hd7 => ?_
  dsimp only
  apply addDiagonalK_spec
  intro s8 co hs8_len hs8
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := list8_arg_eq hs8_len
  have hacc_len : (Arg.imm 0#64 :: (dbl6 ++ [.var d7]) : List (Arg Val i64)).length = 8 := by
    simp [hdbl_len, hoff6_len]
  have hacc_take : (Arg.imm 0#64 :: (dbl6 ++ [.var d7]) : List (Arg Val i64)).take 8 =
      .imm 0#64 :: (dbl6 ++ [.var d7]) := List.take_of_length_le (by omega)
  have hacc_val : limbsArg (.imm 0#64 :: (dbl6 ++ [.var d7])) = 2 ^ 64 * (2 * U) := by
    rw [limbsArg_cons, h0_zero, Nat.zero_add, limbsArg_eq_limbsVal, List.map_append,
        limbsVal_append, List.length_map, hdbl_len, hoff6_len, ← limbsArg_eq_limbsVal]
    simp only [List.map_cons, List.map_nil, limbsVal_cons, limbsVal_nil, Nat.mul_zero,
      Nat.add_zero]
    have hd7' : (Arg.var d7 : Arg Val i64).val.toNat = c6.val.toNat := hd7
    rw [hd7', Nat.mul_comm (2 ^ (64 * 6)), Nat.add_comm (limbsArg dbl6), hdbl, ← Nat.two_mul]
  have hsq_id : 2 ^ 64 * (2 * U) + diagVal [x0, x1, x2, x3] =
      limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] := by
    have hB2 : (2 : Nat) ^ 128 = B * B := by decide
    simp only [diagVal, limbsArg_cons, limbsArg_nil, Nat.mul_zero, Nat.add_zero, hB2]
    exact sqr4_alg_id (B := B)
  have hsq_lt : limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] < 2 ^ (128 * 4) := by
    have hx := limbsArg4_lt x0 x1 x2 x3
    rw [← pow2_256_mul_256]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hx
  simp only [List.length_cons, List.length_nil] at hs8
  rw [show 2 * (0 + 1 + 1 + 1 + 1) = 8 from rfl, hacc_take, hacc_val, hf_zero, Nat.add_zero,
      hsq_id, show (128 * (0 + 1 + 1 + 1 + 1) : Nat) = 128 * 4 from rfl] at hs8
  exact hk s0 s1 s2 s3 s4 s5 s6 s7 (drop_high_carry hs8 hsq_lt)

theorem p256SqrCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : Arg Val i64)
    (hx : limbsArg [x0, x1, x2, x3] < p256)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3,
      limbsArg [z0, z1, z2, z3] = p256MontSqr (limbsArg [x0, x1, x2, x3]) →
      (p256R * limbsArg [z0, z1, z2, z3]) % p256 =
        (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % p256 →
      limbsArg [z0, z1, z2, z3] < p256 →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256SqrCoreK x0 x1 x2 x3 k) m := by
  unfold p256SqrCoreK
  refine sqr4K_spec x0 x1 x2 x3 _ fun s0 s1 s2 s3 s4 s5 s6 s7 hsq => ?_
  have hb1 : limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] ≤
      (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) := by
    rw [hsq]
    have hx' : limbsArg [x0, x1, x2, x3] ≤ 2 ^ 256 - 2 ^ 223 :=
      Nat.le_of_lt (Nat.lt_trans hx p256_lt_sqr_bound)
    exact Nat.mul_le_mul hx' hx'
  refine twoStepsP256Red8K_spec s0 s1 s2 s3 s4 s5 s6 s7 hb1 _
    fun u6 hu6len ⟨q1, hq1⟩ hu6lt => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, rfl⟩ := list6_arg_eq hu6len
  have hb2 : limbsArg [u0, u1, u2, u3, u4, u5] ≤
      (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    have hconst : 2 ^ 128 * p256 ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by decide
    omega
  refine twoStepsP256Red6K_spec u0 u1 u2 u3 u4 u5 hb2 _ fun w5 hw5len ⟨q2, hq2⟩ hw5lt => ?_
  refine condSubP256K_spec w5 hw5len hw5lt _ fun out4 hout4 hlt4 hmod4 => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_arg_eq hout4
  have hcong_w5 : (p256R * limbsArg w5) % p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % p256 := by
    have hR : p256R = 2 ^ 128 * 2 ^ 128 := by decide
    have h256_eq : p256R * limbsArg w5 =
        limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] +
          (q1 + 2 ^ 128 * q2) * p256 := by
      rw [hR, Nat.mul_assoc, hq2, Nat.mul_add, hq1, hsq]
      grind
    rw [h256_eq, Nat.add_mul_mod_self_right]
  have hcong_z : (p256R * limbsArg [z0, z1, z2, z3]) % p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % p256 := by
    calc (p256R * limbsArg [z0, z1, z2, z3]) % p256
        = (p256R * (limbsArg [z0, z1, z2, z3] % p256)) % p256 := by rw [Nat.mul_mod_mod]
      _ = (p256R * (limbsArg w5 % p256)) % p256 := by rw [hmod4]
      _ = (p256R * limbsArg w5) % p256 := by rw [Nat.mul_mod_mod]
      _ = (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % p256 := hcong_w5
  exact hk z0 z1 z2 z3 (mont_eq_of_cong hlt4 hcong_z) hcong_z hlt4

/-! ## 6. Memory Wrapper Proofs (Disjoint + ALL In-Place Aliasing Cases!) & `ModuleOk` -/

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

theorem store4ArgK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {old : List (BitVec 64)} {x0 x1 x2 x3 : Arg Val i64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hlen : old.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0.val, x1.val, x2.val, x3.val] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (store4ArgK p x0 x1 x2 x3 k) m := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hlen
  unfold store4ArgK; t_wp_unfold
  obtain ⟨h0, hm⟩ := store_array64 x0.val (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1.val (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2.val (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3.val (i := 3) (by simp) hm
  exact ⟨h0, h1, h2, h3, hk _ (by simpa using hm)⟩

private theorem limbsArg4_var (a0 a1 a2 a3 : BitVec 64) :
    limbsArg [.var a0, .var a1, .var a2, .var a3] = limbsVal [a0, a1, a2, a3] := rfl

private theorem limbsArg4_eq_val (z0 z1 z2 z3 : Arg Val i64) :
    limbsArg [z0, z1, z2, z3] = limbsVal [z0.val, z1.val, z2.val, z3.val] := rfl

/-- Disjoint-buffer correctness of `p256_mul(out, pa, pb)`. -/
theorem p256Mul_correct (Γ : Env) :
    ∀ args m Q X, p256MulSpec args m Q X → Func.spec Γ p256Mul args m Q X := by
  rintro ⟨out, pa, pb, ⟨⟩⟩ m Q X ⟨as, bs, out0, R, has, hbs, hout, hAlt, hBlt, hm, hQ⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.spec, Func.wp, p256Mul]
  refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_spec b0 b1 b2 b3 (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
    (.var b0) (.var b1) (.var b2) (.var b3) hAlt hBlt _ fun z0 z1 z2 z3 hmont hcong hlt => ?_
  refine store4ArgK_spec hout (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hcong hlt (sep_ac hm')

/-- In-place aliasing correctness of `p256_mul(out, out, pb)` (`out = pa`). -/
theorem p256Mul_alias_left (Γ : Env) (out pb : BitVec 64)
    (as bs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hbs : bs.length = 4)
    (hAlt : limbsVal as < p256) (hBlt : limbsVal bs < p256)
    (hm : (array64 out as ⋆ array64 pb bs ⋆ R) m)
    (hQ : ∀ rs m', rs.length = 4 →
      limbsVal rs = p256MontMul (limbsVal as) (limbsVal bs) →
      limbsVal rs < p256 → (array64 out rs ⋆ array64 pb bs ⋆ R) m' → Q () m') :
    Func.spec Γ p256Mul (out, out, pb, ()) m Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.spec, Func.wp, p256Mul]
  refine load4K_spec a0 a1 a2 a3 (R := array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_spec b0 b1 b2 b3 (R := array64 out _ ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
    (.var b0) (.var b1) (.var b2) (.var b3) hAlt hBlt _ fun z0 z1 z2 z3 hmont _ hlt => ?_
  refine store4ArgK_spec (old := [a0, a1, a2, a3]) rfl (R := array64 pb _ ⋆ R)
    (sep_ac hm) fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hlt (sep_ac hm')

/-- In-place aliasing correctness of `p256_mul(out, pa, out)` (`out = pb`). -/
theorem p256Mul_alias_right (Γ : Env) (out pa : BitVec 64)
    (as bs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hbs : bs.length = 4)
    (hAlt : limbsVal as < p256) (hBlt : limbsVal bs < p256)
    (hm : (array64 pa as ⋆ array64 out bs ⋆ R) m)
    (hQ : ∀ rs m', rs.length = 4 →
      limbsVal rs = p256MontMul (limbsVal as) (limbsVal bs) →
      limbsVal rs < p256 → (array64 pa as ⋆ array64 out rs ⋆ R) m' → Q () m') :
    Func.spec Γ p256Mul (out, pa, out, ()) m Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.spec, Func.wp, p256Mul]
  refine load4K_spec a0 a1 a2 a3 (R := array64 out _ ⋆ R) (sep_ac hm) ?_
  refine load4K_spec b0 b1 b2 b3 (R := array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
    (.var b0) (.var b1) (.var b2) (.var b3) hAlt hBlt _ fun z0 z1 z2 z3 hmont _ hlt => ?_
  refine store4ArgK_spec (old := [b0, b1, b2, b3]) rfl (R := array64 pa _ ⋆ R)
    (sep_ac hm) fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hlt (sep_ac hm')

/-- Full self-aliasing correctness of `p256_mul(out, out, out)` (`out = pa = pb`). -/
theorem p256Mul_alias_self (Γ : Env) (out : BitVec 64)
    (as : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hAlt : limbsVal as < p256)
    (hm : (array64 out as ⋆ R) m)
    (hQ : ∀ rs m', rs.length = 4 →
      limbsVal rs = p256MontMul (limbsVal as) (limbsVal as) →
      limbsVal rs < p256 → (array64 out rs ⋆ R) m' → Q () m') :
    Func.spec Γ p256Mul (out, out, out, ()) m Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, p256Mul]
  refine load4K_spec a0 a1 a2 a3 (R := R) hm ?_
  refine load4K_spec a0 a1 a2 a3 (R := R) hm ?_
  refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
    (.var a0) (.var a1) (.var a2) (.var a3) hAlt hAlt _ fun z0 z1 z2 z3 hmont _ hlt => ?_
  refine store4ArgK_spec (old := [a0, a1, a2, a3]) rfl (R := R) hm fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hlt hm'

/-- Shared-input aliasing correctness of `p256_mul(out, pa, pa)` (`pa = pb`, disjoint `out`). -/
theorem p256Mul_alias_inputs (Γ : Env) (out pa : BitVec 64)
    (as out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hout : out0.length = 4) (hAlt : limbsVal as < p256)
    (hm : (array64 out out0 ⋆ array64 pa as ⋆ R) m)
    (hQ : ∀ rs m', rs.length = 4 →
      limbsVal rs = p256MontMul (limbsVal as) (limbsVal as) →
      limbsVal rs < p256 → (array64 out rs ⋆ array64 pa as ⋆ R) m' → Q () m') :
    Func.spec Γ p256Mul (out, pa, pa, ()) m Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, p256Mul]
  refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
    (.var a0) (.var a1) (.var a2) (.var a3) hAlt hAlt _ fun z0 z1 z2 z3 hmont _ hlt => ?_
  refine store4ArgK_spec hout (R := array64 pa _ ⋆ R) (sep_ac hm) fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hlt (sep_ac hm')

/-- Disjoint-buffer correctness of `p256_sqr(out, pa)`. -/
theorem p256Sqr_correct (Γ : Env) :
    ∀ args m Q X, p256SqrSpec args m Q X → Func.spec Γ p256Sqr args m Q X := by
  rintro ⟨out, pa, ⟨⟩⟩ m Q X ⟨as, out0, R, has, hout, hAlt, hm, hQ⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, p256Sqr]
  refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine p256SqrCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3) hAlt _
    fun z0 z1 z2 z3 hmont hcong hlt => ?_
  refine store4ArgK_spec hout (R := array64 pa _ ⋆ R) (sep_ac hm) fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hcong hlt (sep_ac hm')

/-- In-place aliasing correctness of `p256_sqr(out, out)` (`out = pa`). -/
theorem p256Sqr_alias_inplace (Γ : Env) (out : BitVec 64)
    (as : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hAlt : limbsVal as < p256)
    (hm : (array64 out as ⋆ R) m)
    (hQ : ∀ rs m', rs.length = 4 →
      limbsVal rs = p256MontSqr (limbsVal as) →
      limbsVal rs < p256 → (array64 out rs ⋆ R) m' → Q () m') :
    Func.spec Γ p256Sqr (out, out, ()) m Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, p256Sqr]
  refine load4K_spec a0 a1 a2 a3 (R := R) hm ?_
  refine p256SqrCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3) hAlt _
    fun z0 z1 z2 z3 hmont _ hlt => ?_
  refine store4ArgK_spec (old := [a0, a1, a2, a3]) rfl (R := R) hm fun m' hm' => ?_
  t_wp_unfold
  exact hQ [z0.val, z1.val, z2.val, z3.val] m' rfl hmont hlt hm'

theorem p256Mul_wf : Func.Wf p256Mul := by t_wf_reify
theorem p256Sqr_wf : Func.Wf p256Sqr := by t_wf_reify
theorem p256Mod_checkAcyclic : p256Mod.checkAcyclic = true := by rfl

theorem p256Mod_moduleOk : ModuleOk p256Env p256Mod :=
  Module.moduleOk_of_checkAcyclic p256Mod_checkAcyclic
    (fun f hf => by
      simp only [p256Mod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact p256Mul_wf
      · exact p256Sqr_wf)
    (fun f hf => by
      simp only [p256Mod, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact p256Mul_correct p256Env
      · exact p256Sqr_correct p256Env)

/-! ## 7. DOIT Constant-Time Proofs (`fnIsDoitSafe` & `Func.IsCT` Noninterference) -/

theorem p256Mul_doitSafe : fnIsDoitSafe p256MulFn = true := by t_kernel_rfl
theorem p256Sqr_doitSafe : fnIsDoitSafe p256SqrFn = true := by t_kernel_rfl

private theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (array64 p [x0, x1, x2, x3] ⋆ R) m)
    (hk : wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  unfold load4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, Arg.val, lift2]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, trivial,
    x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, trivial,
    x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, trivial,
    x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, ?_⟩
  change wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m _
  simpa [load4Leak, List.append_assoc] using hk

private theorem store4ArgK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {old : List (BitVec 64)} {x0 x1 x2 x3 : Arg Val i64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0.val, x1.val, x2.val, x3.val] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4ArgK p x0 x1 x2 x3 k) m tr := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hlen
  unfold store4ArgK
  simp only [wpGen, op2, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, lift2]
  have hpv : (Arg.var p : Arg Val i64).val = p := rfl
  have h8 : (Arg.imm 8#64 : Arg Val i64).val = 8#64 := rfl
  have h16 : (Arg.imm 16#64 : Arg Val i64).val = 16#64 := rfl
  have h24 : (Arg.imm 24#64 : Arg Val i64).val = 24#64 := rfl
  simp only [hpv, h8, h16, h24, Arg.val_var]
  obtain ⟨h0, hm⟩ := store_array64 x0.val (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1.val (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2.val (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3.val (i := 3) (by simp) hm
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm
  refine ⟨h0, trivial, h1, trivial, h2, trivial, h3, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [store4Leak, List.append_assoc] using hk _ hm

private theorem twoStepsP256SetupK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x y : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ xp h0c, wpGen ObsSem.ct Γ Q X (k xp h0c) m tr) :
    wpGen ObsSem.ct Γ Q X (twoStepsP256SetupK x y k) m tr := by
  simp only [twoStepsP256SetupK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe,
    Ty.hasFloat, Bool.not_false, Bool.false_eq_true, ↓reduceIte, i64]
  exact ⟨trivial, trivial, trivial, trivial, hk _ _⟩

private theorem productScanRawK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (acc : List (Arg Val i64)) (pps : List (ProdPair Val))
      (h : Arg Val i64) (c o : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
        Expr Val (ContG LeakTrace) rs),
      (∀ zs h' c' o', zs.length = pps.length → wpGen ObsSem.ct Γ Q X (k zs h' c' o') m tr) →
      wpGen ObsSem.ct Γ Q X (productScanRawK acc pps h c o k) m tr
  | _, [], _, _, _, _, hk => hk _ _ _ _ rfl
  | acc, pp :: pps, h, c, o, k, hk => by
    dsimp only [productScanRawK]
    exact prodPairK_ct pp _ fun p h' =>
      addcOptK_ct _ h c _ fun z1 c' =>
        addcOptK_ct z1 p o _ fun z o' =>
          productScanRawK_len_ct acc.tail pps h' c' o' _ fun zs hO cO oO hlen =>
            hk (z :: zs) hO cO oO (by simp [hlen])

private theorem productScanK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (acc : List (Arg Val i64)) (pps : List (ProdPair Val))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool →
      Expr Val (ContG LeakTrace) rs)
    (hk : ∀ zs top c1 c2, zs.length = pps.length →
      wpGen ObsSem.ct Γ Q X (k zs top c1 c2) m tr) :
    wpGen ObsSem.ct Γ Q X (productScanK acc pps h c o k) m tr := by
  unfold productScanK
  exact productScanRawK_len_ct acc pps h c o _ fun zs h' c' o' hlen =>
    addcOptK_ct h' _ c' _ fun h1 c1 =>
      addcOptK_ct h1 _ o' _ fun h2 c2 => hk zs h2 c1 c2 hlen

private theorem addDiagonalK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (acc xs : List (Arg Val i64)) (cin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ss co, ss.length = 2 * xs.length → wpGen ObsSem.ct Γ Q X (k ss co) m tr) →
      wpGen ObsSem.ct Γ Q X (addDiagonalK acc xs cin k) m tr
  | _, [], _, _, hk => hk _ _ rfl
  | acc, _ :: xs, cin, k, hk => by
    dsimp only [addDiagonalK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, addcOptK_ct _ _ cin _ fun s0 c0 =>
      addcOptK_ct _ _ c0 _ fun s1 c1 =>
        addDiagonalK_len_ct acc.tail.tail xs c1 _ fun rest co hlen =>
          hk (s0 :: s1 :: rest) co (by simp [hlen]; omega)⟩

private theorem selectK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (cond : Arg Val .bool) :
    ∀ (ts es : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs),
      ts.length = es.length →
      (∀ zs, zs.length = ts.length → wpGen ObsSem.ct Γ Q X (k zs) m tr) →
      wpGen ObsSem.ct Γ Q X (selectK cond ts es k) m tr
  | [], [], _, _, hk => hk [] rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: ts, _ :: es, k, h, hk => by
    dsimp only [selectK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
      Bool.not_false]
    exact ⟨rfl, selectK_len_ct cond ts es _ (by simp at h; exact h) fun zs hlen =>
      hk (_ :: zs) (by simp [hlen])⟩

private theorem subBorrowK_len_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} :
    ∀ (as bs : List (Arg Val i64)) (bin : Arg Val .bool)
      (k : List (Arg Val i64) → Arg Val .bool → Expr Val (ContG LeakTrace) rs),
      (∀ ds bo, ds.length = as.length → wpGen ObsSem.ct Γ Q X (k ds bo) m tr) →
      wpGen ObsSem.ct Γ Q X (subBorrowK as bs bin k) m tr
  | [], _, _, _, hk => hk _ _ rfl
  | _ :: as, bs, bin, k, hk => by
    dsimp only [subBorrowK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
    exact ⟨rfl, subBorrowK_len_ct as bs.tail _ _ fun ds bo hlen =>
      hk (_ :: ds) bo (by simp [hlen])⟩

private theorem condSubP256K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (w5 : List (Arg Val i64)) (hlen : w5.length = 5)
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubP256K w5 k) m tr := by
  unfold condSubP256K condSubK
  refine subBorrowK_len_ct w5 _ _ _ fun ds bo hdlen => ?_
  refine selectK_len_ct bo (w5.take 4) (ds.take 4) k
    (by simp [List.length_take_of_le (by omega : 4 ≤ w5.length),
              List.length_take_of_le (by omega : 4 ≤ ds.length)])
    fun zs hzlen => hk zs (by simpa [List.length_take_of_le (by omega : 4 ≤ w5.length)] using hzlen)

private theorem p256MulCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 y0 y1 y2 y3 : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256MulCoreK x0 x1 x2 x3 y0 y1 y2 y3 k) m tr := by
  unfold p256MulCoreK mul2x4K
  refine productScanK_len_ct _ _ _ _ _ _ fun row0 t4 _ _ hlen0 => ?_
  obtain ⟨r0, t1, t2, t3, rfl⟩ := list4_arg_eq hlen0
  refine productScanK_len_ct _ _ _ _ _ _ fun row1 a5 _ _ hlen1 => ?_
  obtain ⟨r1, a2, a3, a4, rfl⟩ := list4_arg_eq hlen1
  unfold twoStepsP256Red6K
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanK_len_ct _ _ _ _ _ _ fun u4 top1 _ _ hu4 => ?_
  obtain ⟨u0, u1, u2, u3, rfl⟩ := list4_arg_eq hu4
  dsimp only [List.cons_append, List.nil_append, addMul2x4K]
  refine productScanRawK_len_ct _ _ _ _ _ _ fun row2 _ _ _ hlen2 => ?_
  obtain ⟨v0, q1, q2, q3, q4, rfl⟩ := list5_arg_eq hlen2
  refine productScanK_len_ct _ _ _ _ _ _ fun row3 b5 _ _ hlen3 => ?_
  obtain ⟨v1, b2, b3, b4, rfl⟩ := list4_arg_eq hlen3
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanK_len_ct _ _ _ _ _ _ fun w4 top2 _ _ hw4 => ?_
  refine condSubP256K_ct (w4 ++ [top2]) (by simp [hw4]) _ fun out4 hout4 => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_arg_eq hout4
  exact hk z0 z1 z2 z3

private theorem p256SqrCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256SqrCoreK x0 x1 x2 x3 k) m tr := by
  unfold p256SqrCoreK sqr4K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, productScanK_len_ct _ _ _ _ _ _ fun off5 o6 _ _ _ => ?_⟩
  refine addK_ct _ _ _ fun dbl6 c6 => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, addDiagonalK_len_ct _ _ _ _ fun s8 _ hs8 => ?_⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := list8_arg_eq hs8
  unfold twoStepsP256Red8K
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanRawK_len_ct _ _ _ _ _ _ fun u6 _ _ _ hu6 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, rfl⟩ := list6_arg_eq hu6
  unfold twoStepsP256Red6K
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanK_len_ct _ _ _ _ _ _ fun w4 top2 _ _ hw4 => ?_
  refine condSubP256K_ct (w4 ++ [top2]) (by simp [hw4]) _ fun out4 hout4 => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_arg_eq hout4
  exact hk z0 z1 z2 z3

/-- Secret witness state for `p256_mul` constant-time contract. -/
structure P256MulSec where
  as : List (BitVec 64)
  bs : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Secret witness state for `p256_sqr` constant-time contract. -/
structure P256SqrSec where
  as : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Full DOIT constant-time contract (`Func.IsCT`) for `p256_mul`: secret limbs never affect
memory addresses, branch directions (0 branches), or executed opcodes. -/
theorem p256Mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P256MulSec)
      Γ p256Mul
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p256MulLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Mul]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4ArgK_ct hout (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun m' _ => ?_
  dsimp only [wpGen, p256MulLeak]
  simp only [List.append_assoc]

/-- Full DOIT constant-time contract (`Func.IsCT`) for `p256_sqr`: secret limbs never affect
memory addresses, branch directions (0 branches), or executed opcodes. -/
theorem p256Sqr_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := P256SqrSec)
      Γ p256Sqr
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2 sec.as ⋆ sec.R) sec.m)
      p256SqrLeak := by
  rintro ⟨out, pa⟩ ⟨as, out0, R, m⟩ tr₀ ⟨has, hout, hm⟩
  dsimp only at has hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, p256Sqr]
  refine load4K_ct (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine p256SqrCoreK_ct _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4ArgK_ct hout (R := array64 pa _ ⋆ R) (sep_ac hm) fun m' _ => ?_
  dsimp only [wpGen, p256SqrLeak]
  simp only [List.append_assoc]

end

end LeanQbe.T.Examples.FiatCrypto.P256ADX
