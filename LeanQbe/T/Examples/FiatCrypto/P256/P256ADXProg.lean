module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADX

/-!
# Straight-Line PHOAS IR Programs for NIST P-256 ADX (`FiatCrypto.P256.P256ADXProg`)

Pure PHOAS AST definitions for branch-free NIST P-256 Montgomery multiplication (`p256Mul`,
`20` `umulw`s, `0` branches) and squaring (`p256Sqr`, `14` `umulw`s, `0` branches), built
from Track B `Sat.SatK` combinators (`productScanK`, `productScanRawK`, `addK`,
`addDiagonalK`, `condSubK`) and reusing `Bignum.load4K` / `Bignum.store4K`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256

open LeanQbe.T
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-- 64-bit constant `2^32` (`0x100000000#64`), folded by `SatK.prodPairK` to `shl`/`lshr 32`. -/
def pow32BV : BitVec 64 := 0x100000000#64

/-- Shared setup for `twoStepsP256Red{6,8}K`:
splits `2^32 * x = xt + 2^64 * h0` via `shl`/`lshr`, computes `(xp, c0) = addc y, xt, false`,
and folds `c0` into `h0c = h0 + c0` (`h0 < 2^32`, provably overflow-free) so `0` flags remain
live across the subsequent `shl`/`lshr` on `xp`. -/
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
      [(.imm pow32BV, xp), (x, .imm P256ADX.p256_3), (xp, .imm P256ADX.p256_3),
       (.imm 0#64, .imm 0#64)]
      h0c (.imm false) (.imm false) fun zs top _ _ =>
        k (zs ++ [top])

/-- Two steps of P-256 Montgomery reduction (`8 -> 6` limbs, `2` `umulw`s, `0` branches). -/
def twoStepsP256Red8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (s0 s1 s2 s3 s4 s5 s6 s7 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  twoStepsP256SetupK s0 s1 fun xp h0c =>
    productScanRawK [s2, s3, s4, s5, s6, s7]
      [(.imm pow32BV, xp), (s0, .imm P256ADX.p256_3), (xp, .imm P256ADX.p256_3),
       (.imm 0#64, .imm 0#64), (.imm 0#64, .imm 0#64), (.imm 0#64, .imm 0#64)]
      h0c (.imm false) (.imm false) fun zs _ _ _ =>
        k zs

/-- `2×4 -> 6` limb multiply `[x0, x1] * [y0, y1, y2, y3]` (`8` `umulw`s, dual-carry scan). -/
def mul2x4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 y0 y1 y2 y3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) :
    Expr V L rs :=
  productScanK [] [(y0, x0), (y1, x0), (y2, x0), (y3, x0)]
    (.imm 0#64) (.imm false) (.imm false) fun row0 t4 _ _ =>
    match row0 with
    | [r0, t1, t2, t3] =>
      productScanK [t1, t2, t3, t4] [(y0, x1), (y1, x1), (y2, x1), (y3, x1)]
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
    [(y0, x2), (y1, x2), (y2, x2), (y3, x2), (.imm 0#64, .imm 0#64)]
    (.imm 0#64) (.imm false) (.imm false) fun row2 _ _ _ =>
    match row2 with
    | [v0, q1, q2, q3, q4] =>
      productScanK [q1, q2, q3, q4] [(y0, x3), (y1, x3), (y2, x3), (y3, x3)]
        (.imm 0#64) (.imm false) (.imm false) fun row3 b5 _ _ =>
        match row3 with
        | [v1, b2, b3, b4] => k v0 v1 b2 b3 b4 b5
        | _ => .hlt
    | _ => .hlt

/-- Branchless 5-limb conditional subtraction of `p256` returning 4 limbs (`0` branches). -/
def condSubP256K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w5 : List (Arg V i64)) (k : List (V i64) → Expr V L rs) : Expr V L rs :=
  condSubK 4 w5
    [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2, .imm P256ADX.p256_3,
     .imm 0#64] k

/-- Pure register-to-register `P256ADX` Montgomery multiply core (`20` `umulw`s, `0` branches). -/
def p256MulCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 y0 y1 y2 y3 : Arg V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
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

/-- 4-limb squaring `sqr4K` (`10` `umulw`s: `6` off-diagonal + `4` interleaved diagonal). -/
def sqr4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : Arg V i64)
    (k : Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 →
         Arg V i64 → Arg V i64 → Arg V i64 → Arg V i64 → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (.umulw 64) (x1, x2, ())) fun (l12, h12, ()) =>
    productScanK [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64]
      [(x0, x1), (x0, x2), (x0, x3), (x1, x3), (x2, x3)]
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
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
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

/-- `p256_mul(out, pa, pb)`: straight-line P-256 Montgomery multiply (`20` `umulw`, `0` branches),
reusing `Bignum.load4K` and `Bignum.store4K`. -/
def p256Mul : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      p256MulCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun z0 z1 z2 z3 =>
        store4K out z0 z1 z2 z3 (.ret ())

/-- `p256_sqr(out, pa)`: straight-line P-256 Montgomery square (`14` `umulw`, `0` branches),
reusing `Bignum.load4K` and `Bignum.store4K`. -/
def p256Sqr : Func [i64, i64] [] := fun _ _ (out, pa, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    p256SqrCoreK (.var a0) (.var a1) (.var a2) (.var a3) fun z0 z1 z2 z3 =>
      store4K out z0 z1 z2 z3 (.ret ())

/-- `Fn` entry for `"p256_mul"`. -/
def p256MulFn : Fn := ⟨"p256_mul", [i64, i64, i64], [], p256Mul⟩

/-- `Fn` entry for `"p256_sqr"`. -/
def p256SqrFn : Fn := ⟨"p256_sqr", [i64, i64], [], p256Sqr⟩

/-- Standalone 2-function module exporting `p256_mul` and `p256_sqr`. -/
def p256Module : Module := ⟨[p256MulFn, p256SqrFn], [], [], []⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256
