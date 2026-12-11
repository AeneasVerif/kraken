module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatK

/-!
# Curve25519 Saturated `4×64` Solinas PHOAS IR (`FiatCrypto.Curve25519.Fe64`)

Straight-line branch-free PHOAS IR kernels for saturated `4×64` Curve25519 field arithmetic
modulo `p25519 = 2^255 - 19`, built directly over Track B `Sat.SatK` combinators and matching
`Curve25519.Fe64Math` (and `fiat_curve25519_solinas_mul`) limb-for-limb:
- `fe64_mul(out, pa, pb)`: `4×4` dual-carry schoolbook (`16` `umulw`) + two-stage Solinas fold
  by `38` (`4` `umulw` + `1` `mul` + branchless `+38` correction; `20` `umulw`, `0` branches)
- `fe64_sqr(out, pa)`: symmetric `4`-limb square (`10` `umulw`) + Solinas fold (`14` `umulw`, `0`
  branches)
- `fe64_add(out, pa, pb)`: saturated `4×64` Solinas addition for all `< 2^256` inputs (`0` branches)
- `fe64_sub(out, pa, pb)`: saturated `4×64` Solinas subtraction for all `< 2^256` inputs (`0`
  branches)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open LeanQbe.T
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-- Solinas folding constant `2^256 mod (2^255 - 19) = 38` (`0x26#64`). -/
def c25519FoldBV : BitVec 64 := 38#64

/-- `4×4 -> 8`-limb dual-carry schoolbook multiply via `SatK.productScanK` (`16` `umulw`s). -/
def mul4x4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  productScanK [] [(a0, b0), (a1, b0), (a2, b0), (a3, b0)]
    (.imm 0#64) (.imm false) (.imm false) fun row0 t4 _ _ =>
    match row0 with
    | [r0, t1, t2, t3] =>
      productScanK [t1, t2, t3, t4] [(a0, b1), (a1, b1), (a2, b1), (a3, b1)]
        (.imm 0#64) (.imm false) (.imm false) fun row1 u4 _ _ =>
        match row1 with
        | [r1, u1, u2, u3] =>
          productScanK [u1, u2, u3, u4] [(a0, b2), (a1, b2), (a2, b2), (a3, b2)]
            (.imm 0#64) (.imm false) (.imm false) fun row2 v4 _ _ =>
            match row2 with
            | [r2, v1, v2, v3] =>
              productScanK [v1, v2, v3, v4] [(a0, b3), (a1, b3), (a2, b3), (a3, b3)]
                (.imm 0#64) (.imm false) (.imm false) fun row3 r7 _ _ =>
                match row3 with
                | [r3, r4, r5, r6] => k [r0, r1, r2, r3, r4, r5, r6, r7]
                | _ => .hlt
            | _ => .hlt
        | _ => .hlt
    | _ => .hlt

/-- `4 -> 8`-limb symmetric squaring via `SatK` (`10` `umulw`s: `6` off-diagonal + `4` diagonal). -/
def fe64Sqr4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (.umulw 64) (a1, a2, ())) fun (l12, h12, ()) =>
    productScanK [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64]
      [(a0, a1), (a0, a2), (a0, a3), (a1, a3), (a2, a3)]
      (.imm 0#64) (.imm false) (.imm false) fun off5 o6 _ _ =>
      let off6 := off5 ++ [o6]
      addK off6 off6 fun dbl6 c6 =>
        .let_ (Op.mk (.ofBool 64) (c6, ())) fun (d7, ()) =>
          addDiagonalK (.imm 0#64 :: (dbl6 ++ [.var d7])) [a0, a1, a2, a3] (.imm false)
            fun s8 _ => k s8

/-- Full `8 -> 4`-limb Solinas fold by `38` matching `Fe64Math.solinasFold8` limb-for-limb
(`4` `umulw`s + `1` `mul` + `1` `select`, `0` branches). -/
def solinasFold8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t0 t1 t2 t3 t4 t5 t6 t7 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  productScanK [t0, t1, t2, t3]
    [(.imm c25519FoldBV, t4), (.imm c25519FoldBV, t5),
     (.imm c25519FoldBV, t6), (.imm c25519FoldBV, t7)]
    (.imm 0#64) (.imm false) (.imm false) fun u4s uTop _ _ =>
    .let_ (Op.mk (.mul i64) (uTop, .imm c25519FoldBV, ())) fun (f0, ()) =>
      addK u4s [.var f0, .imm 0#64, .imm 0#64, .imm 0#64] fun v4s c3 =>
        match v4s with
        | [v0, v1, v2, v3] =>
          .let_ (Op.mk (.select i64) (c3, .imm c25519FoldBV, .imm 0#64, ())) fun (corr, ()) =>
            .let_ (Op.mk (.add i64) (v0, .var corr, ())) fun (w0, ()) =>
              k [.var w0, v1, v2, v3]
        | _ => .hlt

/-- Register-level `fe64_mul` core (`20` `umulw`s, `0` branches). -/
def fe64MulCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  mul4x4K a0 a1 a2 a3 b0 b1 b2 b3 fun prod8 =>
    match prod8 with
    | [t0, t1, t2, t3, t4, t5, t6, t7] => solinasFold8K t0 t1 t2 t3 t4 t5 t6 t7 k
    | _ => .hlt

/-- Register-level `fe64_sqr` core (`14` `umulw`s, `0` branches). -/
def fe64SqrCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  fe64Sqr4K a0 a1 a2 a3 fun prod8 =>
    match prod8 with
    | [t0, t1, t2, t3, t4, t5, t6, t7] => solinasFold8K t0 t1 t2 t3 t4 t5 t6 t7 k
    | _ => .hlt

/-- Register-level `fe64_add` core (matching `Fe64Math.fe64_add` limb-for-limb, `0` branches). -/
def fe64AddCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  addK [a0, a1, a2, a3] [b0, b1, b2, b3] fun s4 c =>
    .let_ (Op.mk (.select i64) (c, .imm c25519FoldBV, .imm 0#64, ())) fun (k1, ()) =>
      addK s4 [.var k1, .imm 0#64, .imm 0#64, .imm 0#64] fun t4 c' =>
        match t4 with
        | [t0, t1, t2, t3] =>
          .let_ (Op.mk (.select i64) (c', .imm c25519FoldBV, .imm 0#64, ())) fun (k2, ()) =>
            .let_ (Op.mk (.add i64) (t0, .var k2, ())) fun (r0, ()) =>
              k [.var r0, t1, t2, t3]
        | _ => .hlt

/-- Register-level `fe64_sub` core (matching `Fe64Math.fe64_sub` limb-for-limb, `0` branches). -/
def fe64SubCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  subBorrowK [a0, a1, a2, a3] [b0, b1, b2, b3] (.imm false) fun d4 bw =>
    .let_ (Op.mk (.select i64) (bw, .imm c25519FoldBV, .imm 0#64, ())) fun (k1, ()) =>
      subBorrowK d4 [.var k1, .imm 0#64, .imm 0#64, .imm 0#64] (.imm false) fun e4 bw' =>
        match e4 with
        | [e0, e1, e2, e3] =>
          .let_ (Op.mk (.select i64) (bw', .imm c25519FoldBV, .imm 0#64, ())) fun (k2, ()) =>
            .let_ (Op.mk (.sub i64) (e0, .var k2, ())) fun (r0, ()) =>
              k [.var r0, e1, e2, e3]
        | _ => .hlt

/-- `fe64_mul(out, pa, pb)`: straight-line `4×64` Curve25519 Solinas multiply (`20` `umulw`). -/
def fe64Mul : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      fe64MulCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun zs =>
        storeArgsK out zs (.ret ())

/-- `fe64_sqr(out, pa)`: straight-line `4×64` Curve25519 Solinas square (`14` `umulw`). -/
def fe64Sqr : Func [i64, i64] [] := fun _ _ (out, pa, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    fe64SqrCoreK (.var a0) (.var a1) (.var a2) (.var a3) fun zs =>
      storeArgsK out zs (.ret ())

/-- `fe64_add(out, pa, pb)`: straight-line `4×64` Curve25519 Solinas add (`0` `umulw`). -/
def fe64Add : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      fe64AddCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun zs =>
        storeArgsK out zs (.ret ())

/-- `fe64_sub(out, pa, pb)`: straight-line `4×64` Curve25519 Solinas sub (`0` `umulw`). -/
def fe64Sub : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      fe64SubCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun zs =>
        storeArgsK out zs (.ret ())

def fe64MulFn : Fn := ⟨"fe64_mul", [i64, i64, i64], [], fe64Mul⟩
def fe64SqrFn : Fn := ⟨"fe64_sqr", [i64, i64],      [], fe64Sqr⟩
def fe64AddFn : Fn := ⟨"fe64_add", [i64, i64, i64], [], fe64Add⟩
def fe64SubFn : Fn := ⟨"fe64_sub", [i64, i64, i64], [], fe64Sub⟩

/-- Standalone 4-function Curve25519 `4×64` Solinas module. -/
def fe64Module : Module :=
  ⟨[fe64MulFn, fe64SqrFn, fe64AddFn, fe64SubFn], [], [], []⟩

end

end LeanQbe.T.Examples.FiatCrypto.Curve25519
