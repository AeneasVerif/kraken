module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448
public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.CurveMath

/-!
# Constant-Time NIST P-384 Jacobian ECC PHOAS IR (`FiatCrypto.P384Ecc.Program`)

Constant-time, secret-index-free, division-free PHOAS / `tqbe` IR implementation of NIST P-384
Jacobian point arithmetic built directly on the already-verified `P384Curve448` (`p384_mul`,
`p384_add`, `p384_sub`) kernels:
- `p384_sqr(out, pa)`: branchless Montgomery squaring (`copy6K` + self-aliased `p384_mul`).
- `p384_opp(out, pa)`: branchless canonical negation `0 - a mod p384` via `p384SubCoreK`.
- `p384_selectznz(out, cond, pa, pb)`: branchless 6-limb `if cond = 0 then a else b` (`selectNK`).
- `p384_fe_sqr_n(px, n)`: in-place `n`-fold iterated Montgomery squaring (`n ≥ 1`, `p384_mul`).
- `p384_fe_inv(out, pa, ws)`: constant-time 383-squaring + 14-mul Fermat inversion $a^{p-2}$ in
  Montgomery domain (`ws` = 288 B = 6 field slots).
- `p384_point_neg(out, pp)`: branchless Jacobian point negation `(X, Y, Z) ↦ (X, -Y, Z)`.
- `p384_point_double(out, pp, ws)`: branchless complete $a = -3$ Jacobian doubling (`dbl-2001-b`,
  3M + 5S, `ws` = 288 B, supports disjoint and `out = pp`).
- `p384_point_add(out, pp, pq, ws)`: branchless complete Jacobian addition handling $\mathcal{O}$,
  doubling, and inverses uniformly (`ws` = 576 B, supports disjoint, `out = pp`, `out = pq`).
- `p384_scalarmult(out, pscalar, ppt, ws)`: constant-time 384-bit double-and-add scalar
  multiplication `(scalar48, (x48, y48)) ↦ (ox48, oy48)` (`ws` = 1056 B).
- `p384_scalarmult_bytes(pscalar, slen, ppt, plen, pout, olen) -> rc`: 6-argument portable
  byte-buffer wrapper (`slen = 48`, `plen = 96`, `olen = 1152 = 96 + 1056`, `x, y < p384`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P384Ecc

open LeanQbe.T
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.P384Curve448

@[expose] public section

/-! ## 1. Branchless Memory, Predicate, Bit-Extract, & Call Combinators -/

export LeanQbe.T.Examples.FiatCrypto.Kit (callVoid2K callVoid3K callVoid4K)

/-- Void 2-argument call with an immediate second `i64` argument (`p384_fe_sqr_n`). -/
def callVoid2ImmK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a : V i64) (immB : BitVec 64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (.var a, .imm immB, ()) (fun _ => k)

/-- Compute byte offset `base + off` (reusing `base` directly when `off = 0`). -/
def offsetK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (off : BitVec 64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  if off == 0#64 then k base
  else .let_ (Op.mk (.add i64) (.var base, .imm off, ())) fun (p, ()) => k p

/-- Load 6 consecutive 64-bit limbs (48 bytes) from `p`. -/
def load6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (p : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l = load %p
    %p1:l = add %p, 8
    %x1:l = load %p1
    %p2:l = add %p, 16
    %x2:l = load %p2
    %p3:l = add %p, 24
    %x3:l = load %p3
    %p4:l = add %p, 32
    %x4:l = load %p4
    %p5:l = add %p, 40
    %x5:l = load %p5
    ⟨k x0 x1 x2 x3 x4 x5⟩
  }

/-- Store 6 consecutive 64-bit limbs (48 bytes) into `p`. -/
def store6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p x0 x1 x2 x3 x4 x5 : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    store %x0, %p
    %p1:l = add %p, 8
    store %x1, %p1
    %p2:l = add %p, 16
    store %x2, %p2
    %p3:l = add %p, 24
    store %x3, %p3
    %p4:l = add %p, 32
    store %x4, %p4
    %p5:l = add %p, 40
    store %x5, %p5
    ⟨k⟩
  }

/-- Copy 6 consecutive 64-bit limbs (48 bytes) from `src` to `dst`. -/
def copy6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst src : V i64) (k : Expr V L rs) : Expr V L rs :=
  load6K src fun a0 a1 a2 a3 a4 a5 => store6K dst a0 a1 a2 a3 a4 a5 k

/-- Store 6 immediate 64-bit limbs into `dst + 0, 8, 16, 24, 32, 40`. -/
def storeConst6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst : V i64) (c0 c1 c2 c3 c4 c5 : BitVec 64) (k : Expr V L rs) : Expr V L rs :=
  storeArgsK dst [.imm c0, .imm c1, .imm c2, .imm c3, .imm c4, .imm c5] k

/-- Branchless zero test on 6 limbs at `p`: returns `1#64` if all 6 limbs are `0`, else `0#64`. -/
def isZero6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  load6K p fun a0 a1 a2 a3 a4 a5 =>
    tqbe {
      %o01:l = or %a0, %a1
      %o23:l = or %a2, %a3
      %o45:l = or %a4, %a5
      %o03:l = or %o01, %o23
      %oall:l = or %o03, %o45
      %isz:b = ceql %oall, 0
      %z64:l = select %isz, 1, 0
      ⟨k z64⟩
    }

/-- Branchless zero test on 12 limbs (96-byte affine point) at `p`: returns `1#64` iff all 12
limbs are `0`, else `0#64`. -/
def isZero12K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  load6K p fun a0 a1 a2 a3 a4 a5 =>
    offsetK p 48#64 fun p1 =>
      load6K p1 fun b0 b1 b2 b3 b4 b5 =>
        tqbe {
          %o01:l = or %a0, %a1
          %o23:l = or %a2, %a3
          %o45:l = or %a4, %a5
          %oa0:l = or %o01, %o23
          %oa:l  = or %oa0, %o45
          %p01:l = or %b0, %b1
          %p23:l = or %b2, %b3
          %p45:l = or %b4, %b5
          %ob0:l = or %p01, %p23
          %ob:l  = or %ob0, %p45
          %oall:l = or %oa, %ob
          %isz:b = ceql %oall, 0
          %z64:l = select %isz, 1, 0
          ⟨k z64⟩
        }

/-- Branchless 6-limb `< C` comparison via 6-step `subb` borrow chain. -/
def ltLimbs6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c0 c1 c2 c3 c4 c5 : BitVec 64)
    (x0 x1 x2 x3 x4 x5 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨c0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨c1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨c2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨c3⟩, %w2
    %d4:l, %w4:b = subb %x4, imm ⟨c4⟩, %w3
    %d5:l, %w5:b = subb %x5, imm ⟨c5⟩, %w4
    ⟨k w5⟩
  }

/-- Branchless 6-limb `< p384` check (`limbsVal [x0, x1, x2, x3, x4, x5] < p384`). -/
def ltP384EccK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 x4 x5 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  ltLimbs6K p384_0 p384_1 p384_2 p384_3 p384_4 p384_5 x0 x1 x2 x3 x4 x5 k

/-- Branchless, secret-index-free extraction of bit `bitIdx` (`0 ≤ bitIdx < 384`) from 6 `u64`
limbs `[k0, k1, k2, k3, k4, k5]`. -/
def extractBit6K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (k0 k1 k2 k3 k4 k5 bitIdx : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %widx:l = lshr %bitIdx, 6
    %sh:l = and %bitIdx, 63
    %is0:b = ceql %widx, 0
    %is1:b = ceql %widx, 1
    %is2:b = ceql %widx, 2
    %is3:b = ceql %widx, 3
    %is4:b = ceql %widx, 4
    %w45:l = select %is4, %k4, %k5
    %w35:l = select %is3, %k3, %w45
    %w25:l = select %is2, %k2, %w35
    %w15:l = select %is1, %k1, %w25
    %kw:l  = select %is0, %k0, %w15
    %shifted:l = lshr %kw, %sh
    %bit:l = and %shifted, 1
    ⟨k bit⟩
  }

/-- Branchless 144-byte Jacobian point selection via 3 calls to `p384_selectznz`:
writes `if cond = 0 then pa else pb` into `out`. -/
def pointSelectK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out cond pa pb : V i64) (k : Expr V L rs) : Expr V L rs :=
  callVoid4K "p384_selectznz" out cond pa pb <|
    offsetK out 48#64 fun outY =>
    offsetK pa  48#64 fun paY =>
    offsetK pb  48#64 fun pbY =>
      callVoid4K "p384_selectznz" outY cond paY pbY <|
        offsetK out 96#64 fun outZ =>
        offsetK pa  96#64 fun paZ =>
        offsetK pb  96#64 fun pbZ =>
          callVoid4K "p384_selectznz" outZ cond paZ pbZ k

/-! ## 2. P-384 Field Helper Kernels (`p384_sqr`, `p384_opp`, `p384_selectznz`) -/

/-- `p384_sqr(out, pa)`: branchless Montgomery squaring (`copy6K` + self-aliased `p384_mul`).
Supports both disjoint `out ≠ pa` and in-place `out = pa`. -/
def p384Sqr : Func [i64, i64] [] := fun _ _ (out, pa, ()) =>
  copy6K out pa <| callVoid3K "p384_mul" out out out (.ret ())

/-- `p384_opp(out, pa)`: branchless canonical P-384 negation `(-a) mod p384` via `p384SubCoreK`. -/
def p384Opp : Func [i64, i64] [] := fun _ _ (out, pa, ()) =>
  loadNK 6 pa fun as =>
    p384SubCoreK (List.replicate 6 (.imm 0#64)) (as.map Arg.var) fun zs =>
      storeNK out zs (.ret ())

/-- `p384_selectznz(out, cond, pa, pb)`: branchless 6-limb `if cond = 0 then pa else pb`. -/
def p384Selectznz : Func [i64, i64, i64, i64] [] := fun _ _ (out, cond, pa, pb, ()) =>
  loadNK 6 pa fun as =>
    loadNK 6 pb fun bs =>
      .let_ (Op.mk (OpCode.ne i64) (.var cond, .imm 0#64, ())) fun (nz, ()) =>
        selectNK (.var nz) (bs.map Arg.var) (as.map Arg.var) fun zs =>
          storeNK out zs (.ret ())

/-! ## 3. Iterated Squaring & Fermat Inversion (`p384_fe_sqr_n`, `p384_fe_inv`) -/

/-- `p384_fe_sqr_n(px, n)`: in-place `n`-fold Montgomery squaring (`n ≥ 1`, `px` is 48 B)
directly invoking the self-aliased `p384_mul(px, px, px)` layout. -/
def p384FeSqrN : Func [i64, i64] [] :=
  tqbe(%px:l, %n:l) -> () {
    loop @lp(%cnt:l = %n) -> @done() {
      call $p384_mul(%px, %px, %px)
      %cnt1:l = sub %cnt, 1
      %more:b = cnel %cnt1, 0
      jnz %more, continue @lp(%cnt1), break @done()
    }
    ret
  }

/-- `p384_fe_inv(out, pa, ws)`: constant-time 383-squaring + 14-mul Montgomery Fermat inversion
`a^(p384 - 2)` matching `montInvChain` (`ws` = 288 B = 6 slots `s0..s5`; supports both disjoint
`out ≠ pa` and in-place `out = pa`). -/
def p384FeInv : Func [i64, i64, i64] [] := fun _ _ (out, pa, ws, ()) =>
  offsetK ws 0#64   fun s0 =>
  offsetK ws 48#64  fun s1 =>
  offsetK ws 96#64  fun s2 =>
  offsetK ws 144#64 fun s3 =>
  offsetK ws 192#64 fun s4 =>
  offsetK ws 240#64 fun r =>
    -- s0 = e2 = sqr(a) * a
    callVoid2K "p384_sqr" r pa <|
    callVoid3K "p384_mul" s0 r pa <|
    -- s1 = e3 = sqr(e2) * a
    callVoid2K "p384_sqr" r s0 <|
    callVoid3K "p384_mul" s1 r pa <|
    -- s2 = e6 = sqr^3(e3) * e3
    copy6K r s1 <|
    callVoid2ImmK "p384_fe_sqr_n" r 3#64 <|
    callVoid3K "p384_mul" s2 r s1 <|
    -- s3 = e12 = sqr^6(e6) * e6
    copy6K r s2 <|
    callVoid2ImmK "p384_fe_sqr_n" r 6#64 <|
    callVoid3K "p384_mul" s3 r s2 <|
    -- s2 = e15 = sqr^3(e12) * e3
    copy6K r s3 <|
    callVoid2ImmK "p384_fe_sqr_n" r 3#64 <|
    callVoid3K "p384_mul" s2 r s1 <|
    -- s4 = e30 = sqr^15(e15) * e15
    copy6K r s2 <|
    callVoid2ImmK "p384_fe_sqr_n" r 15#64 <|
    callVoid3K "p384_mul" s4 r s2 <|
    -- s1 = e60 = sqr^30(e30) * e30
    copy6K r s4 <|
    callVoid2ImmK "p384_fe_sqr_n" r 30#64 <|
    callVoid3K "p384_mul" s1 r s4 <|
    -- s3 = e120 = sqr^60(e60) * e60
    copy6K r s1 <|
    callVoid2ImmK "p384_fe_sqr_n" r 60#64 <|
    callVoid3K "p384_mul" s3 r s1 <|
    -- r = e240 = sqr^120(e120) * e120
    copy6K r s3 <|
    callVoid2ImmK "p384_fe_sqr_n" r 120#64 <|
    callVoid3K "p384_mul" r r s3 <|
    -- r = e255 = sqr^15(r) * e15
    callVoid2ImmK "p384_fe_sqr_n" r 15#64 <|
    callVoid3K "p384_mul" r r s2 <|
    -- r = sqr^31(r) * e30
    callVoid2ImmK "p384_fe_sqr_n" r 31#64 <|
    callVoid3K "p384_mul" r r s4 <|
    -- r = sqr^2(r) * e2
    callVoid2ImmK "p384_fe_sqr_n" r 2#64 <|
    callVoid3K "p384_mul" r r s0 <|
    -- r = sqr^94(r) * e30
    callVoid2ImmK "p384_fe_sqr_n" r 94#64 <|
    callVoid3K "p384_mul" r r s4 <|
    -- out = sqr^2(r) * a
    callVoid2ImmK "p384_fe_sqr_n" r 2#64 <|
    callVoid3K "p384_mul" out r pa (.ret ())

/-! ## 4. Branchless Complete Jacobian Point Arithmetic (`neg`, `double`, `add`) -/

/-- `p384_point_neg(out, pp)`: branchless Jacobian point negation `(X, Y, Z) ↦ (X, -Y, Z)`
(supports disjoint and `out = pp`). -/
def p384PointNeg : Func [i64, i64] [] := fun _ _ (out, pp, ()) =>
  copy6K out pp <|
  offsetK out 48#64 fun outY =>
  offsetK pp  48#64 fun pY =>
    callVoid2K "p384_opp" outY pY <|
    offsetK out 96#64 fun outZ =>
    offsetK pp  96#64 fun pZ =>
      copy6K outZ pZ (.ret ())

/-- `p384_point_double(out, pp, ws)`: branchless complete $a = -3$ Jacobian doubling
(`dbl-2001-b`, 3M + 5S, 0 branches, `ws` = 288 B = 6 slots `s0..s5`, supports disjoint and
in-place `out = pp`), matching `jacDoubleMont` step-for-step. -/
def p384PointDouble : Func [i64, i64, i64] [] := fun _ _ (out, pp, ws, ()) =>
  offsetK pp 0#64   fun x1 =>
  offsetK pp 48#64  fun y1 =>
  offsetK pp 96#64  fun z1 =>
  offsetK ws 0#64   fun s0 =>
  offsetK ws 48#64  fun s1 =>
  offsetK ws 96#64  fun s2 =>
  offsetK ws 144#64 fun s3 =>
  offsetK ws 192#64 fun s4 =>
  offsetK ws 240#64 fun s5 =>
    -- s0 = Z1^2 (delta), s1 = Y1^2 (gamma), s2 = X1 * gamma (beta)
    callVoid2K "p384_sqr" s0 z1 <|
    callVoid2K "p384_sqr" s1 y1 <|
    callVoid3K "p384_mul" s2 x1 s1 <|
    -- s3 = 3 * (X1 - delta) * (X1 + delta) (alpha)
    callVoid3K "p384_sub" s3 x1 s0 <|
    callVoid3K "p384_add" s4 x1 s0 <|
    callVoid3K "p384_mul" s5 s3 s4 <|
    callVoid3K "p384_add" s3 s5 s5 <|
    callVoid3K "p384_add" s3 s3 s5 <|
    -- s4 = 4 * beta, s5 = 8 * beta, s2 = alpha^2 - 8 * beta (X3)
    callVoid3K "p384_add" s4 s2 s2 <|
    callVoid3K "p384_add" s4 s4 s4 <|
    callVoid3K "p384_add" s5 s4 s4 <|
    callVoid2K "p384_sqr" s2 s3 <|
    callVoid3K "p384_sub" s2 s2 s5 <|
    -- s5 = (Y1 + Z1)^2 - gamma - delta (Z3)
    callVoid3K "p384_add" s5 y1 z1 <|
    callVoid2K "p384_sqr" s5 s5 <|
    callVoid3K "p384_sub" s5 s5 s1 <|
    callVoid3K "p384_sub" s5 s5 s0 <|
    -- s0 = 8 * gamma^2, s4 = alpha * (4 * beta - X3) - 8 * gamma^2 (Y3)
    callVoid2K "p384_sqr" s0 s1 <|
    callVoid3K "p384_add" s0 s0 s0 <|
    callVoid3K "p384_add" s0 s0 s0 <|
    callVoid3K "p384_add" s0 s0 s0 <|
    callVoid3K "p384_sub" s4 s4 s2 <|
    callVoid3K "p384_mul" s4 s3 s4 <|
    callVoid3K "p384_sub" s4 s4 s0 <|
    -- Store (X3, Y3, Z3) = (s2, s4, s5) into out (safe even when out = pp!)
    copy6K out s2 <|
    offsetK out 48#64 fun outY =>
      copy6K outY s4 <|
      offsetK out 96#64 fun outZ =>
        copy6K outZ s5 (.ret ())

/-- `p384_point_add(out, pp, pq, ws)`: branchless complete Jacobian addition (`0` branches,
`ws` = 576 B = 12 slots `s0..s11`: `s0..s5` scratch, `s6..s8` add result, `s9..s11` dbl result;
supports disjoint, `out = pp`, and `out = pq`), matching `jacAddMont` step-for-step. -/
def p384PointAdd : Func [i64, i64, i64, i64] [] := fun _ _ (out, pp, pq, ws, ()) =>
  offsetK ws 432#64 fun dblOut =>
    -- Step 1: compute dbl(pp) into ws[9..11] using ws[0..5] as scratch
    callVoid3K "p384_point_double" dblOut pp ws <|
    -- Step 2: raw Jacobian addition core into ws[6..8] using ws[0..5]
    offsetK pp 0#64   fun x1 =>
    offsetK pp 48#64  fun y1 =>
    offsetK pp 96#64  fun z1 =>
    offsetK pq 0#64   fun x2 =>
    offsetK pq 48#64  fun y2 =>
    offsetK pq 96#64  fun z2 =>
    offsetK ws 0#64   fun s0 =>
    offsetK ws 48#64  fun s1 =>
    offsetK ws 96#64  fun s2 =>
    offsetK ws 144#64 fun s3 =>
    offsetK ws 192#64 fun s4 =>
    offsetK ws 240#64 fun s5 =>
    offsetK ws 288#64 fun s6 =>
    offsetK ws 336#64 fun s7 =>
    offsetK ws 384#64 fun s8 =>
      callVoid2K "p384_sqr" s0 z1 <|          -- Z1^2
      callVoid2K "p384_sqr" s1 z2 <|          -- Z2^2
      callVoid3K "p384_mul" s2 x1 s1 <|       -- U1 = X1 * Z2^2
      callVoid3K "p384_mul" s3 x2 s0 <|       -- U2 = X2 * Z1^2
      callVoid3K "p384_mul" s1 s1 z2 <|       -- Z2^3
      callVoid3K "p384_mul" s4 y1 s1 <|       -- S1 = Y1 * Z2^3
      callVoid3K "p384_mul" s0 s0 z1 <|       -- Z1^3
      callVoid3K "p384_mul" s5 y2 s0 <|       -- S2 = Y2 * Z1^3
      callVoid3K "p384_sub" s0 s3 s2 <|       -- H = U2 - U1
      callVoid3K "p384_sub" s1 s5 s4 <|       -- R = S2 - S1
      isZero6K s0 fun hz =>
      isZero6K s1 fun rz =>
      .let_ (Op.mk (.and i64) (.var hz, .var rz, ())) fun (condDbl, ()) =>
      isZero6K z2 fun z2z =>
      isZero6K z1 fun z1z =>
        callVoid2K "p384_sqr" s3 s0 <|        -- H^2
        callVoid3K "p384_mul" s5 s0 s3 <|     -- H^3
        callVoid3K "p384_mul" s2 s2 s3 <|     -- V = U1 * H^2
        callVoid2K "p384_sqr" s3 s1 <|        -- R^2
        callVoid3K "p384_sub" s6 s3 s5 <|     -- R^2 - H^3
        callVoid3K "p384_sub" s6 s6 s2 <|     -- R^2 - H^3 - V
        callVoid3K "p384_sub" s6 s6 s2 <|     -- Xa = R^2 - H^3 - 2V
        callVoid3K "p384_sub" s2 s2 s6 <|     -- V - Xa
        callVoid3K "p384_mul" s2 s1 s2 <|     -- R * (V - Xa)
        callVoid3K "p384_mul" s4 s4 s5 <|     -- S1 * H^3
        callVoid3K "p384_sub" s7 s2 s4 <|     -- Ya = R * (V - Xa) - S1 * H^3
        callVoid3K "p384_mul" s8 z1 z2 <|     -- Z1 * Z2
        callVoid3K "p384_mul" s8 s8 s0 <|     -- Za = Z1 * Z2 * H
        -- Step 3: complete branchless selection into out
        pointSelectK s6 condDbl s6 dblOut <|
        pointSelectK s6 z2z s6 pp <|
        pointSelectK out z1z s6 pq (.ret ())

/-! ## 5. Constant-Time 384-Bit Scalar Multiplication & Byte Wrapper -/

/-- `p384_scalarmult(out, pscalar, ppt, ws)`: constant-time 384-bit double-and-add NIST P-384
scalar multiplication computing `(scalar, (x, y)) ↦ (ox, oy)` in standard affine `< p384`
coordinates (`ws` = 1056 B = 22 slots: `0..575` sub-workspace, `576..719` `P`, `720..863` `acc`,
`864..1007` `tmpPt`, `1008..1055` constant slot). Matches `p384ScalarMulMont` step-for-step. -/
def p384Scalarmult : Func [i64, i64, i64, i64] [] :=
  tqbe(%out:l, %pscalar:l, %ppt:l, %ws:l) -> () {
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
    -- Epilogue: affine conversion (X * Z^-2, Y * Z^-3) and Montgomery exit (* 1)
    call $p384_fe_inv(%pTmp, %pAccZ, %ws)
    %pTmpY:l = add %pTmp, 48
    %pTmpZ:l = add %pTmp, 96
    call $p384_sqr(%pTmpY, %pTmp)
    call $p384_mul(%pTmpZ, %pTmpY, %pTmp)
    call $p384_mul(%pTmpY, %pAcc, %pTmpY)
    call $p384_mul(%pTmpZ, %pAccY, %pTmpZ)
    use storeConst6K(%pCst, ⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    call $p384_mul(%out, %pTmpY, %pCst)
    %outY:l = add %out, 48
    call $p384_mul(%outY, %pTmpZ, %pCst)
    ret
  }

/-- 6-argument byte-buffer wrapper `(pscalar, slen, ppt, plen, pout, olen) -> rc` verifying
`slen = 48`, `plen = 96`, `olen = 1152` (`96` B output + `1056` B workspace), and `x, y < p384`
before invoking `p384_scalarmult(pout, pscalar, ppt, pout + 96)`. Serves both `NativeProc` and
`FastInterp` `Verified6`. -/
def p384ScalarmultBytes : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pscalar:l, %slen:l, %ppt:l, %plen:l, %pout:l, %olen:l) -> l {
    %oks =b ceql %slen, 48
    jnz %oks, {
      %okp =b ceql %plen, 96
      jnz %okp, {
        %oko =b ceql %olen, 1152
        jnz %oko, {
          %x0:l, %x1:l, %x2:l, %x3:l, %x4:l, %x5:l <- load6K(%ppt)
          %ltx:b <- ltP384EccK(%x0, %x1, %x2, %x3, %x4, %x5)
          jnz %ltx, {
            %pptY:l = add %ppt, 48
            %y0:l, %y1:l, %y2:l, %y3:l, %y4:l, %y5:l <- load6K(%pptY)
            %lty:b <- ltP384EccK(%y0, %y1, %y2, %y3, %y4, %y5)
            jnz %lty, {
              %pws:l = add %pout, 96
              call $p384_scalarmult(%pout, %pscalar, %ppt, %pws)
              ret 1
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-! ## 6. Named `Fn`s and Acyclic 13-Function Module Linking `P384Curve448` -/

def p384SqrFn : Fn :=
  ⟨"p384_sqr", [i64, i64], [], p384Sqr⟩

def p384OppFn : Fn :=
  ⟨"p384_opp", [i64, i64], [], p384Opp⟩

def p384SelectznzFn : Fn :=
  ⟨"p384_selectznz", [i64, i64, i64, i64], [], p384Selectznz⟩

def p384FeSqrNFn : Fn :=
  ⟨"p384_fe_sqr_n", [i64, i64], [], p384FeSqrN⟩

def p384FeInvFn : Fn :=
  ⟨"p384_fe_inv", [i64, i64, i64], [], p384FeInv⟩

def p384PointNegFn : Fn :=
  ⟨"p384_point_neg", [i64, i64], [], p384PointNeg⟩

def p384PointDoubleFn : Fn :=
  ⟨"p384_point_double", [i64, i64, i64], [], p384PointDouble⟩

def p384PointAddFn : Fn :=
  ⟨"p384_point_add", [i64, i64, i64, i64], [], p384PointAdd⟩

def p384ScalarmultFn : Fn :=
  ⟨"p384_scalarmult", [i64, i64, i64, i64], [], p384Scalarmult⟩

def p384ScalarmultBytesFn : Fn :=
  ⟨"p384_scalarmult_bytes", [i64, i64, i64, i64, i64, i64], [i64], p384ScalarmultBytes⟩

/-- Complete 13-function acyclic NIST P-384 ECC module in topological call order, directly
linking `p384_{mul,add,sub}` from `P384Curve448`. -/
def p384EccMod : Module :=
  ⟨[p384MulFn, p384SqrFn, p384AddFn, p384SubFn, p384OppFn, p384SelectznzFn,
    p384FeSqrNFn, p384FeInvFn, p384PointNegFn, p384PointDoubleFn, p384PointAddFn,
    p384ScalarmultFn, p384ScalarmultBytesFn], [], [], []⟩

end

end LeanQbe.T.Examples.FiatCrypto.P384Ecc
