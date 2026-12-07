module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXProg
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSub
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath

/-!
# Constant-Time NIST P-256 Jacobian ECC PHOAS IR (`FiatCrypto.P256Ecc.Program`)

Constant-time, secret-index-free, division-free PHOAS / `tqbe` IR implementation of NIST P-256
Jacobian point arithmetic built directly on the merged `P256ADX` (`p256_mul`, `p256_sqr`) and
`P256AddSub` (`p256_add`, `p256_sub`, `p256_opp`, `p256_selectznz`) kernels:
- `p256_fe_sqr_n(px, n)`: in-place `n`-fold iterated Montgomery squaring (`n ≥ 1`).
- `p256_fe_inv(out, pa, ws)`: constant-time 255-squaring + 13-mul Fermat inversion $a^{p-2}$ in
  Montgomery domain (`ws` = 192 B = 6 field slots).
- `p256_point_neg(out, pp)`: branchless Jacobian point negation `(X, Y, Z) ↦ (X, -Y, Z)` via
  `p256_opp`.
- `p256_point_double(out, pp, ws)`: branchless complete $a = -3$ Jacobian doubling (`dbl-2001-b`,
  3M + 5S, `ws` = 192 B, supports disjoint and `out = pp`).
- `p256_point_add(out, pp, pq, ws)`: branchless complete Jacobian addition handling $\mathcal{O}$,
  doubling, and inverses uniformly (`ws` = 384 B, supports disjoint, `out = pp`, `out = pq`).
- `p256_scalarmult(out, pscalar, ppt, ws)`: constant-time 256-bit double-and-add scalar
  multiplication `(scalar32, (x32, y32)) ↦ (ox32, oy32)` (`ws` = 704 B).
- `p256_scalarmult_bytes(pscalar, slen, ppt, plen, pout, olen) -> rc`: 6-argument portable
  byte-buffer wrapper (`slen = 32`, `plen = 64`, `olen = 768 = 64 + 704`, `x, y < p256`) serving
  both `NativeProc` (x86-64 / AArch64 `byteSem`) and `FastInterp` `Verified6`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open LeanQbe.T
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.P256

@[expose] public section

/-! ## 1. Branchless Memory, Predicate, Bit-Extract, & Call Combinators -/

/-- Void 2-argument call helper. -/
def callVoid2K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (.var a, .var b, ()) (fun _ => k)

/-- Void 2-argument call with an immediate second `i64` argument (`p256_fe_sqr_n`). -/
def callVoid2ImmK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a : V i64) (immB : BitVec 64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64]) (bs := []) callee (.var a, .imm immB, ()) (fun _ => k)

/-- Void 3-argument call helper. -/
def callVoid3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64]) (bs := []) callee (.var a, .var b, .var c, ()) (fun _ => k)

/-- Void 4-argument call helper. -/
def callVoid4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (callee : Sym) (a b c d : V i64) (k : Expr V L rs) : Expr V L rs :=
  .call (as := [i64, i64, i64, i64]) (bs := []) callee
    (.var a, .var b, .var c, .var d, ()) (fun _ => k)

/-- Compute byte offset `base + off` (reusing `base` directly when `off = 0`). -/
def offsetK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (off : BitVec 64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  if off == 0#64 then k base
  else .let_ (Op.mk (.add i64) (.var base, .imm off, ())) fun (p, ()) => k p

/-- Copy 4 consecutive 64-bit limbs (32 bytes) from `src` to `dst`. -/
def copy4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst src : V i64) (k : Expr V L rs) : Expr V L rs :=
  load4K src fun a0 a1 a2 a3 => store4K dst a0 a1 a2 a3 k

/-- Store 4 immediate 64-bit limbs into `dst + 0, 8, 16, 24`. -/
def storeConst4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (dst : V i64) (c0 c1 c2 c3 : BitVec 64) (k : Expr V L rs) : Expr V L rs :=
  .store (t := i64) (.imm c0) (.var dst)
    (.let_ (Op.mk (.add i64) (.var dst, .imm 8#64, ())) fun (p1, ()) =>
      .store (t := i64) (.imm c1) (.var p1)
        (.let_ (Op.mk (.add i64) (.var dst, .imm 16#64, ())) fun (p2, ()) =>
          .store (t := i64) (.imm c2) (.var p2)
            (.let_ (Op.mk (.add i64) (.var dst, .imm 24#64, ())) fun (p3, ()) =>
              .store (t := i64) (.imm c3) (.var p3) k)))

/-- Branchless zero test on 4 limbs at `p`: returns `1#64` if all 4 limbs are `0`, else `0#64`. -/
def isZero4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  load4K p fun a0 a1 a2 a3 =>
    tqbe {
      %o01:l = or %a0, %a1
      %o23:l = or %a2, %a3
      %oall:l = or %o01, %o23
      %isz:b = ceql %oall, 0
      %z64:l = select %isz, 1, 0
      ⟨k z64⟩
    }

/-- Branchless zero test on 8 limbs (64-byte affine point) at `p`: returns `1#64` iff all 8 limbs
are `0`, else `0#64`. -/
def isZero8K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  load4K p fun a0 a1 a2 a3 =>
    offsetK p 32#64 fun p1 =>
      load4K p1 fun b0 b1 b2 b3 =>
        tqbe {
          %o01:l = or %a0, %a1
          %o23:l = or %a2, %a3
          %o45:l = or %b0, %b1
          %o67:l = or %b2, %b3
          %oa:l  = or %o01, %o23
          %ob:l  = or %o45, %o67
          %oall:l = or %oa, %ob
          %isz:b = ceql %oall, 0
          %z64:l = select %isz, 1, 0
          ⟨k z64⟩
        }

/-- Branchless 4-limb `< p256` check (`limbsVal [x0, x1, x2, x3] < p256`). -/
def ltP256EccK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  tqbe {
    %d0:l, %w0:b = subb %x0, imm ⟨P256ADX.p256_0⟩, false
    %d1:l, %w1:b = subb %x1, imm ⟨P256ADX.p256_1⟩, %w0
    %d2:l, %w2:b = subb %x2, imm ⟨P256ADX.p256_2⟩, %w1
    %d3:l, %w3:b = subb %x3, imm ⟨P256ADX.p256_3⟩, %w2
    ⟨k w3⟩
  }

/-- Branchless, secret-index-free extraction of bit `bitIdx` (`0 ≤ bitIdx < 256`) from 4 `u64`
limbs `[k0, k1, k2, k3]`. -/
def extractBit4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (k0 k1 k2 k3 bitIdx : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %widx:l = lshr %bitIdx, 6
    %sh:l = and %bitIdx, 63
    %is0:b = ceql %widx, 0
    %is1:b = ceql %widx, 1
    %is2:b = ceql %widx, 2
    %w23:l = select %is2, %k2, %k3
    %w123:l = select %is1, %k1, %w23
    %kw:l = select %is0, %k0, %w123
    %shifted:l = lshr %kw, %sh
    %bit:l = and %shifted, 1
    ⟨k bit⟩
  }

/-- Branchless 96-byte Jacobian point selection via 3 calls to `p256_selectznz`:
writes `if cond = 0 then pa else pb` into `out`. -/
def pointSelectK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out cond pa pb : V i64) (k : Expr V L rs) : Expr V L rs :=
  callVoid4K "p256_selectznz" out cond pa pb <|
    offsetK out 32#64 fun outY =>
    offsetK pa  32#64 fun paY =>
    offsetK pb  32#64 fun pbY =>
      callVoid4K "p256_selectznz" outY cond paY pbY <|
        offsetK out 64#64 fun outZ =>
        offsetK pa  64#64 fun paZ =>
        offsetK pb  64#64 fun pbZ =>
          callVoid4K "p256_selectznz" outZ cond paZ pbZ k

/-! ## 2. Iterated Squaring & Fermat Inversion (`p256_fe_sqr_n`, `p256_fe_inv`) -/

/-- `p256_fe_sqr_n(px, n)`: in-place `n`-fold Montgomery squaring (`n ≥ 1`, `px` is 32 B). -/
def p256FeSqrN : Func [i64, i64] [] :=
  tqbe(%px:l, %n:l) -> () {
    loop @lp(%cnt:l = %n) -> @done() {
      call $p256_sqr(%px, %px)
      %cnt1:l = sub %cnt, 1
      %more:b = cnel %cnt1, 0
      jnz %more, continue @lp(%cnt1), break @done()
    }
    ret
  }

/-- `p256_fe_inv(out, pa, ws)`: constant-time 255-squaring + 13-mul Montgomery Fermat inversion
`a^(p256 - 2)` matching `montInvChain` (`ws` = 192 B = 6 slots `e2, e4, e8, e16, e32, r`; supports
both disjoint `out ≠ pa` and in-place `out = pa`). -/
def p256FeInv : Func [i64, i64, i64] [] := fun _ _ (out, pa, ws, ()) =>
  offsetK ws 0#64   fun e2 =>
  offsetK ws 32#64  fun e4 =>
  offsetK ws 64#64  fun e8 =>
  offsetK ws 96#64  fun e16 =>
  offsetK ws 128#64 fun e32 =>
  offsetK ws 160#64 fun r =>
    -- e2 = sqr(a) * a
    callVoid2K "p256_sqr" r pa <|
    callVoid3K "p256_mul" e2 r pa <|
    -- e4 = sqr^2(e2) * e2
    copy4K r e2 <|
    callVoid2ImmK "p256_fe_sqr_n" r 2#64 <|
    callVoid3K "p256_mul" e4 r e2 <|
    -- e8 = sqr^4(e4) * e4
    copy4K r e4 <|
    callVoid2ImmK "p256_fe_sqr_n" r 4#64 <|
    callVoid3K "p256_mul" e8 r e4 <|
    -- e16 = sqr^8(e8) * e8
    copy4K r e8 <|
    callVoid2ImmK "p256_fe_sqr_n" r 8#64 <|
    callVoid3K "p256_mul" e16 r e8 <|
    -- e32 = sqr^16(e16) * e16
    copy4K r e16 <|
    callVoid2ImmK "p256_fe_sqr_n" r 16#64 <|
    callVoid3K "p256_mul" e32 r e16 <|
    -- r = sqr^32(e32) * a
    copy4K r e32 <|
    callVoid2ImmK "p256_fe_sqr_n" r 32#64 <|
    callVoid3K "p256_mul" r r pa <|
    -- r = sqr^96(r)
    callVoid2ImmK "p256_fe_sqr_n" r 96#64 <|
    -- r = sqr^32(r) * e32
    callVoid2ImmK "p256_fe_sqr_n" r 32#64 <|
    callVoid3K "p256_mul" r r e32 <|
    -- r = sqr^32(r) * e32
    callVoid2ImmK "p256_fe_sqr_n" r 32#64 <|
    callVoid3K "p256_mul" r r e32 <|
    -- r = sqr^16(r) * e16
    callVoid2ImmK "p256_fe_sqr_n" r 16#64 <|
    callVoid3K "p256_mul" r r e16 <|
    -- r = sqr^8(r) * e8
    callVoid2ImmK "p256_fe_sqr_n" r 8#64 <|
    callVoid3K "p256_mul" r r e8 <|
    -- r = sqr^4(r) * e4
    callVoid2ImmK "p256_fe_sqr_n" r 4#64 <|
    callVoid3K "p256_mul" r r e4 <|
    -- r = sqr^2(r) * e2
    callVoid2ImmK "p256_fe_sqr_n" r 2#64 <|
    callVoid3K "p256_mul" r r e2 <|
    -- out = sqr^2(r) * a
    callVoid2ImmK "p256_fe_sqr_n" r 2#64 <|
    callVoid3K "p256_mul" out r pa (.ret ())

/-! ## 3. Branchless Complete Jacobian Point Arithmetic (`neg`, `double`, `add`) -/

/-- `p256_point_neg(out, pp)`: branchless Jacobian point negation `(X, Y, Z) ↦ (X, -Y, Z)`
linking merged `p256_opp` (supports disjoint and `out = pp`). -/
def p256PointNeg : Func [i64, i64] [] := fun _ _ (out, pp, ()) =>
  copy4K out pp <|
  offsetK out 32#64 fun outY =>
  offsetK pp  32#64 fun pY =>
    callVoid2K "p256_opp" outY pY <|
    offsetK out 64#64 fun outZ =>
    offsetK pp  64#64 fun pZ =>
      copy4K outZ pZ (.ret ())

/-- `p256_point_double(out, pp, ws)`: branchless complete $a = -3$ Jacobian doubling
(`dbl-2001-b`, 3M + 5S, 0 branches, `ws` = 192 B = 6 slots `s0..s5`, supports disjoint and
in-place `out = pp`), matching `jacDoubleMont` step-for-step. -/
def p256PointDouble : Func [i64, i64, i64] [] := fun _ _ (out, pp, ws, ()) =>
  offsetK pp 0#64   fun x1 =>
  offsetK pp 32#64  fun y1 =>
  offsetK pp 64#64  fun z1 =>
  offsetK ws 0#64   fun s0 =>
  offsetK ws 32#64  fun s1 =>
  offsetK ws 64#64  fun s2 =>
  offsetK ws 96#64  fun s3 =>
  offsetK ws 128#64 fun s4 =>
  offsetK ws 160#64 fun s5 =>
    -- s0 = Z1^2 (delta), s1 = Y1^2 (gamma), s2 = X1 * gamma (beta)
    callVoid2K "p256_sqr" s0 z1 <|
    callVoid2K "p256_sqr" s1 y1 <|
    callVoid3K "p256_mul" s2 x1 s1 <|
    -- s3 = 3 * (X1 - delta) * (X1 + delta) (alpha)
    callVoid3K "p256_sub" s3 x1 s0 <|
    callVoid3K "p256_add" s4 x1 s0 <|
    callVoid3K "p256_mul" s5 s3 s4 <|
    callVoid3K "p256_add" s3 s5 s5 <|
    callVoid3K "p256_add" s3 s3 s5 <|
    -- s4 = 4 * beta, s5 = 8 * beta, s2 = alpha^2 - 8 * beta (X3)
    callVoid3K "p256_add" s4 s2 s2 <|
    callVoid3K "p256_add" s4 s4 s4 <|
    callVoid3K "p256_add" s5 s4 s4 <|
    callVoid2K "p256_sqr" s2 s3 <|
    callVoid3K "p256_sub" s2 s2 s5 <|
    -- s5 = (Y1 + Z1)^2 - gamma - delta (Z3)
    callVoid3K "p256_add" s5 y1 z1 <|
    callVoid2K "p256_sqr" s5 s5 <|
    callVoid3K "p256_sub" s5 s5 s1 <|
    callVoid3K "p256_sub" s5 s5 s0 <|
    -- s0 = 8 * gamma^2, s4 = alpha * (4 * beta - X3) - 8 * gamma^2 (Y3)
    callVoid2K "p256_sqr" s0 s1 <|
    callVoid3K "p256_add" s0 s0 s0 <|
    callVoid3K "p256_add" s0 s0 s0 <|
    callVoid3K "p256_add" s0 s0 s0 <|
    callVoid3K "p256_sub" s4 s4 s2 <|
    callVoid3K "p256_mul" s4 s3 s4 <|
    callVoid3K "p256_sub" s4 s4 s0 <|
    -- Store (X3, Y3, Z3) = (s2, s4, s5) into out (safe even when out = pp!)
    copy4K out s2 <|
    offsetK out 32#64 fun outY =>
      copy4K outY s4 <|
      offsetK out 64#64 fun outZ =>
        copy4K outZ s5 (.ret ())

/-- `p256_point_add(out, pp, pq, ws)`: branchless complete Jacobian addition (`0` branches,
`ws` = 384 B = 12 slots `s0..s11`: `s0..s5` scratch, `s6..s8` add result, `s9..s11` dbl result;
supports disjoint, `out = pp`, and `out = pq`), matching `jacAddMont` step-for-step. -/
def p256PointAdd : Func [i64, i64, i64, i64] [] := fun _ _ (out, pp, pq, ws, ()) =>
  offsetK ws 288#64 fun dblOut =>
    -- Step 1: compute dbl(pp) into ws[9..11] using ws[0..5] as scratch
    callVoid3K "p256_point_double" dblOut pp ws <|
    -- Step 2: raw Jacobian addition core into ws[6..8] using ws[0..5]
    offsetK pp 0#64   fun x1 =>
    offsetK pp 32#64  fun y1 =>
    offsetK pp 64#64  fun z1 =>
    offsetK pq 0#64   fun x2 =>
    offsetK pq 32#64  fun y2 =>
    offsetK pq 64#64  fun z2 =>
    offsetK ws 0#64   fun s0 =>
    offsetK ws 32#64  fun s1 =>
    offsetK ws 64#64  fun s2 =>
    offsetK ws 96#64  fun s3 =>
    offsetK ws 128#64 fun s4 =>
    offsetK ws 160#64 fun s5 =>
    offsetK ws 192#64 fun s6 =>
    offsetK ws 224#64 fun s7 =>
    offsetK ws 256#64 fun s8 =>
      callVoid2K "p256_sqr" s0 z1 <|          -- Z1^2
      callVoid2K "p256_sqr" s1 z2 <|          -- Z2^2
      callVoid3K "p256_mul" s2 x1 s1 <|       -- U1 = X1 * Z2^2
      callVoid3K "p256_mul" s3 x2 s0 <|       -- U2 = X2 * Z1^2
      callVoid3K "p256_mul" s1 s1 z2 <|       -- Z2^3
      callVoid3K "p256_mul" s4 y1 s1 <|       -- S1 = Y1 * Z2^3
      callVoid3K "p256_mul" s0 s0 z1 <|       -- Z1^3
      callVoid3K "p256_mul" s5 y2 s0 <|       -- S2 = Y2 * Z1^3
      callVoid3K "p256_sub" s0 s3 s2 <|       -- H = U2 - U1
      callVoid3K "p256_sub" s1 s5 s4 <|       -- R = S2 - S1
      isZero4K s0 fun hz =>
      isZero4K s1 fun rz =>
      .let_ (Op.mk (.and i64) (.var hz, .var rz, ())) fun (condDbl, ()) =>
      isZero4K z2 fun z2z =>
      isZero4K z1 fun z1z =>
        callVoid2K "p256_sqr" s3 s0 <|        -- H^2
        callVoid3K "p256_mul" s5 s0 s3 <|     -- H^3
        callVoid3K "p256_mul" s2 s2 s3 <|     -- V = U1 * H^2
        callVoid2K "p256_sqr" s3 s1 <|        -- R^2
        callVoid3K "p256_sub" s6 s3 s5 <|     -- R^2 - H^3
        callVoid3K "p256_sub" s6 s6 s2 <|     -- R^2 - H^3 - V
        callVoid3K "p256_sub" s6 s6 s2 <|     -- Xa = R^2 - H^3 - 2V
        callVoid3K "p256_sub" s2 s2 s6 <|     -- V - Xa
        callVoid3K "p256_mul" s2 s1 s2 <|     -- R * (V - Xa)
        callVoid3K "p256_mul" s4 s4 s5 <|     -- S1 * H^3
        callVoid3K "p256_sub" s7 s2 s4 <|     -- Ya = R * (V - Xa) - S1 * H^3
        callVoid3K "p256_mul" s8 z1 z2 <|     -- Z1 * Z2
        callVoid3K "p256_mul" s8 s8 s0 <|     -- Za = Z1 * Z2 * H
        -- Step 3: complete branchless selection into out
        pointSelectK s6 condDbl s6 dblOut <|
        pointSelectK s6 z2z s6 pp <|
        pointSelectK out z1z s6 pq (.ret ())

/-! ## 4. Constant-Time 256-Bit Scalar Multiplication & Byte Wrapper -/

/-- `p256_scalarmult(out, pscalar, ppt, ws)`: constant-time 256-bit double-and-add NIST P-256
scalar multiplication computing `(scalar, (x, y)) ↦ (ox, oy)` in standard affine `< p256`
coordinates (`ws` = 704 B = 22 slots: `0..383` sub-workspace, `384..479` `P`, `480..575` `acc`,
`576..671` `tmpPt`, `672..703` constant slot). Matches `p256ScalarMulMont` step-for-step. -/
def p256Scalarmult : Func [i64, i64, i64, i64] [] :=
  tqbe(%out:l, %pscalar:l, %ppt:l, %ws:l) -> () {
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
    -- Epilogue: affine conversion (X * Z^-2, Y * Z^-3) and Montgomery exit (* 1)
    call $p256_fe_inv(%pTmp, %pAccZ, %ws)
    %pTmpY:l = add %pTmp, 32
    %pTmpZ:l = add %pTmp, 64
    call $p256_sqr(%pTmpY, %pTmp)
    call $p256_mul(%pTmpZ, %pTmpY, %pTmp)
    call $p256_mul(%pTmpY, %pAcc, %pTmpY)
    call $p256_mul(%pTmpZ, %pAccY, %pTmpZ)
    use storeConst4K(%pCst, ⟨1#64⟩, ⟨0#64⟩, ⟨0#64⟩, ⟨0#64⟩)
    call $p256_mul(%out, %pTmpY, %pCst)
    %outY:l = add %out, 32
    call $p256_mul(%outY, %pTmpZ, %pCst)
    ret
  }

/-- 6-argument byte-buffer wrapper `(pscalar, slen, ppt, plen, pout, olen) -> rc` verifying
`slen = 32`, `plen = 64`, `olen = 768` (`64` B output + `704` B workspace), and `x, y < p256`
before invoking `p256_scalarmult(pout, pscalar, ppt, pout + 64)`. Serves both `NativeProc` and
`FastInterp` `Verified6`. -/
def p256ScalarmultBytes : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pscalar:l, %slen:l, %ppt:l, %plen:l, %pout:l, %olen:l) -> l {
    %oks =b ceql %slen, 32
    jnz %oks, {
      %okp =b ceql %plen, 64
      jnz %okp, {
        %oko =b ceql %olen, 768
        jnz %oko, {
          %x0:l, %x1:l, %x2:l, %x3:l <- load4K(%ppt)
          %ltx:b <- ltP256EccK(%x0, %x1, %x2, %x3)
          jnz %ltx, {
            %pptY:l = add %ppt, 32
            %y0:l, %y1:l, %y2:l, %y3:l <- load4K(%pptY)
            %lty:b <- ltP256EccK(%y0, %y1, %y2, %y3)
            jnz %lty, {
              %pws:l = add %pout, 64
              call $p256_scalarmult(%pout, %pscalar, %ppt, %pws)
              ret 1
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-! ## 5. Named `Fn`s and Acyclic `Module` Linking Merged `P256ADX` + `P256AddSub` -/

def p256FeSqrNFn : Fn :=
  ⟨"p256_fe_sqr_n", [i64, i64], [], p256FeSqrN⟩

def p256FeInvFn : Fn :=
  ⟨"p256_fe_inv", [i64, i64, i64], [], p256FeInv⟩

def p256PointNegFn : Fn :=
  ⟨"p256_point_neg", [i64, i64], [], p256PointNeg⟩

def p256PointDoubleFn : Fn :=
  ⟨"p256_point_double", [i64, i64, i64], [], p256PointDouble⟩

def p256PointAddFn : Fn :=
  ⟨"p256_point_add", [i64, i64, i64, i64], [], p256PointAdd⟩

def p256ScalarmultFn : Fn :=
  ⟨"p256_scalarmult", [i64, i64, i64, i64], [], p256Scalarmult⟩

def p256ScalarmultBytesFn : Fn :=
  ⟨"p256_scalarmult_bytes", [i64, i64, i64, i64, i64, i64], [i64], p256ScalarmultBytes⟩

/-- Complete 13-function acyclic NIST P-256 ECC module in topological call order, directly
linking the 6 merged field kernels from `P256ADXProg` and `P256AddSub`. -/
def p256EccMod : Module :=
  ⟨[p256MulFn, p256SqrFn, p256AddFn, p256SubFn, p256OppFn, p256SelectznzFn,
    p256FeSqrNFn, p256FeInvFn, p256PointNegFn, p256PointDoubleFn, p256PointAddFn,
    p256ScalarmultFn, p256ScalarmultBytesFn], [], []⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
