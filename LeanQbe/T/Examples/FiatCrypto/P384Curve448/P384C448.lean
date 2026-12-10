module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerK
public import LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math

/-!
# Wide-Limb PHOAS IR: NIST P-384 `6×64` Montgomery & Curve448 `8×56` Goldilocks (`P384C448`)

Straight-line branch-free PHOAS IR kernels for both wide-limb curves:
1. **NIST P-384 (`6×64` saturated word-by-word Montgomery over `Sat.SatK`)**:
   - `p384_mul(out, pa, pb)`: `6`-step interleaved word-by-word Montgomery multiply with
     zero-`mulx` shift-and-add quotient `(u0 <<< 32) + u0` + `condSubK 6` (`72` `umulw`s,
     `0` branches), refining `P384Curve448Math.p384_mul` limb-for-limb.
   - `p384_add(out, pa, pb)`: `addK` + `ofBool` + `condSubK 6` (`0` branches).
   - `p384_sub(out, pa, pb)`: `subBorrowK` + `addK p384` + `selectNK` (`0` branches).
2. **Curve448 (`8×56` unsaturated Goldilocks over `Core.LowerK`)**:
   - `c448_mul(out, pa, pb)`: subtraction-free Goldilocks Solinas `8×56` DAG lowered through
     `Core.LowerK` (`64` `umulw`s with CSE sharing `p8..p14` and `q7`, `0` branches), refining
     both `P384Curve448Math.c448_solinas_mul` and Karatsuba `c448_mul` limb-for-limb.
   - `c448_add(out, pa, pb)`: carried `8×56` Goldilocks addition (`0` branches).
   - `c448_sub(out, pa, pb)`: `4*p448`-balanced carried `8×56` subtraction (`0` branches).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P384Curve448

open LeanQbe.T
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.WideMath

@[expose] public section

/-! ## 1. NIST P-384 `6×64` Montgomery Combinators (`Sat.SatK`) -/

def p384_0 : BitVec 64 := 0x00000000ffffffff#64
def p384_1 : BitVec 64 := 0xffffffff00000000#64
def p384_2 : BitVec 64 := 0xfffffffffffffffe#64
def p384_3 : BitVec 64 := 0xffffffffffffffff#64
def p384_4 : BitVec 64 := 0xffffffffffffffff#64
def p384_5 : BitVec 64 := 0xffffffffffffffff#64

/-- `6`-limb immediate list of `p384`. -/
def p384Limbs6BV {V : Ty → Type} : List (Arg V i64) :=
  [.imm p384_0, .imm p384_1, .imm p384_2, .imm p384_3, .imm p384_4, .imm p384_5]

/-- `7`-limb zero-extended immediate list of `p384` for `condSubK 6`. -/
def p384Limbs7BV {V : Ty → Type} : List (Arg V i64) :=
  [.imm p384_0, .imm p384_1, .imm p384_2, .imm p384_3, .imm p384_4, .imm p384_5, .imm 0#64]

/-- Zero-`mulx` P-384 Montgomery quotient `q = (u0 <<< 32) + u0 = (u0 * (2^32 + 1)) mod 2^64`. -/
def p384Quot64K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (u0 : Arg V i64) (k : Arg V i64 → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (.shl i64) (u0, .imm 32#64, ())) fun (hi, ()) =>
    .let_ (Op.mk (.add i64) (u0, .var hi, ())) fun (q, ()) =>
      k (.var q)

/-- `7`-limb + carry-out `acc + ai * b` matching `P384Curve448Math.p384AddMulLimb` (`6` `umulw`). -/
def p384AddMulLimbK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) (ai : Arg V i64) (b : List (Arg V i64))
    (k : List (Arg V i64) → Arg V i64 → Expr V L rs) : Expr V L rs :=
  productScanRawK (acc.take 6) (b.map (ai, ·)) (.imm 0#64) (.imm false) (.imm false)
    fun lo6 h' c' o' =>
      addcOptK (acc.getD 6 (.imm 0#64)) h' c' fun t1 k1 =>
        addcOptK t1 (.imm 0#64) o' fun v6 k2 =>
          .let_ (Op.mk (.ofBool 64) (k1, ())) fun (k1w, ()) =>
            .let_ (Op.mk (.ofBool 64) (k2, ())) fun (k2w, ()) =>
              .let_ (Op.mk (.add i64) (.var k1w, .var k2w, ())) fun (v7, ()) =>
                k (lo6 ++ [v6]) (.var v7)

/-- Single `64`-bit P-384 Montgomery step matching `P384Curve448Math.p384MontStep7` (`6` umulw). -/
def p384MontStep7K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (u : List (Arg V i64)) (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  p384Quot64K (u.getD 0 (.imm 0#64)) fun q =>
    productScanRawK (u.take 6) (p384Limbs6BV.map (q, ·)) (.imm 0#64) (.imm false) (.imm false)
      fun lo6 h' c' o' =>
        addcOptK (u.getD 6 (.imm 0#64)) h' c' fun t1 k1 =>
          addcOptK t1 (.imm 0#64) o' fun r5 k2 =>
            .let_ (Op.mk (.ofBool 64) (k1, ())) fun (k1w, ()) =>
              .let_ (Op.mk (.ofBool 64) (k2, ())) fun (k2w, ()) =>
                .let_ (Op.mk (.add i64) (.var k1w, .var k2w, ())) fun (r6, ()) =>
                  k (lo6.tail ++ [r5, .var r6])

/-- Single interleaved word-by-word P-384 step matching `P384Curve448Math.p384WbwStep7`. -/
def p384WbwStep7K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) (ai : Arg V i64) (b : List (Arg V i64))
    (k : List (Arg V i64) → Expr V L rs) : Expr V L rs :=
  p384AddMulLimbK acc ai b fun u u7 =>
    p384MontStep7K u fun step =>
      .let_ (Op.mk (.add i64) (step.getD 6 (.imm 0#64), u7, ())) fun (r6, ()) =>
        k (step.take 6 ++ [.var r6])

/-- Unrolled word-by-word P-384 Montgomery loop over `as`. -/
def p384WbwLoopK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acc : List (Arg V i64)) (b : List (Arg V i64)) :
    List (Arg V i64) → (List (Arg V i64) → Expr V L rs) → Expr V L rs
  | [], k => k acc
  | ai :: rest, k =>
    p384WbwStep7K acc ai b fun acc' =>
      p384WbwLoopK acc' b rest k

/-- Register-level `6×64` P-384 Montgomery multiply (`72` `umulw`s, `0` branches). -/
def p384MulCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (as bs : List (Arg V i64)) (k : List (V i64) → Expr V L rs) : Expr V L rs :=
  p384WbwLoopK (List.replicate 7 (.imm 0#64)) bs as fun acc7 =>
    condSubK 6 acc7 p384Limbs7BV k

/-- Register-level `6×64` P-384 modular addition (`0` `umulw`s, `0` branches). -/
def p384AddCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (as bs : List (Arg V i64)) (k : List (V i64) → Expr V L rs) : Expr V L rs :=
  addK as bs fun s6 c =>
    .let_ (Op.mk (.ofBool 64) (c, ())) fun (c64, ()) =>
      condSubK 6 (s6 ++ [.var c64]) p384Limbs7BV k

/-- Register-level `6×64` P-384 modular subtraction (`0` `umulw`s, `0` branches). -/
def p384SubCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (as bs : List (Arg V i64)) (k : List (V i64) → Expr V L rs) : Expr V L rs :=
  subBorrowK as bs (.imm false) fun d6 bw =>
    addK d6 p384Limbs6BV fun s6 _ =>
      selectNK bw s6 d6 k

/-- `p384_mul(out, pa, pb)`: saturated `6×64` P-384 Montgomery multiply. -/
def p384Mul : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    loadNK 6 pa fun as =>
      loadNK 6 pb fun bs =>
        p384MulCoreK (as.map Arg.var) (bs.map Arg.var) fun zs =>
          storeNK out zs (.ret ())

/-- `p384_add(out, pa, pb)`: saturated `6×64` P-384 modular addition. -/
def p384Add : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    loadNK 6 pa fun as =>
      loadNK 6 pb fun bs =>
        p384AddCoreK (as.map Arg.var) (bs.map Arg.var) fun zs =>
          storeNK out zs (.ret ())

/-- `p384_sub(out, pa, pb)`: saturated `6×64` P-384 modular subtraction. -/
def p384Sub : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    loadNK 6 pa fun as =>
      loadNK 6 pb fun bs =>
        p384SubCoreK (as.map Arg.var) (bs.map Arg.var) fun zs =>
          storeNK out zs (.ret ())

/-! ## 2. Curve448 `8×56` Goldilocks Expression DAGs (`Core.LowerK`) -/

/-- Upper bound `2^57 - 1` (`0x1ffffffffffffff`) on every input limb of Curve448 `8×56` kernels. -/
def c448Hi57 : Nat := 0x1ffffffffffffff

/-- Input interval bounds for binary `8×56` Curve448 kernels (`16` inputs in `[0, 2^57 - 1]`). -/
def c448BinB (i : Nat) : Nat × Nat :=
  if i < 16 then (0, c448Hi57) else (0, W64)

/-- Goldilocks `8×56` carry propagation `[0..7, 0, 4]` matching `P384Curve448Math.c448CarryChain`
node-for-node (wrapping top carry `q7` into BOTH limb `0` and limb `4`). -/
def c448CarryChainE (c0 c1 c2 c3 c4 c5 c6 c7 : E) : List E :=
  let s0 := c0;            let t0 := E.low s0 56; let k0 := E.shr s0 56
  let s1 := E.add c1 k0;   let t1 := E.low s1 56; let k1 := E.shr s1 56
  let s2 := E.add c2 k1;   let t2 := E.low s2 56; let k2 := E.shr s2 56
  let s3 := E.add c3 k2;   let t3 := E.low s3 56; let k3 := E.shr s3 56
  let s4 := E.add c4 k3;   let t4 := E.low s4 56; let k4 := E.shr s4 56
  let s5 := E.add c5 k4;   let t5 := E.low s5 56; let k5 := E.shr s5 56
  let s6 := E.add c6 k5;   let t6 := E.low s6 56; let k6 := E.shr s6 56
  let s7 := E.add c7 k6;   let t7 := E.low s7 56; let q7 := E.shr s7 56
  let w0 := E.add t0 q7;   let r0 := E.low w0 56; let r1 := E.add t1 (E.shr w0 56)
  let w4 := E.add t4 q7;   let r4 := E.low w4 56; let r5 := E.add t5 (E.shr w4 56)
  [r0, r1, t2, t3, r4, r5, t6, t7]

/-- Subtraction-free Goldilocks Solinas `8×56` multiplication expression trees (`64` `umulw`s with
`LowerK` CSE sharing `p8..p14`, `s0..s7`, `q7`), matching `P384Curve448Math.c448_solinas_mul`
(and Karatsuba `c448_mul`) limb-for-limb. -/
def c448MulExprs : List E :=
  let a0 := E.var 0;  let a1 := E.var 1;  let a2 := E.var 2;  let a3 := E.var 3
  let a4 := E.var 4;  let a5 := E.var 5;  let a6 := E.var 6;  let a7 := E.var 7
  let b0 := E.var 8;  let b1 := E.var 9;  let b2 := E.var 10; let b3 := E.var 11
  let b4 := E.var 12; let b5 := E.var 13; let b6 := E.var 14; let b7 := E.var 15
  let p0  := E.mul a0 b0
  let p1  := E.add (E.mul a0 b1) (E.mul a1 b0)
  let p2  := E.add (E.add (E.mul a0 b2) (E.mul a1 b1)) (E.mul a2 b0)
  let p3  := E.add (E.add (E.add (E.mul a0 b3) (E.mul a1 b2)) (E.mul a2 b1)) (E.mul a3 b0)
  let p4  := E.add (E.add (E.add (E.add (E.mul a0 b4) (E.mul a1 b3)) (E.mul a2 b2))
               (E.mul a3 b1)) (E.mul a4 b0)
  let p5  := E.add (E.add (E.add (E.add (E.add (E.mul a0 b5) (E.mul a1 b4)) (E.mul a2 b3))
               (E.mul a3 b2)) (E.mul a4 b1)) (E.mul a5 b0)
  let p6  := E.add (E.add (E.add (E.add (E.add (E.add (E.mul a0 b6) (E.mul a1 b5))
               (E.mul a2 b4)) (E.mul a3 b3)) (E.mul a4 b2)) (E.mul a5 b1)) (E.mul a6 b0)
  let p7  := E.add (E.add (E.add (E.add (E.add (E.add (E.add (E.mul a0 b7) (E.mul a1 b6))
               (E.mul a2 b5)) (E.mul a3 b4)) (E.mul a4 b3)) (E.mul a5 b2)) (E.mul a6 b1))
               (E.mul a7 b0)
  let p8  := E.add (E.add (E.add (E.add (E.add (E.add (E.mul a1 b7) (E.mul a2 b6))
               (E.mul a3 b5)) (E.mul a4 b4)) (E.mul a5 b3)) (E.mul a6 b2)) (E.mul a7 b1)
  let p9  := E.add (E.add (E.add (E.add (E.add (E.mul a2 b7) (E.mul a3 b6)) (E.mul a4 b5))
               (E.mul a5 b4)) (E.mul a6 b3)) (E.mul a7 b2)
  let p10 := E.add (E.add (E.add (E.add (E.mul a3 b7) (E.mul a4 b6)) (E.mul a5 b5))
               (E.mul a6 b4)) (E.mul a7 b3)
  let p11 := E.add (E.add (E.add (E.mul a4 b7) (E.mul a5 b6)) (E.mul a6 b5)) (E.mul a7 b4)
  let p12 := E.add (E.add (E.mul a5 b7) (E.mul a6 b6)) (E.mul a7 b5)
  let p13 := E.add (E.mul a6 b7) (E.mul a7 b6)
  let p14 := E.mul a7 b7
  c448CarryChainE
    (E.add (E.add p0 p8) p12)
    (E.add (E.add p1 p9) p13)
    (E.add (E.add p2 p10) p14)
    (E.add p3 p11)
    (E.add (E.add p4 p8) (E.add p12 p12))
    (E.add (E.add p5 p9) (E.add p13 p13))
    (E.add (E.add p6 p10) (E.add p14 p14))
    (E.add p7 p11)

/-- Curve448 `8×56` carried modular addition expr trees matching `P384Curve448Math.c448_add`. -/
def c448AddExprs : List E :=
  c448CarryChainE
    (E.add (E.var 0) (E.var 8))  (E.add (E.var 1) (E.var 9))
    (E.add (E.var 2) (E.var 10)) (E.add (E.var 3) (E.var 11))
    (E.add (E.var 4) (E.var 12)) (E.add (E.var 5) (E.var 13))
    (E.add (E.var 6) (E.var 14)) (E.add (E.var 7) (E.var 15))

/-- Curve448 `8×56` `4*p448`-balanced carried subtraction expression trees matching
`P384Curve448Math.c448_sub`. -/
def c448SubExprs : List E :=
  c448CarryChainE
    (E.sub (E.add (E.var 0) (E.const 0x3fffffffffffffc)) (E.var 8))
    (E.sub (E.add (E.var 1) (E.const 0x3fffffffffffffc)) (E.var 9))
    (E.sub (E.add (E.var 2) (E.const 0x3fffffffffffffc)) (E.var 10))
    (E.sub (E.add (E.var 3) (E.const 0x3fffffffffffffc)) (E.var 11))
    (E.sub (E.add (E.var 4) (E.const 0x3fffffffffffff8)) (E.var 12))
    (E.sub (E.add (E.var 5) (E.const 0x3fffffffffffffc)) (E.var 13))
    (E.sub (E.add (E.var 6) (E.const 0x3fffffffffffffc)) (E.var 14))
    (E.sub (E.add (E.var 7) (E.const 0x3fffffffffffffc)) (E.var 15))

/-- Input pointer-offset table for binary `8`-limb Curve448 kernels `(pa, pb)`. -/
def c448BinIns {V : Ty → Type} (pa pb : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2), (pa, 3), (pa, 4), (pa, 5), (pa, 6), (pa, 7),
   (pb, 0), (pb, 1), (pb, 2), (pb, 3), (pb, 4), (pb, 5), (pb, 6), (pb, 7)]

/-- Shared binary `8`-limb Curve448 lowered kernel constructor (`Core.LowerK`). -/
def mkC448BinLowerFn (es : List E) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListK c448BinB (c448BinIns pa pb) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- `c448_mul(out, pa, pb)`: Curve448 `8×56` Goldilocks Solinas multiply (`Core.LowerK`). -/
def c448Mul : Func [i64, i64, i64] [] := mkC448BinLowerFn c448MulExprs

/-- `c448_add(out, pa, pb)`: Curve448 `8×56` carried modular addition (`Core.LowerK`). -/
def c448Add : Func [i64, i64, i64] [] := mkC448BinLowerFn c448AddExprs

/-- `c448_sub(out, pa, pb)`: Curve448 `8×56` balanced modular subtraction (`Core.LowerK`). -/
def c448Sub : Func [i64, i64, i64] [] := mkC448BinLowerFn c448SubExprs

/-! ## 3. Core `6`-Function Module -/

def p384MulFn : Fn := ⟨"p384_mul", [i64, i64, i64], [], p384Mul⟩
def p384AddFn : Fn := ⟨"p384_add", [i64, i64, i64], [], p384Add⟩
def p384SubFn : Fn := ⟨"p384_sub", [i64, i64, i64], [], p384Sub⟩
def c448MulFn : Fn := ⟨"c448_mul", [i64, i64, i64], [], c448Mul⟩
def c448AddFn : Fn := ⟨"c448_add", [i64, i64, i64], [], c448Add⟩
def c448SubFn : Fn := ⟨"c448_sub", [i64, i64, i64], [], c448Sub⟩

/-- Core `6`-function wide-limb module (`p384_{mul,add,sub}` + `c448_{mul,add,sub}`). -/
def p384C448Module : Module :=
  ⟨[p384MulFn, p384AddFn, p384SubFn, c448MulFn, c448AddFn, c448SubFn], [], [], []⟩

end

end LeanQbe.T.Examples.FiatCrypto.P384Curve448
