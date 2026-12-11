module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerK
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Math

/-!
# Secp256k1 5×52 Dettman Field Arithmetic (`FiatCrypto.Secp256k1.Fe52`)

Unsaturated `5×52` (`52/52/52/52/48`, `p = 2^256 - 2^32 - 977`) Secp256k1 kernels
(`fe52_mul`, `fe52_sqr`, `fe52_add`, `fe52_sub`, `fe52_carry`) wired directly onto Track A's
memoized `Core.LowerK` (`lowerListK` / `lowerListSchedK`), matching `Secp256k1.Fe52Math` and
`mit-plv/fiat-crypto`'s `fiat_secp256k1_dettman_mul`/`_square` limb-for-limb.

Per `Dettman.secp256k1_lowerK_no_d_mul_k_or_shr_d` and `Fe52Math.Fe52CoreDagSafe`, every node in
`fe52MulExprs`, `fe52SqrExprs`, `fe52AddExprs`, `fe52SubExprs`, and `fe52CarryExprs` fits inside
`LowerK`'s baseline 13-row table with zero `d * k` and zero `shr → d` operations.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Secp256k1

open LeanQbe.T
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Dettman
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Per-Limb Bounds & Input Interval Functions -/

/-- Number of limbs for Secp256k1 `5×52`. -/
def fe52N : Nat := 5

/-- Tight upper bound on limbs `0..3` (`2 * 0xfffffffffffff = 0x1ffffffffffffe`, mag 1). -/
def fe52TightHi03 : Nat := 2 * 0xfffffffffffff

/-- Tight upper bound on limb `4` (`2 * 0xffffffffffff = 0x1fffffffffffe`, mag 1). -/
def fe52TightHi4 : Nat := 2 * 0xffffffffffff

/-- Loose upper bound on limbs `0..3` (`16 * 0xfffffffffffff = 0xfffffffffffff0`, mag 8). -/
def fe52LooseHi03 : Nat := 16 * 0xfffffffffffff

/-- Loose upper bound on limb `4` (`16 * 0xffffffffffff = 0xffffffffffff0`, mag 8). -/
def fe52LooseHi4 : Nat := 16 * 0xffffffffffff

/-- Per-limb loose upper bounds `[l0..l3 ≤ 0xfffffffffffff0, l4 ≤ 0xffffffffffff0]`. -/
def fe52LooseHis : List Nat :=
  [fe52LooseHi03, fe52LooseHi03, fe52LooseHi03, fe52LooseHi03, fe52LooseHi4]

/-- Per-limb tight upper bounds `[l0..l3 ≤ 0x1ffffffffffffe, l4 ≤ 0x1fffffffffffe]`. -/
def fe52TightHis : List Nat :=
  [fe52TightHi03, fe52TightHi03, fe52TightHi03, fe52TightHi03, fe52TightHi4]

/-- Input interval bounds for binary loose-input kernels (`fe52_mul`). -/
def fe52BinLooseB (i : Nat) : Nat × Nat :=
  if i < 4 then (0, fe52LooseHi03)
  else if i = 4 then (0, fe52LooseHi4)
  else if i < 9 then (0, fe52LooseHi03)
  else if i = 9 then (0, fe52LooseHi4)
  else (0, W64)

/-- Input interval bounds for binary tight-input kernels (`fe52_add`, `fe52_sub`). -/
def fe52BinTightB (i : Nat) : Nat × Nat :=
  if i < 4 then (0, fe52TightHi03)
  else if i = 4 then (0, fe52TightHi4)
  else if i < 9 then (0, fe52TightHi03)
  else if i = 9 then (0, fe52TightHi4)
  else (0, W64)

/-- Input interval bounds for unary loose-input kernels (`fe52_sqr`, `fe52_carry`). -/
def fe52UnaryLooseB (i : Nat) : Nat × Nat :=
  if i < 4 then (0, fe52LooseHi03)
  else if i = 4 then (0, fe52LooseHi4)
  else (0, W64)

/-! ## 2. Dettman 5×52 Expression Trees (`Core.E`) -/

/-- Shared Dettman reduction core on 9 diagonal partial-product sums `d0..d8`
matching `Fe52Math.fe52ReduceCore` and `secp256k1_dettman_64.c:78-115` node-for-node. -/
def fe52ReduceCoreE (d0 d1 d2 d3 d4 d5 d6 d7 d8 : E) : List E :=
  let x1  := d8
  let x2  := E.shr x1 64
  let x3  := E.low x1 64
  let x4  := E.add d3 (E.mul x3 (E.const 0x1000003d10))
  let x5  := E.shr x4 52
  let x6  := E.low x4 52
  let x7  := E.add (E.add x5 d4) (E.mul x2 (E.const 0x1000003d10000))
  let x8  := E.shr x7 52
  let x9  := E.low x7 52
  let x10 := E.add x8 d5
  let x11 := E.shr x10 52
  let x12 := E.low x10 52
  let x13 := E.shr x9 48
  let x14 := E.low x9 48
  let x15 := E.add d0 (E.mul (E.add x13 (E.mul x12 (E.const 16))) (E.const 0x1000003d1))
  let x16 := E.shr x15 52
  let x17 := E.low x15 52
  let x18 := E.add x11 d6
  let x19 := E.shr x18 52
  let x20 := E.low x18 52
  let x21 := E.add (E.add x16 d1) (E.mul x20 (E.const 0x1000003d10))
  let x22 := E.shr x21 52
  let x23 := E.low x21 52
  let x24 := E.add x19 d7
  let x25 := E.shr x24 64
  let x26 := E.low x24 64
  let x27 := E.add (E.add x22 d2) (E.mul x26 (E.const 0x1000003d10))
  let x28 := E.shr x27 52
  let x29 := E.low x27 52
  let x30 := E.add (E.add x28 x6) (E.mul x25 (E.const 0x1000003d10000))
  let x31 := E.shr x30 52
  let x32 := E.low x30 52
  let x33 := E.add x31 x14
  [x17, x23, x29, x32, x33]

/-- Dettman 5×52 carry-multiply expression trees (`loose × loose → reduced/tight`). -/
def fe52MulExprs : List E :=
  let a0 := E.var 0; let a1 := E.var 1; let a2 := E.var 2; let a3 := E.var 3; let a4 := E.var 4
  let b0 := E.var 5; let b1 := E.var 6; let b2 := E.var 7; let b3 := E.var 8; let b4 := E.var 9
  fe52ReduceCoreE
    (E.mul a0 b0)
    (E.add (E.mul a0 b1) (E.mul a1 b0))
    (E.add (E.add (E.mul a0 b2) (E.mul a1 b1)) (E.mul a2 b0))
    (E.add (E.add (E.add (E.mul a0 b3) (E.mul a1 b2)) (E.mul a2 b1)) (E.mul a3 b0))
    (E.add (E.add (E.add (E.add (E.mul a0 b4) (E.mul a1 b3)) (E.mul a2 b2))
      (E.mul a3 b1)) (E.mul a4 b0))
    (E.add (E.add (E.add (E.mul a1 b4) (E.mul a2 b3)) (E.mul a3 b2)) (E.mul a4 b1))
    (E.add (E.add (E.mul a2 b4) (E.mul a3 b3)) (E.mul a4 b2))
    (E.add (E.mul a3 b4) (E.mul a4 b3))
    (E.mul a4 b4)

/-- Dettman 5×52 carry-square expression trees (`loose → reduced/tight`, 15 wide products). -/
def fe52SqrExprs : List E :=
  let a0 := E.var 0; let a1 := E.var 1; let a2 := E.var 2; let a3 := E.var 3; let a4 := E.var 4
  let x1 := E.mul a3 (E.const 2)
  let x2 := E.mul a2 (E.const 2)
  let x3 := E.mul a1 (E.const 2)
  let x4 := E.mul a0 (E.const 2)
  fe52ReduceCoreE
    (E.mul a0 a0)
    (E.mul x4 a1)
    (E.add (E.mul x4 a2) (E.mul a1 a1))
    (E.add (E.mul x4 a3) (E.mul x3 a2))
    (E.add (E.add (E.mul x4 a4) (E.mul x3 a3)) (E.mul a2 a2))
    (E.add (E.mul x3 a4) (E.mul x2 a3))
    (E.add (E.mul x2 a4) (E.mul a3 a3))
    (E.mul x1 a4)
    (E.mul a4 a4)

/-- Unsaturated 5×52 limbwise addition expression trees (`tight × tight → loose`). -/
def fe52AddExprs : List E :=
  [E.add (E.var 0) (E.var 5),
   E.add (E.var 1) (E.var 6),
   E.add (E.var 2) (E.var 7),
   E.add (E.var 3) (E.var 8),
   E.add (E.var 4) (E.var 9)]

/-- Balanced 5×52 subtraction expression trees (`tight × tight → loose`, via `4 * p_secp256k1`). -/
def fe52SubExprs : List E :=
  [E.sub (E.add (E.const fe52Balance.l0) (E.var 0)) (E.var 5),
   E.sub (E.add (E.const fe52Balance.l1) (E.var 1)) (E.var 6),
   E.sub (E.add (E.const fe52Balance.l2) (E.var 2)) (E.var 7),
   E.sub (E.add (E.const fe52Balance.l3) (E.var 3)) (E.var 8),
   E.sub (E.add (E.const fe52Balance.l4) (E.var 4)) (E.var 9)]

/-- Weak carry / normalization expression trees (`loose → reduced/tight`, pure 64-bit). -/
def fe52CarryExprs : List E :=
  let a0 := E.var 0; let a1 := E.var 1; let a2 := E.var 2; let a3 := E.var 3; let a4 := E.var 4
  let x  := E.shr a4 48
  let t4 := E.low a4 48
  let t0 := E.add a0 (E.mul x (E.const 0x1000003d1))
  let r0 := E.low t0 52
  let t1 := E.add a1 (E.shr t0 52)
  let r1 := E.low t1 52
  let t2 := E.add a2 (E.shr t1 52)
  let r2 := E.low t2 52
  let t3 := E.add a3 (E.shr t2 52)
  let r3 := E.low t3 52
  let r4 := E.add t4 (E.shr t3 52)
  [r0, r1, r2, r3, r4]

/-! ## 3. Direct-to-PHOAS Lowered Kernels & Module (`Core.LowerK`) -/

/-- Input pointer-offset table for binary 5-limb kernels `(pa, pb)`. -/
def fe52BinIns {V : Ty → Type} (pa pb : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2), (pa, 3), (pa, 4),
   (pb, 0), (pb, 1), (pb, 2), (pb, 3), (pb, 4)]

/-- Input pointer-offset table for unary 5-limb kernels `(pa)`. -/
def fe52UnaryIns {V : Ty → Type} (pa : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2), (pa, 3), (pa, 4)]

/-- Shared binary 5-limb lowered kernel constructor. -/
def mkFe52BinLowerFn (B : Nat → Nat × Nat) (es : List E) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListK B (fe52BinIns pa pb) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Shared unary 5-limb lowered kernel constructor. -/
def mkFe52UnaryLowerFn (B : Nat → Nat × Nat) (es : List E) : Func [i64, i64] [] :=
  fun {_ _} (out, pa, ()) =>
    lowerListK B (fe52UnaryIns pa) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Parameterized scheduled 5×52 Dettman multiply (`order`/`swap`/`reload` search inputs). -/
def fe52MulSched (order swap : List Nat) (reload : Bool) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListSchedK fe52BinLooseB (fe52BinIns pa pb) order swap reload fe52MulExprs []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Default 5×52 Dettman carry-multiply (`fe52_mul(out, pa, pb)`). -/
def fe52Mul : Func [i64, i64, i64] [] := mkFe52BinLowerFn fe52BinLooseB fe52MulExprs

/-- Default 5×52 Dettman carry-square (`fe52_sqr(out, pa)`). -/
def fe52Sqr : Func [i64, i64] [] := mkFe52UnaryLowerFn fe52UnaryLooseB fe52SqrExprs

/-- Default 5×52 limbwise addition (`fe52_add(out, pa, pb)`). -/
def fe52Add : Func [i64, i64, i64] [] := mkFe52BinLowerFn fe52BinTightB fe52AddExprs

/-- Default 5×52 balanced subtraction (`fe52_sub(out, pa, pb)`). -/
def fe52Sub : Func [i64, i64, i64] [] := mkFe52BinLowerFn fe52BinTightB fe52SubExprs

/-- Default 5×52 weak carry reduction (`fe52_carry(out, pa)`). -/
def fe52Carry : Func [i64, i64] [] := mkFe52UnaryLowerFn fe52UnaryLooseB fe52CarryExprs

def fe52MulFn   : Fn := ⟨"fe52_mul",   [i64, i64, i64], [], fe52Mul⟩
def fe52SqrFn   : Fn := ⟨"fe52_sqr",   [i64, i64],      [], fe52Sqr⟩
def fe52AddFn   : Fn := ⟨"fe52_add",   [i64, i64, i64], [], fe52Add⟩
def fe52SubFn   : Fn := ⟨"fe52_sub",   [i64, i64, i64], [], fe52Sub⟩
def fe52CarryFn : Fn := ⟨"fe52_carry", [i64, i64],      [], fe52Carry⟩

/-- Core 5-function Secp256k1 5×52 QBE module. -/
def fe52Module : Module :=
  ⟨[fe52MulFn, fe52SqrFn, fe52AddFn, fe52SubFn, fe52CarryFn], [], [], []⟩

end LeanQbe.T.Examples.FiatCrypto.Secp256k1
