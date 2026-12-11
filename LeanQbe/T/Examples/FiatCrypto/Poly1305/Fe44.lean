module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerK
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Math

/-!
# Poly1305 3×44 (44/43/43) Field Arithmetic (`FiatCrypto.Poly1305.Fe44`)

Unsaturated `3×44` (`44/43/43`, `p = 2^130 - 5`, weights `[1, 2^44, 2^87]`, carry schedule
`[0, 1, 2, 0, 1]`) Poly1305 kernels (`fe44_mul`, `fe44_sqr`, `fe44_add`, `fe44_sub`, `fe44_carry`)
wired directly onto Track A's memoized `Core.LowerK` (`lowerListK` / `lowerListSchedK`), matching
`Poly1305.Fe44Math` and `mit-plv/fiat-crypto`'s `poly1305_64.c` limb-for-limb.

Every pre-scaling (`b2 * 5`, `b1 * 10`, `b2 * 10`, `b1 * 2`, `x2 * 2`) and carry step fits in
`Slot.w` (`< 2^64`) and every product/accumulator fits in `Slot.d` (`< 2^96 < 2^128`), requiring
only `LowerK`'s baseline 13-row table.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Poly1305

open LeanQbe.T
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Per-Limb Bounds & Input Interval Functions -/

/-- Number of limbs for Poly1305 `3×44`. -/
def fe44N : Nat := 3

/-- Tight upper bound on limb 0 (`0x100000000000 = 2^44`). -/
def fe44TightHi0 : Nat := 0x100000000000

/-- Tight upper bound on limbs 1..2 (`0x80000000000 = 2^43`). -/
def fe44TightHi12 : Nat := 0x80000000000

/-- Loose upper bound on limb 0 (`0x300000000000 = 3 * 2^44`). -/
def fe44LooseHi0 : Nat := 0x300000000000

/-- Loose upper bound on limbs 1..2 (`0x180000000000 = 3 * 2^43`). -/
def fe44LooseHi12 : Nat := 0x180000000000

/-- Per-limb loose upper bounds `[0x300000000000, 0x180000000000, 0x180000000000]`. -/
def fe44LooseHis : List Nat := [fe44LooseHi0, fe44LooseHi12, fe44LooseHi12]

/-- Per-limb tight upper bounds `[0x100000000000, 0x80000000000, 0x80000000000]`. -/
def fe44TightHis : List Nat := [fe44TightHi0, fe44TightHi12, fe44TightHi12]

/-- Input interval bounds for binary loose-input kernels (`fe44_mul`). -/
def fe44BinLooseB (i : Nat) : Nat × Nat :=
  if i = 0 then (0, fe44LooseHi0)
  else if i < 3 then (0, fe44LooseHi12)
  else if i = 3 then (0, fe44LooseHi0)
  else if i < 6 then (0, fe44LooseHi12)
  else (0, W64)

/-- Input interval bounds for binary tight-input kernels (`fe44_add`, `fe44_sub`). -/
def fe44BinTightB (i : Nat) : Nat × Nat :=
  if i = 0 then (0, fe44TightHi0)
  else if i < 3 then (0, fe44TightHi12)
  else if i = 3 then (0, fe44TightHi0)
  else if i < 6 then (0, fe44TightHi12)
  else (0, W64)

/-- Input interval bounds for unary loose-input kernels (`fe44_sqr`, `fe44_carry`). -/
def fe44UnaryLooseB (i : Nat) : Nat × Nat :=
  if i = 0 then (0, fe44LooseHi0)
  else if i < 3 then (0, fe44LooseHi12)
  else (0, W64)

/-! ## 2. Poly1305 `3×44` Expression Trees (`Core.E`) -/

/-- Shared `[0, 1, 2, 0, 1]` carry-reduction chain on accumulators `(d0, d1, d2)` matching
`Fe44Math.fe44CarryReduceCore` and `poly1305_64.c:224-245` node-for-node. -/
def fe44CarryReduceCoreE (d0 d1 d2 : E) : List E :=
  let x11 := E.shr d0 44
  let x12 := E.low d0 44
  let x15 := E.add x11 d1
  let x16 := E.shr x15 43
  let x17 := E.low x15 43
  let x18 := E.add x16 d2
  let x19 := E.shr x18 43
  let x20 := E.low x18 43
  let x21 := E.mul x19 (E.const 5)
  let x22 := E.add x12 x21
  let x23 := E.shr x22 44
  let x24 := E.low x22 44
  let x25 := E.add x23 x17
  let x26 := E.shr x25 43
  let x27 := E.low x25 43
  let x28 := E.add x26 x20
  [x24, x27, x28]

/-- Poly1305 `3×44` carry-multiply expression trees (`loose × loose → carryOut/tight`,
matching `fiat_poly1305_carry_mul` limb-for-limb). -/
def fe44MulExprs : List E :=
  let a0 := E.var 0; let a1 := E.var 1; let a2 := E.var 2
  let b0 := E.var 3; let b1 := E.var 4; let b2 := E.var 5
  let x1  := E.mul a2 (E.mul b2 (E.const 5))
  let x2  := E.mul a2 (E.mul b1 (E.const 10))
  let x3  := E.mul a1 (E.mul b2 (E.const 10))
  let x4  := E.mul a2 b0
  let x5  := E.mul a1 (E.mul b1 (E.const 2))
  let x6  := E.mul a1 b0
  let x7  := E.mul a0 b2
  let x8  := E.mul a0 b1
  let x9  := E.mul a0 b0
  let x10 := E.add x9 (E.add x3 x2)
  let x13 := E.add x7 (E.add x5 x4)
  let x14 := E.add x8 (E.add x6 x1)
  fe44CarryReduceCoreE x10 x14 x13

/-- Poly1305 `3×44` carry-square expression trees (`loose → carryOut/tight`, 6 wide products,
matching `fiat_poly1305_carry_square` limb-for-limb). -/
def fe44SqrExprs : List E :=
  let a0 := E.var 0; let a1 := E.var 1; let a2 := E.var 2
  let x1  := E.mul a2 (E.const 5)
  let x2  := E.mul x1 (E.const 2)
  let x3  := E.mul a2 (E.const 2)
  let x4  := E.mul a1 (E.const 2)
  let x5  := E.mul a2 x1
  let x6  := E.mul a1 (E.mul x2 (E.const 2))
  let x7  := E.mul a1 x4
  let x8  := E.mul a0 x3
  let x9  := E.mul a0 x4
  let x10 := E.mul a0 a0
  let x11 := E.add x10 x6
  let x14 := E.add x8 x7
  let x15 := E.add x9 x5
  fe44CarryReduceCoreE x11 x15 x14

/-- Unsaturated `3×44` limbwise addition expression trees (`tight × tight → loose`). -/
def fe44AddExprs : List E :=
  [E.add (E.var 0) (E.var 3),
   E.add (E.var 1) (E.var 4),
   E.add (E.var 2) (E.var 5)]

/-- Balanced `3×44` subtraction expression trees (`tight × tight → loose`, via `2 * p_poly1305`). -/
def fe44SubExprs : List E :=
  [E.sub (E.add (E.const fe44Balance.l0) (E.var 0)) (E.var 3),
   E.sub (E.add (E.const fe44Balance.l1) (E.var 1)) (E.var 4),
   E.sub (E.add (E.const fe44Balance.l2) (E.var 2)) (E.var 5)]

/-- Pure 64-bit `[0, 1, 2, 0, 1]` carry reduction expression trees (`loose → carryOut/tight`). -/
def fe44CarryExprs : List E :=
  fe44CarryReduceCoreE (E.var 0) (E.var 1) (E.var 2)

/-! ## 3. Direct-to-PHOAS Lowered Kernels & Module (`Core.LowerK`) -/

/-- Input pointer-offset table for binary 3-limb kernels `(pa, pb)`. -/
def fe44BinIns {V : Ty → Type} (pa pb : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2), (pb, 0), (pb, 1), (pb, 2)]

/-- Input pointer-offset table for unary 3-limb kernels `(pa)`. -/
def fe44UnaryIns {V : Ty → Type} (pa : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2)]

/-- Shared binary 3-limb lowered kernel constructor. -/
def mkFe44BinLowerFn (B : Nat → Nat × Nat) (es : List E) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListK B (fe44BinIns pa pb) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Shared unary 3-limb lowered kernel constructor. -/
def mkFe44UnaryLowerFn (B : Nat → Nat × Nat) (es : List E) : Func [i64, i64] [] :=
  fun {_ _} (out, pa, ()) =>
    lowerListK B (fe44UnaryIns pa) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Parameterized scheduled `3×44` carry-multiply (`order`/`swap`/`reload` search inputs). -/
def fe44MulSched (order swap : List Nat) (reload : Bool) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListSchedK fe44BinLooseB (fe44BinIns pa pb) order swap reload fe44MulExprs []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Default `3×44` carry-multiply (`fe44_mul(out, pa, pb)`). -/
def fe44Mul : Func [i64, i64, i64] [] := mkFe44BinLowerFn fe44BinLooseB fe44MulExprs

/-- Default `3×44` carry-square (`fe44_sqr(out, pa)`). -/
def fe44Sqr : Func [i64, i64] [] := mkFe44UnaryLowerFn fe44UnaryLooseB fe44SqrExprs

/-- Default `3×44` limbwise addition (`fe44_add(out, pa, pb)`). -/
def fe44Add : Func [i64, i64, i64] [] := mkFe44BinLowerFn fe44BinTightB fe44AddExprs

/-- Default `3×44` balanced subtraction (`fe44_sub(out, pa, pb)`). -/
def fe44Sub : Func [i64, i64, i64] [] := mkFe44BinLowerFn fe44BinTightB fe44SubExprs

/-- Default `3×44` carry reduction (`fe44_carry(out, pa)`). -/
def fe44Carry : Func [i64, i64] [] := mkFe44UnaryLowerFn fe44UnaryLooseB fe44CarryExprs

def fe44MulFn   : Fn := ⟨"fe44_mul",   [i64, i64, i64], [], fe44Mul⟩
def fe44SqrFn   : Fn := ⟨"fe44_sqr",   [i64, i64],      [], fe44Sqr⟩
def fe44AddFn   : Fn := ⟨"fe44_add",   [i64, i64, i64], [], fe44Add⟩
def fe44SubFn   : Fn := ⟨"fe44_sub",   [i64, i64, i64], [], fe44Sub⟩
def fe44CarryFn : Fn := ⟨"fe44_carry", [i64, i64],      [], fe44Carry⟩

/-- Core 5-function Poly1305 3×44 QBE module. -/
def fe44Module : Module :=
  ⟨[fe44MulFn, fe44SqrFn, fe44AddFn, fe44SubFn, fe44CarryFn], [], [], []⟩

end LeanQbe.T.Examples.FiatCrypto.Poly1305
