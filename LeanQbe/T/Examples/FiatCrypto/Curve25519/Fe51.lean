module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FiatCrypto.Core.Positional
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerK
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem

/-!
# Curve25519 5×51 Field Arithmetic (`FiatCrypto.Curve25519.Fe51`)

Unsaturated radix-`2^51` Curve25519 (`p = 2^255 - 19`, 5 limbs) kernels generated directly
from `Core.Positional` (`mulmod`, `squaremod`, `add`, `sub`, `chained_carries`) with carry
schedule `[0, 1, 2, 3, 4, 0, 1]` and 64-bit pre-scaling of `19 * b_j`, lowered directly
to PHOAS `LeanQbe.T.Func` via `lowerListK` / `lowerListSchedK`.

Tight/loose bounds and balance constants match BoringSSL's fiat-crypto header
`third_party/openssl/boringssl/src/third_party/fiat/curve25519_64.h`:
- `fe51TightHi = 2^51` (`0x8000000000000`)
- `fe51LooseHi = 3 * 2^51` (`0x18000000000000`)
- `fe51Balance = [0xfffffffffffda, 0xffffffffffffe, ..., 0xffffffffffffe]` (5 limbs)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open LeanQbe.T
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Kit

/-! ## 1. Field & Representation Parameters -/

/-- Number of limbs for Curve25519 5×51. -/
def fe51N : Nat := 5

/-- Positional weight `wt i = 2^(51 * i)`. -/
def fe51Wt (i : Nat) : Nat := 2 ^ (51 * i)

/-- Prime split `s = 2^255`. -/
def fe51S : Nat := 2 ^ 255

/-- Reduction constant list `c = [(1, 19)]`, giving `s - evalC c = 2^255 - 19`. -/
def fe51C : List (Nat × Nat) := [(1, 19)]

/-- Curve25519 field prime `2^255 - 19`. -/
def fe51P : Nat := 2 ^ 255 - 19

/-- Fiat-crypto carry schedule for 5×51 Curve25519. -/
def fe51Chain : List Nat := [0, 1, 2, 3, 4, 0, 1]

/-- Tight per-limb upper bound `2^51` (`0x8000000000000`). -/
def fe51TightHi : Nat := 2 ^ 51

/-- Loose per-limb upper bound `3 * 2^51` (`0x18000000000000`). -/
def fe51LooseHi : Nat := 3 * 2 ^ 51

/-- Modular zero balance vector `2 * p = 2 * (2^255 - 19)` for nonnegative subtraction. -/
def fe51BalanceNats : List Nat :=
  [0xfffffffffffda, 0xffffffffffffe, 0xffffffffffffe, 0xffffffffffffe, 0xffffffffffffe]

/-- Expression-tree balance vector for `Positional.sub`. -/
def fe51Balance : List E := fe51BalanceNats.map E.const

/-- Input interval bounds for binary loose-input kernels (`fe51_mul`). -/
def fe51BinLooseB (i : Nat) : Nat × Nat :=
  if i < 10 then (0, fe51LooseHi) else (0, W64)

/-- Input interval bounds for binary tight-input kernels (`fe51_add`, `fe51_sub`). -/
def fe51BinTightB (i : Nat) : Nat × Nat :=
  if i < 10 then (0, fe51TightHi) else (0, W64)

/-- Input interval bounds for unary loose-input kernels (`fe51_sqr`, `fe51_carry`). -/
def fe51UnaryLooseB (i : Nat) : Nat × Nat :=
  if i < 5 then (0, fe51LooseHi) else (0, W64)

/-- Input variable expressions `a[0..4]` and `b[0..4]`. -/
def fe51VarsA : List E := [E.var 0, E.var 1, E.var 2, E.var 3, E.var 4]
def fe51VarsB : List E := [E.var 5, E.var 6, E.var 7, E.var 8, E.var 9]

/-! ## 2. Positional-Generated Expression Trees -/

/-- Generated 5×51 carry-multiply expression trees (`loose × loose → tight`). -/
def fe51MulExprs : List E :=
  Positional.chained_carries fe51Wt fe51N fe51S fe51C
    (Positional.mulmod fe51Wt fe51S fe51C fe51N fe51VarsA fe51VarsB) fe51Chain

/-- Generated 5×51 carry-square expression trees (`loose → tight`). -/
def fe51SqrExprs : List E :=
  Positional.chained_carries fe51Wt fe51N fe51S fe51C
    (Positional.squaremod fe51Wt fe51S fe51C fe51N fe51VarsA) fe51Chain

/-- Generated 5×51 addition expression trees (`tight × tight → loose`). -/
def fe51AddExprs : List E :=
  Positional.add fe51Wt fe51N fe51VarsA fe51VarsB

/-- Generated 5×51 subtraction expression trees (`tight × tight → loose`, via `fe51Balance`). -/
def fe51SubExprs : List E :=
  Positional.sub fe51Wt fe51N fe51Balance fe51VarsA fe51VarsB

/-- Generated 5×51 carry-reduce expression trees (`loose → tight`). -/
def fe51CarryExprs : List E :=
  Positional.chained_carries fe51Wt fe51N fe51S fe51C fe51VarsA fe51Chain

/-! ## 3. Direct-to-PHOAS Lowered Kernels & Module -/

/-- Input pointer-offset table for binary 5-limb kernels `(pa, pb)`. -/
def fe51BinIns {V : Ty → Type} (pa pb : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2), (pa, 3), (pa, 4),
   (pb, 0), (pb, 1), (pb, 2), (pb, 3), (pb, 4)]

/-- Input pointer-offset table for unary 5-limb kernels `(pa)`. -/
def fe51UnaryIns {V : Ty → Type} (pa : V i64) : List (V i64 × Nat) :=
  [(pa, 0), (pa, 1), (pa, 2), (pa, 3), (pa, 4)]

/-- Shared binary 5-limb lowered kernel constructor. -/
def mkBinLowerFn (B : Nat → Nat × Nat) (es : List E) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListK B (fe51BinIns pa pb) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Shared unary 5-limb lowered kernel constructor. -/
def mkUnaryLowerFn (B : Nat → Nat × Nat) (es : List E) : Func [i64, i64] [] :=
  fun {_ _} (out, pa, ()) =>
    lowerListK B (fe51UnaryIns pa) (fun _ => false) false es []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Parameterized scheduled 5×51 carry-multiply (`order`/`swap`/`reload` free search inputs). -/
def fe51MulSched (order swap : List Nat) (reload : Bool) : Func [i64, i64, i64] [] :=
  fun {_ _} (out, pa, pb, ()) =>
    lowerListSchedK fe51BinLooseB (fe51BinIns pa pb) order swap reload fe51MulExprs []
      fun slots _ => storeArgsK out (slots.map Slot.loArg) (.ret ())

/-- Default 5×51 carry-multiply (`fe51_mul(out, pa, pb)`). -/
def fe51Mul : Func [i64, i64, i64] [] := mkBinLowerFn fe51BinLooseB fe51MulExprs

/-- Default 5×51 carry-square (`fe51_sqr(out, pa)`). -/
def fe51Sqr : Func [i64, i64] [] := mkUnaryLowerFn fe51UnaryLooseB fe51SqrExprs

/-- Default 5×51 limbwise add (`fe51_add(out, pa, pb)`). -/
def fe51Add : Func [i64, i64, i64] [] := mkBinLowerFn fe51BinTightB fe51AddExprs

/-- Default 5×51 balanced subtraction (`fe51_sub(out, pa, pb)`). -/
def fe51Sub : Func [i64, i64, i64] [] := mkBinLowerFn fe51BinTightB fe51SubExprs

/-- Default 5×51 carry reduction (`fe51_carry(out, pa)`). -/
def fe51Carry : Func [i64, i64] [] := mkUnaryLowerFn fe51UnaryLooseB fe51CarryExprs

def fe51MulFn   : Fn := ⟨"fe51_mul",   [i64, i64, i64], [], fe51Mul⟩
def fe51SqrFn   : Fn := ⟨"fe51_sqr",   [i64, i64],      [], fe51Sqr⟩
def fe51AddFn   : Fn := ⟨"fe51_add",   [i64, i64, i64], [], fe51Add⟩
def fe51SubFn   : Fn := ⟨"fe51_sub",   [i64, i64, i64], [], fe51Sub⟩
def fe51CarryFn : Fn := ⟨"fe51_carry", [i64, i64],      [], fe51Carry⟩

/-- Core 5-function Curve25519 5×51 QBE module. -/
def fe51Module : Module :=
  ⟨[fe51MulFn, fe51SqrFn, fe51AddFn, fe51SubFn, fe51CarryFn], [], [], []⟩

end LeanQbe.T.Examples.FiatCrypto.Curve25519
