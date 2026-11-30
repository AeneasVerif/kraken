/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Reference Definitions for `LeanLCNF` `BigNum` (`Runtime.Ref.BigNumMath`)

Pure Layer-A reference definitions shared by `Runtime.Spec.BigNum.*` and
`Runtime.Proofs.Lib.BigNumMath` (zero `Kraken`, `T.Logic`, `Frontend.C0`, `Src`, `Spec`, or
`Proof` imports; zero `theorem`/`lemma` declarations):

- `mpzMaxLimbs`, `limbLenNat`, `trimLenLoop`
- `cmpLimbsFixed`, `cmpLimbs`, `cmpResult64`
- `natArithRes`, `intMulDivRes`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Ref

/-- Maximum MPZ limb count supported by `LcnfC0Rt` (`268435448` total object bytes). -/
@[expose] def mpzMaxLimbs : Nat := 0x01fffffd

/-- Unique canonical limb count of `n : Nat` (`0` for `0`, `n.log2 / 64 + 1` for `n > 0`). -/
@[expose] def limbLenNat (n : Nat) : Nat :=
  if n = 0 then 0 else n.log2 / 64 + 1

/-- Pure mirror of `bn_trim(buf, n)` scanning downward from `n`. -/
@[expose] def trimLenLoop (xs : List (BitVec 64)) : Nat → Nat
  | 0 => 0
  | k + 1 => if xs[k]! == 0#64 then trimLenLoop xs k else k + 1

/-- Pure mirror of `bn_cmp_fixed(a, b, n)`. -/
@[expose] def cmpLimbsFixed (a b : List (BitVec 64)) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if a[k]! < b[k]! then -1
    else if b[k]! < a[k]! then 1
    else cmpLimbsFixed a b k

/-- Pure mirror of `bn_cmp(a, na, b, nb)`. -/
@[expose] def cmpLimbs (a : List (BitVec 64)) (na : Nat) (b : List (BitVec 64)) (nb : Nat) : Int :=
  let ta := trimLenLoop a na
  let tb := trimLenLoop b nb
  if ta < tb then -1
  else if tb < ta then 1
  else cmpLimbsFixed a b ta

/-- Comparison encoding returned by `bn_cmp_fixed` / `bn_cmp`: `-1#64`, `0#64`, or `1#64`. -/
@[expose] def cmpResult64 (x y : Nat) : BitVec 64 :=
  if x < y then (-1#64) else if x > y then 1#64 else 0#64

/-- Pure arithmetic result for `lcnf_nat_arith` opcodes `1..5` and `17` (pred). -/
@[expose] def natArithRes (op aVal bVal : Nat) : Nat :=
  if op = 1 then aVal + bVal
  else if op = 2 then aVal - bVal
  else if op = 3 then aVal * bVal
  else if op = 4 then aVal / bVal
  else if op = 5 then aVal % bVal
  else aVal - 1

/-- Pure signed result for `lcnf_int_muldiv` opcodes `6, 7, 8, 14, 15`. -/
@[expose] def intMulDivRes (op : Nat) (aVal bVal : Int) : Int :=
  if op = 6 then aVal * bVal
  else if op = 7 then aVal.ediv bVal
  else if op = 8 then aVal.emod bVal
  else if op = 14 then aVal.tdiv bVal
  else aVal.tmod bVal

end LeanQbe.T.LeanLCNF.Runtime.Ref

end
