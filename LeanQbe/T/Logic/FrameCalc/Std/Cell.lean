module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# `framecalc` standard module: `Cell`

`cell64 a v` unfolds to its bytes on demand (Pass 2) and folds back for repack. A target cell
with an unknown value decodes it from an 8-byte buffer (`cell64_of_bytes`, backward; `pass3`
tries `←` rules before `=` equations, so a target with a known value falls through to the
equation).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

open Std Std.ExtHashMap LeanQbe.T

theorem ofBytes_toBytes_mod (n : Nat) (v : Int) :
    Int.ofBytes (Int.toBytes n v) = v % (2 : Int) ^ (8 * n) :=
  ofBytes_toBytes n v

attribute [scoped grind hom] ofBytes_toBytes_mod

theorem toBytes_ofInt_ofBytes {bs : List UInt8} (n k : Nat) (hn : n = 8 * k)
    (hl : bs.length = k) :
    Int.toBytes k (BitVec.ofInt n (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt, show (2 : Nat) ^ n = 256 ^ k by
    subst hn; rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  exact Int.toBytes_bmod_ofBytes k bs hl

/-- Cell decoding: an 8-byte buffer is a cell holding its decoded value. -/
@[framecalc ←] theorem cell64_of_bytes (a : BitVec 64) (bs : List UInt8)
    (hl : Later (bs.length = 8)) (m : Mem 64) (h : bytes a bs m) :
    cell64 a (BitVec.ofInt 64 (Int.ofBytes bs)) m := by
  show bytes a (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt) m
  rw [toBytes_ofInt_ofBytes 64 8 rfl hl]; exact h

@[framecalc] theorem cell64_eq_bytes (a v : BitVec 64) :
    cell64 a v = bytes a (Int.toBytes 8 v.toInt) := rfl

end LeanQbe.T.FC
