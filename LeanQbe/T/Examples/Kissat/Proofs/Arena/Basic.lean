/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base

/-!
# Shared Pure Helper Lemmas for `Proofs.Arena` (`Proofs.Arena.Basic`)

Pure BitVec and `arenaNextOff` / `arenaSkipShrk` / `arenaHdrWord` lemmas (`0` `Src.*` imports,
`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Arena

open LeanQbe.T.Examples.Kissat.Spec.Arena

public theorem arenaNextOff_ge_skip {ar : List (BitVec 32)} {alen cref : Nat}
    (hle1 : ¬ (cref + 3 > alen)) (p : Nat)
    (hp : p = cref + 3 + (ar[cref + 2]?.getD 0#32).toNat)
    (hle2 : ¬ (p > alen))
    (hshrk : (ar[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32) :
    arenaNextOff ar alen cref = arenaSkipShrk ar alen p (alen - p) := by
  unfold arenaNextOff
  simp only [hle1, ↓reduceIte, ← hp, hle2, hshrk, ne_eq, not_false_eq_true]

public theorem arenaSkipShrk_step {ar : List (BitVec 32)} {alen p : Nat}
    (hlt : p < alen) (_hfl : 0 < alen - p) :
    arenaSkipShrk ar alen p (alen - p) =
      if ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 then
        arenaSkipShrk ar alen (p + 1) (alen - (p + 1))
      else p + 1 := by
  have hk : alen - p = (alen - (p + 1)) + 1 := by omega
  conv => lhs; rw [hk]; unfold arenaSkipShrk
  simp only [hlt, ↓reduceIte]

private theorem bv32_eq_and_7ffff {x : BitVec 32} (hx : x.toNat ≤ 0x7FFFF) :
    x = x &&& 0x7FFFF#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases h19 : i < 19
  · have hm : ∀ j < 19, (0x7FFFF#32 : BitVec 32).getLsbD j = true := by decide
    simp [hm i h19]
  · have hlt : x.toNat < 2 ^ i :=
      Nat.lt_of_le_of_lt hx (Nat.lt_of_lt_of_le (by decide : 0x7FFFF < 2 ^ 19)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hxf : x.getLsbD i = false := Nat.testBit_lt_two_pow hlt
    simp [hxf]

private theorem bv32_or_and_distrib (a b c : BitVec 32) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

public theorem arenaHdrWord_and_shrk_zero (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00800000#32) = 0#32 := by
  unfold arenaHdrWord
  have hle : (if glue > 0x7FFFF#32 then 0x7FFFF#32 else glue).toNat ≤ 0x7FFFF := by
    split <;> simp_all <;> bv_omega
  rw [bv32_or_and_distrib, bv32_eq_and_7ffff hle, BitVec.and_assoc,
    show (0x7FFFF#32 &&& 0x00800000#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero]
  cases red <;> decide

public theorem arenaHdrWord_and_garb_zero (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00080000#32) = 0#32 := by
  unfold arenaHdrWord
  have hle : (if glue > 0x7FFFF#32 then 0x7FFFF#32 else glue).toNat ≤ 0x7FFFF := by
    split <;> simp_all <;> bv_omega
  rw [bv32_or_and_distrib, bv32_eq_and_7ffff hle, BitVec.and_assoc,
    show (0x7FFFF#32 &&& 0x00080000#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero]
  cases red <;> decide

public theorem arenaHdrWord_and_red_iff (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00400000#32) ≠ 0#32 ↔ red = true := by
  unfold arenaHdrWord
  have hle : (if glue > 0x7FFFF#32 then 0x7FFFF#32 else glue).toNat ≤ 0x7FFFF := by
    split <;> simp_all <;> bv_omega
  rw [bv32_or_and_distrib, bv32_eq_and_7ffff hle, BitVec.and_assoc,
    show (0x7FFFF#32 &&& 0x00400000#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero]
  cases red <;> decide

end LeanQbe.T.Examples.Kissat.Proofs.Arena
