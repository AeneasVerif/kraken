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

public theorem arenaHdrWord_and_shrk_zero (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00800000#32) = 0#32 := by
  unfold arenaHdrWord; rw [BitVec.and_or_distrib_right]; cases red <;> grind

public theorem arenaHdrWord_and_garb_zero (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00080000#32) = 0#32 := by
  unfold arenaHdrWord; rw [BitVec.and_or_distrib_right]; cases red <;> grind

public theorem arenaHdrWord_and_red_iff (glue : BitVec 32) (red : Bool) :
    (arenaHdrWord glue red &&& 0x00400000#32) ≠ 0#32 ↔ red = true := by
  unfold arenaHdrWord; rw [BitVec.and_or_distrib_right]; cases red <;> grind

end LeanQbe.T.Examples.Kissat.Proofs.Arena
