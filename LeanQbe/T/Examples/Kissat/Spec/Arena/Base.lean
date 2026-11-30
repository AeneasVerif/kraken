/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Arena Invariants & Pure Traversal Offsets (`Spec.Arena.Base`)

Defines `ArenaOk`, `arenaHdrWord`, `arenaSkipShrk`, and `arenaNextOff` shared by the per-function
specifications under `Spec/Arena/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `Spec`
function contracts).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Arena

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Minimal spatial/index invariant for `FullHdr.arena` (`u32[arena_cap]`). -/
structure ArenaOk (h : FullHdr) (ar : List (BitVec 32)) : Prop where
  len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  cap : ar.length = h.arena_cap.toNat
  cap_lt : h.arena_cap.toNat < 2 ^ 62

/-- Clause header word encoded by `kissat_allocate_clause(h, sz, glue, red)`. -/
@[expose] def arenaHdrWord (glue : BitVec 32) (red : Bool) : BitVec 32 :=
  (if glue > 0x7FFFF#32 then 0x7FFFF#32 else glue) ||| (if red then 0x00400000#32 else 0#32)

/-- Skip shrunk padding words up to and including `0xFFFFFFFFu` (`kissat_arena_next` loop). -/
@[expose] def arenaSkipShrk (ar : List (BitVec 32)) (alen p : Nat) : Nat → Nat
  | 0 => min p alen
  | fuel + 1 =>
    if p < alen then
      if ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 then arenaSkipShrk ar alen (p + 1) fuel
      else p + 1
    else alen

/-- Word offset of the block immediately following `cref` (matches `kissat_arena_next`). -/
@[expose] def arenaNextOff (ar : List (BitVec 32)) (alen cref : Nat) : Nat :=
  if cref + 3 > alen then alen
  else
    let hdr := ar[cref]?.getD 0#32
    let sz := (ar[cref + 2]?.getD 0#32).toNat
    let p := cref + 3 + sz
    if p > alen then alen
    else if (hdr &&& 0x00800000#32) ≠ 0#32 then arenaSkipShrk ar alen p (alen - p)
    else p

end LeanQbe.T.Examples.Kissat.Spec.Arena
