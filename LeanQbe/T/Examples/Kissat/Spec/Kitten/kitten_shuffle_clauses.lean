/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_shuffle_clauses` (`Spec.Kitten.kitten_shuffle_clauses`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bundle for `kitten_shuffle_clauses(h, seed)`. -/
structure KittenShufflePre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump = 0#32

/-- Postcondition bundle for `kitten_shuffle_clauses(h, seed)`. -/
structure KittenShufflePost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nc
  acap_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap
  max_v_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v

/-- `FullMem`-free contract for `kitten_shuffle_clauses(h, seed)`. -/
@[expose] def kittenShuffleClausesSpec : Spec [i64, i64] [] :=
  fun (hp, _seed, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenShufflePre P h scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenShufflePost P h scr scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
