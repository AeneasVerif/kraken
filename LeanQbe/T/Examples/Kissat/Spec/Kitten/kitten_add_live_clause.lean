/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_add_live_clause` (`Spec.Kitten.kitten_add_live_clause`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bundle for `kitten_add_live_clause(h, a, b)`. -/
structure KittenAddLiveClausePre (P : (Nat → Bool) → Prop) (h : FullHdr) (hp : BitVec 64)
    (avail maxV : Nat) (scr : List (BitVec 32)) (a b : BitVec 32) : Prop where
  hdrOk : KittenHdrOk h hp avail maxV
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  a_lt : a.toNat <
    2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat
  unit_ent : b = 0xFFFFFFFF#32 → kittenSemEntails P [a.toNat]
  bin_ent : b ≠ 0xFFFFFFFF#32 →
    b.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat ∧
    kittenSemEntails P [a.toNat, b.toNat]

/-- Postcondition bundle for `kitten_add_live_clause(h, a, b)`. -/
structure KittenAddLiveClausePost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  sync : KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  tail_eq : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq

/-- `FullMem`-free small-footprint contract for `kitten_add_live_clause(h, a, b)`. -/
@[expose] def kittenAddLiveClauseSpec : Spec [i64, i32, i32] [] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (avail maxV : Nat)
      (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenAddLiveClausePre P h hp avail maxV scr a b ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenAddLiveClausePost P h scr scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q () m'

/-- `KittenHdrOk`-free precondition bundle for `kitten_add_live_clause(h, a, b)`. -/
structure KittenAddLiveClauseFullPre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) (a b : BitVec 32) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  a_lt : a.toNat <
    2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat
  unit_ent : b = 0xFFFFFFFF#32 → kittenSemEntails P [a.toNat]
  bin_ent : b ≠ 0xFFFFFFFF#32 →
    b.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat ∧
    kittenSemEntails P [a.toNat, b.toNat]

end LeanQbe.T.Examples.Kissat.Spec.Kitten
