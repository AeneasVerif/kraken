/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_live_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Full-Strength Kitten Contracts (`Spec.Lib.KittenFull`)

Full-strength small-footprint `Kitten` contracts (`kitten*FullSpec`) re-exported via
`Spec.Kitten.*` (housed under `Spec.Lib` to keep each `Spec/Kitten/<fn>.lean` single-contract).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Full-strength small-footprint contract for `kitten_init(h, nv)` matching
`kitten_init_full_wp` (carries `KittenInitFullPost` over `{glue_used, scratch_buf}`). -/
@[expose] def kittenInitFullSpec : Spec [i64, i32] [] := fun (hp, nv, ()) m Q _ =>
  ∃ (h : FullHdr) (gu scr : List (BitVec 32)) (R : Mem 64 → Prop),
    gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
    kittenMinScr ≤ h.scratch_cap.toNat ∧ nv.toNat ≤ kittenMaxVars h.scratch_cap.toNat ∧
    KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) h.scratch_buf scr ⋆ R) m ∧
    ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenInitFullPost h nv gu scr gu' scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q () m'

/-- Full-strength small-footprint contract for `kitten_add_clause(h, lits_ptr, sz)` matching
`kitten_add_clause_full_wp` (carries `KittenAddClauseFullPost`). -/
@[expose] def kittenAddClauseFullSpec : Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (P : (Nat → Bool) → Prop) (gu scr xs : List (BitVec 32)) (R : Mem 64 → Prop),
      kittenMinScr ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < dimacsBound ∧
      gu.length = 64 ∧ scr.length = h.scratch_cap.toNat ∧
      KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      KittenTrailSynced (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvl = 0#32 ∧
      sz.toNat ≤ xs.length ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat) ∧
      kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat) ∧
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
        array (t := i32) h.scratch_buf scr ⋆ array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenAddClauseFullPost P h.scratch_cap gu scr xs gu' scr' sz ok →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
        Q (ok, ()) m'

/-- Full-strength `KittenHdrOk`-free contract for `kitten_add_live_clause(h, a, b)`. -/
@[expose] def kittenAddLiveClauseFullSpec : Spec [i64, i32, i32] [] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenAddLiveClauseFullPre P h scr a b ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenAddLiveClausePost P h scr scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q () m'

/-- Full-strength `KittenHdrOk`-free contract for `kitten_flip_literal(h, lit)`. -/
@[expose] def kittenFlipLiteralFullSpec : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenFlipLiteralFullPre P h scr lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenFlipLiteralPost P h scr scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Full-strength small-footprint contract for `kitten_solve(h, tick_lim)` matching
`kitten_solve_full_wp` (supports arbitrary `nassump` assumptions). -/
@[expose] def kittenSolveFullSpec : Spec [i64, i64] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenSolveFullPre P h scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenSolveFullPost P h scr scr' r fuel' →
        (Eq ({ h with fuel := fuel' }.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
