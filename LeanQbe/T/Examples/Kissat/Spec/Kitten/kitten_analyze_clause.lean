/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_analyze_clause` (`Spec.Kitten.kitten_analyze_clause`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- Precondition bundle for `kitten_analyze_clause(k, cid, skip_v)`. -/
structure KittenAnalyzeClausePre (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) (idx : Nat) (cid skip_v : BitVec 32) : Prop where
  valid : E.Valid
  anaInv : KittenAnaInv E P ks idx
  cid_lt : cid.toNat < ks.nc.toNat
  has_dec : ∃ v_dec < ks.nv.toNat, ks.lvlArr[v_dec]?.getD 0#32 = ks.lvl
  lits_ok : ∀ l ∈ kittenClauseLits ks cid.toNat, l / 2 ≠ skip_v.toNat →
    ks.vals[l]? = some 2#8 ∧
    (ks.lvlArr[l / 2]?.getD 0#32 = ks.lvl →
      ∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1)
  skip_ok : skip_v ≠ 0xFFFFFFFF#32 →
    ∃ l ∈ kittenClauseLits ks cid.toNat, l / 2 = skip_v.toNat ∧
      (∀ l' ∈ kittenClauseLits ks cid.toNat, l' / 2 = skip_v.toNat → l' = l) ∧
      (ks.flags[skip_v.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      ks.lvlArr[skip_v.toNat]?.getD 0#32 = ks.lvl ∧
      kittenSemEntails P ((l ^^^ 1) :: kittenResolventLits ks idx)

/-- Postcondition bundle for `kitten_analyze_clause(k, cid, skip_v)`. -/
structure KittenAnalyzeClausePost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (idx : Nat) : Prop where
  anaInv : KittenAnaInv E P ks' idx
  pres : KittenAnaPreserved ks ks'
  tail : kittenTailEq E.cap ks ks'
  entails : kittenSemEntails P (kittenResolventLits ks' idx)
  flags_mono : ∀ v < ks.nv.toNat,
    (ks.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    (ks'.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32

/-- `FullMem`-free contract for `kitten_analyze_clause(k, cid, skip_v)`. -/
@[expose] def kittenAnalyzeClauseSpec : Spec [i64, i32, i32] [] :=
  fun (kPtr, cid, skip_v, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (idx : Nat)
      (R : Mem 64 → Prop),
      KittenAnalyzeClausePre E P ks idx cid skip_v ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (ks' : KittenState) (m' : Mem 64),
        KittenAnalyzeClausePost E P ks ks' idx →
        (kittenMem E kPtr ks' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
