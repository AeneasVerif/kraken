/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_analyze` (`Spec.Kitten.kitten_analyze`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- Precondition bundle for `kitten_analyze(k, confl_cid)`. -/
structure KittenAnalyzePre (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) (confl_cid : BitVec 32) : Prop where
  valid : E.Valid
  inv : KittenInv E.cap P ks
  mv_eq : ks.max_v = E.mv32
  sync : KittenTrailSynced ks
  lvl_pos : 0 < ks.lvl.toNat
  top_nonempty :
    ∃ i < ks.trl_end.toNat, ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ks.lvl
  cid_lt : confl_cid.toNat < ks.nc.toNat
  confl_fals : ∀ l ∈ kittenClauseLits ks confl_cid.toNat, ks.vals[l]? = some 2#8

/-- Postcondition bundle for `kitten_analyze(k, confl_cid)`. -/
structure KittenAnalyzePost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (ok : Bool) : Prop where
  inv : KittenInv E.cap P ks'
  sync : KittenTrailSynced ks'
  nv_eq : ks'.nv = ks.nv
  tail : kittenTailEq E.cap ks ks'
  nassump_eq : ks'.nassump = ks.nassump
  assump_eq : ks'.assump = ks.assump
  incons_eq : ks'.incons = ks.incons
  status_eq : ks'.status = ks.status
  neq_eq : ks'.neq = ks.neq
  ok_true : ok = true →
    ks'.lvl.toNat < ks.lvl.toNat ∧
    (0 < ks'.lvl.toNat → ∃ i < ks'.trl_end.toNat,
      ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ks'.lvl) ∧
    (∀ d ∈ kittenTrailDecisions ks', ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ ks'.lvl.toNat) ∧
    (∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ ks'.lvl.toNat →
      i < ks'.trl_end.toNat ∧ ks'.trl[i]? = ks.trl[i]? ∧
      ks'.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?)

/-- `FullMem`-free contract for `kitten_analyze(k, confl_cid)`. -/
@[expose] def kittenAnalyzeSpec : Spec [i64, i32] [.bool] :=
  fun (kPtr, confl_cid, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      KittenAnalyzePre E P ks confl_cid ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (ok : Bool) (ks' : KittenState) (m' : Mem 64),
        KittenAnalyzePost E P ks ks' ok →
        (kittenMem E kPtr ks' ⋆ R) m' → Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
