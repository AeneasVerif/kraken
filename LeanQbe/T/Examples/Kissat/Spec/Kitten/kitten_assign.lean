/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_assign` (`Spec.Kitten.kitten_assign`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T

/-- Postcondition bundle for `kitten_assign(k, lit, rsn_cid)`: exact `kittenAssignStep` when
`lvl ≠ 0 ∨ rsn = -1`, plus optional level-0 learned unit recording when `lvl = 0 ∧ rsn ≠ -1`. -/
structure KittenAssignPost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (lit rsn : BitVec 32) : Prop where
  inv : KittenInv E.cap P ks'
  sync : KittenTrailSynced ks'
  tail : kittenTailEq E.cap ks ks'
  step_non_lvl0 : ks.lvl ≠ 0#32 ∨ rsn = 0xFFFFFFFF#32 → ks' = kittenAssignStep ks lit rsn
  nv_eq : ks'.nv = ks.nv
  lvl_eq : ks'.lvl = ks.lvl
  prop_eq : ks'.prop = ks.prop
  te_eq : ks'.trl_end = ks.trl_end + 1#32
  nc_ge : ks.nc.toNat ≤ ks'.nc.toNat
  alen_ge : ks.alen.toNat ≤ ks'.alen.toNat
  incons_eq : ks'.incons = ks.incons
  nassump_eq : ks'.nassump = ks.nassump
  assump_eq : ks'.assump = ks.assump
  status_eq : ks'.status = ks.status
  neq_eq : ks'.neq = ks.neq
  trl_old : ∀ i < ks.trl_end.toNat, ks'.trl[i]? = ks.trl[i]?
  trl_new : ks'.trl[ks.trl_end.toNat]? = some lit
  lvl_old : ∀ v < ks.nv.toNat, v ≠ (lit >>> 1).toNat → ks'.lvlArr[v]? = ks.lvlArr[v]?
  lvl_new : ks'.lvlArr[(lit >>> 1).toNat]? = some ks.lvl
  rsn_old : ∀ v < ks.nv.toNat, v ≠ (lit >>> 1).toNat → ks'.rsn[v]? = ks.rsn[v]?
  prop_pres : KittenPropPreserved ks ks'
  whead_eq : ks'.whead = ks.whead
  wnext_eq : ks'.wnext = ks.wnext
  wblit_eq : ks'.wblit = ks.wblit
  wtail_eq : ks'.wtail = ks.wtail
  vals_eq : ks'.vals = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8
  rsn_new_ne : rsn ≠ 0xFFFFFFFF#32 → ks'.rsn[(lit >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32
  clOff_old : ∀ c < ks.nc.toNat, ks'.clOff[c]? = ks.clOff[c]?
  clSz_old : ∀ c < ks.nc.toNat, ks'.clSz[c]? = ks.clSz[c]?
  arena_old : ∀ j < ks.alen.toNat, ks'.arena[j]? = ks.arena[j]?
  nunits_ge : (ks.hdrTail[4]?.getD 0#32).toNat ≤ (ks'.hdrTail[4]?.getD 0#32).toNat

/-- `FullMem`-free contract for `kitten_assign(k, lit, rsn_cid)`. -/
@[expose] def kittenAssignSpec : Spec [i64, i32, i32] [] :=
  fun (kPtr, lit, rsn, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧
      ks.max_v = E.mv32 ∧
      lit.toNat < 2 * ks.nv.toNat ∧ ks.trl_end.toNat < ks.nv.toNat ∧
      ks.vals[lit.toNat]? = some 0#8 ∧
      (ks.lvl = 0#32 → rsn = 0xFFFFFFFF#32 → kittenSemEntails P [lit.toNat]) ∧
      (0 < ks.lvl.toNat → rsn = 0xFFFFFFFF#32 →
        ∀ i < ks.trl_end.toNat, ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks.lvl) ∧
      (rsn = 0xFFFFFFFF#32 ∨
        (rsn.toNat < ks.nc.toNat ∧
         (∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8) ∧
         lit.toNat ∈ kittenClauseLits ks rsn.toNat)) ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (ks' : KittenState) (m' : Mem 64),
        KittenAssignPost E P ks ks' lit rsn →
        (kittenMem E kPtr ks' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
