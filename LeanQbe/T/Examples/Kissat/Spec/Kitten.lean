/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Kitten` (`Spec.Kitten`)

Re-exports all `4` pure `FullMem`-free Kitten specs (`kitten_max_vars`, `kitten_init`,
`kitten_add_clause`, `kitten_solve`) and provides `specs : List SpecEntry`
(`0` `Proof.*` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- `FullMem`-free contract for `kitten_add_ticks(k, delta)`. -/
@[expose] def kittenAddTicksSpec : Spec [i64, i64] [] := fun (kPtr, _delta, ()) m Q _ =>
  ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
    E.Valid ∧ ks.ShapesOk E ∧ (kittenMem E kPtr ks ⋆ R) m ∧
    ∀ tk' m',
      (kittenMem E kPtr { ks with ticks := tk' } ⋆ R) m' →
      Q () m'

/-- `FullMem`-free contract for `kitten_watch_clause(k, cid, l0, l1)`. -/
@[expose] def kittenWatchClauseSpec : Spec [i64, i32, i32, i32] [] :=
  fun (kPtr, cid, l0, l1, ()) m Q _ =>
    ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ ks.ShapesOk E ∧ ks.max_v = E.mv32 ∧ ks.max_cl = E.mc32 ∧
      cid.toNat < E.maxCl ∧ l0.toNat < 2 * E.effV ∧ l1.toNat < 2 * E.effV ∧
      (ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        ((ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
          ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 ≠ cid <<< 1)) ∧
      (ks.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        ((ks.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
          ks.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ ((cid <<< 1) ||| 1#32))) ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ m', (kittenMem E kPtr (kittenWatchStep ks cid l0 l1) ⋆ R) m' → Q () m'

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

/-- `FullMem`-free contract for `kitten_move_to_front(k, v)`. -/
@[expose] def kittenMoveToFrontSpec : Spec [i64, i32] [] :=
  fun (kPtr, _v, ()) m Q _ =>
    ∃ (E : KittenSub) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ ks.ShapesOk E ∧ ks.max_v = E.mv32 ∧ ks.nv.toNat ≤ E.effV ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ qf' ql' qs' qst' qp' qn' qsa' m',
        let ks' : KittenState :=
          { ks with qfirst := qf', qlast := ql', qsearch := qs', qstamp := qst',
                    qprev := qp', qnext := qn', qstampArr := qsa' }
        ks'.ShapesOk E → (kittenMem E kPtr ks' ⋆ R) m' → Q () m'

/-- Precondition bundle for `kitten_backtrack(k, target_lvl)`. -/
structure KittenBacktrackPre (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) (target_lvl : BitVec 32) : Prop where
  valid : E.Valid
  inv : KittenInv E.cap P ks
  mv_eq : ks.max_v = E.mv32
  sync : target_lvl = 0#32 ∨ KittenTrailSynced ks

/-- Postcondition bundle for `kitten_backtrack(k, target_lvl)`. -/
structure KittenBacktrackPost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (target_lvl : BitVec 32) : Prop where
  inv : KittenInv E.cap P ks'
  sync : KittenTrailSynced ks'
  lvl_eq : ks'.lvl = target_lvl
  te_le : ks'.trl_end.toNat ≤ ks.trl_end.toNat
  pres : KittenBtPreserved ks ks'
  tail : kittenTailEq E.cap ks ks'
  kept : ∀ i < ks'.trl_end.toNat,
    ks'.trl[i]? = ks.trl[i]? ∧
    ks'.rsn[(ks'.trl[i]?.getD 0#32).toNat / 2]? =
      ks.rsn[(ks'.trl[i]?.getD 0#32).toNat / 2]? ∧
    (ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat
  below_kept : ∀ i < ks.trl_end.toNat,
    (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat →
    i < ks'.trl_end.toNat

/-- `FullMem`-free contract for `kitten_backtrack(k, target_lvl)`. -/
@[expose] def kittenBacktrackSpec : Spec [i64, i32] [] :=
  fun (kPtr, target_lvl, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      KittenBacktrackPre E P ks target_lvl ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (ks' : KittenState) (m' : Mem 64),
        KittenBacktrackPost E P ks ks' target_lvl →
        (kittenMem E kPtr ks' ⋆ R) m' → Q () m'

/-- Precondition bundle for `kitten_propagate(k)`. -/
structure KittenPropagatePre (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks : KittenState) : Prop where
  valid : E.Valid
  inv : KittenInv E.cap P ks
  mv_eq : ks.max_v = E.mv32
  sync : KittenTrailSynced ks

/-- Postcondition bundle for `kitten_propagate(k)`. -/
structure KittenPropagatePost (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks ks' : KittenState) (confl : BitVec 32) : Prop where
  inv : KittenInv E.cap P ks'
  sync : KittenTrailSynced ks'
  pres : KittenPropPreserved ks ks'
  tail : kittenTailEq E.cap ks ks'
  te_ge : ks.trl_end.toNat ≤ ks'.trl_end.toNat
  old_trl : ∀ i < ks.trl_end.toNat,
    ks'.trl[i]? = ks.trl[i]? ∧
    ks'.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
      ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? ∧
    ks'.rsn[(ks.trl[i]?.getD 0#32).toNat / 2]? =
      ks.rsn[(ks.trl[i]?.getD 0#32).toNat / 2]?
  new_trl : ∀ i, ks.trl_end.toNat ≤ i → i < ks'.trl_end.toNat →
    ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ks.lvl ∧
    ks'.rsn[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ 0xFFFFFFFF#32
  no_confl : confl = 0xFFFFFFFF#32 → ks'.prop = ks'.trl_end
  confl_ok : confl ≠ 0xFFFFFFFF#32 →
    confl.toNat < ks'.nc.toNat ∧ ∀ l ∈ kittenClauseLits ks' confl.toNat, ks'.vals[l]? = some 2#8

/-- `FullMem`-free contract for `kitten_propagate(k)`. -/
@[expose] def kittenPropagateSpec : Spec [i64] [i32] :=
  fun (kPtr, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      KittenPropagatePre E P ks ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
        KittenPropagatePost E P ks ks' confl →
        (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m'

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

/-- `FullMem`-free contract for `kitten_record_inconsistent_cid(k, confl)`. -/
@[expose] def kittenRecordInconsistentCidSpec : Spec [i64, i32] [i32] :=
  fun (kPtr, confl, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧ ks.max_v = E.mv32 ∧
      ks.lvl = 0#32 ∧
      (confl = 0xFFFFFFFF#32 ∨ confl.toNat < ks.nc.toNat) ∧
      (confl ≠ 0xFFFFFFFF#32 →
        ∀ l ∈ kittenClauseLits ks confl.toNat, ks.vals[l]? = some 2#8) ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (cid : BitVec 32) (ks' : KittenState) (m' : Mem 64),
        KittenInv E.cap P ks' →
        KittenTrailSynced ks' →
        kittenTailEq E.cap ks ks' →
        ks'.nv = ks.nv →
        ks'.lvl = ks.lvl →
        ks'.nassump = ks.nassump →
        ks'.assump = ks.assump →
        ks'.incons = ks.incons →
        ks'.neq = ks.neq →
        (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
        (kittenMem E kPtr ks' ⋆ R) m' →
        Q (cid, ()) m'

/-- `FullMem`-free contract for `kitten_compute_failing_cid(k, fail_lit)`. -/
@[expose] def kittenComputeFailingCidSpec : Spec [i64, i32] [i32] :=
  fun (kPtr, fail_lit, ()) m Q _ =>
    ∃ (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState) (R : Mem 64 → Prop),
      E.Valid ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧ ks.max_v = E.mv32 ∧
      (fail_lit = 0xFFFFFFFF#32 ∨ fail_lit.toNat < 2 * ks.nv.toNat) ∧
      (fail_lit ≠ 0xFFFFFFFF#32 → ks.vals[fail_lit.toNat]? = some 2#8) ∧
      (kittenMem E kPtr ks ⋆ R) m ∧
      ∀ (cid : BitVec 32) (ks' : KittenState) (m' : Mem 64),
        KittenInv E.cap P ks' →
        KittenTrailSynced ks' →
        kittenTailEq E.cap ks ks' →
        ks'.nv = ks.nv →
        ks'.lvl = ks.lvl →
        ks'.nassump = ks.nassump →
        ks'.assump = ks.assump →
        ks'.incons = ks.incons →
        ks'.neq = ks.neq →
        (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
        (kittenMem E kPtr ks' ⋆ R) m' →
        Q (cid, ()) m'

/-- Precondition bundle for `kitten_save_core_to_top(h, top_end)`. -/
structure KittenSaveCorePre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) (top_end : BitVec 32) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  top_le : top_end.toNat ≤
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat

/-- Postcondition bundle for `kitten_save_core_to_top(h, top_end)`. -/
structure KittenSaveCorePost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) (top_end core_cnt : BitVec 32) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  core_le : core_cnt.toNat ≤ top_end.toNat
  alen_le_off : 0 < core_cnt.toNat →
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen.toNat ≤
      top_end.toNat - core_cnt.toNat
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nc
  alen_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').alen =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen
  acap_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap
  max_v_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v
  clOff_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').clOff =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).clOff
  clSz_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').clSz =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).clSz
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq
  hdrTail_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').hdrTail =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).hdrTail
  vals_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').vals =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).vals
  lvlArr_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvlArr =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvlArr
  tail_eq : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  arena_prefix : ∀ i <
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen.toNat,
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').arena[i]? =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).arena[i]?
  arena_above : ∀ i, top_end.toNat ≤ i →
    i < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat →
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').arena[i]? =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).arena[i]?
  core_cids_ok : ∀ i < core_cnt.toNat,
    ((kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').arena[
      (top_end.toNat - core_cnt.toNat) + i]?.getD 0#32).toNat <
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc.toNat

/-- `FullMem`-free contract for `kitten_save_core_to_top(h, top_end)`. -/
@[expose] def kittenSaveCoreToTopSpec : Spec [i64, i32] [i32] :=
  fun (hp, top_end, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenSaveCorePre P h scr top_end ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (core_cnt : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenSaveCorePost P h scr scr' top_end core_cnt →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (core_cnt, ()) m'

/-- Precondition bundle for `kitten_flip_literal(h, lit)`. -/
structure KittenFlipLiteralPre (P : (Nat → Bool) → Prop) (h : FullHdr) (hp : BitVec 64)
    (avail maxV : Nat) (scr : List (BitVec 32)) (lit : BitVec 32) : Prop where
  hdrOk : KittenHdrOk h hp avail maxV
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  lit_lt : lit.toNat <
    2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat

/-- Postcondition bundle for `kitten_flip_literal(h, lit)`. -/
structure KittenFlipLiteralPost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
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

/-- `FullMem`-free small-footprint contract for `kitten_flip_literal(h, lit)`. -/
@[expose] def kittenFlipLiteralSpec : Spec [i64, i32] [.bool] :=
  fun (hp, lit, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (avail maxV : Nat)
      (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenFlipLiteralPre P h hp avail maxV scr lit ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenFlipLiteralPost P h scr scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

/-- `KittenHdrOk`-free precondition bundle for `kitten_flip_literal(h, lit)`. -/
structure KittenFlipLiteralFullPre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) (lit : BitVec 32) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  lit_lt : lit.toNat <
    2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat

/-- Precondition bundle for `kitten_shrink_to_clausal_core(h, n_orig, top_off, core_cnt)`. -/
structure KittenShrinkPre (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32))
    (top_off core_cnt : BitVec 32) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump = 0#32
  list_le : top_off.toNat + core_cnt.toNat ≤
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat

/-- Postcondition bundle for `kitten_shrink_to_clausal_core(h, n_orig, top_off, core_cnt)`. -/
structure KittenShrinkPost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) (new_nc : BitVec 32) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc = new_nc
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  acap_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap
  max_v_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v

/-- `FullMem`-free contract for `kitten_shrink_to_clausal_core(h, n_orig, top_off, core_cnt)`. -/
@[expose] def kittenShrinkToClausalCoreSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, _n_orig, top_off, core_cnt, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenShrinkPre P h scr top_off core_cnt ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (new_nc : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenShrinkPost P h scr scr' new_nc →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (new_nc, ()) m'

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

/-- Pure contract for `kitten_max_vars(cap)`. -/
@[expose] def kittenMaxVarsSpec : Spec [i64] [i64] := fun (cap, ()) m Q _ =>
  Q (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ()) m

/-- `FullMem`-free contract for `kitten_init(h, nv)`.
Requires `KittenHdrOk`, `nv ≤ maxV`, `KittenHwmClean` (trivially satisfied when
`gu[33] = 0xFFFFFFFFu`), and `Eq (h.At hp) ⋆ kittenWorkMem`. Establishes `KittenLive P` for
every semantic model predicate `P`. -/
@[expose] def kittenInitSpec : Spec [i64, i32] [] := fun (hp, nv, ()) m Q _ =>
  ∃ (h : FullHdr) (avail maxV : Nat) (gu scr : List (BitVec 32)) (R : Mem 64 → Prop),
    KittenHdrOk h hp avail maxV ∧
    nv.toNat ≤ maxV ∧
    gu.length = 64 ∧
    scr.length = h.scratch_cap.toNat ∧
    KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) ∧
    (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆ R) m ∧
    ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      (∀ P : (Nat → Bool) → Prop, KittenLive P h hp avail maxV nv.toNat gu' scr') →
      (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu' scr' ⋆ R) m' →
      Q () m'

/-- `FullMem`-free small-footprint contract for `kitten_add_clause(h, lits_ptr, sz)`. -/
@[expose] def kittenAddClauseSpec : Spec [i64, i64, i32] [.bool] :=
  fun (hp, lits_ptr, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (avail maxV nv : Nat) (P : (Nat → Bool) → Prop)
      (gu scr xs : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenLive P h hp avail maxV nv gu scr ∧
      sz.toNat ≤ xs.length ∧ sz.toNat < 2 ^ 28 ∧
      (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * nv) ∧
      kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ array (t := i32) h.scratch_buf scr ⋆
        array (t := i32) lits_ptr xs ⋆ R) m ∧
      ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenLive P h hp avail maxV nv gu' scr' →
        (ok = false →
          kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
            kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) →
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
        Q (ok, ()) m'

/-- `FullMem`-free contract for `kitten_solve(h, tick_lim)`.
On return `r = 20#64`, proves `∀ β, ¬ P β` (UNSAT) while restoring `Eq (h'.At hp) ⋆ kittenWorkMem`
with `h' = { h with fuel := fuel' }` satisfying `KittenHdrOk h' hp avail maxV`. When the pre-solve
embedded state carries `incons ≠ 0#32` (at `lvl = 0#32`), deterministically returns `20#64`. -/
@[expose] def kittenSolveSpec : Spec [i64, i64] [i64] := fun (hp, _tick_lim, ()) m Q _ =>
  ∃ (h : FullHdr) (avail maxV nv : Nat) (P : (Nat → Bool) → Prop)
    (gu scr : List (BitVec 32)) (R : Mem 64 → Prop),
    KittenLive P h hp avail maxV nv gu scr ∧
    (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆ R) m ∧
    ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      let h' : FullHdr := { h with fuel := fuel' }
      KittenHdrOk h' hp avail maxV →
      scr'.length = h.scratch_cap.toNat →
      fuel'.toNat ≤ h.fuel.toNat →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∀ β, ¬ P β) →
      ((kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 →
        r = 20#64) →
      (Eq (h'.At hp) ⋆ kittenWorkMem h' hp avail gu scr' ⋆ R) m' →
      Q (r, ()) m'

/-- Canonical `4`-row `SpecEntry` table for the exported Kitten solver subset. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kitten_max_vars",   [i64],           [i64],   kittenMaxVarsSpec,   true⟩
  , ⟨"kitten_init",       [i64, i32],      [],      kittenInitSpec,      true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseSpec, true⟩
  , ⟨"kitten_solve",      [i64, i64],      [i64],   kittenSolveSpec,     true⟩ ]

/-- Internal `9`-row `SpecEntry` table for the K1 Kitten functions. -/
@[expose] def k1Specs : List SpecEntry :=
  [ ⟨"kitten_max_vars",       [i64],                [i64],   kittenMaxVarsSpec,       true⟩
  , ⟨"kitten_add_ticks",      [i64, i64],           [],      kittenAddTicksSpec,      true⟩
  , ⟨"kitten_watch_clause",   [i64, i32, i32, i32], [],      kittenWatchClauseSpec,   true⟩
  , ⟨"kitten_assign",         [i64, i32, i32],      [],      kittenAssignSpec,        true⟩
  , ⟨"kitten_move_to_front",  [i64, i32],           [],      kittenMoveToFrontSpec,   true⟩
  , ⟨"kitten_backtrack",      [i64, i32],           [],      kittenBacktrackSpec,     true⟩
  , ⟨"kitten_propagate",      [i64],                [i32],   kittenPropagateSpec,     true⟩
  , ⟨"kitten_analyze_clause", [i64, i32, i32],      [],      kittenAnalyzeClauseSpec, true⟩
  , ⟨"kitten_flip_literal",   [i64, i32],           [.bool], kittenFlipLiteralSpec,   true⟩ ]

/-- Full `16`-row canonical `SpecEntry` table aligned 1:1 with `Src.Kitten.fns`. -/
@[expose] def allSpecs : List SpecEntry :=
  [ ⟨"kitten_max_vars",                [i64],                [i64],   kittenMaxVarsSpec,
    true⟩
  , ⟨"kitten_add_ticks",               [i64, i64],           [],      kittenAddTicksSpec,
    true⟩
  , ⟨"kitten_init",                    [i64, i32],           [],      kittenInitFullSpec,
    true⟩
  , ⟨"kitten_watch_clause",            [i64, i32, i32, i32], [],      kittenWatchClauseSpec,
    true⟩
  , ⟨"kitten_assign",                  [i64, i32, i32],      [],      kittenAssignSpec,
    true⟩
  , ⟨"kitten_add_clause",              [i64, i64, i32],      [.bool], kittenAddClauseFullSpec,
    true⟩
  , ⟨"kitten_move_to_front",           [i64, i32],           [],      kittenMoveToFrontSpec,
    true⟩
  , ⟨"kitten_backtrack",               [i64, i32],           [],      kittenBacktrackSpec,
    true⟩
  , ⟨"kitten_propagate",               [i64],                [i32],   kittenPropagateSpec,
    true⟩
  , ⟨"kitten_analyze_clause",          [i64, i32, i32],      [],      kittenAnalyzeClauseSpec,
    true⟩
  , ⟨"kitten_analyze",                 [i64, i32],           [.bool], kittenAnalyzeSpec,
    true⟩
  , ⟨"kitten_record_inconsistent_cid", [i64, i32],           [i32],
    kittenRecordInconsistentCidSpec, true⟩
  , ⟨"kitten_compute_failing_cid",     [i64, i32],           [i32],   kittenComputeFailingCidSpec,
    true⟩
  , ⟨"kitten_save_core_to_top",        [i64, i32],           [i32],   kittenSaveCoreToTopSpec,
    true⟩
  , ⟨"kitten_solve",                   [i64, i64],           [i64],   kittenSolveFullSpec,
    true⟩
  , ⟨"kitten_flip_literal",            [i64, i32],           [.bool], kittenFlipLiteralFullSpec,
    true⟩ ]

/-- Canonical `2`-row `SpecEntry` table for the K3 shrink/shuffle extensions
(`Src.Kitten.k3_fns`). -/
@[expose] def k3Specs : List SpecEntry :=
  [ ⟨"kitten_shrink_to_clausal_core", [i64, i32, i32, i32], [i32],
      kittenShrinkToClausalCoreSpec, true⟩
  , ⟨"kitten_shuffle_clauses",        [i64, i64],           [],
      kittenShuffleClausesSpec,      true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Kitten
