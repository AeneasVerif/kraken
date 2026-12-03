/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Proof.Collect.ShimMove
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Collect.ShimMark

/-!
# Kissat Canonical `Spec` Table for `Src.Collect` (`Proof.Collect.Spec`)

Canonical `Env` contracts and `CanonicalEnv` `SpecEntry` list (`specs`) for all `15` functions in
`Src.Collect.fns`, depending strictly on
`Arena.Spec.specs ++ Backtrack.Spec.specs ++ Watch.Spec.specs` with `0` legacy imports and
`0` SAT model proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Collect.Spec

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open Kraken.Bedrock2.Test

public section

/-! ## 1. Auxiliary Predicates & Local `Collect` Specifications -/

/-- Watch slice containing binary watches and only large-clause refs strictly below `keep`. -/
inductive WatchSliceLtOk (keep : Nat) (F_cur : List (List Nat))
    (k : FullCoreState) (lit : Nat) : Nat → Nat → Prop where
  | empty {p} : WatchSliceLtOk keep F_cur k lit p 0
  | bin {p rem w0} :
      k.wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      WatchSliceLtOk keep F_cur k lit (p + 1) rem →
      WatchSliceLtOk keep F_cur k lit p (rem + 1)
  | large {p rem w0 cref} :
      k.wstk[p]? = some w0 → k.wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 → cref.toNat < keep →
      cref.toNat ∈ fullArenaClauseRefsCore k → w0.toNat < 2 * k.cur_vars →
      (k.oom = 0#64 → fullArenaClauseGarbCore k cref.toNat = false →
        (k.arena[cref.toNat + 3]?.getD 0#32).toNat = lit ∨
        (k.arena[cref.toNat + 4]?.getD 0#32).toNat = lit) →
      (∀ pr ∈ watchLargePairs k.wstk (p + 2) rem, pr.2.toNat ≠ cref.toNat) →
      WatchSliceLtOk keep F_cur k lit (p + 2) rem →
      WatchSliceLtOk keep F_cur k lit p (rem + 2)

theorem WatchSliceLtOk.toWatchSliceOk {keep : Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} {lit p rem : Nat}
    (h : WatchSliceLtOk keep F_cur k lit p rem) : WatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | large hp1 hp2 hflag hlt _ hcref _ _ _ _ ih => exact .large hp1 hp2 hflag hlt hcref ih

theorem wlp_step {w : List (BitVec 32)} {p r : Nat} :
    watchLargePairs w p (r + 1) = if (w[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
      match r with | 0 => [] | r' + 1 => (w[p]?.getD 0#32,
        w[p + 1]?.getD 0#32) :: watchLargePairs w (p + 2) r'
    else watchLargePairs w (p + 1) r := by cases r <;> rfl

theorem WatchSliceLtOk.relocate {keep : Nat} {F F' : List (List Nat)}
    {k k' : FullCoreState} {lit p p' rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F)) (hvars : k.cur_vars ≤ k'.cur_vars)
    (hkeep : ∀ r ∈ fullArenaClauseRefsCore k, r < keep → r ∈ fullArenaClauseRefsCore k')
    (har : ∀ r ∈ fullArenaClauseRefsCore k, r < keep → fullArenaClauseGarbCore k' r = false →
      fullArenaClauseGarbCore k r = false ∧ k'.arena[r + 3]? = k.arena[r + 3]? ∧
        k'.arena[r + 4]? = k.arena[r + 4]?)
    (hwstk : ∀ j < rem, k'.wstk[p' + j]? = k.wstk[p + j]?)
    (h : WatchSliceLtOk keep F k lit p rem)
    (hoom : k'.oom = k.oom := by rfl) : WatchSliceLtOk keep F' k' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem' w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hne (by omega)
      (CNF.entails_clause_trans hF hent) (ih fun j hj => by
          simpa [show p' + 1 + j = p' + (j + 1) by
              omega, show p + 1 + j = p + (j + 1) by omega] using hwstk (j + 1) (by omega))
  | @large p rem' w0 cref hp1 hp2 hfl hlt hkp hcr hw0 hm hu _ ih =>
    have hw2 : ∀ j < rem', k'.wstk[p' + 2 + j]? = k.wstk[p + 2 + j]? := fun j hj => by
      simpa [show p' + 2 + j = p' + (j + 2) by
          omega, show p + 2 + j = p + (j + 2) by omega] using hwstk (j + 2) (by omega)
    refine .large (by simpa using (hwstk 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc, Nat.add_comm] using (hwstk 1 (by omega)).trans hp2) hfl hlt hkp
      (hkeep cref.toNat hcr hkp) (by omega) (fun hoom' hng => by
        obtain ⟨h0, h3, h4⟩ := har cref.toNat hcr hkp hng; rw [h3, h4]; exact hm (hoom ▸ hoom') h0)
      (by rw [watchLargePairs_congr hw2]; exact hu) (ih hw2)

theorem wlp_append_bin {keep : Nat} {F : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} {w0 : BitVec 32} (hw : ∀ j < rem, k'.wstk[p' + j]? = k.wstk[p + j]?)
    (h : WatchSliceLtOk keep F k lit p rem) (hw0 : k'.wstk[p' + rem]? = some w0)
    (hfl : (w0 &&& 0x80000000#32) ≠ 0#32) : watchLargePairs k'.wstk p' (rem + 1) = watchLargePairs
      k.wstk p rem := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; simp [watchLargePairs, hw0, hfl]
  | @bin p rem' w hp hf _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp; simp only [Nat.add_zero] at h0
    rw [wlp_step (w := k'.wstk) (p := p') (r := rem' + 1),
      wlp_step (w := k.wstk) (p := p) (r := rem')]
    simp only [h0, hp, Option.getD_some, hf, ↓reduceIte]
    exact ih (p' := p' + 1) (fun j hj => by
        simpa [show p' + 1 + j = p' + (j + 1) by
            omega, show p + 1 + j = p + (j + 1) by omega] using hw (j + 1) (by omega))
      (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega])
  | @large p rem' w cr hp1 hp2 hfl2 _ _ _ _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp1; simp only [Nat.add_zero] at h0
    have h1 : k'.wstk[p' + 1]? = some cr := (hw 1 (by omega)).trans hp2
    rw [show rem' + 2 + 1 = (rem' + 2) + 1 by omega,
        wlp_step (w := k'.wstk) (p := p') (r := rem' + 2),
        show rem' + 2 = (rem' + 1) + 1 by omega,
        wlp_step (w := k.wstk) (p := p) (r := rem' + 1)]
    simp only [h0, h1, hp1, hp2, Option.getD_some, hfl2, ↓reduceIte]; congr 1
    exact ih (p' := p' + 2) (fun j hj => by
        simpa [show p' + 2 + j = p' + (j + 2) by
            omega, show p + 2 + j = p + (j + 2) by omega] using hw (j + 2) (by omega))
      (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])

theorem wlp_append_large {keep : Nat} {F : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} {w0 cr : BitVec 32} (hw : ∀ j < rem, k'.wstk[p' + j]? = k.wstk[p + j]?)
    (h : WatchSliceLtOk keep F k lit p rem) (hw0 : k'.wstk[p' + rem]? = some w0)
    (hcr : k'.wstk[p' + rem + 1]? = some cr) (hfl : (w0 &&& 0x80000000#32) = 0#32) :
    watchLargePairs k'.wstk p' (rem + 2) = watchLargePairs k.wstk p rem ++ [(w0, cr)] := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; simp [watchLargePairs, hw0, hcr, hfl]
  | @bin p rem' w hp hf _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp; simp only [Nat.add_zero] at h0
    rw [show rem' + 1 + 2 = (rem' + 2) + 1 by omega,
        wlp_step (w := k'.wstk) (p := p') (r := rem' + 2),
        wlp_step (w := k.wstk) (p := p) (r := rem')]
    simp only [h0, hp, Option.getD_some, hf, ↓reduceIte]
    exact ih (p' := p' + 1) (fun j hj => by
        simpa [show p' + 1 + j = p' + (j + 1) by
            omega, show p + 1 + j = p + (j + 1) by omega] using hw (j + 1) (by omega))
      (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega])
      (by rwa [show p' + 1 + rem' + 1 = p' + (rem' + 1) + 1 by omega])
  | @large p rem' w cr' hp1 hp2 hfl2 _ _ _ _ _ _ _ ih =>
    have h0 := (hw 0 (by omega)).trans hp1; simp only [Nat.add_zero] at h0
    have h1 : k'.wstk[p' + 1]? = some cr' := (hw 1 (by omega)).trans hp2
    rw [show rem' + 2 + 2 = (rem' + 3) + 1 by omega,
        wlp_step (w := k'.wstk) (p := p') (r := rem' + 3),
        show rem' + 2 = (rem' + 1) + 1 by omega,
        wlp_step (w := k.wstk) (p := p) (r := rem' + 1)]
    simp only [h0, h1, hp1, hp2, Option.getD_some, hfl2, ↓reduceIte, List.cons_append,
      List.cons.injEq, true_and]
    exact ih (p' := p' + 2) (fun j hj => by
        simpa [show p' + 2 + j = p' + (j + 2) by
            omega, show p + 2 + j = p + (j + 2) by omega] using hw (j + 2) (by omega))
      (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])
      (by rwa [show p' + 2 + rem' + 1 = p' + (rem' + 2) + 1 by omega])

theorem WatchSliceLtOk.append_bin {keep : Nat} {F_cur : List (List Nat)}
    {k k' : FullCoreState} {lit p p' rem : Nat} {w0 : BitVec 32} (hvars : k.cur_vars ≤ k'.cur_vars)
    (hkeep : ∀ r ∈ fullArenaClauseRefsCore k, r < keep → r ∈ fullArenaClauseRefsCore k')
    (har : ∀ r ∈ fullArenaClauseRefsCore k, r < keep → fullArenaClauseGarbCore k' r = false →
      fullArenaClauseGarbCore k r = false ∧ k'.arena[r + 3]? = k.arena[r + 3]? ∧
        k'.arena[r + 4]? = k.arena[r + 4]?)
    (hwstk : ∀ j < rem, k'.wstk[p' + j]? = k.wstk[p + j]?)
    (h : WatchSliceLtOk keep F_cur k lit p rem) (hw0 : k'.wstk[p' + rem]? = some w0)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k'.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hoom : k'.oom = k.oom := by rfl) :
    WatchSliceLtOk keep F_cur k' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hflag hne hlt hent .empty
  | @bin p rem' w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hn (by omega) he
      (ih (fun j hj => by
          simpa [show p' + 1 + j = p' + (j + 1) by
              omega, show p + 1 + j = p + (j + 1) by omega] using hwstk (j + 1) (by omega))
        (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega]))
  | @large p rem' w cref hp1 hp2 hfl hltc hkp hcr hw0' hm hu hr ih =>
    have hw2 : ∀ j < rem', k'.wstk[p' + 2 + j]? = k.wstk[p + 2 + j]? := fun j hj => by
      simpa [show p' + 2 + j = p' + (j + 2) by
          omega, show p + 2 + j = p + (j + 2) by omega] using hwstk (j + 2) (by omega)
    refine .large (by simpa using (hwstk 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc, Nat.add_comm] using (hwstk 1 (by omega)).trans hp2) hfl hltc hkp
      (hkeep cref.toNat hcr hkp) (by omega) (fun hoom' hng => by
        obtain ⟨h0, h3, h4⟩ := har cref.toNat hcr hkp hng; rw [h3, h4]; exact hm (hoom ▸ hoom') h0)
      (by rw [wlp_append_bin hw2 hr (by
          rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega]) hflag]; exact hu)
      (ih hw2 (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega]))

theorem WatchSliceLtOk.append_large {keep : Nat} {F_cur : List (List Nat)}
    {k k' : FullCoreState} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hkeep : ∀ r ∈ fullArenaClauseRefsCore k, r < keep → r ∈ fullArenaClauseRefsCore k')
    (har : ∀ r ∈ fullArenaClauseRefsCore k, r < keep → fullArenaClauseGarbCore k' r = false →
      fullArenaClauseGarbCore k r = false ∧ k'.arena[r + 3]? = k.arena[r + 3]? ∧
        k'.arena[r + 4]? = k.arena[r + 4]?)
    (hwstk : ∀ j < rem, k'.wstk[p' + j]? = k.wstk[p + j]?)
    (h : WatchSliceLtOk keep F_cur k lit p rem)
    (hw0 : k'.wstk[p' + rem]? = some w0) (hcr : k'.wstk[p' + rem + 1]? = some cref)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hltc : cref.toNat < 0x80000000)
    (hkp : cref.toNat < keep) (href : cref.toNat ∈ fullArenaClauseRefsCore k')
    (hw0lt : w0.toNat < 2 * k'.cur_vars)
    (hlit_mem : k'.oom = 0#64 → fullArenaClauseGarbCore k' cref.toNat = false →
      (k'.arena[cref.toNat + 3]?.getD 0#32).toNat = lit ∨
      (k'.arena[cref.toNat + 4]?.getD 0#32).toNat = lit)
    (huniq : ∀ pr ∈ watchLargePairs k.wstk p rem, pr.2.toNat ≠ cref.toNat)
    (hoom : k'.oom = k.oom := by rfl) :
    WatchSliceLtOk keep F_cur k' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty =>
    exact .large (by simpa using hw0) (by simpa [Nat.add_assoc] using hcr) hfl hltc hkp href
      hw0lt hlit_mem (fun _ h => by cases h) .empty
  | @bin p rem' w hp hf hn hl he _ ih =>
    have hw1 : ∀ j < rem', k'.wstk[p' + 1 + j]? = k.wstk[p + 1 + j]? := fun j hj => by
      simpa [show p' + 1 + j = p' + (j + 1) by
          omega, show p + 1 + j = p + (j + 1) by omega] using hwstk (j + 1) (by omega)
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hn (by omega) he (ih hw1
      (by rwa [show p' + 1 + rem' = p' + (rem' + 1) by omega])
      (by rwa [show p' + 1 + rem' + 1 = p' + (rem' + 1) + 1 by omega])
      fun pr hm => huniq pr (by
          rwa [wlp_step, show k.wstk[p]?.getD 0#32 = _ by
              rw [hp], Option.getD_some, ite_eq_right hf]))
  | @large p rem' w cr hp1 hp2 hfl2 hltc2 hkp2 hcr2 hw0' hm2 hu2 hr ih =>
    have hw2 : ∀ j < rem', k'.wstk[p' + 2 + j]? = k.wstk[p + 2 + j]? := fun j hj => by
      simpa [show p' + 2 + j = p' + (j + 2) by
          omega, show p + 2 + j = p + (j + 2) by omega] using hwstk (j + 2) (by omega)
    have hhw : ∀ pr ∈ (w, cr) :: watchLargePairs k.wstk (p + 2) rem',
      pr.2.toNat ≠ cref.toNat := fun pr hm =>
      huniq pr (by
          rwa [show rem' + 2 = (rem' + 1) + 1 by
              omega, wlp_step, show k.wstk[p]?.getD 0#32 = _ by rw [hp1],
        show k.wstk[p + 1]?.getD 0#32 = _ by rw [hp2], Option.getD_some, ite_eq_left hfl2])
    refine .large (by simpa using (hwstk 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc, Nat.add_comm] using (hwstk 1 (by omega)).trans hp2)
      hfl2 hltc2 hkp2 (hkeep cr.toNat hcr2 hkp2) (by omega) (fun hoom' hng => by
        obtain ⟨h0, h3, h4⟩ := har cr.toNat hcr2 hkp2 hng; rw [h3, h4]; exact hm2 (hoom ▸ hoom') h0)
      (by rw [wlp_append_large hw2 hr (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])
            (by rwa [show p' + 2 + rem' + 1 = p' + (rem' + 2) + 1 by omega]) hfl]
          simp only [List.mem_append]; rintro pr (h1 | h2)
          · exact hu2 pr h1
          · simp only [List.mem_singleton] at h2; subst h2
            exact Ne.symm (hhw (w, cr) List.mem_cons_self))
      (ih hw2 (by rwa [show p' + 2 + rem' = p' + (rem' + 2) by omega])
        (by rwa [show p' + 2 + rem' + 1 = p' + (rem' + 2) + 1 by
            omega]) fun pr hm => hhw pr (.tail _ hm))

/-- Partial watch-stack sweep contract used by `kissat_flush_binary_watches_range` and
`kissat_sparse_collect_impl`: removes garbage and large watches with `cref ≥ keep_before`. -/
@[expose] def fullSweepBinsRangeSpec : Spec [i64, i64] [] := fun (h, keep_before, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ (0 < keep_before.toNat → s.core.dense_mode = 0#64) ∧
    (∃ dm0 oom0 : BitVec 64, (s.core.dense_mode = 0#64 ∨ dm0 = s.core.dense_mode) ∧
      (0 < keep_before.toNat → dm0 = 0#64 ∧ oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur
        { s.core with dense_mode := dm0, oom := oom0 }) ∧ (FullMem c s ⋆ R) m ∧
    ∀ wvec' wstk' wlen' wu' nb' ws' m',
      let s' : FullState :=
        { s with
          core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen',
                                wusable := wu', num_binary := nb' }
          scratch := { s.scratch with wsort := ws' } }
      s'.LengthsOk c → WatchStackLayout s'.core →
      (∀ l < 2 * s.core.cur_vars,
        WatchSliceLtOk keep_before.toNat F_cur s'.core l
          (fullWatchOff s' l) (fullWatchSize s' l)) →
      FullWitnessInv c F0 F_cur s'.core → (FullMem c s' ⋆ R) m' → Q () m'

/-- Canonical postcondition shared by `kissat_rewatch_clauses_range` and
`kissat_rewatch_arena_impl`. -/
@[expose] def fullRewatchArenaPost (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s : FullState) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) arena' wvec' wstk' wlen' wu' oom' wsort' m',
    let s' : FullState :=
      { s with
        core := { s.core with arena := arena', wvec := wvec', wstk := wstk',
                              wlen := wlen', wusable := wu', oom := oom' }
        scratch := { s.scratch with wsort := wsort' } }
    s'.LengthsOk c → FullWitnessInv c F0 F_cur s'.core →
    (FullArenaVarsNodup s → FullArenaVarsNodup s') →
    fullArenaClauseRefs s' = fullArenaClauseRefs s →
    (ok = false → oom' = 1#64) → (ok = true → oom' = s.core.oom) →
    (FullMem c s' ⋆ R) m' → Q (ok, ()) m'

/-- Partial arena rewatching contract starting from `start ∈ fullArenaClauseRefs s`. -/
@[expose] def fullRewatchRangeSpec : Spec [i64, i64, i64] [.bool] :=
  fun (h, start, dst, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧ start.toNat ≤ s.core.arena_len ∧
    (start.toNat < s.core.arena_len → start.toNat ∈ fullArenaClauseRefs s) ∧
    dst.toNat = s.core.arena_len ∧ FullWitnessInv c F0 F_cur s.core ∧ FullArenaVarsNodup s ∧
    s.core.dense_mode = 0#64 ∧
    (∀ l < 2 * s.core.cur_vars,
      ∀ pr ∈ watchLargePairs s.core.wstk (fullWatchOff s l) (fullWatchSize s l),
      pr.2.toNat < start.toNat) ∧
    (∀ r ∈ fullArenaClauseRefs s,
      (fullArenaHdr s r &&& 0x00800000#32) = 0#32 ∧ fullArenaClauseGarb s r = false) ∧
    (FullMem c s ⋆ R) m ∧ fullRewatchArenaPost c F0 F_cur s R Q

/-- Step-13 `kissat_sparse_collect` contract (`Proof.Spec.fullArenaSweepSpec` plus
`sc'.work_stk1 = s.scratch.work_stk1` preservation for downstream `Reduce`/`Analyze`). -/
@[expose] def step13ArenaSweepSpec : Spec [i64] [i64] := fun (h, ()) m Q _ =>
  ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (s : FullState) (R : Mem 64 → Prop),
    h = c.hdr ∧ s.LengthsOk c ∧
    (∃ dm0 oom0 : BitVec 64, (0 < s.core.cur_level → dm0 = 0#64 ∧ oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with dense_mode := dm0, oom := oom0 }) ∧
    FullArenaVarsNodup s ∧ s.core.dense_mode = 0#64 ∧
      (0 < s.core.cur_level → FullReasonsMarked s) ∧ (FullMem c s ⋆ R) m ∧
    ∀ r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen' wlen' wu'
      fred' ni' nr' nb' oom' sc' m',
      let s' : FullState :=
        { s with
          core := { s.core with vals := vals', flags := flags', lvl := lvl', rsns := rsns',
                                trl := trl', trail_pos := tp', trail_end := te',
                                unassigned := unass', unflushed := unfl', wvec := wvec',
                                wstk := wstk', arena := arena', arena_len := alen', wlen := wlen',
                                wusable := wu', arena_garbage := 0#64, first_reducible := fred',
                                num_irred := ni', num_redundant := nr', num_binary := nb',
                                oom := oom' }
          scratch := sc' }
      s'.LengthsOk c → (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      sc'.extend_len = s.scratch.extend_len → sc'.work_stk1 = s.scratch.work_stk1 →
      sc'.work_stk2 = s.scratch.work_stk2 → FullLastLearnedWf s' →
      FullWitnessInv c F0 F_cur s'.core → FullArenaVarsNodup s' →
      (r = 0#64 ∨ r = 1#64 → oom' = 0#64) →
      (0 < s.core.cur_level → r ≠ 1#64 ∧ r ≠ 2#64 ∧
        vals' = s.core.vals ∧ lvl' = s.core.lvl ∧ trl' = s.core.trl ∧
        tp' = s.core.trail_pos ∧ te' = s.core.trail_end) →
      (r = 1#64 → s.core.cur_level = 0 ∧ s.core.trail_end < te') →
      (r = 2#64 → s.core.cur_level = 0 ∧ F0.Unsat) →
      (r = 3#64 → oom' ≠ 0#64) → (FullMem c s' ⋆ R) m' → Q (r, ()) m'

/-! ## 2. `Spec.XFree` Proofs & Canonical `SpecEntry` Table -/

theorem fullLitRankSpec_xfree : Spec.XFree Proof.Spec.fullLitRankSpec := by xfree
theorem fullSweepBinsRangeSpec_xfree : Spec.XFree fullSweepBinsRangeSpec := by xfree
theorem fullRewatchRangeSpec_xfree : Spec.XFree fullRewatchRangeSpec := by xfree
theorem fullRewatchArenaSpec_xfree : Spec.XFree Proof.Spec.fullRewatchArenaSpec := by xfree
theorem fullSweepBinsSpec_xfree : Spec.XFree Proof.Spec.fullSweepBinsSpec := by xfree
theorem fullSweepCopySpec_xfree : Spec.XFree Proof.Spec.fullSweepCopySpec := by xfree
theorem step13ArenaSweepSpec_xfree : Spec.XFree step13ArenaSweepSpec := by xfree
theorem fullArenaSweepSpec_xfree : Spec.XFree Proof.Spec.fullArenaSweepSpec := by xfree
theorem fullMarkReasonsSpec_xfree : Spec.XFree Proof.Spec.fullMarkReasonsSpec := by xfree
theorem fullArenaSweepSpec_le_step13 : Proof.Spec.fullArenaSweepSpec.Le step13ArenaSweepSpec := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hdm, hrmk, hm, hQ⟩
  exact ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hdm, hrmk, hm,
    fun r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen' wlen' wu'
      fred' ni' nr' nb' oom' sc' m' hlen' hr hext _ hws2 hll hw' hnd' hoom hpos hr1 hr2 hr3 hm' =>
    hQ r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen' wlen' wu'
      fred' ni' nr' nb' oom' sc' m' hlen' hr hext hws2 hll hw' hnd' hoom hpos hr1 hr2 hr3 hm'⟩
@[expose] def deps : List SpecEntry := Arena.Spec.specs ++ Backtrack.Spec.specs ++ Watch.Spec.specs
/-- Canonical `SpecEntry` table matching `Src.Collect.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_collect_lit_rank", [i64, i64, i32], [i64], Proof.Spec.fullLitRankSpec, true⟩
  , ⟨"kissat_flush_binary_watches_range", [i64, i64], [], fullSweepBinsRangeSpec, true⟩
  , ⟨"kissat_rewatch_clauses_range", [i64, i64, i64], [.bool], fullRewatchRangeSpec, true⟩
  , ⟨"kissat_rewatch_arena_impl", [i64, i64], [.bool], Proof.Spec.fullRewatchArenaSpec, true⟩
  , ⟨"kissat_flush_binary_watches_impl", [i64], [], Proof.Spec.fullSweepBinsSpec, true⟩
  , ⟨"kissat_flush_binary_watches", [i64], [], Proof.Spec.fullSweepBinsSpec, true⟩
  , ⟨"kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64],
    Proof.Spec.fullSweepCopySpec, true⟩
  , ⟨"kissat_rewatch_arena", [i64, i64], [.bool], Proof.Spec.fullRewatchArenaSpec, true⟩
  , ⟨"kissat_move_redundant_pass2", [i64, i64, i64, i64, i64], [],
    Kissat.Spec.Collect.movePass2Spec, true⟩
  , ⟨"kissat_move_redundant_buffered", [i64, i64, i64, i64], [], Kissat.Spec.Collect.moveBufSpec,
    true⟩
  , ⟨"kissat_move_redundant_clauses_to_end", [i64, i64, i64], [], Kissat.Spec.Collect.moveEndSpec,
    true⟩
  , ⟨"kissat_sparse_collect_impl", [i64], [i64], step13ArenaSweepSpec, true⟩
  , ⟨"kissat_mark_reason_clauses_impl", [i64, .bool], [], Kissat.Spec.Collect.markReasonsSpec, true⟩
  , ⟨"kissat_sparse_collect", [i64], [i64], step13ArenaSweepSpec, true⟩
  , ⟨"kissat_mark_reason_clauses", [i64, .bool], [], Kissat.Spec.Collect.markReasonsSpec, true⟩ ]

theorem specs_sigs : specs.map SpecEntry.sig = Src.Collect.fns.map Fn.sig := rfl
theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide
theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he; simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> first
    | exact fullLitRankSpec_xfree | exact fullSweepBinsRangeSpec_xfree | exact
        fullRewatchRangeSpec_xfree | exact fullRewatchArenaSpec_xfree
    | exact fullSweepBinsSpec_xfree | exact fullSweepCopySpec_xfree | exact
        Kissat.Spec.Collect.movePass2Spec_xfree | exact Kissat.Spec.Collect.moveBufSpec_xfree
    | exact Kissat.Spec.Collect.moveEndSpec_xfree | exact step13ArenaSweepSpec_xfree | exact
        Kissat.Spec.Collect.markReasonsSpec_xfree

theorem has_kissat_collect_lit_rank {Γ : Env} (h : Γ.Sat specs) : Γ.Has "kissat_collect_lit_rank"
    Proof.Spec.fullLitRankSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 0) (by decide)) fullLitRankSpec_xfree
theorem has_kissat_flush_binary_watches_range {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_flush_binary_watches_range" fullSweepBinsRangeSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 1) (by decide)) fullSweepBinsRangeSpec_xfree
theorem has_kissat_rewatch_clauses_range {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_rewatch_clauses_range" fullRewatchRangeSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 2) (by decide)) fullRewatchRangeSpec_xfree
theorem has_kissat_rewatch_arena_impl {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_rewatch_arena_impl" Proof.Spec.fullRewatchArenaSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 3) (by decide)) fullRewatchArenaSpec_xfree
theorem has_kissat_flush_binary_watches_impl {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_flush_binary_watches_impl" Proof.Spec.fullSweepBinsSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 4) (by decide)) fullSweepBinsSpec_xfree
theorem has_kissat_flush_binary_watches {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_flush_binary_watches" Proof.Spec.fullSweepBinsSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 5) (by decide)) fullSweepBinsSpec_xfree
theorem has_kissat_sparse_sweep_clause {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_sparse_sweep_clause" Proof.Spec.fullSweepCopySpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 6) (by decide)) fullSweepCopySpec_xfree
theorem has_kissat_rewatch_arena {Γ : Env} (h : Γ.Sat specs) : Γ.Has "kissat_rewatch_arena"
    Proof.Spec.fullRewatchArenaSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 7) (by decide)) fullRewatchArenaSpec_xfree
theorem has_kissat_move_redundant_pass2_new {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_move_redundant_pass2" Kissat.Spec.Collect.movePass2Spec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 8) (by
      decide)) Kissat.Spec.Collect.movePass2Spec_xfree
theorem has_kissat_move_redundant_pass2 {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_move_redundant_pass2" fullMoveRedPass2Spec :=
  (has_kissat_move_redundant_pass2_new h).of_le Proof.Collect.movePass2Spec_legacy_le
theorem has_kissat_move_redundant_buffered_new {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_move_redundant_buffered" Kissat.Spec.Collect.moveBufSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 9) (by
      decide)) Kissat.Spec.Collect.moveBufSpec_xfree
theorem has_kissat_move_redundant_buffered {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_move_redundant_buffered" fullMoveRedEndBufSpec :=
  (has_kissat_move_redundant_buffered_new h).of_le Proof.Collect.moveBufSpec_legacy_le
theorem has_kissat_move_redundant_clauses_to_end_new {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_move_redundant_clauses_to_end" Kissat.Spec.Collect.moveEndSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 10) (by
      decide)) Kissat.Spec.Collect.moveEndSpec_xfree
theorem has_kissat_move_redundant_clauses_to_end {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_move_redundant_clauses_to_end" fullMoveRedEndSpec :=
  (has_kissat_move_redundant_clauses_to_end_new h).of_le Proof.Collect.moveEndSpec_legacy_le
theorem has_kissat_sparse_collect_impl_s13 {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_sparse_collect_impl" step13ArenaSweepSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 11) (by decide)) step13ArenaSweepSpec_xfree
theorem has_kissat_sparse_collect_impl {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_sparse_collect_impl" Proof.Spec.fullArenaSweepSpec :=
  (has_kissat_sparse_collect_impl_s13 h).of_le fullArenaSweepSpec_le_step13
theorem has_kissat_mark_reason_clauses_impl_new {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_mark_reason_clauses_impl" Kissat.Spec.Collect.markReasonsSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 12) (by
      decide)) Kissat.Spec.Collect.markReasonsSpec_xfree
theorem has_kissat_mark_reason_clauses_impl {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_mark_reason_clauses_impl" Proof.Spec.fullMarkReasonsSpec :=
  (has_kissat_mark_reason_clauses_impl_new h).of_le Proof.Collect.markReasonsSpec_legacy_le
theorem has_kissat_sparse_collect_s13 {Γ : Env} (h : Γ.Sat specs) : Γ.Has "kissat_sparse_collect"
    step13ArenaSweepSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 13) (by decide)) step13ArenaSweepSpec_xfree
theorem has_kissat_sparse_collect {Γ : Env} (h : Γ.Sat specs) : Γ.Has "kissat_sparse_collect"
    Proof.Spec.fullArenaSweepSpec :=
  (has_kissat_sparse_collect_s13 h).of_le fullArenaSweepSpec_le_step13
theorem has_kissat_mark_reason_clauses_new {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_mark_reason_clauses" Kissat.Spec.Collect.markReasonsSpec :=
  Env.Sat.has h (List.getElem_mem (l := specs) (n := 14) (by
      decide)) Kissat.Spec.Collect.markReasonsSpec_xfree
theorem has_kissat_mark_reason_clauses {Γ : Env} (h : Γ.Sat specs) : Γ.Has
    "kissat_mark_reason_clauses" Proof.Spec.fullMarkReasonsSpec :=
  (has_kissat_mark_reason_clauses_new h).of_le Proof.Collect.markReasonsSpec_legacy_le

end

end LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
