/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_shrink_and_shuffle
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_extract_and_solve
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_dir
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts & Ops for Definition DFc (`Proofs.Definition.FcCallees`)

Parameterized callee contracts and frame-preservation records shared between the framed WP proofs
of `kissat_def_kitten_extract_and_solve`, `kissat_find_definition`, and `kissat_find_gates`, their
canonical unframed specializations, and the legacy `ShimFc` compatibility bridge (`0` `Src.*`
imports, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Framed Contracts for `kissat_def_kitten_extract_and_solve` -/

/-- Frame operations on the abstract extra frame `F` carried through
`kissat_def_kitten_extract_and_solve`: updating the `4` mutable extraction work arrays
(`tmp_lits`, `wsort`, `tarjan_mark`, `scratch_buf`) while preserving lengths preserves `F`. -/
public structure DefExtractFrameOps
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) : Prop where
  pres_work : ∀ {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
      {tmp' wsort' tmk' scr' : List (BitVec 32)} {m : Mem 64},
      tmp'.length = vs.tmp_lits.length → wsort'.length = vs.wsort.length →
      tmk'.length = vs.tarjan_mark.length → scr'.length = vs.scratch_buf.length →
      F hp h vs m →
      F hp h { vs with tmp_lits := tmp', wsort := wsort',
                        tarjan_mark := tmk', scratch_buf := scr' } m

public theorem defExtractEmpFrame_ops : DefExtractFrameOps defGatesEmpFrame :=
  ⟨fun _ _ _ _ hm => hm⟩

/-- Framed `defExtractArrs` contract for `kissat_def_kitten_watch`. -/
@[expose] public def defKittenWatchCallSpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, _cid, _l0, _l1, _sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let mv := (vs.scratch_buf[fkhMaxV]?.getD 0#32).toNat
      DefArrLensOk h defExtractArrs vs ∧ FidK6BufOk vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr' }
        scr'.length = vs.scratch_buf.length →
        (∀ idx < vs.scratch_buf.length,
          (idx < 4224 + 11 * mv ∨ (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
            4224 + 47 * mv ≤ idx) →
          scr'[idx]? = vs.scratch_buf[idx]?) →
        (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs' ⋆ F hp h vs' ⋆ R) m' → Q () m'

/-- Framed `defExtractArrs` contract for `kissat_def_kitten_solve`. -/
@[expose] public def defKittenSolveCallSpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let scr := vs.scratch_buf
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      DefArrLensOk h defExtractArrs vs ∧ FidK6BufOk scr ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (fuel' : BitVec 64) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' := { vs with scratch_buf := scr' }
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < fidK6Base, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhOrigNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhNv]? = scr[fkhNv]? →
        fuel'.toNat ≤ h.fuel.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `defExtractArrs` contract for `kissat_def_kitten_core`. -/
@[expose] public def defKittenCoreCallSpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let scr := vs.scratch_buf
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      DefArrLensOk h defExtractArrs vs ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr' }
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4224 + 6 * mv ∨ (4224 + 7 * mv ≤ idx ∧ idx < 4224 + 33 * mv) ∨
            4224 + 37 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        FidK6BufOk scr' →
        (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs' ⋆ F hp h vs' ⋆ R) m' → Q () m'

/-- Framed `defExtractArrs` specification for `kissat_def_kitten_extract_and_solve`. -/
@[expose] public def defKittenExtractAndSolveSpecWith
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, i32, i32] [i64] :=
  fun (hp, v, np, nn, _mode, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defExtractArrs vs ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (fuel' : BitVec 64)
        (tmp' wsort' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' :=
          { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
        DefArrLensOk h' defExtractArrs vs' →
        TmkZeroArr tmk' h.cur_vars.toNat →
        fuel'.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 →
          let mv := (scr'[fkhMaxV]?.getD 0#32).toNat
          FidK6BufOk scr' ∧
          0 < (scr'[fkhNv]?.getD 0#32).toNat ∧
          (scr'[fkhNv]?.getD 0#32).toNat ≤ mv ∧
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat) →
        (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
        (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (r, ()) m'

public theorem adapt_watch_emp {Γ : Env}
    (hW : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec) :
    Γ.Has "kissat_def_kitten_watch" (defKittenWatchCallSpecWith defGatesEmpFrame) := by
  rintro ⟨hp, cid, l0, l1, sz, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hm, hQ⟩
  refine hW (hp, cid, l0, l1, sz, ()) m Q X
    ⟨h, vs.scratch_buf, ArrSet h extractNonScrArrs vs ⋆ R, hok, ?_, ?_⟩
  · rw [arrSet_carve_extract_scr] at hm
    unfold defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro scr' m' hlen' hpres hm'
    refine hQ scr' m' hlen' hpres ?_
    rw [arrSet_carve_extract_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet h extractNonScrArrs { vs with scratch_buf := scr' } =
        ArrSet h extractNonScrArrs vs :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_solve_emp {Γ : Env}
    (hS : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec) :
    Γ.Has "kissat_def_kitten_solve" (defKittenSolveCallSpecWith defGatesEmpFrame) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hnc, hm, hQ⟩
  refine hS (hp, tl, ()) m Q X
    ⟨h, vs.scratch_buf, ArrSet h extractNonScrArrs vs ⋆ R, hok, hnc, ?_, ?_⟩
  · rw [arrSet_carve_extract_scr] at hm
    unfold defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro r scr' fuel' m'
    dsimp only
    intro hok' hlen' h1 h2 h3 h4 h5 h6 hfuel hm'
    refine hQ r scr' fuel' m' hok' hlen' h1 h2 h3 h4 h5 h6 hfuel ?_
    rw [arrSet_carve_extract_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet (h.set_fuel fuel') extractNonScrArrs { vs with scratch_buf := scr' } =
        ArrSet h extractNonScrArrs vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h.set_fuel fuel') rfl]
      exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    change (Eq ((h.set_fuel fuel').At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h extractNonScrArrs vs) ⋆ emp ⋆ R) m'
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_core_emp {Γ : Env}
    (hC : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec) :
    Γ.Has "kissat_def_kitten_core" (defKittenCoreCallSpecWith defGatesEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, _, hok, hm, hQ⟩
  refine hC (hp, ()) m Q X
    ⟨h, vs.scratch_buf, ArrSet h extractNonScrArrs vs ⋆ R, hok, ?_, ?_⟩
  · rw [arrSet_carve_extract_scr] at hm
    unfold defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro scr' m' hlen' hpres hok' hm'
    refine hQ scr' m' hlen' hpres hok' ?_
    rw [arrSet_carve_extract_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet h extractNonScrArrs { vs with scratch_buf := scr' } =
        ArrSet h extractNonScrArrs vs :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

/-! ## 2. Framed Contracts & Ops for `kissat_find_definition` -/

/-- `DefUnitStep` preserves `DefArrLensOk` on any `ArrayFieldTag` list `as`. -/
public theorem defUnitStep_pres_arrLensOk {Fg : List (List Nat)} {allowLm : Bool}
    {as : List ArrayFieldTag}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hlen : DefArrLensOk h as vs)
    (hstep : DefUnitStep Fg allowLm (h, vs) (h', vs')) :
    DefArrLensOk h' as vs' := by
  cases hstep with
  | assignL0 lit flags' qp' qn' qs' hp' ps' sc' phases'
      unass' unfl' qsi' qss' qf' ql' hl' _ _ _ hfl hqp hqn hqs hhp hps hsc hph =>
    intro a ha
    rw [defArrLen_congr_hdr (h := h)
      (h' := (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
        unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
        ql').set_heap_len hl')
      rfl]
    cases a with
    | values =>
      change ((vs.values.set _ _).set _ _).length = defArrLen h .values
      simp only [List.length_set]; exact hlen .values ha
    | flags => exact hfl
    | level =>
      change (vs.level.set _ _).length = defArrLen h .level
      rw [List.length_set]; exact hlen .level ha
    | reason =>
      change (vs.reason.set _ _).length = defArrLen h .reason
      rw [List.length_set]; exact hlen .reason ha
    | trail =>
      change (vs.trail.set _ _).length = defArrLen h .trail
      rw [List.length_set]; exact hlen .trail ha
    | trail_pos =>
      change (vs.trail_pos.set _ _).length = defArrLen h .trail_pos
      rw [List.length_set]; exact hlen .trail_pos ha
    | phases => exact hph
    | q_prev => exact hqp
    | q_next => exact hqn
    | q_stamp => exact hqs
    | heap => exact hhp
    | pos => exact hps
    | score => exact hsc
    | _ => exact hlen _ ha
  | setInconsistent =>
    intro a ha
    rw [defArrLen_congr_hdr (h := h) (h' := h.set_inconsistent 1#64) rfl]
    exact hlen a ha
  | workScr fuel' tmp' wsort' tmk' gu' scr' _ htmp hwsort htmk hgu hscr _ =>
    intro a ha
    rw [defArrLen_congr_hdr (h := h) (h' := h.set_fuel fuel') rfl]
    cases a with
    | tmp_lits => exact htmp
    | wsort => exact hwsort
    | tarjan_mark => exact htmk
    | glue_used => exact hgu
    | scratch_buf => exact hscr
    | _ => exact hlen _ ha
  | litMarkScr lm' scr' _ hlm _ hscr =>
    intro a ha
    cases a with
    | lit_mark => exact hlm
    | scratch_buf => exact hscr
    | _ => exact hlen _ ha

/-- `DefUnitExt` preserves `DefArrLensOk` on any `ArrayFieldTag` list `as`. -/
public theorem defUnitExt_pres_arrLensOk {Fg : List (List Nat)} {allowLm : Bool}
    {as : List ArrayFieldTag}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hlen : DefArrLensOk h as vs)
    (hext : DefUnitExt Fg allowLm (h, vs) (h', vs')) :
    DefArrLensOk h' as vs' := by
  suffices ∀ st1 st2, DefUnitExt Fg allowLm st1 st2 →
      DefArrLensOk st1.1 as st1.2 → DefArrLensOk st2.1 as st2.2 from
    this (h, vs) (h', vs') hext hlen
  intro st1 st2 hrel
  induction hrel with
  | refl => exact id
  | @tail st2 st3 _ hstep ih =>
    intro h1
    rcases st2 with ⟨h2, vs2⟩
    rcases st3 with ⟨h3, vs3⟩
    exact defUnitStep_pres_arrLensOk (ih h1) hstep

/-- Operations on abstract `(Entry, Rel, F)` carried through `kissat_find_definition`. -/
public structure DefUnitCallOps
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) : Prop where
  refl : ∀ st, Rel st st
  trans : ∀ {s1 s2 s3}, Rel s1 s2 → Rel s2 s3 → Rel s1 s3
  pres_core : ∀ {h h' vs vs'}, Rel (h, vs) (h', vs') →
    h.CfgEq h' ∧ h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧
    vs'.arena = vs.arena ∧ h'.fuel.toNat ≤ h.fuel.toNat
  pres_entry : ∀ {h h' vs vs' lit w}, Rel (h, vs) (h', vs') →
    Entry h vs lit w → Entry h' vs' lit w
  step_scr : ∀ {hp h vs scr' m}, DefArrLensOk h defUnitArrs vs →
    scr'.length = h.scratch_cap.toNat →
    (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
    Rel (h, vs) (h, { vs with scratch_buf := scr' }) ∧
    (F hp h vs m → F hp h { vs with scratch_buf := scr' } m)
  step_fuel_scr : ∀ {hp h vs fuel' scr' m}, DefArrLensOk h defUnitArrs vs →
    fuel'.toNat ≤ h.fuel.toNat → scr'.length = h.scratch_cap.toNat →
    (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
    Rel (h, vs) (h.set_fuel fuel', { vs with scratch_buf := scr' }) ∧
    (F hp h vs m → F hp (h.set_fuel fuel') { vs with scratch_buf := scr' } m)

/-- Framed `defUnitArrs` call contract for `kissat_def_kitten_shrink_and_shuffle` inside
`kissat_find_definition_dir`. -/
@[expose] public def defKittenShrinkAndShuffleUnitSpecWith
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32] [.bool] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      let scr := vs.scratch_buf
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      DefArrLensOk h defUnitArrs vs ∧ FidK6BufOk scr ∧
      0 < (scr[fkhNv]?.getD 0#32).toNat ∧
      (scr[fkhNv]?.getD 0#32).toNat ≤ mv ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' := { vs with scratch_buf := scr' }
        Rel (h, vs) (h', vs') →
        DefArrLensOk h' defUnitArrs vs' →
        fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
        (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defUnitArrs` call contract for `kissat_def_kitten_extract_and_solve` inside
`kissat_find_definition*`. -/
@[expose] public def defKittenExtractAndSolveUnitSpecWith
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, i32, i32] [i64] :=
  fun (hp, v, np, nn, _mode, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat, Entry h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, Entry h vs (2 * v.toNat + 1) (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Rel (h, vs) (h', vs') →
        DefHdrBounds h' → DefArrLensOk h' defUnitArrs vs' →
        DefValsOk Fg h'.cur_vars.toNat h'.trail_end.toNat vs'.values →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 →
          let mv := (vs'.scratch_buf[fkhMaxV]?.getD 0#32).toNat
          FidK6BufOk vs'.scratch_buf ∧
          0 < (vs'.scratch_buf[fkhNv]?.getD 0#32).toNat ∧
          (vs'.scratch_buf[fkhNv]?.getD 0#32).toNat ≤ mv ∧
          (vs'.scratch_buf[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
          (vs'.scratch_buf[fkhOrigNc]?.getD 0#32).toNat ≤
            (vs'.scratch_buf[fkhNc]?.getD 0#32).toNat) →
        (∀ i < m8PosMask, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ i, 4132 ≤ i → i < fidK6Base → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Framed `defUnitArrs` call contract for `kissat_def_certify_unit`. -/
@[expose] public def defCertifyUnitCallSpecWith
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (hp, _v, unit, side_off, side_cnt, side_mask, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m7DefMinCap ≤ h.scratch_cap.toNat ∧
      unit.toNat < 2 * h.cur_vars.toNat ∧
      side_cnt.toNat ≤ m8NegOff ∧ side_off.toNat + side_cnt.toNat ≤ m8PosMask ∧
      (side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
        side_mask = 4002#32 ∨ side_mask = 4066#32) ∧
      ((side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff) ∧
      (∀ i < side_cnt.toNat,
        Entry h vs unit.toNat (vs.scratch_buf[side_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Rel (h, vs) (h', vs') →
        DefArrLensOk h' defUnitArrs vs' →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_find_definition_dir`. -/
@[expose] public def findDefinitionDirSpecWith
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32, .bool] [] :=
  fun (hp, v, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat, Entry h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, Entry h vs (2 * v.toNat + 1) (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Rel (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q () m'

/-- Framed specification for `kissat_find_definition`. -/
@[expose] public def findDefinitionSpecWith
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat, Entry h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, Entry h vs (2 * v.toNat + 1) (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Rel (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q () m'

public theorem defUnitCallOps_canon (Fg : List (List Nat)) :
    DefUnitCallOps
      (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
      (DefUnitExt Fg false) defGatesEmpFrame where
  refl := DefUnitExt.refl
  trans := defUnitExt_trans
  pres_core := defUnitExt_pres_core
  pres_entry := fun hrel he => by
    obtain ⟨_, hcv, _, har, _⟩ := defUnitExt_pres_core hrel
    rw [har, hcv]; exact he
  step_scr := fun hl hscr _ => ⟨defUnitExt_single (defUnitStep_scr_only hl hscr), id⟩
  step_fuel_scr := fun hl hfuel hscr _ =>
    ⟨defUnitExt_single (DefUnitStep.workScr _ _ _ _ _ _ hfuel (hl .tmp_lits (by decide))
      (hl .wsort (by decide)) (hl .tarjan_mark (by decide)) (hl .glue_used (by decide)) hscr rfl),
     id⟩

public theorem adapt_extract_canon {Γ : Env} (Fg : List (List Nat))
    (hEx : Γ.Has "kissat_def_kitten_extract_and_solve" defKittenExtractAndSolveSpec) :
    Γ.Has "kissat_def_kitten_extract_and_solve"
      (defKittenExtractAndSolveUnitSpecWith Fg
        (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
        (DefUnitExt Fg false) defGatesEmpFrame) := by
  rintro ⟨hp, v, np, nn, sp, tl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hvals, htmk, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine hEx (hp, v, np, nn, sp, tl, ()) m Q X
    ⟨h, vs, ArrSet h unitNonExtractArrs vs ⋆ R, hb,
      defArrLensOk_sub defExtractArrs_sub_unit hlen, htmk, hcap, hv, hnp, hnn,
      fun i hi => (hpos i hi).1, fun j hj => (hneg j hj).1, ?_, ?_⟩
  · rw [arrSet_carve_unit_extract] at hm
    unfold defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro r fuel' tmp' wsort' tmk' scr' m'
    dsimp only
    intro hlen' htmk' hfuel hr hr1 hp0 hp1 hm'
    let h' := h.set_fuel fuel'
    let vs' :=
      { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
    have htmp' : tmp'.length = h.max_vars.toNat := hlen' .tmp_lits (by decide)
    have hws' : wsort'.length = 2 * h.max_vars.toNat := hlen' .wsort (by decide)
    have htmk_l' : tmk'.length = 2 * h.max_vars.toNat := hlen' .tarjan_mark (by decide)
    have hscr' : scr'.length = h.scratch_cap.toNat := hlen' .scratch_buf (by decide)
    refine hQ r h' vs' m'
      (defUnitExt_single (defUnitStep_extract_work hlen hfuel htmp' hws' htmk_l' hscr'))
      (defHdrBounds_set_fuel hb fuel')
      (defArrLensOk_set_extract_work hlen htmp' hws' htmk_l' hscr')
      hvals htmk' hr hr1 hp0 hp1 ?_
    rw [arrSet_carve_unit_extract]
    unfold defGatesEmpFrame
    have hrest : ArrSet h' unitNonExtractArrs vs' = ArrSet h unitNonExtractArrs vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_certify_canon {Γ : Env} (Fg : List (List Nat))
    (hCert : Γ.Has "kissat_def_certify_unit" defCertifyUnitSpec) :
    Γ.Has "kissat_def_certify_unit"
      (defCertifyUnitCallSpecWith Fg
        (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
        (DefUnitExt Fg false) defGatesEmpFrame) := by
  rintro ⟨hp, v, unit, soff, scnt, smask, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hvals, htmk, hcap, hunit, hscnt, hsoff, hsm, hsm7, hent, hm, hQ⟩
  refine hCert (hp, v, unit, soff, scnt, smask, ()) m Q X
    ⟨h, Fg, vs, R, hb, hlen, hvals, htmk, hcap, hunit, hscnt, hsoff, hsm, hsm7, hent, ?_, ?_⟩
  · unfold defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro ok h' vs' m' hext htmk' hpres hm'
    refine hQ ok h' vs' m' hext
      (defUnitExt_pres_arrLensOk hlen hext) htmk' hpres ?_
    unfold defGatesEmpFrame
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_shrink_canon {Γ : Env} (Fg : List (List Nat))
    (hShr : Γ.Has "kissat_def_kitten_shrink_and_shuffle" defKittenShrinkAndShuffleSpec) :
    Γ.Has "kissat_def_kitten_shrink_and_shuffle"
      (defKittenShrinkAndShuffleUnitSpecWith (DefUnitExt Fg false) defGatesEmpFrame) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen, hfid, hnv0, hnvmv, honc, hnc, hm, hQ⟩
  refine hShr (hp, tl, ()) m Q X
    ⟨h, vs.scratch_buf, ArrSet h unitNonScrArrs vs ⋆ R, hfid, hnv0, hnvmv, honc, hnc, ?_, ?_⟩
  · rw [arrSet_carve_unit_scr] at hm
    unfold defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro ok fuel' scr' m'
    dsimp only
    intro hlen' hfuel hp0 hp1 hm'
    let h' := h.set_fuel fuel'
    let vs' := { vs with scratch_buf := scr' }
    have hscr' : scr'.length = h.scratch_cap.toNat := hlen'.trans (hlen .scratch_buf (by decide))
    refine hQ ok fuel' scr' m'
      (defUnitExt_single (DefUnitStep.workScr fuel' vs.tmp_lits vs.wsort vs.tarjan_mark
        vs.glue_used scr' hfuel (hlen .tmp_lits (by decide)) (hlen .wsort (by decide))
        (hlen .tarjan_mark (by decide)) (hlen .glue_used (by decide)) hscr' rfl))
      (defArrLensOk_set_scr (h := h')
        (fun a ha => by rw [defArrLen_congr_hdr (h := h) (h' := h') rfl]; exact hlen a ha) hscr')
      hfuel hp0 hp1 ?_
    rw [arrSet_carve_unit_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet h' unitNonScrArrs vs' = ArrSet h unitNonScrArrs vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    change (Eq (h'.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h unitNonScrArrs vs) ⋆ emp ⋆ R) m'
    simpa only [emp_sep, sep_assoc] using hm'

/-! ## 3. Framed Contracts & Ops for `kissat_find_gates` -/

/-- Operations on abstract `(Entry, Rel, F)` carried through `kissat_find_gates`. -/
public structure DefGatesCallOps
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) : Prop where
  refl : ∀ st, Rel st st
  trans : ∀ {s1 s2 s3}, Rel s1 s2 → Rel s2 s3 → Rel s1 s3
  entry_bin : ∀ {h vs lit w}, Entry h vs lit w → GateBinEntryOk h.cur_vars.toNat w
  entry_pres_lm_scr : ∀ {h vs lm' scr' lit w},
    Entry h vs lit w → Entry h { vs with lit_mark := lm', scratch_buf := scr' } lit w
  step_scr : ∀ {hp h vs scr' m}, DefArrLensOk h defGatesArrs vs →
    scr'.length = h.scratch_cap.toNat →
    (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
    Rel (h, vs) (h, { vs with scratch_buf := scr' }) ∧
    (F hp h vs m → F hp h { vs with scratch_buf := scr' } m)
  step_lm_scr : ∀ {h vs lm' scr'},
    lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' → scr'.length = h.scratch_cap.toNat →
    Rel (h, vs) (h, { vs with lit_mark := lm', scratch_buf := scr' })

/-- Extra frame handed to `defGateCallArrs` callees (`equiv`/`and`/`ite`) from `defGatesArrs`. -/
@[expose] public def gatesCallFrame
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun hp h vs => ArrSet h gatesNonCallArrs vs ⋆ F hp h vs

/-- Extra frame handed to `kissat_find_definition` (`defUnitArrs`) from `defGatesArrs`. -/
@[expose] public def gatesDefFrame
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop :=
  fun hp h vs => array (t := i8) h.lit_mark vs.lit_mark ⋆ F hp h vs

/-- Framed `defGateCallArrs` contract for `kissat_find_and_gate` parameterized by `Entry` & `F`. -/
@[expose] public def findAndGateM8CallSpecWith
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, lit, lit_n, opp_n, ()) m Q _ =>
    let lit_off : Nat := if (lit &&& 1#32) ≠ 0#32 then gatesM8.half else 0
    let opp_off : Nat := if (lit &&& 1#32) ≠ 0#32 then 0 else gatesM8.half
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      gatesM8.capMin ≤ h.scratch_cap.toNat ∧ lit.toNat < 2 * h.cur_vars.toNat ∧
      lit_n.toNat ≤ gatesM8.half ∧ opp_n.toNat ≤ gatesM8.half ∧
      (∀ i < lit_n.toNat,
        Entry h vs lit.toNat (vs.scratch_buf[lit_off + i]?.getD 0#32)) ∧
      (∀ j < opp_n.toNat,
        Entry h vs ((lit ^^^ 1#32).toNat) (vs.scratch_buf[opp_off + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with lit_mark := lm', scratch_buf := scr' }
        lm'.length = 2 * h.max_vars.toNat → LitMarkClear lm' →
        ScrFrame vs.scratch_buf scr' gatesM8.winLo gatesM8.winHi →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed `defGateCallArrs` contract for `kissat_find_if_then_else_gate` parameterized by
`Entry` & `F`. -/
@[expose] public def findIteGateM8CallSpecWith
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGateCallArrs vs ∧ LitMarkClear vs.lit_mark ∧
      gatesM8Ite.capMin ≤ h.scratch_cap.toNat ∧ v.toNat < h.cur_vars.toNat ∧
      np.toNat ≤ gatesM8Ite.half ∧ nn.toNat ≤ gatesM8Ite.half ∧
      (∀ i < np.toNat,
        Entry h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        Entry h vs (2 * v.toNat + 1) (vs.scratch_buf[gatesM8Ite.half + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with scratch_buf := scr' }
        ScrFrame vs.scratch_buf scr' gatesM8Ite.winLo gatesM8Ite.winHi →
        (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ F hp h vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Framed specification for `kissat_find_gates`. -/
@[expose] public def findGatesSpecWith
    (Fg : List (List Nat))
    (Entry : FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (Rel : (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop) :
    Spec [i64, i32, i32, i32] [] :=
  fun (hp, v, np, nn, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defGatesArrs vs ∧
      DefValsOk Fg h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat, Entry h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat, Entry h vs (2 * v.toNat + 1) (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        Rel (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
        Q () m'

public theorem defGatesCallOps_canon (Fg : List (List Nat)) :
    DefGatesCallOps
      (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
      (DefUnitExt Fg true) defGatesEmpFrame where
  refl := DefUnitExt.refl
  trans := defUnitExt_trans
  entry_bin := defEntryOk_gateBinEntryOk
  entry_pres_lm_scr := fun he => he
  step_scr := fun hl hscr _ =>
    ⟨defUnitExt_single (defUnitStep_scr_only (defArrLensOk_sub defUnitArrs_sub_gates hl) hscr), id⟩
  step_lm_scr := fun hlm hclr hscr =>
    defUnitExt_single (DefUnitStep.litMarkScr _ _ rfl hlm hclr hscr)

public theorem adapt_equiv_m8_canon {Γ : Env}
    (hEq : Γ.Has "kissat_find_equivalence_gate" (findEquivGateM8SpecWith defGatesEmpFrame)) :
    Γ.Has "kissat_find_equivalence_gate"
      (findEquivGateM8SpecWith (gatesCallFrame defGatesEmpFrame)) := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hclr, hcap, hnp, hnn, hbp, hbn, hm, hQ⟩
  refine hEq (hp, np, nn, ()) m Q X
    ⟨h, vs, ArrSet h gatesNonCallArrs vs ⋆ R, hb, hlen, hclr, hcap, hnp, hnn, hbp, hbn, ?_, ?_⟩
  · unfold gatesCallFrame at hm
    unfold defGatesEmpFrame at hm ⊢
    simpa only [emp_sep, sep_assoc] using hm
  · intro ok lm' scr' m'
    dsimp only
    intro hlm' hclr' hfr hm'
    refine hQ ok lm' scr' m' hlm' hclr' hfr ?_
    unfold gatesCallFrame
    unfold defGatesEmpFrame at hm' ⊢
    have hrest : ArrSet h gatesNonCallArrs { vs with lit_mark := lm', scratch_buf := scr' } =
        ArrSet h gatesNonCallArrs vs :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_and_m8_canon {Γ : Env} (Fg : List (List Nat))
    (hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8SpecWith defGatesEmpFrame)) :
    Γ.Has "kissat_find_and_gate"
      (findAndGateM8CallSpecWith
        (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
        (gatesCallFrame defGatesEmpFrame)) := by
  rintro ⟨hp, lit, ln, on_, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hclr, hcap, hlit, hln, hon, hlp, hop, hm, hQ⟩
  refine hAnd (hp, lit, ln, on_, ()) m Q X
    ⟨h, vs, ArrSet h gatesNonCallArrs vs ⋆ R, hb, hlen, hclr, hcap, hlit, hln, hon,
      fun i hi => (hlp i hi).1, fun j hj => (hop j hj).1, ?_, ?_⟩
  · unfold gatesCallFrame at hm
    unfold defGatesEmpFrame at hm ⊢
    simpa only [emp_sep, sep_assoc] using hm
  · intro ok lm' scr' m'
    dsimp only
    intro hlm' hclr' hfr hm'
    refine hQ ok lm' scr' m' hlm' hclr' hfr ?_
    unfold gatesCallFrame
    unfold defGatesEmpFrame at hm' ⊢
    have hrest : ArrSet h gatesNonCallArrs { vs with lit_mark := lm', scratch_buf := scr' } =
        ArrSet h gatesNonCallArrs vs :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_ite_m8_canon {Γ : Env} (Fg : List (List Nat))
    (hIte : Γ.Has "kissat_find_if_then_else_gate" (findIteGateM8SpecWith defGatesEmpFrame)) :
    Γ.Has "kissat_find_if_then_else_gate"
      (findIteGateM8CallSpecWith
        (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
        (gatesCallFrame defGatesEmpFrame)) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hclr, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine hIte (hp, v, np, nn, ()) m Q X
    ⟨h, vs, ArrSet h gatesNonCallArrs vs ⋆ R, hb, hlen, hclr, hcap, hv, hnp, hnn,
      fun i hi => (hpos i hi).1, fun j hj => (hneg j hj).1, ?_, ?_⟩
  · unfold gatesCallFrame at hm
    unfold defGatesEmpFrame at hm ⊢
    simpa only [emp_sep, sep_assoc] using hm
  · intro ok scr' m'
    dsimp only
    intro hfr _ hm'
    refine hQ ok scr' m' hfr ?_
    unfold gatesCallFrame
    unfold defGatesEmpFrame at hm' ⊢
    have hrest : ArrSet h gatesNonCallArrs { vs with scratch_buf := scr' } =
        ArrSet h gatesNonCallArrs vs :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

public theorem adapt_find_def_canon {Γ : Env} (Fg : List (List Nat))
    (hDef : Γ.Has "kissat_find_definition" findDefinitionSpec) :
    Γ.Has "kissat_find_definition"
      (findDefinitionSpecWith Fg
        (fun h vs lit w => DefEntryOk Fg vs.arena h.cur_vars.toNat lit w)
        (DefUnitExt Fg true) (gatesDefFrame defGatesEmpFrame)) := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hb, hlen, hvals, htmk, hcap, hv, hnp, hnn, hpos, hneg, hm, hQ⟩
  refine hDef (hp, v, np, nn, ()) m Q X
    ⟨h, Fg, vs, array (t := i8) h.lit_mark vs.lit_mark ⋆ R,
      hb, hlen, hvals, htmk, hcap, hv, hnp, hnn, hpos, hneg, ?_, ?_⟩
  · unfold gatesDefFrame defGatesEmpFrame at hm
    simpa only [emp_sep, sep_assoc] using hm
  · intro h' vs' m' hext htmk' hsp hsn hhi hm'
    obtain ⟨hcfg, _, _, _, _⟩ := defUnitExt_pres_core hext
    have hlm_eq : vs'.lit_mark = vs.lit_mark := by
      suffices ∀ st1 st2, DefUnitExt Fg false st1 st2 → st2.2.lit_mark = st1.2.lit_mark from
        this (h, vs) (h', vs') hext
      intro st1 st2 hrel
      induction hrel with
      | refl => rfl
      | @tail _ _ _ hstep ih =>
        cases hstep with
        | assignL0 => exact ih
        | setInconsistent => exact ih
        | workScr => exact ih
        | litMarkScr _ _ hallow => exact Bool.noConfusion hallow
    refine hQ h' vs' m' (defUnitExt_mono_lm hext) htmk' hsp hsn hhi ?_
    unfold gatesDefFrame defGatesEmpFrame
    have hptr : h'.lit_mark = h.lit_mark := congrArg FullHdrCfg.lit_mark hcfg
    rw [hptr, hlm_eq]
    simpa only [emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
