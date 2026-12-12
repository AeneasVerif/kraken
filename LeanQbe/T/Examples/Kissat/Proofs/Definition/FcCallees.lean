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
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_find_gates_dir
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Framed Callee Contracts & Ops for Definition DFc (`Proofs.Definition.FcCallees`)

Parameterized callee contracts and frame-preservation records shared between the framed WP proof
of `kissat_def_kitten_extract_and_solve` and its canonical unframed specialization (`0` `Src.*`
imports, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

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
  fun (hp, cid, l0, l1, sz, ()) m Q _ =>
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
        DefK6WatchPost vs.scratch_buf cid l0 l1 sz scr' →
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
        (DefK6Inv scr →
          DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
          (r = 20#64 → scr'[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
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
        (DefK6Inv scr →
          DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
          (scr[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 → DefK6CoreUnsat scr')) →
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
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
          DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧
          ∃ exp : Nat → Nat,
            DefK6OrigMapped vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat exp scr') →
        (r = 2#64 → DefK6TrivOk vs.arena vs.scratch_buf scr' v.toNat np.toNat nn.toNat) →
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
  · intro scr' m' hlen' hpres hpost hm'
    refine hQ scr' m' hlen' hpres hpost ?_
    rw [arrSet_carve_extract_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet h extractNonScrArrs { vs with scratch_buf := scr' } =
        ArrSet h extractNonScrArrs vs :=
      ArrSet.set_of_not_mem (as := extractNonScrArrs) (a := .scratch_buf) (by decide) scr'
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
    intro hok' hlen' h1 h2 h3 h4 h5 h6 hfuel hsem hm'
    refine hQ r scr' fuel' m' hok' hlen' h1 h2 h3 h4 h5 h6 hfuel hsem ?_
    rw [arrSet_carve_extract_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet (h.set_fuel fuel') extractNonScrArrs { vs with scratch_buf := scr' } =
        ArrSet h extractNonScrArrs vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h.set_fuel fuel') rfl]
      exact ArrSet.set_of_not_mem (as := extractNonScrArrs) (a := .scratch_buf) (by decide) scr'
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
  · intro scr' m' hlen' hpres hok' hsem hm'
    refine hQ scr' m' hlen' hpres hok' hsem ?_
    rw [arrSet_carve_extract_scr]
    unfold defGatesEmpFrame
    have hrest : ArrSet h extractNonScrArrs { vs with scratch_buf := scr' } =
        ArrSet h extractNonScrArrs vs :=
      ArrSet.set_of_not_mem (as := extractNonScrArrs) (a := .scratch_buf) (by decide) scr'
    rw [hrest]
    simpa only [emp_sep, sep_assoc] using hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition
