/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Proofs.Arena.Contracts
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Contracts
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Contracts
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Contracts
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions & Clause Caller Pilot (`Proofs.Clause.Contracts`)

1. Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
   `onFootprint` theorems for all `5` `Spec.Clause` contracts (`new_clause`,
   `new_binary_clause_impl`, `new_binary_clause_raw`, `new_binary_clause`, `assign_unit`).
2. Pilot P0-3 Stage S1 verification proving all `7` framed caller helpers in `Proofs.Clause.Deps`
   (`allocClauseSpecWith`, `pushWatchSpecWith`, `popWatchSpecWith`, `hasBinSpecWith`,
   `assignAtLevelSpecWith`, `backtrackSpecWith`, `markAddedLitSpecWith`) widen cleanly onto
   canonical `Spec.{Arena,Watch,Backtrack,Limits}` contracts via `ArrContract.widen` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause

/-! ## 1. `Spec.Clause` Callee `ArrContract`s (`5/5`) -/

/-- Canonical `ArrContract` for `kissat_new_clause(h, len, glue, red)` (`7` arrays). -/
@[expose] public def newClauseC : ArrContract [i64, i32, i32, .bool] [i64] (List (List Nat)) where
  hp   := fun (hp, _, _, _, ()) => hp
  arrs := newClauseArrs
  pre  := fun (_, len, _, _, ()) F_cur h vs =>
    NewClauseOk F_cur h vs ∧ NewClauseTmpOk F_cur h vs len
  noop := fun (_, len, _, _, ()) _ _ _ (r, ()) => len.toNat < 2 ∧ r = 0xFFFFFFFF#64
  post := fun (_, len, _, red, ()) F_cur h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧ ¬ (len.toNat < 2) ∧
    if len.toNat = 2 then
      (∃ wlen' wu' nb', h' = newClauseBinHdr h wlen' wu' nb') ∧ NewClauseBinPost F_cur h h' vs vs' r
    else
      (∃ alen' wlen' wu' fred' ni' nr', h' = newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ∧
      NewClauseLargePost F_cur h h' vs vs' len red r

public theorem newClauseC_le : newClauseC.toSpec.Le newClauseSpec := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, ⟨hok, htmp⟩, hm, hNoop, hPost⟩
  dsimp [newClauseC] at hm hNoop hPost
  refine ⟨F_cur, h, vs, R, hok, htmp, hm, ?_⟩
  by_cases hlt2 : len.toNat < 2
  · simp only [hlt2, ↓reduceIte]
    exact hNoop _ ⟨hlt2, rfl⟩
  · simp only [hlt2, ↓reduceIte]
    by_cases heq2 : len.toNat = 2
    · simp only [heq2, ↓reduceIte]
      intro r wlen' wu' nb' vs' m' hpost hm'
      let h' := newClauseBinHdr h wlen' wu' nb'
      have hp_post : newClauseC.post (hp, len, glue, red, ()) F_cur h vs (r, ()) h' vs' := by
        dsimp [newClauseC]
        exact ⟨rfl, hlt2, by simp only [heq2, ↓reduceIte]; exact ⟨⟨wlen', wu', nb', rfl⟩, hpost⟩⟩
      exact hPost (r, ()) h' vs' m' hp_post hm'
    · simp only [heq2, ↓reduceIte]
      intro r alen' wlen' wu' fred' ni' nr' vs' m' hpost hm'
      let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
      have hp_post : newClauseC.post (hp, len, glue, red, ()) F_cur h vs (r, ()) h' vs' := by
        dsimp [newClauseC]
        exact ⟨rfl, hlt2, by
          simp only [heq2, ↓reduceIte]
          exact ⟨⟨alen', wlen', wu', fred', ni', nr', rfl⟩, hpost⟩⟩
      exact hPost (r, ()) h' vs' m' hp_post hm'

public theorem newClauseC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : newClauseArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (newClauseC.onFootprint big F W).Le newClauseSpec := by
  arr_widen newClauseC using newClauseC_le

/-- Canonical `ArrContract` for `kissat_new_binary_clause_impl(h, a, b)` (`17` arrays). -/
@[expose] public def addBinC : ArrContract [i64, i32, i32] [i64] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := addBinArrs
  pre  := fun (_, a, b, ()) (F0, F_cur) h vs =>
    AddBinOk F0 F_cur h vs ∧
    (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk) ∧
    (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
  post := fun _ (F0, F_cur) h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl',
      h' = addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl') ∧
    AddBinPost F0 F_cur h h' vs vs' r

public theorem addBinC_le : addBinC.toSpec.Le addBinSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨⟨F0, F_cur⟩, h, vs, R, ⟨hok, hmw, hent⟩, hm, _, hPost⟩
  dsimp [addBinC] at hm hPost
  refine ⟨F0, F_cur, h, vs, R, hok, hmw, hent, hm, ?_⟩
  intro r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' h' hpost hm'
  exact hPost (r, ()) h' vs' m'
    ⟨rfl, ⟨te', unass', unfl', wlen', wu', nb', oom', inc', qsi', qss', qf', ql', hl', rfl⟩,
      hpost⟩ hm'

public theorem addBinC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : addBinArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (addBinC.onFootprint big F W).Le addBinSpec := by
  arr_widen addBinC using addBinC_le

/-- Canonical `ArrContract` for `kissat_new_binary_clause(h, a, b)` (`17` arrays). -/
@[expose] public def addBinTopC : ArrContract [i64, i32, i32] [i64] (CNF Nat × List (List Nat)) :=
  addBinC

public theorem addBinTopC_le : addBinTopC.toSpec.Le addBinTopSpec := addBinC_le

public theorem addBinTopC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : addBinArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (addBinTopC.onFootprint big F W).Le addBinTopSpec :=
  addBinC_widen hsub hnd hF

/-- Canonical `ArrContract` for `kissat_new_binary_clause_raw(h, a, b)` (`5` arrays). -/
@[expose] public def addBinRawC : ArrContract [i64, i32, i32] [i64] (List (List Nat)) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := addBinRawArrs
  pre  := fun (_, a, b, ()) F_cur h vs =>
    AddBinRawOk h vs ∧
    (∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk) ∧
    (a.toNat < 2 * h.cur_vars.toNat → b.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
  post := fun _ F_cur h vs (r, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen' wu' nb' oom', h' = addBinRawHdr h wlen' wu' nb' oom') ∧
    AddBinRawPost F_cur h h' vs vs' r

public theorem addBinRawC_le : addBinRawC.toSpec.Le addBinRawSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, ⟨hok, hmw, hent⟩, hm, _, hPost⟩
  dsimp [addBinRawC] at hm hPost
  refine ⟨F_cur, h, vs, R, hok, hmw, hent, hm, ?_⟩
  intro r wlen' wu' nb' oom' vs' m' h' hpost hm'
  exact hPost (r, ()) h' vs' m' ⟨rfl, ⟨wlen', wu', nb', oom', rfl⟩, hpost⟩ hm'

public theorem addBinRawC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : addBinRawArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (addBinRawC.onFootprint big F W).Le addBinRawSpec := by
  arr_widen addBinRawC using addBinRawC_le

/-- Canonical `ArrContract` for `kissat_assign_unit(h, lit)` (`16` arrays). -/
@[expose] public def assignUnitC : ArrContract [i64, i32] [.bool] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, _, ()) => hp
  arrs := assignUnitArrs
  pre  := fun (_, lit, ()) (F0, F_cur) h vs =>
    AssignUnitOk F0 F_cur h vs ∧
    (lit.toNat < 2 * h.cur_vars.toNat → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
  post := fun (_, lit, ()) (F0, F_cur) h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    (∃ te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql',
      h' = assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql') ∧
    AssignUnitPost F0 F_cur h h' vs vs' lit ok

public theorem assignUnitC_le : assignUnitC.toSpec.Le assignUnitSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨⟨F0, F_cur⟩, h, vs, R, ⟨hok, hent⟩, hm, _, hPost⟩
  dsimp [assignUnitC] at hm hPost
  refine ⟨F0, F_cur, h, vs, R, hok, hent, hm, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m' h' hpost hm'
  exact hPost (ok, ()) h' vs' m'
    ⟨rfl, ⟨te', prop', cl', unass', unfl', inc', ta', ba', hl', qsi', qss', qf', ql', rfl⟩,
      hpost⟩ hm'

public theorem assignUnitC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : assignUnitArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (assignUnitC.onFootprint big F W).Le assignUnitSpec := by
  arr_widen assignUnitC using assignUnitC_le

/-! ## 2. Pilot Stage S1 Widening of `Proofs.Clause.Deps` (`7/7` Helpers via `ArrContract`) -/

/-- Pilot S1: `Proofs.Clause.allocClauseSpecWith` widens cleanly onto `Spec.Arena.allocClauseSpec`
via `Proofs.Arena.allocClauseC_widen` (zero manual `ArrSet.carve`). -/
public theorem pilot_clause_allocClause_widen {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hmem : .arena ∈ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → Prop} (hF : FrameCfgStable F) :
    (allocClauseSpecWith as F W).Le Spec.Arena.allocClauseSpec := by
  have hsub : Proofs.Arena.arenaArrs ⊆ as := by
    intro a ha; simp only [Proofs.Arena.arenaArrs, List.mem_singleton] at ha; subst ha; exact hmem
  refine Spec.Le.trans ?_ (Proofs.Arena.allocClauseC_widen (W := fun h _ => W h) hsub hnd hF)
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hle, hcap, h62, _, _, _, _, _, hw, hm, hQ⟩
  refine ⟨(), h, vs, R, ⟨hle, hcap, h62⟩, hw, hm, ?_, ?_⟩
  · rintro ⟨r, ⟨⟩⟩ ⟨hoom, rfl⟩
    simp only [hoom, ↓reduceIte] at hQ
    exact hQ
  · rintro ⟨r, ⟨⟩⟩ h' vs' m' ⟨_, hnoom, rfl, hh', hvar⟩ hm'
    dsimp [Proofs.Arena.allocClauseC] at hm'
    have hpre : ¬ (h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat) := hnoom
    simp only [hpre, ↓reduceIte] at hQ
    let a := h.arena_len.toNat
    have hcap' : vs'.arena.length = h.arena_cap.toNat := by
      rw [hvar, List.length_set, List.length_set, List.length_set, hcap]
    have hpre_eq : ∀ i < a, vs'.arena[i]? = vs.arena[i]? := fun i hi => by
      rw [hvar, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
    have hbits := arenaHdrWord_bits glue red
    have ha_get : vs'.arena[a]? = some (arenaHdrWord glue red) := by
      rw [hvar, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega)]
    have hsrch : (vs'.arena[a + 1]?.getD 0#32).toNat = 2 := by
      have hget : vs'.arena[a + 1]? = some 2#32 := by
        rw [hvar, List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hcap]; omega)]
      rw [hget]; rfl
    have hsz : (vs'.arena[a + 2]?.getD 0#32).toNat = sz.toNat := by
      have hget : vs'.arena[a + 2]? = some sz :=
        hvar ▸ List.getElem?_set_self (by simp [hcap]; omega)
      rw [hget]; rfl
    have hvs_eq :
        ArrSet h' as { vs with arena := vs'.arena } =
          ArrSet h' as (ArrVals.patch Proofs.Arena.arenaArrs vs vs') := by
      refine ArrSet.congr_vals fun x _ => ?_
      rw [ArrVals.patch_get]
      split <;> rename_i hx
      · cases x <;> first | rfl | exact absurd hx (by decide)
      · cases x <;> first | rfl | exact absurd (by decide) hx
    refine hQ vs'.arena m' hcap' hpre_eq (ha_get ▸ hbits.1) (ha_get ▸ hbits.2) hsrch hsz ?_
    rw [← hh', hvs_eq]
    exact hm'

/-- Pilot S1: `Proofs.Clause.pushWatchSpecWith` widens cleanly onto `Spec.Watch.pushWatchSpec`
via `Proofs.Watch.pushWatchC_widen`. -/
public theorem pilot_clause_pushWatch_widen {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Watch.watchPushArrs ⊆ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → Prop} (hF : FrameCfgStable F) :
    (pushWatchSpecWith as F W).Le Spec.Watch.pushWatchSpec := by
  refine Spec.Le.trans ?_ (Proofs.Watch.pushWatchC_widen (W := fun h _ => W h) hsub hnd hF)
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hsl, hc1, hc2, hw, hm, hQ⟩
  refine ⟨(), h, vs, R,
    ⟨⟨hmv, hwc, hcv, hwl⟩, fun a ha => hlen a (hsub ha), hsl, hc1, hc2⟩, hw, hm,
    fun ⟨r, _⟩ h => False.elim h, ?_⟩
  rintro ⟨ok, ⟨⟩⟩ h' vs' m' ⟨_, ⟨wlen', wu', hh'⟩, hb', hlen', hsl', hoth, hok, hno⟩ hm'
  dsimp [Proofs.Watch.pushWatchC] at hm'
  subst hh'
  have hlen_wv : vs'.watch_vec.length = 4 * h.max_vars.toNat := hlen' .watch_vec (by decide)
  have hlen_ws : vs'.watch_stk.length = h.wcap.toNat := hlen' .watch_stk (by decide)
  have hlen_wo : vs'.wsort.length = 2 * h.max_vars.toNat := hlen' .wsort (by decide)
  have hvs_eq :
      ArrSet (Spec.Watch.pushWatchHdr h wlen' wu') as
          ({ vs with watch_vec := vs'.watch_vec, watch_stk := vs'.watch_stk, wsort := vs'.wsort }) =
        ArrSet (Spec.Watch.pushWatchHdr h wlen' wu') as
          (ArrVals.patch Spec.Watch.watchPushArrs vs vs') := by
    refine ArrSet.congr_vals fun x _ => ?_
    rw [ArrVals.patch_get]
    split <;> rename_i hx
    · cases x <;> first | rfl | exact absurd hx (by decide)
    · cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr_eq : pushWatchHdr h wlen' wu' = Spec.Watch.pushWatchHdr h wlen' wu' := rfl
  refine hQ ok wlen' wu' vs'.watch_vec vs'.watch_stk vs'.wsort m'
    ⟨hb'.wlen_le, hlen_wv, hlen_ws, hlen_wo, hsl', hoth, hok, fun hf => (hno hf).1⟩ ?_
  rw [hhdr_eq, hvs_eq]
  exact hm'

/-- Pilot S1: `Proofs.Clause.popWatchSpecWith` widens cleanly onto `Spec.Watch.popWatchSpec`
via `Proofs.Watch.popWatchC_widen`. -/
public theorem pilot_clause_popWatch_widen {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Watch.watchBaseArrs ⊆ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → Prop} (hF : FrameCfgStable F) :
    (popWatchSpecWith as F W).Le Spec.Watch.popWatchSpec := by
  refine Spec.Le.trans ?_ (Proofs.Watch.popWatchC_widen (W := fun h _ => W h) hsub hnd hF)
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, hsl, hlt, hc0, hcs, hw, hm, hQ⟩
  refine ⟨(), h, vs, R,
    ⟨⟨hmv, hwc, hcv, hwl⟩, fun a ha => hlen a (hsub ha), hsl, hlt, hc0, hcs⟩, hw, hm,
    fun _ h => False.elim h, ?_⟩
  rintro ⟨⟩ h' vs' m' ⟨_, ⟨wu', hh'⟩, hlen', hsl', hoth, hoff, hsz, hslice⟩ hm'
  dsimp [Proofs.Watch.popWatchC] at hm'
  subst hh'
  have hvs_eq :
      ArrSet (h.set_wusable wu') as
          ({ vs with watch_vec := vs'.watch_vec, watch_stk := vs'.watch_stk }) =
        ArrSet (h.set_wusable wu') as (ArrVals.patch Spec.Watch.watchBaseArrs vs vs') := by
    refine ArrSet.congr_vals fun x _ => ?_
    rw [ArrVals.patch_get]
    split <;> rename_i hx
    · cases x <;> first | rfl | exact absurd hx (by decide)
    · cases x <;> first | rfl | exact absurd (by decide) hx
  refine hQ wu' vs'.watch_vec vs'.watch_stk m'
    ⟨hlen' .watch_vec (by decide), hlen' .watch_stk (by decide),
      hsl', hoth, hoff, hsz, hslice⟩ ?_
  rw [hvs_eq]
  exact hm'

/-- Pilot S1: `Proofs.Clause.hasBinSpecWith` widens cleanly onto `Spec.Watch.hasBinarySpec`
via `Proofs.Watch.hasBinaryC_widen`. -/
public theorem pilot_clause_hasBin_widen {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Spec.Watch.watchBaseArrs ⊆ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : FrameCfgStable F) :
    (hasBinSpecWith as F (fun h vs =>
      ∃ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
        ModeWatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk)).Le Spec.Watch.hasBinarySpec := by
  refine Spec.Le.trans ?_
    (Proofs.Watch.hasBinaryC_widen (W := fun _ _ => True) hsub hnd hF)
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hwc, hcv, hwl, hlen, _, ⟨F_w, alen, ar, hmw⟩, hm, hQ⟩
  refine ⟨(F_w, alen, ar), h, vs, R,
    ⟨⟨hmv, hwc, hcv, hwl⟩, fun x hx => hlen x (hsub hx), hmw⟩, trivial, hm, ?_, ?_⟩
  · rintro ⟨ok, ⟨⟩⟩ _
    exact hQ ok
  · exact fun _ _ _ _ h _ => False.elim h.2

/-- Pilot S1: `Proofs.Clause.assignAtLevelSpecWith` widens cleanly onto
`Spec.Backtrack.assignAtLevelSpec` via `Proofs.Backtrack.assignAtLevelDeactC_widen`. -/
public theorem pilot_clause_assignAtLevel_widen {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Proofs.Backtrack.assignDeactArrs ⊆ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → Prop} (hF : FrameCfgStable F) :
    (assignAtLevelSpecWith as F W).Le Spec.Backtrack.assignAtLevelSpec := by
  refine Spec.Le.trans ?_
    (Proofs.Backtrack.assignAtLevelDeactC_widen (W := fun h _ => W h) hsub hnd hF)
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv, hcv, hte, hlit, hval, hal, hlen, hw, hm, hQ⟩
  have hmv31 : h.max_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hmv; omega
  have haok : Spec.Backtrack.AssignOk h vs.values vs.phases vs.flags vs.level
      vs.reason vs.trail vs.trail_pos :=
    { cur_vars_le := hcv
      max_vars_lt := hmv31
      vals_len := (hlen .values (hsub (by decide))).symm ▸ Nat.mul_le_mul_left 2 hcv
      ph_len := (hlen .phases (hsub (by decide))).symm ▸ hcv
      fl_len := (hlen .flags (hsub (by decide))).symm ▸ hcv
      lvl_len := (hlen .level (hsub (by decide))).symm ▸ hcv
      rsns_len := (hlen .reason (hsub (by decide))).symm ▸ hcv
      tpos_len := (hlen .trail_pos (hsub (by decide))).symm ▸ hcv
      trl_len := Nat.le_of_eq (hlen .trail (hsub (by decide))).symm }
  have hdok : Spec.Backtrack.AssignDeactOk h vs.q_prev vs.q_next vs.q_stamp vs.heap vs.pos
      vs.score :=
    { qp_len := (hlen .q_prev (hsub (by decide))).symm ▸ hcv
      qn_len := (hlen .q_next (hsub (by decide))).symm ▸ hcv
      qs_len := (hlen .q_stamp (hsub (by decide))).symm ▸ hcv
      hp_len := (hlen .heap (hsub (by decide))).symm ▸ hcv
      ps_len := (hlen .pos (hsub (by decide))).symm ▸ hcv
      sc_len := (hlen .score (hsub (by decide))).symm ▸ hcv }
  refine ⟨(), h, vs, R, ⟨haok, Or.inr hdok⟩, hw, hm, ?_, ?_⟩
  · rintro ⟨⟩ hnc
    rcases hnc with h0 | h0 | h0
    · omega
    · omega
    · exact False.elim (h0 hval)
  · rintro ⟨⟩ h' vs' m' hpost hm'
    dsimp [Proofs.Backtrack.assignAtLevelDeactC] at hm'
    rcases hpost with ⟨_, hnc, hbr⟩
    have hal0 : ¬ (alvl ≠ 0#32) := fun h0 => h0 hal
    simp only [hal0, ↓reduceIte] at hbr
    rcases hbr with ⟨⟨unass', qsi', qss', qf', ql', hl', hh'⟩,
      hvals', hph', hlvl', hrsns', htrl', htpos', hfl', hqp', hqn', hqs_eq, hhp', hps', hsc_eq⟩
    have hhdr_eq : Spec.Backtrack.assignHdrLvl0Set h unass' qsi' qss' qf' ql' hl' =
        assignLvlHdr h unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' := by
      cases h; rfl
    have hfl_len : vs'.flags.length = h.max_vars.toNat :=
      hfl'.trans (hlen .flags (hsub (by decide)))
    have hph0 : vs.phases.length = h.max_vars.toNat := hlen .phases (hsub (by decide))
    have hph_len : vs'.phases.length = h.max_vars.toNat := by
      rw [hph']; split
      · rw [List.length_set, hph0]
      · exact hph0
    have hqp_len : vs'.q_prev.length = h.max_vars.toNat :=
      hqp'.trans (hlen .q_prev (hsub (by decide)))
    have hqn_len : vs'.q_next.length = h.max_vars.toNat :=
      hqn'.trans (hlen .q_next (hsub (by decide)))
    have hhp_len : vs'.heap.length = h.max_vars.toNat :=
      hhp'.trans (hlen .heap (hsub (by decide)))
    have hps_len : vs'.pos.length = h.max_vars.toNat :=
      hps'.trans (hlen .pos (hsub (by decide)))
    have hvs_eq :
        ArrSet h' as
            ({ vs with
              values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
              flags := vs'.flags
              level := vs.level.set (lit.toNat / 2) 0#32
              reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
              trail := vs.trail.set h.trail_end.toNat lit
              trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
              phases := vs'.phases
              q_prev := vs'.q_prev
              q_next := vs'.q_next
              heap := vs'.heap
              pos := vs'.pos }) =
          ArrSet h' as (ArrVals.patch Proofs.Backtrack.assignDeactArrs vs vs') := by
      refine ArrSet.congr_vals fun x _ => ?_
      rw [ArrVals.patch_get]
      split <;> rename_i hx
      · cases x <;> first
          | exact hvals'.symm
          | exact hlvl'.symm
          | exact hrsns'.symm
          | exact htrl'.symm
          | exact htpos'.symm
          | exact hqs_eq.symm
          | exact hsc_eq.symm
          | rfl
          | exact absurd hx (by decide)
      · cases x <;> first | rfl | exact absurd (by decide) hx
    refine hQ vs'.flags vs'.q_prev vs'.q_next vs'.heap vs'.pos vs'.phases
      unass' (h.unflushed + 1#64) qsi' qss' qf' ql' hl' m'
      hfl_len hph_len hqp_len hqn_len hhp_len hps_len ?_
    rw [← hhdr_eq, ← hh', hvs_eq]
    exact hm'

private theorem clauseTrailOk_to_btInv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hte : h.trail_end.toNat ≤ vs.trail.length) :
    Spec.Backtrack.BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail :=
  { trail_lits_lt := ht.trail_lits_lt
    trail_vars_nodup := by
      rw [List.nodup_iff_pairwise_ne]
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      have hi' : i < h.trail_end.toNat := by simp [hte] at hi; exact hi
      have hj' : j < h.trail_end.toNat := by simp [hte] at hj; exact hj
      intro heq
      simp only [List.getElem_map, List.getElem_take] at heq
      have hget : ∀ k (hk : k < h.trail_end.toNat),
          vs.trail[k]?.getD 0#32 = vs.trail[k]'(Nat.lt_of_lt_of_le hk hte) := fun k hk => by
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hte), Option.getD_some]
      have heq' : (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 := by
        rw [hget i hi', hget j hj']; exact heq
      exact Nat.ne_of_lt hij (ht.trail_vars_nodup i j hi' hj' heq')
    vals_domain := ht.vals_domain
    vals_neg_iff := ht.vals_neg_iff
    trail_vals_true := ht.trail_vals_true
    vals_pos_on_trail := ht.vals_pos_on_trail
    vals_lvl_le := ht.vals_lvl_le
    trail_pos_inv := ht.trail_pos_inv
    frame_trail_lt := ht.frame_trail_lt
    frame_trail_mono := ht.frame_trail_mono
    frame_trail_before_lt := ht.frame_trail_before_lt }

private theorem clauseTrailOk_after_bt0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (ht : ClauseTrailOk F0 F_cur h vs)
    (hcv_eq : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent)
    (hcl0 : h'.cur_level = 0#64)
    (hte' : h'.trail_end.toNat ≤ vs'.trail.length)
    (hb' : Spec.Backtrack.BacktrackTrailInv h' vs'.values vs'.level vs'.trail
      vs'.trail_pos vs'.frame_trail)
    (hvals' : ∀ l < 2 * h.cur_vars.toNat, vs'.values[l]?.getD 0#8 =
      if (vs.level[l / 2]?.getD 0#32).toNat ≤ 0 then vs.values[l]?.getD 0#8 else 0#8)
    (hrsns' : ∀ v < h.cur_vars.toNat, (vs.level[v]?.getD 0#32).toNat ≤ 0 →
      vs'.reason[v]?.getD 0xFFFFFFFF#32 = vs.reason[v]?.getD 0xFFFFFFFF#32) :
    ClauseTrailOk F0 F_cur h' vs' :=
  { ext_sound := hcv_eq.symm ▸ ht.ext_sound
    inconsistent_sound := hinc ▸ ht.inconsistent_sound
    cur_level_le := by rw [hcl0]; simp
    trail_lits_lt := hb'.trail_lits_lt
    trail_vars_nodup := fun i j hi hj heq => by
      by_cases hij_eq : i = j
      · exact hij_eq
      · exfalso
        have hpw := List.pairwise_iff_getElem.mp
          (List.nodup_iff_pairwise_ne.mp hb'.trail_vars_nodup)
        have hi' : i < ((vs'.trail.take h'.trail_end.toNat).map fun l => l.toNat / 2).length := by
          simp [hte', hi]
        have hj' : j < ((vs'.trail.take h'.trail_end.toNat).map fun l => l.toNat / 2).length := by
          simp [hte', hj]
        have hget : ∀ k (hk : k < h'.trail_end.toNat),
            vs'.trail[k]?.getD 0#32 = vs'.trail[k]'(Nat.lt_of_lt_of_le hk hte') := fun k hk => by
          rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hte'), Option.getD_some]
        rcases Nat.lt_or_gt_of_ne hij_eq with hij | hji
        · apply hpw i j hi' hj' hij
          simp only [List.getElem_map, List.getElem_take]
          rw [← hget i hi, ← hget j hj]; exact heq
        · apply hpw j i hj' hi' hji
          simp only [List.getElem_map, List.getElem_take]
          rw [← hget j hj, ← hget i hi]; exact heq.symm
    vals_domain := hb'.vals_domain
    vals_neg_iff := hb'.vals_neg_iff
    trail_vals_true := hb'.trail_vals_true
    vals_pos_on_trail := hb'.vals_pos_on_trail
    vals_lvl_le := hb'.vals_lvl_le
    dec_earliest := fun i j hi hj _ ⟨hpos, _⟩ => by
      have hle := hb'.lvl_le j hj
      rw [hcl0] at hle
      simp at hle
      omega
    levels_inhabited := fun L hL1 hLle => by rw [hcl0] at hLle; simp at hLle; omega
    vals_level0_sound := fun l hl hval _ => by
      have hl' : l < 2 * h.cur_vars.toNat := hcv_eq ▸ hl
      have hv' := hvals' l hl'
      rw [hval] at hv'
      split at hv'
      · rename_i hlvl0
        exact ht.vals_level0_sound l hl' hv'.symm (Nat.le_zero.mp hlvl0)
      · cases hv'
    trail_pos_inv := hb'.trail_pos_inv
    vals_level0_rsn_none := fun l hl hval _ => by
      have hl' : l < 2 * h.cur_vars.toNat := hcv_eq ▸ hl
      have hv' := hvals' l hl'
      rw [hval] at hv'
      split at hv'
      · rename_i hlvl0
        have hltv : l / 2 < h.cur_vars.toNat := by omega
        rw [hrsns' (l / 2) hltv hlvl0]
        exact ht.vals_level0_rsn_none l hl' hv'.symm (Nat.le_zero.mp hlvl0)
      · cases hv'
    frame_trail_lt := hb'.frame_trail_lt
    frame_trail_mono := hb'.frame_trail_mono
    frame_trail_before_lt := hb'.frame_trail_before_lt }

/-- Pilot S1: `Proofs.Clause.backtrackSpecWith` widens cleanly onto
`Spec.Backtrack.backtrackSpec` via `Proofs.Backtrack.backtrackC_widen`. -/
public theorem pilot_clause_backtrack_widen {F0 : CNF Nat} {F_cur : List (List Nat)}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hsub : Proofs.Backtrack.backtrackArrs ⊆ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : FrameCfgStable F) :
    (backtrackSpecWith as F (ClauseTrailOk F0 F_cur)
      (fun _ _ h' vs' => ClauseTrailOk F0 F_cur h' vs')).Le Spec.Backtrack.backtrackSpec := by
  refine Spec.Le.trans ?_
    (Proofs.Backtrack.backtrackC_widen (W := ClauseTrailOk F0 F_cur) hsub hnd hF)
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hte, hpr, hcl, hnz, hlen, htr, htl, hm, hQ⟩
  have hmv31 : h.max_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hmv; omega
  have hlt0 : tl.toNat < h.cur_level.toNat → tl.toNat < h.max_vars.toNat := by
    intro hlt
    have : 0 < h.max_vars.toNat := by
      have : h.cur_level.toNat ≤ h.trail_end.toNat := htr.cur_level_le
      omega
    simpa [htl] using this
  have hbok : Spec.Backtrack.BacktrackOk h vs.values vs.phases_target vs.phases_best vs.flags
      vs.level vs.reason vs.trail vs.trail_pos vs.q_stamp vs.frame_trail vs.heap vs.pos
      vs.score tl :=
    { cur_vars_le := hcv
      max_vars_lt := hmv31
      trail_end_le := hte
      target_lvl_lt := hlt0
      vals_len := (hlen .values (hsub (by decide))).symm ▸ Nat.mul_le_mul_left 2 hcv
      ptgt_len := (hlen .phases_target (hsub (by decide))).symm ▸ hcv
      pbst_len := (hlen .phases_best (hsub (by decide))).symm ▸ hcv
      fl_len := (hlen .flags (hsub (by decide))).symm ▸ hcv
      lvl_len := (hlen .level (hsub (by decide))).symm ▸ hcv
      rsns_len := (hlen .reason (hsub (by decide))).symm ▸ hcv
      trl_len := (hlen .trail (hsub (by decide))).symm ▸ hcv
      tpos_len := (hlen .trail_pos (hsub (by decide))).symm ▸ hcv
      qs_len := (hlen .q_stamp (hsub (by decide))).symm ▸ hcv
      ftrl_len := by
        have hftrl : vs.frame_trail.length = h.max_vars.toNat + 1 :=
          hlen .frame_trail (hsub (by decide))
        omega
      hp_len := (hlen .heap (hsub (by decide))).symm ▸ hcv
      ps_len := (hlen .pos (hsub (by decide))).symm ▸ hcv
      sc_len := (hlen .score (hsub (by decide))).symm ▸ hcv }
  refine ⟨(), h, vs, R, hbok, htr, hm, ?_, ?_⟩
  · rintro ⟨⟩ hle
    rw [htl] at hle
    exact False.elim (hnz (BitVec.eq_of_toNat_eq (Nat.le_zero.mp hle)))
  · rintro ⟨⟩ h' vs' m'
      ⟨hcfg, _, ⟨ta', ba', hl', unass', qsi', qss', te', prop', hh',
        hptgt_l, hpbst_l, hraw⟩, hfl_eq, hqs_eq, hftrl_eq, hsc_eq⟩ hm'
    dsimp [Proofs.Backtrack.backtrackC] at hm'
    subst htl
    have hhdr_eq : Spec.Backtrack.backtrackHdrSet h ta' ba' hl' unass' qsi' qss' te' prop' 0#64 =
        backtrackHdr h te' prop' 0#64 unass' ta' ba' hl' qsi' qss' := by
      cases h; rfl
    let hbt := backtrackHdr h te' prop' 0#64 unass' ta' ba' hl' qsi' qss'
    have hbt_eq : h' = hbt := hh'.trans hhdr_eq
    have hcfg_bt : h.CfgEq hbt := hbt_eq ▸ hcfg
    let vsOut := ArrVals.patch Proofs.Backtrack.backtrackArrs vs vs'
    have hp_mem : ∀ a ∈ Proofs.Backtrack.backtrackArrs, vsOut a = vs' a := fun _ ha =>
      ArrVals.patch_get_of_mem ha
    have hv_o : vsOut.values = vs'.values := hp_mem .values (by decide)
    have hlvl_o : vsOut.level = vs'.level := hp_mem .level (by decide)
    have hrsn_o : vsOut.reason = vs'.reason := hp_mem .reason (by decide)
    have htrl_o : vsOut.trail = vs'.trail := hp_mem .trail (by decide)
    have htp_o : vsOut.trail_pos = vs'.trail_pos := hp_mem .trail_pos (by decide)
    have hft_o : vsOut.frame_trail = vs'.frame_trail := hp_mem .frame_trail (by decide)
    have hinv := clauseTrailOk_to_btInv htr (Nat.le_trans hte (by
      have htl_l : vs.trail.length = h.max_vars.toNat := hlen .trail (hsub (by decide))
      omega))
    rcases hraw with ⟨hvals_l, hlvl_l, hrsn_l, htrl_l, htpos_l, hhp_l, hps_l,
      htele, hprople, _, _, _, _, hrsn_keep, himp⟩
    rcases himp hinv with ⟨hb', _, _, hvals_bw, _, _⟩
    have hlen_post : ArrLensOk hbt backtrackArrs vsOut := by
      intro a ha
      rw [hp_mem a ((by decide : backtrackArrs ⊆ Proofs.Backtrack.backtrackArrs) ha),
        expectedArrLen_congr_hdr hcfg_bt]
      have hlen0 := hlen a (hsub ((by decide : backtrackArrs ⊆ Proofs.Backtrack.backtrackArrs) ha))
      dsimp only [ArrVals.get]
      cases a <;> first
        | exact absurd ha (by decide)
        | exact hvals_l.trans hlen0
        | exact hfl_eq ▸ hlen0
        | exact hlvl_l.trans hlen0
        | exact hrsn_l.trans hlen0
        | exact htrl_l.trans hlen0
        | exact htpos_l.trans hlen0
        | exact hftrl_eq ▸ hlen0
        | exact hptgt_l.trans hlen0
        | exact hpbst_l.trans hlen0
        | exact hhp_l.trans hlen0
        | exact hps_l.trans hlen0
        | exact hqs_eq ▸ hlen0
        | exact hsc_eq ▸ hlen0
    have hbt_post : BacktrackPostOk h hbt vs vsOut :=
      { arr_lens := hlen_post
        unowned_eq := fun a ha => ArrVals.patch_get_of_not_mem (old := vs) (new := vs')
          (fun hm0 => ha ((by decide : Proofs.Backtrack.backtrackArrs ⊆ backtrackArrs) hm0))
        trail_end_le := htele
        propagated_le := hprople
        cur_level_zero := rfl }
    have hb_out : Spec.Backtrack.BacktrackTrailInv hbt vsOut.values vsOut.level vsOut.trail
        vsOut.trail_pos vsOut.frame_trail := by
      rw [hv_o, hlvl_o, htrl_o, htp_o, hft_o, hftrl_eq]
      exact
        { trail_lits_lt := hb'.trail_lits_lt
          trail_vars_nodup := hb'.trail_vars_nodup
          vals_domain := hb'.vals_domain
          vals_neg_iff := hb'.vals_neg_iff
          trail_vals_true := hb'.trail_vals_true
          vals_pos_on_trail := hb'.vals_pos_on_trail
          vals_lvl_le := hb'.vals_lvl_le
          trail_pos_inv := hb'.trail_pos_inv
          frame_trail_lt := hb'.frame_trail_lt
          frame_trail_mono := hb'.frame_trail_mono
          frame_trail_before_lt := hb'.frame_trail_before_lt }
    have htr' := clauseTrailOk_after_bt0 (h' := hbt) (vs' := vsOut) htr rfl rfl rfl (by
      have htl_post : vsOut.trail.length = h.max_vars.toNat :=
        (hlen_post .trail (by decide)).trans
          (congrArg BitVec.toNat (congrArg FullHdrCfg.max_vars hcfg_bt))
      have hte_le : hbt.trail_end.toNat ≤ h.cur_vars.toNat := Nat.le_trans htele hte
      omega) hb_out (by rw [hv_o]; simpa using hvals_bw) (by rw [hrsn_o]; simpa using hrsn_keep)
    rw [hbt_eq] at hm'
    exact hQ te' prop' 0#64 unass' ta' ba' hl' qsi' qss' vsOut m' hbt_post htr' hm'

/-- Pilot S1: `Proofs.Clause.markAddedLitSpecWith` widens cleanly onto
`Spec.Limits.markAddedLiteralSpec` via `Proofs.Limits.markAddedLiteralC_widen`
(zero manual `ArrSet.carve`). -/
public theorem pilot_clause_markAddedLit_widen {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hsub : Proofs.Limits.markAddedArrs ⊆ as)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → Prop} (hF : FrameCfgStable F) :
    (markAddedLitSpecWith as F W).Le Spec.Limits.markAddedLiteralSpec := by
  refine Spec.Le.trans ?_
    (Proofs.Limits.markAddedLiteralC_widen (W := fun h _ => W h) hsub hnd hF)
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, vs, R, hmv, hcv, hlen, hw, hm, hQ⟩
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 := by unfold dimacsBound at hmv; omega
  have hfl_len : h.cur_vars.toNat ≤ vs.flags.length := by
    have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (hsub (by decide))
    omega
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (hsub (by decide))
  refine ⟨(), h, vs, R, ⟨hcv32, hfl_len, hgu_len⟩, hw, hm, ?_, ?_⟩
  · rintro ⟨⟩ hle
    split at hQ
    · exact hQ
    · contradiction
  · rintro ⟨⟩ h' vs' m' ⟨_, hlt, hh', hfl', hgu'⟩ hm'
    dsimp [Proofs.Limits.markAddedLiteralC] at hm'
    rw [hh'] at hm'
    split at hQ
    · contradiction
    · have hvs_eq :
          ArrSet h as ((vs.set .flags vs'.flags).set .glue_used vs'.glue_used) =
            ArrSet h as (ArrVals.patch Proofs.Limits.markAddedArrs vs vs') := by
        refine ArrSet.congr_vals fun x _ => ?_
        rw [ArrVals.patch_get]
        split <;> rename_i hx
        · cases x <;> first | rfl | exact absurd hx (by decide)
        · cases x <;> first | rfl | exact absurd (by decide) hx
      refine hQ m' ?_
      rw [← hfl', ← hgu', hvs_eq]
      exact hm'

end LeanQbe.T.Examples.Kissat.Proofs.Clause
