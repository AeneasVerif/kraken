/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Shared FrameCalc & Domain Helpers for `Proofs.Sweep` Drivers (`Proofs.Sweep.DriverHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. `ArrSet` Carve / Merge & `FullHdr` Framing Helpers -/

public theorem arrSet_merge_call {h h' : FullHdr} {hp : BitVec 64} {as sub : List ArrayFieldTag}
    {vs vs_sub : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs_sub ⋆ ArrSet h (as.filter (· ∉ sub)) vs ⋆ R) m) :
    let vs' := ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a
    (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m ∧
    (∀ a ∈ sub, vs' a = vs_sub a) ∧ (∀ a, a ∉ sub → vs' a = vs a) := by
  intro vs'
  have h1 : ∀ a ∈ sub, vs' a = vs_sub a := fun a ha => by simp [vs', ha]
  have h2 : ∀ a, a ∉ sub → vs' a = vs a := fun a ha => by simp [vs', ha]
  have hsub_eq : ArrSet h' sub vs_sub = ArrSet h' sub vs' :=
    ArrSet.congr_vals fun a ha => (h1 a ha).symm
  have hrest_eq : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha =>
      (h2 a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  rw [hsub_eq, hrest_eq] at hm
  refine ⟨?_, h1, h2⟩; rw [ArrSet.carve sub hsub hnd_as hnd_sub]; framecalc

public theorem sweepKittenHdr_set_sweep_cnt {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) (v : BitVec 64) : SweepKittenHdr (h.set_sweep_cnt v) hp :=
  sweepKittenHdr_of_frame hk (sweepHdrBounds_set_sweep_cnt hk.toBounds v) rfl
public theorem sweepKittenHdr_set_inconsistent {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) (v : BitVec 64) : SweepKittenHdr (h.set_inconsistent v) hp :=
  sweepKittenHdr_of_frame hk (sweepHdrBounds_set_inconsistent hk.toBounds v) rfl
public theorem sweepKittenHdr_set_fuel {h : FullHdr} {hp : BitVec 64} (hk : SweepKittenHdr h hp)
    (v : BitVec 64) : SweepKittenHdr (h.set_fuel v) hp :=
  sweepKittenHdr_of_frame hk (sweepHdrBounds_set_fuel hk.toBounds v) rfl
public theorem sweepKittenHdr_set_flags_arr {h : FullHdr} {hp : BitVec 64}
    (hk : SweepKittenHdr h hp) : SweepKittenHdr h hp := hk

public theorem sweepHwmOk_congr_scr {h h' : FullHdr} {gu scr scr' : List (BitVec 32)}
    (hs : SweepHwmOk h gu scr) (hsc : h'.scratch_cap = h.scratch_cap)
    (heq : kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr' =
      kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr) :
    SweepHwmOk h' gu scr' := by dsimp only [SweepHwmOk] at hs ⊢; rw [hsc, heq]; exact hs

public theorem kittenHwmClean_of_tailEq {L : KittenLayout} {hw : BitVec 32}
    {ks ks' : KittenState} (hle : hw = 0xFFFFFFFF#32 ∨ ks.nv.toNat ≤ hw.toNat)
    (hhwm : KittenHwmClean L hw ks) (htl : kittenTailEq L ks ks') : KittenHwmClean L hw ks' := by
  rcases hwm : hhwm with rfl | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl rfl
  · rcases hle with rfl | hnv_le
    · exact Or.inl rfl
    · refine Or.inr ⟨htl.2.1 ▸ h1, htl.2.1 ▸ h2, htl.2.1 ▸ h3, htl.2.1 ▸ h4, fun v hv1 hv2 => ?_⟩
      rw [htl.2.1] at hv2
      have h7 := htl.2.2 v (Nat.le_trans hnv_le hv1) hv2
      simpa only [h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2.1,
        h7.2.2.2.2.2.2] using h5 v hv1 hv2

public theorem sweepHwmOk_of_tailEq {h h' : FullHdr} {gu scr scr' : List (BitVec 32)}
    (hs : SweepHwmOk h gu scr) (hsc : h'.scratch_cap = h.scratch_cap)
    (htl : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat) (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (hnv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv) :
    SweepHwmOk h' gu scr' := by
  dsimp only [SweepHwmOk] at hs ⊢; rw [hsc]
  have hle' : gu[swpGuHwm]?.getD 0#32 = 0xFFFFFFFF#32 ∨
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat ≤
        (gu[swpGuHwm]?.getD 0#32).toNat :=
    hs.2.elim (fun heq => Or.inl (by rw [heq]; rfl)) Or.inr
  exact ⟨kittenHwmClean_of_tailEq hle' hs.1 htl, by rw [hnv]; exact hs.2⟩

public theorem sweepConeOk_congr {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {nv : Nat}
    (hc : SweepConeOk F_cur h vs nv)
    (hsc : h'.scratch_cap = h.scratch_cap) (hcv : h'.cur_vars = h.cur_vars)
    (hws : vs'.work_stk1 = vs.work_stk1)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur vs.work_stk1 nv)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf))
    (hnv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf).nv =
      BitVec.ofNat 32 nv) :
    SweepConeOk F_cur h' vs' nv :=
  { nv_pos := hc.nv_pos, nv_le_maxV := hsc ▸ hc.nv_le_maxV, nv_le_cv := hcv ▸ hc.nv_le_cv
    cone_lt := fun i hi => by rw [hws, hcv]; exact hc.cone_lt i hi
    scr_ge := hsc ▸ hc.scr_ge, inv := by rw [hsc, hws]; exact hinv
    nv_eq := by rw [hsc]; exact hnv }

/-! ## 2. Scratchpad / `KittenState` Slab & Indexing Helpers -/

public theorem sweep_layout_scrLen {h : FullHdr} (hge : kittenMinScr ≤ h.scratch_cap.toNat) :
    (kittenLayoutOfCap h.scratch_cap.toNat).scrLen = h.scratch_cap.toNat :=
  kittenLayoutOfCap_scrLen hge

public theorem sweep_layout_valid {h : FullHdr} (hge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlt : h.scratch_cap.toNat < dimacsBound) :
    (kittenLayoutOfCap h.scratch_cap.toNat).Valid := kittenLayoutOfCap_valid hge hlt

public theorem sweep_maxV_bounds {h : FullHdr} (hge : kittenMinScr ≤ h.scratch_cap.toNat) :
    512 ≤ (kittenLayoutOfCap h.scratch_cap.toNat).maxV ∧
    (kittenLayoutOfCap h.scratch_cap.toNat).maxV ≤ 8192 ∧
    (kittenLayoutOfCap h.scratch_cap.toNat).maxV = kittenMaxVars h.scratch_cap.toNat :=
  let hb := kittenMaxVars_bounds hge; ⟨hb.1, hb.2.1, rfl⟩

public theorem kittenStateOfScratch_set_prefix {L : KittenLayout} {scr : List (BitVec 32)}
    {idx : Nat} {v : BitVec 32} (hidx : idx < L.k6Base) :
    kittenStateOfScratch L (scr.set idx v) = kittenStateOfScratch L scr := by
  have hdrop : (scr.set idx v).drop L.k6Base = scr.drop L.k6Base := by
    apply List.ext_getElem; · simp [List.length_drop, List.length_set]
    · intro j hj1 hj2; simp only [List.getElem_drop]; rw [List.getElem_set_ne (by omega)]
  unfold kittenStateOfScratch; rw [hdrop]

public theorem kittenStateOfScratch_congr {L : KittenLayout} {scrA scrB : List (BitVec 32)}
    (hlenA : scrA.length = L.scrLen) (hlenB : scrB.length = L.scrLen)
    (heq : ∀ i < L.scrLen, L.k6Base ≤ i → scrB[i]? = scrA[i]?) :
    kittenStateOfScratch L scrB = kittenStateOfScratch L scrA := by
  have hdrop : scrB.drop L.k6Base = scrA.drop L.k6Base := by
    apply List.ext_getElem; · simp [List.length_drop, hlenA, hlenB]
    · intro j hj1 hj2; simp only [List.getElem_drop]
      have hj_lt : L.k6Base + j < L.scrLen := by simp [List.length_drop, hlenB] at hj1; omega
      have hq := heq (L.k6Base + j) hj_lt (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
  unfold kittenStateOfScratch; rw [hdrop]

public theorem kittenSubOfSlab_scratch_eq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (_hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    kittenSubOfSlab L (scr.drop L.k6Base) = E ∧ E.Valid ∧ E.cap = L ∧ E.effV = ks.max_v.toNat ∧
    ks.ShapesOk E ∧ KittenClausesOk E P ks := by
  intro ks E; exact ⟨rfl, kittenSubOf_valid hL ks.max_v.toNat, kittenSubOf_cap L ks.max_v.toNat,
    kittenSubOf_effV hinv.heff, hinv.shapes, hinv.clauses⟩

public theorem sweep_scr_k6_read {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    (∀ idx < 25, L.k6Base + idx < scr.length) ∧
    scr[L.k6Base + 6]?.getD 0#32 = ks.incons ∧ scr[L.k6Base + 11]?.getD 0#32 = ks.ticks ∧
    scr[L.k6Base + 18]?.getD 0#32 = ks.status ∧ scr[L.k6Base + 21]?.getD 0#32 = ks.max_v ∧
    scr[L.k6Base + 24]?.getD 0#32 = ks.neq ∧ ks.max_v = E.mv32 := by
  intro ks E
  have hkb : L.k6Base + 32 ≤ L.scrLen := by
    have := hL.2.2.1; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  have hdrop : ∀ idx : Nat, (scr.drop L.k6Base)[idx]? = scr[L.k6Base + idx]? := fun _ =>
    List.getElem?_drop
  exact ⟨fun idx hi => by rw [hlen]; omega,
    (congrArg (·.getD 0#32) (hdrop 6)).symm, (congrArg (·.getD 0#32) (hdrop 11)).symm,
    (congrArg (·.getD 0#32) (hdrop 18)).symm, (congrArg (·.getD 0#32) (hdrop 21)).symm,
    (congrArg (·.getD 0#32) (hdrop 24)).symm, hinv.clauses.max_v_eq⟩

public theorem kittenStateOfScratch_set_k6Hdr {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (_hinv : KittenInv L P (kittenStateOfScratch L scr)) {idx : Nat} (hidx : idx < 25)
    (hne21 : idx ≠ 21) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    let scr' := scr.set (L.k6Base + idx) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenSubOfSlab L (scr'.drop L.k6Base) = E ∧
    kittenStateOfScratch L scr' = KittenState.ofSlabAt E ((scr.drop L.k6Base).set idx v) := by
  intro ks E scr'
  have hlen' : scr'.length = L.scrLen := List.length_set.trans hlen
  have hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => List.getElem?_set_ne (by omega)
  have hdrop : scr'.drop L.k6Base = (scr.drop L.k6Base).set idx v := by
    apply List.ext_getElem
    · simp [scr', List.length_drop, List.length_set]
    · intro j hj1 hj2; simp only [scr', List.getElem_drop]
      by_cases hj : j = idx
      · subst hj
        have hlt : L.k6Base + j < scr.length := by
          have := hL.2.2.1; rw [hlen]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
        rw [List.getElem_set_self (by simp [hlt]), List.getElem_set_self (by
          simp [List.length_drop]; omega)]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hj), List.getElem_drop]
  have hsub : kittenSubOfSlab L (scr'.drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hdrop, List.getElem?_set_ne (by omega)]; rfl
  have hof :
      kittenStateOfScratch L scr' = KittenState.ofSlabAt E ((scr.drop L.k6Base).set idx v) := by
    unfold kittenStateOfScratch KittenState.ofSlab; rw [hsub, hdrop]
  exact ⟨hlen', hpre, hsub, hof⟩

private theorem drop_set_eq_of_lt {α : Type _} (xs : List α) {idx k : Nat} (v : α)
    (hik : idx < k) : (xs.set idx v).drop k = xs.drop k := by
  apply List.ext_getElem?; intro j; simp only [List.getElem?_drop]
  exact List.getElem?_set_ne (by omega : idx ≠ k + j)

private theorem take_drop_set_disj {α : Type _} (xs : List α) {idx a b : Nat} (v : α)
    (h : idx < a ∨ a + b ≤ idx) : (((xs.set idx v).drop a).take b) = (xs.drop a).take b := by
  apply List.ext_getElem?; intro k; simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hk : k < b
  · simp [hk, List.getElem?_set_ne (by omega : idx ≠ a + k)]
  · simp [hk]

private theorem take_drop_set_hit {α : Type _} (xs : List α) {idx a b : Nat} (v : α)
    (ha : a ≤ idx) (hb : idx < a + b) (hidx : idx < xs.length) :
    (((xs.set idx v).drop a).take b) = ((xs.drop a).take b).set (idx - a) v := by
  apply List.ext_getElem?; intro k; simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hka : k = idx - a
  · subst hka
    have hk : idx - a < b := by omega
    have hsum : a + (idx - a) = idx := by omega
    have hlt_sub : idx - a < ((xs.drop a).take b).length := by
      simp [List.length_take, List.length_drop]; omega
    simp only [hk, ↓reduceIte, hsum]
    rw [List.getElem?_set_self hidx, List.getElem?_set_self hlt_sub]
  · rw [List.getElem?_set_ne (Ne.symm hka)]; simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hk : k < b <;> simp [hk, List.getElem?_set_ne (by omega : idx ≠ a + k)]

private theorem kittenSub_offsets_ge_25 (E : KittenSub) :
    25 ≤ E.oLvl ∧ 25 ≤ E.oRsn ∧ 25 ≤ E.oQPrev ∧ 25 ≤ E.oQNext ∧ 25 ≤ E.oQStamp ∧ 25 ≤ E.oTrl ∧
    25 ≤ E.oFlags ∧ 25 ≤ E.oAna ∧ 25 ≤ E.oKl ∧ 25 ≤ E.oAssump ∧ 25 ≤ E.oVals ∧ 25 ≤ E.oWHead ∧
    25 ≤ E.oWLink ∧ 25 ≤ E.oClOff ∧ 25 ≤ E.oClSz ∧ 25 ≤ E.oArena := by
  simp only [KittenSub.oArena, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink, KittenSub.oKl,
    KittenSub.oWHead, KittenSub.oVals, KittenSub.oAssump, KittenSub.oAna, KittenSub.oFlags,
    KittenSub.oTrl, KittenSub.oQStamp, KittenSub.oQNext, KittenSub.oQPrev, KittenSub.oRsn,
    KittenSub.oLvl]; omega

private theorem kittenSub_drops_set {xs : List (BitVec 32)} (E : KittenSub) {idx : Nat}
    (v : BitVec 32) (hidx : idx < 25) : let xs' := xs.set idx v
    xs'.drop 25 = xs.drop 25 ∧ xs'.drop E.oLvl = xs.drop E.oLvl ∧ xs'.drop E.oRsn = xs.drop E.oRsn ∧
    xs'.drop E.oQPrev = xs.drop E.oQPrev ∧ xs'.drop E.oQNext = xs.drop E.oQNext ∧
    xs'.drop E.oQStamp = xs.drop E.oQStamp ∧ xs'.drop E.oTrl = xs.drop E.oTrl ∧
    xs'.drop E.oFlags = xs.drop E.oFlags ∧ xs'.drop E.oAna = xs.drop E.oAna ∧
    xs'.drop E.oKl = xs.drop E.oKl ∧ xs'.drop E.oAssump = xs.drop E.oAssump ∧
    xs'.drop E.oVals = xs.drop E.oVals ∧ xs'.drop E.oWHead = xs.drop E.oWHead ∧
    xs'.drop E.oWLink = xs.drop E.oWLink ∧ xs'.drop E.oClOff = xs.drop E.oClOff ∧
    xs'.drop E.oClSz = xs.drop E.oClSz ∧ xs'.drop E.oArena = xs.drop E.oArena := by
  intro xs'; have _ho := kittenSub_offsets_ge_25 E
  let g {k : Nat} (hk : idx < k := by omega) := drop_set_eq_of_lt xs v hk
  exact ⟨g, g, g, g, g, g, g, g, g, g, g, g, g, g, g, g, g⟩

public theorem kittenStateOfScratch_set_nassump {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let scr' := scr.set (L.k6Base + 15) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with nassump := v } := by
  intro ks scr'; have hkb := hL.2.2.1
  have hdrop_lt : 15 < (scr.drop L.k6Base).length := by
    rw [List.length_drop, hlen]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  obtain ⟨hlen', hpre, _, hof⟩ :=
    kittenStateOfScratch_set_k6Hdr hL hlen hinv (idx := 15) (by decide) (by decide) v
  refine ⟨hlen', hpre, ?_⟩; rw [hof]; dsimp only [ks, kittenStateOfScratch, KittenState.ofSlab]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hd := kittenSub_drops_set (xs := scr.drop L.k6Base) E (idx := 15) v (by decide)
  have h15 : ∀ j < 25, j ≠ 15 → ((scr.drop L.k6Base).set 15 v)[j]? = (scr.drop L.k6Base)[j]? :=
    fun _ _ hne => List.getElem?_set_ne (Ne.symm hne)
  let t (j : Nat) (h1 : j < 25 := by decide) (h2 : j ≠ 15 := by decide) := h15 j h1 h2
  change KittenState.ofSlabAt E ((scr.drop L.k6Base).set 15 v) =
    { KittenState.ofSlabAt E (scr.drop L.k6Base) with nassump := v }
  unfold KittenState.ofSlabAt; rw [List.getElem?_set_self hdrop_lt]
  simp only [Option.getD_some, t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10, t 11, t 12,
    t 13, t 14, t 16, t 17, t 18, t 19, t 20, t 21, t 22, t 23, t 24, hd.1, hd.2.1, hd.2.2.1,
    hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

public theorem kittenStateOfScratch_set_neq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let scr' := scr.set (L.k6Base + 24) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with neq := v } := by
  intro ks scr'; have hkb := hL.2.2.1
  have hdrop_lt : 24 < (scr.drop L.k6Base).length := by
    rw [List.length_drop, hlen]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  obtain ⟨hlen', hpre, _, hof⟩ :=
    kittenStateOfScratch_set_k6Hdr hL hlen hinv (idx := 24) (by decide) (by decide) v
  refine ⟨hlen', hpre, ?_⟩; rw [hof]; dsimp only [ks, kittenStateOfScratch, KittenState.ofSlab]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hd := kittenSub_drops_set (xs := scr.drop L.k6Base) E (idx := 24) v (by decide)
  have h24 : ∀ j < 25, j ≠ 24 → ((scr.drop L.k6Base).set 24 v)[j]? = (scr.drop L.k6Base)[j]? :=
    fun _ _ hne => List.getElem?_set_ne (Ne.symm hne)
  let d (j : Nat) (h1 : j < 25 := by decide) (h2 : j ≠ 24 := by decide) := h24 j h1 h2
  change KittenState.ofSlabAt E ((scr.drop L.k6Base).set 24 v) =
    { KittenState.ofSlabAt E (scr.drop L.k6Base) with neq := v }
  unfold KittenState.ofSlabAt; rw [List.getElem?_set_self hdrop_lt]
  simp only [Option.getD_some, d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8, d 9, d 10, d 11, d 12,
    d 13, d 14, d 15, d 16, d 17, d 18, d 19, d 20, d 21, d 22, d 23, hd.1, hd.2.1, hd.2.2.1,
    hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

public theorem kittenStateOfScratch_set_assump {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (_hinv : KittenInv L P (kittenStateOfScratch L scr)) {j : Nat}
    (hj : j < (kittenSubOf L (kittenStateOfScratch L scr).max_v.toNat).effV) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    let scr' := scr.set (L.k6Base + (E.oAssump + j)) v
    scr'.length = L.scrLen ∧
    (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with assump := ks.assump.set j v } := by
  intro ks E scr'
  change j < E.effV at hj
  have hE : E.Valid := kittenSubOf_valid hL _
  have hcap : E.cap = L := kittenSubOf_cap L _
  have hff : E.effFixed < L.k6Fixed := hcap ▸ kittenSub_effFixed_lt_k6Fixed hE
  have h_all : 32 ≤ E.oAssump + j ∧ E.oAssump + j < E.oVals ∧ E.oAssump + j < E.oArena ∧
      E.oAssump + j < L.slabLen := by
    have := hL.2.2.1
    simp only [KittenLayout.slabLen, KittenSub.effFixed, KittenSub.oArena, KittenSub.oClSz,
      KittenSub.oClOff, KittenSub.oWLink, KittenSub.oVals, KittenSub.oAssump] at *
    omega
  have hdrop : scr'.drop L.k6Base = (scr.drop L.k6Base).set (E.oAssump + j) v := by
    apply List.ext_getElem?; intro k; dsimp only [scr']; rw [List.getElem?_drop]
    by_cases hkj : k = E.oAssump + j
    · rw [hkj]
      have hlt1 : L.k6Base + (E.oAssump + j) < scr.length := by
        have := h_all.2.2.2; rw [hlen, KittenLayout.scrLen]
        unfold KittenLayout.slabLen at this; omega
      have hlt2 : E.oAssump + j < (scr.drop L.k6Base).length := by
        have := h_all.2.2.2; rw [List.length_drop, hlen, KittenLayout.scrLen]
        unfold KittenLayout.slabLen at this; omega
      rw [List.getElem?_set_self hlt1, List.getElem?_set_self hlt2]
    · rw [List.getElem?_set_ne (by omega : L.k6Base + (E.oAssump + j) ≠ L.k6Base + k),
        List.getElem?_set_ne (Ne.symm hkj), List.getElem?_drop]
  have hsub : kittenSubOfSlab L (scr'.drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hdrop, List.getElem?_set_ne (by omega : E.oAssump + j ≠ 21)]; rfl
  refine ⟨List.length_set.trans hlen, fun i hi => List.getElem?_set_ne (by omega), ?_⟩
  dsimp only [ks]; unfold kittenStateOfScratch KittenState.ofSlab; rw [hsub, hdrop]
  change KittenState.ofSlabAt E ((scr.drop L.k6Base).set (E.oAssump + j) v) =
    { KittenState.ofSlabAt E (scr.drop L.k6Base) with
      assump := (KittenState.ofSlabAt E (scr.drop L.k6Base)).assump.set j v }
  have h_hdr : ∀ k < 25, ((scr.drop L.k6Base).set (E.oAssump + j) v)[k]? =
      (scr.drop L.k6Base)[k]? := fun k hk => List.getElem?_set_ne (by omega)
  have h_le : ∀ {a len}, a + len ≤ E.oAssump →
      (((scr.drop L.k6Base).set (E.oAssump + j) v).drop a).take len =
        ((scr.drop L.k6Base).drop a).take len := fun h => take_drop_set_disj _ _ (Or.inr (by omega))
  have h_ge : ∀ {a len}, E.oVals ≤ a →
      (((scr.drop L.k6Base).set (E.oAssump + j) v).drop a).take len =
        ((scr.drop L.k6Base).drop a).take len := fun h => take_drop_set_disj _ _ (Or.inl (by omega))
  have hdrop_len : E.oAssump + j < (scr.drop L.k6Base).length := by
    have := h_all.2.2.2; rw [List.length_drop, hlen, KittenLayout.scrLen]
    unfold KittenLayout.slabLen at this; omega
  have hass_eq : (((scr.drop L.k6Base).set (E.oAssump + j) v).drop E.oAssump).take E.effV =
      (((scr.drop L.k6Base).drop E.oAssump).take E.effV).set j v := by
    rw [take_drop_set_hit _ _ (by omega)
        (by simp only [KittenSub.oVals, KittenSub.oAssump] at *; omega) hdrop_len,
      show E.oAssump + j - E.oAssump = j by omega]
  have h_arena : ((scr.drop L.k6Base).set (E.oAssump + j) v).drop E.oArena =
      (scr.drop L.k6Base).drop E.oArena := drop_set_eq_of_lt _ _ h_all.2.2.1
  let h (k : Nat) (hk : k < 25 := by decide) := h_hdr k hk
  unfold KittenState.ofSlabAt
  simp only [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14, h 15,
    h 16, h 17, h 18, h 19, h 20, h 21, h 22, h 23, h 24, hass_eq, h_arena,
    h_le (a := 25) (len := 7) (by simp only [KittenSub.oAssump]; omega),
    h_le (a := E.oLvl) (len := E.effV) (by simp only [KittenSub.oLvl, KittenSub.oAssump]; omega),
    h_le (a := E.oRsn) (len := E.effV) (by simp only [KittenSub.oRsn, KittenSub.oAssump]; omega),
    h_le (a := E.oQPrev) (len := E.effV)
      (by simp only [KittenSub.oQPrev, KittenSub.oAssump]; omega),
    h_le (a := E.oQNext) (len := E.effV)
      (by simp only [KittenSub.oQNext, KittenSub.oAssump]; omega),
    h_le (a := E.oQStamp) (len := E.effV)
      (by simp only [KittenSub.oQStamp, KittenSub.oAssump]; omega),
    h_le (a := E.oTrl) (len := E.effV) (by simp only [KittenSub.oTrl, KittenSub.oAssump]; omega),
    h_le (a := E.oFlags) (len := E.effV)
      (by simp only [KittenSub.oFlags, KittenSub.oAssump]; omega),
    h_le (a := E.oAna) (len := E.effV) (by simp only [KittenSub.oAna, KittenSub.oAssump]; omega),
    h_le (a := E.oKl) (len := E.effV) (by simp only [KittenSub.oKl, KittenSub.oAssump]; omega),
    h_ge (a := E.oVals) (len := E.effV / 2) (Nat.le_refl _),
    h_ge (a := E.oWHead) (len := 2 * E.effV)
      (by simp only [KittenSub.oWHead, KittenSub.oVals]; omega),
    h_ge (a := E.oWLink) (len := 4 * E.maxCl)
      (by simp only [KittenSub.oWLink, KittenSub.oVals]; omega),
    h_ge (a := E.oClOff) (len := E.maxCl)
      (by simp only [KittenSub.oClOff, KittenSub.oWLink, KittenSub.oVals]; omega),
    h_ge (a := E.oClSz) (len := E.maxCl)
      (by simp only [KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink, KittenSub.oVals]; omega)]

/-! ## 3. `KittenInv` Update Helpers (`nassump`, `assump`, `neq`) -/

public theorem kittenInv_set_neq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (v : BitVec 32) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with neq := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem kittenInv_set_assump1 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {a0 : BitVec 32} (ha0 : a0.toNat < 2 * ks.nv.toNat)
    (hinv : KittenInv L P ks) :
    let ks' := { ks with nassump := 1#32, assump := ks.assump.set 0 a0 }
    KittenInv L P ks' ∧ ks'.nv = ks.nv ∧ kittenTailEq L ks ks' ∧
    kittenAssumpLits ks' = [a0.toNat] ∧ ks'.neq = ks.neq := by
  intro ks'; have hcl := hinv.clauses
  have heff : 256 ≤ (kittenSubOf L ks.max_v.toNat).effV := by
    rw [kittenSubOf_effV hinv.heff]; exact hinv.heff.1
  have ha0_lt : 0 < ks.assump.length := by rw [hinv.shapes.assump_len]; omega
  refine ⟨⟨hinv.heff,
    { hinv.shapes with assump_len := List.length_set.trans hinv.shapes.assump_len },
    { hcl with
      nassump_le := by dsimp only [ks']; simp; omega
      assump_ok := fun i hi => by
        dsimp only [ks'] at hi ⊢; have hi0 : i = 0 := by simp at hi; omega
        subst hi0; rw [List.getElem?_set_self ha0_lt, Option.getD_some]; exact ha0 },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, rfl,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
  unfold kittenAssumpLits; dsimp only [ks']
  cases h : ks.assump with | nil => simp [h] at ha0_lt | cons x xs => simp [List.set, List.take]

public theorem kittenInv_set_assump2 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {a0 a1 : BitVec 32}
    (ha0 : a0.toNat < 2 * ks.nv.toNat) (ha1 : a1.toNat < 2 * ks.nv.toNat)
    (hinv : KittenInv L P ks) :
    let ks' := { ks with nassump := 2#32, assump := (ks.assump.set 0 a0).set 1 a1 }
    KittenInv L P ks' ∧ ks'.nv = ks.nv ∧ kittenTailEq L ks ks' ∧
    kittenAssumpLits ks' = [a0.toNat, a1.toNat] ∧ ks'.neq = ks.neq := by
  intro ks'; have hcl := hinv.clauses
  have heff : 256 ≤ (kittenSubOf L ks.max_v.toNat).effV := by
    rw [kittenSubOf_effV hinv.heff]; exact hinv.heff.1
  have ha1_lt : 1 < ks.assump.length := by rw [hinv.shapes.assump_len]; omega
  refine ⟨⟨hinv.heff, { hinv.shapes with
      assump_len := by dsimp only [ks']; simp [List.length_set, hinv.shapes.assump_len] },
    { hcl with
      nassump_le := by dsimp only [ks']; simp; omega
      assump_ok := fun i hi => by
        dsimp only [ks'] at hi ⊢; have h2 : i < 2 := by simp at hi; exact hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by omega), Option.getD_some]
          exact ha0
        · rw [List.getElem?_set_self (by simp; exact ha1_lt), Option.getD_some]; exact ha1 },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, rfl,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
  unfold kittenAssumpLits; dsimp only [ks']
  cases h : ks.assump with
  | nil => simp [h] at ha1_lt
  | cons _ tl0 =>
    cases tl0 with | nil => simp [h] at ha1_lt | cons _ _ => simp [List.set, List.take]

/-! ## 4. Cone Model-Set Unsat, Entailment, & Alignment Helpers -/

public theorem coneModelSet_unsat_of_empty {F_cur : List (List Nat)} {ws1 : List (BitVec 32)}
    {nv : Nat} (h : ∀ β, ¬ ConeModelSet F_cur ws1 nv β) : (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hα
  exact h (fun i => α (ws1[i]?.getD 0#32).toNat) ⟨α, hα, fun _ _ => rfl⟩

public theorem coneModelSet_unsat_unit {F_cur : List (List Nat)} {ws1 : List (BitVec 32)}
    {nv a : Nat} (h : ∀ β, ConeModelSet F_cur ws1 nv β → ¬ (unitsCnf [a]).Sat β) :
    kittenSemEntails (ConeModelSet F_cur ws1 nv) [a ^^^ 1] ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat + (a ^^^ 1) % 2]) := by
  have hsem : kittenSemEntails (ConeModelSet F_cur ws1 nv) [a ^^^ 1] := fun β hβ => by
    rw [show a ^^^ 1 = litNeg a from rfl, sat_cnfClause_litNeg_iff]; intro hsat
    exact h β hβ ((sat_unitsCnf_iff β [a]).mpr fun l hl => by
      simp only [List.mem_singleton] at hl; subst hl; exact hsat)
  refine ⟨hsem, ?_⟩; rw [CNF.entails_clause_def]; intro α hα
  have hsat := hsem (fun i => α (ws1[i]?.getD 0#32).toNat) ⟨α, hα, fun _ _ => rfl⟩
  rw [clause_sat_cnfClause_iff] at hsat ⊢; obtain ⟨l, hl, hls⟩ := hsat
  simp only [List.mem_singleton] at hl; subst hl
  refine ⟨2 * (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat + (a ^^^ 1) % 2, List.mem_singleton.mpr rfl, ?_⟩
  unfold litVar litSign at hls ⊢
  simpa only [show (2 * (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat + (a ^^^ 1) % 2) / 2 =
      (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat by omega,
    show (2 * (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat + (a ^^^ 1) % 2) % 2 =
      (a ^^^ 1) % 2 by omega] using hls

public theorem coneModelSet_unsat_bin {F_cur : List (List Nat)} {ws1 : List (BitVec 32)}
    {nv a0 a1 : Nat} (h : ∀ β, ConeModelSet F_cur ws1 nv β → ¬ (unitsCnf [a0, a1]).Sat β) :
    kittenSemEntails (ConeModelSet F_cur ws1 nv) [a0 ^^^ 1, a1 ^^^ 1] ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [2 * (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat + (a0 ^^^ 1) % 2,
                  2 * (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat + (a1 ^^^ 1) % 2]) := by
  have hsem : kittenSemEntails (ConeModelSet F_cur ws1 nv) [a0 ^^^ 1, a1 ^^^ 1] := fun β hβ =>
    Classical.byContradiction fun hnot => by
      have h0 : (cnfClause [a0]).Sat β := Classical.byContradiction fun hn0 =>
        hnot ((clause_sat_cnfClause_iff β _).mpr ⟨a0 ^^^ 1, List.mem_cons_self ..,
          (sat_cnfClause_singleton β (a0 ^^^ 1)).mp ((sat_cnfClause_litNeg_iff β a0).mpr hn0)⟩)
      have h1 : (cnfClause [a1]).Sat β := Classical.byContradiction fun hn1 =>
        hnot ((clause_sat_cnfClause_iff β _).mpr ⟨a1 ^^^ 1,
          List.mem_cons_of_mem _ (List.mem_cons_self ..),
          (sat_cnfClause_singleton β (a1 ^^^ 1)).mp ((sat_cnfClause_litNeg_iff β a1).mpr hn1)⟩)
      exact h β hβ ((sat_unitsCnf_iff β [a0, a1]).mpr fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> assumption)
  refine ⟨hsem, ?_⟩; rw [CNF.entails_clause_def]; intro α hα
  have hsat := hsem (fun i => α (ws1[i]?.getD 0#32).toNat) ⟨α, hα, fun _ _ => rfl⟩
  rw [clause_sat_cnfClause_iff] at hsat ⊢; obtain ⟨x, hx, hxs⟩ := hsat
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
  · refine ⟨2 * (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat + (a0 ^^^ 1) % 2, List.mem_cons_self .., ?_⟩
    unfold litVar litSign at hxs ⊢; simpa only [
      show (2 * (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat + (a0 ^^^ 1) % 2) / 2 =
        (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat by omega,
      show (2 * (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat + (a0 ^^^ 1) % 2) % 2 =
        (a0 ^^^ 1) % 2 by omega] using hxs
  · refine ⟨2 * (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat + (a1 ^^^ 1) % 2,
      List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    unfold litVar litSign at hxs ⊢; simpa only [
      show (2 * (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat + (a1 ^^^ 1) % 2) / 2 =
        (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat by omega,
      show (2 * (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat + (a1 ^^^ 1) % 2) % 2 =
        (a1 ^^^ 1) % 2 by omega] using hxs

public theorem sweep_expose_kvals {L : KittenLayout} {P : (Nat → Bool) → Prop} {p : BitVec 64}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (_hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    let kp := L.kPtr p; let off := fun k => kp + BitVec.ofNat 64 (4 * k)
    array (t := i32) p scr = (array (t := i32) p (scr.take L.k6Base) ⋆
      array (t := i8) (off E.oVals) ks.vals ⋆
      (array (t := i32) kp (kittenHdrWords ks) ⋆ array (t := i32) (off E.oLvl) ks.lvlArr ⋆
       array (t := i32) (off E.oRsn) ks.rsn ⋆ array (t := i32) (off E.oQPrev) ks.qprev ⋆
       array (t := i32) (off E.oQNext) ks.qnext ⋆ array (t := i32) (off E.oQStamp) ks.qstampArr ⋆
       array (t := i32) (off E.oTrl) ks.trl ⋆ array (t := i32) (off E.oFlags) ks.flags ⋆
       array (t := i32) (off E.oAna) ks.ana ⋆ array (t := i32) (off E.oKl) ks.kl ⋆
       array (t := i32) (off E.oAssump) ks.assump ⋆ array (t := i32) (off E.oWHead) ks.whead ⋆
       array (t := i32) (off E.oWLink) (kittenInterleave ks.wnext ks.wblit) ⋆
       array (t := i32) (off E.oClOff) ks.clOff ⋆ array (t := i32) (off E.oClSz) ks.clSz ⋆
       array (t := i32) (off E.oArena) ks.arena)) := by
  intro ks E kp off; dsimp only [kp, off]; rw [array_scratch_eq_kitten hL hlen]
  change (array (t := i32) p (scr.take L.k6Base) ⋆ kittenMem E (L.kPtr p) ks) = _
  unfold kittenMem; funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

public theorem sweepEqBufOk_push {F_cur : List (List Nat)} {cv neq : Nat}
    {ws2 : List (BitVec 32)} {la lc : BitVec 32}
    (hok : SweepEqBufOk F_cur cv ws2 neq) (hlt : neq < cv)
    (hbd0 : 2 * neq < ws2.length) (hbd1 : 2 * neq + 1 < ws2.length)
    (hla : la.toNat < 2 * cv) (hlc : lc.toNat < 2 * cv)
    (heq : LitEquiv (cnfOfClauses F_cur) la.toNat lc.toNat) :
    SweepEqBufOk F_cur cv ((ws2.set (2 * neq) la).set (2 * neq + 1) lc) (neq + 1) := by
  refine ⟨by omega, fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hok.2 i hi'
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hbd0, Option.getD_some,
      List.getElem?_set_self (by simp [List.length_set]; exact hbd1), Option.getD_some]
    exact ⟨hla, hlc, heq⟩

public theorem sweepEqBufOk_mono {F_cur : List (List Nat)} {cv neq : Nat}
    {ws2 ws2' : List (BitVec 32)} (hok : SweepEqBufOk F_cur cv ws2 neq)
    (hpre : ∀ i < 2 * neq, ws2'[i]? = ws2[i]?) : SweepEqBufOk F_cur cv ws2' neq :=
  ⟨hok.1, fun i hi => by
    rw [hpre (2 * i) (by omega), hpre (2 * i + 1) (by omega)]; exact hok.2 i hi⟩

/-! ## 5. BitVec Literal Arithmetic & Equivalence Helpers -/

public theorem bv32_shl1_or_bit (i b : BitVec 32) (hi : i.toNat < 2 ^ 30) (hb : b.toNat < 2) :
    ((i <<< 1#32) ||| b : BitVec 32).toNat = 2 * i.toNat + b.toNat := by
  have hsh : (i <<< 1#32 : BitVec 32).toNat = 2 * i.toNat := by
    rw [show (i <<< 1#32 : BitVec 32) = i <<< 1 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, hsh]
  rcases (by omega : b.toNat = 0 ∨ b.toNat = 1) with hb0 | hb1
  · rw [hb0, Nat.or_zero, Nat.add_zero]
  · rw [hb1]; apply Nat.eq_of_testBit_eq; intro k; rcases k with _ | k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (1 : Nat) / 2 = 0 by omega, show (2 * i.toNat + 1) / 2 = i.toNat by omega]

public theorem bv32_lit_xor1 (l : BitVec 32) : (l ^^^ 1#32 : BitVec 32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]

public theorem nat_xor1_lit2 (x b : Nat) (hb : b < 2) : (2 * x + b) ^^^ 1 = 2 * x + (1 - b) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> exact Nat.eq_of_testBit_eq fun k => by
    rcases k with _ | k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * x + 1) / 2 = x by omega, show (1 : Nat) / 2 = 0 by omega]

public theorem litEquiv_of_sweep_unsat {F_cur : List (List Nat)} {gv_a gv_c pol : Nat}
    (hpol : pol < 2)
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * gv_a + 1, 2 * gv_c + pol]))
    (h2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * gv_a, 2 * gv_c + (1 - pol)])) :
    LitEquiv (cnfOfClauses F_cur) (2 * gv_a) (2 * gv_c + pol) := by
  rw [CNF.entails_clause_def] at h1 h2; refine litEquiv_iff_eval.mpr fun α hα => ?_
  have hs1 := (clause_sat_cnfClause_iff α _).mp (h1 α hα)
  have hs2 := (clause_sat_cnfClause_iff α _).mp (h2 α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2
  have ha1 : 2 * gv_a + 1 = litNeg (2 * gv_a) := (nat_xor1_lit2 gv_a 0 (by decide)).symm
  have hc1 : 2 * gv_c + (1 - pol) = litNeg (2 * gv_c + pol) :=
    (nat_xor1_lit2 gv_c pol hpol).symm
  rcases hs1 with ⟨l1, rfl | rfl, hl1⟩ <;> rcases hs2 with ⟨l2, rfl | rfl, hl2⟩
  · exfalso; rw [ha1, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl1
    cases hval : α (litVar (2 * gv_a)) <;> cases hsgn : litSign (2 * gv_a) <;> simp_all
  · rw [ha1, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl1
    rw [hc1, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl2
    simp only [evalLitVal]
    cases hva : α (litVar (2 * gv_a)) <;> cases hsa : litSign (2 * gv_a) <;>
      cases hvc : α (litVar (2 * gv_c + pol)) <;> cases hsc : litSign (2 * gv_c + pol) <;> simp_all
  · simp only [evalLitVal]
    cases hva : α (litVar (2 * gv_a)) <;> cases hsa : litSign (2 * gv_a) <;>
      cases hvc : α (litVar (2 * gv_c + pol)) <;> cases hsc : litSign (2 * gv_c + pol) <;> simp_all
  · exfalso; rw [hc1, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl2
    cases hval : α (litVar (2 * gv_c + pol)) <;> cases hsgn : litSign (2 * gv_c + pol) <;> simp_all

/-! ## 6. Shared C0 AST Builder Shorthands -/

public abbrev swL {rs : List Ty} {ts out : List Ty} (op : OpCode ts out) (args : Tup (Arg Val) ts)
    (k : Tup Val out → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := ts, code := op, args := args } k
public abbrev swA64 {rs : List Ty} (a b : Arg Val i64) := swL (rs := rs) (OpCode.add i64) (a, b, ())
public abbrev swS64 {rs : List Ty} (a b : Arg Val i64) := swL (rs := rs) (OpCode.sub i64) (a, b, ())
public abbrev swM64 {rs : List Ty} (a b : Arg Val i64) := swL (rs := rs) (OpCode.mul i64) (a, b, ())
public abbrev swN64 {rs : List Ty} (a b : Arg Val i64) := swL (rs := rs) (OpCode.and i64) (a, b, ())
public abbrev swO64 {rs : List Ty} (a b : Arg Val i64) := swL (rs := rs) (OpCode.or i64) (a, b, ())
public abbrev swShl64 {rs : List Ty} (a b : Arg Val i64) :=
  swL (rs := rs) (OpCode.shl i64) (a, b, ())
public abbrev swA32 {rs : List Ty} (a b : Arg Val i32) := swL (rs := rs) (OpCode.add i32) (a, b, ())
public abbrev swS32 {rs : List Ty} (a b : Arg Val i32) := swL (rs := rs) (OpCode.sub i32) (a, b, ())
public abbrev swM32 {rs : List Ty} (a b : Arg Val i32) := swL (rs := rs) (OpCode.mul i32) (a, b, ())
public abbrev swO32 {rs : List Ty} (a b : Arg Val i32) := swL (rs := rs) (OpCode.or i32) (a, b, ())
public abbrev swN32 {rs : List Ty} (a b : Arg Val i32) := swL (rs := rs) (OpCode.and i32) (a, b, ())
public abbrev swX32 {rs : List Ty} (a b : Arg Val i32) := swL (rs := rs) (OpCode.xor i32) (a, b, ())
public abbrev swShl32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.shl i32) (a, b, ())
public abbrev swZ32 {rs : List Ty} (a : Arg Val i32) := swL (rs := rs) (OpCode.zext 32 64) (a, ())
public abbrev swTr8 {rs : List Ty} (a : Arg Val i32) := swL (rs := rs) (OpCode.trunc 32 8) (a, ())
public abbrev swSx8 {rs : List Ty} (a : Arg Val i8) := swL (rs := rs) (OpCode.sext 8 32) (a, ())
public abbrev swC32 {rs : List Ty} (c : CmpOp) (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())
public abbrev swC64 {rs : List Ty} (c : CmpOp) (a b : Arg Val i64) :=
  swL (rs := rs) (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())
public abbrev swNot32 {rs : List Ty} (a : Arg Val i32) := swL (rs := rs) (OpCode.not i32) (a, ())
public abbrev swSext32 {rs : List Ty} (a : Arg Val i32) :=
  swL (rs := rs) (OpCode.sext 32 64) (a, ())
public abbrev swZx8 {rs : List Ty} (a : Arg Val i8) := swL (rs := rs) (OpCode.zext 8 32) (a, ())
public abbrev swOff4 {rs : List Ty} (b : Arg Val i64) (i : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  swZ32 i fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p => swA64 b (Arg.var p.1) k
public abbrev swLoad32 {rs : List Ty} (b : Arg Val i64) (i : Arg Val i32)
    (k : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  swOff4 b i fun p => Expr.load i32 (Arg.var p.1) k

/-! ## 7. Shared Scratchpad Assumption-Setup Helpers -/

public theorem kittenInv_set_assump_only {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {j : Nat} {aj : BitVec 32} (hj : j < (kittenSubOf L ks.max_v.toNat).effV)
    (haj : aj.toNat < 2 * ks.nv.toNat) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with assump := ks.assump.set j aj } := by
  have hj_len : j < ks.assump.length := by rw [hinv.shapes.assump_len]; exact hj
  refine ⟨hinv.heff,
    { hinv.shapes with assump_len := by simp [List.length_set, hinv.shapes.assump_len] },
    { hinv.clauses with
      assump_ok := fun i hi => by
        by_cases hij : i = j
        · subst hij; rw [List.getElem?_set_self hj_len, Option.getD_some]; exact haj
        · rw [List.getElem?_set_ne (Ne.symm hij)]; exact hinv.clauses.assump_ok i hi },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩

private theorem list_set_comm {α : Type _} (xs : List α) {i j : Nat} (hne : i ≠ j) (u v : α) :
    (xs.set i u).set j v = (xs.set j v).set i u := by
  apply List.ext_getElem?; intro k; simp only [List.getElem?_set, List.length_set]
  split <;> simp_all <;> exact absurd ‹_› hne

public theorem sweep_prep_solve1 {P : (Nat → Bool) → Prop} {h : FullHdr} {gu scr : List (BitVec 32)}
    {nv a0 : BitVec 32} (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_lt : h.scratch_cap.toNat < dimacsBound) (hlen : scr.length = h.scratch_cap.toNat)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hnv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv =
      BitVec.ofNat 32 nv.toNat) (hhwm : SweepHwmOk h gu scr) (ha0 : a0.toNat < 2 * nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L scr).max_v.toNat
    let scr1 := scr.set (L.k6Base + 15) 1#32; let scr2 := scr1.set (L.k6Base + E.oAssump) a0
    scr2.length = h.scratch_cap.toNat ∧ KittenInv L P (kittenStateOfScratch L scr2) ∧
    (kittenStateOfScratch L scr2).nv = nv ∧
    kittenAssumpLits (kittenStateOfScratch L scr2) = [a0.toNat] ∧ SweepHwmOk h gu scr2 := by
  intro L E scr1 scr2
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen0 : scr.length = L.scrLen := hlen.trans hL_scr.symm
  let ks := kittenStateOfScratch L scr
  have ha0' : a0.toNat < 2 * ks.nv.toNat := by
    dsimp only [ks]; rw [hnv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt]; exact ha0
  have h0_lt : 0 < E.effV :=
    Nat.lt_of_lt_of_le (by decide) (kittenSubOf_valid hL ks.max_v.toNat).2.1
  have hne : L.k6Base + 15 ≠ L.k6Base + E.oAssump := by unfold KittenSub.oAssump; omega
  let scr_a := scr.set (L.k6Base + E.oAssump) a0
  obtain ⟨hlena, _, hksa⟩ := kittenStateOfScratch_set_assump hL hlen0 hinv h0_lt a0
  have hksa_eq : kittenStateOfScratch L scr_a = { ks with assump := ks.assump.set 0 a0 } := by
    simpa [scr_a] using hksa
  have hinv_a : KittenInv L P (kittenStateOfScratch L scr_a) :=
    hksa_eq ▸ kittenInv_set_assump_only h0_lt ha0' hinv
  have hscr2_eq : scr2 = scr_a.set (L.k6Base + 15) 1#32 := list_set_comm scr hne 1#32 a0
  obtain ⟨hlen2, _, hks2⟩ :=
    kittenStateOfScratch_set_nassump hL (by simpa [scr_a] using hlena) hinv_a 1#32
  have hks2' : kittenStateOfScratch L scr2 =
      { ks with nassump := 1#32, assump := ks.assump.set 0 a0 } := by rw [hscr2_eq, hks2, hksa_eq]
  obtain ⟨hinv2, _, htail2, hass2, _⟩ := kittenInv_set_assump1 ha0' hinv
  exact ⟨by rw [hscr2_eq]; exact hlen2.trans hL_scr, hks2' ▸ hinv2,
    by rw [hks2']; dsimp only [ks]; rw [hnv]; simp, hks2' ▸ hass2,
    sweepHwmOk_of_tailEq hhwm rfl (hks2' ▸ htail2) (by rw [hks2'])⟩

private theorem kittenInv_set_assump2_only {L : KittenLayout} {P : (Nat → Bool) → Prop}
    (ks : KittenState) {a0 a1 : BitVec 32} (h0 : 0 < (kittenSubOf L ks.max_v.toNat).effV)
    (h1 : 1 < (kittenSubOf L ks.max_v.toNat).effV) (ha0 : a0.toNat < 2 * ks.nv.toNat)
    (ha1 : a1.toNat < 2 * ks.nv.toNat) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with assump := (ks.assump.set 0 a0).set 1 a1 } :=
  kittenInv_set_assump_only (ks := { ks with assump := ks.assump.set 0 a0 }) (j := 1) h1 ha1
    (kittenInv_set_assump_only h0 ha0 hinv)

public theorem sweep_prep_solve2 {P : (Nat → Bool) → Prop} {h : FullHdr} {gu scr : List (BitVec 32)}
    {nv a0 a1 : BitVec 32} (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_lt : h.scratch_cap.toNat < dimacsBound) (hlen : scr.length = h.scratch_cap.toNat)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hnv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv =
      BitVec.ofNat 32 nv.toNat) (hhwm : SweepHwmOk h gu scr)
    (ha0 : a0.toNat < 2 * nv.toNat) (ha1 : a1.toNat < 2 * nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L scr).max_v.toNat
    let scr1 := scr.set (L.k6Base + 15) 2#32; let scr2 := scr1.set (L.k6Base + E.oAssump) a0
    let scr3 := scr2.set (L.k6Base + (E.oAssump + 1)) a1
    scr3.length = h.scratch_cap.toNat ∧ KittenInv L P (kittenStateOfScratch L scr3) ∧
    (kittenStateOfScratch L scr3).nv = nv ∧
    kittenAssumpLits (kittenStateOfScratch L scr3) = [a0.toNat, a1.toNat] ∧
    SweepHwmOk h gu scr3 := by
  intro L E scr1 scr2 scr3
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen0 : scr.length = L.scrLen := hlen.trans hL_scr.symm
  let ks := kittenStateOfScratch L scr
  have ha0' : a0.toNat < 2 * ks.nv.toNat := by
    dsimp only [ks]; rw [hnv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt]; exact ha0
  have ha1' : a1.toNat < 2 * ks.nv.toNat := by
    dsimp only [ks]; rw [hnv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt]; exact ha1
  have hE_min : 256 ≤ E.effV := (kittenSubOf_valid hL ks.max_v.toNat).2.1
  have h0_lt : 0 < E.effV := by omega
  have h1_lt : 1 < E.effV := by omega
  have hne0 : L.k6Base + 15 ≠ L.k6Base + E.oAssump := by unfold KittenSub.oAssump; omega
  have hne1 : L.k6Base + 15 ≠ L.k6Base + (E.oAssump + 1) := by unfold KittenSub.oAssump; omega
  let scr_a := scr.set (L.k6Base + E.oAssump) a0
  obtain ⟨hlena, _, hksa⟩ := kittenStateOfScratch_set_assump hL hlen0 hinv h0_lt a0
  have hksa_eq : kittenStateOfScratch L scr_a = { ks with assump := ks.assump.set 0 a0 } := by
    simpa [scr_a] using hksa
  have hinv_a : KittenInv L P (kittenStateOfScratch L scr_a) :=
    hksa_eq ▸ kittenInv_set_assump_only h0_lt ha0' hinv
  let scr_ab := scr_a.set (L.k6Base + (E.oAssump + 1)) a1
  have h1_lt_a : 1 < (kittenSubOf L (kittenStateOfScratch L scr_a).max_v.toNat).effV := by
    rw [show (kittenStateOfScratch L scr_a).max_v = ks.max_v by rw [hksa_eq]]; exact h1_lt
  obtain ⟨hlenab, _, hksab⟩ :=
    kittenStateOfScratch_set_assump hL (by rw [List.length_set]; exact hlen0) hinv_a h1_lt_a a1
  have hksab' : kittenStateOfScratch L scr_ab =
      { ks with assump := (ks.assump.set 0 a0).set 1 a1 } := by
    have h1 := hksab; rw [hksa_eq] at h1; simpa [scr_ab] using h1
  have hinv_ab : KittenInv L P (kittenStateOfScratch L scr_ab) :=
    hksab' ▸ kittenInv_set_assump2_only ks h0_lt h1_lt ha0' ha1' hinv
  have hscr3_eq : scr3 = scr_ab.set (L.k6Base + 15) 2#32 := by
    dsimp only [scr3, scr2, scr1, scr_ab, scr_a]
    rw [list_set_comm scr hne0 2#32 a0, list_set_comm _ hne1 2#32 a1]
  have hlenab' : scr_ab.length = L.scrLen := by simp [scr_ab, scr_a, hlen0]
  obtain ⟨hlen3, _, hks3⟩ := kittenStateOfScratch_set_nassump hL hlenab' hinv_ab 2#32
  have hks3' : kittenStateOfScratch L scr3 =
      { ks with nassump := 2#32, assump := (ks.assump.set 0 a0).set 1 a1 } := by
    rw [hscr3_eq, hks3, hksab']
  obtain ⟨hinv3, _, htail3, hass3, _⟩ := kittenInv_set_assump2 ha0' ha1' hinv
  exact ⟨by rw [hscr3_eq]; exact hlen3.trans hL_scr, hks3' ▸ hinv3,
    by rw [hks3']; dsimp only [ks]; rw [hnv]; simp, hks3' ▸ hass3,
    sweepHwmOk_of_tailEq hhwm rfl (hks3' ▸ htail3) (by rw [hks3'])⟩

/-! ## 8. Shared Equivalence-Classes State Invariant & Partition Helpers -/

public structure ClassesStateInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h₀ : FullHdr) (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) (rbit neq : BitVec 32) : Prop where
  fr : SweepDenseFrame h₀ h'
  cv : h'.cur_vars = h₀.cur_vars
  wl : h'.wlen = h₀.wlen
  te : h'.trail_end = h₀.trail_end
  pr : h'.propagated = h₀.propagated
  fuel : h'.fuel.toNat ≤ h₀.fuel.toNat
  ext : ExtUnsatSound F0 h'.cur_vars.toNat F_cur
  inc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  bounds : SweepHdrBounds h'
  khdr : SweepKittenHdr h' hp
  lens : ArrLensOk h' sweepClassesArrs vs'
  out : ∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs₀ a
  vals_eq : vs'.values = vs₀.values
  ar_eq : vs'.arena = vs₀.arena
  wv_eq : vs'.watch_vec = vs₀.watch_vec
  ws_eq : vs'.watch_stk = vs₀.watch_stk
  ws1_eq : vs'.work_stk1 = vs₀.work_stk1
  arena : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena
  watches : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
    h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk
  vsound : SweepValsSound F_cur h'.cur_vars.toNat vs'.values
  cone : SweepConeOk F_cur h' vs' nv.toNat
  hwm : SweepHwmOk h' vs'.glue_used vs'.scratch_buf
  rbit_le : rbit.toNat ≤ 64
  neq_eq :
    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).neq = neq
  eqb_ok : SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2 neq.toNat
  mv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v

public theorem sweepClasses_carve_scr (h : FullHdr) (vs : ArrVals) : ArrSet h sweepClassesArrs vs =
    (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepClassesArrs.erase .scratch_buf) vs) := by
  simpa only [arrAtom] using ArrSet.extract (h := h) (as := sweepClassesArrs) (vs := vs)
    (a := .scratch_buf) (by decide)

public theorem sweepClasses_set_scr_mem {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (hscr_ptr : h'.scratch_buf = h.scratch_buf)
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      ArrSet h (sweepClassesArrs.erase .scratch_buf) vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs (vs.set .scratch_buf scr') ⋆ R) m := by
  have hnot : ArrayFieldTag.scratch_buf ∉ sweepClassesArrs.erase .scratch_buf := by decide
  have hrest : ArrSet h (sweepClassesArrs.erase .scratch_buf) vs =
      ArrSet h' (sweepClassesArrs.erase .scratch_buf) (vs.set .scratch_buf scr') := by
    rw [ArrSet.congr_hdr hcfg]; refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .scratch_buf := fun he => hnot (he ▸ ha)
    exact (@ArrVals.get_set_ne vs .scratch_buf a hne scr').symm
  rw [hrest] at hm; rw [sweepClasses_carve_scr h' (vs.set .scratch_buf scr'),
    show (vs.set .scratch_buf scr').scratch_buf = scr' from rfl, hscr_ptr]; framecalc

public abbrev ClassesPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h₀ : FullHdr) (hp : BitVec 64)
    (_nv : BitVec 32) (vs₀ : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    let L := kittenLayoutOfCap h'.scratch_cap.toNat
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.wlen = h₀.wlen →
    h'.trail_end = h₀.trail_end → h'.propagated = h₀.propagated → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepHdrBounds h' → ArrLensOk h' sweepClassesArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs₀ a) →
    vs'.values = vs₀.values → vs'.arena = vs₀.arena → vs'.watch_vec = vs₀.watch_vec →
    vs'.watch_stk = vs₀.watch_stk → vs'.work_stk1 = vs₀.work_stk1 →
    KittenHwmClean L (vs'.glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch L vs'.scratch_buf) → (r = 1#64 ∨ r = 20#64) →
    (r = 1#64 → h'.inconsistent = 0#64 ∧ SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2
      (kittenStateOfScratch L vs'.scratch_buf).neq.toNat) →
    (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) → (h'.inconsistent ≠ 0#64 →
      (cnfOfClauses F_cur).Unsat) → (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
    Q (r, ()) m'

public theorem classes_ret_from_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (Q : BitVec 64 × PUnit → Mem 64 → Prop) (hQ : ClassesPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) (r : BitVec 64)
    (hr_disj : r = 1#64 ∨ r = 20#64) (hr1 : r = 1#64 → h.inconsistent = 0#64)
    (hr20 : r = 20#64 → h.inconsistent ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m) : Q (r, ()) m :=
  hQ r h vs m hu.fr hu.cv hu.wl hu.te hu.pr hu.fuel hu.bounds hu.lens hu.out hu.vals_eq
    hu.ar_eq hu.wv_eq hu.ws_eq hu.ws1_eq hu.hwm.1 hr_disj
    (fun h1 => ⟨hr1 h1, by rw [hu.neq_eq]; exact hu.eqb_ok⟩)
    (fun h20 => ⟨hu.ext.2 (hu.inc (hr20 h20)), hr20 h20⟩) hu.inc hm

public theorem classes_lens_core {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h sweepClassesArrs vs) :
    vs.scratch_buf.length = h.scratch_cap.toNat ∧ vs.work_stk1.length = 2 * h.max_vars.toNat ∧
    vs.work_stk2.length = 2 * h.max_vars.toNat ∧ vs.flags.length = h.max_vars.toNat ∧
    vs.values.length = 2 * h.max_vars.toNat ∧ vs.shrink_stk.length = h.max_vars.toNat ∧
    vs.min_clr.length = h.max_vars.toNat ∧ vs.sim_sig.length = h.max_vars.toNat :=
  ⟨hl .scratch_buf (by decide), hl .work_stk1 (by decide), hl .work_stk2 (by decide),
   hl .flags (by decide), hl .values (by decide), hl .shrink_stk (by decide),
   hl .min_clr (by decide), hl .sim_sig (by decide)⟩

public theorem classes_k6_base_toNat (L : KittenLayout) (hL : L.Valid) (hmax : L.maxV ≤ 8192) :
    (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat = L.k6Base ∧
    (1280#32 + L.mv32 <<< 1 : BitVec 32).toNat = L.k6Base := by
  have hmv := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have hsh : (L.mv32 <<< 1 : BitVec 32).toNat = 2 * L.maxV := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, hmv, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h32 : (1280#32 + L.mv32 <<< 1 : BitVec 32).toNat = L.k6Base := by
    unfold KittenLayout.k6Base
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsh, Nat.mod_eq_of_lt (by omega)]
  have hlt : L.k6Base < 2 ^ 64 := by unfold KittenLayout.k6Base; omega
  exact ⟨by rw [BitVec.toNat_setWidth, h32, Nat.mod_eq_of_lt hlt], h32⟩

public theorem classes_pm_base_toNat (L : KittenLayout) (hL : L.Valid) (hmax : L.maxV ≤ 8192) :
    (BitVec.setWidth 64 (1280#32 + L.mv32)).toNat = L.phtMerged ∧
    (1280#32 + L.mv32 : BitVec 32).toNat = L.phtMerged := by
  have hmv := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have h32 : (1280#32 + L.mv32 : BitVec 32).toNat = L.phtMerged := by
    unfold KittenLayout.phtMerged
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hmv, Nat.mod_eq_of_lt (by omega)]
  have hlt : L.phtMerged < 2 ^ 64 := by unfold KittenLayout.phtMerged; omega
  exact ⟨by rw [BitVec.toNat_setWidth, h32, Nat.mod_eq_of_lt hlt], h32⟩

public theorem classes_k6_scr_le (h : FullHdr) (len nv : Nat)
    (hge : kittenMinScr ≤ h.scratch_cap.toNat) (_hlt : h.scratch_cap.toNat < dimacsBound)
    (hlen : len = h.scratch_cap.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    1280 + 2 * L.maxV + 32 ≤ len ∧ (nv ≤ L.maxV → L.phtMerged + nv ≤ L.k6Base) := by
  intro L; have hs : L.scrLen = h.scratch_cap.toNat := sweep_layout_scrLen hge
  dsimp only [KittenLayout.scrLen, KittenLayout.k6Fixed, KittenLayout.phtMerged,
    KittenLayout.k6Base] at hs ⊢; exact ⟨by omega, fun _ => by omega⟩

public theorem classes_nv_le_kmv {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv : BitVec 32} (hc : SweepConeOk F_cur h vs nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat; let ks := kittenStateOfScratch L vs.scratch_buf
    nv.toNat ≤ ks.max_v.toNat ∧ ks.max_v.toNat ≤ 8192 := by
  intro L ks; have h1 := hc.inv.clauses.nv_le
  rw [Proofs.Kitten.kittenSubOf_effV hc.inv.heff, hc.nv_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := hc.nv_le_maxV; have := (sweep_maxV_bounds hc.scr_ge).2.1
                         omega)] at h1
  exact ⟨h1, Nat.le_trans hc.inv.heff.2.1 (sweep_maxV_bounds hc.scr_ge).2.1⟩

public theorem classesInv_scr_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h h' : FullHdr}
    {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals} {scr' : List (BitVec 32)}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) (hcfg : h.CfgEq h')
    (hfr' : SweepDenseFrame h h') (hcv' : h'.cur_vars = h.cur_vars) (hwl' : h'.wlen = h.wlen)
    (hte' : h'.trail_end = h.trail_end) (hpr' : h'.propagated = h.propagated)
    (hfuel' : h'.fuel.toNat ≤ h.fuel.toNat) (hb' : SweepHdrBounds h') (hk' : SweepKittenHdr h' hp)
    (hinc' : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hlen' : scr'.length = h'.scratch_cap.toNat)
    (hinv' : KittenInv (kittenLayoutOfCap h'.scratch_cap.toNat) (ConeModelSet F_cur vs.work_stk1
      nv.toNat) (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv =
      BitVec.ofNat 32 nv.toNat)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hneq' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').neq = neq)
    (hhwm' : SweepHwmOk h' vs.glue_used scr') :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h' (vs.set .scratch_buf scr') rbit neq :=
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hal : h'.arena_len = h.arena_len := hfr'.arena_len
  have hdm : h'.dense_mode = h.dense_mode := hfr'.dense_mode
  ⟨hu.fr.trans hfr', hcv'.trans hu.cv, hwl'.trans hu.wl, hte'.trans hu.te, hpr'.trans hu.pr,
   Nat.le_trans hfuel' hu.fuel, hcv' ▸ hu.ext, hinc', hb', hk',
   arrLensOk_set (arrLensOk_congr_hdr hcfg hu.lens) .scratch_buf scr' hlen',
   fun a ha => by
     have hne : a ≠ .scratch_buf := fun he => ha (by subst he; decide)
     rw [@ArrVals.get_set_ne vs .scratch_buf a hne scr']; exact hu.out a ha,
   hu.vals_eq, hu.ar_eq, hu.wv_eq, hu.ws_eq, hu.ws1_eq, hcv' ▸ hal ▸ hu.arena,
   hcv' ▸ hal ▸ hwl' ▸ hdm ▸ hu.watches, hcv' ▸ hu.vsound,
   sweepConeOk_congr hu.cone hsc hcv' rfl (hsc ▸ hinv') (hsc ▸ hnv'), hhwm', hu.rbit_le, hneq',
   hcv' ▸ hu.eqb_ok, hmv'.trans hu.mv_eq⟩

public theorem classesInv_set_scr_prefix {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals} {idx : Nat} {v : BitVec 32}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hidx : idx < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base) :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf (vs.scratch_buf.set idx v)) rbit
      neq := by
  have hlen : (vs.scratch_buf.set idx v).length = h.scratch_cap.toNat := by
    have hl := hu.lens .scratch_buf (by decide)
    change vs.scratch_buf.length = h.scratch_cap.toNat at hl; rw [List.length_set, hl]
  have hks := kittenStateOfScratch_set_prefix (L := kittenLayoutOfCap h.scratch_cap.toNat)
    (scr := vs.scratch_buf) (v := v) hidx
  exact classesInv_scr_upd hu rfl (SweepDenseFrame.refl hu.fr.cur_level_zero) rfl rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.inc hlen (hks ▸ hu.cone.inv) (hks ▸ hu.cone.nv_eq)
    (by rw [hks]) (by rw [hks]; exact hu.neq_eq) (sweepHwmOk_congr_scr hu.hwm rfl hks)

public theorem classesInv_set_neq {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit neq neq' : BitVec 32} {vs₀ vs : ArrVals} {ws2' : List (BitVec 32)}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hws2_len : ws2'.length = 2 * h.max_vars.toNat)
    (heqb' : SweepEqBufOk F_cur h.cur_vars.toNat ws2' neq'.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let scr' := vs.scratch_buf.set (L.k6Base + 24) neq'
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h ((vs.set .work_stk2 ws2').set .scratch_buf scr') rbit
      neq' := by
  intro L scr'
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen0 : vs.scratch_buf.length = L.scrLen :=
    (hu.lens .scratch_buf (by decide)).trans hL_scr.symm
  obtain ⟨hlen', _, hks'⟩ := kittenStateOfScratch_set_neq hL hlen0 hu.cone.inv neq'
  have htail : kittenTailEq L (kittenStateOfScratch L vs.scratch_buf)
      (kittenStateOfScratch L scr') := by
    rw [hks']; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hinv' : KittenInv L (ConeModelSet F_cur vs.work_stk1 nv.toNat)
      (kittenStateOfScratch L scr') := by rw [hks']; exact kittenInv_set_neq neq' hu.cone.inv
  have hnv' : (kittenStateOfScratch L scr').nv = BitVec.ofNat 32 nv.toNat := by
    rw [hks']; exact hu.cone.nv_eq
  exact ⟨hu.fr, hu.cv, hu.wl, hu.te, hu.pr, hu.fuel, hu.ext, hu.inc, hu.bounds, hu.khdr,
    arrLensOk_set (arrLensOk_set hu.lens .work_stk2 ws2' hws2_len) .scratch_buf scr'
      (hlen'.trans hL_scr),
    fun a ha => by
      have h1 : a ≠ .scratch_buf := fun he => ha (by subst he; decide)
      have h2 : a ≠ .work_stk2 := fun he => ha (by subst he; decide)
      rw [@ArrVals.get_set_ne _ .scratch_buf a h1 scr', @ArrVals.get_set_ne _ .work_stk2 a h2 ws2']
      exact hu.out a ha,
    hu.vals_eq, hu.ar_eq, hu.wv_eq, hu.ws_eq, hu.ws1_eq, hu.arena, hu.watches, hu.vsound,
    sweepConeOk_congr hu.cone rfl rfl rfl hinv' hnv',
    sweepHwmOk_of_tailEq hu.hwm rfl htail (hnv'.trans hu.cone.nv_eq.symm), hu.rbit_le,
    (by change (kittenStateOfScratch L scr').neq = neq'; rw [hks']), heqb',
    (congrArg KittenState.max_v hks').trans hu.mv_eq⟩

public theorem classesInv_upd_meta {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit rbit' neq : BitVec 32} {vs₀ vs vs_sub : ArrVals}
    {sub : List ArrayFieldTag} (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (_hsub : sub ⊆ sweepClassesArrs) (hsub_len : ArrLensOk h sub vs_sub)
    (heq_sub : ∀ a, a ∈ sub → a ∈ ([ArrayFieldTag.flags, .min_clr, .shrink_stk, .wsort,
      .work_stk2, .sim_sig, .scratch_buf] : List ArrayFieldTag) ∨ vs_sub a = vs a)
    (hscr_eq : kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      (if .scratch_buf ∈ sub then vs_sub.scratch_buf else vs.scratch_buf) =
      kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
    (heqb' : SweepEqBufOk F_cur h.cur_vars.toNat
      (if .work_stk2 ∈ sub then vs_sub.work_stk2 else vs.work_stk2) neq.toNat)
    (hr : rbit'.toNat ≤ 64) :
    let vs' := ArrVals.ofFn fun a => if a ∈ sub then vs_sub a else vs a
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs' rbit' neq := by
  intro vs'
  have hro : ∀ a, a ∉ ([ArrayFieldTag.flags, .min_clr, .shrink_stk, .wsort,
      .work_stk2, .sim_sig, .scratch_buf] : List ArrayFieldTag) → vs' a = vs a := fun a hnot => by
    dsimp only [vs']; rw [ArrVals.get_ofFn]
    by_cases hm : a ∈ sub
    · simp only [hm, ↓reduceIte]
      rcases heq_sub a hm with hmem | he
      · exact absurd hmem hnot
      · exact he
    · simp only [hm, ↓reduceIte]
  have hscr_v : vs'.scratch_buf =
      if .scratch_buf ∈ sub then vs_sub.scratch_buf else vs.scratch_buf :=
    by change vs'.get .scratch_buf = _; dsimp only [vs']; rw [ArrVals.get_ofFn]; rfl
  have hws2_v : vs'.work_stk2 = if .work_stk2 ∈ sub then vs_sub.work_stk2 else vs.work_stk2 :=
    by change vs'.get .work_stk2 = _; dsimp only [vs']; rw [ArrVals.get_ofFn]; rfl
  have hks_v : kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf =
      kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf := by
    rw [hscr_v]; exact hscr_eq
  have hval : vs'.values = vs.values := hro .values (by decide)
  have har : vs'.arena = vs.arena := hro .arena (by decide)
  have hwv : vs'.watch_vec = vs.watch_vec := hro .watch_vec (by decide)
  have hws : vs'.watch_stk = vs.watch_stk := hro .watch_stk (by decide)
  have hws1 : vs'.work_stk1 = vs.work_stk1 := hro .work_stk1 (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hro .glue_used (by decide)
  exact ⟨hu.fr, hu.cv, hu.wl, hu.te, hu.pr, hu.fuel, hu.ext, hu.inc, hu.bounds, hu.khdr,
    arrLensOk_merge rfl hu.lens
      (fun a ha => by dsimp only [vs']; rw [ArrVals.get_ofFn]; by_cases hm : a ∈ sub
                      · simp only [hm, ↓reduceIte]; exact hsub_len a hm
                      · exact absurd ha hm)
      (fun a ha => by dsimp only [vs']; rw [ArrVals.get_ofFn]; by_cases hm : a ∈ sub
                      · exact absurd hm ha
                      · simp only [hm, ↓reduceIte]),
    fun a ha => by
      rw [hro a (fun hmem => ha (by rcases (by simpa using hmem : a = .flags ∨ a = .min_clr ∨
        a = .shrink_stk ∨ a = .wsort ∨ a = .work_stk2 ∨ a = .sim_sig ∨ a = .scratch_buf) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
      exact hu.out a ha,
    hval.trans hu.vals_eq, har.trans hu.ar_eq, hwv.trans hu.wv_eq, hws.trans hu.ws_eq,
    hws1.trans hu.ws1_eq, har ▸ hu.arena, har ▸ hwv ▸ hws ▸ hu.watches, hval ▸ hu.vsound,
    sweepConeOk_congr hu.cone rfl rfl hws1 (hks_v ▸ hu.cone.inv) (hks_v ▸ hu.cone.nv_eq),
    hgu ▸ sweepHwmOk_congr_scr hu.hwm rfl hks_v, hr, hks_v ▸ hu.neq_eq, hws2_v ▸ heqb',
    hks_v ▸ hu.mv_eq⟩

public theorem classesInv_sweepCnt_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq) :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ (h.set_sweep_cnt (h.sweep_cnt + 1#64)) vs rbit neq :=
  ⟨hu.fr.trans (sweepDenseFrame_set_sweep_cnt hu.fr.cur_level_zero _), hu.cv, hu.wl, hu.te, hu.pr,
   hu.fuel, hu.ext, hu.inc, sweepHdrBounds_set_sweep_cnt hu.bounds _,
   sweepKittenHdr_set_sweep_cnt hu.khdr _, arrLensOk_congr_hdr rfl hu.lens, hu.out, hu.vals_eq,
   hu.ar_eq, hu.wv_eq, hu.ws_eq, hu.ws1_eq, hu.arena, hu.watches, hu.vsound,
   sweepConeOk_congr hu.cone rfl rfl rfl hu.cone.inv hu.cone.nv_eq, hu.hwm, hu.rbit_le, hu.neq_eq,
   hu.eqb_ok, hu.mv_eq⟩

public theorem classesInv_set_incons_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hinc : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).incons ≠ 0#32) :
    F0.Unsat ∧ ClassesStateInv F0 F_cur h₀ hp nv vs₀ (h.set_inconsistent 1#64) vs rbit neq := by
  have hcur := coneModelSet_unsat_of_empty (hu.cone.inv.clauses.incons_ok hinc)
  exact ⟨hu.ext.2 hcur,
    ⟨hu.fr.trans (sweepDenseFrame_set_inconsistent hu.fr.cur_level_zero _), hu.cv, hu.wl, hu.te,
     hu.pr, hu.fuel, hu.ext, fun _ => hcur, sweepHdrBounds_set_inconsistent hu.bounds _,
     sweepKittenHdr_set_inconsistent hu.khdr _, arrLensOk_congr_hdr rfl hu.lens, hu.out, hu.vals_eq,
     hu.ar_eq, hu.wv_eq, hu.ws_eq, hu.ws1_eq, hu.arena, hu.watches, hu.vsound,
     sweepConeOk_congr hu.cone rfl rfl rfl hu.cone.inv hu.cone.nv_eq, hu.hwm, hu.rbit_le,
     hu.neq_eq, hu.eqb_ok, hu.mv_eq⟩⟩

public theorem sweepPartitionOk_pop {nv ncls : Nat} {scr heads : List (BitVec 32)}
    (hp : SweepPartitionOk nv ncls scr heads) : SweepPartitionOk nv (ncls - 1) scr heads :=
  ⟨Nat.le_trans (Nat.sub_le _ 1) hp.1, hp.2.1, fun ci hci => hp.2.2 ci (by omega)⟩

public theorem sweepPartitionOk_unlink {nv ncls a c : Nat} {scr heads : List (BitVec 32)}
    (hp : SweepPartitionOk nv ncls scr heads) (hnv : nv < 2 ^ 32 - 1) (ha : a < nv) (hc : c < nv)
    (hc_eq : scr[swpPhtNext + a]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 c)
    (ha_bd : swpPhtNext + a < scr.length) :
    SweepPartitionOk nv ncls (scr.set (swpPhtNext + a) (scr[swpPhtNext + c]?.getD 0xFFFFFFFF#32))
      heads := by
  have hca : c < a := by
    have h1 := hp.2.1 a ha; rw [hc_eq] at h1
    rcases h1 with heq | hlt
    · have h2 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
  refine ⟨hp.1, fun i hi => ?_, hp.2.2⟩
  by_cases hia : i = a
  · subst hia; rw [List.getElem?_set_self ha_bd, Option.getD_some]
    rcases hp.2.1 c hc with heq | hlt
    · exact Or.inl heq
    · exact Or.inr (Nat.lt_trans hlt hca)
  · rw [List.getElem?_set_ne (by omega)]; exact hp.2.1 i hi

public theorem sweepPartitionOk_set_merged {nv ncls idx : Nat} {scr heads : List (BitVec 32)}
    (hp : SweepPartitionOk nv ncls scr heads) (hge : swpPhtNext + nv ≤ idx) (v : BitVec 32) :
    SweepPartitionOk nv ncls (scr.set idx v) heads :=
  ⟨hp.1, fun i hi => by rw [List.getElem?_set_ne (by omega)]; exact hp.2.1 i hi, hp.2.2⟩

public theorem sweepPartitionOk_of_prefix {nv ncls kb : Nat} {scr scr' heads : List (BitVec 32)}
    (hp : SweepPartitionOk nv ncls scr heads) (hle : swpPhtNext + nv ≤ kb)
    (hpre : ∀ i < kb, scr'[i]? = scr[i]?) : SweepPartitionOk nv ncls scr' heads :=
  ⟨hp.1, fun i hi => by rw [hpre (swpPhtNext + i) (by omega)]; exact hp.2.1 i hi, hp.2.2⟩

public theorem classes_kvals_ptr_eq {h : FullHdr} {scr : List (BitVec 32)}
    (hge : kittenMinScr ≤ h.scratch_cap.toNat) (hlt : h.scratch_cap.toNat < dimacsBound)
    (hkmv_lt :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v.toNat ≤ 8192)
    (heff : (kittenSubOf (kittenLayoutOfCap h.scratch_cap.toNat) (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v.toNat).effV =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat; let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64 +
      BitVec.setWidth 64 (32#32 + 10#32 * ks.max_v) * 4#64 =
      L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) := by
  intro L ks E
  have hL := sweep_layout_valid hge hlt; have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hge).2.1
  have hkmv_le : ks.max_v.toNat ≤ 8192 := hkmv_lt; have heff' : E.effV = ks.max_v.toNat := heff
  have ⟨hk64, _⟩ := classes_k6_base_toNat L hL hmv_le
  have hmul : (10#32 * ks.max_v : BitVec 32).toNat = 10 * ks.max_v.toNat := by
    rw [BitVec.toNat_mul, show (10#32 : BitVec 32).toNat = 10 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hadd : (32#32 + 10#32 * ks.max_v : BitVec 32).toNat = E.oVals := by
    unfold KittenSub.oVals
    rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl, hmul, heff',
      Nat.mod_eq_of_lt (by omega)]
  have hov : E.oVals < 2 ^ 60 := by unfold KittenSub.oVals; omega
  have hsw : BitVec.setWidth 64 (32#32 + 10#32 * ks.max_v) * 4#64 = BitVec.ofNat 64 (4 * E.oVals) :=
    BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hadd]; omega)
  have hkptr : h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64 =
      L.kPtr h.scratch_buf := by
    unfold KittenLayout.kPtr; have hkb : L.k6Base < 2 ^ 60 := by unfold KittenLayout.k6Base; omega
    have hmul_eq : BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64 =
        BitVec.ofNat 64 (4 * L.k6Base) := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hk64]; omega)
    rw [hmul_eq]
  rw [hkptr, hsw]

public theorem classes_k6_inc_of_ne {h : FullHdr} {scr : List (BitVec 32)} {P : (Nat → Bool) → Prop}
    (hge : kittenMinScr ≤ h.scratch_cap.toNat) (hlt : h.scratch_cap.toNat < dimacsBound)
    (hlen : scr.length = h.scratch_cap.toNat) (hinv : KittenInv (kittenLayoutOfCap
      h.scratch_cap.toNat) P (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hne : scr[(1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1).toNat + 6]? ≠
      some 0#32) :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).incons ≠ 0#32 := by
  have hL := sweep_layout_valid hge hlt; have hkrd := sweep_scr_k6_read hL (hlen.trans
    (sweep_layout_scrLen hge).symm) hinv
  have hk32 := (classes_k6_base_toNat (kittenLayoutOfCap h.scratch_cap.toNat) hL
    (sweep_maxV_bounds hge).2.1).2
  rw [← hkrd.2.1, List.getElem?_eq_getElem (hkrd.1 6 (by decide)), Option.getD_some]
  intro h0; exact hne (by rw [hk32, List.getElem?_eq_getElem (hkrd.1 6 (by decide)), h0])

public theorem bv32_shl1_0 {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x <<< 1 : BitVec 32).toNat = 2 * x.toNat := by
  change (x <<< 1#32 : BitVec 32).toNat = 2 * x.toNat
  have h := bv32_shl1_or_bit x 0#32 hx (by decide)
  rwa [BitVec.or_zero, show (0#32 : BitVec 32).toNat = 0 from rfl] at h

public theorem classesInv_scr_meta {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals} {scr' : List (BitVec 32)}
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hlen : scr'.length = h.scratch_cap.toNat) (hinv : KittenInv (kittenLayoutOfCap
      h.scratch_cap.toNat) (ConeModelSet F_cur vs.work_stk1 nv.toNat) (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr')) (hnv : (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv = (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (htail : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat) (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr')) (hneq : (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq = (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).neq) :
    ClassesStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') rbit neq :=
  classesInv_scr_upd hu rfl (SweepDenseFrame.refl hu.fr.cur_level_zero) rfl rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.inc hlen hinv (hnv.trans hu.cone.nv_eq) htail.2.1
    (hneq.trans hu.neq_eq) (sweepHwmOk_of_tailEq hu.hwm rfl htail hnv)

public theorem sweepClasses_carve4 (h : FullHdr) (vs : ArrVals) : ArrSet h sweepClassesArrs vs =
    (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i32) h.shrink_stk vs.shrink_stk ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.flags vs.flags ⋆ ArrSet h
        [.values, .min_clr, .watch_vec, .arena, .watch_stk, .wsort, .work_stk2, .sim_sig] vs) := by
  rw [ArrSet.extract (a := .scratch_buf) (by decide), ArrSet.extract (a := .shrink_stk) (by decide),
    ArrSet.extract (a := .work_stk1) (by decide), ArrSet.extract (a := .flags) (by decide)]
  dsimp only [arrAtom]; rw [show ((((sweepClassesArrs.erase .scratch_buf).erase .shrink_stk).erase
    .work_stk1).erase .flags) = [.values, .min_clr, .watch_vec, .arena, .watch_stk, .wsort,
      .work_stk2, .sim_sig] from rfl]
  funext m'; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

public theorem classes_k6_inc_exit {Q : Post [i64]} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv rbit neq : BitVec 32} {vs₀ vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hQ : ClassesPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : ClassesStateInv F0 F_cur h₀ hp nv vs₀ h vs rbit neq)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat) (hk6_bd : (1280#32 +
      (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1).toNat + 6 < vs.scratch_buf.length)
    (hne : vs.scratch_buf[(1280#32 +
      (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1).toNat + 6] ≠ 0#32) (hm : (Eq
      ((h.set_inconsistent 1#64).At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (sweepClassesArrs.erase .scratch_buf) vs ⋆ R) m) : Q (20#64, ()) m := by
  have hinc := classes_k6_inc_of_ne hu.cone.scr_ge hu.bounds.scratch_cap_lt hscr_len hu.cone.inv
    (by rw [List.getElem?_eq_getElem hk6_bd]; exact fun h0 => hne (Option.some.inj h0))
  obtain ⟨_, hu_inc⟩ := classesInv_set_incons_unsat hu hinc
  refine classes_ret_from_inv Q hQ hu_inc 20#64 (Or.inr rfl) (fun h1 => absurd h1 (by decide))
    (fun _ => by change 1#64 ≠ 0#64; decide) ?_
  have harr : ArrSet (h.set_inconsistent 1#64) (sweepClassesArrs.erase .scratch_buf) vs =
      ArrSet h (sweepClassesArrs.erase .scratch_buf) vs :=
    ArrSet.congr_hdr (rfl : (h.set_inconsistent 1#64).CfgEq h)
  rw [sweepClasses_carve_scr (h.set_inconsistent 1#64) vs,
    show (h.set_inconsistent 1#64).scratch_buf = h.scratch_buf from rfl, harr]; framecalc

public structure ClsPtrs (h : FullHdr) (vs : ArrVals) (pht_next pht_merged k_ptr assump_ptr
    kvals fl eqb heads ws1 pols : BitVec 64) : Prop where
  pht_n : pht_next = h.scratch_buf + 1280#64 * 4#64
  pht_m : pht_merged = h.scratch_buf +
    BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32) * 4#64
  k_p : k_ptr = h.scratch_buf +
    BitVec.setWidth 64 (1280#32 + (kittenLayoutOfCap h.scratch_cap.toNat).mv32 <<< 1) * 4#64
  ass_p : assump_ptr = k_ptr + BitVec.setWidth 64 (32#32 + 9#32 * (kittenStateOfScratch
    (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) * 4#64
  kv_p : kvals = k_ptr + BitVec.setWidth 64 (32#32 + 10#32 * (kittenStateOfScratch
    (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) * 4#64
  fl_p : fl = h.flags
  eqb_p : eqb = h.work_stk2
  heads_p : heads = h.shrink_stk
  ws1_p : ws1 = h.work_stk1
  pols_p : pols = h.min_clr

public theorem ClsPtrs.congr_scr {h : FullHdr} {vs vs' : ArrVals} {pn pm kp ap kv fl eb hd ws pl}
    (P : ClsPtrs h vs pn pm kp ap kv fl eb hd ws pl) (hmv : (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf).max_v = (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) :
    ClsPtrs h vs' pn pm kp ap kv fl eb hd ws pl :=
  ⟨P.pht_n, P.pht_m, P.k_p, hmv ▸ P.ass_p, hmv ▸ P.kv_p, P.fl_p, P.eqb_p, P.heads_p, P.ws1_p,
   P.pols_p⟩

public theorem ClsPtrs.congr_fuel {h : FullHdr} {vs vs' : ArrVals} {pn pm kp ap kv fl eb hd ws pl}
    (P : ClsPtrs h vs pn pm kp ap kv fl eb hd ws pl) (fuel' : BitVec 64)
    (hmv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf).max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v) :
    ClsPtrs (h.set_fuel fuel') vs' pn pm kp ap kv fl eb hd ws pl :=
  ⟨P.pht_n, P.pht_m, P.k_p,
   by change ap = kp + BitVec.setWidth 64 (32#32 + 9#32 * (kittenStateOfScratch (kittenLayoutOfCap
        h.scratch_cap.toNat) vs'.scratch_buf).max_v) * 4#64; rw [hmv]; exact P.ass_p,
   by change kv = kp + BitVec.setWidth 64 (32#32 + 10#32 * (kittenStateOfScratch (kittenLayoutOfCap
        h.scratch_cap.toNat) vs'.scratch_buf).max_v) * 4#64; rw [hmv]; exact P.kv_p,
   P.fl_p, P.eqb_p, P.heads_p, P.ws1_p, P.pols_p⟩

public theorem ClsPtrs.congr_cfg {h h' : FullHdr} {vs vs' : ArrVals}
    {pn pm kp ap kv fl eb hd ws pl} (P : ClsPtrs h vs pn pm kp ap kv fl eb hd ws pl)
    (hcfg : h.CfgEq h') (hmv : (kittenStateOfScratch (kittenLayoutOfCap
      h.scratch_cap.toNat) vs.scratch_buf).max_v = (kittenStateOfScratch (kittenLayoutOfCap
      h'.scratch_cap.toNat) vs'.scratch_buf).max_v) :
    ClsPtrs h' vs' pn pm kp ap kv fl eb hd ws pl := by
  exact ⟨P.pht_n.trans (congrArg (· + _) (congrArg FullHdrCfg.scratch_buf hcfg.symm)),
    P.pht_m.trans (congrArg (fun c : FullHdrCfg => c.scratch_buf + BitVec.setWidth 64 (1280#32 +
      (kittenLayoutOfCap c.scratch_cap.toNat).mv32) * 4#64) hcfg.symm),
    P.k_p.trans (congrArg (fun c : FullHdrCfg => c.scratch_buf + BitVec.setWidth 64 (1280#32 +
      (kittenLayoutOfCap c.scratch_cap.toNat).mv32 <<< 1) * 4#64) hcfg.symm),
    by rw [← hmv]; exact P.ass_p, by rw [← hmv]; exact P.kv_p,
    P.fl_p.trans (congrArg FullHdrCfg.flags hcfg.symm),
    P.eqb_p.trans (congrArg FullHdrCfg.work_stk2 hcfg.symm),
    P.heads_p.trans (congrArg FullHdrCfg.shrink_stk hcfg.symm),
    P.ws1_p.trans (congrArg FullHdrCfg.work_stk1 hcfg.symm),
    P.pols_p.trans (congrArg FullHdrCfg.min_clr hcfg.symm)⟩

section SwClsAst
open LeanQbe.T.Arg (var imm)
open LeanQbe.T.Expr (load store call jnz jump group ret)

public abbrev swClsRefineAst (k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64]) (hp : BitVec 64)
    (nv ncls rbit : BitVec 32) : Expr Val Cont [i64] :=
  group (sig := [[i32]]) (fun _Jr => Blocks.cons (fun rb => call (as := [i64, i32, i32])
    (bs := [i32]) "kissat_sweep_refine_partition" (var hp, var nv, var ncls, ()) fun nn =>
    k_nxt nn.1 rb.1) Blocks.nil) fun Jr => swC32 .ult (var rbit) (imm 64) fun pc =>
    jnz (var pc.1) (call (as := [i64, i32, i32]) (bs := []) "kissat_sweep_refine_signatures"
      (var hp, var nv, var rbit, ()) fun _ => swA32 (var rbit) (imm 1) fun rb' =>
      jump Jr.1 (var rb'.1, ())) (jump Jr.1 (var rbit, ()))

public abbrev swClsUnlinkAst (k_nxt : BitVec 32 → Expr Val Cont [i64]) (pht_next : BitVec 64)
    (nv ncls a c : BitVec 32) : Expr Val Cont [i64] :=
  swOff4 (var pht_next) (var a) fun pa_ptr => swLoad32 (var pht_next) (var c) fun ldc =>
  store (t := i32) (var ldc) (var pa_ptr.1) (group (sig := [[i32]]) (fun _Jn => Blocks.cons
    (fun pn => k_nxt pn.1) Blocks.nil) fun Jn => swLoad32 (var pht_next) (var a) fun lda =>
    swC32 .uge (var lda) (var nv) fun p1 => jnz (var p1.1) (swS32 (var ncls) (imm 1) fun pn =>
      jump Jn.1 (var pn.1, ())) (jump Jn.1 (var ncls, ())))

public abbrev swClsMergeAst (k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64]) (hp pht_next
    pht_merged k_ptr fl eqb : BitVec 64) (nv ncls neq a c gv_a gv_c pol : BitVec 32) :
    Expr Val Cont [i64] :=
  swOff4 (var pht_merged) (var c) fun pmc => store (t := i32) (imm 1) (var pmc.1)
    (swOff4 (var pht_next) (var a) fun pa_ptr => swLoad32 (var pht_next) (var c) fun ldc =>
    store (t := i32) (var ldc) (var pa_ptr.1) (group (sig := [[i32]]) (fun _ => Blocks.cons
      (fun pnc => swOff4 (var fl) (var gv_c) fun pfl => swLoad32 (var fl) (var gv_c) fun ldf =>
        swNot32 (imm 1024) fun pnot => swN32 (var ldf) (var pnot.1) fun ldf' => store (t := i32)
        (var ldf'.1) (var pfl.1) (swShl32 (var a) (imm 1) fun pa => swX32 (var pa.1) (imm 1)
        fun pa1 => swShl32 (var c) (imm 1) fun pc => swO32 (var pc.1) (var pol) fun pc_p =>
        call (as := [i64, i32, i32]) (bs := []) "kitten_add_live_clause" (var hp, var pa1.1,
          var pc_p.1, ()) fun _ => swLoad32 (var k_ptr) (imm 6) fun ldi1 => swC32 .ne (var ldi1)
          (imm 0) fun pi1 => jnz (var pi1.1) (swA64 (var hp) (imm 1024) fun p1 => store (t := i64)
          (imm 1) (var p1.1) (ret (imm 20, ()))) (swShl32 (var a) (imm 1) fun pa2 => swShl32
          (var c) (imm 1) fun pc2 => swO32 (var pc2.1) (var pol) fun pc_p2 => swX32 (var pc_p2.1)
          (imm 1) fun pc_n2 => call (as := [i64, i32, i32]) (bs := []) "kitten_add_live_clause"
          (var hp, var pa2.1, var pc_n2.1, ()) fun _ => swLoad32 (var k_ptr) (imm 6) fun ldi2 =>
          swC32 .ne (var ldi2) (imm 0) fun pi2 => jnz (var pi2.1) (swA64 (var hp) (imm 1024) fun p1
          => store (t := i64) (imm 1) (var p1.1) (ret (imm 20, ()))) (group (sig := [[i32]]) (fun _
          => Blocks.cons (fun peq => call (as := [i64, i32]) (bs := []) "kissat_sweep_rearm"
            (var hp, var gv_a, ()) fun _ => call (as := [i64, i32]) (bs := [])
            "kissat_sweep_rearm" (var hp, var gv_c, ()) fun _ => swA64 (var hp) (imm 1080) fun p1
            => load i64 (var p1.1) fun ld => swA64 (var ld) (imm 1) fun pcnt => swA64 (var hp)
            (imm 1080) fun p1 => store (t := i64) (var pcnt.1) (var p1.1) (k_nxt pnc.1 peq.1))
          Blocks.nil) fun Jeq => swZ32 (var neq) fun pn64 => swA64 (var hp) (imm 776) fun pcv =>
          load i64 (var pcv.1) fun ldcv => swC64 .ult (var pn64.1) (var ldcv) fun pcmp => jnz
          (var pcmp.1) (swShl32 (var neq) (imm 1) fun ps0 => swOff4 (var eqb) (var ps0.1) fun pe0
            => swShl32 (var gv_a) (imm 1) fun pga => store (t := i32) (var pga.1) (var pe0.1)
            (swShl32 (var neq) (imm 1) fun ps1 => swA32 (var ps1.1) (imm 1) fun ps1 => swOff4
            (var eqb) (var ps1.1) fun pe1 => swShl32 (var gv_c) (imm 1) fun pgc => swO32
            (var pgc.1) (var pol) fun pgcp => store (t := i32) (var pgcp.1) (var pe1.1) (swA32
            (var neq) (imm 1) fun pnq1 => swOff4 (var k_ptr) (imm 24) fun pk24 => store (t := i32)
            (var pnq1.1) (var pk24.1) (jump Jeq.1 (var pnq1.1, ())))))
            (jump Jeq.1 (var neq, ()))))))
      Blocks.nil) fun Jnc => swLoad32 (var pht_next) (var a) fun lda => swC32 .uge (var lda)
      (var nv) fun p1 => jnz (var p1.1) (swS32 (var ncls) (imm 1) fun pn => jump Jnc.1 (var pn.1,
      ())) (jump Jnc.1 (var ncls, ()))))

public abbrev swClsSolvePrepAst (is_first : Bool) (k_ptr assump_ptr tlim : BitVec 64)
    (a c pol : BitVec 32) (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swLoad32 (var k_ptr) (imm 11) fun ldt => swZ32 (var ldt) fun p1 => swS64 (var tlim) (var p1.1)
    fun rem => swOff4 (var k_ptr) (imm 15) fun p1 => store (t := i32) (imm 2) (var p1.1)
    (swSext32 (imm 0) fun p0 => swM64 (var p0.1) (imm 4) fun p0 => swA64 (var assump_ptr)
    (var p0.1) fun pa0 => if is_first then swShl32 (var a) (imm 1) fun l0 => store (t := i32)
      (var l0.1) (var pa0.1) (swSext32 (imm 1) fun p1 => swM64 (var p1.1) (imm 4) fun p1 =>
      swA64 (var assump_ptr) (var p1.1) fun pa1 => swShl32 (var c) (imm 1) fun lc => swX32 (imm 1)
      (var pol) fun px => swO32 (var lc.1) (var px.1) fun l1 => store (t := i32) (var l1.1)
      (var pa1.1) (k rem.1)) else swShl32 (var a) (imm 1) fun la => swO32 (var la.1) (imm 1)
      fun l0 => store (t := i32) (var l0.1) (var pa0.1) (swSext32 (imm 1) fun p1 => swM64
      (var p1.1) (imm 4) fun p1 => swA64 (var assump_ptr) (var p1.1) fun pa1 => swShl32 (var c)
      (imm 1) fun lc => swO32 (var lc.1) (var pol) fun l1 => store (t := i32) (var l1.1)
      (var pa1.1) (k rem.1)))

public abbrev swClsLitFlipValAst (J_lit : Cont [i32]) (kvals : BitVec 64) (v : BitVec 32) :
    Expr Val Cont [i64] :=
  swShl32 (var v) (imm 1) fun p2 => swZ32 (var p2.1) fun p2 => swA64 (var kvals) (var p2.1)
    fun p2 => load i8 (var p2.1) fun ld => swTr8 (imm 1) fun p1 => swZx8 (var ld) fun px =>
  swZx8 (var p1.1) fun p1 => swC32 .eq (var px.1) (var p1.1) fun pc => jnz (var pc.1)
    (swShl32 (var v) (imm 1) fun pt => jump J_lit (var pt.1, ()))
    (swShl32 (var v) (imm 1) fun pt => swO32 (var pt.1) (imm 1) fun pt1 =>
      jump J_lit (var pt1.1, ()))

public abbrev swClsSolveStepAst (is_first : Bool) (k_ptr assump_ptr tlim hp : BitVec 64)
    (nv a c pol : BitVec 32) (k_ref k_neq20 k_20 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  swClsSolvePrepAst is_first k_ptr assump_ptr tlim a c pol fun rem => call (as := [i64, i32, i64])
    (bs := [i64]) "kissat_sweep_solve" (var hp, var nv, var rem, ()) fun d => swC64 .eq (var d.1)
    (imm 10) fun pd10 => jnz (var pd10.1) k_ref (swC64 .ne (var d.1) (imm 20) fun pdn =>
    jnz (var pdn.1) k_neq20 k_20)

public abbrev swClsSolveTailAst (k_ref k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (k_unl : BitVec 32 → Expr Val Cont [i64]) (Ju1 : Cont []) (hp pht_next pht_merged k_ptr
    assump_ptr fl eqb tlim : BitVec 64) (nv ncls rbit neq a c gv_a gv_c pol : BitVec 32) :
    Expr Val Cont [i64] :=
  swLoad32 (var k_ptr) (imm 11) fun ldt1 => swZ32 (var ldt1) fun p1 => swC64 .uge (var p1.1)
    (var tlim) fun ptge => jnz (var ptge.1) (jump Ju1 ()) (swClsSolveStepAst false k_ptr assump_ptr
    tlim hp nv a c pol (k_ref ncls rbit) (k_unl ncls) (swClsMergeAst k_nxt hp pht_next pht_merged
    k_ptr fl eqb nv ncls neq a c gv_a gv_c pol))

public abbrev swClsSolveStageAst (k_ref k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (k_unl : BitVec 32 → Expr Val Cont [i64]) (hp pht_next pht_merged k_ptr assump_ptr fl eqb tlim :
    BitVec 64) (nv ncls rbit neq a c gv_a gv_c pol : BitVec 32) : Expr Val Cont [i64] :=
  swClsSolvePrepAst true k_ptr assump_ptr tlim a c pol fun rem1 => call (as := [i64, i32, i64])
    (bs := [i64]) "kissat_sweep_solve" (var hp, var nv, var rem1, ()) fun d1 => swC64 .eq
    (var d1.1) (imm 10) fun pd10 => jnz (var pd10.1) (k_ref ncls rbit) (group (sig := [[]]) (fun _
    => Blocks.cons (fun _ => k_unl ncls) Blocks.nil) fun Ju1 => swC64 .ne (var d1.1) (imm 20)
    fun pdn => jnz (var pdn.1) (jump Ju1.1 ()) (swClsSolveTailAst k_ref k_nxt k_unl Ju1.1 hp
      pht_next pht_merged k_ptr assump_ptr fl eqb tlim nv ncls rbit neq a c gv_a gv_c pol))

public abbrev swClsProveAst (k_ref k_nxt : BitVec 32 → BitVec 32 → Expr Val Cont [i64])
    (k_unl : BitVec 32 → Expr Val Cont [i64]) (hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb
    pols tlim : BitVec 64) (nv ncls rbit neq a c gv_a gv_c : BitVec 32) : Expr Val Cont [i64] :=
  swLoad32 (var pols) (var a) fun lda => swN32 (var lda) (imm 1) fun pa => swLoad32 (var pols)
    (var c) fun ldc => swN32 (var ldc) (imm 1) fun pc => swX32 (var pa.1) (var pc.1) fun pol =>
  group (sig := [[i32]]) (fun _ => Blocks.cons (fun pfa => group (sig := [[i32]]) (fun _ =>
    Blocks.cons (fun pfc => group (sig := [[]]) (fun _ => Blocks.cons (fun _ => k_ref ncls rbit)
      Blocks.nil) fun Jrf => call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (var hp, var pfa.1, ()) fun ok1 => jnz (var ok1.1) (jump Jrf.1 ()) (call (as := [i64, i32])
      (bs := [.bool]) "kitten_flip_literal" (var hp, var pfc.1, ()) fun ok2 => jnz (var ok2.1)
      (jump Jrf.1 ()) (swClsSolveStageAst k_ref k_nxt k_unl hp pht_next pht_merged k_ptr assump_ptr
      fl eqb tlim nv ncls rbit neq a c gv_a gv_c pol.1))) Blocks.nil) fun Jfc => swClsLitFlipValAst
    Jfc.1 kvals c) Blocks.nil) fun Jfa => swClsLitFlipValAst Jfa.1 kvals a

public abbrev swClsExitAst (hp : BitVec 64) : Expr Val Cont [i64] :=
  group (sig := [[i64]]) (fun _ => Blocks.cons (fun r => ret (var r.1, ())) Blocks.nil) fun Js =>
  swA64 (var hp) (imm 1024) fun p => load i64 (var p.1) fun ld =>
  swC64 .ne (var ld) (imm 0) fun pc => jnz (var pc.1) (jump Js.1 (imm 20, ()))
    (jump Js.1 (imm 1, ()))

public abbrev swClsLoopInnerAst (J_loop : Cont [i32, i32, i32, i32])
    (hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb pols tlim : BitVec 64)
    (nv rbit ncls neq steps_sub a c gv_a gv_c : BitVec 32) : Expr Val Cont [i64] :=
  group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swClsUnlinkAst (fun nc' =>
    jump J_loop (var rbit, var nc', var neq, var steps_sub, ())) pht_next nv ncls a c) Blocks.nil)
    fun J_u => swLoad32 (var pht_merged) (var a) fun ma => swC32 .ne (var ma) (imm 0) fun p77 =>
  jnz (var p77.1) (jump J_u.1 ()) (swLoad32 (var pht_merged) (var c) fun mc => swC32 .ne (var mc)
    (imm 0) fun p81 => jnz (var p81.1) (jump J_u.1 ()) (swLoad32 (var fl) (var gv_a) fun fa =>
    swN32 (var fa) (imm 1) fun p85 => swC32 .eq (var p85.1) (imm 0) fun p86 => jnz (var p86.1)
      (jump J_u.1 ()) (swLoad32 (var fl) (var gv_c) fun fc => swN32 (var fc) (imm 1) fun p90 =>
      swC32 .eq (var p90.1) (imm 0) fun p91 => jnz (var p91.1) (jump J_u.1 ()) (swClsProveAst
        (fun nc' rb' => swClsRefineAst (fun nc'' rb'' => jump J_loop (var rb'', var nc'',
          var neq, var steps_sub, ())) hp nv nc' rb')
        (fun nc' eq' => jump J_loop (var rbit, var nc', var eq', var steps_sub, ()))
        (fun nc' => swClsUnlinkAst (fun nc'' => jump J_loop (var rbit, var nc'', var neq,
          var steps_sub, ())) pht_next nv nc' a c)
        hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb pols tlim nv ncls rbit neq a c gv_a
        gv_c))))

public abbrev swClsLoopBodyAst (J_loop : Cont [i32, i32, i32, i32])
    (hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols tlim : BitVec 64)
    (nv rbit ncls neq steps : BitVec 32) : Expr Val Cont [i64] :=
  group (sig := [[]]) (fun _ => Blocks.cons (fun _ => swClsExitAst hp) Blocks.nil) fun J_ex =>
  swC32 .ugt (var ncls) (imm 0) fun p46 => jnz (var p46.1) (swC32 .ugt (var steps) (imm 0)
    fun p47 => jnz (var p47.1) (swA64 (var hp) (imm 1024) fun p48 => load i64 (var p48.1)
      fun ld5 => swC64 .eq (var ld5) (imm 0) fun p49 => jnz (var p49.1) (swA64 (var hp) (imm 760)
        fun p50 => load i64 (var p50.1) fun ld6 => swC64 .eq (var ld6) (imm 0) fun p51 => jnz
        (var p51.1) (swA64 (var hp) (imm 168) fun p52 => load i64 (var p52.1) fun ld7 => swC64 .ugt
          (var ld7) (imm 0) fun p53 => jnz (var p53.1) (swLoad32 (var k_ptr) (imm 11) fun ld8 =>
          swZ32 (var ld8) fun p57 => swC64 .ult (var p57.1) (var tlim) fun p58 => jnz (var p58.1)
            (swS32 (var steps) (imm 1) fun p59 => swS32 (var ncls) (imm 1) fun p60 => swLoad32
              (var heads) (var p60.1) fun a => swLoad32 (var pht_next) (var a) fun c => swC32 .uge
              (var c) (var nv) fun p67 => jnz (var p67.1) (swS32 (var ncls) (imm 1) fun nc1 =>
                jump J_loop (var rbit, var nc1.1, var neq, var p59.1, ())) (swLoad32 (var ws1)
                (var a) fun gva => swLoad32 (var ws1) (var c) fun gvc => swClsLoopInnerAst J_loop hp
                pht_next pht_merged k_ptr assump_ptr kvals fl eqb pols tlim nv rbit ncls neq p59.1 a
                c gva gvc)) (jump J_ex.1 ())) (jump J_ex.1 ())) (jump J_ex.1 ())) (jump J_ex.1 ()))
    (jump J_ex.1 ())) (jump J_ex.1 ())

@[expose] public def swClsLoopAst (hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1
    pols tlim : BitVec 64) (nv rbit_in ncls0 steps0 : BitVec 32) : Expr Val Cont [i64] :=
  group (sig := [[i32, i32, i32, i32]]) (fun J_loop => Blocks.cons (fun st =>
    swClsLoopBodyAst J_loop.1 hp pht_next pht_merged k_ptr assump_ptr kvals fl eqb heads ws1 pols
      tlim nv st.1 st.2.1 st.2.2.1 st.2.2.2.1) Blocks.nil) fun J_loop =>
  jump J_loop.1 (var rbit_in, var ncls0, imm 0, var steps0, ())

@[expose] public def swClsTopAst (hp : BitVec 64) (nv rbit_in : BitVec 32) (tlim : BitVec 64) :
    Expr Val Cont [i64] :=
  swA64 (var hp) (imm 928) fun p1 => load i64 (var p1.1) fun ldc => call (as := [i64])
    (bs := [i64]) "kitten_max_vars" (var ldc, ()) fun pmv64 =>
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (var pmv64.1, ()) } fun mv =>
  swC32 .eq (var mv.1) (imm 0) fun pmv0 => jnz (var pmv0.1) (ret (imm 1, ()))
    (swC32 .ugt (var nv) (var mv.1) fun pgt => jnz (var pgt.1) (ret (imm 1, ()))
    (swA64 (var hp) (imm 920) fun p6 => load i64 (var p6.1) fun scr => swOff4 (var scr)
    (imm 1280) fun pht_next => swA32 (imm 1280) (var mv.1) fun p10 => swOff4 (var scr)
    (var p10.1) fun pht_merged => swShl32 (var mv.1) (imm 1) fun p14 => swA32 (imm 1280)
    (var p14.1) fun p15 => swOff4 (var scr) (var p15.1) fun k_ptr => swLoad32 (var k_ptr.1)
    (imm 21) fun kmv => swM32 (imm 9) (var kmv) fun p22 => swA32 (imm 32) (var p22.1) fun p23 =>
    swOff4 (var k_ptr.1) (var p23.1) fun assump_ptr => swM32 (imm 10) (var kmv) fun p27 => swA32
    (imm 32) (var p27.1) fun p28 => swOff4 (var k_ptr.1) (var p28.1) fun kvals => swA64 (var hp)
    (imm 848) fun p32 => load i64 (var p32.1) fun ws1 => swA64 (var hp) (imm 856) fun p33 => load
    i64 (var p33.1) fun eqb => swA64 (var hp) (imm 800) fun p34 => load i64 (var p34.1) fun fl =>
    swA64 (var hp) (imm 416) fun p35 => load i64 (var p35.1) fun heads => swA64 (var hp)
    (imm 240) fun p36 => load i64 (var p36.1) fun pols => swOff4 (var k_ptr.1) (imm 24) fun p39 =>
    store (t := i32) (imm 0) (var p39.1) (group (sig := [[i64]]) (fun _ => Blocks.cons (fun p40 =>
      call (as := [i64, i32, i64]) (bs := []) "kissat_sweep_build_partition_table" (var hp, var nv,
        var p40.1, ()) fun _ => call (as := [i64, i32, i64]) (bs := [i32])
        "kissat_sweep_extract_partition_table" (var hp, var nv, var p40.1, ()) fun ncls0 =>
      swShl32 (var nv) (imm 2) fun p43 => swA32 (var p43.1) (imm 64) fun steps0 => swClsLoopAst hp
        pht_next.1 pht_merged.1 k_ptr.1 assump_ptr.1 kvals.1 fl eqb heads ws1 pols tlim nv rbit_in
        ncls0.1 steps0.1) Blocks.nil) fun Js => swC32 .uge (var rbit_in) (imm 64) fun pr64 =>
      jnz (var pr64.1) (jump Js.1 (imm 18446744073709551615, ())) (swZ32 (var rbit_in) fun prz =>
      swShl64 (imm 1) (var prz.1) fun psh => swS64 (var psh.1) (imm 1) fun psm =>
      jump Js.1 (var psm.1, ())))))

end SwClsAst

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
