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
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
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
public theorem sweepKittenHdr_set_oom {h : FullHdr} {hp : BitVec 64} (hk : SweepKittenHdr h hp)
    (v : BitVec 64) : SweepKittenHdr (h.set_oom v) hp :=
  sweepKittenHdr_of_frame hk (sweepHdrBounds_set_oom hk.toBounds v) rfl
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
      have h9 := htl.2.2 v (Nat.le_trans hnv_le hv1) hv2
      simpa only [h9.1, h9.2.1, h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2.1,
        h9.2.2.2.2.2.2.1, h9.2.2.2.2.2.2.2.1, h9.2.2.2.2.2.2.2.2] using h5 v hv1 hv2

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

public theorem sweepKExt_congr_prefix {L : KittenLayout} {scr scr' : List (BitVec 32)}
    (hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]?) :
    sweepKExt L scr' = sweepKExt L scr := by
  apply List.ext_getElem?; intro j
  unfold sweepKExt
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rw [List.getElem?_drop, List.getElem?_drop]
    exact hpre (1280 + L.maxV + j) (by unfold KittenLayout.k6Base; omega)
  · rfl

public theorem sweepKExt_getElem? {L : KittenLayout} {scr : List (BitVec 32)} {ki : Nat}
    (hki : ki < L.maxV) :
    (sweepKExt L scr)[ki]? = scr[1280 + L.maxV + ki]? := by
  unfold sweepKExt; rw [List.getElem?_take_of_lt hki, List.getElem?_drop]

public theorem sweepConeOk_congr {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} {nv : Nat}
    (hc : SweepConeOk F_cur h vs nv)
    (hsc : h'.scratch_cap = h.scratch_cap) (hcv : h'.cur_vars = h.cur_vars)
    (hws : vs'.work_stk1 = vs.work_stk1)
    (hpre : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      vs'.scratch_buf[i]? = vs.scratch_buf[i]?)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf))
    (hnv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs'.scratch_buf).nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv) :
    SweepConeOk F_cur h' vs' nv := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hmv_eq : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl
  have hkext : sweepKExt L vs'.scratch_buf = sweepKExt L vs.scratch_buf :=
    sweepKExt_congr_prefix hpre
  have hlt_k6 : ∀ i < nv, 1280 + i < L.k6Base := fun i hi => by
    have := hc.nv_le_maxV; unfold KittenLayout.k6Base; omega
  have hlt_ext : ∀ ki < (kittenStateOfScratch L vs.scratch_buf).nv.toNat,
      1280 + kittenMaxVars h.scratch_cap.toNat + ki < L.k6Base := fun ki hki => by
    have h1 := hc.inv.clauses.nv_le
    have h2 : (kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat).effV ≤
        L.maxV := by
      rw [kittenSubOf_effV hc.inv.heff]; exact hc.inv.heff.2.1
    dsimp only [KittenLayout.k6Base, L, kittenLayoutOfCap] at h1 h2 hki ⊢; omega
  refine
    { nv_pos := hc.nv_pos
      nv_le_maxV := hsc ▸ hc.nv_le_maxV
      nv_le_cv := hcv ▸ hc.nv_le_cv
      ks_nv_le_cv := by rw [hsc, hcv, hnv]; exact hc.ks_nv_le_cv
      cone_lt := fun i hi => by rw [hws, hcv]; exact hc.cone_lt i hi
      cone_nodup := fun i hi j hj hne => by rw [hws]; exact hc.cone_nodup i hi j hj hne
      kimp_ok := fun i hi => by
        dsimp only
        rw [hsc, hws, hpre (1280 + i) (hlt_k6 i hi), hnv]
        rcases hc.kimp_ok i hi with hff | ⟨hlt, heq⟩
        · exact Or.inl hff
        · refine Or.inr ⟨hlt, ?_⟩
          rw [hpre _ (hlt_ext _ hlt)]; exact heq
      kext_lt := fun ki hki => by
        rw [hsc] at hki ⊢; rw [hnv] at hki
        rw [hcv, hpre _ (hlt_ext ki hki)]; exact hc.kext_lt ki hki
      kext_nodup := fun a ha b hb hne => by
        rw [hsc] at ha hb ⊢; rw [hnv] at ha hb
        rw [hpre _ (hlt_ext a ha), hpre _ (hlt_ext b hb)]
        exact hc.kext_nodup a ha b hb hne
      scr_ge := hsc ▸ hc.scr_ge
      inv := by rw [hsc, hkext, hnv]; exact hinv }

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
    scr[L.k6Base + 0]?.getD 0#32 = ks.nv ∧
    scr[L.k6Base + 6]?.getD 0#32 = ks.incons ∧ scr[L.k6Base + 11]?.getD 0#32 = ks.ticks ∧
    scr[L.k6Base + 14]?.getD 0#32 = ks.acap ∧ scr[L.k6Base + 18]?.getD 0#32 = ks.status ∧
    scr[L.k6Base + 21]?.getD 0#32 = ks.max_v ∧ scr[L.k6Base + 24]?.getD 0#32 = ks.neq ∧
    ks.max_v = E.mv32 := by
  intro ks E
  have hkb : L.k6Base + 32 ≤ L.scrLen := by
    have := hL.2.2.1; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  have hdrop : ∀ idx : Nat, (scr.drop L.k6Base)[idx]? = scr[L.k6Base + idx]? := fun _ =>
    List.getElem?_drop
  exact ⟨fun idx hi => by rw [hlen]; omega,
    (congrArg (·.getD 0#32) (hdrop 0)).symm,
    (congrArg (·.getD 0#32) (hdrop 6)).symm, (congrArg (·.getD 0#32) (hdrop 11)).symm,
    (congrArg (·.getD 0#32) (hdrop 14)).symm, (congrArg (·.getD 0#32) (hdrop 18)).symm,
    (congrArg (·.getD 0#32) (hdrop 21)).symm, (congrArg (·.getD 0#32) (hdrop 24)).symm,
    hinv.clauses.max_v_eq⟩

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
    25 ≤ E.oWLink ∧ 25 ≤ E.oClOff ∧ 25 ≤ E.oClSz ∧ 25 ≤ E.oWTail ∧ 25 ≤ E.oUnits ∧
    25 ≤ E.oArena := by
  simp only [KittenSub.oArena, KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz,
    KittenSub.oClOff, KittenSub.oWLink, KittenSub.oKl, KittenSub.oWHead, KittenSub.oVals,
    KittenSub.oAssump, KittenSub.oAna, KittenSub.oFlags, KittenSub.oTrl, KittenSub.oQStamp,
    KittenSub.oQNext, KittenSub.oQPrev, KittenSub.oRsn, KittenSub.oLvl]; omega

private theorem kittenSub_drops_set {xs : List (BitVec 32)} (E : KittenSub) {idx : Nat}
    (v : BitVec 32) (hidx : idx < 25) : let xs' := xs.set idx v
    xs'.drop 25 = xs.drop 25 ∧ xs'.drop E.oLvl = xs.drop E.oLvl ∧ xs'.drop E.oRsn = xs.drop E.oRsn ∧
    xs'.drop E.oQPrev = xs.drop E.oQPrev ∧ xs'.drop E.oQNext = xs.drop E.oQNext ∧
    xs'.drop E.oQStamp = xs.drop E.oQStamp ∧ xs'.drop E.oTrl = xs.drop E.oTrl ∧
    xs'.drop E.oFlags = xs.drop E.oFlags ∧ xs'.drop E.oAna = xs.drop E.oAna ∧
    xs'.drop E.oKl = xs.drop E.oKl ∧ xs'.drop E.oAssump = xs.drop E.oAssump ∧
    xs'.drop E.oVals = xs.drop E.oVals ∧ xs'.drop E.oWHead = xs.drop E.oWHead ∧
    xs'.drop E.oWLink = xs.drop E.oWLink ∧ xs'.drop E.oClOff = xs.drop E.oClOff ∧
    xs'.drop E.oClSz = xs.drop E.oClSz ∧ xs'.drop E.oWTail = xs.drop E.oWTail ∧
    xs'.drop E.oUnits = xs.drop E.oUnits ∧ xs'.drop E.oArena = xs.drop E.oArena := by
  intro xs'; have _ho := kittenSub_offsets_ge_25 E
  let g {k : Nat} (hk : idx < k := by omega) := drop_set_eq_of_lt xs v hk
  exact ⟨g, g, g, g, g, g, g, g, g, g, g, g, g, g, g, g, g, g, g⟩

public theorem kittenStateOfScratch_set_ticks {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let scr' := scr.set (L.k6Base + 11) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with ticks := v } := by
  intro ks scr'; have hkb := hL.2.2.1
  have hdrop_lt : 11 < (scr.drop L.k6Base).length := by
    rw [List.length_drop, hlen]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  obtain ⟨hlen', hpre, _, hof⟩ :=
    kittenStateOfScratch_set_k6Hdr hL hlen hinv (idx := 11) (by decide) (by decide) v
  refine ⟨hlen', hpre, ?_⟩; rw [hof]; dsimp only [ks, kittenStateOfScratch, KittenState.ofSlab]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hd := kittenSub_drops_set (xs := scr.drop L.k6Base) E (idx := 11) v (by decide)
  have h11 : ∀ j < 25, j ≠ 11 → ((scr.drop L.k6Base).set 11 v)[j]? = (scr.drop L.k6Base)[j]? :=
    fun _ _ hne => List.getElem?_set_ne (Ne.symm hne)
  let t (j : Nat) (h1 : j < 25 := by decide) (h2 : j ≠ 11 := by decide) := h11 j h1 h2
  change KittenState.ofSlabAt E ((scr.drop L.k6Base).set 11 v) =
    { KittenState.ofSlabAt E (scr.drop L.k6Base) with ticks := v }
  unfold KittenState.ofSlabAt; rw [List.getElem?_set_self hdrop_lt]
  simp only [Option.getD_some, t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10, t 12,
    t 13, t 14, t 15, t 16, t 17, t 18, t 19, t 20, t 21, t 22, t 23, t 24, hd.1, hd.2.1, hd.2.2.1,
    hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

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
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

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
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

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
      (by simp only [KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink, KittenSub.oVals]; omega),
    h_ge (a := E.oWTail) (len := 2 * E.effV)
      (by simp only [KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink,
        KittenSub.oVals]; omega),
    h_ge (a := E.oUnits) (len := E.effV)
      (by simp only [KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff,
        KittenSub.oWLink, KittenSub.oVals]; omega)]

/-! ## 3. `KittenInv` Update Helpers (`ticks`, `nassump`, `assump`, `neq`) -/

public theorem kittenInv_set_neq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (v : BitVec 32) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with neq := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem kittenInv_set_ticks {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (v : BitVec 32) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with ticks := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem kittenTailEq_refl {L : KittenLayout} (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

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
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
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
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
  unfold kittenAssumpLits; dsimp only [ks']
  cases h : ks.assump with
  | nil => simp [h] at ha1_lt
  | cons _ tl0 =>
    cases tl0 with | nil => simp [h] at ha1_lt | cons _ _ => simp [List.set, List.take]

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
    {a0 : BitVec 32} (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_lt : h.scratch_cap.toNat < dimacsBound) (hlen : scr.length = h.scratch_cap.toNat)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hhwm : SweepHwmOk h gu scr)
    (ha0 : a0.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      scr).nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L scr).max_v.toNat
    let scr1 := scr.set (L.k6Base + 15) 1#32; let scr2 := scr1.set (L.k6Base + E.oAssump) a0
    scr2.length = h.scratch_cap.toNat ∧
    (∀ i < L.k6Base, scr2[i]? = scr[i]?) ∧
    KittenInv L P (kittenStateOfScratch L scr2) ∧
    (kittenStateOfScratch L scr2).nv = (kittenStateOfScratch L scr).nv ∧
    (kittenStateOfScratch L scr2).max_v = (kittenStateOfScratch L scr).max_v ∧
    (kittenStateOfScratch L scr2).neq = (kittenStateOfScratch L scr).neq ∧
    kittenAssumpLits (kittenStateOfScratch L scr2) = [a0.toNat] ∧ SweepHwmOk h gu scr2 := by
  intro L E scr1 scr2
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen0 : scr.length = L.scrLen := hlen.trans hL_scr.symm
  let ks := kittenStateOfScratch L scr
  have h0_lt : 0 < E.effV :=
    Nat.lt_of_lt_of_le (by decide) (kittenSubOf_valid hL ks.max_v.toNat).2.1
  have hne : L.k6Base + 15 ≠ L.k6Base + E.oAssump := by unfold KittenSub.oAssump; omega
  let scr_a := scr.set (L.k6Base + E.oAssump) a0
  obtain ⟨hlena, hprea, hksa⟩ := kittenStateOfScratch_set_assump hL hlen0 hinv h0_lt a0
  have hksa_eq : kittenStateOfScratch L scr_a = { ks with assump := ks.assump.set 0 a0 } := by
    simpa [scr_a] using hksa
  have hinv_a : KittenInv L P (kittenStateOfScratch L scr_a) :=
    hksa_eq ▸ kittenInv_set_assump_only h0_lt ha0 hinv
  have hscr2_eq : scr2 = scr_a.set (L.k6Base + 15) 1#32 := list_set_comm scr hne 1#32 a0
  obtain ⟨hlen2, hpre2, hks2⟩ :=
    kittenStateOfScratch_set_nassump hL (by simpa [scr_a] using hlena) hinv_a 1#32
  have hks2' : kittenStateOfScratch L scr2 =
      { ks with nassump := 1#32, assump := ks.assump.set 0 a0 } := by rw [hscr2_eq, hks2, hksa_eq]
  obtain ⟨hinv2, _, htail2, hass2, _⟩ := kittenInv_set_assump1 ha0 hinv
  exact ⟨by rw [hscr2_eq]; exact hlen2.trans hL_scr,
    fun i hi => by rw [hscr2_eq]; exact (hpre2 i hi).trans (hprea i hi),
    hks2' ▸ hinv2, by rw [hks2'], by rw [hks2'], by rw [hks2'], hks2' ▸ hass2,
    sweepHwmOk_of_tailEq hhwm rfl (hks2' ▸ htail2) (by rw [hks2'])⟩

private theorem kittenInv_set_assump2_only {L : KittenLayout} {P : (Nat → Bool) → Prop}
    (ks : KittenState) {a0 a1 : BitVec 32} (h0 : 0 < (kittenSubOf L ks.max_v.toNat).effV)
    (h1 : 1 < (kittenSubOf L ks.max_v.toNat).effV) (ha0 : a0.toNat < 2 * ks.nv.toNat)
    (ha1 : a1.toNat < 2 * ks.nv.toNat) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with assump := (ks.assump.set 0 a0).set 1 a1 } :=
  kittenInv_set_assump_only (ks := { ks with assump := ks.assump.set 0 a0 }) (j := 1) h1 ha1
    (kittenInv_set_assump_only h0 ha0 hinv)

public theorem sweep_prep_solve2 {P : (Nat → Bool) → Prop} {h : FullHdr} {gu scr : List (BitVec 32)}
    {a0 a1 : BitVec 32} (hscr_ge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_lt : h.scratch_cap.toNat < dimacsBound) (hlen : scr.length = h.scratch_cap.toNat)
    (hinv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr))
    (hhwm : SweepHwmOk h gu scr)
    (ha0 : a0.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      scr).nv.toNat)
    (ha1 : a1.toNat < 2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      scr).nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L scr).max_v.toNat
    let scr1 := scr.set (L.k6Base + 15) 2#32; let scr2 := scr1.set (L.k6Base + E.oAssump) a0
    let scr3 := scr2.set (L.k6Base + (E.oAssump + 1)) a1
    scr3.length = h.scratch_cap.toNat ∧
    (∀ i < L.k6Base, scr3[i]? = scr[i]?) ∧
    KittenInv L P (kittenStateOfScratch L scr3) ∧
    (kittenStateOfScratch L scr3).nv = (kittenStateOfScratch L scr).nv ∧
    (kittenStateOfScratch L scr3).max_v = (kittenStateOfScratch L scr).max_v ∧
    (kittenStateOfScratch L scr3).neq = (kittenStateOfScratch L scr).neq ∧
    kittenAssumpLits (kittenStateOfScratch L scr3) = [a0.toNat, a1.toNat] ∧
    SweepHwmOk h gu scr3 := by
  intro L E scr1 scr2 scr3
  have hL := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hlen0 : scr.length = L.scrLen := hlen.trans hL_scr.symm
  let ks := kittenStateOfScratch L scr
  have hE_min : 256 ≤ E.effV := (kittenSubOf_valid hL ks.max_v.toNat).2.1
  have h0_lt : 0 < E.effV := by omega
  have h1_lt : 1 < E.effV := by omega
  have hne0 : L.k6Base + 15 ≠ L.k6Base + E.oAssump := by unfold KittenSub.oAssump; omega
  have hne1 : L.k6Base + 15 ≠ L.k6Base + (E.oAssump + 1) := by unfold KittenSub.oAssump; omega
  let scr_a := scr.set (L.k6Base + E.oAssump) a0
  obtain ⟨hlena, hprea, hksa⟩ := kittenStateOfScratch_set_assump hL hlen0 hinv h0_lt a0
  have hksa_eq : kittenStateOfScratch L scr_a = { ks with assump := ks.assump.set 0 a0 } := by
    simpa [scr_a] using hksa
  have hinv_a : KittenInv L P (kittenStateOfScratch L scr_a) :=
    hksa_eq ▸ kittenInv_set_assump_only h0_lt ha0 hinv
  let scr_ab := scr_a.set (L.k6Base + (E.oAssump + 1)) a1
  have hmv_a : (kittenStateOfScratch L scr_a).max_v = ks.max_v := by rw [hksa_eq]
  have h1_lt_a : 1 < (kittenSubOf L (kittenStateOfScratch L scr_a).max_v.toNat).effV := by
    rw [hmv_a]; exact h1_lt
  obtain ⟨hlenab, hpreab, hksab⟩ :=
    kittenStateOfScratch_set_assump hL (by rw [List.length_set]; exact hlen0) hinv_a h1_lt_a a1
  have hpreab' : ∀ i < L.k6Base, scr_ab[i]? = scr_a[i]? := by
    intro i hi; simpa only [scr_ab, E, ks, ← hmv_a] using hpreab i hi
  have hksab' : kittenStateOfScratch L scr_ab =
      { ks with assump := (ks.assump.set 0 a0).set 1 a1 } := by
    have h1 := hksab; rw [hksa_eq] at h1; simpa [scr_ab] using h1
  have hinv_ab : KittenInv L P (kittenStateOfScratch L scr_ab) :=
    hksab' ▸ kittenInv_set_assump2_only ks h0_lt h1_lt ha0 ha1 hinv
  have hscr3_eq : scr3 = scr_ab.set (L.k6Base + 15) 2#32 := by
    dsimp only [scr3, scr2, scr1, scr_ab, scr_a]
    rw [list_set_comm scr hne0 2#32 a0, list_set_comm _ hne1 2#32 a1]
  have hlenab' : scr_ab.length = L.scrLen := by simp [scr_ab, scr_a, hlen0]
  obtain ⟨hlen3, hpre3, hks3⟩ := kittenStateOfScratch_set_nassump hL hlenab' hinv_ab 2#32
  have hks3' : kittenStateOfScratch L scr3 =
      { ks with nassump := 2#32, assump := (ks.assump.set 0 a0).set 1 a1 } := by
    rw [hscr3_eq, hks3, hksab']
  obtain ⟨hinv3, _, htail3, hass3, _⟩ := kittenInv_set_assump2 ha0 ha1 hinv
  exact ⟨by rw [hscr3_eq]; exact hlen3.trans hL_scr,
    fun i hi => by rw [hscr3_eq]; exact (hpre3 i hi).trans ((hpreab' i hi).trans (hprea i hi)),
    hks3' ▸ hinv3, by rw [hks3'], by rw [hks3'], by rw [hks3'], hks3' ▸ hass3,
    sweepHwmOk_of_tailEq hhwm rfl (hks3' ▸ htail3) (by rw [hks3'])⟩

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
       array (t := i32) (off E.oWTail) ks.wtail ⋆ array (t := i32) (off E.oUnits) ks.units ⋆
       array (t := i32) (off E.oArena) ks.arena)) := by
  intro ks E kp off; dsimp only [kp, off]; rw [array_scratch_eq_kitten hL hlen]
  change (array (t := i32) p (scr.take L.k6Base) ⋆ kittenMem E (L.kPtr p) ks) = _
  unfold kittenMem; funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

public theorem sweep_expose_kvals_lvl {L : KittenLayout} {P : (Nat → Bool) → Prop} {p : BitVec 64}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (_hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    let kp := L.kPtr p; let off := fun k => kp + BitVec.ofNat 64 (4 * k)
    array (t := i32) p scr = (array (t := i32) p (scr.take L.k6Base) ⋆
      array (t := i32) (off E.oLvl) ks.lvlArr ⋆
      array (t := i8) (off E.oVals) ks.vals ⋆
      (array (t := i32) kp (kittenHdrWords ks) ⋆
       array (t := i32) (off E.oRsn) ks.rsn ⋆ array (t := i32) (off E.oQPrev) ks.qprev ⋆
       array (t := i32) (off E.oQNext) ks.qnext ⋆ array (t := i32) (off E.oQStamp) ks.qstampArr ⋆
       array (t := i32) (off E.oTrl) ks.trl ⋆ array (t := i32) (off E.oFlags) ks.flags ⋆
       array (t := i32) (off E.oAna) ks.ana ⋆ array (t := i32) (off E.oKl) ks.kl ⋆
       array (t := i32) (off E.oAssump) ks.assump ⋆ array (t := i32) (off E.oWHead) ks.whead ⋆
       array (t := i32) (off E.oWLink) (kittenInterleave ks.wnext ks.wblit) ⋆
       array (t := i32) (off E.oClOff) ks.clOff ⋆ array (t := i32) (off E.oClSz) ks.clSz ⋆
       array (t := i32) (off E.oWTail) ks.wtail ⋆ array (t := i32) (off E.oUnits) ks.units ⋆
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

public theorem bv32_shl1_0 {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x <<< 1 : BitVec 32).toNat = 2 * x.toNat := by
  change (x <<< 1#32 : BitVec 32).toNat = 2 * x.toNat
  have h := bv32_shl1_or_bit x 0#32 hx (by decide)
  rwa [BitVec.or_zero, show (0#32 : BitVec 32).toNat = 0 from rfl] at h

public theorem bv32_lit_xor1 (l : BitVec 32) : (l ^^^ 1#32 : BitVec 32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]

public theorem nat_xor1_lit2 (x b : Nat) (hb : b < 2) : (2 * x + b) ^^^ 1 = 2 * x + (1 - b) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> exact Nat.eq_of_testBit_eq fun k => by
    rcases k with _ | k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * x + 1) / 2 = x by omega, show (1 : Nat) / 2 = 0 by omega]

public theorem litEquiv_of_bin_entails {F_cur : List (List Nat)} {gl go : Nat}
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl, go ^^^ 1]))
    (h2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl ^^^ 1, go])) :
    LitEquiv (cnfOfClauses F_cur) gl go := by
  rw [CNF.entails_clause_def] at h1 h2; refine litEquiv_iff_eval.mpr fun α hα => ?_
  have hs1 := (clause_sat_cnfClause_iff α _).mp (h1 α hα)
  have hs2 := (clause_sat_cnfClause_iff α _).mp (h2 α hα)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2
  have hnl : gl ^^^ 1 = litNeg gl := rfl
  have hno : go ^^^ 1 = litNeg go := rfl
  rcases hs1 with ⟨l1, h1e | h1e, hl1⟩ <;> rcases hs2 with ⟨l2, h2e | h2e, hl2⟩
  · simp only [h1e] at hl1; simp only [h2e] at hl2
    exfalso; rw [hnl, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl2
    cases hval : α (litVar gl) <;> cases hsgn : litSign gl <;> simp_all
  · simp only [h1e] at hl1; simp only [h2e] at hl2; simp only [evalLitVal]
    cases hva : α (litVar gl) <;> cases hsa : litSign gl <;>
      cases hvc : α (litVar go) <;> cases hsc : litSign go <;> simp_all
  · simp only [h1e] at hl1; simp only [h2e] at hl2
    rw [hno, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl1
    rw [hnl, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl2
    simp only [evalLitVal]
    cases hva : α (litVar gl) <;> cases hsa : litSign gl <;>
      cases hvc : α (litVar go) <;> cases hsc : litSign go <;> simp_all
  · simp only [h1e] at hl1; simp only [h2e] at hl2
    exfalso; rw [hno, litVar_litNeg, litSign_litNeg, Bool.not_not] at hl1
    cases hval : α (litVar go) <;> cases hsgn : litSign go <;> simp_all

public theorem litEquiv_xor1 {F : CNF Nat} {a b : Nat} (h : LitEquiv F a b) :
    LitEquiv F (a ^^^ 1) (b ^^^ 1) := by
  refine litEquiv_iff_eval.mpr fun α hα => ?_
  have heq := litEquiv_iff_eval.mp h α hα
  rw [show a ^^^ 1 = litNeg a from rfl, show b ^^^ 1 = litNeg b from rfl,
    evalLitVal_litNeg, evalLitVal_litNeg, heq]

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
public abbrev swLshr32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.lshr i32) (a, b, ())
public abbrev swZ32 {rs : List Ty} (a : Arg Val i32) := swL (rs := rs) (OpCode.zext 32 64) (a, ())
public abbrev swTr32 {rs : List Ty} (a : Arg Val i64) := swL (rs := rs) (OpCode.trunc 64 32) (a, ())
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

/-! ## 7. Shared Scratchpad Pointer, Partition-Stack, & Congruence-Repr Helpers -/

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

public theorem sweep_ks_nv_le_kmv {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv : Nat} (hc : SweepConeOk F_cur h vs nv) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat; let ks := kittenStateOfScratch L vs.scratch_buf
    ks.nv.toNat ≤ ks.max_v.toNat ∧ ks.max_v.toNat ≤ L.maxV ∧ ks.max_v.toNat ≤ 8192 ∧
    swpValidEffV L.maxV ks.max_v.toNat := by
  intro L ks
  have h1 := hc.inv.clauses.nv_le
  rw [Proofs.Kitten.kittenSubOf_effV hc.inv.heff] at h1
  exact ⟨h1, hc.inv.heff.2.1, Nat.le_trans hc.inv.heff.2.1 (sweep_maxV_bounds hc.scr_ge).2.1,
    hc.inv.heff⟩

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

public theorem sweep_lvl_ptr_eq {h : FullHdr} {scr : List (BitVec 32)}
    (hge : kittenMinScr ≤ h.scratch_cap.toNat) (hlt : h.scratch_cap.toNat < dimacsBound) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat; let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64 + 128#64 =
      L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oLvl) := by
  intro L ks E
  have hL := sweep_layout_valid hge hlt; have hmv_le : L.maxV ≤ 8192 := (sweep_maxV_bounds hge).2.1
  have ⟨hk64, _⟩ := classes_k6_base_toNat L hL hmv_le
  have hkptr : h.scratch_buf + BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64 =
      L.kPtr h.scratch_buf := by
    unfold KittenLayout.kPtr; have hkb : L.k6Base < 2 ^ 60 := by unfold KittenLayout.k6Base; omega
    have hmul_eq : BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1) * 4#64 =
        BitVec.ofNat 64 (4 * L.k6Base) := BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hk64]; omega)
    rw [hmul_eq]
  rw [hkptr]; rfl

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
  rw [← hkrd.2.2.1, List.getElem?_eq_getElem (hkrd.1 6 (by decide)), Option.getD_some]
  intro h0; exact hne (by rw [hk32, List.getElem?_eq_getElem (hkrd.1 6 (by decide)), h0])

public theorem sweepPartU32Ok_zero (ks_nv max_vars : Nat) (part : List (BitVec 32)) :
    SweepPartU32Ok ks_nv max_vars 0 part :=
  ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
   fun h => absurd h (Nat.lt_irrefl _), fun h => by omega,
   fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

public theorem sweepPartU32Ok_pop3 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hge3 : 3 ≤ part_n)
    (hthird : part_n = 3 ∨ part[part_n - 4]?.getD 0#32 = 0xFFFFFFFF#32) :
    SweepPartU32Ok ks_nv max_vars (part_n - 3) part := by
  have hle := hp.1
  refine ⟨by omega, fun i hi => hp.2.1 i (by omega), fun hpos => ?_, fun hgt i hi hff => ?_,
    fun i hi j hj hne hni hnj => hp.2.2.2.2 i (by omega) j (by omega) hne hni hnj⟩
  · rcases hthird with rfl | hff
    · omega
    · simpa only [show part_n - 3 - 1 = part_n - 4 by omega] using hff
  · exact hp.2.2.2.1 (by omega) i (by omega) hff

public theorem sweepPartU32Ok_replace_drop1 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    {keep : BitVec 32} (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hge4 : 4 ≤ part_n)
    (hthird_ne : part[part_n - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hkeep : keep = part[part_n - 3]?.getD 0#32 ∨ keep = part[part_n - 2]?.getD 0#32)
    (hbd3 : part_n - 3 < part.length) (hbd2 : part_n - 2 < part.length) :
    let part' := (part.set (part_n - 3) keep).set (part_n - 2) 0xFFFFFFFF#32
    SweepPartU32Ok ks_nv max_vars (part_n - 1) part' := by
  intro part'
  have hge2 : 2 < part_n := by omega
  have hlast_ff : part[part_n - 1]?.getD 0#32 = 0xFFFFFFFF#32 := hp.2.2.1 (by omega)
  have hne_m2 : part[part_n - 2]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
    (hp.2.2.2.1 hge2 (part_n - 1) (by omega) hlast_ff).2.1
  have hne_m3 : part[part_n - 3]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
    (hp.2.2.2.1 hge2 (part_n - 1) (by omega) hlast_ff).2.2
  have hkeep_ne : keep ≠ 0xFFFFFFFF#32 := hkeep.elim (· ▸ hne_m3) (· ▸ hne_m2)
  have hkeep_lt : keep.toNat < 2 * ks_nv := by
    rcases hkeep with rfl | rfl
    · exact (hp.2.1 (part_n - 3) (by omega)).elim (fun h => absurd h hne_m3) id
    · exact (hp.2.1 (part_n - 2) (by omega)).elim (fun h => absurd h hne_m2) id
  have hbd2' : part_n - 2 < (part.set (part_n - 3) keep).length := by
    rw [List.length_set]; exact hbd2
  have hget : ∀ k, part'[k]?.getD 0#32 =
      if k = part_n - 2 then 0xFFFFFFFF#32
      else if k = part_n - 3 then keep
      else part[k]?.getD 0#32 := fun k => by
    dsimp only [part']
    by_cases hk2 : k = part_n - 2
    · subst hk2; simp [List.getElem?_set_self hbd2']
    · rw [List.getElem?_set_ne (Ne.symm hk2)]
      by_cases hk3 : k = part_n - 3
      · subst hk3; simp [hk2, List.getElem?_set_self hbd3]
      · simp [hk2, hk3, List.getElem?_set_ne (Ne.symm hk3)]
  have hle := hp.1
  refine ⟨by omega, fun i hi => ?_, fun _ => ?_, fun _ i hi hff => ?_,
    fun i hi j hj hne hni hnj => ?_⟩
  · rw [hget i]; split
    · exact Or.inl rfl
    · split
      · exact Or.inr hkeep_lt
      · exact hp.2.1 i (by omega)
  · rw [show part_n - 1 - 1 = part_n - 2 by omega, hget (part_n - 2)]; simp
  · rw [hget i] at hff
    by_cases hi2 : i = part_n - 2
    · subst hi2
      refine ⟨by omega, ?_, ?_⟩
      · rw [show part_n - 2 - 1 = part_n - 3 by omega, hget (part_n - 3)]
        simp [show part_n - 3 ≠ part_n - 2 by omega, hkeep_ne]
      · rw [show part_n - 2 - 2 = part_n - 4 by omega, hget (part_n - 4)]
        simp [show part_n - 4 ≠ part_n - 2 by omega, show part_n - 4 ≠ part_n - 3 by omega,
          hthird_ne]
    · by_cases hi3 : i = part_n - 3
      · subst hi3; simp [hi2] at hff; exact absurd hff hkeep_ne
      · simp [hi2, hi3] at hff
        have horig := hp.2.2.2.1 hge2 i (by omega) hff
        refine ⟨horig.1, ?_, ?_⟩
        · rw [hget (i - 1)]
          simp [show i - 1 ≠ part_n - 2 by omega, show i - 1 ≠ part_n - 3 by omega, horig.2.1]
        · rw [hget (i - 2)]
          simp [show i - 2 ≠ part_n - 2 by omega, show i - 2 ≠ part_n - 3 by omega, horig.2.2]
  · rw [hget i] at hni ⊢; rw [hget j] at hnj ⊢
    have hi2 : i ≠ part_n - 2 := fun h => by subst h; simp at hni
    have hj2 : j ≠ part_n - 2 := fun h => by subst h; simp at hnj
    simp only [hi2, hj2, ↓reduceIte] at hni hnj ⊢
    by_cases hi3 : i = part_n - 3
    · have hj3 : j ≠ part_n - 3 := fun h => hne (hi3.trans h.symm)
      simp only [hi3, hj3, ↓reduceIte] at hni hnj ⊢
      rcases hkeep with rfl | rfl
      · exact hp.2.2.2.2 (part_n - 3) (by omega) j (by omega) (by omega) hne_m3 hnj
      · exact hp.2.2.2.2 (part_n - 2) (by omega) j (by omega) (by omega) hne_m2 hnj
    · by_cases hj3 : j = part_n - 3
      · simp only [hi3, hj3, ↓reduceIte] at hni hnj ⊢
        rcases hkeep with rfl | rfl
        · exact hp.2.2.2.2 i (by omega) (part_n - 3) (by omega) (by omega) hni hne_m3
        · exact hp.2.2.2.2 i (by omega) (part_n - 2) (by omega) (by omega) hni hne_m2
      · simp only [hi3, hj3, ↓reduceIte] at hni hnj ⊢
        exact hp.2.2.2.2 i (by omega) j (by omega) hne hni hnj

public theorem sweepPartU32Ok_drop_last1 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hge4 : 4 ≤ part_n)
    (hthird_ne : part[part_n - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hbd2 : part_n - 2 < part.length) :
    SweepPartU32Ok ks_nv max_vars (part_n - 1) (part.set (part_n - 2) 0xFFFFFFFF#32) := by
  have hbd3 : part_n - 3 < part.length := by omega
  have hrep := sweepPartU32Ok_replace_drop1 hp hge4 hthird_ne (keep := part[part_n - 3]?.getD 0#32)
    (Or.inl rfl) hbd3 hbd2
  have hset_self : part.set (part_n - 3) (part[part_n - 3]?.getD 0#32) = part := by
    apply List.ext_getElem?; intro k
    by_cases hk : k = part_n - 3
    · subst hk; rw [List.getElem?_set_self hbd3, List.getElem?_eq_getElem hbd3, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hk)]
  simpa only [hset_self] using hrep

public theorem congReprInv_merge_pair {F_cur : List (List Nat)} {nlits : Nat}
    {rp : List (BitVec 32)} {repr_lit elim_lit : BitVec 32}
    (hinv : CongReprInv F_cur nlits rp)
    (heven : nlits % 2 = 0)
    (_hr_lt : repr_lit.toNat < nlits) (he_lt : elim_lit.toNat < nlits)
    (hlt : repr_lit.toNat < elim_lit.toNat)
    (hvar_ne : repr_lit.toNat / 2 ≠ elim_lit.toNat / 2)
    (heq : LitEquiv (cnfOfClauses F_cur) repr_lit.toNat elim_lit.toNat) :
    let rp' := (rp.set elim_lit.toNat repr_lit).set (elim_lit ^^^ 1#32).toNat (repr_lit ^^^ 1#32)
    rp'.length = rp.length ∧ CongReprInv F_cur nlits rp' := by
  intro rp'
  have hlen := hinv.1.1
  have hlen' : rp'.length = rp.length := by simp [rp']
  have hx : ∀ x : Nat, x ^^^ 1 = 2 * (x / 2) + (1 - x % 2) := fun x => by
    have := nat_xor1_lit2 (x / 2) (x % 2) (Nat.mod_lt x (by decide))
    rwa [show 2 * (x / 2) + x % 2 = x by omega] at this
  have he1_lt : (elim_lit ^^^ 1#32).toNat < nlits := by
    rw [bv32_lit_xor1, hx elim_lit.toNat]; omega
  have hr1_le_e1 : (repr_lit ^^^ 1#32).toNat ≤ (elim_lit ^^^ 1#32).toNat := by
    rw [bv32_lit_xor1, bv32_lit_xor1, hx repr_lit.toNat, hx elim_lit.toNat]; omega
  refine ⟨hlen', ⟨by rw [hlen']; exact hlen, fun l hl => ?_⟩, fun l hl => ?_⟩
  · dsimp only [rp']
    by_cases h1 : l = (elim_lit ^^^ 1#32).toNat
    · subst h1; rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
      exact hr1_le_e1
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : l = elim_lit.toNat
      · subst h2; rw [List.getElem?_set_self (by omega), Option.getD_some]; omega
      · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hinv.1.2 l hl
  · dsimp only [rp']
    by_cases h1 : l = (elim_lit ^^^ 1#32).toNat
    · subst h1; rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
      rw [bv32_lit_xor1, bv32_lit_xor1]; exact litEquiv_xor1 (litEquiv_symm heq)
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : l = elim_lit.toNat
      · subst h2; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact litEquiv_symm heq
      · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hinv.2 l hl

public theorem sweepDenseInvW_set_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs) (fl' : List (BitVec 32)) :
    SweepDenseInvW F0 F_cur h (vs.set .flags fl') :=
  sweepDenseInvW_congr hd rfl rfl rfl rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hd.lit_marks_clear

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
