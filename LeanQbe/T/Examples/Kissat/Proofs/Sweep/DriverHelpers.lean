/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared FrameCalc & Domain Helpers for `Proofs.Sweep` Drivers (`Proofs.Sweep.DriverHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap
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
private theorem kittenHwmClean_of_tailEq {L : KittenLayout} {hw : BitVec 32}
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
  · next hj =>
    rw [List.getElem?_drop, List.getElem?_drop]
    exact hpre (1280 + L.maxV + j) (sweep_k6_sub_add_lt hj (Nat.le_refl _))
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
  have hkext : sweepKExt L vs'.scratch_buf = sweepKExt L vs.scratch_buf :=
    sweepKExt_congr_prefix hpre
  have hlt_k6 : ∀ i < nv, 1280 + i < L.k6Base := fun i hi =>
    Nat.add_lt_add_left (sweep_lt_2mul (Nat.lt_of_lt_of_le hi hc.nv_le_maxV)) 1280
  have hlt_ext : ∀ ki < (kittenStateOfScratch L vs.scratch_buf).nv.toNat,
      1280 + kittenMaxVars h.scratch_cap.toNat + ki < L.k6Base := fun ki hki => by
    have h2 : (kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat).effV ≤ L.maxV :=
      (kittenSubOf_effV hc.inv.heff).symm ▸ hc.inv.heff.2.1
    exact sweep_k6_sub_add_lt (Nat.lt_of_lt_of_le hki (Nat.le_trans hc.inv.clauses.nv_le h2))
      (Nat.le_refl _)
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

private theorem k6Base_add32_le (L : KittenLayout) : L.k6Base + 32 ≤ L.scrLen :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 32 _) L.k6Base) (Nat.le_add_right _ L.acap)

private theorem k6_drop_ge32 {L : KittenLayout} {scr : List (BitVec 32)}
    (hlen : scr.length = L.scrLen) : 32 ≤ (scr.drop L.k6Base).length := by
  rw [List.length_drop, hlen, KittenLayout.scrLen, KittenLayout.k6Fixed,
    Nat.add_assoc L.k6Base, Nat.add_sub_cancel_left, Nat.add_assoc]
  exact Nat.le_add_right 32 _

public theorem sweep_scr_k6_read {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (_hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    (∀ idx < 25, L.k6Base + idx < scr.length) ∧
    scr[L.k6Base + 0]?.getD 0#32 = ks.nv ∧
    scr[L.k6Base + 6]?.getD 0#32 = ks.incons ∧ scr[L.k6Base + 11]?.getD 0#32 = ks.ticks ∧
    scr[L.k6Base + 14]?.getD 0#32 = ks.acap ∧ scr[L.k6Base + 18]?.getD 0#32 = ks.status ∧
    scr[L.k6Base + 21]?.getD 0#32 = ks.max_v ∧ scr[L.k6Base + 24]?.getD 0#32 = ks.neq ∧
    ks.max_v = E.mv32 := by
  intro ks E
  have hdrop : ∀ idx : Nat, (scr.drop L.k6Base)[idx]? = scr[L.k6Base + idx]? := fun _ =>
    List.getElem?_drop
  exact ⟨fun idx hi => hlen.symm ▸ Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_trans hi (by decide : 25 < 32)) _) (k6Base_add32_le L),
    (congrArg (·.getD 0#32) (hdrop 0)).symm,
    (congrArg (·.getD 0#32) (hdrop 6)).symm, (congrArg (·.getD 0#32) (hdrop 11)).symm,
    (congrArg (·.getD 0#32) (hdrop 14)).symm, (congrArg (·.getD 0#32) (hdrop 18)).symm,
    (congrArg (·.getD 0#32) (hdrop 21)).symm, (congrArg (·.getD 0#32) (hdrop 24)).symm,
    hinv.clauses.max_v_eq⟩

private theorem drop_set_add {α : Type _} :
    ∀ (a : Nat) (xs : List α) (idx : Nat) (v : α),
      (xs.set (a + idx) v).drop a = (xs.drop a).set idx v
  | 0, xs, idx, v => by simp [Nat.zero_add]
  | _ + 1, [], _, _ => rfl
  | a + 1, _ :: tl, idx, v => by rw [Nat.succ_add]; exact drop_set_add a tl idx v

private theorem drop_set_of_lt {α : Type _} :
    ∀ {idx k : Nat} (xs : List α) (v : α), idx < k → (xs.set idx v).drop k = xs.drop k
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, [], _, _ => rfl
  | 0, _ + 1, _ :: _, _, _ => rfl
  | _ + 1, _ + 1, _ :: tl, v, h => drop_set_of_lt tl v (Nat.lt_of_succ_lt_succ h)

private theorem take_set {α : Type _} :
    ∀ (b : Nat) (xs : List α) (j : Nat) (v : α),
      (xs.set j v).take b = (xs.take b).set j v
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | b + 1, x :: tl, j + 1, v => congrArg (x :: ·) (take_set b tl j v)

private theorem take_set_of_le {α : Type _} :
    ∀ {b j : Nat} (xs : List α) (v : α), b ≤ j → (xs.set j v).take b = xs.take b
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], _, _ => rfl
  | _ + 1, 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, x :: tl, v, h =>
    congrArg (x :: ·) (take_set_of_le tl v (Nat.le_of_succ_le_succ h))

private theorem take_drop_set_ge {α : Type _} (xs : List α) {idx a b : Nat} (v : α)
    (h : a + b ≤ idx) : ((xs.set idx v).drop a).take b = (xs.drop a).take b := by
  rw [← Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right a b) h), drop_set_add,
    take_set_of_le _ _ (Nat.le_sub_of_add_le' h)]

private theorem drop_set_32 {xs : List (BitVec 32)} {idx : Nat} (v : BitVec 32)
    (hidx : idx < 25) (n : Nat) : (xs.set idx v).drop (32 + n) = xs.drop (32 + n) :=
  drop_set_of_lt xs v (Nat.lt_of_lt_of_le hidx (Nat.le_trans (by decide) (Nat.le_add_right 32 n)))

private theorem kittenStateOfScratch_set_k6Hdr {L : KittenLayout} {scr : List (BitVec 32)}
    (hlen : scr.length = L.scrLen) {idx : Nat} (hne21 : idx ≠ 21) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    let scr' := scr.set (L.k6Base + idx) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenSubOfSlab L (scr'.drop L.k6Base) = E ∧
    kittenStateOfScratch L scr' = KittenState.ofSlabAt E ((scr.drop L.k6Base).set idx v) := by
  intro ks E scr'
  have hdrop : scr'.drop L.k6Base = (scr.drop L.k6Base).set idx v :=
    drop_set_add L.k6Base scr idx v
  have hsub : kittenSubOfSlab L (scr'.drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hdrop, List.getElem?_set_ne hne21]; rfl
  exact ⟨List.length_set.trans hlen,
    fun i hi => List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))),
    hsub, by unfold kittenStateOfScratch KittenState.ofSlab; rw [hsub, hdrop]⟩

private theorem kittenStateOfScratch_set_nassump {L : KittenLayout} {scr : List (BitVec 32)}
    (hlen : scr.length = L.scrLen) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let scr' := scr.set (L.k6Base + 15) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with nassump := v } := by
  intro ks scr'
  have hlt : 15 < (scr.drop L.k6Base).length := Nat.lt_of_lt_of_le (by decide) (k6_drop_ge32 hlen)
  obtain ⟨hlen', hpre, _, hof⟩ := kittenStateOfScratch_set_k6Hdr hlen (idx := 15) (by decide) v
  refine ⟨hlen', hpre, ?_⟩; rw [hof]; dsimp only [ks, kittenStateOfScratch, KittenState.ofSlab]
  let xs := scr.drop L.k6Base
  let E := kittenSubOfSlab L xs
  let t (j : Nat) (h : 15 ≠ j := by decide) : (xs.set 15 v)[j]? = xs[j]? := List.getElem?_set_ne h
  change KittenState.ofSlabAt E (xs.set 15 v) = { KittenState.ofSlabAt E xs with nassump := v }
  unfold KittenState.ofSlabAt; rw [List.getElem?_set_self hlt]
  simp only [Option.getD_some, t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10, t 11, t 12,
    t 13, t 14, t 16, t 17, t 18, t 19, t 20, t 21, t 22, t 23, t 24,
    KittenSub.oArena, KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff,
    KittenSub.oWLink, KittenSub.oKl, KittenSub.oWHead, KittenSub.oVals, KittenSub.oAssump,
    KittenSub.oAna, KittenSub.oFlags, KittenSub.oTrl, KittenSub.oQStamp, KittenSub.oQNext,
    KittenSub.oQPrev, KittenSub.oRsn, KittenSub.oLvl, Nat.add_assoc,
    drop_set_of_lt xs v (by decide : 15 < 25), drop_set_of_lt xs v (by decide : 15 < 32),
    drop_set_32 (xs := xs) v (by decide : 15 < 25)]

public theorem kittenStateOfScratch_set_neq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {scr : List (BitVec 32)} (_hL : L.Valid) (hlen : scr.length = L.scrLen)
    (_hinv : KittenInv L P (kittenStateOfScratch L scr)) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr; let scr' := scr.set (L.k6Base + 24) v
    scr'.length = L.scrLen ∧ (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with neq := v } := by
  intro ks scr'
  have hlt : 24 < (scr.drop L.k6Base).length := Nat.lt_of_lt_of_le (by decide) (k6_drop_ge32 hlen)
  obtain ⟨hlen', hpre, _, hof⟩ := kittenStateOfScratch_set_k6Hdr hlen (idx := 24) (by decide) v
  refine ⟨hlen', hpre, ?_⟩; rw [hof]; dsimp only [ks, kittenStateOfScratch, KittenState.ofSlab]
  let xs := scr.drop L.k6Base
  let E := kittenSubOfSlab L xs
  let d (j : Nat) (h : 24 ≠ j := by decide) : (xs.set 24 v)[j]? = xs[j]? := List.getElem?_set_ne h
  change KittenState.ofSlabAt E (xs.set 24 v) = { KittenState.ofSlabAt E xs with neq := v }
  unfold KittenState.ofSlabAt; rw [List.getElem?_set_self hlt]
  simp only [Option.getD_some, d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8, d 9, d 10, d 11, d 12,
    d 13, d 14, d 15, d 16, d 17, d 18, d 19, d 20, d 21, d 22, d 23,
    KittenSub.oArena, KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff,
    KittenSub.oWLink, KittenSub.oKl, KittenSub.oWHead, KittenSub.oVals, KittenSub.oAssump,
    KittenSub.oAna, KittenSub.oFlags, KittenSub.oTrl, KittenSub.oQStamp, KittenSub.oQNext,
    KittenSub.oQPrev, KittenSub.oRsn, KittenSub.oLvl, Nat.add_assoc,
    drop_set_of_lt xs v (by decide : 24 < 25), drop_set_of_lt xs v (by decide : 24 < 32),
    drop_set_32 (xs := xs) v (by decide : 24 < 25)]

private theorem assump_before (E : KittenSub) (xs : List (BitVec 32)) {j : Nat}
    (v : BitVec 32) (c : Nat) (hc : c + 1 ≤ 9 := by decide) :
    (((xs.set (E.oAssump + j) v).drop (32 + c * E.effV)).take E.effV) =
      ((xs.drop (32 + c * E.effV)).take E.effV) :=
  take_drop_set_ge xs v (Nat.le_trans
    (by rw [Nat.add_assoc, ← Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) 32)
    (Nat.le_add_right E.oAssump j))

private theorem kittenStateOfScratch_set_assump {L : KittenLayout} {scr : List (BitVec 32)}
    (hlen : scr.length = L.scrLen) {j : Nat}
    (hj : j < (kittenSubOf L (kittenStateOfScratch L scr).max_v.toNat).effV) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    let scr' := scr.set (L.k6Base + (E.oAssump + j)) v
    scr'.length = L.scrLen ∧
    (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = { ks with assump := ks.assump.set j v } := by
  intro ks E scr'
  change j < E.effV at hj
  have hge32 : 32 ≤ E.oAssump + j :=
    Nat.le_trans (Nat.le_add_right 32 _) (Nat.le_add_right E.oAssump j)
  obtain ⟨hlen', hpre, _, hof⟩ := kittenStateOfScratch_set_k6Hdr hlen (idx := E.oAssump + j)
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 21 < 32) hge32)) v
  refine ⟨hlen', hpre, ?_⟩
  rw [hof]; dsimp only [ks]
  let xs := scr.drop L.k6Base
  change KittenState.ofSlabAt E (xs.set (E.oAssump + j) v) =
    { KittenState.ofSlabAt E xs with assump := (KittenState.ofSlabAt E xs).assump.set j v }
  have h_hdr : ∀ k < 25, (xs.set (E.oAssump + j) v)[k]? = xs[k]? := fun k hk =>
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hk (by decide)) hge32))
  have hass_eq : (((xs.set (E.oAssump + j) v).drop E.oAssump).take E.effV) =
      ((xs.drop E.oAssump).take E.effV).set j v := by rw [drop_set_add, take_set]
  have h_lt_vals : E.oAssump + j < E.oVals := by
    unfold KittenSub.oAssump KittenSub.oVals
    rw [show 10 * E.effV = 9 * E.effV + E.effV by
      rw [show (10 : Nat) = 9 + 1 from rfl, Nat.add_mul, Nat.one_mul], ← Nat.add_assoc]
    exact Nat.add_lt_add_left hj _
  have hd_ge : ∀ {a : Nat}, E.oVals ≤ a → (xs.set (E.oAssump + j) v).drop a = xs.drop a :=
    fun ha => drop_set_of_lt xs v (Nat.lt_of_lt_of_le h_lt_vals ha)
  have hv1 : E.oVals ≤ E.oWHead := Nat.le_add_right _ _
  have hv2 : E.oVals ≤ E.oWLink := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) 32) (Nat.le_add_right _ _)
  have hv3 : E.oVals ≤ E.oClOff := Nat.le_trans hv2 (Nat.le_add_right _ _)
  have hv4 : E.oVals ≤ E.oClSz := Nat.le_trans hv3 (Nat.le_add_right _ _)
  have hv5 : E.oVals ≤ E.oWTail := Nat.le_trans hv4 (Nat.le_add_right _ _)
  have hv6 : E.oVals ≤ E.oUnits := Nat.le_trans hv5 (Nat.le_add_right _ _)
  have hv7 : E.oVals ≤ E.oArena := Nat.le_trans hv5 (Nat.le_add_right _ _)
  let h (k : Nat) (hk : k < 25 := by decide) := h_hdr k hk
  have h0_lvl : 32 + 0 * E.effV = E.oLvl := by simp [KittenSub.oLvl]
  unfold KittenState.ofSlabAt
  simp only [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14, h 15,
    h 16, h 17, h 18, h 19, h 20, h 21, h 22, h 23, h 24, hass_eq,
    take_drop_set_ge xs v (a := 25) (b := 7) hge32,
    h0_lvl ▸ assump_before E xs v 0,
    show E.oRsn = 32 + 1 * E.effV by simp [KittenSub.oRsn],
    assump_before E xs v 1, assump_before E xs v 2, assump_before E xs v 3, assump_before E xs v 4,
    assump_before E xs v 5, assump_before E xs v 6, assump_before E xs v 7, assump_before E xs v 8,
    KittenSub.oQPrev, KittenSub.oQNext, KittenSub.oQStamp, KittenSub.oTrl, KittenSub.oFlags,
    KittenSub.oAna, KittenSub.oKl,
    hd_ge (Nat.le_refl E.oVals), hd_ge hv1, hd_ge hv2, hd_ge hv3, hd_ge hv4, hd_ge hv5, hd_ge hv6,
    hd_ge hv7]

/-! ## 3. `KittenInv` Update Helpers (`ticks`, `nassump`, `assump`, `neq`) -/

public theorem kittenInv_set_neq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (v : BitVec 32) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with neq := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem kittenTailEq_refl {L : KittenLayout} (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem kittenInv_set_assump1 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {a0 : BitVec 32} (ha0 : a0.toNat < 2 * ks.nv.toNat)
    (hinv : KittenInv L P ks) :
    let ks' := { ks with nassump := 1#32, assump := ks.assump.set 0 a0 }
    KittenInv L P ks' ∧ ks'.nv = ks.nv ∧ kittenTailEq L ks ks' ∧
    kittenAssumpLits ks' = [a0.toNat] ∧ ks'.neq = ks.neq := by
  intro ks'; have hcl := hinv.clauses
  have heff : 256 ≤ (kittenSubOf L ks.max_v.toNat).effV :=
    (kittenSubOf_effV hinv.heff).symm ▸ hinv.heff.1
  have ha0_lt : 0 < ks.assump.length :=
    hinv.shapes.assump_len.symm ▸ Nat.lt_of_lt_of_le (by decide) heff
  refine ⟨⟨hinv.heff,
    { hinv.shapes with assump_len := List.length_set.trans hinv.shapes.assump_len },
    { hcl with
      nassump_le := Nat.le_trans (by decide : (1#32 : BitVec 32).toNat ≤ 256) heff
      assump_ok := fun i hi => by
        rcases Nat.lt_one_iff.mp hi with rfl
        rw [List.getElem?_set_self ha0_lt, Option.getD_some]; exact ha0 },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, rfl,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
  unfold kittenAssumpLits; dsimp only [ks']
  cases h : ks.assump with | nil => simp [h] at ha0_lt | cons x xs => simp [List.set, List.take]

private theorem kittenInv_set_assump2 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {a0 a1 : BitVec 32}
    (ha0 : a0.toNat < 2 * ks.nv.toNat) (ha1 : a1.toNat < 2 * ks.nv.toNat)
    (hinv : KittenInv L P ks) :
    let ks' := { ks with nassump := 2#32, assump := (ks.assump.set 0 a0).set 1 a1 }
    KittenInv L P ks' ∧ ks'.nv = ks.nv ∧ kittenTailEq L ks ks' ∧
    kittenAssumpLits ks' = [a0.toNat, a1.toNat] ∧ ks'.neq = ks.neq := by
  intro ks'; have hcl := hinv.clauses
  have heff : 256 ≤ (kittenSubOf L ks.max_v.toNat).effV :=
    (kittenSubOf_effV hinv.heff).symm ▸ hinv.heff.1
  have ha1_lt : 1 < ks.assump.length :=
    hinv.shapes.assump_len.symm ▸ Nat.lt_of_lt_of_le (by decide) heff
  refine ⟨⟨hinv.heff, { hinv.shapes with
      assump_len := by dsimp only [ks']; simp [List.length_set, hinv.shapes.assump_len] },
    { hcl with
      nassump_le := Nat.le_trans (by decide : (2#32 : BitVec 32).toNat ≤ 256) heff
      assump_ok := fun i hi => by
        dsimp only [ks'] at hi ⊢
        match i, (hi : _ < 2) with
        | 0, _ =>
          rw [List.getElem?_set_ne (by decide),
            List.getElem?_set_self (Nat.lt_trans Nat.zero_lt_one ha1_lt), Option.getD_some]
          exact ha0
        | 1, _ =>
          rw [List.getElem?_set_self (by simp [ha1_lt]), Option.getD_some]; exact ha1 },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩, rfl,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, rfl⟩
  unfold kittenAssumpLits; dsimp only [ks']
  cases h : ks.assump with
  | nil => simp [h] at ha1_lt
  | cons _ tl0 =>
    cases tl0 with | nil => simp [h] at ha1_lt | cons _ _ => simp [List.set, List.take]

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
  have ⟨hlen1, hpre1, hks1⟩ := kittenStateOfScratch_set_nassump (L := L) (scr := scr)
    (hlen.trans hL_scr.symm) 1#32
  have hmv1 : (kittenStateOfScratch L scr1).max_v = (kittenStateOfScratch L scr).max_v := by
    dsimp only [scr1]; rw [hks1]
  have h0_lt : 0 < (kittenSubOf L (kittenStateOfScratch L scr1).max_v.toNat).effV :=
    hmv1.symm ▸ Nat.lt_of_lt_of_le (by decide) (kittenSubOf_valid hL _).2.1
  have ⟨hlen2, hpre2, hks2⟩ := kittenStateOfScratch_set_assump (L := L) (scr := scr1) hlen1
    (j := 0) h0_lt a0
  have hks2' : kittenStateOfScratch L scr2 =
      { kittenStateOfScratch L scr with
        nassump := 1#32, assump := (kittenStateOfScratch L scr).assump.set 0 a0 } := by
    dsimp only [scr2, E]; rw [← hmv1, ← Nat.add_zero (kittenSubOf L _).oAssump, hks2, hks1]
  obtain ⟨hinv2, _, htail2, hass2, _⟩ := kittenInv_set_assump1 ha0 hinv
  exact ⟨by simp only [scr2, scr1, List.length_set, hlen],
    fun i hi => by
      dsimp only [scr2, E]
      rw [← hmv1, ← Nat.add_zero (kittenSubOf L _).oAssump, hpre2 i hi, hpre1 i hi],
    hks2' ▸ hinv2, by rw [hks2'], by rw [hks2'], by rw [hks2'], hks2' ▸ hass2,
    sweepHwmOk_of_tailEq hhwm rfl (hks2' ▸ htail2) (by rw [hks2'])⟩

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
  have hE_min : 256 ≤ E.effV := (kittenSubOf_valid hL _).2.1
  have ⟨hlen1, hpre1, hks1⟩ := kittenStateOfScratch_set_nassump (L := L) (scr := scr)
    (hlen.trans hL_scr.symm) 2#32
  have hmv1 : (kittenStateOfScratch L scr1).max_v = (kittenStateOfScratch L scr).max_v := by
    dsimp only [scr1]; rw [hks1]
  have h0_lt : 0 < (kittenSubOf L (kittenStateOfScratch L scr1).max_v.toNat).effV :=
    hmv1.symm ▸ Nat.lt_of_lt_of_le (by decide) hE_min
  have ⟨_, hpre2, hks2⟩ := kittenStateOfScratch_set_assump (L := L) (scr := scr1) hlen1
    (j := 0) h0_lt a0
  have hlen2' : scr2.length = L.scrLen :=
    List.length_set.trans (List.length_set.trans (hlen.trans hL_scr.symm))
  have hks2' : kittenStateOfScratch L scr2 =
      { kittenStateOfScratch L scr with
        nassump := 2#32, assump := (kittenStateOfScratch L scr).assump.set 0 a0 } := by
    dsimp only [scr2, E]; rw [← hmv1, ← Nat.add_zero (kittenSubOf L _).oAssump, hks2, hks1]
  have hmv2 : (kittenStateOfScratch L scr2).max_v = (kittenStateOfScratch L scr).max_v := by
    rw [hks2']
  have h1_lt : 1 < (kittenSubOf L (kittenStateOfScratch L scr2).max_v.toNat).effV :=
    hmv2.symm ▸ Nat.lt_of_lt_of_le (by decide) hE_min
  have ⟨_, hpre3, hks3⟩ := kittenStateOfScratch_set_assump (L := L) (scr := scr2) hlen2'
    (j := 1) h1_lt a1
  have hks3' : kittenStateOfScratch L scr3 =
      { kittenStateOfScratch L scr with
        nassump := 2#32, assump := ((kittenStateOfScratch L scr).assump.set 0 a0).set 1 a1 } := by
    dsimp only [scr3, E]; rw [← hmv2, hks3, hks2']
  obtain ⟨hinv3, _, htail3, hass3, _⟩ := kittenInv_set_assump2 ha0 ha1 hinv
  exact ⟨by simp only [scr3, scr2, scr1, List.length_set, hlen],
    fun i hi => by
      dsimp only [scr3, E]; rw [← hmv2, hpre3 i hi]
      dsimp only [scr2, E]; rw [← hmv1, ← Nat.add_zero (kittenSubOf L _).oAssump, hpre2 i hi]
      exact hpre1 i hi,
    hks3' ▸ hinv3, by rw [hks3'], by rw [hks3'], by rw [hks3'], hks3' ▸ hass3,
    sweepHwmOk_of_tailEq hhwm rfl (hks3' ▸ htail3) (by rw [hks3'])⟩

/-! ## 4. Cone Model-Set Unsat, Entailment, & Alignment Helpers -/

public theorem coneModelSet_unsat_of_empty {F_cur : List (List Nat)} {ws1 : List (BitVec 32)}
    {nv : Nat} (h : ∀ β, ¬ ConeModelSet F_cur ws1 nv β) : (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat]; intro α hα
  exact h (fun i => α (ws1[i]?.getD 0#32).toNat) ⟨α, hα, fun _ _ => rfl⟩

private theorem mul2_add_mod2 (x a : Nat) :
    (2 * x + a % 2) / 2 = x ∧ (2 * x + a % 2) % 2 = a % 2 := by
  have hm : a % 2 < 2 := Nat.mod_lt a Nat.zero_lt_two
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.div_eq_of_lt hm, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  exact ⟨rfl, rfl⟩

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
  have hm := mul2_add_mod2 (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat (a ^^^ 1)
  refine ⟨2 * (ws1[(a ^^^ 1) / 2]?.getD 0#32).toNat + (a ^^^ 1) % 2, List.mem_singleton.mpr rfl, ?_⟩
  unfold litVar litSign at hls ⊢; simpa only [hm.1, hm.2] using hls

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
  · have hm := mul2_add_mod2 (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat (a0 ^^^ 1)
    refine ⟨2 * (ws1[(a0 ^^^ 1) / 2]?.getD 0#32).toNat + (a0 ^^^ 1) % 2, List.mem_cons_self .., ?_⟩
    unfold litVar litSign at hxs ⊢; simpa only [hm.1, hm.2] using hxs
  · have hm := mul2_add_mod2 (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat (a1 ^^^ 1)
    refine ⟨2 * (ws1[(a1 ^^^ 1) / 2]?.getD 0#32).toNat + (a1 ^^^ 1) % 2,
      List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    unfold litVar litSign at hxs ⊢; simpa only [hm.1, hm.2] using hxs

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
  fperm [kittenMem]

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
  fperm [kittenMem]

public theorem sweepEqBufOk_push {F_cur : List (List Nat)} {cv neq : Nat}
    {ws2 : List (BitVec 32)} {la lc : BitVec 32}
    (hok : SweepEqBufOk F_cur cv ws2 neq) (hlt : neq < cv)
    (hbd0 : 2 * neq < ws2.length) (hbd1 : 2 * neq + 1 < ws2.length)
    (hla : la.toNat < 2 * cv) (hlc : lc.toNat < 2 * cv)
    (heq : LitEquiv (cnfOfClauses F_cur) la.toNat lc.toNat) :
    SweepEqBufOk F_cur cv ((ws2.set (2 * neq) la).set (2 * neq + 1) lc) (neq + 1) := by
  refine ⟨hlt, fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
  · have h20 : 2 * i < 2 * neq := Nat.mul_lt_mul_of_pos_left hi' Nat.zero_lt_two
    have h21 : 2 * i + 1 < 2 * neq := sweep_2mul_lt_of_lt hi' 1 (by decide)
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt h20)),
      List.getElem?_set_ne (Nat.ne_of_gt h20),
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt h21)),
      List.getElem?_set_ne (Nat.ne_of_gt h21)]
    exact hok.2 i hi'
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem?_set_self hbd0,
      Option.getD_some, List.getElem?_set_self (by simp [List.length_set]; exact hbd1),
      Option.getD_some]
    exact ⟨hla, hlc, heq⟩

/-! ## 5. BitVec Literal Arithmetic & Equivalence Helpers -/

public theorem bv32_shl1_or_bit (i b : BitVec 32) (hi : i.toNat < 2 ^ 30) (hb : b.toNat < 2) :
    ((i <<< 1#32) ||| b : BitVec 32).toNat = 2 * i.toNat + b.toNat := by
  have hsh : (i <<< 1#32 : BitVec 32).toNat = 2 * i.toNat := by
    rw [show (i <<< 1#32 : BitVec 32) = i <<< 1 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi Nat.zero_lt_two) (by decide))]
  rw [BitVec.toNat_or, hsh]
  match hb_eq : b.toNat, hb with
  | 0, _ => rw [Nat.or_zero, Nat.add_zero]
  | 1, _ =>
    apply Nat.eq_of_testBit_eq; intro k; rcases k with _ | k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * i.toNat + 1) / 2 = i.toNat := (mul2_add_mod2 i.toNat 1).1
      simp [hd]

public theorem bv32_shl1_0 {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x <<< 1 : BitVec 32).toNat = 2 * x.toNat := by
  change (x <<< 1#32 : BitVec 32).toNat = 2 * x.toNat
  have h := bv32_shl1_or_bit x 0#32 hx (by decide)
  rwa [BitVec.or_zero, show (0#32 : BitVec 32).toNat = 0 from rfl] at h

public theorem bv32_lit_xor1 (l : BitVec 32) : (l ^^^ 1#32 : BitVec 32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]

public theorem nat_xor1_lit2 (x b : Nat) (hb : b < 2) : (2 * x + b) ^^^ 1 = 2 * x + (1 - b) := by
  have hd : (2 * x + 1) / 2 = x := (mul2_add_mod2 x 1).1
  match b, hb with
  | 0, _ | 1, _ =>
    exact Nat.eq_of_testBit_eq fun k => by
      rcases k with _ | k
      · simp [Nat.testBit_zero]
      · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]; simp [hd]

public theorem litEquiv_of_bin_entails {F_cur : List (List Nat)} {gl go : Nat}
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl, go ^^^ 1]))
    (h2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl ^^^ 1, go])) :
    LitEquiv (cnfOfClauses F_cur) gl go :=
  ⟨h2, h1⟩

public theorem litEquiv_xor1 {F : CNF Nat} {a b : Nat} (h : LitEquiv F a b) :
    LitEquiv F (a ^^^ 1) (b ^^^ 1) :=
  litEquiv_neg h

/-! ## 6. Shared C0 AST Builder Shorthands -/

public noncomputable abbrev swL
    {rs : List Ty} {ts out : List Ty} (op : OpCode ts out) (args : Tup (Arg Val) ts)
    (k : Tup Val out → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := ts, code := op, args := args } k
public noncomputable abbrev swA64 {rs : List Ty} (a b : Arg Val i64) :=
  swL (rs := rs) (OpCode.add i64) (a, b, ())
public noncomputable abbrev swM64 {rs : List Ty} (a b : Arg Val i64) :=
  swL (rs := rs) (OpCode.mul i64) (a, b, ())
public noncomputable abbrev swN64 {rs : List Ty} (a b : Arg Val i64) :=
  swL (rs := rs) (OpCode.and i64) (a, b, ())
public noncomputable abbrev swA32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.add i32) (a, b, ())
public noncomputable abbrev swS32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.sub i32) (a, b, ())
public noncomputable abbrev swO32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.or i32) (a, b, ())
public noncomputable abbrev swN32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.and i32) (a, b, ())
public noncomputable abbrev swX32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.xor i32) (a, b, ())
public noncomputable abbrev swShl32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.shl i32) (a, b, ())
public noncomputable abbrev swLshr32 {rs : List Ty} (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.lshr i32) (a, b, ())
public noncomputable abbrev swZ32 {rs : List Ty} (a : Arg Val i32) :=
  swL (rs := rs) (OpCode.zext 32 64) (a, ())
public noncomputable abbrev swTr8 {rs : List Ty} (a : Arg Val i32) :=
  swL (rs := rs) (OpCode.trunc 32 8) (a, ())
public noncomputable abbrev swSx8 {rs : List Ty} (a : Arg Val i8) :=
  swL (rs := rs) (OpCode.sext 8 32) (a, ())
public noncomputable abbrev swC32 {rs : List Ty} (c : CmpOp) (a b : Arg Val i32) :=
  swL (rs := rs) (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())
public noncomputable abbrev swC64 {rs : List Ty} (c : CmpOp) (a b : Arg Val i64) :=
  swL (rs := rs) (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())
public noncomputable abbrev swNot32 {rs : List Ty} (a : Arg Val i32) :=
  swL (rs := rs) (OpCode.not i32) (a, ())
public noncomputable abbrev swSext32 {rs : List Ty} (a : Arg Val i32) :=
  swL (rs := rs) (OpCode.sext 32 64) (a, ())
public noncomputable abbrev swOff4 {rs : List Ty} (b : Arg Val i64) (i : Arg Val i32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  swZ32 i fun p => swM64 (Arg.var p.1) (Arg.imm 4) fun p => swA64 b (Arg.var p.1) k
public noncomputable abbrev swLoad32 {rs : List Ty} (b : Arg Val i64) (i : Arg Val i32)
    (k : Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  swOff4 b i fun p => Expr.load i32 (Arg.var p.1) k

/-! ## 7. Shared Scratchpad Pointer, Partition-Stack, & Congruence-Repr Helpers -/

public theorem classes_k6_base_toNat (L : KittenLayout) (hL : L.Valid) (hmax : L.maxV ≤ 8192) :
    (BitVec.setWidth 64 (1280#32 + L.mv32 <<< 1)).toNat = L.k6Base ∧
    (1280#32 + L.mv32 <<< 1 : BitVec 32).toNat = L.k6Base := by
  have hmv := Proofs.Kitten.kittenLayout_mv32_toNat hL
  have h2m : 2 * L.maxV ≤ 2 * 8192 := Nat.mul_le_mul_left 2 hmax
  have hsh : (L.mv32 <<< 1 : BitVec 32).toNat = 2 * L.maxV := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, hmv, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2m (by decide))]
  have hk32 : 1280 + 2 * L.maxV < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left h2m 1280) (by decide)
  have h32 : (1280#32 + L.mv32 <<< 1 : BitVec 32).toNat = L.k6Base := by
    unfold KittenLayout.k6Base
    rw [BitVec.toNat_add, show (1280#32 : BitVec 32).toNat = 1280 from rfl, hsh,
      Nat.mod_eq_of_lt hk32]
  exact ⟨by rw [BitVec.toNat_setWidth, h32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide)),
    h32⟩

public theorem classes_k6_scr_le (h : FullHdr) (len nv : Nat)
    (hge : kittenMinScr ≤ h.scratch_cap.toNat) (_hlt : h.scratch_cap.toNat < dimacsBound)
    (hlen : len = h.scratch_cap.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    1280 + 2 * L.maxV + 32 ≤ len ∧ (nv ≤ L.maxV → L.phtMerged + nv ≤ L.k6Base) := by
  intro L; have hs : L.scrLen = h.scratch_cap.toNat := sweep_layout_scrLen hge
  refine ⟨hlen.symm ▸ hs ▸ k6Base_add32_le L, fun hnv => ?_⟩
  unfold KittenLayout.phtMerged KittenLayout.k6Base
  rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.add_le_add_left hnv _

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

public theorem sweepPartU32Ok_zero (ks_nv max_vars : Nat) (part : List (BitVec 32)) :
    SweepPartU32Ok ks_nv max_vars 0 part :=
  ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
   fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (by decide),
   fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

public theorem sweepPartU32Ok_pop3 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (_hge3 : 3 ≤ part_n)
    (hthird : part_n = 3 ∨ part[part_n - 4]?.getD 0#32 = 0xFFFFFFFF#32) :
    SweepPartU32Ok ks_nv max_vars (part_n - 3) part := by
  have hsub : part_n - 3 ≤ part_n := Nat.sub_le part_n 3
  refine ⟨Nat.le_trans hsub hp.1, fun i hi => hp.2.1 i (Nat.lt_of_lt_of_le hi hsub),
    fun hpos => ?_, fun hgt i hi hff =>
      hp.2.2.2.1 (Nat.lt_of_lt_of_le hgt hsub) i (Nat.lt_of_lt_of_le hi hsub) hff,
    fun i hi j hj hne hni hnj =>
      hp.2.2.2.2 i (Nat.lt_of_lt_of_le hi hsub) j (Nat.lt_of_lt_of_le hj hsub) hne hni hnj⟩
  rcases hthird with rfl | hff
  · exact absurd hpos (by decide)
  · rwa [Nat.sub_sub]

public theorem sweepPartU32Ok_replace_drop1 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    {keep : BitVec 32} (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hge4 : 4 ≤ part_n)
    (hthird_ne : part[part_n - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hkeep : keep = part[part_n - 3]?.getD 0#32 ∨ keep = part[part_n - 2]?.getD 0#32)
    (hbd3 : part_n - 3 < part.length) (hbd2 : part_n - 2 < part.length) :
    let part' := (part.set (part_n - 3) keep).set (part_n - 2) 0xFFFFFFFF#32
    SweepPartU32Ok ks_nv max_vars (part_n - 1) part' := by
  obtain ⟨m, rfl⟩ : ∃ m, part_n = m + 4 := ⟨part_n - 4, (Nat.sub_add_cancel hge4).symm⟩
  intro part'
  have hge2 : 2 < m + 4 := Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_add_left 4 m)
  have hm3_lt : m + 3 < m + 4 := Nat.lt_succ_self (m + 3)
  have hm2_lt : m + 2 < m + 4 := Nat.lt_trans (Nat.lt_succ_self _) hm3_lt
  have hm1_lt : m + 1 < m + 4 := Nat.lt_trans (Nat.lt_succ_self _) hm2_lt
  have hlast_ff : part[m + 3]?.getD 0#32 = 0xFFFFFFFF#32 :=
    hp.2.2.1 (Nat.lt_trans (by decide) hge2)
  have hne_m2 : part[m + 2]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
    (hp.2.2.2.1 hge2 (m + 3) hm3_lt hlast_ff).2.1
  have hne_m3 : part[m + 1]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
    (hp.2.2.2.1 hge2 (m + 3) hm3_lt hlast_ff).2.2
  have hkeep_ne : keep ≠ 0xFFFFFFFF#32 := hkeep.elim (· ▸ hne_m3) (· ▸ hne_m2)
  have hkeep_lt : keep.toNat < 2 * ks_nv := by
    rcases hkeep with rfl | rfl
    · exact (hp.2.1 (m + 1) hm1_lt).elim (absurd · hne_m3) id
    · exact (hp.2.1 (m + 2) hm2_lt).elim (absurd · hne_m2) id
  have hbd2' : m + 2 < (part.set (m + 1) keep).length := List.length_set.symm ▸ hbd2
  change part[m]?.getD 0#32 ≠ 0xFFFFFFFF#32 at hthird_ne
  change m + 1 < part.length at hbd3
  have hget : ∀ k, part'[k]?.getD 0#32 =
      if k = m + 2 then 0xFFFFFFFF#32 else if k = m + 1 then keep else part[k]?.getD 0#32 :=
    fun k => by
      change ((part.set (m + 1) keep).set (m + 2) 0xFFFFFFFF#32)[k]?.getD 0#32 = _
      by_cases hk2 : k = m + 2
      · subst hk2; simp [List.getElem?_set_self hbd2']
      · rw [List.getElem?_set_ne (Ne.symm hk2)]
        by_cases hk3 : k = m + 1
        · subst hk3; simp [List.getElem?_set_self hbd3]
        · simp [hk2, hk3, List.getElem?_set_ne (Ne.symm hk3)]
  refine ⟨Nat.le_trans (Nat.le_of_lt hm3_lt) hp.1, fun i hi => ?_, fun _ => ?_,
    fun _ i hi hff => ?_, fun i hi j hj hne hni hnj => ?_⟩
  · rw [hget i]; split
    · exact Or.inl rfl
    · split
      · exact Or.inr hkeep_lt
      · exact hp.2.1 i (Nat.lt_trans hi hm3_lt)
  · change part'[m + 2]?.getD 0#32 = _; rw [hget (m + 2)]; simp
  · rw [hget i] at hff
    by_cases hi2 : i = m + 2
    · subst hi2
      refine ⟨Nat.le_add_left 2 m, ?_, ?_⟩
      · change part'[m + 1]?.getD 0#32 ≠ _; rw [hget (m + 1)]; simp [hkeep_ne]
      · change part'[m]?.getD 0#32 ≠ _; rw [hget m]; simp [hthird_ne]
    · by_cases hi3 : i = m + 1
      · subst hi3; simp at hff; exact absurd hff hkeep_ne
      · simp [hi2, hi3] at hff
        have him : i ≤ m := Nat.le_of_lt_succ
          (sweep_lt_of_lt_succ_ne (sweep_lt_of_lt_succ_ne hi hi2) hi3)
        have hlt1 : ∀ k, k ≤ i → k ≠ m + 2 ∧ k ≠ m + 1 := fun k hk =>
          ⟨Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hk him)
            (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self _))),
           Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hk him) (Nat.lt_succ_self m))⟩
        have horig := hp.2.2.2.1 hge2 i (Nat.lt_trans hi hm3_lt) hff
        have sd1 := hlt1 (i - 1) (Nat.sub_le i 1)
        have sd2 := hlt1 (i - 2) (Nat.sub_le i 2)
        refine ⟨horig.1, ?_, ?_⟩
        · rw [hget (i - 1)]; simp [sd1.1, sd1.2, horig.2.1]
        · rw [hget (i - 2)]; simp [sd2.1, sd2.2, horig.2.2]
  · rw [hget i] at hni ⊢; rw [hget j] at hnj ⊢
    have hi2 : i ≠ m + 2 := fun h => by subst h; simp at hni
    have hj2 : j ≠ m + 2 := fun h => by subst h; simp at hnj
    simp only [hi2, hj2, ↓reduceIte] at hni hnj ⊢
    by_cases hi3 : i = m + 1
    · have hj3 : j ≠ m + 1 := fun h => hne (hi3.trans h.symm)
      have hjm : j < m + 1 := sweep_lt_of_lt_succ_ne (sweep_lt_of_lt_succ_ne hj hj2) hj3
      simp only [hi3, hj3, ↓reduceIte] at hni hnj ⊢
      rcases hkeep with rfl | rfl
      · exact hp.2.2.2.2 (m + 1) hm1_lt j (Nat.lt_trans hj hm3_lt) (Nat.ne_of_gt hjm) hne_m3 hnj
      · exact hp.2.2.2.2 (m + 2) hm2_lt j (Nat.lt_trans hj hm3_lt)
          (Nat.ne_of_gt (Nat.lt_trans hjm (Nat.lt_succ_self _))) hne_m2 hnj
    · by_cases hj3 : j = m + 1
      · have him : i < m + 1 := sweep_lt_of_lt_succ_ne (sweep_lt_of_lt_succ_ne hi hi2) hi3
        simp only [hi3, hj3, ↓reduceIte] at hni hnj ⊢
        rcases hkeep with rfl | rfl
        · exact hp.2.2.2.2 i (Nat.lt_trans hi hm3_lt) (m + 1) hm1_lt (Nat.ne_of_lt him) hni hne_m3
        · exact hp.2.2.2.2 i (Nat.lt_trans hi hm3_lt) (m + 2) hm2_lt
            (Nat.ne_of_lt (Nat.lt_trans him (Nat.lt_succ_self _))) hni hne_m2
      · simp only [hi3, hj3, ↓reduceIte] at hni hnj ⊢
        exact hp.2.2.2.2 i (Nat.lt_trans hi hm3_lt) j (Nat.lt_trans hj hm3_lt) hne hni hnj

public theorem sweepPartU32Ok_drop_last1 {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hp : SweepPartU32Ok ks_nv max_vars part_n part) (hge4 : 4 ≤ part_n)
    (hthird_ne : part[part_n - 4]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hbd2 : part_n - 2 < part.length) :
    SweepPartU32Ok ks_nv max_vars (part_n - 1) (part.set (part_n - 2) 0xFFFFFFFF#32) := by
  have hbd3 : part_n - 3 < part.length :=
    Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (by decide) part_n) hbd2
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
    have := nat_xor1_lit2 (x / 2) (x % 2) (Nat.mod_lt x Nat.zero_lt_two)
    rwa [Nat.div_add_mod x 2] at this
  have hn2 : 2 * (nlits / 2) = nlits := by
    have h := Nat.div_add_mod nlits 2; rwa [heven, Nat.add_zero] at h
  have he1_lt : (elim_lit ^^^ 1#32).toNat < nlits := by
    rw [bv32_lit_xor1, hx elim_lit.toNat, ← hn2]
    exact sweep_2mul_lt_of_lt (sweep_div2_lt (hn2.symm ▸ he_lt)) _
      (Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by decide))
  have hr1_le_e1 : (repr_lit ^^^ 1#32).toNat ≤ (elim_lit ^^^ 1#32).toNat := by
    rw [bv32_lit_xor1, bv32_lit_xor1, hx repr_lit.toNat, hx elim_lit.toNat]
    have hdiv_lt : repr_lit.toNat / 2 < elim_lit.toNat / 2 :=
      Nat.lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_of_lt hlt)) hvar_ne
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le
      (sweep_2mul_lt_of_lt hdiv_lt _ (Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by decide)))
      (Nat.le_add_right _ _))
  have he_rp : elim_lit.toNat < rp.length := Nat.lt_of_lt_of_le he_lt hlen
  have he1_rp : (elim_lit ^^^ 1#32).toNat < (rp.set elim_lit.toNat repr_lit).length :=
    List.length_set.symm ▸ Nat.lt_of_lt_of_le he1_lt hlen
  refine ⟨hlen', ⟨by rw [hlen']; exact hlen, fun l hl => ?_⟩, fun l hl => ?_⟩
  · dsimp only [rp']
    by_cases h1 : l = (elim_lit ^^^ 1#32).toNat
    · subst h1; rw [List.getElem?_set_self he1_rp, Option.getD_some]; exact hr1_le_e1
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : l = elim_lit.toNat
      · subst h2; rw [List.getElem?_set_self he_rp, Option.getD_some]; exact Nat.le_of_lt hlt
      · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hinv.1.2 l hl
  · dsimp only [rp']
    by_cases h1 : l = (elim_lit ^^^ 1#32).toNat
    · subst h1; rw [List.getElem?_set_self he1_rp, Option.getD_some]
      rw [bv32_lit_xor1, bv32_lit_xor1]; exact litEquiv_xor1 (litEquiv_symm heq)
    · rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : l = elim_lit.toNat
      · subst h2; rw [List.getElem?_set_self he_rp, Option.getD_some]
        exact litEquiv_symm heq
      · rw [List.getElem?_set_ne (Ne.symm h2)]; exact hinv.2 l hl

public theorem sweepDenseInvW_set_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs) (fl' : List (BitVec 32)) :
    SweepDenseInvW F0 F_cur h (vs.set .flags fl') :=
  sweepDenseInvW_congr hd rfl rfl rfl rfl hd.cur_level_zero rfl hd.witness.inconsistent_sound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hd.lit_marks_clear

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
