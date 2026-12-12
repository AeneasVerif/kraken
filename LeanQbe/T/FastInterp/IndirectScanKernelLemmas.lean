/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.ScanKernelDecLemmas
import LeanQbe.T.FastInterp.IndirectScanKernelBaseLemmas
import LeanQbe.T.FastInterp.IndirectScanKernelExtLemmas
import LeanQbe.T.FastInterp.ScanKernelLemmas
meta import Lean.Elab.Tactic
/-! # Soundness & Concrete Equivalence for `IndirectScanKernel` (`subop = 6`) -/
namespace LeanQbe.T.FastInterp
open LeanQbe.T
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
local syntax (name := peelLets) "peel_lets" "at" ident : tactic
@[local tactic peelLets] private meta def evalPeelLets : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let fvarId ← Lean.Elab.Tactic.getFVarId stx[2]; let hypName ← fvarId.getUserName
    let mut g ← Lean.Elab.Tactic.getMainGoal
    let some (α, lhs0, rhs) := (← Lean.instantiateMVars (← fvarId.getType)).eq? | throwError "eq"
    let lvl ← Lean.Meta.getLevel α; let mut lhs := lhs0; let mut changed := false
    for _ in [:24] do
      let u := lhs.consumeMData
      if u.isLet then
        if u.letValue!.isAppOf ``indSetSz then
          let (xId, g') ← (← g.define u.letName! u.letType! u.letValue!).intro1P
          g := g'; lhs := u.letBody!.instantiate1 (Lean.mkFVar xId)
        else lhs := u.letBody!.instantiate1 u.letValue!
        changed := true
      else if u.isHeadBetaTarget then lhs := u.headBeta; changed := true
      else break
    if changed then
      let newTy := Lean.mkApp3 (Lean.mkConst ``Eq [lvl]) α lhs rhs
      let (_, g2) ← (← g.assert hypName newTy (Lean.mkFVar fvarId)).intro1P
      Lean.Elab.Tactic.replaceMainGoal [← g2.tryClear fvarId]
private theorem getSlotD_indSetSz {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d s : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} :
    getSlotD (indSetSz sz hsz b hb d v hd).1 s = if s = d then v else getSlotD b s := by
  dsimp only [indSetSz]; exact getSlotD_set ..
private theorem getSlotD_indSetSz_same {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} :
    getSlotD (indSetSz sz hsz b hb d v hd).1 d = v := by
  rw [getSlotD_indSetSz, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
private theorem getSlotD_indSetSz_ne {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d s : Slot} {v : UInt64} {hd : d.toNat * 8 + 7 < sz} (h : s ≠ d) :
    getSlotD (indSetSz sz hsz b hb d v hd).1 s = getSlotD b s := by
  rw [getSlotD_indSetSz, ite_eq_right_of_eq_false _ _ (eq_false h)]
private theorem kernelLinOut_ok_exit {exTy : Type} {a b : exTy} {h1 h2 m1 m2 : ByteArray}
    (h : KernelLinOut.ok a h1 m1 = .ok b h2 m2) : b = a := by
  injection h with heq _ _; exact heq.symm
private theorem dite_ok_elim {P : Prop} [Decidable P] {exTy : Type} {nextOff : exTy}
    {hi mem hi' mem' : ByteArray} {t : P → KernelLinOut exTy}
    (h : (if hp : P then t hp else KernelLinOut.fallback hi mem) = .ok nextOff hi' mem') :
    ∃ hp : P, t hp = .ok nextOff hi' mem' := by
  by_cases hp : P
  · exact ⟨hp, by rwa [dite_eq_left_of_eq_true (eq_true hp)] at h⟩
  · rw [dite_eq_right_of_eq_false (eq_false hp)] at h; cases h
private theorem ite_ok_elim {P : Prop} [Decidable P] {exTy : Type} {nextOff : exTy}
    {hi mem hi' mem' : ByteArray} {t : KernelLinOut exTy}
    (h : (if P then t else KernelLinOut.fallback hi mem) = .ok nextOff hi' mem') :
    P ∧ t = .ok nextOff hi' mem' := by
  by_cases hp : P
  · exact ⟨hp, by rwa [ite_eq_left_of_eq_true _ _ (eq_true hp)] at h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at h; cases h
/-! ## 6. Mode D (`link32_u8_skip`) Soundness -/
private theorem indDist_ne {L : List Slot} (h : indSlotsAllDistinct L = true)
    {a b : Slot} (i j : Nat)
    (hi : i < L.length := by simp only [List.length_cons, List.length_nil]; decide)
    (hj : j < L.length := by simp only [List.length_cons, List.length_nil]; decide)
    (hne : i ≠ j := by decide) (ha : L[i]'hi = a := by rfl) (hb : L[j]'hj = b := by rfl) :
    a ≠ b := ha ▸ hb ▸ indSlotsAllDistinct_ne h hi hj hne
private theorem indNotIn_ne {s : Slot} {L : List Slot} (h : indSlotNotIn s L = true)
    {t : Slot} (i : Nat)
    (hi : i < L.length := by simp only [List.length_cons, List.length_nil]; decide)
    (ht : L[i]'hi = t := by rfl) : s ≠ t := by
  subst ht; induction L generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h
    cases i with
    | zero => exact (bne_iff_ne.mp h1).symm
    | succ j => exact ih h2 j (Nat.lt_of_succ_lt_succ hi)
private theorem indSlotNotIn_take {s : Slot} : ∀ {L : List Slot} (k : Nat),
    indSlotNotIn s L = true → indSlotNotIn s (L.take k) = true
  | [], k, _ => by cases k <;> rfl
  | _ :: _, 0, _ => rfl
  | _ :: _, k + 1, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h
    exact Bool.and_eq_true .. |>.mpr ⟨h1, indSlotNotIn_take k h2⟩
private theorem indSlotsAllDistinct_take : ∀ {L : List Slot} (k : Nat),
    indSlotsAllDistinct L = true → indSlotsAllDistinct (L.take k) = true
  | [], k, _ => by cases k <;> rfl
  | _ :: _, 0, _ => rfl
  | _ :: _, k + 1, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h
    exact Bool.and_eq_true .. |>.mpr ⟨indSlotNotIn_take k h1, indSlotsAllDistinct_take k h2⟩

private theorem indIte_eq {α} {s : Slot} {a b : α} : (if s = s then a else b) = a :=
  ite_eq_left rfl
private theorem indIte_ne {α} {s d : Slot} {a b : α} (h : s ≠ d) : (if s = d then a else b) = b :=
  ite_eq_right h

private theorem matchIndLinkPrefix_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {bOff : Nat} {sW sPrev sVis sLink sNxt sWb sP0 sP1 sBv tWp tA0 tA1 tWp2 : Slot} {mask : UInt64}
    {pc : USize} {hi mem : ByteArray} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hpref : matchIndLinkPrefix slice bOff =
      some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2))
    (hb10 : bOff + 10 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + bOff)
    (hBds : sW.toNat < fn.numSlots.toNat ∧ sVis.toNat < fn.numSlots.toNat ∧
      sLink.toNat < fn.numSlots.toNat ∧ sNxt.toNat < fn.numSlots.toNat ∧
      sWb.toNat < fn.numSlots.toNat ∧ sP0.toNat < fn.numSlots.toNat ∧
      sP1.toNat < fn.numSlots.toNat ∧ sBv.toNat < fn.numSlots.toNat ∧
      tWp.toNat < fn.numSlots.toNat ∧ tA0.toNat < fn.numSlots.toNat ∧
      tA1.toNat < fn.numSlots.toNat)
    (hOut7 : indSlotsAllDistinct [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true)
    (hBv7 : indSlotNotIn sBv [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true)
    (hL3 : indSlotNotIn sLink [tWp, tA0, tA1] = true ∧ sLink ≠ sNxt ∧ sLink ≠ sP0)
    (hWp7 : indSlotNotIn tWp [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true)
    (hA0D : indSlotNotIn tA0 [sW, sPrev, sVis, tWp, sP0] = true)
    (hA1D : indSlotNotIn tA1 [sW, sPrev, sVis, tWp, sP0, sNxt, sP1] = true)
    (h0 : indAddr4Ok mem.size.toUInt64
      (getSlotD hi sLink + (((getSlotD hi sW <<< 1) &&& 0xffffffff) <<< 2)) = true)
    (h1 : indAddr4Ok mem.size.toUInt64
      (getSlotD hi sLink +
        (((((getSlotD hi sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true) :
    let wp0 := (getSlotD hi sW <<< 1) &&& 0xffffffff
    let p0 := getSlotD hi sLink + (wp0 <<< 2)
    let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
    let wp1 := (wp0 + 1) &&& 0xffffffff
    let p1 := getSlotD hi sLink + (wp1 <<< 2)
    let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
    let vis1 := getSlotD hi sVis + 1
    let bv := wb &&& mask
    ∃ hi10,
      LocalSteps P pc hi mem (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi10 mem ∧
      (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (bOff + 10) ∧
      hi10.size = hi.size ∧
      getSlotD hi10 sW = getSlotD hi sW ∧ getSlotD hi10 sVis = vis1 ∧
      getSlotD hi10 sNxt = nxt ∧ getSlotD hi10 sWb = wb ∧
      getSlotD hi10 sP0 = p0 ∧ getSlotD hi10 sP1 = p1 ∧ getSlotD hi10 sBv = bv ∧
      (∀ s : Slot, s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 → s ≠ sBv →
        s ≠ tWp → s ≠ tA0 → s ≠ tA1 → getSlotD hi10 s = getSlotD hi s) := by
  refine matchIndLinkPrefix_spec hpref fun a2 b2 a6 b6
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hmL0 hmL1 => ?_
  rcases hBds with ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
  obtain ⟨hLTmp, hLNxt, hLP0⟩ := hL3
  have hsh1 : (1 : UInt8).toUInt64 = 1 := rfl
  have hsh2 : (2 : UInt8).toUInt64 = 2 := rfl
  let wp0 := (getSlotD hi sW <<< 1) &&& 0xffffffff
  let p0 := getSlotD hi sLink + (wp0 <<< 2)
  let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
  let wp1 := (wp0 + 1) &&& 0xffffffff
  let p1 := getSlotD hi sLink + (wp1 <<< 2)
  let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
  let vis1 := getSlotD hi sVis + 1
  let bv := wb &&& mask
  have okWp0 := slotOk_of_lt hns hWpLt
  obtain ⟨st0, hpc1⟩ := ind_step_shlI hwf hcode hs0 hpc (by omega) hsz hhi
    okWp0 (slotOk_of_lt hns hWLt)
  rw [hsh1] at st0
  obtain ⟨hi1, h1eq, hsz1, hg1⟩ := setSlot_opaque (v := wp0) okWp0 hhi
  rw [← h1eq] at st0; clear h1eq
  obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  have okA0_1 := slotOk_of_lt hns1 hA0Lt
  obtain ⟨st1, hpc2⟩ := ind_step_shlI hwf hcode hs1 hpc1 (by omega) hsz hhi1
    okA0_1 (slotOk_of_lt hns1 hWpLt)
  rw [hsh2, hg1 tWp, indIte_eq, ind_u64_and_allOnes] at st1
  obtain ⟨hi2, h2eq, hsz2', hg2⟩ := setSlot_opaque (v := wp0 <<< 2) okA0_1 hhi1
  rw [← h2eq] at st1; clear h2eq; have hsz2 := hsz2'.trans hsz1
  obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
  have okP0_2 := slotOk_of_lt hns2 hP0Lt; have okA0_2 := slotOk_of_lt hns2 hA0Lt
  have okL_2 := slotOk_of_lt hns2 hLinkLt
  have okA2 : Frame.SlotOk hi2 a2 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB2 : Frame.SlotOk hi2 b2 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st2, hpc3⟩ := ind_step_addM hwf hcode hs2 hpc2 (by omega) hsz hhi2 okP0_2 okA2 okB2
  have h2L : getSlotD hi2 sLink = getSlotD hi sLink := by
    rw [hg2, indIte_ne (indNotIn_ne hLTmp 1), hg1, indIte_ne (indNotIn_ne hLTmp 0)]
  have hAdd2 : getSlotD hi2 a2 + getSlotD hi2 b2 = p0 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hg2, indIte_eq, h2L, UInt64.add_comm]
    · rw [h2L, hg2, indIte_eq]
  rw [hAdd2] at st2
  obtain ⟨hi3, h3eq, hsz3', hg3⟩ := setSlot_opaque (v := p0) okP0_2 hhi2
  rw [← h3eq] at st2; clear h3eq; have hsz3 := hsz3'.trans hsz2
  obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
  have okNxt_3 := slotOk_of_lt hns3 hNxtLt
  have h3P0 : getSlotD hi3 sP0 = p0 := by rw [hg3, indIte_eq]
  have hfit0 : (getSlotD hi3 sP0).toUSize.toNat + 3 < mem.size := by
    rw [h3P0]; exact indAddr4Ok_lt hsz h0
  obtain ⟨st3, hpc4⟩ := ind_step_ld4 hwf hcode hs3 hpc3 (by omega) hsz hhi3
    okNxt_3 (slotOk_of_lt hns3 hP0Lt) hfit0
  rw [ld4_off_congr (congrArg UInt64.toUSize h3P0) hfit0 (indAddr4Ok_lt hsz h0) (hsz := hsz)] at st3
  obtain ⟨hi4, h4eq, hsz4', hg4⟩ := setSlot_opaque (v := nxt) okNxt_3 hhi3
  rw [← h4eq] at st3; clear h4eq; have hsz4 := hsz4'.trans hsz3
  obtain ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns
  have okWp_4 := slotOk_of_lt hns4 hWpLt
  obtain ⟨st4, hpc5⟩ := ind_step_addI hwf hcode hs4 hpc4 (by omega) hsz hhi4 okWp_4 okWp_4
  have h4Wp : getSlotD hi4 tWp = wp0 := by
    rw [hg4, indIte_ne (indNotIn_ne hWp7 3), hg3, indIte_ne (indNotIn_ne hWp7 5),
      hg2, indIte_ne (indNotIn_ne hA0D 3).symm, hg1, indIte_eq]
  rw [h4Wp] at st4
  obtain ⟨hi5, h5eq, hsz5', hg5⟩ := setSlot_opaque (v := wp1) okWp_4 hhi4
  rw [← h5eq] at st4; clear h5eq; have hsz5 := hsz5'.trans hsz4
  obtain ⟨hhi5, hns5⟩ := indMeta hsz5 hhi hns
  have okA1_5 := slotOk_of_lt hns5 hA1Lt
  obtain ⟨st5, hpc6⟩ := ind_step_shlI hwf hcode hs5 hpc5 (by omega) hsz hhi5
    okA1_5 (slotOk_of_lt hns5 hWpLt)
  rw [hsh2, hg5 tWp, indIte_eq, ind_u64_and_allOnes] at st5
  obtain ⟨hi6, h6eq, hsz6', hg6⟩ := setSlot_opaque (v := wp1 <<< 2) okA1_5 hhi5
  rw [← h6eq] at st5; clear h6eq; have hsz6 := hsz6'.trans hsz5
  obtain ⟨hhi6, hns6⟩ := indMeta hsz6 hhi hns
  have okP1_6 := slotOk_of_lt hns6 hP1Lt; have okA1_6 := slotOk_of_lt hns6 hA1Lt
  have okL_6 := slotOk_of_lt hns6 hLinkLt
  have okA6 : Frame.SlotOk hi6 a6 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB6 : Frame.SlotOk hi6 b6 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st6, hpc7⟩ := ind_step_addM hwf hcode hs6 hpc6 (by omega) hsz hhi6 okP1_6 okA6 okB6
  have h6L : getSlotD hi6 sLink = getSlotD hi sLink := by
    rw [hg6, indIte_ne (indNotIn_ne hLTmp 2), hg5, indIte_ne (indNotIn_ne hLTmp 0),
      hg4, indIte_ne hLNxt, hg3, indIte_ne hLP0, h2L]
  have hAdd6 : getSlotD hi6 a6 + getSlotD hi6 b6 = p1 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hg6, indIte_eq, h6L, UInt64.add_comm]
    · rw [h6L, hg6, indIte_eq]
  rw [hAdd6] at st6
  obtain ⟨hi7, h7eq, hsz7', hg7⟩ := setSlot_opaque (v := p1) okP1_6 hhi6
  rw [← h7eq] at st6; clear h7eq; have hsz7 := hsz7'.trans hsz6
  obtain ⟨hhi7, hns7⟩ := indMeta hsz7 hhi hns
  have okWb_7 := slotOk_of_lt hns7 hWbLt
  have h7P1 : getSlotD hi7 sP1 = p1 := by rw [hg7, indIte_eq]
  have hfit1 : (getSlotD hi7 sP1).toUSize.toNat + 3 < mem.size := by
    rw [h7P1]; exact indAddr4Ok_lt hsz h1
  obtain ⟨st7, hpc8⟩ := ind_step_ld4 hwf hcode hs7 hpc7 (by omega) hsz hhi7
    okWb_7 (slotOk_of_lt hns7 hP1Lt) hfit1
  rw [ld4_off_congr (congrArg UInt64.toUSize h7P1) hfit1 (indAddr4Ok_lt hsz h1) (hsz := hsz)] at st7
  obtain ⟨hi8, h8eq, hsz8', hg8⟩ := setSlot_opaque (v := wb) okWb_7 hhi7
  rw [← h8eq] at st7; clear h8eq; have hsz8 := hsz8'.trans hsz7
  obtain ⟨hhi8, hns8⟩ := indMeta hsz8 hhi hns
  have okVis_8 := slotOk_of_lt hns8 hVisLt
  obtain ⟨st8, hpc9⟩ := ind_step_addI hwf hcode hs8 hpc8 (by omega) hsz hhi8 okVis_8 okVis_8
  have h8Vis : getSlotD hi8 sVis = getSlotD hi sVis := by
    rw [hg8, indIte_ne (indDist_ne hOut7 2 4), hg7, indIte_ne (indDist_ne hOut7 2 6),
      hg6, indIte_ne (indNotIn_ne hA1D 2).symm, hg5, indIte_ne (indNotIn_ne hWp7 2).symm,
      hg4, indIte_ne (indDist_ne hOut7 2 3), hg3, indIte_ne (indDist_ne hOut7 2 5),
      hg2, indIte_ne (indNotIn_ne hA0D 2).symm, hg1, indIte_ne (indNotIn_ne hWp7 2).symm]
  rw [h8Vis, ind_u64_and_allOnes] at st8
  obtain ⟨hi9, h9eq, hsz9', hg9⟩ := setSlot_opaque (v := vis1) okVis_8 hhi8
  rw [← h9eq] at st8; clear h9eq; have hsz9 := hsz9'.trans hsz8
  obtain ⟨hhi9, hns9⟩ := indMeta hsz9 hhi hns
  have okBv_9 := slotOk_of_lt hns9 hBvLt
  obtain ⟨st9, hpc10⟩ := ind_step_andI hwf hcode hs9 hpc9 (by omega) hsz hhi9
    okBv_9 (slotOk_of_lt hns9 hWbLt)
  have h9Wb : getSlotD hi9 sWb = wb := by
    rw [hg9, indIte_ne (indDist_ne hOut7 4 2), hg8, indIte_eq]
  rw [h9Wb] at st9
  obtain ⟨hi10, h10eq, hsz10', hg10⟩ := setSlot_opaque (v := bv) okBv_9 hhi9
  rw [← h10eq] at st9; clear h10eq; have hsz10 := hsz10'.trans hsz9
  have hpres10 : ∀ s : Slot, s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 → s ≠ sBv →
      s ≠ tWp → s ≠ tA0 → s ≠ tA1 → getSlotD hi10 s = getSlotD hi s :=
    fun s hV hN hW' hP0 hP1 hBv hWp hA0 hA1 => by
      rw [hg10, indIte_ne hBv, hg9, indIte_ne hV, hg8, indIte_ne hW', hg7, indIte_ne hP1,
        hg6, indIte_ne hA1, hg5, indIte_ne hWp, hg4, indIte_ne hN, hg3, indIte_ne hP0,
        hg2, indIte_ne hA0, hg1, indIte_ne hWp]
  refine ⟨hi10,
    ((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans
      st6).trans st7).trans st8).trans st9,
    hpc10, hsz10,
    hpres10 sW (indDist_ne hOut7 0 2) (indDist_ne hOut7 0 3) (indDist_ne hOut7 0 4)
      (indDist_ne hOut7 0 5) (indDist_ne hOut7 0 6) (indNotIn_ne hBv7 0).symm
      (indNotIn_ne hWp7 0).symm (indNotIn_ne hA0D 0).symm (indNotIn_ne hA1D 0).symm,
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 2).symm, hg9, indIte_eq],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 3).symm, hg9, indIte_ne (indDist_ne hOut7 3 2),
        hg8, indIte_ne (indDist_ne hOut7 3 4), hg7, indIte_ne (indDist_ne hOut7 3 6),
        hg6, indIte_ne (indNotIn_ne hA1D 5).symm, hg5, indIte_ne (indNotIn_ne hWp7 3).symm,
        hg4, indIte_eq],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 4).symm, h9Wb],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 5).symm, hg9, indIte_ne (indDist_ne hOut7 5 2),
        hg8, indIte_ne (indDist_ne hOut7 5 4), hg7, indIte_ne (indDist_ne hOut7 5 6),
        hg6, indIte_ne (indNotIn_ne hA1D 4).symm, hg5, indIte_ne (indNotIn_ne hWp7 5).symm,
        hg4, indIte_ne (indDist_ne hOut7 5 3), h3P0],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 6).symm, hg9, indIte_ne (indDist_ne hOut7 6 2),
        hg8, indIte_ne (indDist_ne hOut7 6 4), h7P1],
    by rw [hg10, indIte_eq], hpres10⟩

private theorem indBv7_of_d1 {sW sPrev sVis sNxt sWb sP0 sP1 sBv sPv sBvv sLink sTbl : Slot}
    (h : indSlotsAllDistinct
      [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv, sLink, sTbl] = true) :
    indSlotNotIn sBv [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true := by
  simp only [indSlotNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
  exact ⟨indDist_ne h 0 7, indDist_ne h 1 7, indDist_ne h 2 7, indDist_ne h 3 7,
    indDist_ne h 4 7, indDist_ne h 5 7, indDist_ne h 6 7⟩

private theorem checkIndLink32U8D1_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hd1 : checkIndLink32U8D1At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  refine checkIndLink32U8D1At_spec hd1 fun sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv
      sBvv tWp tA0 tA1 _ a10 b10 mask imm sent contPc endPc backPc
      hst13 hContLe hCont3 hBkEq hEndLe hpref hs10 hs11 hs12 hmTbl hc0 hc1 hc2 hc3 hcond hdEq => ?_
  rw [hdEq] at hpc hexec; dsimp only at hpc; clear hdEq hd1; unfold indLinkD1Cond at hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hEndLt, hBLvSz⟩, hELvSz⟩, ⟨⟨hWLt, hPrevLt, hVisLt, hNxtLt, hWbLt,
    hP0Lt, hP1Lt, hBvLt, hPvLt, hBvvLt, hLinkLt, hTblLt⟩, hWpLt, hA0Lt, hA1Lt⟩⟩,
    ⟨⟨⟨⟨⟨hPw, hLTmp⟩, hTTmp⟩, hWpI⟩, hA0I⟩, hA1I⟩⟩, ⟨⟨hWpD, hA0D⟩, hA1D⟩⟩
  have okW := indOk hns hWLt; have okPr := indOk hns hPrevLt; have okVis := indOk hns hVisLt
  have okL := indOk hns hLinkLt; have okT := indOk hns hTblLt; have okN := indOk hns hNxtLt
  have okWb := indOk hns hWbLt; have okP0 := indOk hns hP0Lt; have okP1 := indOk hns hP1Lt
  have okBv := indOk hns hBvLt; have okPv := indOk hns hPvLt; have okBvv := indOk hns hBvvLt
  unfold execIndLink32U8Hi at hexec; dsimp (config := { zeta := false }) only at hexec
  rw [dite_eq_left hsz, dite_eq_left okW, dite_eq_left okPr, dite_eq_left okVis, dite_eq_left okL,
    dite_eq_left okT, dite_eq_left okN, dite_eq_left okWb, dite_eq_left okP0,
    dite_eq_left okP1] at hexec
  change (match indLink32U8Core false (Frame.get hi sLink okL hhi) (Frame.get hi sTbl okT hhi)
      mask imm sent none mem hsz 65536 (Frame.get hi sW okW hhi) (Frame.get hi sPrev okPr hhi)
      (Frame.get hi sVis okVis hhi) with
    | none => KernelLinOut.fallback hi mem | some _ => _) = _ at hexec
  cases hcore : indLink32U8Core false (Frame.get hi sLink okL hhi) (Frame.get hi sTbl okT hhi)
      mask imm sent none mem hsz 65536 (Frame.get hi sW okW hhi) (Frame.get hi sPrev okPr hhi)
      (Frame.get hi sVis okVis hhi) with
  | none => rw [hcore] at hexec; cases hexec
  | some res =>
    rw [hcore] at hexec; dsimp (config := { zeta := false }) only at hexec
    have hOptOk : (indSlotOptOk hi.size (some sBv) && indSlotOptOk hi.size (some sPv) &&
        indSlotOptOk hi.size (some sBvv)) = true := by
      simp [indSlotOptOk, okBv, okPv, okBvv]
    simp (config := { zeta := false }) only [Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hOptOk, ↓reduceDIte] at hexec
    injection hexec with hnextEq hhi'Eq hmem'Eq
    subst hnextEq; subst hmem'Eq
    have hOut7 := indSlotsAllDistinct_take 7 hPw
    have hBv7 := indBv7_of_d1 hPw
    have hWp7 := indSlotNotIn_take 7 hWpI
    have hloop : ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
        hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
        getSlotD hiC sLink = getSlotD hi sLink → getSlotD hiC sTbl = getSlotD hi sTbl →
        ∀ (r : IndLinkRes),
        indLink32U8Core false (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent none mem hsz
          fuel (getSlotD hiC sW) (getSlotD hiC sPrev) (getSlotD hiC sVis) = some r →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if r.isEnd then endPc.toNat - fn.entry.toNat else st +
            13) ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
          getSlotD hiEnd sW = r.w ∧ getSlotD hiEnd sPrev = r.prev ∧ getSlotD hiEnd sVis = r.vis ∧
          getSlotD hiEnd sNxt = r.nxt ∧ getSlotD hiEnd sWb = r.wb ∧ getSlotD hiEnd sP0 = r.p0 ∧
          getSlotD hiEnd sP1 = r.p1 ∧ getSlotD hiEnd sBv = r.bv ∧ getSlotD hiEnd sPv = r.pv ∧
          getSlotD hiEnd sBvv = r.bvv ∧
          (∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 →
            s ≠ sP1 → s ≠ sBv → s ≠ sPv → s ≠ sBvv →
            ((liveIn.getD (st + 13) #[]).getD s.toNat false = true ∨
             (liveIn.getD (endPc.toNat - fn.entry.toNat) #[]).getD s.toNat false = true) →
            getSlotD hiEnd s = getSlotD hiC s) := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _ _ _ _ h; cases h
      | succ f ih =>
        intro pcC hiC hszC hpcC hLC hTC r hrun
        obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
        unfold indLink32U8Core at hrun
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
        split at hrun; rotate_left; cases hrun; rename_i h0
        split at hrun; rotate_left; cases hrun; rename_i h1
        split at hrun; rotate_left; cases hrun; rename_i h2
        have h0C : indAddr4Ok mem.size.toUInt64
            (getSlotD hiC sLink + (((getSlotD hiC sW <<< 1) &&& 0xffffffff) <<< 2)) = true := by
          rwa [hLC]
        have h1C : indAddr4Ok mem.size.toUInt64
            (getSlotD hiC sLink +
              (((((getSlotD hiC sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true := by
          rwa [hLC]
        obtain ⟨hi10, hst09, hpc10, hsz10, h10W, h10Vis, h10Nxt, h10Wb, h10P0, h10P1, h10Bv,
          h10Pres⟩ := matchIndLinkPrefix_local hwf hcode hpref (by omega) hsz hhiC hnsC hpcC
            ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
            hOut7 hBv7 ⟨hLTmp, indDist_ne hPw 10 3, indDist_ne hPw 10 5⟩ hWp7 hA0I hA1I h0C h1C
        have hsz10' : hi10.size = hi.size := hsz10.trans hszC
        obtain ⟨hhi10, hns10⟩ := indMeta hsz10' hhi hns
        let wp0 := (getSlotD hiC sW <<< 1) &&& 0xffffffff
        let p0 := getSlotD hi sLink + (wp0 <<< 2)
        let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
        let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := getSlotD hi sLink + (wp1 <<< 2)
        let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
        let vis1 := getSlotD hiC sVis + 1; let bv := wb &&& mask
        let pv := getSlotD hi sTbl + bv; let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
        have h10P0' : getSlotD hi10 sP0 = p0 := by simpa [p0, wp0, hLC] using h10P0
        have h10P1' : getSlotD hi10 sP1 = p1 := by simpa [p1, wp1, wp0, hLC] using h10P1
        have h10Nxt' : getSlotD hi10 sNxt = nxt := by
          rw [h10Nxt]; exact ld4_off_congr (by simp [p0, wp0, hLC]) _ _
        have h10Wb' : getSlotD hi10 sWb = wb := by
          rw [h10Wb]; exact ld4_off_congr (by simp [p1, wp1, wp0, hLC]) _ _
        have h10Bv' : getSlotD hi10 sBv = bv := by
          rw [h10Bv]; dsimp only [bv]; congr 1; exact ld4_off_congr (by simp [p1, wp1, wp0,
            hLC]) _ _
        have h10T : getSlotD hi10 sTbl = getSlotD hi sTbl :=
          (h10Pres sTbl (indDist_ne hPw 11 2) (indDist_ne hPw 11 3) (indDist_ne hPw 11 4)
            (indDist_ne hPw 11 5) (indDist_ne hPw 11 6) (indDist_ne hPw 11 7)
            (indNotIn_ne hTTmp 0) (indNotIn_ne hTTmp 1) (indNotIn_ne hTTmp 2)).trans hTC
        have okPv10 := slotOk_of_lt hns10 hPvLt
        have okBv10 := slotOk_of_lt hns10 hBvLt; have okT10 := slotOk_of_lt hns10 hTblLt
        have okA10 : Frame.SlotOk hi10 a10 := by
          rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        have okB10 : Frame.SlotOk hi10 b10 := by
          rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        obtain ⟨st10, hpc11⟩ := ind_step_addM hwf hcode hs10 hpc10 (by omega) hsz hhi10
          okPv10 okA10 okB10
        have hAdd10 : getSlotD hi10 a10 + getSlotD hi10 b10 = pv := by
          rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rw [h10Bv', h10T, UInt64.add_comm]
          · rw [h10Bv', h10T]
        rw [hAdd10] at st10
        let hi11 := Frame.set hi10 sPv pv okPv10 hhi10
        have hsz11 : hi11.size = hi.size := (Frame.set_size ..).trans hsz10'
        obtain ⟨hhi11, hns11⟩ := indMeta hsz11 hhi hns
        have okBvv11 := slotOk_of_lt hns11 hBvvLt
        have h11Pv : getSlotD hi11 sPv = pv := getSlotD_set_same okPv10 hhi10
        have hfit2 : (getSlotD hi11 sPv).toUSize.toNat < mem.size := by
          rw [h11Pv]; exact indAddr1Ok_lt hsz h2
        obtain ⟨st11, hpc12⟩ := ind_step_ld1 hwf hcode hs11 hpc11 (by omega) hsz hhi11
          okBvv11 (slotOk_of_lt hns11 hPvLt) hfit2
        rw [ld1_off_congr (congrArg UInt64.toUSize h11Pv) hfit2 (indAddr1Ok_lt hsz h2)] at st11
        let hi12 := Frame.set hi11 sBvv bvv okBvv11 hhi11
        have hsz12 : hi12.size = hi.size := (Frame.set_size ..).trans hsz11
        obtain ⟨hhi12, hns12⟩ := indMeta hsz12 hhi hns
        have h12Pres : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb →
            s ≠ sP0 → s ≠ sP1 → s ≠ sBv → s ≠ sPv → s ≠ sBvv →
            ((liveIn.getD (st + 13) #[]).getD s.toNat false = true ∨
             (liveIn.getD (endPc.toNat - fn.entry.toNat) #[]).getD s.toNat false = true) →
            getSlotD hi12 s = getSlotD hiC s :=
          fun s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv => by
            have neT : ∀ t : Slot,
                ((t = sW ∨ t = sPrev ∨ t = sVis ∨ t = sNxt ∨ t = sWb ∨ t = sP0 ∨ t = sP1 ∨
                  t = sBv ∨ t = sPv ∨ t = sBvv) ∨
                  ((liveIn.getD (st + 13) #[]).getD t.toNat false = false ∧
                   (liveIn.getD (endPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false)) →
                s ≠ t := fun t ht heq => by
              subst t
              rcases ht with (h|h|h|h|h|h|h|h|h|h) | ⟨hb, he⟩
              · exact hW h
              · exact hPr h
              · exact hVi h
              · exact hN h
              · exact hWb' h
              · exact hP0' h
              · exact hP1' h
              · exact hBv' h
              · exact hPv' h
              · exact hBvv' h
              · rcases hlv with h | h
                · rw [hb] at h; cases h
                · rw [he] at h; cases h
            rw [getSlotD_set_ne okBvv11 hhi11 hBvv', getSlotD_set_ne okPv10 hhi10 hPv']
            exact h10Pres s hVi hN hWb' hP0' hP1' hBv' (neT tWp hWpD) (neT tA0 hA0D) (neT tA1 hA1D)
        have h12W : getSlotD hi12 sW = getSlotD hiC sW := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 0 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 0 8), h10W]
        have h12Pr : getSlotD hi12 sPrev = getSlotD hiC sPrev := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 1 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 1 8),
            h10Pres sPrev (indDist_ne hPw 1 2) (indDist_ne hPw 1 3) (indDist_ne hPw 1 4)
              (indDist_ne hPw 1 5) (indDist_ne hPw 1 6) (indDist_ne hPw 1 7)
              (indNotIn_ne hWpI 1).symm (indNotIn_ne hA0I 1).symm (indNotIn_ne hA1I 1).symm]
        have h12Vis : getSlotD hi12 sVis = vis1 := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 2 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 2 8), h10Vis]
        have h12Nxt : getSlotD hi12 sNxt = nxt := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 3 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 3 8), h10Nxt']
        have h12Wb : getSlotD hi12 sWb = wb := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 4 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 4 8), h10Wb']
        have h12P0 : getSlotD hi12 sP0 = p0 := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 5 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 5 8), h10P0']
        have h12P1 : getSlotD hi12 sP1 = p1 := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 6 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 6 8), h10P1']
        have h12Bv : getSlotD hi12 sBv = bv := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 7 9),
            getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 7 8), h10Bv']
        have h12Pv : getSlotD hi12 sPv = pv := by
          rw [getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 8 9), h11Pv]
        have h12Bvv : getSlotD hi12 sBvv = bvv := getSlotD_set_same okBvv11 hhi11
        obtain ⟨st12, hpc13⟩ := ind_step_jeqI hwf hcode hs12 hpc12 (by omega) hsz hhi12
          (slotOk_of_lt hns12 hBvvLt)
        rw [h12Bvv] at st12
        have hrun' : (if (bvv == imm) = true then
            if (nxt == sent) = true then
              some ⟨true, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
            else indLink32U8Core false (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent none
              mem hsz f nxt (getSlotD hiC sW) vis1
          else some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, pv,
            bvv⟩)
          = some r := hrun
        by_cases heqI : (bvv == imm) = true
        · simp only [heqI, ↓reduceIte] at st12 hrun'
          have h012 : LocalSteps P pcC hiC mem contPc.toUSize hi12 mem :=
            ((hst09.trans st10).trans st11).trans st12
          have hpcCont : contPc.toUSize.toNat =
              fn.entry.toNat + (contPc.toNat - fn.entry.toNat) := by
                rw [UInt32.toNat_toUSize]; omega
          obtain ⟨stc0, hpcC1⟩ := ind_step_jeqI hwf hcode hc0 hpcCont (by omega) hsz hhi12
            (slotOk_of_lt hns12 hNxtLt)
          rw [h12Nxt] at stc0
          by_cases hsent : (nxt == sent) = true
          · simp only [hsent, ↓reduceIte, Option.some.injEq] at stc0 hrun'; subst hrun'
            exact ⟨endPc.toUSize, hi12,
              by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hEndLe).symm,
              h012.trans stc0, hsz12, h12W, h12Pr, h12Vis, h12Nxt, h12Wb, h12P0, h12P1,
              h12Bv, h12Pv, h12Bvv, h12Pres⟩
          · have hsentF : (nxt == sent) = false := Bool.eq_false_iff.mpr hsent
            simp only [hsentF, Bool.false_eq_true, ↓reduceIte] at stc0 hrun'
            have okPr12 := slotOk_of_lt hns12 hPrevLt
            obtain ⟨stc1, hpcC2⟩ := ind_step_mov hwf hcode hc1 hpcC1 (by omega) hsz hhi12
              okPr12 (slotOk_of_lt hns12 hWLt)
            rw [h12W] at stc1
            let hi13 := Frame.set hi12 sPrev (getSlotD hiC sW) okPr12 hhi12
            have hsz13 : hi13.size = hi.size := (Frame.set_size ..).trans hsz12
            obtain ⟨hhi13, hns13⟩ := indMeta hsz13 hhi hns
            have okW13 := slotOk_of_lt hns13 hWLt
            obtain ⟨stc2, hpcC3⟩ := ind_step_mov hwf hcode hc2 hpcC2 (by omega) hsz hhi13
              okW13 (slotOk_of_lt hns13 hNxtLt)
            have h13Nxt : getSlotD hi13 sNxt = nxt := by
              rw [getSlotD_set_ne okPr12 hhi12 (indDist_ne hPw 3 1), h12Nxt]
            rw [h13Nxt] at stc2
            let hi14 := Frame.set hi13 sW nxt okW13 hhi13
            have hsz14 : hi14.size = hi.size := (Frame.set_size ..).trans hsz13
            have hhi14 : hi14.size < USize.size := by rw [hsz14]; exact hhi
            have stc3 := ind_step_jmp hcode hc3 hpcC3 hsz hhi14
            have h14W : getSlotD hi14 sW = nxt := getSlotD_set_same okW13 hhi13
            have h14Pr : getSlotD hi14 sPrev = getSlotD hiC sW := by
              rw [getSlotD_set_ne okW13 hhi13 (indDist_ne hPw 1 0), getSlotD_set_same okPr12 hhi12]
            have h14Vis : getSlotD hi14 sVis = vis1 := by
              rw [getSlotD_set_ne okW13 hhi13 (indDist_ne hPw 2 0),
                getSlotD_set_ne okPr12 hhi12 (indDist_ne hPw 2 1), h12Vis]
            have h14L : getSlotD hi14 sLink = getSlotD hi sLink := by
              rw [getSlotD_set_ne okW13 hhi13 (indDist_ne hPw 10 0),
                getSlotD_set_ne okPr12 hhi12 (indDist_ne hPw 10 1),
                getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 10 9),
                getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 10 8),
                h10Pres sLink (indDist_ne hPw 10 2) (indDist_ne hPw 10 3) (indDist_ne hPw 10 4)
                  (indDist_ne hPw 10 5) (indDist_ne hPw 10 6) (indDist_ne hPw 10 7)
                  (indNotIn_ne hLTmp 0) (indNotIn_ne hLTmp 1) (indNotIn_ne hLTmp 2), hLC]
            have h14T : getSlotD hi14 sTbl = getSlotD hi sTbl := by
              rw [getSlotD_set_ne okW13 hhi13 (indDist_ne hPw 11 0),
                getSlotD_set_ne okPr12 hhi12 (indDist_ne hPw 11 1),
                getSlotD_set_ne okBvv11 hhi11 (indDist_ne hPw 11 9),
                getSlotD_set_ne okPv10 hhi10 (indDist_ne hPw 11 8), h10T]
            obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E,
              hBvE, hPvE, hBvvE, hRestP⟩ :=
              ih backPc.toUSize hi14 hsz14 (by rw [UInt32.toNat_toUSize, hBkEq]) h14L h14T r
                (by rw [h14W, h14Pr, h14Vis]; exact hrun')
            exact ⟨pcE, hiE, hpcE,
              ((((h012.trans stc0).trans stc1).trans stc2).trans stc3).trans hstRest,
              hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E, hBvE, hPvE, hBvvE,
              fun s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv =>
                (hRestP s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv).trans (by
                  rw [getSlotD_set_ne okW13 hhi13 hW, getSlotD_set_ne okPr12 hhi12 hPr]
                  exact h12Pres s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv)⟩
        · have heqIF : (bvv == imm) = false := Bool.eq_false_iff.mpr heqI
          simp only [heqIF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at st12 hrun'
          subst hrun'
          exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi12, hpc13,
            ((hst09.trans st10).trans st11).trans st12, hsz12,
            h12W, h12Pr, h12Vis, h12Nxt, h12Wb, h12P0, h12P1, h12Bv, h12Pv, h12Bvv, h12Pres⟩
    have hcore' : indLink32U8Core false (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
        none mem hsz 65536 (getSlotD hi sW) (getSlotD hi sPrev) (getSlotD hi sVis) = some res := by
      simpa [getSlotD_eq okL hhi, getSlotD_eq okT hhi, getSlotD_eq okW hhi,
        getSlotD_eq okPr hhi, getSlotD_eq okVis hhi] using hcore
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E, hBvE, hPvE,
      hBvvE, hPE⟩ := hloop 65536 pc hi rfl hpc rfl rfl res hcore'
    have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact (indSetSz ..).2
    refine ⟨rfl, pcE, hiE, hpcE, hstE,
      ind_frameLiveAgree_of_getSlotD (by cases res.isEnd <;> assumption)
        (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
        (by rw [hhi'Sz]; exact hns) (by rw [hhi'Sz]; exact hhi) fun s _ hlv => ?_⟩
    rw [← hhi'Eq]
    by_cases h10 : s = sBvv; · subst h10; rw [getSlotD_indSetSz_same, hBvvE]
    rw [getSlotD_indSetSz_ne h10]
    by_cases h9 : s = sPv; · subst h9; rw [getSlotD_indSetSz_same, hPvE]
    rw [getSlotD_indSetSz_ne h9]
    by_cases h8 : s = sBv; · subst h8; rw [getSlotD_indSetSz_same, hBvE]
    rw [getSlotD_indSetSz_ne h8]
    by_cases h7 : s = sP1; · subst h7; rw [getSlotD_indSetSz_same, hP1E]
    rw [getSlotD_indSetSz_ne h7]
    by_cases h6 : s = sP0; · subst h6; rw [getSlotD_indSetSz_same, hP0E]
    rw [getSlotD_indSetSz_ne h6]
    by_cases h5 : s = sWb; · subst h5; rw [getSlotD_indSetSz_same, hWbE]
    rw [getSlotD_indSetSz_ne h5]
    by_cases h4 : s = sNxt; · subst h4; rw [getSlotD_indSetSz_same, hNE]
    rw [getSlotD_indSetSz_ne h4]
    by_cases h3 : s = sVis; · subst h3; rw [getSlotD_indSetSz_same, hViE]
    rw [getSlotD_indSetSz_ne h3]
    by_cases h2 : s = sPrev; · subst h2; rw [getSlotD_indSetSz_same, hPrE]
    rw [getSlotD_indSetSz_ne h2]
    by_cases h1 : s = sW; · subst h1; rw [getSlotD_indSetSz_same, hWE]
    rw [getSlotD_indSetSz_ne h1]
    exact hPE s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by
      cases he : res.isEnd
      · rw [he] at hlv; simp only [Bool.false_eq_true, ↓reduceIte] at hlv; exact Or.inl hlv
      · rw [he] at hlv; simp only [↓reduceIte] at hlv; exact Or.inr hlv)
private theorem checkIndLink32U8D2_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hd2 : checkIndLink32U8D2At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  refine checkIndLink32U8D2At_spec hd2 fun sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1
      tWp tA0 tA1 _ tBv tBvv a10 b10 mask imm sent bodyPc breakPc1 backPc
      hst1 hBodyLe hBt15 hBkEq hBrkLe hsHdr hpref hb10 hb11 hb12 hb13 hb14 hb15 hmSkip
      hcond hdEq => ?_
  rw [hdEq] at hpc hexec; dsimp only at hpc; clear hdEq hd2; unfold indLinkD2Cond at hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hBrkLt, hBLvSz⟩, hELvSz⟩, ⟨⟨⟨hWLt, hPrevLt, hVisLt, hNxtLt, hWbLt,
    hP0Lt, hP1Lt⟩, hLinkLt, hTblLt, hSkipLt⟩, hWpLt, hA0Lt, hA1Lt, hBvLt, hBvvLt⟩⟩,
    ⟨⟨⟨⟨⟨⟨hPw, ⟨hLO, hLT⟩, ⟨hTO, hTT⟩, ⟨hSkO, hSkT⟩⟩, hWpO⟩, hA0I⟩, hA1I⟩, hBvO⟩, hBvvO⟩⟩,
    ⟨⟨⟨⟨⟨hWpD, hA0D, hA1D, hBvD, hBvvD⟩, hNxtED⟩, hWbED⟩, hP0ED⟩, hP1ED⟩⟩
  have hLT3 := indSlotNotIn_take 3 hLT
  have okW := indOk hns hWLt; have okPr := indOk hns hPrevLt; have okVis := indOk hns hVisLt
  have okL := indOk hns hLinkLt; have okT := indOk hns hTblLt; have okN := indOk hns hNxtLt
  have okWb := indOk hns hWbLt; have okP0 := indOk hns hP0Lt; have okP1 := indOk hns hP1Lt
  have okSk := indOk hns hSkipLt
  unfold execIndLink32U8Hi at hexec; dsimp (config := { zeta := false }) only at hexec
  rw [dite_eq_left hsz, dite_eq_left okW, dite_eq_left okPr, dite_eq_left okVis, dite_eq_left okL,
    dite_eq_left okT, dite_eq_left okN, dite_eq_left okWb, dite_eq_left okP0,
    dite_eq_left okP1, dite_eq_left okSk] at hexec
  change (match indLink32U8Core true (Frame.get hi sLink okL hhi) (Frame.get hi sTbl okT hhi)
      mask imm sent (some (Frame.get hi sSkip okSk hhi)) mem hsz 65536
      (Frame.get hi sW okW hhi) (Frame.get hi sPrev okPr hhi) (Frame.get hi sVis okVis hhi) with
    | none => KernelLinOut.fallback hi mem | some _ => _) = _ at hexec
  cases hcore : indLink32U8Core true (Frame.get hi sLink okL hhi) (Frame.get hi sTbl okT hhi)
      mask imm sent (some (Frame.get hi sSkip okSk hhi)) mem hsz 65536
      (Frame.get hi sW okW hhi) (Frame.get hi sPrev okPr hhi) (Frame.get hi sVis okVis hhi) with
  | none => rw [hcore] at hexec; cases hexec
  | some res =>
    rw [hcore] at hexec; dsimp (config := { zeta := false }) only at hexec
    have hloop : ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
        hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
        getSlotD hiC sLink = getSlotD hi sLink → getSlotD hiC sTbl = getSlotD hi sTbl →
        getSlotD hiC sSkip = getSlotD hi sSkip →
        ∀ (r : IndLinkRes),
        indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
          (some (getSlotD hi sSkip)) mem hsz fuel
          (getSlotD hiC sW) (getSlotD hiC sPrev) (getSlotD hiC sVis) = some r →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if r.isEnd then st + 1 else
            breakPc1.toNat - fn.entry.toNat) ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
          getSlotD hiEnd sW = r.w ∧ getSlotD hiEnd sPrev = r.prev ∧ getSlotD hiEnd sVis = r.vis ∧
          (r.isEnd = false → getSlotD hiEnd sNxt = r.nxt ∧ getSlotD hiEnd sWb = r.wb ∧
            getSlotD hiEnd sP0 = r.p0 ∧ getSlotD hiEnd sP1 = r.p1) ∧
          (∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
            (r.isEnd = false → s ≠ sNxt ∧ s ≠ sWb ∧ s ≠ sP0 ∧ s ≠ sP1) →
            (liveIn.getD (if r.isEnd then st + 1 else breakPc1.toNat - fn.entry.toNat) #[]).getD
              s.toNat false = true → getSlotD hiEnd s = getSlotD hiC s) := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _ _ _ _ _ h; cases h
      | succ f ih =>
        intro pcC hiC hszC hpcC hLC hTC hSkC r hrun
        obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
        unfold indLink32U8Core at hrun; simp only [Bool.true_and] at hrun
        obtain ⟨stHdr, hpcEnd1⟩ := ind_step_jneI hwf hcode hsHdr hpcC hst1 hsz hhiC
          (slotOk_of_lt hnsC hWLt)
        by_cases hsent : (getSlotD hiC sW == sent) = true
        · simp only [hsent, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
          have hneF : (getSlotD hiC sW != sent) = false := by rw [bne, hsent]; rfl
          rw [hneF] at stHdr; simp only [Bool.false_eq_true, ↓reduceIte] at stHdr
          exact ⟨pcC + 1, hiC, hpcEnd1, stHdr, hszC, rfl, rfl, rfl,
            (fun h => by cases h), fun _ _ _ _ _ _ => rfl⟩
        · have hsentF : (getSlotD hiC sW == sent) = false := Bool.eq_false_iff.mpr hsent
          simp only [hsentF, Bool.false_eq_true, ↓reduceIte] at hrun
          have hneT : (getSlotD hiC sW != sent) = true := by rw [bne, hsentF]; rfl
          rw [hneT] at stHdr; simp only [↓reduceIte] at stHdr
          by_cases h0 : indAddr4Ok mem.size.toUInt64
              (getSlotD hi sLink + (((getSlotD hiC sW <<< 1) &&& 0xffffffff) <<< 2)) = true
          · simp only [h0, ↓reduceDIte] at hrun
            by_cases h1 : indAddr4Ok mem.size.toUInt64
                (getSlotD hi sLink +
                  (((((getSlotD hiC sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true
            · simp only [h1, ↓reduceDIte] at hrun
              have h0C : indAddr4Ok mem.size.toUInt64
                  (getSlotD hiC sLink + (((getSlotD hiC sW <<< 1) &&& 0xffffffff) <<< 2)) =
                    true := by
                rwa [hLC]
              have h1C : indAddr4Ok mem.size.toUInt64
                  (getSlotD hiC sLink +
                    (((((getSlotD hiC sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) =
                      true := by
                rwa [hLC]
              have hpcB0 : bodyPc.toUSize.toNat =
                  fn.entry.toNat + (bodyPc.toNat - fn.entry.toNat) := by
                    rw [UInt32.toNat_toUSize]; omega
              obtain ⟨hi10, hst09, hpc10, hsz10, h10W, h10Vis, h10Nxt, h10Wb, h10P0, h10P1, h10Bv,
                h10Pres⟩ := matchIndLinkPrefix_local hwf hcode hpref (by omega) hsz hhiC hnsC hpcB0
                  ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
                  hPw hBvO ⟨hLT3, indNotIn_ne hLO 3, indNotIn_ne hLO 5⟩ hWpO hA0I hA1I h0C h1C
              have hsz10' : hi10.size = hi.size := hsz10.trans hszC
              obtain ⟨hhi10, hns10⟩ := indMeta hsz10' hhi hns
              let wp0 := (getSlotD hiC sW <<< 1) &&& 0xffffffff
              let p0 := getSlotD hi sLink + (wp0 <<< 2)
              let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
              let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := getSlotD hi sLink + (wp1 <<< 2)
              let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
              let vis1 := getSlotD hiC sVis + 1; let bv := wb &&& mask
              have h10P0' : getSlotD hi10 sP0 = p0 := by simpa [p0, wp0, hLC] using h10P0
              have h10P1' : getSlotD hi10 sP1 = p1 := by simpa [p1, wp1, wp0, hLC] using h10P1
              have h10Nxt' : getSlotD hi10 sNxt = nxt := by
                rw [h10Nxt]; exact ld4_off_congr (by simp [p0, wp0, hLC]) _ _
              have h10Wb' : getSlotD hi10 sWb = wb := by
                rw [h10Wb]; exact ld4_off_congr (by simp [p1, wp1, wp0, hLC]) _ _
              have h10Bv' : getSlotD hi10 tBv = bv := by
                rw [h10Bv]; dsimp only [bv]; congr 1
                exact ld4_off_congr (by simp [p1, wp1, wp0, hLC]) _ _
              have h10Pr : getSlotD hi10 sPrev = getSlotD hiC sPrev :=
                h10Pres sPrev (indDist_ne hPw 1 2) (indDist_ne hPw 1 3) (indDist_ne hPw 1 4)
                  (indDist_ne hPw 1 5) (indDist_ne hPw 1 6) (indNotIn_ne hBvO 1).symm
                  (indNotIn_ne hWpO 1).symm (indNotIn_ne hA0I 1).symm (indNotIn_ne hA1I 1).symm
              have h10Sk : getSlotD hi10 sSkip = getSlotD hi sSkip :=
                (h10Pres sSkip (indNotIn_ne hSkO 2) (indNotIn_ne hSkO 3) (indNotIn_ne hSkO 4)
                  (indNotIn_ne hSkO 5) (indNotIn_ne hSkO 6) (indNotIn_ne hSkT 3)
                  (indNotIn_ne hSkT 0) (indNotIn_ne hSkT 1) (indNotIn_ne hSkT 2)).trans hSkC
              have h10T : getSlotD hi10 sTbl = getSlotD hi sTbl :=
                (h10Pres sTbl (indNotIn_ne hTO 2) (indNotIn_ne hTO 3) (indNotIn_ne hTO 4)
                  (indNotIn_ne hTO 5) (indNotIn_ne hTO 6) (indNotIn_ne hTT 3)
                  (indNotIn_ne hTT 0) (indNotIn_ne hTT 1) (indNotIn_ne hTT 2)).trans hTC
              have h10L : getSlotD hi10 sLink = getSlotD hi sLink :=
                (h10Pres sLink (indNotIn_ne hLO 2) (indNotIn_ne hLO 3) (indNotIn_ne hLO 4)
                  (indNotIn_ne hLO 5) (indNotIn_ne hLO 6) (indNotIn_ne hLT 3)
                  (indNotIn_ne hLT 0) (indNotIn_ne hLT 1) (indNotIn_ne hLT 2)).trans hLC
              have neTD2 : ∀ (s t : Slot), s ≠ sW → s ≠ sPrev → s ≠ sVis →
                  s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 →
                  ((t = sW ∨ t = sPrev ∨ t = sVis ∨ t = sNxt ∨ t = sWb ∨ t = sP0 ∨ t = sP1) ∨
                    ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD t.toNat false =
                      false ∧
                     (liveIn.getD (st + 1) #[]).getD t.toNat false = false)) →
                  ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD s.toNat false = true ∨
                   (liveIn.getD (st + 1) #[]).getD s.toNat false = true) → s ≠ t :=
                fun s t hW hPr hVi hN hWb' hP0' hP1' ht hlv heq => by
                  subst t
                  rcases ht with (h|h|h|h|h|h|h) | ⟨hb, he⟩
                  · exact hW h
                  · exact hPr h
                  · exact hVi h
                  · exact hN h
                  · exact hWb' h
                  · exact hP0' h
                  · exact hP1' h
                  · rcases hlv with h | h
                    · rw [hb] at h; cases h
                    · rw [he] at h; cases h
              have h10PresLive : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
                  s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 →
                  ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD s.toNat false = true ∨
                   (liveIn.getD (st + 1) #[]).getD s.toNat false = true) →
                  getSlotD hi10 s = getSlotD hiC s :=
                fun s hW hPr hVi hN hWb' hP0' hP1' hlv =>
                  h10Pres s hVi hN hWb' hP0' hP1'
                    (neTD2 s tBv hW hPr hVi hN hWb' hP0' hP1' hBvD hlv)
                    (neTD2 s tWp hW hPr hVi hN hWb' hP0' hP1' hWpD hlv)
                    (neTD2 s tA0 hW hPr hVi hN hWb' hP0' hP1' hA0D hlv)
                    (neTD2 s tA1 hW hPr hVi hN hWb' hP0' hP1' hA1D hlv)
              have okBv10 := slotOk_of_lt hns10 hBvLt; have okSk10 := slotOk_of_lt hns10 hSkipLt
              have okA10 : Frame.SlotOk hi10 a10 := by
                rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
              have okB10 : Frame.SlotOk hi10 b10 := by
                rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
              obtain ⟨stb10, hpc11⟩ := ind_step_jeq hwf hcode hb10 hpc10 (by omega) hsz hhi10
                okA10 okB10
              have hjeqSk : (getSlotD hi10 a10 == getSlotD hi10 b10) =
                (bv == getSlotD hi sSkip) := by
                rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                · rw [h10Bv', h10Sk]
                · rw [h10Bv', h10Sk, u64_beq_comm]
              rw [hjeqSk] at stb10
              have hrun' : (if (bv == getSlotD hi sSkip) = true then
                  some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, 0, 0⟩
                else if h2 : indAddr1Ok mem.size.toUInt64 (getSlotD hi sTbl + bv) = true then
                  let bvv := ld1 mem (getSlotD hi sTbl + bv).toUSize (indAddr1Ok_lt hsz h2)
                  if (bvv != imm) = true then
                    some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv,
                      getSlotD hi sTbl + bv, bvv⟩
                  else indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
                    (some (getSlotD hi sSkip)) mem hsz f nxt (getSlotD hiC sW) vis1
                else none) = some r := hrun
              by_cases hsk : (bv == getSlotD hi sSkip) = true
              · simp only [hsk, ↓reduceIte, Option.some.injEq] at stb10 hrun'; subst hrun'
                refine ⟨breakPc1.toUSize, hi10,
                  by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hBrkLe).symm,
                  (stHdr.trans hst09).trans stb10, hsz10', h10W, h10Pr, h10Vis,
                  fun _ => ⟨h10Nxt', h10Wb', h10P0', h10P1'⟩,
                  fun s hW hPr hVi hRest hlv => by
                    obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest rfl
                    exact h10PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)⟩
              · have hskF : (bv == getSlotD hi sSkip) = false := Bool.eq_false_iff.mpr hsk
                simp only [hskF, Bool.false_eq_true, ↓reduceIte] at stb10 hrun'
                by_cases h2 : indAddr1Ok mem.size.toUInt64 (getSlotD hi sTbl + bv) = true
                · simp only [h2, ↓reduceDIte] at hrun'
                  have okBvv10 := slotOk_of_lt hns10 hBvvLt
                  have hfit2 : (getSlotD hi10 sTbl +
                    getSlotD hi10 tBv).toUSize.toNat < mem.size := by
                    rw [h10T, h10Bv']; exact indAddr1Ok_lt hsz h2
                  obtain ⟨stb11, hpc12⟩ := ind_step_ld1x hwf hcode hb11 hpc11 (by omega) hsz hhi10
                    okBvv10 (slotOk_of_lt hns10 hTblLt) okBv10 hfit2
                  let bvv := ld1 mem (getSlotD hi sTbl + bv).toUSize (indAddr1Ok_lt hsz h2)
                  rw [ld1_off_congr (by rw [h10T, h10Bv']) hfit2 (indAddr1Ok_lt hsz h2)] at stb11
                  let hi11 := Frame.set hi10 tBvv bvv okBvv10 hhi10
                  have hsz11 : hi11.size = hi.size := (Frame.set_size ..).trans hsz10'
                  obtain ⟨hhi11, hns11⟩ := indMeta hsz11 hhi hns
                  obtain ⟨stb12, hpc13⟩ := ind_step_jneI hwf hcode hb12 hpc12 (by omega) hsz hhi11
                    (slotOk_of_lt hns11 hBvvLt)
                  rw [getSlotD_set_same okBvv10 hhi10] at stb12
                  have h11W : getSlotD hi11 sW = getSlotD hiC sW := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 0).symm, h10W]
                  have h11Pr : getSlotD hi11 sPrev = getSlotD hiC sPrev := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 1).symm, h10Pr]
                  have h11Vis : getSlotD hi11 sVis = vis1 := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 2).symm, h10Vis]
                  have h11Nxt : getSlotD hi11 sNxt = nxt := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 3).symm, h10Nxt']
                  have h11Wb : getSlotD hi11 sWb = wb := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 4).symm, h10Wb']
                  have h11P0 : getSlotD hi11 sP0 = p0 := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 5).symm, h10P0']
                  have h11P1 : getSlotD hi11 sP1 = p1 := by
                    rw [getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hBvvO 6).symm, h10P1']
                  have h11PresLive : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
                      s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 →
                      ((liveIn.getD (breakPc1.toNat - fn.entry.toNat) #[]).getD s.toNat false =
                        true ∨
                       (liveIn.getD (st + 1) #[]).getD s.toNat false = true) →
                      getSlotD hi11 s = getSlotD hiC s :=
                        fun s hW hPr hVi hN hWb' hP0' hP1' hlv => by
                    rw [getSlotD_set_ne okBvv10 hhi10
                      (neTD2 s tBvv hW hPr hVi hN hWb' hP0' hP1' hBvvD hlv)]
                    exact h10PresLive s hW hPr hVi hN hWb' hP0' hP1' hlv
                  have hrun2 : (if (bvv != imm) = true then
                      some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv,
                        getSlotD hi sTbl + bv, bvv⟩
                    else indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
                      (some (getSlotD hi sSkip)) mem hsz f nxt (getSlotD hiC sW) vis1) =
                        some r := hrun'
                  by_cases hneI : (bvv != imm) = true
                  · simp only [hneI, ↓reduceIte, Option.some.injEq] at stb12 hrun2; subst hrun2
                    refine ⟨breakPc1.toUSize, hi11,
                      by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hBrkLe).symm,
                      (((stHdr.trans hst09).trans stb10).trans stb11).trans stb12, hsz11,
                      h11W, h11Pr, h11Vis, fun _ => ⟨h11Nxt, h11Wb, h11P0, h11P1⟩,
                      fun s hW hPr hVi hRest hlv => by
                        obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest rfl
                        exact h11PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)⟩
                  · have hneIF : (bvv != imm) = false := Bool.eq_false_iff.mpr hneI
                    simp only [hneIF, Bool.false_eq_true, ↓reduceIte] at stb12 hrun2
                    have okPr11 := slotOk_of_lt hns11 hPrevLt
                    obtain ⟨stb13, hpc14⟩ := ind_step_mov hwf hcode hb13 hpc13 (by omega) hsz hhi11
                      okPr11 (slotOk_of_lt hns11 hWLt)
                    rw [h11W] at stb13
                    let hi12 := Frame.set hi11 sPrev (getSlotD hiC sW) okPr11 hhi11
                    have hsz12 : hi12.size = hi.size := (Frame.set_size ..).trans hsz11
                    obtain ⟨hhi12, hns12⟩ := indMeta hsz12 hhi hns
                    have okW12 := slotOk_of_lt hns12 hWLt
                    obtain ⟨stb14, hpc15⟩ := ind_step_mov hwf hcode hb14 hpc14 (by omega) hsz hhi12
                      okW12 (slotOk_of_lt hns12 hNxtLt)
                    have h12Nxt : getSlotD hi12 sNxt = nxt := by
                      rw [getSlotD_set_ne okPr11 hhi11 (indDist_ne hPw 3 1), h11Nxt]
                    rw [h12Nxt] at stb14
                    let hi13 := Frame.set hi12 sW nxt okW12 hhi12
                    have hsz13 : hi13.size = hi.size := (Frame.set_size ..).trans hsz12
                    have hhi13 : hi13.size < USize.size := by rw [hsz13]; exact hhi
                    have stb15 := ind_step_jmp hcode hb15 hpc15 hsz hhi13
                    have h13W : getSlotD hi13 sW = nxt := getSlotD_set_same okW12 hhi12
                    have h13Pr : getSlotD hi13 sPrev = getSlotD hiC sW := by
                      rw [getSlotD_set_ne okW12 hhi12 (indDist_ne hPw 1 0),
                        getSlotD_set_same okPr11 hhi11]
                    have h13Vis : getSlotD hi13 sVis = vis1 := by
                      rw [getSlotD_set_ne okW12 hhi12 (indDist_ne hPw 2 0),
                        getSlotD_set_ne okPr11 hhi11 (indDist_ne hPw 2 1), h11Vis]
                    have h13L : getSlotD hi13 sLink = getSlotD hi sLink := by
                      rw [getSlotD_set_ne okW12 hhi12 (indNotIn_ne hLO 0),
                        getSlotD_set_ne okPr11 hhi11 (indNotIn_ne hLO 1),
                        getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hLT 4), h10L]
                    have h13T : getSlotD hi13 sTbl = getSlotD hi sTbl := by
                      rw [getSlotD_set_ne okW12 hhi12 (indNotIn_ne hTO 0),
                        getSlotD_set_ne okPr11 hhi11 (indNotIn_ne hTO 1),
                        getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hTT 4), h10T]
                    have h13Sk : getSlotD hi13 sSkip = getSlotD hi sSkip := by
                      rw [getSlotD_set_ne okW12 hhi12 (indNotIn_ne hSkO 0),
                        getSlotD_set_ne okPr11 hhi11 (indNotIn_ne hSkO 1),
                        getSlotD_set_ne okBvv10 hhi10 (indNotIn_ne hSkT 4), h10Sk]
                    obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hWE, hPrE, hViE, hBrkE, hRestP⟩ :=
                      ih backPc.toUSize hi13 hsz13 (by rw [UInt32.toNat_toUSize, hBkEq])
                        h13L h13T h13Sk r (by rw [h13W, h13Pr, h13Vis]; exact hrun2)
                    refine ⟨pcE, hiE, hpcE,
                      ((((((stHdr.trans hst09).trans stb10).trans stb11).trans stb12).trans
                        stb13).trans stb14).trans stb15 |>.trans hstRest,
                      hszE, hWE, hPrE, hViE, hBrkE, fun s hW hPr hVi hRest hlv => ?_⟩
                    rw [hRestP s hW hPr hVi hRest hlv, getSlotD_set_ne okW12 hhi12 hW,
                      getSlotD_set_ne okPr11 hhi11 hPr]
                    cases hrE : r.isEnd with
                    | false =>
                      obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest hrE
                      simp only [hrE, Bool.false_eq_true, ↓reduceIte] at hlv
                      exact h11PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)
                    | true =>
                      simp only [hrE, ↓reduceIte] at hlv
                      exact h11PresLive s hW hPr hVi
                        (fun h => by subst h; rw [hNxtED] at hlv; cases hlv)
                        (fun h => by subst h; rw [hWbED] at hlv; cases hlv)
                        (fun h => by subst h; rw [hP0ED] at hlv; cases hlv)
                        (fun h => by subst h; rw [hP1ED] at hlv; cases hlv) (Or.inr hlv)
                · simp [h2] at hrun'
            · simp [h1] at hrun
          · simp [h0] at hrun
    have hcore' : indLink32U8Core true (getSlotD hi sLink) (getSlotD hi sTbl) mask imm sent
        (some (getSlotD hi sSkip)) mem hsz 65536 (getSlotD hi sW) (getSlotD hi sPrev)
        (getSlotD hi sVis) = some res := by
      simpa [getSlotD_eq okL hhi, getSlotD_eq okT hhi, getSlotD_eq okSk hhi,
        getSlotD_eq okW hhi, getSlotD_eq okPr hhi, getSlotD_eq okVis hhi] using hcore
    obtain ⟨pcE, hiE, hpcE, hstE, hszE, hWE, hPrE, hViE, hBrkE, hPE⟩ :=
      hloop 65536 pc hi rfl hpc rfl rfl rfl res hcore'
    cases hrE : res.isEnd with
    | true =>
      simp (config := { zeta := false }) only [hrE, Bool.true_and, ↓reduceIte] at hexec
      injection hexec with hnextEq hhi'Eq hmem'Eq; subst hnextEq; subst hmem'Eq
      have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact (indSetSz ..).2
      simp only [hrE, ↓reduceIte] at hpcE hPE
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hELvSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [hhi'Sz]; exact hns) (by rw [hhi'Sz]; exact hhi) fun s _ hlv => ?_⟩
      rw [← hhi'Eq]
      by_cases h3 : s = sVis; · subst h3; rw [getSlotD_indSetSz_same, hViE]
      rw [getSlotD_indSetSz_ne h3]
      by_cases h2 : s = sPrev; · subst h2; rw [getSlotD_indSetSz_same, hPrE]
      rw [getSlotD_indSetSz_ne h2]
      by_cases h1 : s = sW; · subst h1; rw [getSlotD_indSetSz_same, hWE]
      rw [getSlotD_indSetSz_ne h1]
      exact hPE s h1 h2 h3 (fun h => by cases h) hlv
    | false =>
      have hOptOk : (indSlotOptOk hi.size (none : Option Slot) &&
          indSlotOptOk hi.size (none : Option Slot) &&
          indSlotOptOk hi.size (none : Option Slot)) = true := rfl
      rw [hrE] at hexec
      simp (config := { zeta := false }) only [Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at hexec
      rw [dite_eq_left hOptOk] at hexec
      injection hexec with hnextEq hhi'Eq hmem'Eq; subst hnextEq; subst hmem'Eq
      have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact (indSetSz ..).2
      simp only [hrE, Bool.false_eq_true, ↓reduceIte] at hpcE hPE
      obtain ⟨hNE, hWbE, hP0E, hP1E⟩ := hBrkE hrE
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD hBLvSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [hhi'Sz]; exact hns) (by rw [hhi'Sz]; exact hhi) fun s _ hlv => ?_⟩
      rw [← hhi'Eq]
      by_cases h7 : s = sP1; · subst h7; rw [getSlotD_indSetSz_same, hP1E]
      rw [getSlotD_indSetSz_ne h7]
      by_cases h6 : s = sP0; · subst h6; rw [getSlotD_indSetSz_same, hP0E]
      rw [getSlotD_indSetSz_ne h6]
      by_cases h5 : s = sWb; · subst h5; rw [getSlotD_indSetSz_same, hWbE]
      rw [getSlotD_indSetSz_ne h5]
      by_cases h4 : s = sNxt; · subst h4; rw [getSlotD_indSetSz_same, hNE]
      rw [getSlotD_indSetSz_ne h4]
      by_cases h3 : s = sVis; · subst h3; rw [getSlotD_indSetSz_same, hViE]
      rw [getSlotD_indSetSz_ne h3]
      by_cases h2 : s = sPrev; · subst h2; rw [getSlotD_indSetSz_same, hPrE]
      rw [getSlotD_indSetSz_ne h2]
      by_cases h1 : s = sW; · subst h1; rw [getSlotD_indSetSz_same, hWE]
      rw [getSlotD_indSetSz_ne h1]
      exact hPE s h1 h2 h3 (fun _ => ⟨h4, h5, h6, h7⟩) hlv
private theorem checkIndLink32U8At_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndLink32U8At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndLink32U8At at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hd1 : checkIndLink32U8D1At fn slice liveIn st with
    | some d1 =>
      rw [hd1] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
      exact checkIndLink32U8D1_local hwf hcode hd1 hsz hhi hns hpc hexec
    | none =>
      rw [hd1] at hchk
      exact checkIndLink32U8D2_local hwf hcode hchk hsz hhi hns hpc hexec
/-! ## 6b. Mode C2 (`watchCount`) & Mode B3 (`watchSkip`) Soundness -/
private def indWatchMkMem (wstk q0 p0 endV : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (p : UInt64) (hp0 : p0 ≤ p) (hpe : p ≤ endV) : ByteArray :=
  if q0 < p0 then
    have hf := indWatchCopy_fits hsz hfit hqp0 hp0 hpe
    indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
      (p - p0).toUSize mem hsz hf.1 hf.2
  else mem
private theorem indWatchMkMem_congr {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size}
    {hqp0 : q0 ≤ p0} {p1 p2 : UInt64} (hp : p1 = p2)
    (hp1 : p0 ≤ p1) (hp1e : p1 ≤ endV) (hp2 : p0 ≤ p2) (hp2e : p2 ≤ endV) :
    indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p1 hp1 hp1e =
      indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p2 hp2 hp2e := by
  subst hp; rfl
private theorem indWatchMkMem_size (wstk q0 p0 endV : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (p : UInt64) (hp0 : p0 ≤ p) (hpe : p ≤ endV) :
    (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 hpe).size = mem.size := by
  unfold indWatchMkMem; split; exact indWatchCopyLoop_size ..; rfl
private theorem indWatchMkMem_ld4 {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) {p idx : UInt64} (hp0 : p0 ≤ p) (hpe : p ≤ endV)
    (hge : p ≤ idx) (hltI : idx < endV) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 hpe
    have hms : mC.size = mem.size := indWatchMkMem_size ..
    ld4 mC (indU32Addr wstk idx).toUSize (indWatchAddr4_ok (hms ▸ hfit) (hms ▸ hsz) hltI)
      (hms ▸ hsz) = ld4 mem (indU32Addr wstk idx).toUSize (indWatchAddr4_ok hfit hsz hltI) hsz := by
  dsimp only; unfold indWatchMkMem; split
  · rename_i hltQ
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have : q0.toNat < p0.toNat := hltQ; have : p0.toNat ≤ p.toNat := hp0
    have : p.toNat ≤ idx.toNat := hge; have : idx.toNat < endV.toNat := hltI
    have hsubU : (p - p0).toUSize.toNat = p.toNat - p0.toNat := by
      rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ hp0]; exact Nat.mod_eq_of_lt (by omega)
    have hqU := indWatchU32Off hsz hfit (UInt64.le_trans hqp0 (UInt64.le_trans hp0 hpe))
    have hiU := indWatchU32Off hsz hfit (UInt64.le_of_lt hltI)
    unfold ld4; congr 1; rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
    have hf := indWatchCopy_fits hsz hfit hqp0 hp0 hpe
    have hb : ∀ j (hj : j < 4),
        (indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
          (p - p0).toUSize mem hsz hf.1 hf.2)[(indU32Addr wstk idx).toUSize.toNat + j]'(by
            rw [indWatchCopyLoop_size, hiU]; omega) =
        mem[(indU32Addr wstk idx).toUSize.toNat + j]'(by rw [hiU]; omega) := fun j hj =>
      indWatchCopyLoop_getElem_outside _ _ _ _ hsz hf.1 hf.2 _
        (by rw [indWatchCopyLoop_size, hiU]; omega) (by rw [hiU]; omega)
        (Or.inr (by rw [hqU, hsubU, hiU]; omega))
    have h0b := hb 0 (by decide); simp only [Nat.add_zero] at h0b
    rw [h0b, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  · rfl
private theorem indWatchMkMem_ld1 {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) {p a : UInt64} (hp0 : p0 ≤ p) (hpe : p ≤ endV)
    (h1 : indAddr1Ok mem.size.toUInt64 a = true)
    (hdj : (!(q0 < p0) || ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0) = true) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 hpe
    have hms : mC.size = mem.size := indWatchMkMem_size ..
    ld1 mC a.toUSize (hms.symm ▸ indAddr1Ok_lt hsz h1) =
      ld1 mem a.toUSize (indAddr1Ok_lt hsz h1) := by
  dsimp only; unfold indWatchMkMem; split
  · rename_i hltQ
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hdj' : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0 := by
      simpa [decide_eq_true hltQ] using hdj
    have hout := indWatchDisj_outside hsz hfit (UInt64.le_trans hqp0 hp0e) h1 hdj'
    have : q0.toNat < p0.toNat := hltQ; have : p0.toNat ≤ p.toNat := hp0
    have : p.toNat ≤ endV.toNat := hpe
    have hsubN : (p - p0).toUSize.toNat = p.toNat - p0.toNat := by
      rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ hp0]; exact Nat.mod_eq_of_lt (by omega)
    have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_trans hqp0 hp0e)
    unfold ld1; congr 1
    exact indWatchCopyLoop_getElem_outside _ _ _ _ _ _ _ _ _ _
      (by rcases hout with h | h; exact Or.inl h; exact Or.inr (by rw [hsubN]; omega))
  · rfl
private theorem indWatchMkMem_step {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) {p q : UInt64} (hp0 : p0 ≤ p) (hltP : p < endV) (hqEq : q = q0 + (p - p0)) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    have hms : mC.size = mem.size := indWatchMkMem_size ..
    have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
    st4 mC (indU32Addr wstk q).toUSize
      (ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz)
      (indWatchAddr4_ok (hms ▸ hfit) (hms ▸ hsz) ha.2.1) (hms ▸ hsz) =
      indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
  have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
  have : q0.toNat ≤ p0.toNat := hqp0; have : p0.toNat ≤ p.toNat := hp0
  have : p.toNat < endV.toNat := hltP
  dsimp only; unfold indWatchMkMem
  by_cases hltQ : q0 < p0
  · simp only [hltQ, ↓reduceIte]
    have : q0.toNat < p0.toNat := hltQ
    have hsub : (p - p0).toNat = p.toNat - p0.toNat := UInt64.toNat_sub_of_le _ _ hp0
    have hsubU : (p - p0).toUSize.toNat = p.toNat - p0.toNat := by
      rw [UInt64.toNat_toUSize, hsub]; exact Nat.mod_eq_of_lt (by omega)
    have hqU := indWatchU32Off hsz hfit (UInt64.le_trans hqp0 (UInt64.le_trans hp0
      (UInt64.le_of_lt hltP)))
    have hp0U := indWatchU32Off hsz hfit (UInt64.le_trans hp0 (UInt64.le_of_lt hltP))
    have hqCU := indWatchU32Off hsz hfit (UInt64.le_of_lt ha.2.1)
    have hpCU := indWatchU32Off hsz hfit (UInt64.le_of_lt hltP)
    have hqN : q.toNat = q0.toNat + (p.toNat - p0.toNat) := by
      rw [hqEq, UInt64.toNat_add, hsub]; exact Nat.mod_eq_of_lt (by omega)
    have hmul : ((p - p0).toUSize * 4).toNat = (p.toNat - p0.toNat) * 4 := by
      rw [USize.toNat_mul, hsubU, ind_usize_four, Nat.mod_eq_of_lt (by omega)]
    have hdEnd : ((indU32Addr wstk q0).toUSize + (p - p0).toUSize * 4).toNat =
        (indU32Addr wstk q0).toUSize.toNat + (p - p0).toUSize.toNat * 4 := by
      rw [USize.toNat_add, hmul, hqU, hsubU, Nat.mod_eq_of_lt (by omega)]
    have hsEnd : ((indU32Addr wstk p0).toUSize + (p - p0).toUSize * 4).toNat =
        (indU32Addr wstk p0).toUSize.toNat + (p - p0).toUSize.toNat * 4 := by
      rw [USize.toNat_add, hmul, hp0U, hsubU, Nat.mod_eq_of_lt (by omega)]
    have hrem1 : ((p - p0).toUSize + 1).toNat = (p - p0).toUSize.toNat + 1 := by
      rw [USize.toNat_add, hsubU, ind_usize_one, Nat.mod_eq_of_lt (by omega)]
    have hdEq : (indU32Addr wstk q).toUSize = (indU32Addr wstk q0).toUSize + (p - p0).toUSize * 4 :=
      USize.toNat.inj (by rw [hqCU, hdEnd, hqU, hsubU, hqN]; omega)
    have hsEq : (indU32Addr wstk p).toUSize = (indU32Addr wstk p0).toUSize + (p - p0).toUSize * 4 :=
      USize.toNat.inj (by rw [hpCU, hsEnd, hp0U, hsubU]; omega)
    have hremEq : (p - p0).toUSize + 1 = (p + 1 - p0).toUSize := USize.toNat.inj (by
      rw [hrem1, hsubU, UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ ha.2.2.1, ha.1,
        Nat.mod_eq_of_lt (by omega)]; omega)
    have happ := indWatchCopyLoop_append1 (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
      (p - p0).toUSize mem hsz (by rw [hqU, hsubU]; omega) (by rw [hp0U, hsubU]; omega)
      (by rw [hqU, hp0U]; omega) hrem1 hdEnd hsEnd
    change st4 _ _ _ _ _ = _ at happ
    rw [ld4_off_congr hsEq (by rw [hpCU]; omega) (by rw [hsEnd, hp0U, hsubU]; omega),
      st4_off_congr hdEq (by rw [indWatchCopyLoop_size, hqCU]; omega)
        (by rw [indWatchCopyLoop_size, hdEnd, hqU, hsubU]; omega), happ]
    have hremC : ∀ {r1 r2 : USize} (hr : r1 = r2) hD1 hS1 hD2 hS2,
        indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize r1 mem hsz hD1
          hS1 =
        indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize r2 mem hsz hD2
          hS2 := by
      intro r1 r2 hr; subst hr; intros; rfl
    exact hremC hremEq _ _ _ _
  · simp only [hltQ, ↓reduceIte]
    have hqp : q0 = p0 := UInt64.toNat.inj (by have : ¬ q0.toNat < p0.toNat := hltQ; omega)
    have hqp2 : q = p := UInt64.toNat.inj (by
      rw [hqEq, hqp, UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hp0,
        Nat.mod_eq_of_lt (by omega)]; omega)
    rw [st4_off_congr (show (indU32Addr wstk q).toUSize =
      (indU32Addr wstk p).toUSize by rw [hqp2]) _ _]
    exact st4_ld4_self ..
private structure WatchSkipCtx (P : Prog) (fn : FnInfo) (slice : Array Instr) where
  st : Nat
  kl : Nat
  bin : Nat
  bl : Nat
  endOff : Nat
  binPc : UInt32
  klPc : UInt32
  blPc : UInt32
  backPcK : UInt32
  endPcK : UInt32
  backPcBl : UInt32
  binMask : UInt64
  litMask : UInt64
  a2 : Slot
  b2 : Slot
  sP : Slot
  sQ : Slot
  sEnd : Slot
  sWstk : Slot
  sVals : Slot
  sW0 : Slot
  sCref : Slot
  sBlk : Slot
  sVptr : Slot
  sBv : Slot
  hcode : IndCode P fn slice
  hst5 : st + 5 < slice.size
  hkl4 : kl + 4 < slice.size
  hbin7 : bin + 7 < slice.size
  hbl1 : bl + 1 < slice.size
  hBinPc : binPc.toUSize.toNat = fn.entry.toNat + bin
  hKlPc : klPc.toUSize.toNat = fn.entry.toNat + kl
  hBlPc : blPc.toUSize.toNat = fn.entry.toNat + bl
  hBackK : backPcK.toUSize.toNat = fn.entry.toNat + st
  hBackBl : backPcBl.toUSize.toNat = fn.entry.toNat + st
  hEndPc : endPcK.toUSize.toNat = fn.entry.toNat + endOff
  hs0 : slice[st]? = some (.ld4x sW0 sWstk sP 0 0xffffffff)
  hs1 : slice[st + 1]? = some (.jtst sW0 binMask binPc)
  hs2 : slice[st + 2]? = some (.ld4x sCref sWstk sP 4 0xffffffff)
  hs3 : slice[st + 3]? = some (.addI sP sP 2 0xffffffffffffffff)
  hs4 : slice[st + 4]? = some (.jvgt sVals sW0 klPc)
  hkl0 : slice[kl]? = some (.st4x sW0 sWstk sQ 0)
  hkl1 : slice[kl + 1]? = some (.st4x sCref sWstk sQ 4)
  hkl2 : slice[kl + 2]? = some (.addI sQ sQ 2 0xffffffffffffffff)
  hkl3 : slice[kl + 3]? = some (.jult sP sEnd backPcK)
  hkl4i : slice[kl + 4]? = some (.jmp endPcK)
  hbin0 : slice[bin]? = some (.addI sP sP 1 0xffffffffffffffff)
  hbin1 : slice[bin + 1]? = some (.andI sBlk sW0 litMask)
  hbin2 : slice[bin + 2]? = some (.addM sVptr a2 b2 0xffffffffffffffff)
  hbin3 : slice[bin + 3]? = some (.ld1 sBv sVptr 255)
  hbin4 : slice[bin + 4]? = some (.st4x sW0 sWstk sQ 0)
  hbin5 : slice[bin + 5]? = some (.addI sQ sQ 1 0xffffffffffffffff)
  hbin6 : slice[bin + 6]? = some (.jsgt8 sBv blPc)
  hbl0 : slice[bl]? = some (.jult sP sEnd backPcBl)
  hbl1i : slice[bl + 1]? = some (.jmp endPcK)
  hcomm : indCommArg? a2 b2 sBlk = some sVals
  hDist : indSlotsAllDistinct [sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv] = true
  hPLt : sP.toNat < fn.numSlots.toNat
  hQLt : sQ.toNat < fn.numSlots.toNat
  hEndLt : sEnd.toNat < fn.numSlots.toNat
  hWstkLt : sWstk.toNat < fn.numSlots.toNat
  hValsLt : sVals.toNat < fn.numSlots.toNat
  hW0Lt : sW0.toNat < fn.numSlots.toNat
  hCrefLt : sCref.toNat < fn.numSlots.toNat
  hBlkLt : sBlk.toNat < fn.numSlots.toNat
  hVptrLt : sVptr.toNat < fn.numSlots.toNat
  hBvLt : sBv.toNat < fn.numSlots.toNat
private theorem WatchSkipCtx.ne {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (c : WatchSkipCtx P fn slice) {s1 s2 : Slot} (i j : Nat) (hi : i < 10 := by decide)
    (hj : j < 10 := by decide) (h : i ≠ j := by decide)
    (h1 : ([c.sP, c.sQ, c.sEnd, c.sWstk, c.sVals, c.sW0, c.sCref, c.sBlk, c.sVptr, c.sBv])[i] =
      s1 := by rfl)
    (h2 : ([c.sP, c.sQ, c.sEnd, c.sWstk, c.sVals, c.sW0, c.sCref, c.sBlk, c.sVptr, c.sBv])[j] =
      s2 := by rfl) :
    s1 ≠ s2 :=
  h1 ▸ h2 ▸ indSlotsAllDistinct_ne c.hDist hi hj h
private theorem watchSkip_bin_body {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (c : WatchSkipCtx P fn slice) {hi hi1 mem : ByteArray} {wstk vals q0 p0 endV p q w0 : UInt64}
    (hwf : Prog.wf P = true) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) (hp0 : p0 ≤ p) (hltP : p < endV)
    (hqEq : q = q0 + (p - p0))
    (hsz1 : hi1.size = hi.size) (hP1 : getSlotD hi1 c.sP = p) (hQ1 : getSlotD hi1 c.sQ = q)
    (hWstk1 : getSlotD hi1 c.sWstk = wstk) (hVals1 : getSlotD hi1 c.sVals = vals)
    (hW01 : getSlotD hi1 c.sW0 = w0)
    (hw0 : w0 = ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz)
    (h1a : indAddr1Ok mem.size.toUInt64 (vals + (w0 &&& c.litMask)) = true)
    (hdj : (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + (w0 &&& c.litMask)) - indU32Addr wstk q0)
      = true) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
    let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1
    let bv := ld1 mem (vals + (w0 &&& c.litMask)).toUSize (indAddr1Ok_lt hsz h1a)
    ∃ pc7 hiB5, pc7.toNat = fn.entry.toNat + (c.bin + 7) ∧
      LocalSteps P c.binPc.toUSize hi1 mC (if bv - 1 < 0x7f then c.blPc.toUSize else pc7) hiB5 mC1 ∧
      hiB5.size = hi.size ∧ getSlotD hiB5 c.sP = p + 1 ∧ getSlotD hiB5 c.sQ = q + 1 ∧
      getSlotD hiB5 c.sBlk = (w0 &&& c.litMask) ∧
      getSlotD hiB5 c.sVptr = vals + (w0 &&& c.litMask) ∧ getSlotD hiB5 c.sBv = bv ∧
      (∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sBlk → s ≠ c.sVptr → s ≠ c.sBv →
        getSlotD hiB5 s = getSlotD hi1 s) := by
  have := c.hbin7
  have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
  have hmsC : mC.size = mem.size := indWatchMkMem_size ..
  have hszM : mC.size < USize.size := hmsC ▸ hsz
  have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
  let blk := w0 &&& c.litMask; let vptr := vals + blk
  let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz h1a)
  obtain ⟨sb0, hpb1⟩ := ind_step_addI hwf c.hcode c.hbin0 c.hBinPc (by omega) hszM hhi1
    (indOk hns1 c.hPLt) (indOk hns1 c.hPLt)
  rw [hP1, ind_u64_and_allOnes] at sb0
  let hiB1 := Frame.set hi1 c.sP (p + 1) (indOk hns1 c.hPLt) hhi1
  have hszB1 : hiB1.size = hi.size := (Frame.set_size ..).trans hsz1
  have ⟨hhiB1, hnsB1⟩ := indMeta hszB1 hhi hns
  obtain ⟨sb1, hpb2⟩ := ind_step_andI hwf c.hcode c.hbin1 hpb1 (by omega) hszM hhiB1
    (indOk hnsB1 c.hBlkLt) (indOk hnsB1 c.hW0Lt)
  dsimp only [hiB1] at sb1
  rw [getSlotD_set_ne (indOk hns1 c.hPLt) hhi1 (c.ne 5 0), hW01] at sb1
  let hiB2 := Frame.set hiB1 c.sBlk blk (indOk hnsB1 c.hBlkLt) hhiB1
  have hszB2 : hiB2.size = hi.size := (Frame.set_size ..).trans hszB1
  have ⟨hhiB2, hnsB2⟩ := indMeta hszB2 hhi hns
  have okA2 : Frame.SlotOk hiB2 c.a2 := by
    rcases indCommArg?_spec c.hcomm with ⟨ha2, _, _⟩ | ⟨_, ha2, _⟩
    · rw [ha2]; exact indOk hnsB2 c.hBlkLt
    · rw [ha2]; exact indOk hnsB2 c.hValsLt
  have okB2 : Frame.SlotOk hiB2 c.b2 := by
    rcases indCommArg?_spec c.hcomm with ⟨_, hb2, _⟩ | ⟨hb2, _, _⟩
    · rw [hb2]; exact indOk hnsB2 c.hValsLt
    · rw [hb2]; exact indOk hnsB2 c.hBlkLt
  obtain ⟨sb2, hpb3⟩ := ind_step_addM hwf c.hcode c.hbin2 hpb2 (by omega) hszM hhiB2
    (indOk hnsB2 c.hVptrLt) okA2 okB2
  have hvptrEq : getSlotD hiB2 c.a2 + getSlotD hiB2 c.b2 = vptr := by
    have hblkG : getSlotD hiB2 c.sBlk = blk := getSlotD_set_same (indOk hnsB1 c.hBlkLt) hhiB1
    have hvalsG : getSlotD hiB2 c.sVals = vals := by
      dsimp only [hiB2, hiB1]
      rw [getSlotD_set_ne (indOk hnsB1 c.hBlkLt) hhiB1 (c.ne 4 7),
        getSlotD_set_ne (indOk hns1 c.hPLt) hhi1 (c.ne 4 0), hVals1]
    rcases indCommArg?_spec c.hcomm with ⟨ha2, hb2, _⟩ | ⟨hb2, ha2, _⟩
    · rw [ha2, hb2, hblkG, hvalsG, UInt64.add_comm]
    · rw [ha2, hb2, hblkG, hvalsG]
  rw [hvptrEq] at sb2
  let hiB3 := Frame.set hiB2 c.sVptr vptr (indOk hnsB2 c.hVptrLt) hhiB2
  have hszB3 : hiB3.size = hi.size := (Frame.set_size ..).trans hszB2
  have ⟨hhiB3, hnsB3⟩ := indMeta hszB3 hhi hns
  have hfitV : (getSlotD hiB3 c.sVptr).toUSize.toNat < mC.size := by
    dsimp only [hiB3]; rw [getSlotD_set_same (indOk hnsB2 c.hVptrLt) hhiB2, hmsC]
    exact indAddr1Ok_lt hsz h1a
  obtain ⟨sb3, hpb4⟩ := ind_step_ld1 hwf c.hcode c.hbin3 hpb3 (by omega) hszM hhiB3
    (indOk hnsB3 c.hBvLt) (indOk hnsB3 c.hVptrLt) hfitV
  have hbvEq : ld1 mC (getSlotD hiB3 c.sVptr).toUSize hfitV = bv :=
    (ld1_off_congr (congrArg UInt64.toUSize (getSlotD_set_same (indOk hnsB2 c.hVptrLt) hhiB2)) hfitV
      (hmsC.symm ▸ indAddr1Ok_lt hsz h1a)).trans (indWatchMkMem_ld1 hsz hfit hqp0 hp0e hp0
      (UInt64.le_of_lt hltP) h1a hdj)
  rw [hbvEq] at sb3
  let hiB4 := Frame.set hiB3 c.sBv bv (indOk hnsB3 c.hBvLt) hhiB3
  have hszB4 : hiB4.size = hi.size := (Frame.set_size ..).trans hszB3
  have ⟨hhiB4, hnsB4⟩ := indMeta hszB4 hhi hns
  have hB4Pres : ∀ s : Slot, s ≠ c.sP → s ≠ c.sBlk → s ≠ c.sVptr → s ≠ c.sBv →
      getSlotD hiB4 s = getSlotD hi1 s := fun s hP hB hV hBv => by
    dsimp only [hiB4, hiB3, hiB2, hiB1]
    rw [getSlotD_set_ne (indOk hnsB3 c.hBvLt) hhiB3 hBv,
      getSlotD_set_ne (indOk hnsB2 c.hVptrLt) hhiB2 hV,
      getSlotD_set_ne (indOk hnsB1 c.hBlkLt) hhiB1 hB,
      getSlotD_set_ne (indOk hns1 c.hPLt) hhi1 hP]
  have hb4W0 : getSlotD hiB4 c.sW0 = w0 :=
    (hB4Pres _ (c.ne 5 0) (c.ne 5 7) (c.ne 5 8) (c.ne 5 9)).trans hW01
  have hb4Wstk : getSlotD hiB4 c.sWstk = wstk :=
    (hB4Pres _ (c.ne 3 0) (c.ne 3 7) (c.ne 3 8) (c.ne 3 9)).trans hWstk1
  have hb4Q : getSlotD hiB4 c.sQ = q :=
    (hB4Pres _ (c.ne 1 0) (c.ne 1 7) (c.ne 1 8) (c.ne 1 9)).trans hQ1
  have hstFit : (getSlotD hiB4 c.sWstk + (getSlotD hiB4 c.sQ <<< 2) + 0).toUSize.toNat + 3 <
    mC.size := by
    rw [hb4Wstk, hb4Q, UInt64.add_zero]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM ha.2.1
  obtain ⟨sb4, hpb5⟩ := ind_step_st4x hwf c.hcode c.hbin4 hpb4 (by omega) hszM hhiB4
    (indOk hnsB4 c.hW0Lt) (indOk hnsB4 c.hWstkLt) (indOk hnsB4 c.hQLt) hstFit
  let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1
  have hstMem : st4 mC (getSlotD hiB4 c.sWstk + (getSlotD hiB4 c.sQ <<< 2) + 0).toUSize
      (getSlotD hiB4 c.sW0) hstFit hszM = mC1 := by
    rw [hb4W0, hw0,
      st4_off_congr (show (getSlotD hiB4 c.sWstk + (getSlotD hiB4 c.sQ <<< 2) + 0).toUSize =
      (indU32Addr wstk q).toUSize by rw [hb4Wstk, hb4Q, UInt64.add_zero]; rfl) _ _]
    exact indWatchMkMem_step hsz hfit hqp0 hp0 hltP hqEq
  rw [hstMem] at sb4
  have hms1 : mC1.size = mem.size := indWatchMkMem_size ..
  have hszM1 : mC1.size < USize.size := hms1 ▸ hsz
  obtain ⟨sb5, hpb6⟩ := ind_step_addI hwf c.hcode c.hbin5 hpb5 (by omega) hszM1 hhiB4
    (indOk hnsB4 c.hQLt) (indOk hnsB4 c.hQLt)
  rw [hb4Q, ind_u64_and_allOnes] at sb5
  let hiB5 := Frame.set hiB4 c.sQ (q + 1) (indOk hnsB4 c.hQLt) hhiB4
  have hszB5 : hiB5.size = hi.size := (Frame.set_size ..).trans hszB4
  have ⟨hhiB5, hnsB5⟩ := indMeta hszB5 hhi hns
  obtain ⟨sb6, hpb7⟩ := ind_step_jsgt8 hwf c.hcode c.hbin6 hpb6 (by omega) hszM1 hhiB5
    (indOk hnsB5 c.hBvLt)
  have hbv5 : getSlotD hiB5 c.sBv = bv := by
    dsimp only [hiB5, hiB4]
    rw [getSlotD_set_ne (indOk hnsB4 c.hQLt) hhiB4 (c.ne 9 1),
      getSlotD_set_same (indOk hnsB3 c.hBvLt) hhiB3]
  have hbvMask : bv &&& 0xff = bv := by
    unfold bv ld1
    have hlt8 : (mem.uget vptr.toUSize (indAddr1Ok_lt hsz h1a)).toNat < 2 ^ 8 := UInt8.toNat_lt _
    apply UInt64.toNat.inj; rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
    change _ &&& (2 ^ 8 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt8]
  rw [hbv5, hbvMask] at sb6
  exact ⟨_, hiB5, hpb7, (((((sb0.trans sb1).trans sb2).trans sb3).trans sb4).trans sb5).trans sb6,
    hszB5,
    by dsimp only [hiB5, hiB4, hiB3, hiB2, hiB1]
       rw [getSlotD_set_ne (indOk hnsB4 c.hQLt) hhiB4 (c.ne 0 1),
         getSlotD_set_ne (indOk hnsB3 c.hBvLt) hhiB3 (c.ne 0 9),
         getSlotD_set_ne (indOk hnsB2 c.hVptrLt) hhiB2 (c.ne 0 8),
         getSlotD_set_ne (indOk hnsB1 c.hBlkLt) hhiB1 (c.ne 0 7),
         getSlotD_set_same (indOk hns1 c.hPLt) hhi1],
    getSlotD_set_same (indOk hnsB4 c.hQLt) hhiB4,
    by dsimp only [hiB5, hiB4, hiB3, hiB2]
       rw [getSlotD_set_ne (indOk hnsB4 c.hQLt) hhiB4 (c.ne 7 1),
         getSlotD_set_ne (indOk hnsB3 c.hBvLt) hhiB3 (c.ne 7 9),
         getSlotD_set_ne (indOk hnsB2 c.hVptrLt) hhiB2 (c.ne 7 8),
         getSlotD_set_same (indOk hnsB1 c.hBlkLt) hhiB1],
    by dsimp only [hiB5, hiB4, hiB3]
       rw [getSlotD_set_ne (indOk hnsB4 c.hQLt) hhiB4 (c.ne 8 1),
         getSlotD_set_ne (indOk hnsB3 c.hBvLt) hhiB3 (c.ne 8 9),
         getSlotD_set_same (indOk hnsB2 c.hVptrLt) hhiB2],
    hbv5, fun s hP hQ hB hV hBv => by
      dsimp only [hiB5]; rw [getSlotD_set_ne (indOk hnsB4 c.hQLt) hhiB4 hQ]
      exact hB4Pres s hP hB hV hBv⟩
private theorem watchSkip_large_body {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (c : WatchSkipCtx P fn slice) {pc2 : USize} {hi hi1 mem : ByteArray}
    {wstk vals q0 p0 endV p q w0 : UInt64}
    (hwf : Prog.wf P = true) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) (hp0 : p0 ≤ p) (hltP : p < endV) (hlt1 : p + 1 < endV)
    (hqEq : q = q0 + (p - p0)) (hpc2 : pc2.toNat = fn.entry.toNat + (c.st + 2))
    (hsz1 : hi1.size = hi.size) (hP1 : getSlotD hi1 c.sP = p) (hQ1 : getSlotD hi1 c.sQ = q)
    (hEnd1 : getSlotD hi1 c.sEnd = endV) (hWstk1 : getSlotD hi1 c.sWstk = wstk)
    (hVals1 : getSlotD hi1 c.sVals = vals) (hW01 : getSlotD hi1 c.sW0 = w0)
    (hw0 : w0 = ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz)
    (h1a : indAddr1Ok mem.size.toUInt64 (vals + w0) = true)
    (hdj : (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + w0) - indU32Addr wstk q0) = true) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    let lv := ld1 mem (vals + w0).toUSize (indAddr1Ok_lt hsz h1a)
    let cref := ld4 mem (indU32Addr wstk (p + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz
    (¬ lv - 1 < 0x7f → ∃ pc5 hi3, pc5.toNat = fn.entry.toNat + (c.st + 5) ∧
      LocalSteps P pc2 hi1 mC pc5 hi3 mC ∧ hi3.size = hi.size ∧
      getSlotD hi3 c.sP = p + 2 ∧ getSlotD hi3 c.sQ = q ∧
      getSlotD hi3 c.sW0 = w0 ∧ getSlotD hi3 c.sCref = cref ∧
      (∀ s : Slot, s ≠ c.sP → s ≠ c.sCref → getSlotD hi3 s = getSlotD hi1 s)) ∧
    (lv - 1 < 0x7f →
      have ha1 := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
      have ha2 := indWatchPQ_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
      have hp2Eq : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
      let mC2 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 2)
        (hp2Eq ▸ ha2.2.2.1) (hp2Eq ▸ ha2.2.2.2.1)
      ∃ pcK4 hi4, pcK4.toNat = fn.entry.toNat + (c.kl + 4) ∧
        LocalSteps P pc2 hi1 mC (if p + 2 < endV then c.backPcK.toUSize else pcK4) hi4 mC2 ∧
        hi4.size = hi.size ∧ getSlotD hi4 c.sP = p + 2 ∧ getSlotD hi4 c.sQ = q + 2 ∧
        q + 2 = q0 + (p + 2 - p0) ∧
        (∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sCref → getSlotD hi4 s = getSlotD hi1 s)) := by
  have := c.hst5; have := c.hkl4
  have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
  have hmsC : mC.size = mem.size := indWatchMkMem_size ..
  have hszM : mC.size < USize.size := hmsC ▸ hsz
  have ha1 := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
  have ha2 := indWatchPQ_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
  have hp2Eq : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  let cref := ld4 mem (indU32Addr wstk (p + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz
  let lv := ld1 mem (vals + w0).toUSize (indAddr1Ok_lt hsz h1a)
  have hfitC2 : (indU32Addr (getSlotD hi1 c.sWstk) (getSlotD hi1 c.sP + 1)).toUSize.toNat + 3 <
    mC.size := by
    rw [hWstk1, hP1]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM hlt1
  obtain ⟨st2, hpc3⟩ := ind_step_ld4x_disp4 hwf c.hcode c.hs2 hpc2 (by omega) hszM hhi1
    (indOk hns1 c.hCrefLt) (indOk hns1 c.hWstkLt) (indOk hns1 c.hPLt) hfitC2
  have hcrefEq : ld4 mC (indU32Addr (getSlotD hi1 c.sWstk) (getSlotD hi1 c.sP + 1)).toUSize hfitC2
    hszM = cref :=
    (ld4_off_congr (by rw [hWstk1, hP1]) hfitC2 (indWatchAddr4_ok (hmsC ▸ hfit) hszM hlt1)).trans
      (indWatchMkMem_ld4 hsz hfit hqp0 hp0 (UInt64.le_of_lt hltP)
        (UInt64.le_iff_toNat_le.mpr (by omega)) hlt1)
  rw [hcrefEq] at st2
  let hi2 := Frame.set hi1 c.sCref cref (indOk hns1 c.hCrefLt) hhi1
  have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
  have ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
  obtain ⟨st3, hpc4⟩ := ind_step_addI hwf c.hcode c.hs3 hpc3 (by omega) hszM hhi2
    (indOk hns2 c.hPLt) (indOk hns2 c.hPLt)
  dsimp only [hi2] at st3
  rw [getSlotD_set_ne (indOk hns1 c.hCrefLt) hhi1 (c.ne 0 6), hP1, ind_u64_and_allOnes] at st3
  let hi3 := Frame.set hi2 c.sP (p + 2) (indOk hns2 c.hPLt) hhi2
  have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
  have ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
  have h3Pres : ∀ s : Slot, s ≠ c.sP → s ≠ c.sCref → getSlotD hi3 s = getSlotD hi1 s :=
    fun s hP hCr => by
      dsimp only [hi3, hi2]
      rw [getSlotD_set_ne (indOk hns2 c.hPLt) hhi2 hP,
        getSlotD_set_ne (indOk hns1 c.hCrefLt) hhi1 hCr]
  have h3Vals : getSlotD hi3 c.sVals = vals := (h3Pres _ (c.ne 4 0) (c.ne 4 6)).trans hVals1
  have h3W0 : getSlotD hi3 c.sW0 = w0 := (h3Pres _ (c.ne 5 0) (c.ne 5 6)).trans hW01
  have h3Wstk : getSlotD hi3 c.sWstk = wstk := (h3Pres _ (c.ne 3 0) (c.ne 3 6)).trans hWstk1
  have h3Q : getSlotD hi3 c.sQ = q := (h3Pres _ (c.ne 1 0) (c.ne 1 6)).trans hQ1
  have h3End : getSlotD hi3 c.sEnd = endV := (h3Pres _ (c.ne 2 0) (c.ne 2 6)).trans hEnd1
  have h3Cref : getSlotD hi3 c.sCref = cref := by
    dsimp only [hi3, hi2]
    rw [getSlotD_set_ne (indOk hns2 c.hPLt) hhi2 (c.ne 6 0),
      getSlotD_set_same (indOk hns1 c.hCrefLt) hhi1]
  have hfitJv : (getSlotD hi3 c.sVals + getSlotD hi3 c.sW0).toUSize.toNat < mC.size := by
    rw [h3Vals, h3W0, hmsC]; exact indAddr1Ok_lt hsz h1a
  obtain ⟨hst4, hpc5⟩ := ind_step_jvgt hwf c.hcode c.hs4 hpc4 (by omega) hszM hhi3
    (indOk hns3 c.hValsLt) (indOk hns3 c.hW0Lt) hfitJv
  have hlvEq : ld1 mC (getSlotD hi3 c.sVals + getSlotD hi3 c.sW0).toUSize hfitJv = lv :=
    (ld1_off_congr (congrArg UInt64.toUSize (by rw [h3Vals, h3W0])) hfitJv
      (hmsC.symm ▸ indAddr1Ok_lt hsz h1a)).trans (indWatchMkMem_ld1 hsz hfit hqp0 hp0e hp0
      (UInt64.le_of_lt hltP) h1a hdj)
  rw [hlvEq] at hst4
  have hsteps3 := (st2.trans st3).trans hst4
  refine ⟨fun hnsat => ?_, fun hsat => ?_⟩
  · change LocalSteps P pc2 hi1 mC
      (if lv - 1 < 0x7f then c.klPc.toUSize else pc2 + 1 + 1 + 1) hi3 mC at hsteps3
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnsat)] at hsteps3
    exact ⟨_, hi3, hpc5, hsteps3, hsz3, getSlotD_set_same (indOk hns2 c.hPLt) hhi2, h3Q, h3W0,
      h3Cref, h3Pres⟩
  · change LocalSteps P pc2 hi1 mC
      (if lv - 1 < 0x7f then c.klPc.toUSize else pc2 + 1 + 1 + 1) hi3 mC at hsteps3
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsat)] at hsteps3
    have hst0Fit : (getSlotD hi3 c.sWstk + (getSlotD hi3 c.sQ <<< 2) + 0).toUSize.toNat + 3 <
      mC.size := by
      rw [h3Wstk, h3Q, UInt64.add_zero]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM ha1.2.1
    obtain ⟨skl0, hpkl1⟩ := ind_step_st4x hwf c.hcode c.hkl0 c.hKlPc (by omega) hszM hhi3
      (indOk hns3 c.hW0Lt) (indOk hns3 c.hWstkLt) (indOk hns3 c.hQLt) hst0Fit
    let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha1.2.2.1 ha1.2.2.2.1
    have hst0Mem : st4 mC (getSlotD hi3 c.sWstk + (getSlotD hi3 c.sQ <<< 2) + 0).toUSize
        (getSlotD hi3 c.sW0) hst0Fit hszM = mC1 := by
      rw [h3W0, hw0,
        st4_off_congr (show (getSlotD hi3 c.sWstk + (getSlotD hi3 c.sQ <<< 2) + 0).toUSize =
        (indU32Addr wstk q).toUSize by rw [h3Wstk, h3Q, UInt64.add_zero]; rfl) _ _]
      exact indWatchMkMem_step hsz hfit hqp0 hp0 hltP hqEq
    rw [hst0Mem] at skl0
    have hms1 : mC1.size = mem.size := indWatchMkMem_size ..
    have hszM1 : mC1.size < USize.size := hms1 ▸ hsz
    have hqDisp4 : wstk + (q <<< 2) + 4 = indU32Addr wstk (q + 1) := by
      unfold indU32Addr
      have hsh : (q + 1) <<< 2 = (q <<< 2) + 4 := UInt64.toNat.inj (by
        simp only [UInt64.toNat_shiftLeft, UInt64.toNat_add, show (2 : UInt64).toNat % 64 =
          2 from rfl,
          show (1 : UInt64).toNat = 1 from rfl, show (4 : UInt64).toNat =
            4 from rfl, Nat.shiftLeft_eq]; omega)
      rw [hsh, UInt64.add_assoc]
    have hst1Fit : (getSlotD hi3 c.sWstk + (getSlotD hi3 c.sQ <<< 2) + 4).toUSize.toNat + 3 <
      mC1.size := by
      rw [h3Wstk, h3Q, hqDisp4]; exact indWatchAddr4_ok (hms1 ▸ hfit) hszM1 ha2.2.1
    obtain ⟨skl1, hpkl2⟩ := ind_step_st4x hwf c.hcode c.hkl1 hpkl1 (by omega) hszM1 hhi3
      (indOk hns3 c.hCrefLt) (indOk hns3 c.hWstkLt) (indOk hns3 c.hQLt) hst1Fit
    let mC2 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 2) (hp2Eq ▸ ha2.2.2.1) (hp2Eq
      ▸ ha2.2.2.2.1)
    have hst1Mem : st4 mC1 (getSlotD hi3 c.sWstk + (getSlotD hi3 c.sQ <<< 2) + 4).toUSize
        (getSlotD hi3 c.sCref) hst1Fit hszM1 = mC2 := by
      rw [h3Cref,
        st4_off_congr (show (getSlotD hi3 c.sWstk + (getSlotD hi3 c.sQ <<< 2) + 4).toUSize =
        (indU32Addr wstk (q + 1)).toUSize by rw [h3Wstk, h3Q, hqDisp4]) _ _]
      have hstep2 := indWatchMkMem_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
      exact hstep2.trans (indWatchMkMem_congr hp2Eq ..)
    rw [hst1Mem] at skl1
    have hms2 : mC2.size = mem.size := indWatchMkMem_size ..
    have hszM2 : mC2.size < USize.size := hms2 ▸ hsz
    obtain ⟨skl2, hpkl3⟩ := ind_step_addI hwf c.hcode c.hkl2 hpkl2 (by omega) hszM2 hhi3
      (indOk hns3 c.hQLt) (indOk hns3 c.hQLt)
    rw [h3Q, ind_u64_and_allOnes] at skl2
    let hi4 := Frame.set hi3 c.sQ (q + 2) (indOk hns3 c.hQLt) hhi3
    have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
    have ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns
    obtain ⟨skl3, hpkl4⟩ := sc_step_jult hwf c.hcode c.hkl3 hpkl3 (by omega) hszM2 hhi4
      (indOk hns4 c.hPLt) (indOk hns4 c.hEndLt)
    have h4P : getSlotD hi4 c.sP = p + 2 := by
      dsimp only [hi4, hi3]
      rw [getSlotD_set_ne (indOk hns3 c.hQLt) hhi3 (c.ne 0 1),
        getSlotD_set_same (indOk hns2 c.hPLt) hhi2]
    have h4End : getSlotD hi4 c.sEnd = endV := by
      dsimp only [hi4]; rw [getSlotD_set_ne (indOk hns3 c.hQLt) hhi3 (c.ne 2 1), h3End]
    rw [h4P, h4End] at skl3
    have hq2Eq : q + 2 = q0 + (p + 2 - p0) := by
      have h := ha2.2.2.2.2; rw [UInt64.add_assoc] at h; rw [hp2Eq] at h; exact h
    exact ⟨_, hi4, hpkl4, (((hsteps3.trans skl0).trans skl1).trans skl2).trans skl3, hsz4, h4P,
      getSlotD_set_same (indOk hns3 c.hQLt) hhi3, hq2Eq, fun s hP hQ hCr => by
        dsimp only [hi4]; rw [getSlotD_set_ne (indOk hns3 c.hQLt) hhi3 hQ]; exact h3Pres s hP hCr⟩
private def WatchSkipPost {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (c : WatchSkipCtx P fn slice) (hi mem : ByteArray) (wstk vals q0 p0 endV : UInt64)
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) (pcC : USize) (hiC : ByteArray) (p : UInt64)
    (hp0 : p0 ≤ p) (hltP : p < endV) (resP : UInt64) : Prop :=
  let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
  (resP = endV →
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + c.endOff ∧
      LocalSteps P pcC hiC mC pcEnd hiEnd
        (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 endV hp0e (UInt64.le_refl endV)) ∧
      hiEnd.size = hi.size ∧ getSlotD hiEnd c.sP = endV ∧ getSlotD hiEnd c.sQ = q0 + (endV - p0) ∧
      (∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sW0 → s ≠ c.sCref → s ≠ c.sBlk →
        s ≠ c.sVptr → s ≠ c.sBv → getSlotD hiEnd s = getSlotD hiC s)) ∧
  (∀ (hltR : resP < endV),
    let wR := ld4 mem (indU32Addr wstk resP).toUSize (indWatchAddr4_ok hfit hsz hltR) hsz
    p0 ≤ resP ∧
    ((wR &&& c.binMask) != 0 →
      ∃ (h1 : indAddr1Ok mem.size.toUInt64 (vals + (wR &&& c.litMask)) = true)
        (hp1 : p0 ≤ resP + 1) (hp1e : resP + 1 ≤ endV),
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (c.bin + 7) ∧
          LocalSteps P pcC hiC mC pcEnd hiEnd
            (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (resP + 1) hp1 hp1e) ∧
          hiEnd.size = hi.size ∧ getSlotD hiEnd c.sP = resP + 1 ∧
          getSlotD hiEnd c.sQ = q0 + (resP + 1 - p0) ∧
          getSlotD hiEnd c.sBlk = (wR &&& c.litMask) ∧
          getSlotD hiEnd c.sVptr = vals + (wR &&& c.litMask) ∧
          getSlotD hiEnd c.sBv =
            ld1 mem (vals + (wR &&& c.litMask)).toUSize (indAddr1Ok_lt hsz h1) ∧
          (∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sW0 → s ≠ c.sCref → s ≠ c.sBlk →
            s ≠ c.sVptr → s ≠ c.sBv → getSlotD hiEnd s = getSlotD hiC s)) ∧
    (¬ ((wR &&& c.binMask) != 0) →
      ∃ (hlt1 : resP + 1 < endV) (hpre : p0 ≤ resP),
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (c.st + 5) ∧
          LocalSteps P pcC hiC mC pcEnd hiEnd
            (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 resP hpre (UInt64.le_of_lt hltR)) ∧
          hiEnd.size = hi.size ∧ getSlotD hiEnd c.sP = resP + 2 ∧
          getSlotD hiEnd c.sQ = q0 + (resP - p0) ∧ getSlotD hiEnd c.sW0 = wR ∧
          getSlotD hiEnd c.sCref = ld4 mem (indU32Addr wstk (resP + 1)).toUSize
            (indWatchAddr4_ok hfit hsz hlt1) hsz ∧
          (∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sW0 → s ≠ c.sCref → s ≠ c.sBlk →
            s ≠ c.sVptr → s ≠ c.sBv → getSlotD hiEnd s = getSlotD hiC s)))
private theorem checkIndWatchSkipAt_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (c : WatchSkipCtx P fn slice) {hi mem : ByteArray} {wstk vals q0 p0 endV : UInt64}
    (hwf : Prog.wf P = true) (hsz : mem.size < USize.size) (hszEq : mem.usize.toUInt64 =
      mem.size.toUInt64)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size) (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray) (p q : UInt64) (hp0 : p0 ≤ p) (hltP : p < endV),
      hiC.size = hi.size → pcC.toNat = fn.entry.toNat + c.st →
      getSlotD hiC c.sP = p → getSlotD hiC c.sQ = q → q = q0 + (p - p0) →
      getSlotD hiC c.sEnd = endV → getSlotD hiC c.sWstk = wstk → getSlotD hiC c.sVals = vals →
      endV.toNat - p.toNat ≤ n →
      let resP := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        c.binMask c.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit p
      resP ≠ 0xffffffffffffffff →
      WatchSkipPost c hi mem wstk vals q0 p0 endV hsz hfit hqp0 hp0e pcC hiC p hp0 hltP resP := by
  intro n; induction n with
  | zero => intro _ _ p _ _ hlt _ _ _ _ _ _ _ _ hle _ _; have : p.toNat < endV.toNat := hlt; omega
  | succ m ih =>
    intro pcC hiC p q hp0 hltP hszC hpcC hPC hQC hqEq hEndC hWstkC hValsC hle resP hneFail
    dsimp only [resP] at hneFail ⊢
    have := c.hst5; have := c.hkl4; have := c.hbl1
    have ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    have hmsC : mC.size = mem.size := indWatchMkMem_size ..
    have hszM : mC.size < USize.size := hmsC ▸ hsz
    have hfitC : (indU32Addr (getSlotD hiC c.sWstk) (getSlotD hiC c.sP)).toUSize.toNat + 3 <
      mC.size := by
      rw [hWstkC, hPC]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM hltP
    obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf c.hcode c.hs0 hpcC (by omega) hszM hhiC
      (indOk hnsC c.hW0Lt) (indOk hnsC c.hWstkLt) (indOk hnsC c.hPLt) hfitC
    let w0 := ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz
    have hw0Eq : ld4 mC (indU32Addr (getSlotD hiC c.sWstk) (getSlotD hiC c.sP)).toUSize hfitC hszM
      = w0 :=
      (ld4_off_congr (by rw [hWstkC, hPC]) hfitC (indWatchAddr4_ok (hmsC ▸ hfit) hszM hltP)).trans
        (indWatchMkMem_ld4 hsz hfit hqp0 hp0 (UInt64.le_of_lt hltP) (UInt64.le_refl p) hltP)
    rw [hw0Eq] at st0
    let hi1 := Frame.set hiC c.sW0 w0 (indOk hnsC c.hW0Lt) hhiC
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
    have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
    obtain ⟨st1, hpc2⟩ :=
      ind_step_jtst hwf c.hcode c.hs1 hpc1 (by omega) hszM hhi1 (indOk hns1 c.hW0Lt)
    dsimp only [hi1] at st1; rw [getSlotD_set_same (indOk hnsC c.hW0Lt) hhiC] at st1
    have hP1 : getSlotD hi1 c.sP = p := by
      dsimp only [hi1]; rw [getSlotD_set_ne (indOk hnsC c.hW0Lt) hhiC (c.ne 0 5), hPC]
    have hQ1 : getSlotD hi1 c.sQ = q := by
      dsimp only [hi1]; rw [getSlotD_set_ne (indOk hnsC c.hW0Lt) hhiC (c.ne 1 5), hQC]
    have hEnd1 : getSlotD hi1 c.sEnd = endV := by
      dsimp only [hi1]; rw [getSlotD_set_ne (indOk hnsC c.hW0Lt) hhiC (c.ne 2 5), hEndC]
    have hWstk1 : getSlotD hi1 c.sWstk = wstk := by
      dsimp only [hi1]; rw [getSlotD_set_ne (indOk hnsC c.hW0Lt) hhiC (c.ne 3 5), hWstkC]
    have hVals1 : getSlotD hi1 c.sVals = vals := by
      dsimp only [hi1]; rw [getSlotD_set_ne (indOk hnsC c.hW0Lt) hhiC (c.ne 4 5), hValsC]
    have hUnf : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        c.binMask c.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit p =
        (if (w0 &&& c.binMask) != 0 then
          if h1 : indAddr1Ok mem.usize.toUInt64 (vals + (w0 &&& c.litMask)) &&
              (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + (w0 &&& c.litMask)) - indU32Addr wstk
                q0) then
            if ld1 mem (vals + (w0 &&& c.litMask)).toUSize
                (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1).1)) - 1 < 0x7f then
              indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
                c.binMask c.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit (p + 1)
            else p
          else 0xffffffffffffffff
        else if hlt1 : p + 1 < endV then
          if h1 : indAddr1Ok mem.usize.toUInt64 (vals + w0) &&
              (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + w0) - indU32Addr wstk q0) then
            if ld1 mem (vals + w0).toUSize
                (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1).1)) - 1 < 0x7f then
              indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
                c.binMask c.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit (p + 2)
            else p
          else 0xffffffffffffffff
        else 0xffffffffffffffff) := by
      conv =>
        lhs
        unfold indWatchSkipScanFast
        simp only [hltP, ↓reduceDIte]
    by_cases hbin : ((w0 &&& c.binMask) != 0) = true
    · simp only [hbin, ↓reduceIte] at st1 hUnf
      by_cases h1 : (indAddr1Ok mem.usize.toUInt64 (vals + (w0 &&& c.litMask)) &&
          (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + (w0 &&& c.litMask)) - indU32Addr wstk q0))
            = true
      · rw [dite_eq_left h1] at hUnf
        have h1P := Bool.and_eq_true .. |>.mp h1
        have h1a : indAddr1Ok mem.size.toUInt64 (vals + (w0 &&& c.litMask)) = true := hszEq ▸ h1P.1
        have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
        obtain ⟨pc7, hiB5, hpb7, hsb, hszB5, hB5P, hB5Q, hB5Blk, hB5Vp, hB5Bv, hB5Pr1⟩ :=
          watchSkip_bin_body c hwf hsz hhi hns hfit hqp0 hp0e hp0 hltP hqEq hsz1 hP1 hQ1
            hWstk1 hVals1 (getSlotD_set_same _ hhiC) rfl h1a h1P.2
        have hB5Pres : ∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sW0 → s ≠ c.sCref → s ≠ c.sBlk →
            s ≠ c.sVptr → s ≠ c.sBv → getSlotD hiB5 s = getSlotD hiC s :=
          fun s hP hQ hW0 _ hB hV hBv => (hB5Pr1 s hP hQ hB hV hBv).trans (getSlotD_set_ne _ hhiC
            hW0)
        have hstepsB := (st0.trans st1).trans hsb
        let bv := ld1 mem (vals + (w0 &&& c.litMask)).toUSize (indAddr1Ok_lt hsz h1a)
        by_cases hsat : bv - 1 < 0x7f
        · change _ = (if bv - 1 < 0x7f then _ else _) at hUnf
          change LocalSteps P pcC hiC mC (if bv - 1 < 0x7f then _ else _) _ _ at hstepsB
          rw [ite_eq_left_of_eq_true _ _ (eq_true hsat)] at hstepsB hUnf
          let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1
          have hms1 : mC1.size = mem.size := indWatchMkMem_size ..
          have ⟨hhiB5, hnsB5⟩ := indMeta hszB5 hhi hns
          obtain ⟨sbl0, hpbl1⟩ :=
            sc_step_jult hwf c.hcode c.hbl0 c.hBlPc (by omega) (hms1 ▸ hsz) hhiB5
            (indOk hnsB5 c.hPLt) (indOk hnsB5 c.hEndLt)
          have hB5End : getSlotD hiB5 c.sEnd = endV := (hB5Pr1 _ (c.ne 2 0) (c.ne 2 1)
            (c.ne 2 7) (c.ne 2 8) (c.ne 2 9)).trans hEnd1
          rw [hB5P, hB5End] at sbl0
          by_cases hlt1 : p + 1 < endV
          · simp only [hlt1, ↓reduceIte] at sbl0
            have hrec := ih c.backPcBl.toUSize hiB5 (p + 1) (q + 1) ha.2.2.1 hlt1 hszB5 c.hBackBl
              hB5P hB5Q ha.2.2.2.2 hB5End
              ((hB5Pr1 _ (c.ne 3 0) (c.ne 3 1) (c.ne 3 7) (c.ne 3 8) (c.ne 3 9)).trans hWstk1)
              ((hB5Pr1 _ (c.ne 4 0) (c.ne 4 1) (c.ne 4 7) (c.ne 4 8) (c.ne 4 9)).trans hVals1)
              (by omega) (hUnf ▸ hneFail)
            rw [hUnf]; unfold WatchSkipPost at hrec ⊢
            refine ⟨fun hE => ?_, fun hltR => ?_⟩
            · obtain ⟨pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hPrE⟩ := hrec.1 hE
              exact ⟨pcE, hiE, hpcE, (hstepsB.trans sbl0).trans hst2, hszE, hPE, hQE,
                fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (hB5Pres s a b c' d e f g)⟩
            · obtain ⟨hp0R, hBinR, hLrgR⟩ := hrec.2 hltR
              refine ⟨hp0R, fun hbR => ?_, fun hlR => ?_⟩
              · obtain ⟨h1R, hp1R, hp1eR, pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hBlkE, hVpE, hBvE,
                hPrE⟩ := hBinR hbR
                exact ⟨h1R, hp1R, hp1eR, pcE, hiE, hpcE, (hstepsB.trans sbl0).trans hst2, hszE,
                  hPE, hQE, hBlkE, hVpE, hBvE,
                  fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (hB5Pres s a b c' d e f g)⟩
              · obtain ⟨hlt1R, hpreR, pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hW0E, hCrE, hPrE⟩ :=
                hLrgR hlR
                exact ⟨hlt1R, hpreR, pcE, hiE, hpcE, (hstepsB.trans sbl0).trans hst2, hszE, hPE,
                  hQE, hW0E, hCrE,
                  fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (hB5Pres s a b c' d e f g)⟩
          · simp only [hlt1, ↓reduceIte] at sbl0
            have hp1Eq : p + 1 = endV := UInt64.toNat.inj (by
              have : (p + 1).toNat ≤ endV.toNat := ha.2.2.2.1
              have : ¬ (p + 1).toNat < endV.toNat := hlt1; omega)
            have hEndUnf : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2)
              endV
                c.binMask c.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit (p + 1) =
                  endV := by
              conv =>
                lhs
                unfold indWatchSkipScanFast
                simp only [hlt1, ↓reduceDIte]
              exact hp1Eq
            rw [hEndUnf] at hUnf
            have sbl1 := ind_step_jmp c.hcode c.hbl1i hpbl1 (hms1 ▸ hsz) hhiB5
            have hmEnd : mC1 =
              indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 endV hp0e (UInt64.le_refl endV) :=
              indWatchMkMem_congr hp1Eq ..
            rw [hUnf]; unfold WatchSkipPost
            exact ⟨fun _ => ⟨c.endPcK.toUSize, hiB5, c.hEndPc,
              hmEnd ▸ ((hstepsB.trans sbl0).trans sbl1),
              hszB5, hB5P.trans hp1Eq, by rw [hB5Q, ha.2.2.2.2, hp1Eq], hB5Pres⟩,
              fun hltR => absurd hltR (UInt64.lt_irrefl _)⟩
        · change _ = (if bv - 1 < 0x7f then _ else _) at hUnf
          change LocalSteps P pcC hiC mC (if bv - 1 < 0x7f then _ else _) _ _ at hstepsB
          rw [ite_eq_right_of_eq_false _ _ (eq_false hsat)] at hstepsB hUnf
          rw [hUnf]; unfold WatchSkipPost
          exact ⟨fun hE => absurd (hE ▸ hltP) (UInt64.lt_irrefl _), fun _ =>
            ⟨hp0, fun _ => ⟨h1a, ha.2.2.1, ha.2.2.2.1, pc7, hiB5, hpb7, hstepsB, hszB5, hB5P,
              hB5Q.trans ha.2.2.2.2, hB5Blk, hB5Vp, hB5Bv, hB5Pres⟩, fun hnb => absurd hbin hnb⟩⟩
      · rw [dite_eq_right h1] at hUnf; exact absurd hUnf hneFail
    · have hbinF : ((w0 &&& c.binMask) != 0) = false := Bool.eq_false_iff.mpr hbin
      simp only [hbinF, Bool.false_eq_true, ↓reduceIte] at st1 hUnf
      by_cases hlt1 : p + 1 < endV
      · rw [dite_eq_left hlt1] at hUnf
        by_cases h1 : (indAddr1Ok mem.usize.toUInt64 (vals + w0) &&
            (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + w0) - indU32Addr wstk q0)) = true
        · rw [dite_eq_left h1] at hUnf
          have h1P := Bool.and_eq_true .. |>.mp h1
          have h1a : indAddr1Ok mem.size.toUInt64 (vals + w0) = true := hszEq ▸ h1P.1
          have hbody := watchSkip_large_body c hwf hsz hhi hns hfit hqp0 hp0e hp0 hltP hlt1 hqEq
            hpc2 hsz1 hP1 hQ1 hEnd1 hWstk1 hVals1 (getSlotD_set_same _ hhiC) rfl h1a h1P.2
          let lv := ld1 mem (vals + w0).toUSize (indAddr1Ok_lt hsz h1a)
          by_cases hsat : lv - 1 < 0x7f
          · change _ = (if lv - 1 < 0x7f then _ else _) at hUnf
            rw [ite_eq_left_of_eq_true _ _ (eq_true hsat)] at hUnf
            have ha1 := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
            have ha2 := indWatchPQ_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
            have hp2Eq : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
            obtain ⟨pcK4, hi4, hpkl4, hskl, hsz4, h4P, h4Q, hq2Eq, h4Pr1⟩ := hbody.2 hsat
            have h4Pres : ∀ s : Slot, s ≠ c.sP → s ≠ c.sQ → s ≠ c.sW0 → s ≠ c.sCref → s ≠ c.sBlk →
                s ≠ c.sVptr → s ≠ c.sBv → getSlotD hi4 s = getSlotD hiC s :=
              fun s hP hQ hW0 hCr _ _ _ => (h4Pr1 s hP hQ hCr).trans (getSlotD_set_ne _ hhiC hW0)
            have hstepsKl := (st0.trans st1).trans hskl
            let mC2 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 2) (hp2Eq ▸ ha2.2.2.1)
              (hp2Eq ▸ ha2.2.2.2.1)
            have hms2 : mC2.size = mem.size := indWatchMkMem_size ..
            have ⟨hhi4, _⟩ := indMeta hsz4 hhi hns
            by_cases hlt2 : p + 2 < endV
            · simp only [hlt2, ↓reduceIte] at hstepsKl
              have hp2N : (p + 2).toNat = p.toNat + 2 := by rw [← hp2Eq, ha2.1, ha1.1]
              have hrec := ih c.backPcK.toUSize hi4 (p + 2) (q + 2) (hp2Eq ▸ ha2.2.2.1) hlt2 hsz4
                c.hBackK h4P h4Q hq2Eq
                ((h4Pr1 _ (c.ne 2 0) (c.ne 2 1) (c.ne 2 6)).trans hEnd1)
                ((h4Pr1 _ (c.ne 3 0) (c.ne 3 1) (c.ne 3 6)).trans hWstk1)
                ((h4Pr1 _ (c.ne 4 0) (c.ne 4 1) (c.ne 4 6)).trans hVals1)
                (by omega) (hUnf ▸ hneFail)
              rw [hUnf]; unfold WatchSkipPost at hrec ⊢
              refine ⟨fun hE => ?_, fun hltR => ?_⟩
              · obtain ⟨pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hPrE⟩ := hrec.1 hE
                exact ⟨pcE, hiE, hpcE, hstepsKl.trans hst2, hszE, hPE, hQE,
                  fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (h4Pres s a b c' d e f g)⟩
              · obtain ⟨hp0R, hBinR, hLrgR⟩ := hrec.2 hltR
                refine ⟨hp0R, fun hbR => ?_, fun hlR => ?_⟩
                · obtain ⟨h1R, hp1R, hp1eR, pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hBlkE, hVpE,
                  hBvE, hPrE⟩ := hBinR hbR
                  exact ⟨h1R, hp1R, hp1eR, pcE, hiE, hpcE, hstepsKl.trans hst2, hszE, hPE, hQE,
                    hBlkE, hVpE, hBvE,
                    fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (h4Pres s a b c' d e f g)⟩
                · obtain ⟨hlt1R, hpreR, pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hW0E, hCrE, hPrE⟩ :=
                  hLrgR hlR
                  exact ⟨hlt1R, hpreR, pcE, hiE, hpcE, hstepsKl.trans hst2, hszE, hPE, hQE, hW0E,
                    hCrE,
                    fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (h4Pres s a b c' d e f g)⟩
            · simp only [hlt2, ↓reduceIte] at hstepsKl
              have hp2EqE : p + 2 = endV := UInt64.toNat.inj (by
                have : (p + 2).toNat ≤ endV.toNat := hp2Eq ▸ ha2.2.2.2.1
                have : ¬ (p + 2).toNat < endV.toNat := hlt2; omega)
              have hEndUnf : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<<
                2) endV
                  c.binMask c.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit (p + 2) =
                    endV := by
                conv =>
                  lhs
                  unfold indWatchSkipScanFast
                  simp only [hlt2, ↓reduceDIte]
                exact hp2EqE
              rw [hEndUnf] at hUnf
              have skl4 := ind_step_jmp c.hcode c.hkl4i hpkl4 (hms2 ▸ hsz) hhi4
              have hmEnd : mC2 =
                indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 endV hp0e (UInt64.le_refl endV) :=
                indWatchMkMem_congr hp2EqE ..
              rw [hUnf]; unfold WatchSkipPost
              exact ⟨fun _ => ⟨c.endPcK.toUSize, hi4, c.hEndPc, hmEnd ▸ (hstepsKl.trans skl4),
                hsz4, h4P.trans hp2EqE, by rw [h4Q, hq2Eq, hp2EqE], h4Pres⟩,
                fun hltR => absurd hltR (UInt64.lt_irrefl _)⟩
          · change _ = (if lv - 1 < 0x7f then _ else _) at hUnf
            rw [ite_eq_right_of_eq_false _ _ (eq_false hsat)] at hUnf
            obtain ⟨pc5, hi3, hpc5, hst3, hsz3, h3P, h3Q, h3W0, h3Cr, h3Pr1⟩ := hbody.1 hsat
            rw [hUnf]; unfold WatchSkipPost
            exact ⟨fun hE => absurd (hE ▸ hltP) (UInt64.lt_irrefl _), fun _ =>
              ⟨hp0, fun hb => absurd hb hbin, fun _ =>
                ⟨hlt1, hp0, pc5, hi3, hpc5, (st0.trans st1).trans hst3, hsz3, h3P, h3Q.trans hqEq,
                  h3W0, h3Cr,
                    fun s hP _ hW0 hCr _ _ _ => (h3Pr1 s hP hCr).trans (getSlotD_set_ne _ hhiC
                    hW0)⟩⟩⟩
        · rw [dite_eq_right h1] at hUnf; exact absurd hUnf hneFail
      · rw [dite_eq_right hlt1] at hUnf; exact absurd hUnf hneFail
private theorem checkIndWatchSkipAt_with_ctx {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} (ctx : WatchSkipCtx P fn slice)
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + ctx.kl)
    (hLSz : (liveIn.getD (ctx.st + 5) #[]).size = fn.numSlots.toNat)
    (hBSz : (liveIn.getD (ctx.bin + 7) #[]).size = fn.numSlots.toNat)
    (hESz : (liveIn.getD ctx.endOff #[]).size = fn.numSlots.toNat)
    (hLBlk : (liveIn.getD (ctx.st + 5) #[]).getD ctx.sBlk.toNat false = false)
    (hLVptr : (liveIn.getD (ctx.st + 5) #[]).getD ctx.sVptr.toNat false = false)
    (hLBv : (liveIn.getD (ctx.st + 5) #[]).getD ctx.sBv.toNat false = false)
    (hBW0 : (liveIn.getD (ctx.bin + 7) #[]).getD ctx.sW0.toNat false = false)
    (hBCref : (liveIn.getD (ctx.bin + 7) #[]).getD ctx.sCref.toNat false = false)
    (hEW0 : (liveIn.getD ctx.endOff #[]).getD ctx.sW0.toNat false = false)
    (hECref : (liveIn.getD ctx.endOff #[]).getD ctx.sCref.toNat false = false)
    (hEBlk : (liveIn.getD ctx.endOff #[]).getD ctx.sBlk.toNat false = false)
    (hEVptr : (liveIn.getD ctx.endOff #[]).getD ctx.sVptr.toNat false = false)
    (hEBv : (liveIn.getD ctx.endOff #[]).getD ctx.sBv.toNat false = false)
    (hexec : execIndWatchSkipHi
      ⟨ctx.sP, ctx.sQ, ctx.sEnd, ctx.sWstk, ctx.sVals, ctx.sW0, ctx.sCref, ctx.sBlk,
       ctx.sVptr, ctx.sBv, ctx.binMask, ctx.litMask, ctx.kl, ctx.st + 5, ctx.bin + 7, ctx.endOff⟩
      hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have okP := indOk hns ctx.hPLt; have okQ := indOk hns ctx.hQLt
  have okEnd := indOk hns ctx.hEndLt; have okWstk := indOk hns ctx.hWstkLt
  have okVals := indOk hns ctx.hValsLt; have okW0 := indOk hns ctx.hW0Lt
  have okCref := indOk hns ctx.hCrefLt; have okBlk := indOk hns ctx.hBlkLt
  have okVptr := indOk hns ctx.hVptrLt; have okBv := indOk hns ctx.hBvLt
  unfold execIndWatchSkipHi at hexec; dsimp (config := { zeta := false }) only at hexec
  rw [dite_eq_left hsz, dite_eq_left okP, dite_eq_left okQ, dite_eq_left okEnd,
    dite_eq_left okWstk, dite_eq_left okVals, dite_eq_left okW0, dite_eq_left okCref,
    dite_eq_left okBlk, dite_eq_left okVptr, dite_eq_left okBv] at hexec
  peel_lets at hexec
  obtain ⟨hrg, hexec⟩ := dite_ok_elim hexec
  have hszEq := ind_usize_toUInt64 hsz
  have hrgP : Frame.get hi ctx.sQ okQ hhi < Frame.get hi ctx.sP okP hhi ∧
      Frame.get hi ctx.sQ okQ hhi + 1 < Frame.get hi ctx.sP okP hhi ∧
      Frame.get hi ctx.sP okP hhi ≤ Frame.get hi ctx.sEnd okEnd hhi ∧
      Frame.get hi ctx.sWstk okWstk hhi ≤ mem.size.toUInt64 ∧
      Frame.get hi ctx.sEnd okEnd hhi ≤
        ((mem.size.toUInt64 - Frame.get hi ctx.sWstk okWstk hhi) >>> 2) := by
    have hrg' := hszEq ▸ hrg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg'
    exact ⟨hrg'.1.1.1.1, hrg'.1.1.1.2, hrg'.1.1.2, hrg'.1.2, hrg'.2⟩
  let p0 := Frame.get hi ctx.sP okP hhi; let q0 := Frame.get hi ctx.sQ okQ hhi
  let endV := Frame.get hi ctx.sEnd okEnd hhi; let wstk := Frame.get hi ctx.sWstk okWstk hhi
  let vals := Frame.get hi ctx.sVals okVals hhi
  let w0In := Frame.get hi ctx.sW0 okW0 hhi; let crefIn := Frame.get hi ctx.sCref okCref hhi
  have := ctx.hkl4
  have hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size :=
    indWatchRange4_fit hsz (Bool.and_eq_true .. |>.mpr
      ⟨decide_eq_true hrgP.2.2.2.1, decide_eq_true hrgP.2.2.2.2⟩)
  have hklB := indWatchKl_bounds hsz hfit hrgP.1 hrgP.2.1 hrgP.2.2.1
  have hfit0 := indWatchAddr4_ok hfit hsz hklB.1
  have hfit1 := indWatchAddr4_ok hfit hsz hklB.2.1
  have hst0Fit :
      (getSlotD hi ctx.sWstk + (getSlotD hi ctx.sQ <<< 2) + 0).toUSize.toNat + 3 < mem.size := by
    rw [getSlotD_eq okWstk hhi, getSlotD_eq okQ hhi, UInt64.add_zero]; exact hfit0
  obtain ⟨sk0, hpk1⟩ := ind_step_st4x hwf ctx.hcode ctx.hkl0 hpc (by omega) hsz hhi
    okW0 okWstk okQ hst0Fit
  let m1 := st4 mem (indU32Addr wstk q0).toUSize w0In hfit0 hsz
  have hm1Sz : m1.size = mem.size := by unfold m1 st4; exact ByteArray.size_usetUInt32LE ..
  have hsk0M : st4 mem (getSlotD hi ctx.sWstk + (getSlotD hi ctx.sQ <<< 2) + 0).toUSize
      (getSlotD hi ctx.sW0) hst0Fit hsz = m1 := by
    rw [getSlotD_eq okW0 hhi]
    exact st4_off_congr (by
      rw [getSlotD_eq okWstk hhi, getSlotD_eq okQ hhi, UInt64.add_zero]; rfl) _ _
  rw [hsk0M] at sk0
  have hst1Addr :
      getSlotD hi ctx.sWstk + (getSlotD hi ctx.sQ <<< 2) + 4 = indU32Addr wstk (q0 + 1) := by
    rw [getSlotD_eq okWstk hhi, getSlotD_eq okQ hhi]
    have : (q0 + 1) <<< 2 = (q0 <<< 2) + 4 := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      have : q0.toNat < endV.toNat := hklB.1
      have h1N : (q0 + 1).toNat = q0.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      apply UInt64.toNat.inj
      rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, h1N, Nat.shiftLeft_eq,
        UInt64.toNat_add, UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl,
        Nat.shiftLeft_eq, show (4 : UInt64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    unfold indU32Addr; rw [this, UInt64.add_assoc]
  have hst1Fit :
      (getSlotD hi ctx.sWstk + (getSlotD hi ctx.sQ <<< 2) + 4).toUSize.toNat + 3 < m1.size := by
    rw [hst1Addr, hm1Sz]; exact hfit1
  obtain ⟨sk1, hpk2⟩ :=
    ind_step_st4x hwf ctx.hcode ctx.hkl1 hpk1 (by omega) (hm1Sz.symm ▸ hsz) hhi okCref okWstk
    okQ hst1Fit
  let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz hfit0 hfit1
  have hsk1M : st4 m1 (getSlotD hi ctx.sWstk + (getSlotD hi ctx.sQ <<< 2) + 4).toUSize
      (getSlotD hi ctx.sCref) hst1Fit (hm1Sz.symm ▸ hsz) = m2.1 := by
    rw [getSlotD_eq okCref hhi]; unfold m2 indWatchStoreKl; dsimp only
    exact st4_off_congr (congrArg UInt64.toUSize hst1Addr) hst1Fit (hm1Sz.symm ▸ hfit1)
  rw [hsk1M] at sk1
  have hszM2 : m2.1.size < USize.size := m2.2.symm ▸ hsz
  obtain ⟨sk2, hpk3⟩ :=
    ind_step_addI hwf ctx.hcode ctx.hkl2 hpk2 (by omega) hszM2 hhi okQ okQ
  rw [getSlotD_eq okQ hhi, ind_u64_and_allOnes] at sk2
  let q1 := q0 + 2
  let hi1 := Frame.set hi ctx.sQ q1 okQ hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  obtain ⟨sk3, hpk4⟩ := sc_step_jult hwf ctx.hcode ctx.hkl3 hpk3 (by omega) hszM2 hhi1
    (indOk hns1 ctx.hPLt) (indOk hns1 ctx.hEndLt)
  have h1P : getSlotD hi1 ctx.sP = p0 :=
    (getSlotD_set_ne okQ hhi (ctx.ne 0 1)).trans (getSlotD_eq okP hhi)
  have h1Q : getSlotD hi1 ctx.sQ = q1 := getSlotD_set_same okQ hhi
  have h1End : getSlotD hi1 ctx.sEnd = endV :=
    (getSlotD_set_ne okQ hhi (ctx.ne 2 1)).trans (getSlotD_eq okEnd hhi)
  have h1Wstk : getSlotD hi1 ctx.sWstk = wstk :=
    (getSlotD_set_ne okQ hhi (ctx.ne 3 1)).trans (getSlotD_eq okWstk hhi)
  have h1Vals : getSlotD hi1 ctx.sVals = vals :=
    (getSlotD_set_ne okQ hhi (ctx.ne 4 1)).trans (getSlotD_eq okVals hhi)
  rw [h1P, h1End] at sk3
  have hPre := ((sk0.trans sk1).trans sk2).trans sk3
  have hszSetSz : ∀ (hi0 : ByteArray) (h0 : hi0.size = hi.size) (s : Slot) (v : UInt64)
      (hs : s.toNat * 8 + 7 < hi.size), (indSetSz hi.size hhi hi0 h0 s v hs).1.size = hi.size :=
    fun hi0 h0 s v hs => (indSetSz hi.size hhi hi0 h0 s v hs).2
  by_cases hltP : p0 < endV
  · rw [dite_eq_left hltP] at hexec; peel_lets at hexec
    simp (config := { zeta := false }) only [hltP, ↓reduceIte] at hPre
    have hszEq2 : m2.1.usize.toUInt64 = m2.1.size.toUInt64 := ind_usize_toUInt64 hszM2
    have hfit2 : wstk.toNat + endV.toNat * 4 ≤ m2.1.size := m2.2.symm ▸ hfit
    have hinitMem : indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 p0 (UInt64.le_refl p0)
        (UInt64.le_of_lt hltP) = m2.1 := by
      unfold indWatchMkMem; split
      · unfold indWatchCopyLoop
        have h0 : ((p0 - p0).toUSize == 0) = true := by simp
        rw [dite_eq_left h0]
      · rfl
    let pF := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2)
      endV ctx.binMask ctx.litMask mem.usize.toUInt64 true mem hsz hszEq hfit p0
    have hmain := checkIndWatchSkipAt_loop ctx hwf hszM2 hszEq2 hhi hns hfit2 hklB.2.2
      (UInt64.le_of_lt hltP) (endV.toNat - p0.toNat) ctx.backPcK.toUSize hi1 p0 q1
      (UInt64.le_refl p0) hltP hsz1 ctx.hBackK h1P h1Q
      (by rw [UInt64.sub_self, UInt64.add_zero]) h1End h1Wstk h1Vals (Nat.le_refl _)
    unfold WatchSkipPost at hmain; rw [hinitMem] at hmain
    generalize hpF2Def : indWatchSkipScanFast wstk vals (indU32Addr wstk q1) ((endV - q1) <<< 2)
      endV ctx.binMask ctx.litMask m2.1.usize.toUInt64 (q1 < p0) m2.1 hszM2 hszEq2 hfit2 p0 =
      pF2 at hmain
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hq2LeP0 : q0.toNat + 2 ≤ p0.toNat := by
      have : (q0 + 1).toNat = q0.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by
          have : q0.toNat < endV.toNat := hklB.1; omega)
      have : (q0 + 1).toNat < p0.toNat := hrgP.2.1; omega
    by_cases hltF : pF < endV
    · rw [dite_eq_left hltF] at hexec; peel_lets at hexec
      have hneF : pF ≠ 0xffffffffffffffff := fun h => by
        have hltFN : pF.toNat < endV.toNat := hltF
        have hff : (0xffffffffffffffff : UInt64).toNat = 18446744073709551615 := rfl
        rw [h, hff] at hltFN; omega
      have ⟨hpFEq2Raw, hbinDisj⟩ := indWatchSkipScanFast_mem2_eq (w0In := w0In) (crefIn := crefIn)
        hsz hszEq hfit hrgP.1 hrgP.2.1 hrgP.2.2.1 hfit0 hfit1 (endV.toNat - p0.toNat) p0
        (UInt64.le_refl p0) (Nat.le_refl _) hneF
      have hpFEq2 : pF = pF2 := hpFEq2Raw.trans hpF2Def
      obtain ⟨hp0F, hBinF, hLrgF⟩ := (hmain (hpFEq2 ▸ hneF)).2 (hpFEq2 ▸ hltF)
      have hp0F' : p0 ≤ pF := hpFEq2.symm ▸ hp0F
      have hw0Eq : ld4 m2.1 (indU32Addr wstk pF).toUSize
          (indWatchAddr4_ok hfit2 hszM2 hltF) hszM2 =
          ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz :=
        indWatchStoreKl_ld4_ge hsz hfit hklB.1 hklB.2.1
          (by have : p0.toNat ≤ pF.toNat := hp0F'; dsimp only [q0] at hq2LeP0; omega)
          hltF hfit0 hfit1
      let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
      have hpFEq2' : pF = pF2 := hpFEq2
      have hltF2 : pF2 < endV := hpFEq2' ▸ hltF
      have hw0Eq2 : ld4 m2.1 (indU32Addr wstk pF2).toUSize
          (indWatchAddr4_ok hfit2 hszM2 hltF2) hszM2 = w0 :=
        (ld4_off_congr (congrArg (fun x => (indU32Addr wstk x).toUSize) hpFEq2'.symm) _ _).trans
          hw0Eq
      by_cases hbin : ((w0 &&& ctx.binMask) != 0) = true
      · change (if ((w0 &&& ctx.binMask) != 0) = true then _ else _) = _ at hexec
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbin)] at hexec
        peel_lets at hexec; obtain ⟨h1aU, hexec⟩ := dite_ok_elim hexec
        peel_lets at hexec
        injection hexec with hnxEq hhi'Eq hmem'Eq; subst hnxEq; subst hmem'Eq
        have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact hszSetSz ..
        obtain ⟨_, hp1L, hp1e, pcE, hiE, hpcE, hsteps, hszE,
          hPE, hQE, hBlkE, hVpE, hBvE, hPrE⟩ := hBinF (by rw [hw0Eq2]; exact hbin)
        have hbvEq : ld1 m2.1 (vals + (w0 &&& ctx.litMask)).toUSize
            (indAddr1Ok_lt hszM2 (m2.2.symm ▸ (hszEq ▸ h1aU))) =
            ld1 mem (vals + (w0 &&& ctx.litMask)).toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1aU)) :=
          (indWatchStoreKl_ld1_disj (w0In := w0In) (crefIn := crefIn) hsz hfit hklB.1 hklB.2.1
            (by have : p0.toNat ≤ endV.toNat := hrgP.2.2.1; dsimp only [q0] at hq2LeP0; omega)
            hfit0 hfit1 (hszEq ▸ h1aU) (hbinDisj hltF hbin)).1
        have hp1L' : p0 ≤ pF + 1 := hpFEq2.symm ▸ hp1L
        have hp1e' : pF + 1 ≤ endV := hpFEq2.symm ▸ hp1e
        have hcpEq : (if hcp : (q1 < p0 && p0 ≤ pF + 1 && pF + 1 ≤ endV) = true then
              have hf := indWatchCopy_fits hszM2 hfit2 hklB.2.2
                (of_decide_eq_true (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp hcp).1).2)
                (of_decide_eq_true (Bool.and_eq_true .. |>.mp hcp).2)
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                (pF + 1 - p0).toUSize m2.1 hszM2 hf.1 hf.2
            else m2.1) =
            indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 (pF + 1) hp1L' hp1e' := by
          unfold indWatchMkMem; by_cases hq : q1 < p0
          · have hc : (q1 < p0 && p0 ≤ pF + 1 && pF + 1 ≤ endV) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hq, hp1L'⟩, hp1e'⟩
            rw [dite_eq_left hc, ite_eq_left_of_eq_true _ _ (eq_true hq)]
          · have hc : ¬ (q1 < p0 && p0 ≤ pF + 1 && pF + 1 ≤ endV) = true := by
              simp [decide_eq_false hq]
            rw [dite_eq_right hc, ite_eq_right_of_eq_false _ _ (eq_false hq)]
        have hmCong : indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 (pF2 + 1) hp1L hp1e =
            indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 (pF + 1) hp1L' hp1e' :=
          indWatchMkMem_congr (congrArg (· + 1) hpFEq2'.symm) ..
        refine ⟨pcE, hiE, hpcE, hcpEq.symm ▸ (hPre.trans (hmCong ▸ hsteps)),
          sc_frameLiveAgree_of_getSlotD hBSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
            (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
        rw [← hhi'Eq]
        by_cases h1 : s = ctx.sBv
        · subst h1; rw [getSlotD_indSetSz_same, hBvE]
          exact (ld1_off_congr (by rw [hw0Eq2]) _ _).trans hbvEq
        rw [getSlotD_indSetSz_ne h1]
        by_cases h2 : s = ctx.sVptr
        · subst h2; rw [getSlotD_indSetSz_same, hVpE, hw0Eq2]
        rw [getSlotD_indSetSz_ne h2]
        by_cases h3 : s = ctx.sBlk
        · subst h3; rw [getSlotD_indSetSz_same, hBlkE, hw0Eq2]
        rw [getSlotD_indSetSz_ne h3]
        by_cases h4 : s = ctx.sQ
        · subst h4; rw [getSlotD_indSetSz_same, hQE, ← hpFEq2]
        rw [getSlotD_indSetSz_ne h4]
        by_cases h5 : s = ctx.sP
        · subst h5; rw [getSlotD_indSetSz_same, hPE, ← hpFEq2]
        rw [getSlotD_indSetSz_ne h5]
        exact (hPrE s h5 h4 (fun h => by rw [h, hBW0] at hlv; cases hlv)
          (fun h => by rw [h, hBCref] at hlv; cases hlv) h3 h2 h1).trans
          (getSlotD_set_ne okQ hhi h4)
      · change (if ((w0 &&& ctx.binMask) != 0) = true then _ else _) = _ at hexec
        rw [ite_eq_right (fun h => absurd h hbin)] at hexec
        peel_lets at hexec; obtain ⟨hlt1, hexec⟩ := dite_ok_elim hexec
        peel_lets at hexec
        injection hexec with hnxEq hhi'Eq hmem'Eq; subst hnxEq; subst hmem'Eq
        have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact hszSetSz ..
        obtain ⟨_, hpre, pcE, hiE, hpcE, hsteps, hszE, hPE, hQE, hW0E, hCrE, hPrE⟩ :=
          hLrgF (by rw [hw0Eq2]; exact hbin)
        have hcrefEq : ld4 m2.1 (indU32Addr wstk (pF + 1)).toUSize
            (indWatchAddr4_ok hfit2 hszM2 hlt1) hszM2 =
            ld4 mem (indU32Addr wstk (pF + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz := by
          have hp1N : (pF + 1).toNat = pF.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by have : pF.toNat < endV.toNat := hltF; omega)
          exact indWatchStoreKl_ld4_ge hsz hfit hklB.1 hklB.2.1
            (by have : p0.toNat ≤ pF.toNat := hp0F'
                dsimp only [pF, q0, p0, endV, wstk, vals] at hp1N hq2LeP0 this ⊢; omega)
            hlt1 hfit0 hfit1
        have hlt12 : pF2 + 1 < endV := hpFEq2' ▸ hlt1
        have hcrefEq2 : ld4 m2.1 (indU32Addr wstk (pF2 + 1)).toUSize
            (indWatchAddr4_ok hfit2 hszM2 hlt12) hszM2 =
            ld4 mem (indU32Addr wstk (pF + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz :=
          (ld4_off_congr (congrArg (fun x => (indU32Addr wstk (x + 1)).toUSize) hpFEq2'.symm) _
            _).trans hcrefEq
        have hpre' : p0 ≤ pF := hpFEq2.symm ▸ hpre
        have hcpEq : (if hcp : (q1 < p0 && p0 < pF) = true then
              have hf := indWatchCopy_fits hszM2 hfit2 hklB.2.2
                (UInt64.le_of_lt (of_decide_eq_true (Bool.and_eq_true .. |>.mp hcp).2))
                (UInt64.le_of_lt hltF)
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                (pF - p0).toUSize m2.1 hszM2 hf.1 hf.2
            else m2.1) =
            indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 pF hpre' (UInt64.le_of_lt
              hltF) := by
          unfold indWatchMkMem; by_cases hq : q1 < p0
          · by_cases hltP0 : p0 < pF
            · have hc : (q1 < p0 && p0 < pF) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hq, hltP0⟩
              rw [dite_eq_left hc, ite_eq_left_of_eq_true _ _ (eq_true hq)]
            · have hc : ¬ (q1 < p0 && p0 < pF) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hltP0 h.2
              have heq0 : pF = p0 := UInt64.toNat.inj (by
                have : p0.toNat ≤ pF.toNat := hpre'
                have : ¬ p0.toNat < pF.toNat := hltP0; omega)
              rw [dite_eq_right hc, ite_eq_left_of_eq_true _ _ (eq_true hq)]
              symm; unfold indWatchCopyLoop
              have h0 : ((pF - p0).toUSize == 0) = true := by simp [heq0]
              rw [dite_eq_left h0]
          · have hc : ¬ (q1 < p0 && p0 < pF) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hq h.1
            rw [dite_eq_right hc, ite_eq_right_of_eq_false _ _ (eq_false hq)]
        have hmCong : indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 pF2 hpre
              (UInt64.le_of_lt hltF2) =
            indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 pF hpre' (UInt64.le_of_lt
              hltF) :=
          indWatchMkMem_congr hpFEq2'.symm ..
        refine ⟨pcE, hiE, hpcE, hcpEq.symm ▸ (hPre.trans (hmCong ▸ hsteps)),
          sc_frameLiveAgree_of_getSlotD hLSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
            (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
        rw [← hhi'Eq]
        by_cases h1 : s = ctx.sCref
        · subst h1; rw [getSlotD_indSetSz_same, hCrE]; exact hcrefEq2
        rw [getSlotD_indSetSz_ne h1]
        by_cases h2 : s = ctx.sW0
        · subst h2; rw [getSlotD_indSetSz_same, hW0E]; exact hw0Eq2
        rw [getSlotD_indSetSz_ne h2]
        by_cases h3 : s = ctx.sQ
        · subst h3; rw [getSlotD_indSetSz_same, hQE, ← hpFEq2]
        rw [getSlotD_indSetSz_ne h3]
        by_cases h4 : s = ctx.sP
        · subst h4; rw [getSlotD_indSetSz_same, hPE, ← hpFEq2]
        rw [getSlotD_indSetSz_ne h4]
        exact (hPrE s h4 h3 h2 h1 (fun h => by rw [h, hLBlk] at hlv; cases hlv)
          (fun h => by rw [h, hLVptr] at hlv; cases hlv)
          (fun h => by rw [h, hLBv] at hlv; cases hlv)).trans
          (getSlotD_set_ne okQ hhi h3)
    · rw [dite_eq_right hltF] at hexec; peel_lets at hexec
      obtain ⟨heqE, hexec⟩ := ite_ok_elim hexec
      have hpFEq : pF = endV := beq_iff_eq.mp heqE
      have hneF : pF ≠ 0xffffffffffffffff := fun h => by
        have hendB : endV.toNat * 4 ≤ mem.size := by dsimp only [endV, wstk] at hfit ⊢; omega
        have hff : (0xffffffffffffffff : UInt64).toNat = 18446744073709551615 := rfl
        rw [hpFEq] at h; have := congrArg UInt64.toNat h; rw [hff] at this; omega
      have ⟨hpFEq2Raw, _⟩ := indWatchSkipScanFast_mem2_eq (w0In := w0In) (crefIn := crefIn)
        hsz hszEq hfit hrgP.1 hrgP.2.1 hrgP.2.2.1 hfit0 hfit1 (endV.toNat - p0.toNat) p0
        (UInt64.le_refl p0) (Nat.le_refl _) hneF
      have hpFEq2 : pF = pF2 := hpFEq2Raw.trans hpF2Def
      injection hexec with hnxEq hhi'Eq hmem'Eq; subst hnxEq; subst hmem'Eq
      have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact hszSetSz ..
      obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hPE, hQE, hPrE⟩ :=
        (hmain (hpFEq2 ▸ hneF)).1 (hpFEq2.symm.trans hpFEq)
      refine ⟨pcE, hiE, hpcE, hPre.trans hsteps, sc_frameLiveAgree_of_getSlotD hESz
        (hszE.symm ▸ hns) (hszE.symm ▸ hhi) (hhi'Sz.symm ▸ hns)
        (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
      rw [← hhi'Eq]
      by_cases h1 : s = ctx.sQ
      · subst h1; rw [getSlotD_indSetSz_same, hQE]
      rw [getSlotD_indSetSz_ne h1]
      by_cases h2 : s = ctx.sP
      · subst h2; rw [getSlotD_indSetSz_same, hPE]
      rw [getSlotD_indSetSz_ne h2]
      exact (hPrE s h2 h1 (fun h => by rw [h, hEW0] at hlv; cases hlv)
        (fun h => by rw [h, hECref] at hlv; cases hlv)
        (fun h => by rw [h, hEBlk] at hlv; cases hlv)
        (fun h => by rw [h, hEVptr] at hlv; cases hlv)
        (fun h => by rw [h, hEBv] at hlv; cases hlv)).trans
        (getSlotD_set_ne okQ hhi h1)
  · rw [dite_eq_right hltP] at hexec; peel_lets at hexec
    simp (config := { zeta := false }) only [hltP, ↓reduceIte] at hPre
    injection hexec with hnxEq hhi'Eq hmem'Eq; subst hnxEq; subst hmem'Eq
    have hhi'Sz : hi'.size = hi.size := by rw [← hhi'Eq]; exact hszSetSz ..
    have sk4 := ind_step_jmp ctx.hcode ctx.hkl4i hpk4 hszM2 hhi1
    refine ⟨ctx.endPcK.toUSize, hi1, ctx.hEndPc, hPre.trans sk4, sc_frameLiveAgree_of_getSlotD hESz
      (hsz1.symm ▸ hns) (hsz1.symm ▸ hhi) (hhi'Sz.symm ▸ hns)
      (hhi'Sz.symm ▸ hhi) fun s _ _ => ?_⟩
    rw [← hhi'Eq]; dsimp only [indSetSz, hi1]
private theorem checkIndWatchSkipAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {kl : Nat} {ws : IndWatchSkipDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndWatchSkipAt fn slice liveIn kl = some ws)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + ws.headerOff)
    (hexec : execIndWatchSkipHi ws hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode : IndCode P fn slice := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  rcases ws with ⟨sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv, binMask, litMask,
    headerOff, largeUnsatOff, binUnsatOff, endOff⟩
  obtain ⟨st, bin, bl, binPc, klPc, blPc, backPcK, endPcK, backPcBl, a2, b2,
    hHdr, hLU, hBU, hst5, hkl4, hbin7, hbl1, hBinPcN, hKlPcN, hBlPcN, hBackK, hBackBl, hEndPcN,
    hs0, hs1, hs2, hs3, hs4, hkl0, hkl1, hkl2, hkl3, hkl4i,
    hbin0, hbin1, hbin2, hbin3, hbin4, hbin5, hbin6, hbl0, hbl1i,
    hcomm, hBds, hDist, hLSz, hBSz, hESz, hDead⟩ := checkIndWatchSkipAt_spec hchk
  dsimp only at hHdr hLU hBU hEndPcN hs0 hs1 hs2 hs3 hs4 hkl0 hkl1 hkl2 hkl3 hkl4i hbin0 hbin1
  dsimp only at hbin2 hbin3 hbin4 hbin5 hbin6 hbl0 hbl1i hcomm hBds hDist hESz hDead hpc
  subst headerOff; subst largeUnsatOff; subst binUnsatOff
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true,
    Bool.not_eq_true'] at hBds hDead
  rcases hBds with ⟨hPLt, hQLt, hEndLt, hWstkLt, hValsLt, hW0Lt, hCrefLt, hBlkLt, hVptrLt, hBvLt⟩
  rcases hDead with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hLBlk, hLVptr⟩, hLBv⟩, hBW0⟩, hBCref⟩, hEW0⟩, hECref⟩, hEBlk⟩,
    hEVptr⟩, hEBv⟩
  exact checkIndWatchSkipAt_with_ctx
    { st, kl, bin, bl, endOff, binPc, klPc, blPc, backPcK, endPcK, backPcBl, binMask, litMask,
      a2, b2, sP, sQ, sEnd, sWstk, sVals, sW0, sCref, sBlk, sVptr, sBv, hcode,
      hst5, hkl4, hbin7, hbl1,
      hBinPc := by rw [UInt32.toNat_toUSize]; exact hBinPcN,
      hKlPc := by rw [UInt32.toNat_toUSize]; exact hKlPcN,
      hBlPc := by rw [UInt32.toNat_toUSize]; exact hBlPcN,
      hBackK := by rw [UInt32.toNat_toUSize]; exact hBackK,
      hBackBl := by rw [UInt32.toNat_toUSize]; exact hBackBl,
      hEndPc := by rw [UInt32.toNat_toUSize]; exact hEndPcN,
      hs0, hs1, hs2, hs3, hs4, hkl0, hkl1, hkl2, hkl3, hkl4i,
      hbin0, hbin1, hbin2, hbin3, hbin4, hbin5, hbin6, hbl0, hbl1i,
      hcomm, hDist, hPLt, hQLt, hEndLt, hWstkLt, hValsLt, hW0Lt, hCrefLt, hBlkLt, hVptrLt, hBvLt }
    hwf hsz hhi hns hpc hLSz hBSz hESz
    hLBlk hLVptr hLBv hBW0 hBCref hEW0 hECref hEBlk hEVptr hEBv hexec
/-! ## 7. Unified `checkIndirectScanAt_sound` & `indirectScan_concrete_equiv` -/
private theorem checkIndirectScanAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkIndirectScanAt at hchk
  cases h0 : checkIndU32U8At fn slice liveIn st with
  | some d =>
    simp only [h0, Option.some.injEq] at hchk; subst hchk
    have hc := checkIndU32U8At_contract hwf
      (extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice) h0
    obtain ⟨rfl, r⟩ := execIndU32U8_local_of_contract hc hsz hhi hns hpc hexec; exact r
  | none =>
    simp only [h0] at hchk
    cases h0b : checkIndU32U8FormA3At fn slice liveIn st; rotate_left
    · rename_i d; simp only [h0b, Option.some.injEq] at hchk; subst hchk
      obtain ⟨rfl, r⟩ := checkIndU32U8FormA3At_local hwf hfn hslice h0b hsz hhi hns hpc hexec
      exact r
    simp only [h0b] at hchk
    cases h1 : checkIndI32AbsScanAt fn slice liveIn st with
    | some d =>
      simp only [h1, Option.some.injEq] at hchk; subst hchk
      have hws := checkIndI32AbsScanAt_watchSkip_none h1
      simp only [IndirectScanDesc.headerOff, execIndirectScanHi, hws] at hpc hexec
      obtain ⟨rfl, r⟩ := checkIndI32AbsScanAt_local hwf hfn hslice h1 hsz hhi hns hpc hexec; exact r
    | none =>
      simp only [h1] at hchk
      cases h2 : checkIndI32AbsClearAt fn slice liveIn st with
      | some d =>
        simp only [h2, Option.some.injEq] at hchk; subst hchk
        have he := checkIndI32AbsClearAt_ext_none h2
        simp only [IndirectScanDesc.headerOff, execIndirectScanHi, he] at hpc hexec
        exact checkIndI32AbsClearAt_local hwf hfn hslice h2 hsz hhi hns hpc hexec
      | none =>
        simp only [h2] at hchk
        cases h3 : checkIndU32U32CountAt fn slice liveIn st with
        | some d =>
          simp only [h3, Option.some.injEq] at hchk; subst hchk
          have hwc := checkIndU32U32CountAt_watchCount_none h3
          simp only [IndirectScanDesc.headerOff, execIndirectScanHi, hwc] at hpc hexec
          obtain ⟨rfl, r⟩ := checkIndU32U32CountAt_local hwf hfn hslice h3 hsz hhi hns hpc hexec
          exact r
        | none =>
          simp only [h3] at hchk
          cases h4 : checkIndLink32U8At fn slice liveIn st with
          | some d =>
            simp only [h4, Option.some.injEq] at hchk; subst hchk
            obtain ⟨rfl, r⟩ := checkIndLink32U8At_local hwf hfn hslice h4 hsz hhi hns hpc hexec
            exact r
          | none =>
            simp only [h4] at hchk
            cases h5 : checkIndWatchCountAt fn slice liveIn st with
            | some wc =>
              simp only [h5, Option.some.injEq] at hchk; subst hchk
              simp only [IndirectScanDesc.headerOff, IndU32U32CountDesc.ofWatchCount,
                execIndirectScanHi] at hpc hexec
              obtain ⟨rfl, r⟩ := checkIndWatchCountAt_local hwf hfn hslice h5 hsz hhi hns hpc hexec
              exact r
            | none =>
              simp only [h5] at hchk
              cases h6 : checkIndWatchSkipAt fn slice liveIn st with
              | some ws =>
                simp only [h6, Option.some.injEq] at hchk; subst hchk
                simp only [IndirectScanDesc.headerOff, IndI32AbsScanDesc.ofWatchSkip,
                  execIndirectScanHi] at hpc hexec
                exact checkIndWatchSkipAt_local hwf hfn hslice h6 hsz hhi hns hpc hexec
              | none =>
                simp only [h6] at hchk
                cases h7 : checkIndExtAt fn slice liveIn st with
                | some e =>
                  simp only [h7, Option.some.injEq] at hchk; subst hchk
                  simp only [IndirectScanDesc.headerOff, IndI32AbsClearDesc.ofExt,
                    execIndirectScanHi] at hpc hexec
                  exact checkIndExtAt_local hwf hfn hslice h7 hsz hhi hns hpc hexec
                | none => simp [h7] at hchk
/-- Unified soundness of `checkIndirectScanAt` + `execIndirectScanHi` (`<= std3`). -/
public theorem checkIndirectScanAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem' bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨pcE, hiE, hpcE, hloc, hag⟩ :=
    checkIndirectScanAt_local hwf hfn hslice hchk hsz hhi hns hpc hexec
  exact ⟨pcE, hiE, hpcE, hloc.toPackedStepRel hbank, hag⟩
/-- Concrete `VMSafeSteps` equivalence for `IndirectScanKernel` (`<= std3`). -/
public theorem indirectScan_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {stk : List VM.SavedFrame} {rc : UInt16}
    {nextOff : Nat} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨pcE, hiE, hpcE, hloc, hag⟩ :=
    checkIndirectScanAt_local hwf hfn hslice hchk hsz hhi hns hpc hexec
  exact ⟨pcE, hiE, hpcE, hloc.toVMSafeSteps stk rc, hag⟩
private theorem execIndLink32U8Hi_exit_mem {d : IndLink32U8Desc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    nextOff ∈ (IndirectScanDesc.link32U8 d).exitOffs := by
  unfold execIndLink32U8Hi at hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  obtain ⟨_, hexec⟩ := dite_ok_elim hexec
  peel_lets at hexec; split at hexec; · cases hexec
  peel_lets at hexec; split at hexec; · cases hexec
  rename_i _ r _
  by_cases ht : (r.isEnd && d.isTopTested) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)] at hexec
    simp [IndirectScanDesc.exitOffs, kernelLinOut_ok_exit hexec]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)] at hexec
    obtain ⟨_, hexec⟩ := dite_ok_elim hexec
    cases hr : r.isEnd with
    | true => simp [IndirectScanDesc.exitOffs, kernelLinOut_ok_exit hexec, hr]
    | false => simp [IndirectScanDesc.exitOffs, kernelLinOut_ok_exit hexec, hr]
/-- Every exit offset returned by `execIndirectScanHi` belongs to `desc.exitOffs`. -/
public theorem execIndirectScanHi_exit_mem {desc : IndirectScanDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    nextOff ∈ desc.exitOffs := by
  cases desc with
  | u32U8 d =>
    unfold execIndirectScanHi execIndU32U8Hi at hexec; peel_lets at hexec
    obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
    obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
    obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
    peel_lets at hexec; split at hexec; · cases hexec
    peel_lets at hexec; split at hexec; · cases hexec
    rename_i _ found _ _ _ _
    try dsimp (config := { zeta := false }) only at hexec
    peel_lets at hexec
    cases hsV : d.sVal? with
    | none =>
      rw [hsV] at hexec; dsimp (config := { zeta := false }) only at hexec
      cases found <;> simp [IndirectScanDesc.exitOffs, kernelLinOut_ok_exit hexec]
    | some sV =>
      rw [hsV] at hexec; dsimp (config := { zeta := false }) only at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      cases found <;> simp [IndirectScanDesc.exitOffs, kernelLinOut_ok_exit hexec]
  | i32AbsScan d =>
    unfold execIndirectScanHi at hexec; dsimp (config := { zeta := false }) only at hexec
    cases hws : d.watchSkip? with
    | some ws =>
      rw [hws] at hexec; unfold execIndWatchSkipHi at hexec; peel_lets at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      peel_lets at hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      dsimp only at hexec; split at hexec
      · split at hexec
        · split at hexec
          · obtain ⟨_, hexec⟩ := dite_ok_elim hexec
            simp [IndirectScanDesc.exitOffs, hws, kernelLinOut_ok_exit hexec]
          · obtain ⟨_, hexec⟩ := dite_ok_elim hexec
            simp [IndirectScanDesc.exitOffs, hws, kernelLinOut_ok_exit hexec]
        · obtain ⟨_, hexec⟩ := ite_ok_elim hexec
          simp [IndirectScanDesc.exitOffs, hws, kernelLinOut_ok_exit hexec]
      · simp [IndirectScanDesc.exitOffs, hws, kernelLinOut_ok_exit hexec]
    | none =>
      rw [hws] at hexec; unfold execIndI32AbsScanHi at hexec; peel_lets at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      cases hsU : d.sUnit? with
      | none =>
        rw [hsU] at hexec; dsimp only at hexec
        split at hexec; · cases hexec
        rename_i _ ex _ _ _ _ _ _ hc
        cases ex with
        | nonNeg => simp [IndirectScanDesc.exitOffs, hws, hsU, kernelLinOut_ok_exit hexec]
        | zero => simp [IndirectScanDesc.exitOffs, hws, hsU, kernelLinOut_ok_exit hexec]
        | fail => exact (indI32AbsScanCore_none_ne_fail _ _ _ hc).elim
      | some sU =>
        rw [hsU] at hexec; dsimp only at hexec
        split at hexec; · cases hexec
        split at hexec; · cases hexec
        rename_i _ ex _ _ _ _ _ _ _
        cases ex with
        | nonNeg => simp [IndirectScanDesc.exitOffs, hws, hsU, kernelLinOut_ok_exit hexec]
        | zero => simp [IndirectScanDesc.exitOffs, hws, hsU, kernelLinOut_ok_exit hexec]
        | fail => simp [IndirectScanDesc.exitOffs, hws, hsU, kernelLinOut_ok_exit hexec]
  | i32AbsClear d =>
    unfold execIndirectScanHi at hexec; dsimp (config := { zeta := false }) only at hexec
    cases he : d.ext? with
    | some e =>
      rw [he] at hexec
      have hEq := execIndExtHi_exit_eq hexec
      simp [IndirectScanDesc.exitOffs, he, hEq]
    | none =>
      rw [he] at hexec; unfold execIndI32AbsClearHi at hexec; peel_lets at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      peel_lets at hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      peel_lets at hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      peel_lets at hexec
      simp [IndirectScanDesc.exitOffs, he, kernelLinOut_ok_exit hexec]
  | u32U32Count d =>
    unfold execIndirectScanHi at hexec; dsimp (config := { zeta := false }) only at hexec
    cases hwc : d.watchCount? with
    | some wc =>
      rw [hwc] at hexec; unfold execIndWatchCountHi at hexec; peel_lets at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      peel_lets at hexec
      simp [IndirectScanDesc.exitOffs, hwc, kernelLinOut_ok_exit hexec]
    | none =>
      rw [hwc] at hexec; unfold execIndU32U32CountHi at hexec; peel_lets at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; peel_lets at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      peel_lets at hexec; split at hexec; · cases hexec
      rename_i _ hit _ _ _
      try dsimp (config := { zeta := false }) only at hexec
      peel_lets at hexec
      cases hit <;> simp [IndirectScanDesc.exitOffs, hwc, kernelLinOut_ok_exit hexec]
  | link32U8 d => exact execIndLink32U8Hi_exit_mem hexec
end LeanQbe.T.FastInterp
