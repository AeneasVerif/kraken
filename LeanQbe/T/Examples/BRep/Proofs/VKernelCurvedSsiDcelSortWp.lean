/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 Stage-2 DCEL Sort/Wire & Extreme-Vertex CCW WP Proofs
  (`VKernelCurvedSsiDcelSortWp`, `2` Fns)

Proves 100% Tier-1 full functional `byteSem` WP specifications for:
- `brep_vkssi_dcel_sort_wire_stars_wp` (fn 21: exact strict `vkSsiAngleLt` vertex-star sorting
  and mutual `prev`/`next` bijection yielding `VkSsiStarWiredTwinsOk` & `VkSsiStarPartitionFrom`)
- `brep_vkssi_dcel_cycle_is_ccw_wp` (fn 22a: exact `vkSsiCycleIsCcwRef`)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

private theorem dcs_ne_f {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = false) :
    a = b := Classical.byContradiction (of_decide_eq_false h)

private theorem dcs_ne_t {a b : BitVec 64} (h : (CmpOp.ne.evalBits a b, ()).fst = true) :
    a ≠ b := of_decide_eq_true h

private theorem dcs_eq_f {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = false) :
    a ≠ b := of_decide_eq_false h

private theorem dcs_eq_t {a b : BitVec 64} (h : (CmpOp.eq.evalBits a b, ()).fst = true) :
    a = b := of_decide_eq_true h

private theorem dcs_uge_t {a b : BitVec 64} (h : (CmpOp.uge.evalBits a b, ()).fst = true) :
    b.toNat ≤ a.toNat := by
  simp only [CmpOp.evalBits] at h; exact BitVec.le_def.mp (BitVec.ule_iff_le.mp h)

private theorem dcs_uge_f {a b : BitVec 64} (h : (CmpOp.uge.evalBits a b, ()).fst = false) :
    a.toNat < b.toNat := by
  simp only [CmpOp.evalBits] at h
  have h1 : ¬ (b ≤ a) := fun hle => by
    have h2 : b.ule a = true := BitVec.ule_iff_le.mpr hle
    rw [h2] at h; cases h
  rw [BitVec.le_def] at h1; omega

private theorem dcs_ult_t {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = true) :
    a.toNat < b.toNat := vkSsi_ult_true h

private theorem dcs_ult_f {a b : BitVec 64} (h : (CmpOp.ult.evalBits a b, ()).fst = false) :
    b.toNat ≤ a.toNat := vkSsi_ult_false h

private theorem dcs_ugt_t {a b : BitVec 64} (h : (CmpOp.ugt.evalBits a b, ()).fst = true) :
    b.toNat < a.toNat := vkSsi_ult_true h

private theorem dcs_ugt_f {a b : BitVec 64} (h : (CmpOp.ugt.evalBits a b, ()).fst = false) :
    a.toNat ≤ b.toNat := vkSsi_ult_false h

/-! ## 1. Pure Stage-2 Star-Permutation, Cyclic-Successor, & Partition Lemmas -/

private theorem vkSsi_dcel_list_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem vkSsi_dcel_list_getD_set_self {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (x : α) (hi : i < xs.length) : (xs.set i x).getD i default = x := by
  rw [vkSsi_dcel_list_getD_eq _ (by simp [hi]), List.getElem_set_self]

private theorem vkSsi_dcel_list_getD_set_ne {α : Type} [Inhabited α] (xs : List α) {i k : Nat}
    (x : α) (hk : k < xs.length) (hne : k ≠ i) :
    (xs.set i x).getD k default = xs.getD k default := by
  rw [vkSsi_dcel_list_getD_eq _ (by simp [hk]), List.getElem_set_ne (Ne.symm hne),
    ← vkSsi_dcel_list_getD_eq xs hk]

private theorem vkSsi_preStars_disjoint {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {nv : Nat}
    (hP : VkSsiPreStarsOk hes stars off deg nv) :
    ∀ u v, u < v → v < nv → off.getD u 0 + deg.getD u 0 ≤ off.getD v 0 := by
  have hSl := hP.2.2.2.2.2.2.2.2.1
  intro u v huv hv
  induction v with
  | zero => omega
  | succ v' ih =>
    have hStep := (hSl v' (by omega)).2.2.2.1 hv
    by_cases hu : u = v'
    · subst hu; omega
    · have h1 := ih (by omega) (by omega)
      have h2 := (hSl v' (by omega)).1; omega

private theorem vkSsi_preStars_swap_in_slice {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {nv v k1 k2 : Nat}
    (hP : VkSsiPreStarsOk hes stars off deg nv) (hv : v < nv)
    (hk1 : k1 < deg.getD v 0) (hk2 : k2 < deg.getD v 0) :
    let pos := off.getD v 0
    let s1 := stars.getD (pos + k1) default
    let s2 := stars.getD (pos + k2) default
    let stars' := (stars.set (pos + k1) s2).set (pos + k2) s1
    VkSsiPreStarsOk hes stars' off deg nv ∧
    (∀ idx, idx < stars.length → idx ≠ pos + k1 → idx ≠ pos + k2 →
      stars'.getD idx default = stars.getD idx default) := by
  have hSl := hP.2.2.2.2.2.2.2.2.1
  obtain ⟨hePos, hPos1, hPos2⟩ := hP.2.2.2.2.2.2.2.2.2
  have hStLen : stars.length = hes.length := hP.2.2.2.2.2.1
  have hvSl := hSl v hv
  let pos := off.getD v 0
  let s1 := stars.getD (pos + k1) default
  let s2 := stars.getD (pos + k2) default
  let stars' := (stars.set (pos + k1) s2).set (pos + k2) s1
  have hL1 : pos + k1 < stars.length := by omega
  have hL2 : pos + k2 < stars.length := by omega
  have hPres : ∀ idx, idx < stars.length → idx ≠ pos + k1 → idx ≠ pos + k2 →
      stars'.getD idx default = stars.getD idx default := by
    intro idx hidx hne1 hne2
    dsimp only [stars']
    rw [vkSsi_dcel_list_getD_set_ne _ _ (by simp; exact hidx) hne2,
      vkSsi_dcel_list_getD_set_ne _ _ hidx hne1]
  have hDisj := vkSsi_preStars_disjoint hP
  refine ⟨⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, by simp [hStLen],
    hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, fun u hu => ?_, ?_⟩, hPres⟩
  · have huSl := hSl u hu
    refine ⟨huSl.1, huSl.2.1, huSl.2.2.1, huSl.2.2.2.1, huSl.2.2.2.2.1, fun k hk => ?_⟩
    by_cases hEq2 : off.getD u 0 + k = pos + k2
    · have huv : u = v := Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hDisj u v hlt hv; omega
        · have := hDisj v u hgt hu; omega
      subst huv; dsimp only [stars']
      rw [hEq2, vkSsi_dcel_list_getD_set_self _ _ (by simp; exact hL2)]
      exact hvSl.2.2.2.2.2 k1 hk1
    · by_cases hEq1 : off.getD u 0 + k = pos + k1
      · have huv : u = v := Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hDisj u v hlt hv; omega
          · have := hDisj v u hgt hu; omega
        subst huv; dsimp only [stars']
        rw [vkSsi_dcel_list_getD_set_ne _ _ (by rw [List.length_set]; have := hvSl.2.1; omega) hEq2,
          hEq1, vkSsi_dcel_list_getD_set_self _ _ hL1]
        exact hvSl.2.2.2.2.2 k2 hk2
      · rw [hPres _ (by have := huSl.2.1; omega) hEq1 hEq2]; exact huSl.2.2.2.2.2 k hk
  · let hePos' : Nat → Nat := fun e =>
      if hePos e = pos + k1 then pos + k2
      else if hePos e = pos + k2 then pos + k1
      else hePos e
    have hP1 : hePos s1.heId = pos + k1 := hPos2 (pos + k1) hL1
    have hP2 : hePos s2.heId = pos + k2 := hPos2 (pos + k2) hL2
    refine ⟨hePos', fun e he => ?_, fun idx hidx => ?_⟩
    · have hp := hPos1 e he
      dsimp only [hePos']
      by_cases h1 : hePos e = pos + k1
      · simp only [h1, ↓reduceIte]
        refine ⟨by rw [List.length_set, List.length_set]; exact hL2, ?_⟩
        rw [vkSsi_dcel_list_getD_set_self _ _ (by rw [List.length_set]; exact hL2)]
        have := hp.2; rwa [h1] at this
      · by_cases h2 : hePos e = pos + k2
        · have hne : pos + k2 ≠ pos + k1 := fun h => h1 (h2.trans h)
          simp only [h2, hne, ↓reduceIte]
          refine ⟨by rw [List.length_set, List.length_set]; exact hL1, ?_⟩
          rw [vkSsi_dcel_list_getD_set_ne _ _ (by rw [List.length_set]; exact hL1) (Ne.symm hne),
            vkSsi_dcel_list_getD_set_self _ _ hL1]
          have := hp.2; rwa [h2] at this
        · simp only [h1, h2, ↓reduceIte]
          refine ⟨by rw [List.length_set, List.length_set]; exact hp.1, ?_⟩
          rw [hPres _ hp.1 h1 h2]; exact hp.2
    · rw [List.length_set, List.length_set] at hidx
      dsimp only [hePos']
      by_cases h2 : idx = pos + k2
      · subst h2
        rw [vkSsi_dcel_list_getD_set_self _ _ (by rw [List.length_set]; exact hL2), hP1]
        simp
      · by_cases h1 : idx = pos + k1
        · subst h1
          rw [vkSsi_dcel_list_getD_set_ne _ _ (by rw [List.length_set]; exact hL1) h2,
            vkSsi_dcel_list_getD_set_self _ _ hL1, hP2]
          simp
        · rw [hPres idx hidx h1 h2, hPos2 idx hidx]; simp [h1, h2]

private theorem vkSsi_preStars_slice_cover {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {nv : Nat}
    (hP : VkSsiPreStarsOk hes stars off deg nv) :
    ∀ idx, idx < hes.length →
      ∃ v, v < nv ∧ off.getD v 0 ≤ idx ∧ idx < off.getD v 0 + deg.getD v 0 := by
  have hSl := hP.2.2.2.2.2.2.2.2.1
  have hCover : ∀ k, k ≤ nv → 0 < k → ∀ idx,
      idx < off.getD (k - 1) 0 + deg.getD (k - 1) 0 →
      ∃ v, v < k ∧ off.getD v 0 ≤ idx ∧ idx < off.getD v 0 + deg.getD v 0 := by
    intro k; induction k with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hle _ idx hlt
      by_cases hm0 : m = 0
      · subst hm0
        have h0 := (hSl 0 (by omega)).2.2.1 rfl
        exact ⟨0, by omega, by omega, by simpa using hlt⟩
      · by_cases hge : off.getD m 0 ≤ idx
        · exact ⟨m, by omega, hge, by simpa using hlt⟩
        · have hprev := (hSl (m - 1) (by omega)).2.2.2.1 (by omega)
          rw [show m - 1 + 1 = m by omega] at hprev
          obtain ⟨v, hv, h1, h2⟩ := ih (by omega) (by omega) idx (by omega)
          exact ⟨v, by omega, h1, h2⟩
  intro idx hidx
  have hnv := hP.1
  cases hnvC : nv with
  | zero => omega
  | succ m =>
    have hLast := (hSl m (by omega)).2.2.2.2.1 (by omega)
    have h := hCover (m + 1) (by omega) (by omega) idx
      (by rw [Nat.add_sub_cancel, hLast]; exact hidx)
    simpa [hnvC] using h

private theorem vkSsi_star_succ_of_preStars {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {nv : Nat}
    (hP : VkSsiPreStarsOk hes stars off deg nv) :
    ∃ (succ succInv : Nat → Nat),
      (∀ e, e < hes.length → succ e < hes.length) ∧
      (∀ e, e < hes.length → succInv e < hes.length) ∧
      (∀ e, e < hes.length → succInv (succ e) = e) ∧
      (∀ e, e < hes.length → succ (succInv e) = e) ∧
      ∀ v, v < nv → ∀ k, k < deg.getD v 0 →
        let pos := off.getD v 0
        let he := (stars.getD (pos + k) default).heId
        let nxtIdx := if k + 1 < deg.getD v 0 then pos + k + 1 else pos
        let nxtHe := (stars.getD nxtIdx default).heId
        succ he = nxtHe ∧ succInv nxtHe = he ∧ (hes.getD he default).vFrom = v := by
  have hSl := hP.2.2.2.2.2.2.2.2.1
  obtain ⟨hePos, hPos1, hPos2⟩ := hP.2.2.2.2.2.2.2.2.2
  have hStLen : stars.length = hes.length := hP.2.2.2.2.2.1
  have hCov := vkSsi_preStars_slice_cover hP
  let succ : Nat → Nat := fun e =>
    let idx := hePos e
    let st := stars.getD idx default
    let p := st.starFirst
    let d := st.starDeg
    let nxtIdx := if idx + 1 < p + d then idx + 1 else p
    (stars.getD nxtIdx default).heId
  let succInv : Nat → Nat := fun e =>
    let idx := hePos e
    let st := stars.getD idx default
    let p := st.starFirst
    let d := st.starDeg
    let prvIdx := if p < idx then idx - 1 else p + d - 1
    (stars.getD prvIdx default).heId
  have hIdxSlice : ∀ idx, idx < hes.length →
      let st := stars.getD idx default
      st.vertId < nv ∧ st.starFirst = off.getD st.vertId 0 ∧
      st.starDeg = deg.getD st.vertId 0 ∧ 0 < st.starDeg ∧
      st.starFirst ≤ idx ∧ idx < st.starFirst + st.starDeg ∧
      st.starFirst + st.starDeg ≤ hes.length := by
    intro idx hidx
    obtain ⟨v, hv, hlo, hhi⟩ := hCov idx hidx
    have hvSl := hSl v hv
    have hs := hvSl.2.2.2.2.2 (idx - off.getD v 0) (by omega)
    rw [Nat.add_sub_cancel' hlo] at hs
    refine ⟨by rw [hs.1]; exact hv, by rw [hs.1, hs.2.1], by rw [hs.1, hs.2.2.1],
      by rw [hs.2.2.1]; exact hvSl.1, by rw [hs.2.1]; exact hlo,
      by rw [hs.2.1, hs.2.2.1]; exact hhi, by rw [hs.2.1, hs.2.2.1]; exact hvSl.2.1⟩
  have hSuccB : ∀ e, e < hes.length → succ e < hes.length := by
    intro e he
    have hp := hPos1 e he
    have hs := hIdxSlice (hePos e) (by omega)
    let p := (stars.getD (hePos e) default).starFirst
    let d := (stars.getD (hePos e) default).starDeg
    let ni := if hePos e + 1 < p + d then hePos e + 1 else p
    have hNxtLt : ni < hes.length := by dsimp only [ni, p, d]; split <;> omega
    obtain ⟨v, hv, hlo, hhi⟩ := hCov ni hNxtLt
    have hOk := (hSl v hv).2.2.2.2.2 (ni - off.getD v 0) (by omega)
    rw [Nat.add_sub_cancel' hlo] at hOk
    exact hOk.2.2.2.1
  have hInvB : ∀ e, e < hes.length → succInv e < hes.length := by
    intro e he
    have hp := hPos1 e he
    have hs := hIdxSlice (hePos e) (by omega)
    let p := (stars.getD (hePos e) default).starFirst
    let d := (stars.getD (hePos e) default).starDeg
    let pi := if p < hePos e then hePos e - 1 else p + d - 1
    have hPrvLt : pi < hes.length := by dsimp only [pi, p, d]; split <;> omega
    obtain ⟨v, hv, hlo, hhi⟩ := hCov pi hPrvLt
    have hOk := (hSl v hv).2.2.2.2.2 (pi - off.getD v 0) (by omega)
    rw [Nat.add_sub_cancel' hlo] at hOk
    exact hOk.2.2.2.1
  have hInvS : ∀ e, e < hes.length → succInv (succ e) = e := by
    intro e he
    have hp := hPos1 e he
    have hs := hIdxSlice (hePos e) (by omega)
    let idx := hePos e; let v := (stars.getD idx default).vertId
    let p := off.getD v 0; let d := deg.getD v 0
    have hpE : (stars.getD idx default).starFirst = p := hs.2.1
    have hdE : (stars.getD idx default).starDeg = d := hs.2.2.1
    have hDPos : 0 < d := by rw [← hdE]; exact hs.2.2.2.1
    have hIdxLo : p ≤ idx := by rw [← hpE]; exact hs.2.2.2.2.1
    have hIdxHi : idx < p + d := by rw [← hpE, ← hdE]; exact hs.2.2.2.2.2.1
    have hPdLe : p + d ≤ hes.length := by rw [← hpE, ← hdE]; exact hs.2.2.2.2.2.2
    let nxtIdx := if idx + 1 < p + d then idx + 1 else p
    have hNxtB : p ≤ nxtIdx ∧ nxtIdx < p + d := by dsimp [nxtIdx]; split <;> omega
    have hNxtOk := (hSl v hs.1).2.2.2.2.2 (nxtIdx - p) (by omega)
    rw [Nat.add_sub_cancel' hNxtB.1] at hNxtOk
    have hSuccEq : succ e = (stars.getD nxtIdx default).heId := by
      dsimp only [succ]; rw [hpE, hdE]
    have hPosNxt : hePos (succ e) = nxtIdx := by
      rw [hSuccEq]; exact hPos2 nxtIdx (by rw [hStLen]; omega)
    dsimp only [succInv]
    rw [hPosNxt, hNxtOk.2.1, hNxtOk.2.2.1]
    have hBack : (if p < nxtIdx then nxtIdx - 1 else p + d - 1) = idx := by
      dsimp [nxtIdx]; split
      · simp only [show p < idx + 1 by omega, ↓reduceIte]; omega
      · simp only [show ¬ p < p by omega, ↓reduceIte]; omega
    rw [hBack]; exact hp.2
  have hSInv : ∀ e, e < hes.length → succ (succInv e) = e := by
    intro e he
    have hp := hPos1 e he
    have hs := hIdxSlice (hePos e) (by omega)
    let idx := hePos e; let v := (stars.getD idx default).vertId
    let p := off.getD v 0; let d := deg.getD v 0
    have hpE : (stars.getD idx default).starFirst = p := hs.2.1
    have hdE : (stars.getD idx default).starDeg = d := hs.2.2.1
    have hDPos : 0 < d := by rw [← hdE]; exact hs.2.2.2.1
    have hIdxLo : p ≤ idx := by rw [← hpE]; exact hs.2.2.2.2.1
    have hIdxHi : idx < p + d := by rw [← hpE, ← hdE]; exact hs.2.2.2.2.2.1
    have hPdLe : p + d ≤ hes.length := by rw [← hpE, ← hdE]; exact hs.2.2.2.2.2.2
    let prvIdx := if p < idx then idx - 1 else p + d - 1
    have hPrvB : p ≤ prvIdx ∧ prvIdx < p + d := by dsimp [prvIdx]; split <;> omega
    have hPrvOk := (hSl v hs.1).2.2.2.2.2 (prvIdx - p) (by omega)
    rw [Nat.add_sub_cancel' hPrvB.1] at hPrvOk
    have hInvEq : succInv e = (stars.getD prvIdx default).heId := by
      dsimp only [succInv]; rw [hpE, hdE]
    have hPosPrv : hePos (succInv e) = prvIdx := by
      rw [hInvEq]; exact hPos2 prvIdx (by rw [hStLen]; omega)
    dsimp only [succ]
    rw [hPosPrv, hPrvOk.2.1, hPrvOk.2.2.1]
    have hFwd : (if prvIdx + 1 < p + d then prvIdx + 1 else p) = idx := by
      dsimp [prvIdx]; split
      · simp only [show idx - 1 + 1 < p + d by omega, ↓reduceIte]; omega
      · simp only [show ¬ (p + d - 1 + 1 < p + d) by omega, ↓reduceIte]; omega
    rw [hFwd]; exact hp.2
  refine ⟨succ, succInv, hSuccB, hInvB, hInvS, hSInv, fun v hv k hk => ?_⟩
  have hvSl := hSl v hv
  have hstK := hvSl.2.2.2.2.2 k hk
  have hPosK : hePos (stars.getD (off.getD v 0 + k) default).heId = off.getD v 0 + k :=
    hPos2 (off.getD v 0 + k) (by omega)
  have hSuccK : succ (stars.getD (off.getD v 0 + k) default).heId =
      (stars.getD (if k + 1 < deg.getD v 0 then off.getD v 0 + k + 1 else off.getD v 0)
        default).heId := by
    dsimp only [succ]; rw [hPosK, hstK.2.1, hstK.2.2.1]
    congr 2
    by_cases h : k + 1 < deg.getD v 0
    · simp only [h, show off.getD v 0 + k + 1 < off.getD v 0 + deg.getD v 0 by omega, ↓reduceIte]
    · simp only [h, show ¬ (off.getD v 0 + k + 1 < off.getD v 0 + deg.getD v 0) by omega,
        ↓reduceIte]
  exact ⟨hSuccK, by rw [← hSuccK]; exact hInvS _ hstK.2.2.2.1, hstK.2.2.2.2.1⟩

private theorem vkSsi_stage2_starPartition {hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {nv : Nat}
    (hP : VkSsiPreStarsOk hes stars off deg nv)
    (hSorted : ∀ v, v < nv → ∀ k, k < deg.getD v 0 →
      let pos := off.getD v 0
      let st := stars.getD (pos + k) default
      (0 < k →
        let stPrev := stars.getD (pos + k - 1) default
        vkSsiAngleLt stPrev.tx stPrev.ty stPrev.kappa st.tx st.ty st.kappa) ∧
      let nxtIdx := if k + 1 < deg.getD v 0 then pos + k + 1 else pos
      let nxtHe := (stars.getD nxtIdx default).heId
      (hes.getD st.heId default).prev = (hes.getD nxtHe default).twin) :
    VkSsiStarPartitionFrom hes stars nv hes.length 0 0 := by
  have hSl := hP.2.2.2.2.2.2.2.2.1
  obtain ⟨hePos, _, hPos2⟩ := hP.2.2.2.2.2.2.2.2.2
  have hStLen : stars.length = hes.length := hP.2.2.2.2.2.1
  have hRec : ∀ fuel v, v ≤ nv →
      stars.length - (if v < nv then off.getD v 0 else stars.length) ≤ fuel →
      VkSsiStarPartitionFrom hes stars nv fuel
        (if v < nv then off.getD v 0 else stars.length) v := by
    intro fuel; induction fuel with
    | zero =>
      intro v hv hle
      by_cases hlt : v < nv
      · simp only [hlt, ↓reduceIte] at hle ⊢
        have := (hSl v hlt).1; have := (hSl v hlt).2.1; omega
      · simp only [hlt, ↓reduceIte]; exact ⟨rfl, by omega⟩
    | succ m ih =>
      intro v hv hle
      unfold VkSsiStarPartitionFrom
      by_cases hlt : v < nv
      · simp only [hlt, ↓reduceIte] at hle ⊢
        have hvSl := hSl v hlt
        have hposLt : off.getD v 0 < stars.length := by omega
        simp only [hposLt, ↓reduceDIte]
        have hDeg0 : (stars[off.getD v 0]'hposLt).starDeg = deg.getD v 0 := by
          have := (hvSl.2.2.2.2.2 0 hvSl.1).2.2.1
          rwa [Nat.add_zero, vkSsi_dcel_list_getD_eq stars hposLt] at this
        refine ⟨trivial, ?_, ?_⟩
        · rw [hDeg0]
          refine ⟨hvSl.1, by omega, fun k hk => ?_⟩
          have hs := hvSl.2.2.2.2.2 k hk
          have hSrt := hSorted v hlt k hk
          refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun hkPos => ?_,
            ?_, hSrt.2⟩
          · refine ⟨?_, hSrt.1 hkPos⟩
            intro heq
            have h1 := hPos2 (off.getD v 0 + k) (by omega)
            have h2 := hPos2 (off.getD v 0) (by omega)
            rw [heq] at h1; omega
          · by_cases h1 : k + 1 < deg.getD v 0
            · simp only [h1, ↓reduceIte]; exact (hvSl.2.2.2.2.2 (k + 1) h1).2.2.2.1
            · simp only [h1, ↓reduceIte]; exact (hvSl.2.2.2.2.2 0 hvSl.1).2.2.2.1
        · rw [hDeg0]
          have hNext : off.getD v 0 + deg.getD v 0 =
              if v + 1 < nv then off.getD (v + 1) 0 else stars.length := by
            by_cases h1 : v + 1 < nv
            · simp only [h1, ↓reduceIte]; exact (hvSl.2.2.2.1 h1).symm
            · simp only [h1, ↓reduceIte]; rw [hStLen]; exact hvSl.2.2.2.2.1 (by omega)
          rw [hNext]; exact ih (v + 1) (by omega) (by rw [← hNext]; omega)
      · simp only [hlt, ↓reduceIte, show ¬ stars.length < stars.length by omega, ↓reduceDIte]
        exact ⟨trivial, by omega⟩
  have h0 : (0 : Nat) = if 0 < nv then off.getD 0 0 else stars.length := by
    have hnv := hP.1; simp only [show 0 < nv by omega, ↓reduceIte]
    exact ((hSl 0 (by omega)).2.2.1 rfl).symm
  conv => arg 5; rw [h0]
  exact hRec hes.length 0 (Nat.zero_le _) (by rw [← h0, Nat.sub_zero, hStLen]; exact Nat.le_refl _)

private theorem vkSsi_stage2_wired_twins {hes0 hes : List Dcel2DHeModel}
    {stars : List Dcel2DStarEntryModel} {off deg : List Nat} {nv : Nat}
    (hUnw : VkSsiUnwiredTwinsOk hes0 nv)
    (hP : VkSsiPreStarsOk hes stars off deg nv)
    (hLen : hes.length = hes0.length)
    (hPres : ∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hes.length),
      (hes[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hes[e]'h2).vTo = (hes0[e]'h1).vTo ∧
      (hes[e]'h2).twin = (hes0[e]'h1).twin ∧ (hes[e]'h2).faceId = 0 ∧
      (hes[e]'h2).curveId = (hes0[e]'h1).curveId ∧ (hes[e]'h2).flags = (hes0[e]'h1).flags)
    (hWired : ∀ v, v < nv → ∀ k, k < deg.getD v 0 →
      let pos := off.getD v 0
      let he := (stars.getD (pos + k) default).heId
      let nxtIdx := if k + 1 < deg.getD v 0 then pos + k + 1 else pos
      let nxtHe := (stars.getD nxtIdx default).heId
      let twNxt := (hes.getD nxtHe default).twin
      twNxt < hes.length ∧ twNxt ≠ he ∧
      (hes.getD he default).prev = twNxt ∧ (hes.getD twNxt default).next = he) :
    VkSsiStarWiredTwinsOk hes nv 1 ∧
    (∀ (e : Nat) (he : e < hes.length), ((hes[e]'he).flags &&& 12#32) = 0#32) := by
  obtain ⟨succ, succInv, hSB, hIB, hIS, hSI, hSFor⟩ := vkSsi_star_succ_of_preStars hP
  obtain ⟨hePos, hPos1, _⟩ := hP.2.2.2.2.2.2.2.2.2
  have hStLen : stars.length = hes.length := hP.2.2.2.2.2.1
  have hCov := vkSsi_preStars_slice_cover hP
  have hUnwFor := hUnw.2.2.2.2.2
  have hHeBase : ∀ (e : Nat) (he : e < hes.length),
      let h := hes[e]'he
      h.vFrom < nv ∧ h.vTo < nv ∧ h.vFrom ≠ h.vTo ∧ h.faceId = 0 ∧
      (h.flags &&& dcel2dHeActiveFlag) ≠ 0#32 ∧ (h.flags &&& 12#32) = 0#32 ∧
      ∃ htw : h.twin < hes.length,
        let tw := hes[h.twin]'htw
        h.twin ≠ e ∧ tw.twin = e ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
        tw.curveId = h.curveId ∧ (tw.flags &&& 11#32) = (h.flags &&& 11#32) := by
    intro e he
    have he0 : e < hes0.length := by omega
    have hp := hPres e he0 he
    have hu := hUnwFor e he0
    obtain ⟨htw0, hu2⟩ := hu.2.2.2.2.2.2
    have htw : (hes[e]'he).twin < hes.length := by rw [hp.2.2.1]; omega
    have hpt := hPres (hes[e]'he).twin (by rw [hp.2.2.1]; exact htw0) htw
    have hTw0Eq : hes0[(hes[e]'he).twin]'(by rw [hp.2.2.1]; exact htw0) =
        hes0[(hes0[e]'he0).twin]'htw0 := by simp only [hp.2.2.1]
    refine ⟨by rw [hp.1]; exact hu.1, by rw [hp.2.1]; exact hu.2.1,
      by rw [hp.1, hp.2.1]; exact hu.2.2.1, hp.2.2.2.1,
      by rw [hp.2.2.2.2.2]; exact hu.2.2.2.2.1, by rw [hp.2.2.2.2.2]; exact hu.2.2.2.2.2.1,
      htw, by rw [hp.2.2.1]; exact hu2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpt.2.2.1, hTw0Eq]; exact hu2.2.1
    · rw [hpt.1, hTw0Eq, hp.2.1]; exact hu2.2.2.1
    · rw [hpt.2.1, hTw0Eq, hp.1]; exact hu2.2.2.2.1
    · rw [hpt.2.2.2.2.1, hTw0Eq, hp.2.2.2.2.1]; exact hu2.2.2.2.2.1
    · rw [hpt.2.2.2.2.2, hTw0Eq, hp.2.2.2.2.2]; exact hu2.2.2.2.2.2
  have hEdgeWire : ∀ e, e < hes.length →
      let twS := (hes.getD (succ e) default).twin
      twS < hes.length ∧ twS ≠ e ∧
      (hes.getD e default).prev = twS ∧ (hes.getD twS default).next = e ∧
      (hes.getD (succ e) default).vFrom = (hes.getD e default).vFrom := by
    intro e he
    have hp := hPos1 e he
    obtain ⟨v, hv, hlo, hhi⟩ := hCov (hePos e) (by omega)
    let k := hePos e - off.getD v 0
    have hk : k < deg.getD v 0 := by omega
    have heEq : (stars.getD (off.getD v 0 + k) default).heId = e := by
      rw [Nat.add_sub_cancel' hlo]; exact hp.2
    have hS := hSFor v hv k hk
    have hW := hWired v hv k hk
    dsimp only at hS hW; rw [heEq] at hS hW
    have hVNext : (hes.getD (succ e) default).vFrom = v := by
      have hk2 : (if k + 1 < deg.getD v 0 then k + 1 else 0) < deg.getD v 0 := by
        have := (hP.2.2.2.2.2.2.2.2.1 v hv).1; split <;> omega
      have hS2 := hSFor v hv _ hk2
      rw [hS.1]; by_cases h : k + 1 < deg.getD v 0
      · simp only [h, ↓reduceIte] at hS2 ⊢; rw [Nat.add_assoc] at hS2; exact hS2.2.2
      · simp only [h, ↓reduceIte, Nat.add_zero] at hS2 ⊢; exact hS2.2.2
    rw [hS.1] at hVNext ⊢
    exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, by rw [hVNext, hS.2.2]⟩
  refine ⟨⟨by have := hUnw.1; omega,
    by have := hUnw.2.1; unfold dcel2dMaxCount vkSsiMaxArcs at *; omega,
    by have := hUnw.2.2.1; omega, by have := hUnw.2.2.2.1; omega,
    by have := hUnw.2.2.2.2.1; unfold dcel2dMaxCount vkSsiMaxVerts at *; omega,
    by decide, by unfold dcel2dMaxCount; decide, succ, succInv, hSB, hIB, hIS, hSI,
    fun e he => ?_⟩, fun e he => (hHeBase e he).2.2.2.2.2.1⟩
  have hb := hHeBase e he
  obtain ⟨htw, htwP⟩ := hb.2.2.2.2.2.2
  have hWe := hEdgeWire e he
  have hTw := hEdgeWire (succInv (hes[e]'he).twin) (hIB _ htw)
  rw [hSI _ htw] at hTw
  have hTwTwin : (hes.getD (hes[e]'he).twin default).twin = e := by
    rw [vkSsi_dcel_list_getD_eq hes htw]; exact htwP.2.1
  rw [hTwTwin] at hTw
  have hPrevEq : (hes[e]'he).prev = (hes.getD (succ e) default).twin := by
    rw [← vkSsi_dcel_list_getD_eq hes he]; exact hWe.2.2.1
  have hNextEq : (hes[e]'he).next = succInv (hes[e]'he).twin := by
    have h1 := hTw.2.2.2.1; rw [vkSsi_dcel_list_getD_eq hes he] at h1; exact h1
  have hpr : (hes[e]'he).prev < hes.length := by rw [hPrevEq]; exact hWe.1
  have hnx : (hes[e]'he).next < hes.length := by rw [hNextEq]; exact hIB _ htw
  have hNxVf : (hes[(hes[e]'he).next]'hnx).vFrom = (hes[e]'he).vTo := by
    have h1 := hTw.2.2.2.2
    rw [vkSsi_dcel_list_getD_eq hes htw, htwP.2.2.1] at h1
    rw [← vkSsi_dcel_list_getD_eq hes hnx, hNextEq]; exact h1.symm
  exact ⟨hb.1, hb.2.1, hb.2.2.1, by rw [hb.2.2.2.1]; decide, hb.2.2.2.2.1, htw, hnx, hpr,
    htwP.1, htwP.2.1, htwP.2.2.1, htwP.2.2.2.1, htwP.2.2.2.2.1, htwP.2.2.2.2.2,
    hPrevEq, hNextEq,
    by rw [hNextEq]; exact Ne.symm hTw.2.1, by rw [hPrevEq]; exact hWe.2.1,
    hNxVf, by rw [(hHeBase _ hnx).2.2.2.1, hb.2.2.2.1],
    by rw [(hHeBase _ hpr).2.2.2.1, hb.2.2.2.1]⟩

/-! ## 2. `brep_vkssi_dcel_sort_wire_stars` Tier-1 WP Proof (fn 21) -/

private abbrev vkSsiStarCopy4Expr {rs : List Ty} (starsPtr pBv : BitVec 64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pBv, Arg.imm 1, ()) } fun a1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var a1.fst, Arg.imm 64, ()) } fun q1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var starsPtr, Arg.var q1.fst, ()) } fun b1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var pBv, Arg.imm 64, ()) } fun r1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var starsPtr, Arg.var r1.fst, ()) } fun c1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var c1.fst, Arg.imm 8, ()) } fun f1 =>
  Expr.load i64 (Arg.var f1.fst) fun v1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var b1.fst, Arg.imm 8, ()) } fun o1 =>
  Expr.store (Arg.var v1) (Arg.var o1.fst)
   (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pBv, Arg.imm 1, ()) } fun a4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var a4.fst, Arg.imm 64, ()) } fun q4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var starsPtr, Arg.var q4.fst, ()) } fun b4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var pBv, Arg.imm 64, ()) } fun r4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var starsPtr, Arg.var r4.fst, ()) } fun c4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var c4.fst, Arg.imm 32, ()) } fun f4 =>
    Expr.load i64 (Arg.var f4.fst) fun v4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var b4.fst, Arg.imm 32, ()) } fun o4 =>
    Expr.store (Arg.var v4) (Arg.var o4.fst)
     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pBv, Arg.imm 1, ()) } fun a5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var a5.fst, Arg.imm 64, ()) } fun q5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var starsPtr, Arg.var q5.fst, ()) } fun b5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var pBv, Arg.imm 64, ()) } fun r5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var starsPtr, Arg.var r5.fst, ()) } fun c5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var c5.fst, Arg.imm 40, ()) } fun f5 =>
      Expr.load i64 (Arg.var f5.fst) fun v5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var b5.fst, Arg.imm 40, ()) } fun o5 =>
      Expr.store (Arg.var v5) (Arg.var o5.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pBv, Arg.imm 1, ()) } fun a6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var a6.fst, Arg.imm 64, ()) } fun q6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var starsPtr, Arg.var q6.fst, ()) } fun b6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var pBv, Arg.imm 64, ()) } fun r6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var starsPtr, Arg.var r6.fst, ()) } fun c6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var c6.fst, Arg.imm 48, ()) } fun f6 =>
        Expr.load i64 (Arg.var f6.fst) fun v6 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var b6.fst, Arg.imm 48, ()) } fun o6 =>
        Expr.store (Arg.var v6) (Arg.var o6.fst) k)))

private theorem vkSsi_wp_star_copy4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (starsPtr : BitVec 64) {pBv : BitVec 64} {heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {F : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hp : pBv.toNat < stars.length) (hp1 : (pBv + (1 : BitVec 64)).toNat < stars.length)
    (hpNe : pBv.toNat ≠ (pBv + (1 : BitVec 64)).toNat)
    (hSameMeta : (stars[(pBv + (1 : BitVec 64)).toNat]'hp1).vertId = (stars[pBv.toNat]'hp).vertId ∧
      (stars[(pBv + (1 : BitVec 64)).toNat]'hp1).starFirst = (stars[pBv.toNat]'hp).starFirst ∧
      (stars[(pBv + (1 : BitVec 64)).toNat]'hp1).starDeg = (stars[pBv.toNat]'hp).starDeg ∧
      (stars[(pBv + (1 : BitVec 64)).toNat]'hp1).pad = (stars[pBv.toNat]'hp).pad)
    (hm : (VkSsiDcelStarArrayAt starsPtr stars heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelStarArrayAt starsPtr
        (stars.set (pBv + (1 : BitVec 64)).toNat (stars[pBv.toNat]'hp)) heCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X (vkSsiStarCopy4Expr starsPtr pBv k) m := by
  obtain ⟨_, _, _, _, ⟨hlen, hcap, hIn, _⟩, _⟩ := sep_iff.mp hm
  have hSrcIn := hIn _ (List.getElem_mem hp)
  have hDstIn := hIn _ (List.getElem_mem hp1)
  let p1Bv := pBv + (1 : BitVec 64)
  let src := stars[pBv.toNat]'hp
  let dst := stars[p1Bv.toNat]'hp1
  let s1 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, src.heId, dst.starFirst, dst.starDeg, dst.tx, dst.ty, dst.kappa, dst.pad⟩
  let s4 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, src.heId, dst.starFirst, dst.starDeg, src.tx, dst.ty, dst.kappa, dst.pad⟩
  let s5 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, src.heId, dst.starFirst, dst.starDeg, src.tx, src.ty, dst.kappa, dst.pad⟩
  let s6 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, src.heId, dst.starFirst, dst.starDeg, src.tx, src.ty, src.kappa, dst.pad⟩
  have hEqSrc : s6 = src := by
    rcases hSameMeta with ⟨h1, h2, h3, h4⟩
    change (⟨dst.vertId, src.heId, dst.starFirst, dst.starDeg, src.tx, src.ty, src.kappa, dst.pad⟩ :
      Dcel2DStarEntryModel) = src
    cases hS : src; cases hD : dst
    simp only [src, dst, p1Bv, hS, hD] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  have hSrcGet : ∀ (x : Dcel2DStarEntryModel),
      (stars.set p1Bv.toNat x)[pBv.toNat]'(by simp [hp]) = src := fun _ =>
    List.getElem_set_ne (Ne.symm hpNe) (hj := by simp [hp])
  apply vkSsi_wp_add64
  apply vkSsi_wp_addr_rec64_0 (by dsimp only [Arg.val]; omega) hcap
  apply vkSsi_wp_load_star_fld starsPtr (fld := 1) rfl (by decide) hp hm
  apply vkSsi_wp_store_star_fld starsPtr (fld := 1) s1 rfl (by decide) hp1
    ⟨hDstIn.1, hSrcIn.2.1, hDstIn.2.2⟩ (by rfl) hm; intro m1 hm1
  apply vkSsi_wp_add64
  apply vkSsi_wp_addr_rec64_0 (by dsimp only [Arg.val]; omega) hcap
  apply vkSsi_wp_load_star_fld starsPtr (fld := 4) rfl (by decide) (by simp [hp]) hm1
  apply vkSsi_wp_store_star_fld starsPtr (fld := 4) s4 rfl (by decide)
    (by dsimp only [Arg.val]; rw [List.length_set]; exact hp1)
    ⟨hDstIn.1, hSrcIn.2.1, hDstIn.2.2.1, hDstIn.2.2.2.1, hSrcIn.2.2.2.2.1, hDstIn.2.2.2.2.2⟩
    (by dsimp only [Arg.val]; rw [List.getElem_set_self, hSrcGet]; rfl) hm1
  intro m2 hm2; dsimp only [Arg.val] at hm2; rw [List.set_set] at hm2
  apply vkSsi_wp_add64
  apply vkSsi_wp_addr_rec64_0 (by dsimp only [Arg.val]; omega) hcap
  apply vkSsi_wp_load_star_fld starsPtr (fld := 5) rfl (by decide) (by simp [hp]) hm2
  apply vkSsi_wp_store_star_fld starsPtr (fld := 5) s5 rfl (by decide)
    (by dsimp only [Arg.val]; rw [List.length_set]; exact hp1)
    ⟨hDstIn.1, hSrcIn.2.1, hDstIn.2.2.1, hDstIn.2.2.2.1, hSrcIn.2.2.2.2.1, hSrcIn.2.2.2.2.2.1,
     hDstIn.2.2.2.2.2.2⟩
    (by dsimp only [Arg.val]; rw [List.getElem_set_self, hSrcGet]; rfl) hm2
  intro m3 hm3; dsimp only [Arg.val] at hm3; rw [List.set_set] at hm3
  apply vkSsi_wp_add64
  apply vkSsi_wp_addr_rec64_0 (by dsimp only [Arg.val]; omega) hcap
  apply vkSsi_wp_load_star_fld starsPtr (fld := 6) rfl (by decide) (by simp [hp]) hm3
  apply vkSsi_wp_store_star_fld starsPtr (fld := 6) s6 rfl (by decide)
    (by dsimp only [Arg.val]; rw [List.length_set]; exact hp1)
    ⟨hDstIn.1, hSrcIn.2.1, hDstIn.2.2.1, hDstIn.2.2.2.1, hSrcIn.2.2.2.2.1, hSrcIn.2.2.2.2.2.1,
     hSrcIn.2.2.2.2.2.2.1, hDstIn.2.2.2.2.2.2.2⟩
    (by dsimp only [Arg.val]; rw [List.getElem_set_self, hSrcGet]; rfl) hm3
  intro m4 hm4; dsimp only [Arg.val] at hm4; rw [List.set_set, hEqSrc] at hm4; exact hk m4 hm4

private theorem vkSsi_wp_star_store4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (starsPtr : BitVec 64) {posBv jBv : BitVec 64} {heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {cur : Dcel2DStarEntryModel} {F : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hpj : (posBv + jBv).toNat < stars.length) (hCurIn : vkSsiDcelStarInI64 cur)
    (hSameMeta : (stars[(posBv + jBv).toNat]'hpj).vertId = cur.vertId ∧
      (stars[(posBv + jBv).toNat]'hpj).starFirst = cur.starFirst ∧
      (stars[(posBv + jBv).toNat]'hpj).starDeg = cur.starDeg ∧
      (stars[(posBv + jBv).toNat]'hpj).pad = cur.pad)
    (hm : (VkSsiDcelStarArrayAt starsPtr stars heCap ⋆ F) m)
    (hk : ∀ m', (VkSsiDcelStarArrayAt starsPtr (stars.set (posBv + jBv).toNat cur) heCap ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var posBv, Arg.var jBv, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p1.fst, Arg.imm 64, ()) } fun q1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var starsPtr, Arg.var q1.fst, ()) } fun b1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var b1.fst, Arg.imm 8, ()) } fun o1 =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 cur.heId)) (Arg.var o1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var posBv, Arg.var jBv, ()) } fun p4 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p4.fst, Arg.imm 64, ()) } fun q4 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var starsPtr, Arg.var q4.fst, ()) } fun b4 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var b4.fst, Arg.imm 32, ()) } fun o4 =>
         Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 cur.tx)) (Arg.var o4.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var posBv, Arg.var jBv, ()) } fun p5 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p5.fst, Arg.imm 64, ()) } fun q5 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var starsPtr, Arg.var q5.fst, ()) } fun b5 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var b5.fst, Arg.imm 40, ()) } fun o5 =>
           Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 cur.ty)) (Arg.var o5.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var posBv, Arg.var jBv, ()) } fun p6 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p6.fst, Arg.imm 64, ()) } fun q6 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var starsPtr, Arg.var q6.fst, ()) } fun b6 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var b6.fst, Arg.imm 48, ()) } fun o6 =>
             Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 cur.kappa))
               (Arg.var o6.fst) k)))) m := by
  obtain ⟨_, _, _, _, ⟨_, _, hIn, _⟩, _⟩ := sep_iff.mp hm
  have hOldJ := hIn _ (List.getElem_mem hpj)
  let dst := stars[(posBv + jBv).toNat]'hpj
  let s1 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, cur.heId, dst.starFirst, dst.starDeg, dst.tx, dst.ty, dst.kappa, dst.pad⟩
  let s4 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, cur.heId, dst.starFirst, dst.starDeg, cur.tx, dst.ty, dst.kappa, dst.pad⟩
  let s5 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, cur.heId, dst.starFirst, dst.starDeg, cur.tx, cur.ty, dst.kappa, dst.pad⟩
  let s6 : Dcel2DStarEntryModel :=
    ⟨dst.vertId, cur.heId, dst.starFirst, dst.starDeg, cur.tx, cur.ty, cur.kappa, dst.pad⟩
  have hs6Eq : s6 = cur := by
    rcases hSameMeta with ⟨h1, h2, h3, h4⟩
    change (⟨dst.vertId, cur.heId, dst.starFirst, dst.starDeg,
      cur.tx, cur.ty, cur.kappa, dst.pad⟩ : Dcel2DStarEntryModel) = cur
    cases hC : cur; cases hD : dst
    simp only [dst, hC, hD] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_star_idx starsPtr (fld := 1) s1 rfl (by decide) hpj
    ⟨hOldJ.1, hCurIn.2.1, hOldJ.2.2⟩ (by rfl) hm; intro m1 hm1
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_star_idx starsPtr (fld := 4) s4 rfl (by decide)
    (by dsimp only [Arg.val]; rw [List.length_set]; exact hpj)
    ⟨hOldJ.1, hCurIn.2.1, hOldJ.2.2.1, hOldJ.2.2.2.1, hCurIn.2.2.2.2.1, hOldJ.2.2.2.2.2⟩
    (by dsimp only [Arg.val]; rw [List.getElem_set_self]; rfl) hm1
  intro m2 hm2; dsimp only [Arg.val] at hm2; rw [List.set_set] at hm2
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_star_idx starsPtr (fld := 5) s5 rfl (by decide)
    (by dsimp only [Arg.val]; rw [List.length_set]; exact hpj)
    ⟨hOldJ.1, hCurIn.2.1, hOldJ.2.2.1, hOldJ.2.2.2.1, hCurIn.2.2.2.2.1, hCurIn.2.2.2.2.2.1,
     hOldJ.2.2.2.2.2.2⟩ (by dsimp only [Arg.val]; rw [List.getElem_set_self]; rfl) hm2
  intro m3 hm3; dsimp only [Arg.val] at hm3; rw [List.set_set] at hm3
  apply vkSsi_wp_add64
  apply vkSsi_wp_store_star_idx starsPtr (fld := 6) s6 rfl (by decide)
    (by dsimp only [Arg.val]; rw [List.length_set]; exact hpj)
    ⟨hOldJ.1, hCurIn.2.1, hOldJ.2.2.1, hOldJ.2.2.2.1, hCurIn.2.2.2.2.1, hCurIn.2.2.2.2.2.1,
     hCurIn.2.2.2.2.2.2.1, hOldJ.2.2.2.2.2.2.2⟩
    (by dsimp only [Arg.val]; rw [List.getElem_set_self]; rfl) hm3
  intro m4 hm4; dsimp only [Arg.val] at hm4; rw [List.set_set, hs6Eq] at hm4; exact hk m4 hm4

private theorem vkSsi_sort_j_virt_swap {hes : List Dcel2DHeModel}
    {starsJ starsV : List Dcel2DStarEntryModel} {off deg : List Nat}
    {cur : Dcel2DStarEntryModel} {v j : Nat}
    (hv : v < off.length) (hjPos : 1 ≤ j) (hjLt : j < deg.getD v 0)
    (hStL : starsJ.length = hes.length) (hPd : off.getD v 0 + deg.getD v 0 ≤ hes.length)
    (hPreVirt : VkSsiPreStarsOk hes (starsJ.set (off.getD v 0 + j) cur) off deg off.length)
    (hOutJ : ∀ idx, idx < hes.length → (idx < off.getD v 0 ∨ off.getD v 0 + deg.getD v 0 ≤ idx) →
      starsJ.getD idx default = starsV.getD idx default) :
    let pos := off.getD v 0
    let starsNext := starsJ.set (pos + j) (starsJ[pos + j - 1]'(by omega))
    starsNext.length = hes.length ∧
    (starsNext.getD (pos + (j - 1)) default).vertId = v ∧
    (starsNext.getD (pos + (j - 1)) default).starFirst = pos ∧
    (starsNext.getD (pos + (j - 1)) default).starDeg = deg.getD v 0 ∧
    (starsNext.getD (pos + (j - 1)) default).pad = 0 ∧
    VkSsiPreStarsOk hes (starsNext.set (pos + (j - 1)) cur) off deg off.length ∧
    (∀ idx, idx < hes.length → (idx < pos ∨ pos + deg.getD v 0 ≤ idx) →
      starsNext.getD idx default = starsV.getD idx default) := by
  dsimp only
  have hSubEq : off.getD v 0 + (j - 1) = off.getD v 0 + j - 1 := by omega
  have hVirtP := (hPreVirt.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 (j - 1) (by omega)
  rw [hSubEq, vkSsi_dcel_list_getD_set_ne _ _ (by omega) (by omega),
    vkSsi_dcel_list_getD_eq starsJ (by omega)] at hVirtP
  have hSwap := vkSsi_preStars_swap_in_slice hPreVirt hv (k1 := j - 1) (k2 := j)
    (by omega) hjLt
  have hVirtEq : (starsJ.set (off.getD v 0 + j) (starsJ[off.getD v 0 + j - 1]'(by omega))).set
      (off.getD v 0 + (j - 1)) cur =
      ((starsJ.set (off.getD v 0 + j) cur).set (off.getD v 0 + (j - 1))
        ((starsJ.set (off.getD v 0 + j) cur).getD (off.getD v 0 + j) default)).set
      (off.getD v 0 + j)
      ((starsJ.set (off.getD v 0 + j) cur).getD (off.getD v 0 + (j - 1)) default) := by
    rw [vkSsi_dcel_list_getD_set_self _ _ (by omega),
      vkSsi_dcel_list_getD_set_ne _ _ (by omega) (by omega),
      vkSsi_dcel_list_getD_eq starsJ (by omega)]
    apply List.ext_getElem (by simp)
    intro t ht1 ht2
    by_cases h1 : t = off.getD v 0 + j
    · subst h1
      rw [List.getElem_set_ne (by omega), List.getElem_set_self, List.getElem_set_self]
      simp only [hSubEq]
    · by_cases h2 : t = off.getD v 0 + (j - 1)
      · subst h2
        rw [List.getElem_set_self, List.getElem_set_ne (by omega), List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h1),
          List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h2),
          List.getElem_set_ne (Ne.symm h1)]
  have hAt : (starsJ.set (off.getD v 0 + j) (starsJ[off.getD v 0 + j - 1]'(by omega))).getD
      (off.getD v 0 + (j - 1)) default = starsJ[off.getD v 0 + j - 1]'(by omega) := by
    rw [vkSsi_dcel_list_getD_set_ne _ _ (by omega) (by omega),
      vkSsi_dcel_list_getD_eq starsJ (by omega)]; simp only [hSubEq]
  refine ⟨by simp [hStL], by rw [hAt]; exact hVirtP.1, by rw [hAt]; exact hVirtP.2.1,
    by rw [hAt]; exact hVirtP.2.2.1, by rw [hAt]; exact hVirtP.2.2.2.2.2.2,
    by rw [hVirtEq]; exact hSwap.1, fun idx hidx hout => ?_⟩
  rw [vkSsi_dcel_list_getD_set_ne _ _ (by omega) (by omega)]; exact hOutJ idx hidx hout

private theorem vkSsi_sort_k_wire_step_inv {hes0 hesK : List Dcel2DHeModel}
    {starsI : List Dcel2DStarEntryModel} {off deg : List Nat} {v k : Nat}
    (hUnw : VkSsiUnwiredTwinsOk hes0 off.length)
    (hDisj0 : ∀ u w, u < w → w < off.length → off.getD u 0 + deg.getD u 0 ≤ off.getD w 0)
    (hv : v < off.length) (hk : k < deg.getD v 0) (hhesKL : hesK.length = hes0.length)
    (hPresK : ∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hesK.length),
      (hesK[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hesK[e]'h2).vTo = (hes0[e]'h1).vTo ∧
      (hesK[e]'h2).twin = (hes0[e]'h1).twin ∧ (hesK[e]'h2).faceId = 0 ∧
      (hesK[e]'h2).curveId = (hes0[e]'h1).curveId ∧ (hesK[e]'h2).flags = (hes0[e]'h1).flags)
    (hPreK : VkSsiPreStarsOk hesK starsI off deg off.length)
    (hAngK : 0 < k →
      let stP := starsI.getD (off.getD v 0 + k - 1) default
      let st := starsI.getD (off.getD v 0 + k) default
      vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa)
    (hPrevK : ∀ u, u < v → ∀ j, j < deg.getD u 0 →
      let pU := off.getD u 0
      let st := starsI.getD (pU + j) default
      let nxtIdx := if j + 1 < deg.getD u 0 then pU + j + 1 else pU
      let nxtHe := (starsI.getD nxtIdx default).heId
      let twNxt := (hesK.getD nxtHe default).twin
      (0 < j →
        let stP := starsI.getD (pU + j - 1) default
        vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa) ∧
      twNxt < hesK.length ∧ twNxt ≠ st.heId ∧
      (hesK.getD st.heId default).prev = twNxt ∧ (hesK.getD twNxt default).next = st.heId)
    (hCurK : ∀ j, j < k →
      let pos := off.getD v 0
      let st := starsI.getD (pos + j) default
      let nxtIdx := if j + 1 < deg.getD v 0 then pos + j + 1 else pos
      let nxtHe := (starsI.getD nxtIdx default).heId
      let twNxt := (hesK.getD nxtHe default).twin
      (0 < j →
        let stP := starsI.getD (pos + j - 1) default
        vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa) ∧
      twNxt < hesK.length ∧ twNxt ≠ st.heId ∧
      (hesK.getD st.heId default).prev = twNxt ∧ (hesK.getD twNxt default).next = st.heId)
    {heId nxtHe twNxt : Nat}
    (hHeIdEq : heId = (starsI.getD (off.getD v 0 + k) default).heId)
    (hNxtHeEq : nxtHe = (starsI.getD (if k + 1 < deg.getD v 0 then off.getD v 0 + k + 1
      else off.getD v 0) default).heId)
    (hHeIdLt : heId < hesK.length) (hNxtHeLt : nxtHe < hesK.length)
    (hTwNxtEq : twNxt = (hesK[nxtHe]'hNxtHeLt).twin) (hTwNxtLt : twNxt < hesK.length)
    (hTwNeHe : twNxt ≠ heId) :
    let hesK' := (hesK.set heId { hesK[heId]'hHeIdLt with prev := twNxt }).set
      twNxt { hesK[twNxt]'hTwNxtLt with next := heId }
    hesK'.length = hes0.length ∧
    (∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hesK'.length),
      (hesK'[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hesK'[e]'h2).vTo = (hes0[e]'h1).vTo ∧
      (hesK'[e]'h2).twin = (hes0[e]'h1).twin ∧ (hesK'[e]'h2).faceId = 0 ∧
      (hesK'[e]'h2).curveId = (hes0[e]'h1).curveId ∧ (hesK'[e]'h2).flags = (hes0[e]'h1).flags) ∧
    VkSsiPreStarsOk hesK' starsI off deg off.length ∧
    (∀ u, u < v → ∀ j, j < deg.getD u 0 →
      let pU := off.getD u 0
      let st := starsI.getD (pU + j) default
      let nxtIdx := if j + 1 < deg.getD u 0 then pU + j + 1 else pU
      let nxtHe := (starsI.getD nxtIdx default).heId
      let twNxt := (hesK'.getD nxtHe default).twin
      (0 < j →
        let stP := starsI.getD (pU + j - 1) default
        vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa) ∧
      twNxt < hesK'.length ∧ twNxt ≠ st.heId ∧
      (hesK'.getD st.heId default).prev = twNxt ∧ (hesK'.getD twNxt default).next = st.heId) ∧
    (∀ j, j < k + 1 →
      let pos := off.getD v 0
      let st := starsI.getD (pos + j) default
      let nxtIdx := if j + 1 < deg.getD v 0 then pos + j + 1 else pos
      let nxtHe := (starsI.getD nxtIdx default).heId
      let twNxt := (hesK'.getD nxtHe default).twin
      (0 < j →
        let stP := starsI.getD (pos + j - 1) default
        vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa) ∧
      twNxt < hesK'.length ∧ twNxt ≠ st.heId ∧
      (hesK'.getD st.heId default).prev = twNxt ∧ (hesK'.getD twNxt default).next = st.heId) := by
  dsimp only
  let pos := off.getD v 0; let degV := deg.getD v 0
  let nxtIdx := if k + 1 < degV then pos + k + 1 else pos
  let hHeNew := { hesK[heId]'hHeIdLt with prev := twNxt }
  let hTwNew := { hesK[twNxt]'hTwNxtLt with next := heId }
  let hesK' := (hesK.set heId hHeNew).set twNxt hTwNew
  have hStLen : starsI.length = hesK.length := hPreK.2.2.2.2.2.1
  have hvSl := hPreK.2.2.2.2.2.2.2.2.1 v hv
  obtain ⟨hePosI, _, hPosI2⟩ := hPreK.2.2.2.2.2.2.2.2.2
  have hPresK' : ∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hesK'.length),
      (hesK'[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hesK'[e]'h2).vTo = (hes0[e]'h1).vTo ∧
      (hesK'[e]'h2).twin = (hes0[e]'h1).twin ∧ (hesK'[e]'h2).faceId = 0 ∧
      (hesK'[e]'h2).curveId = (hes0[e]'h1).curveId ∧ (hesK'[e]'h2).flags = (hes0[e]'h1).flags := by
    intro e h1 h2; have hp0 := hPresK e h1 (by omega); dsimp only [hesK']
    by_cases ht : e = twNxt
    · subst ht; rw [List.getElem_set_self]; exact hp0
    · rw [List.getElem_set_ne (Ne.symm ht)]
      by_cases hh : e = heId
      · subst hh; rw [List.getElem_set_self]; exact hp0
      · rw [List.getElem_set_ne (Ne.symm hh)]; exact hp0
  have hPreK' : VkSsiPreStarsOk hesK' starsI off deg off.length := by
    obtain ⟨hePos, hP1, hP2⟩ := hPreK.2.2.2.2.2.2.2.2.2
    refine ⟨hPreK.1, hPreK.2.1, by simp [hesK']; exact hPreK.2.2.1,
      by simp [hesK']; exact hPreK.2.2.2.1, by simp [hesK']; exact hPreK.2.2.2.2.1,
      by simp [hesK']; exact hPreK.2.2.2.2.2.1, hPreK.2.2.2.2.2.2.1,
      hPreK.2.2.2.2.2.2.2.1, fun u hu => ?_,
      ⟨hePos, fun e he => hP1 e (by simp [hesK'] at he; exact he), hP2⟩⟩
    have huSl := hPreK.2.2.2.2.2.2.2.2.1 u hu
    refine ⟨huSl.1, by simp [hesK']; exact huSl.2.1, huSl.2.2.1, huSl.2.2.2.1,
      by simp [hesK']; exact huSl.2.2.2.2.1, fun j hj => ?_⟩
    have hs := huSl.2.2.2.2.2 j hj
    refine ⟨hs.1, hs.2.1, hs.2.2.1, by simp [hesK']; exact hs.2.2.2.1, ?_,
      hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
    have hE := hs.2.2.2.1
    rw [vkSsi_dcel_list_getD_eq hesK' (by simp [hesK']; exact hE),
      (hPresK' _ (by omega) (by simp [hesK']; exact hE)).1,
      ← (hPresK _ (by omega) hE).1, ← vkSsi_dcel_list_getD_eq hesK hE]
    exact hs.2.2.2.2.1
  have hNeWire : ∀ u j, u < off.length → j < deg.getD u 0 → (u < v ∨ (u = v ∧ j < k)) →
      let pU := off.getD u 0
      let st := starsI.getD (pU + j) default
      let nI := if j + 1 < deg.getD u 0 then pU + j + 1 else pU
      let nH := (starsI.getD nI default).heId
      let tN := (hesK.getD nH default).twin
      st.heId ≠ heId ∧ tN ≠ twNxt := by
    intro u j hu hj hBef
    have huSl := hPreK.2.2.2.2.2.2.2.2.1 u hu
    have hPosNe : off.getD u 0 + j ≠ pos + k := by
      rcases hBef with hlt | ⟨rfl, hlt⟩
      · have := hDisj0 u v hlt hv; omega
      · omega
    have hNxtNe : (if j + 1 < deg.getD u 0 then off.getD u 0 + j + 1 else off.getD u 0) ≠
        nxtIdx := by
      dsimp only [nxtIdx]; rcases hBef with hlt | ⟨rfl, hlt⟩
      · have := hDisj0 u v hlt hv; have := huSl.1; have := hvSl.1; split <;> split <;> omega
      · split <;> split <;> omega
    have hHeNe : (starsI.getD (off.getD u 0 + j) default).heId ≠ heId := by
      intro heq
      have h1 := hPosI2 (off.getD u 0 + j) (by have := huSl.2.1; omega)
      have h2 := hPosI2 (pos + k) (by have := hvSl.2.1; omega)
      rw [heq, hHeIdEq] at h1; exact hPosNe (h1.symm.trans h2)
    refine ⟨hHeNe, fun htwEq => ?_⟩
    let uNxtI := if j + 1 < deg.getD u 0 then off.getD u 0 + j + 1 else off.getD u 0
    let uHe := (starsI.getD uNxtI default).heId
    have hnH_lt : uHe < hesK.length := by
      dsimp only [uHe, uNxtI]; split
      · rename_i h1; have := (huSl.2.2.2.2.2 (j + 1) h1).2.2.2.1; rwa [← Nat.add_assoc] at this
      · exact (huSl.2.2.2.2.2 0 huSl.1).2.2.2.1
    have hnI_lt : uNxtI < starsI.length := by
      dsimp only [uNxtI]; have := huSl.2.1; split <;> omega
    have hNxtLt : nxtIdx < starsI.length := by
      dsimp [nxtIdx]; have := hvSl.1; have := hvSl.2.1; split <;> omega
    have hTwinInj : uHe = nxtHe := by
      have htw1 : (hes0[uHe]'(by omega)).twin = (hes0[nxtHe]'(by omega)).twin := by
        rw [← (hPresK uHe (by omega) hnH_lt).2.2.1, ← (hPresK nxtHe (by omega) hNxtHeLt).2.2.1,
          ← vkSsi_dcel_list_getD_eq hesK hnH_lt, ← hTwNxtEq]; exact htwEq
      obtain ⟨ht1, h1'⟩ := (hUnw.2.2.2.2.2 uHe (by omega)).2.2.2.2.2.2
      obtain ⟨ht2, h2'⟩ := (hUnw.2.2.2.2.2 nxtHe (by omega)).2.2.2.2.2.2
      have : (hes0[(hes0[uHe]'(by omega)).twin]'ht1).twin =
          (hes0[(hes0[nxtHe]'(by omega)).twin]'ht2).twin := by simp only [htw1]
      rw [h1'.2.1, h2'.2.1] at this; exact this
    have h1 := hPosI2 uNxtI hnI_lt; have h2 := hPosI2 nxtIdx hNxtLt
    change hePosI uHe = uNxtI at h1
    rw [hTwinInj, hNxtHeEq] at h1; exact hNxtNe (h1.symm.trans h2)
  have hTwPres : ∀ e, e < hesK.length →
      (hesK'.getD e default).twin = (hesK.getD e default).twin := by
    intro e he; rw [vkSsi_dcel_list_getD_eq hesK' (by simp [hesK']; exact he),
      vkSsi_dcel_list_getD_eq hesK he, (hPresK' e (by omega) (by simp [hesK']; exact he)).2.2.1,
      (hPresK e (by omega) he).2.2.1]
  have hPrevPres : ∀ e, e < hesK.length → e ≠ heId →
      (hesK'.getD e default).prev = (hesK.getD e default).prev := by
    intro e he hne; dsimp only [hesK']
    by_cases ht : e = twNxt
    · subst ht; rw [vkSsi_dcel_list_getD_set_self _ _ (by simp; exact hTwNxtLt)]
      dsimp only [hTwNew]; rw [vkSsi_dcel_list_getD_eq hesK hTwNxtLt]
    · rw [vkSsi_dcel_list_getD_set_ne _ _ (by simp; exact he) ht,
        vkSsi_dcel_list_getD_set_ne _ _ he hne]
  have hNextPres : ∀ e, e < hesK.length → e ≠ twNxt →
      (hesK'.getD e default).next = (hesK.getD e default).next := by
    intro e he hne; dsimp only [hesK']
    rw [vkSsi_dcel_list_getD_set_ne _ _ (by simp; exact he) hne]
    by_cases hh : e = heId
    · subst hh; rw [vkSsi_dcel_list_getD_set_self _ _ hHeIdLt]
      dsimp only [hHeNew]; rw [vkSsi_dcel_list_getD_eq hesK hHeIdLt]
    · rw [vkSsi_dcel_list_getD_set_ne _ _ he hh]
  refine ⟨by simp [hhesKL], hPresK', hPreK', fun u hu j hj => ?_, fun j hj => ?_⟩
  · have hp := hPrevK u hu j hj; have hNw := hNeWire u j (by omega) hj (Or.inl hu)
    have huSl := hPreK.2.2.2.2.2.2.2.2.1 u (by omega)
    have hnH_lt : (starsI.getD (if j + 1 < deg.getD u 0 then off.getD u 0 + j + 1
        else off.getD u 0) default).heId < hesK.length := by
      split
      · rename_i h1; have := (huSl.2.2.2.2.2 (j + 1) h1).2.2.2.1; rwa [← Nat.add_assoc] at this
      · exact (huSl.2.2.2.2.2 0 huSl.1).2.2.2.1
    have hsH_lt := (huSl.2.2.2.2.2 j hj).2.2.2.1
    rw [hTwPres _ hnH_lt]
    exact ⟨hp.1, by simp; exact hp.2.1, hp.2.2.1,
      by rw [hPrevPres _ hsH_lt hNw.1]; exact hp.2.2.2.1,
      by rw [hNextPres _ hp.2.1 hNw.2]; exact hp.2.2.2.2⟩
  · by_cases hjk : j = k
    · subst hjk
      have hTwEq' : (hesK'.getD nxtHe default).twin = twNxt := by
        rw [hTwPres nxtHe hNxtHeLt, vkSsi_dcel_list_getD_eq hesK hNxtHeLt, hTwNxtEq]
      rw [← hHeIdEq, ← hNxtHeEq]
      change _ ∧ (hesK'.getD nxtHe default).twin < hesK'.length ∧
        (hesK'.getD nxtHe default).twin ≠ heId ∧
        (hesK'.getD heId default).prev = (hesK'.getD nxtHe default).twin ∧
        (hesK'.getD (hesK'.getD nxtHe default).twin default).next = heId
      rw [hTwEq']
      refine ⟨hAngK, by rw [List.length_set, List.length_set]; exact hTwNxtLt, hTwNeHe, ?_, ?_⟩
      · dsimp only [hesK']
        rw [vkSsi_dcel_list_getD_set_ne _ _ (by simp; exact hHeIdLt) (Ne.symm hTwNeHe),
          vkSsi_dcel_list_getD_set_self _ _ hHeIdLt]
      · dsimp only [hesK']; rw [vkSsi_dcel_list_getD_set_self _ _ (by simp; exact hTwNxtLt)]
    · have hp := hCurK j (by omega)
      have hNw := hNeWire v j hv (by omega) (Or.inr ⟨rfl, by omega⟩)
      have hnH_lt : (starsI.getD (if j + 1 < degV then pos + j + 1 else pos) default).heId <
          hesK.length := by
        split
        · rename_i h1; have := (hvSl.2.2.2.2.2 (j + 1) h1).2.2.2.1; rwa [← Nat.add_assoc] at this
        · exact (hvSl.2.2.2.2.2 0 hvSl.1).2.2.2.1
      have hsH_lt := (hvSl.2.2.2.2.2 j (by omega)).2.2.2.1
      rw [hTwPres _ hnH_lt]
      exact ⟨hp.1, by simp; exact hp.2.1, hp.2.2.1,
        by rw [hPrevPres _ hsH_lt hNw.1]; exact hp.2.2.2.1,
        by rw [hNextPres _ hp.2.1 hNw.2]; exact hp.2.2.2.2⟩

private def VkSsiSortHePres (hes0 hes : List Dcel2DHeModel) : Prop :=
  ∀ (e : Nat) (h1 : e < hes0.length) (h2 : e < hes.length),
    (hes[e]'h2).vFrom = (hes0[e]'h1).vFrom ∧ (hes[e]'h2).vTo = (hes0[e]'h1).vTo ∧
    (hes[e]'h2).twin = (hes0[e]'h1).twin ∧ (hes[e]'h2).faceId = 0 ∧
    (hes[e]'h2).curveId = (hes0[e]'h1).curveId ∧ (hes[e]'h2).flags = (hes0[e]'h1).flags

private def VkSsiSortWiredSlice (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (off deg : List Nat) (u kLim : Nat) : Prop :=
  ∀ j, j < kLim →
    let pU := off.getD u 0
    let st := stars.getD (pU + j) default
    let nxtIdx := if j + 1 < deg.getD u 0 then pU + j + 1 else pU
    let nxtHe := (stars.getD nxtIdx default).heId
    let twNxt := (hes.getD nxtHe default).twin
    (0 < j →
      let stP := stars.getD (pU + j - 1) default
      vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa) ∧
    twNxt < hes.length ∧ twNxt ≠ st.heId ∧
    (hes.getD st.heId default).prev = twNxt ∧ (hes.getD twNxt default).next = st.heId

private theorem vkSsi_sort_k_init_prev {hesV : List Dcel2DHeModel}
    {starsI starsV : List Dcel2DStarEntryModel} {off deg : List Nat} {v : Nat}
    (hv : v < off.length)
    (hPre0 : VkSsiPreStarsOk hesV starsV off deg off.length)
    (hDisj0 : ∀ u w, u < w → w < off.length → off.getD u 0 + deg.getD u 0 ≤ off.getD w 0)
    (hOutI : ∀ idx, idx < hesV.length →
      (idx < off.getD v 0 ∨ off.getD v 0 + deg.getD v 0 ≤ idx) →
      starsI.getD idx default = starsV.getD idx default)
    (hDoneV : ∀ u, u < v → VkSsiSortWiredSlice hesV starsV off deg u (deg.getD u 0)) :
    ∀ u, u < v → VkSsiSortWiredSlice hesV starsI off deg u (deg.getD u 0) := by
  have hSame : ∀ u, u < v → ∀ k, k < deg.getD u 0 →
      starsI.getD (off.getD u 0 + k) default = starsV.getD (off.getD u 0 + k) default := by
    intro u hu k hk
    have hdisj := hDisj0 u v hu hv
    have huSl := hPre0.2.2.2.2.2.2.2.2.1 u (by omega)
    exact hOutI _ (by omega) (Or.inl (by omega))
  intro u hu j hj
  have hd := hDoneV u hu j hj
  have huSl := hPre0.2.2.2.2.2.2.2.2.1 u (by omega)
  have h1 := hSame u hu j hj
  have h2 : starsI.getD (if j + 1 < deg.getD u 0 then off.getD u 0 + j + 1 else off.getD u 0)
      default =
      starsV.getD (if j + 1 < deg.getD u 0 then off.getD u 0 + j + 1 else off.getD u 0)
      default := by
    by_cases hlt : j + 1 < deg.getD u 0
    · simp only [hlt, ↓reduceIte]; rw [Nat.add_assoc]; exact hSame u hu (j + 1) hlt
    · simp only [hlt, ↓reduceIte]; simpa using hSame u hu 0 huSl.1
  dsimp only; rw [h1, h2]
  refine ⟨fun hjPos => ?_, hd.2⟩
  have h3 : starsI.getD (off.getD u 0 + j - 1) default =
      starsV.getD (off.getD u 0 + j - 1) default := by
    rw [show off.getD u 0 + j - 1 = off.getD u 0 + (j - 1) by omega]
    exact hSame u hu (j - 1) (by omega)
  rw [h3]; exact hd.1 hjPos

private theorem dcs_wp_cmp_guard {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : Arg Val i64} {k : Expr Val Cont [i64]} (hFail : Q (3#64, ()) m)
    (hk : (op.evalBits a.val b.val, ()).fst = false → wp Γ Q X k m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool rfl,
                          args := (a, b, ()) }
      fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ())) k) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail
  · exact hk

private theorem vkSsi_wp_load_star_1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {idx heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hIdx : iBv.toNat = idx) (hi : idx < stars.length)
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stars[idx]'hi).heId)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_load_star_fld base (fld := 1) rfl (by decide) (by rw [hIdx]; exact hi) hm
  simpa only [vkSsiDcelStarWords, List.getElem_cons_succ, List.getElem_cons_zero, hIdx] using hk

private theorem vkSsi_wp_load_star_4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {idx heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hIdx : iBv.toNat = idx) (hi : idx < stars.length)
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (stars[idx]'hi).tx)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 32, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_load_star_fld base (fld := 4) rfl (by decide) (by rw [hIdx]; exact hi) hm
  simpa only [vkSsiDcelStarWords, List.getElem_cons_succ, List.getElem_cons_zero, hIdx] using hk

private theorem vkSsi_wp_load_star_5 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {idx heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hIdx : iBv.toNat = idx) (hi : idx < stars.length)
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (stars[idx]'hi).ty)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 40, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_load_star_fld base (fld := 5) rfl (by decide) (by rw [hIdx]; exact hi) hm
  simpa only [vkSsiDcelStarWords, List.getElem_cons_succ, List.getElem_cons_zero, hIdx] using hk

private theorem vkSsi_wp_load_star_6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) {iBv : BitVec 64} {idx heCap : Nat}
    {stars : List Dcel2DStarEntryModel} {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hIdx : iBv.toNat = idx) (hi : idx < stars.length)
    (hm : (VkSsiDcelStarArrayAt base stars heCap ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (stars[idx]'hi).kappa)) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var iBv, Arg.imm 64, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 48, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) k) m := by
  apply vkSsi_wp_load_star_fld base (fld := 6) rfl (by decide) (by rw [hIdx]; exact hi) hm
  simpa only [vkSsiDcelStarWords, List.getElem_cons_succ, List.getElem_cons_zero, hIdx] using hk

private def VkSsiSortPack (hesPtr starsPtr offPtr degPtr : BitVec 64)
    (heCap vCap : Nat) (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (off deg : List Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ VkSsiDcelStarArrayAt starsPtr stars heCap ⋆
  VkSsiU64CapArrayAt offPtr off vCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆ R

private abbrev vkSsiSortWirePairExpr (hesPtr nheBv heBv nxtBv : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
              args := (Arg.var heBv, Arg.var nheBv, ()) } fun b1 =>
  Expr.jnz (Arg.var b1.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ()))
   (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                args := (Arg.var nxtBv, Arg.var nheBv, ()) } fun b2 =>
    Expr.jnz (Arg.var b2.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ()))
     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var nxtBv, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hesPtr, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm 8, ()) } fun p3 =>
      Expr.load i32 (Arg.var p3.fst) fun tw32 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var tw32, ()) } fun tw =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                  args := (Arg.var tw.fst, Arg.var nheBv, ()) } fun b3 =>
      Expr.jnz (Arg.var b3.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var tw.fst, Arg.var heBv, ()) } fun b4 =>
        Expr.jnz (Arg.var b4.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var heBv, Arg.imm 32, ()) } fun q1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hesPtr, Arg.var q1.fst, ()) } fun q2 =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                      args := (Arg.var tw.fst, ()) } fun t1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var q2.fst, Arg.imm 16, ()) } fun o1 =>
          Expr.store (Arg.var t1.fst) (Arg.var o1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var tw.fst, Arg.imm 32, ()) } fun r1 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hesPtr, Arg.var r1.fst, ()) } fun r2 =>
            Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                        args := (Arg.var heBv, ()) } fun t2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var r2.fst, Arg.imm 12, ()) } fun o2 =>
            Expr.store (Arg.var t2.fst) (Arg.var o2.fst) k)))))

private theorem vkSsi_wp_sort_wire_pair {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hesPtr : BitVec 64) {heId nxtHe twNxt heCap : Nat} {nheBv : BitVec 64}
    {hesK : List Dcel2DHeModel} {F : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hFail : Q (3#64, ()) m)
    (hHeIdLt : heId < hesK.length) (hNxtHeLt : nxtHe < hesK.length)
    (hTwEq : (hesK[nxtHe]'hNxtHeLt).twin = twNxt) (hTwLt : twNxt < hesK.length)
    (hHeMax : hesK.length ≤ 2 * vkSsiMaxArcs)
    (hm : (VkSsiDcelHeArrayAt hesPtr hesK heCap ⋆ F) m)
    (hk : twNxt ≠ heId → ∀ m',
      (VkSsiDcelHeArrayAt hesPtr ((hesK.set heId { hesK[heId]'hHeIdLt with prev := twNxt }).set
        twNxt { hesK[twNxt]'hTwLt with next := heId }) heCap ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (vkSsiSortWirePairExpr hesPtr nheBv (BitVec.ofNat 64 heId)
      (BitVec.ofNat 64 nxtHe) k) m := by
  obtain ⟨_, _, _, _, ⟨hLenCap, hCap, _, _⟩, _⟩ := sep_iff.mp hm
  have hHeIdTo : (BitVec.ofNat 64 heId).toNat = heId :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hNxtHeTo : (BitVec.ofNat 64 nxtHe).toNat = nxtHe :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hTwTo : (BitVec.ofNat 64 twNxt).toNat = twNxt :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hTw32 : twNxt < 2 ^ 32 := by unfold vkSsiMaxArcs at *; omega
  have hHe32 : heId < 2 ^ 32 := by unfold vkSsiMaxArcs at *; omega
  have hTwZext : BitVec.setWidth 64 (BitVec.ofNat 32 twNxt) = BitVec.ofNat 64 twNxt :=
    vkSsi_dcel_zext_ofNat32 hTw32
  have hTrTw := vkSsi_dcel_trunc_ofNat64_small hTw32
  have hTrHe := vkSsi_dcel_trunc_ofNat64_small hHe32
  apply dcs_wp_cmp_guard hFail; intro _; apply dcs_wp_cmp_guard hFail; intro _
  apply vkSsi_wp_load_he_fld hesPtr (fld := 2) rfl (by decide) (by rw [hNxtHeTo]; exact hNxtHeLt) hm
  apply vkSsi_wp_zext32
  have hTwNxtEq : (hesK[(BitVec.ofNat 64 nxtHe).toNat]'
      (by rw [hNxtHeTo]; exact hNxtHeLt)).twin = twNxt := by simp only [hNxtHeTo, hTwEq]
  simp only [Arg.val, vkSsiDcelHeU32s, List.getElem_cons_succ, List.getElem_cons_zero,
    hTwNxtEq, hTwZext]
  apply dcs_wp_cmp_guard hFail; intro _; apply dcs_wp_cmp_guard hFail; intro hTwNe
  have hTwNeHe : twNxt ≠ heId := fun heq => by
    have h := dcs_eq_f hTwNe; dsimp only [Arg.val] at h; exact h (by rw [heq])
  have hOldHe := (vkSsiDcelHeArray_load_fld (fld := 0) hHeIdLt (by decide) hm).1
  have hOldTw := (vkSsiDcelHeArray_load_fld (fld := 0) hTwLt (by decide) hm).1
  let hHeNew := { hesK[heId]'hHeIdLt with prev := twNxt }
  let hTwNew := { hesK[twNxt]'hTwLt with next := heId }
  apply vkSsi_wp_addr_rec32_0 (by rw [hHeIdTo]; omega) hCap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_he_fld hesPtr (fld := 4) hHeNew rfl (by decide)
    (by rw [hHeIdTo]; exact hHeIdLt)
    ⟨hOldHe.1, hOldHe.2.1, hOldHe.2.2.1, hOldHe.2.2.2.1, hTw32,
     hOldHe.2.2.2.2.2.1, hOldHe.2.2.2.2.2.2⟩
    (by simp [Arg.val, vkSsiDcelHeU32s, hHeNew, hHeIdTo, hTrTw]) hm
  intro m1 hm1
  have hTwIdx1 : (BitVec.ofNat 64 twNxt).toNat <
      (hesK.set (BitVec.ofNat 64 heId).toNat hHeNew).length := by
    rw [List.length_set, hTwTo]; exact hTwLt
  have hGetTw1 : (hesK.set (BitVec.ofNat 64 heId).toNat hHeNew)[
      (BitVec.ofNat 64 twNxt).toNat]'hTwIdx1 = hesK[twNxt]'hTwLt := by
    simp only [hTwTo, hHeIdTo, List.getElem_set_ne (Ne.symm hTwNeHe)]
  apply vkSsi_wp_addr_rec32_0 (by rw [hTwTo]; omega) hCap; apply vkSsi_wp_trunc64
  apply vkSsi_wp_store_he_fld hesPtr (fld := 3) hTwNew rfl (by decide) hTwIdx1
    ⟨hOldTw.1, hOldTw.2.1, hOldTw.2.2.1, hHe32,
     hOldTw.2.2.2.2.1, hOldTw.2.2.2.2.2.1, hOldTw.2.2.2.2.2.2⟩
    (by rw [hGetTw1]; simp [Arg.val, vkSsiDcelHeU32s, hTwNew, hTrHe]) hm1
  intro m2 hm2; rw [hHeIdTo, hTwTo] at hm2; exact hk hTwNeHe m2 hm2

private abbrev vkSsiSortCheckAngleExpr (starsPtr kBv idxBv : BitVec 64) (Jchk : Cont []) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
              args := (Arg.var kBv, Arg.imm 0, ()) } fun bk =>
  Expr.jnz (Arg.var bk.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                 args := (Arg.var idxBv, Arg.imm 1, ()) } fun im1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var im1.fst, Arg.imm 64, ()) } fun p1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var starsPtr, Arg.var p1.fst, ()) } fun b1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var b1.fst, Arg.imm 32, ()) } fun f1 =>
     Expr.load i64 (Arg.var f1.fst) fun tx1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                 args := (Arg.var idxBv, Arg.imm 1, ()) } fun im2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var im2.fst, Arg.imm 64, ()) } fun p2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var starsPtr, Arg.var p2.fst, ()) } fun b2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var b2.fst, Arg.imm 40, ()) } fun f2 =>
     Expr.load i64 (Arg.var f2.fst) fun ty1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                 args := (Arg.var idxBv, Arg.imm 1, ()) } fun im3 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var im3.fst, Arg.imm 64, ()) } fun p3 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var starsPtr, Arg.var p3.fst, ()) } fun b3 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var b3.fst, Arg.imm 48, ()) } fun f3 =>
     Expr.load i64 (Arg.var f3.fst) fun kp1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var idxBv, Arg.imm 64, ()) } fun q1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var starsPtr, Arg.var q1.fst, ()) } fun c1 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var c1.fst, Arg.imm 32, ()) } fun g1 =>
     Expr.load i64 (Arg.var g1.fst) fun tx2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var idxBv, Arg.imm 64, ()) } fun q2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var starsPtr, Arg.var q2.fst, ()) } fun c2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var c2.fst, Arg.imm 40, ()) } fun g2 =>
     Expr.load i64 (Arg.var g2.fst) fun ty2 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var idxBv, Arg.imm 64, ()) } fun q3 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var starsPtr, Arg.var q3.fst, ()) } fun c3 =>
     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var c3.fst, Arg.imm 48, ()) } fun g3 =>
     Expr.load i64 (Arg.var g3.fst) fun kp2 =>
     Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_angle_lt"
       (Arg.var tx1, Arg.var ty1, Arg.var kp1, Arg.var tx2, Arg.var ty2, Arg.var kp2, ())
       fun ret =>
     Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                 args := (Arg.var ret.fst, Arg.imm 1, ()) } fun bne =>
     Expr.jnz (Arg.var bne.fst) (Expr.ret (rs := [i64]) (Arg.imm 3, ())) (Expr.jump Jchk ()))
    (Expr.jump Jchk ())

private theorem vkSsi_wp_sort_check_angle {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec)
    (starsPtr : BitVec 64) {kBv idxBv : BitVec 64} {heCap pos degV : Nat}
    {starsI : List Dcel2DStarEntryModel} {F : Mem 64 → Prop} {Jchk : Cont []}
    (hFail : Q (3#64, ()) m) (hIdx : idxBv.toNat = pos + kBv.toNat)
    (hIdxLt : idxBv.toNat < starsI.length) (hPosMax : pos + degV ≤ 2 * vkSsiMaxArcs)
    (hDegK : kBv.toNat < degV)
    (hTanK : dcel2dTangentBounded (starsI.getD (pos + kBv.toNat) default).tx
      (starsI.getD (pos + kBv.toNat) default).ty (starsI.getD (pos + kBv.toNat) default).kappa)
    (hTanP : 0 < kBv.toNat →
      dcel2dTangentBounded (starsI.getD (pos + kBv.toNat - 1) default).tx
        (starsI.getD (pos + kBv.toNat - 1) default).ty
        (starsI.getD (pos + kBv.toNat - 1) default).kappa)
    (hm : (VkSsiDcelStarArrayAt starsPtr starsI heCap ⋆ F) m)
    (hJchk : (0 < kBv.toNat →
      let stP := starsI.getD (pos + kBv.toNat - 1) default
      let st := starsI.getD (pos + kBv.toNat) default
      vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa) →
      wp Γ Q X (Expr.jump Jchk ()) m) :
    wp Γ Q X (vkSsiSortCheckAngleExpr starsPtr kBv idxBv Jchk) m := by
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hkGt
    have hkPos : 1 ≤ kBv.toNat := by
      have h := dcs_ugt_t hkGt; dsimp only [Arg.val] at h
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
    have hIdxM : (idxBv - (1 : BitVec 64)).toNat = pos + kBv.toNat - 1 := by
      rw [BitVec.toNat_sub, hIdx, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold vkSsiMaxArcs at *; omega
    have hIdxMLt : (idxBv - (1 : BitVec 64)).toNat < starsI.length := by omega
    apply vkSsi_wp_sub64
    apply vkSsi_wp_load_star_fld starsPtr (fld := 4) rfl (by decide) hIdxMLt hm
    apply vkSsi_wp_sub64
    apply vkSsi_wp_load_star_fld starsPtr (fld := 5) rfl (by decide) hIdxMLt hm
    apply vkSsi_wp_sub64
    apply vkSsi_wp_load_star_fld starsPtr (fld := 6) rfl (by decide) hIdxMLt hm
    apply vkSsi_wp_load_star_fld starsPtr (fld := 4) rfl (by decide) hIdxLt hm
    apply vkSsi_wp_load_star_fld starsPtr (fld := 5) rfl (by decide) hIdxLt hm
    apply vkSsi_wp_load_star_fld starsPtr (fld := 6) rfl (by decide) hIdxLt hm
    have hEqM : starsI[(idxBv - (1 : BitVec 64)).toNat]'hIdxMLt =
        starsI.getD (pos + kBv.toNat - 1) default := by
      rw [vkSsi_dcel_list_getD_eq starsI (by omega)]; simp only [hIdxM]
    have hEqC : starsI[idxBv.toNat]'hIdxLt = starsI.getD (pos + kBv.toNat) default := by
      rw [vkSsi_dcel_list_getD_eq starsI (by omega)]; simp only [hIdx]
    simp only [vkSsiDcelStarWords, List.getElem_cons_succ, List.getElem_cons_zero, hEqM, hEqC]
    apply vkSsi_wp_call_angle_lt_exact hAng (hTanP hkPos) hTanK
    intro _ _ hAngIff; apply dcs_wp_cmp_guard hFail; intro hAngOk
    exact hJchk fun _ =>
      hAngIff.mp (by have h := dcs_ne_f hAngOk; dsimp only [Arg.val] at h; exact h)
  · intro hk0
    have hkZ : kBv.toNat = 0 := by
      have h := dcs_ugt_f hk0; dsimp only [Arg.val] at h
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
    exact hJchk fun h => by omega

private theorem vkSsi_wp_sort_j_loop {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec)
    (starsPtr : BitVec 64) {posBv iBv : BitVec 64} {v heCap : Nat}
    {hesV : List Dcel2DHeModel} {stars0 starsV starsI : List Dcel2DStarEntryModel}
    {off deg : List Nat} {cur : Dcel2DStarEntryModel} {F : Mem 64 → Prop}
    {kAfter : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hv : v < off.length) (hi : iBv.toNat < deg.getD v 0)
    (hPosTo : posBv.toNat = off.getD v 0)
    (hHeMax : hesV.length ≤ 2 * vkSsiMaxArcs)
    (hCurEq : cur = starsI.getD (off.getD v 0 + iBv.toNat) default)
    (hPreI : VkSsiPreStarsOk hesV starsI off deg off.length)
    (hStPresI : ∀ (idx : Nat) (hidx : idx < starsI.length),
      ∃ (j : Nat) (hj : j < stars0.length), starsI[idx]'hidx = stars0[j]'hj)
    (hOutI : ∀ idx, idx < hesV.length →
      (idx < off.getD v 0 ∨ off.getD v 0 + deg.getD v 0 ≤ idx) →
      starsI.getD idx default = starsV.getD idx default)
    (hm : (VkSsiDcelStarArrayAt starsPtr starsI heCap ⋆ F) m)
    (hk : ∀ (jBv mvBv : BitVec 64) (starsJ : List Dcel2DStarEntryModel) (ml : Mem 64),
      jBv.toNat ≤ iBv.toNat → starsJ.length = hesV.length →
      (starsJ.getD (off.getD v 0 + jBv.toNat) default).vertId = v →
      (starsJ.getD (off.getD v 0 + jBv.toNat) default).starFirst = off.getD v 0 →
      (starsJ.getD (off.getD v 0 + jBv.toNat) default).starDeg = deg.getD v 0 →
      (starsJ.getD (off.getD v 0 + jBv.toNat) default).pad = 0 →
      VkSsiPreStarsOk hesV (starsJ.set (off.getD v 0 + jBv.toNat) cur) off deg off.length →
      (∀ (idx : Nat) (hidx : idx < starsJ.length),
        ∃ (j : Nat) (hj : j < stars0.length), starsJ[idx]'hidx = stars0[j]'hj) →
      (∀ idx, idx < hesV.length →
        (idx < off.getD v 0 ∨ off.getD v 0 + deg.getD v 0 ≤ idx) →
        starsJ.getD idx default = starsV.getD idx default) →
      (VkSsiDcelStarArrayAt starsPtr starsJ heCap ⋆ F) ml →
      wp Γ Q X (kAfter (jBv, mvBv, ())) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Jj => Blocks.cons (fun lp =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kAfter lp) Blocks.nil)
            fun Jexit =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var lp.fst, Arg.imm 0, ()) } fun b1 =>
            Expr.jnz (Arg.var b1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var lp.snd.fst, Arg.imm 1, ()) } fun b2 =>
               Expr.jnz (Arg.var b2.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var posBv, Arg.var lp.fst, ()) } fun pj =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                              args := (Arg.var pj.fst, Arg.imm 1, ()) } fun p =>
                  Expr.group (sig := [[i64, i64]])
                    (fun _ => Blocks.cons (fun nx =>
                      Expr.jump Jj.1 (Arg.var nx.fst, Arg.var nx.snd.fst, ())) Blocks.nil)
                    fun Jstep =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.fst, Arg.imm 64, ()) } fun q4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var starsPtr, Arg.var q4.fst, ()) } fun b4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var b4.fst, Arg.imm 32, ()) } fun f4 =>
                      Expr.load i64 (Arg.var f4.fst) fun tx =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.fst, Arg.imm 64, ()) } fun q5 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var starsPtr, Arg.var q5.fst, ()) } fun b5 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var b5.fst, Arg.imm 40, ()) } fun f5 =>
                      Expr.load i64 (Arg.var f5.fst) fun ty =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.fst, Arg.imm 64, ()) } fun q6 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var starsPtr, Arg.var q6.fst, ()) } fun b6 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var b6.fst, Arg.imm 48, ()) } fun f6 =>
                      Expr.load i64 (Arg.var f6.fst) fun kp =>
                      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                        "brep_vkssi_angle_lt"
                        (Arg.var (BitVec.ofInt 64 cur.tx), Arg.var (BitVec.ofInt 64 cur.ty),
                         Arg.var (BitVec.ofInt 64 cur.kappa), Arg.var tx, Arg.var ty,
                         Arg.var kp, ()) fun ret =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                  args := (Arg.var ret.fst, Arg.imm 1, ()) } fun b3 =>
                      Expr.jnz (Arg.var b3.fst)
                        (vkSsiStarCopy4Expr starsPtr p.fst
                           (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                        args := (Arg.var lp.fst, Arg.imm 1, ()) } fun jm =>
                            Expr.jump Jstep.1 (Arg.var jm.fst, Arg.var lp.snd.fst, ())))
                        (Expr.jump Jstep.1 (Arg.var lp.fst, Arg.imm 0, ())))
                 (Expr.jump Jexit.1 ()))
              (Expr.jump Jexit.1 ())) Blocks.nil)
        (fun Jj => Expr.jump Jj.1 (Arg.var iBv, Arg.imm 1, ()))) m := by
  let pos := off.getD v 0; let degV := deg.getD v 0
  have hvSl := hPreI.2.2.2.2.2.2.2.2.1 v hv
  have hPd : pos + degV ≤ hesV.length := hvSl.2.1
  have hStILen : starsI.length = hesV.length := hPreI.2.2.2.2.2.1
  have hCurMeta := hvSl.2.2.2.2.2 iBv.toNat hi
  floop_inv
    (inv := fun (jBv, mvBv, ()) ml =>
      jBv.toNat ≤ iBv.toNat ∧
      ∃ starsJ : List Dcel2DStarEntryModel, starsJ.length = hesV.length ∧
        (starsJ.getD (pos + jBv.toNat) default).vertId = v ∧
        (starsJ.getD (pos + jBv.toNat) default).starFirst = pos ∧
        (starsJ.getD (pos + jBv.toNat) default).starDeg = degV ∧
        (starsJ.getD (pos + jBv.toNat) default).pad = 0 ∧
        VkSsiPreStarsOk hesV (starsJ.set (pos + jBv.toNat) cur) off deg off.length ∧
        (∀ (idx : Nat) (hidx : idx < starsJ.length),
          ∃ (j : Nat) (hj : j < stars0.length), starsJ[idx]'hidx = stars0[j]'hj) ∧
        (∀ idx, idx < hesV.length → (idx < pos ∨ pos + degV ≤ idx) →
          starsJ.getD idx default = starsV.getD idx default) ∧
        (VkSsiDcelStarArrayAt starsPtr starsJ heCap ⋆ F) ml)
    (μ := fun (jBv, mvBv, ()) => jBv.toNat + if mvBv = 1#64 then 1 else 0)
  · fjump
    have hSetSelf : starsI.set (pos + iBv.toNat) cur = starsI := List.ext_getElem (by simp)
      fun t ht1 ht2 => by
        by_cases h : t = pos + iBv.toNat
        · subst h; rw [List.getElem_set_self, hCurEq, vkSsi_dcel_list_getD_eq starsI (by omega)]
        · rw [List.getElem_set_ne (Ne.symm h)]
    exact ⟨Nat.le_refl _, starsI, hStILen, hCurMeta.1, hCurMeta.2.1, hCurMeta.2.2.1,
      hCurMeta.2.2.2.2.2.2, by rw [hSetSelf]; exact hPreI, hStPresI, hOutI, hm⟩
  rename_i mlJ ihJ hjLe starsJ hstJL hJv hJf hJd hJp hPreVirt hStPresJ hOutJ hInvJ
  apply wp_join_group (ts := []) (P := fun () ml =>
    ∃ starsJ' : List Dcel2DStarEntryModel, starsJ'.length = hesV.length ∧
      (starsJ'.getD (pos + jBv.toNat) default).vertId = v ∧
      (starsJ'.getD (pos + jBv.toNat) default).starFirst = pos ∧
      (starsJ'.getD (pos + jBv.toNat) default).starDeg = degV ∧
      (starsJ'.getD (pos + jBv.toNat) default).pad = 0 ∧
      VkSsiPreStarsOk hesV (starsJ'.set (pos + jBv.toNat) cur) off deg off.length ∧
      (∀ (idx : Nat) (hidx : idx < starsJ'.length),
        ∃ (j : Nat) (hj : j < stars0.length), starsJ'[idx]'hidx = stars0[j]'hj) ∧
      (∀ idx, idx < hesV.length → (idx < pos ∨ pos + degV ≤ idx) →
        starsJ'.getD idx default = starsV.getD idx default) ∧
      (VkSsiDcelStarArrayAt starsPtr starsJ' heCap ⋆ F) ml)
  · rintro _ ⟨⟩ mlJ' ⟨starsJ', hstJ'L, hJ'v, hJ'f, hJ'd, hJ'p, hPreV', hStPresJ', hOutJ', hInvJ'⟩
    apply vkSsi_wp_blk
    exact hk jBv mvBv starsJ' mlJ' hjLe hstJ'L hJ'v hJ'f hJ'd hJ'p hPreV' hStPresJ' hOutJ' hInvJ'
  · intro Jexit hJexit
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hjGt
      have hjPos : 1 ≤ jBv.toNat := by
        have h := dcs_ugt_t hjGt; dsimp only [Arg.val] at h
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hmv1
        have hmvEq : mvBv = 1#64 := by
          have h := dcs_eq_t hmv1; dsimp only [Arg.val] at h; exact h
        have hPJ : (posBv + jBv).toNat = pos + jBv.toNat := by
          rw [BitVec.toNat_add, hPosTo, Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]
        have hP : (posBv + jBv - (1 : BitVec 64)).toNat = pos + jBv.toNat - 1 := by
          rw [BitVec.toNat_sub, hPJ, show (1 : BitVec 64).toNat = 1 from rfl]
          unfold vkSsiMaxArcs at *; omega
        have hP1 : (posBv + jBv - (1 : BitVec 64) + (1 : BitVec 64)).toNat = pos + jBv.toNat := by
          rw [BitVec.toNat_add, hP, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]; omega
        have hJSub : (jBv - (1 : BitVec 64)).toNat = jBv.toNat - 1 := by
          rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega
        have hPLt : (posBv + jBv - (1 : BitVec 64)).toNat < starsJ.length := by omega
        have hVirtP :=
          (hPreVirt.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 (jBv.toNat - 1) (by omega)
        rw [show pos + (jBv.toNat - 1) = pos + jBv.toNat - 1 by omega,
          vkSsi_dcel_list_getD_set_ne _ _ (by omega) (by omega),
          vkSsi_dcel_list_getD_eq starsJ (by omega)] at hVirtP
        apply vkSsi_wp_add64; apply vkSsi_wp_sub64
        apply wp_join_group (ts := [i64, i64])
          (P := fun (j', mv', ()) ml =>
            (j'.toNat + if mv' = 1#64 then 1 else 0) <
              jBv.toNat + (if mvBv = 1#64 then 1 else 0) ∧ j'.toNat ≤ iBv.toNat ∧
            ∃ starsJ' : List Dcel2DStarEntryModel, starsJ'.length = hesV.length ∧
              (starsJ'.getD (pos + j'.toNat) default).vertId = v ∧
              (starsJ'.getD (pos + j'.toNat) default).starFirst = pos ∧
              (starsJ'.getD (pos + j'.toNat) default).starDeg = degV ∧
              (starsJ'.getD (pos + j'.toNat) default).pad = 0 ∧
              VkSsiPreStarsOk hesV (starsJ'.set (pos + j'.toNat) cur) off deg off.length ∧
              (∀ (idx : Nat) (hidx : idx < starsJ'.length),
                ∃ (j : Nat) (hj : j < stars0.length), starsJ'[idx]'hidx = stars0[j]'hj) ∧
              (∀ idx, idx < hesV.length → (idx < pos ∨ pos + degV ≤ idx) →
                starsJ'.getD idx default = starsV.getD idx default) ∧
              (VkSsiDcelStarArrayAt starsPtr starsJ' heCap ⋆ F) ml)
        · rintro _ ⟨j', mv', ⟨⟩⟩ ml' ⟨hdec, hjLe', hS'⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_jump; exact ihJ (j', mv', ()) ml' hdec ⟨hjLe', hS'⟩
        · intro Jstep hJstep
          have hPLtN : pos + jBv.toNat - 1 < starsJ.length := by omega
          apply vkSsi_wp_load_star_4 starsPtr hP hPLtN hInvJ
          apply vkSsi_wp_load_star_5 starsPtr hP hPLtN hInvJ
          apply vkSsi_wp_load_star_6 starsPtr hP hPLtN hInvJ
          apply vkSsi_wp_call_angle_lt_exact hAng
            (by rw [hCurEq]; exact hCurMeta.2.2.2.2.2.1) hVirtP.2.2.2.2.2.1
          intro _ _ _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            rw [vkSsi_dcel_list_getD_eq starsJ (by omega)] at hJv hJf hJd hJp
            have hPIdxEq : starsJ[(posBv + jBv - (1 : BitVec 64)).toNat]'hPLt =
                starsJ[pos + jBv.toNat - 1]'hPLtN := by simp only [hP]
            apply vkSsi_wp_star_copy4 starsPtr hPLt (by rw [hP1]; omega)
              (by rw [hP, hP1]; omega)
              (by simp only [hP1, hPIdxEq]
                  exact ⟨hJv.trans hVirtP.1.symm, hJf.trans hVirtP.2.1.symm,
                    hJd.trans hVirtP.2.2.1.symm, hJp.trans hVirtP.2.2.2.2.2.2.symm⟩) hInvJ
            intro m4 hm4
            have hSwap := vkSsi_sort_j_virt_swap hv hjPos (by omega) hstJL hPd hPreVirt hOutJ
            rw [hP1, hPIdxEq] at hm4
            apply vkSsi_wp_sub64; apply vkSsi_wp_jump
            refine hJstep (jBv - (1 : BitVec 64), mvBv, ()) m4
              ⟨by rw [hmvEq]; simp; omega, by omega, _, hSwap.1,
               by simp only [hJSub]; exact hSwap.2.1, by simp only [hJSub]; exact hSwap.2.2.1,
               by simp only [hJSub]; exact hSwap.2.2.2.1,
               by simp only [hJSub]; exact hSwap.2.2.2.2.1,
               by simp only [hJSub]; exact hSwap.2.2.2.2.2.1, ?_, hSwap.2.2.2.2.2.2, hm4⟩
            intro idx hidx
            by_cases hEq : idx = pos + jBv.toNat
            · subst hEq; rw [List.getElem_set_self]; exact hStPresJ _ hPLtN
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hStPresJ idx (by simp at hidx; exact hidx)
          · intro _; apply vkSsi_wp_jump
            exact hJstep (jBv, 0#64, ()) mlJ ⟨by rw [hmvEq]; simp, hjLe, starsJ, hstJL,
              hJv, hJf, hJd, hJp, hPreVirt, hStPresJ, hOutJ, hInvJ⟩
      · intro _; apply vkSsi_wp_jump
        exact hJexit () mlJ ⟨starsJ, hstJL, hJv, hJf, hJd, hJp, hPreVirt, hStPresJ, hOutJ, hInvJ⟩
    · intro _; apply vkSsi_wp_jump
      exact hJexit () mlJ ⟨starsJ, hstJL, hJv, hJf, hJd, hJp, hPreVirt, hStPresJ, hOutJ, hInvJ⟩

private theorem vkSsi_wp_sort_k_loop {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec)
    (hesPtr starsPtr : BitVec 64) {nheBv posBv degBv : BitVec 64} {v heCap : Nat}
    {hes0 hesV : List Dcel2DHeModel} {starsI : List Dcel2DStarEntryModel}
    {off deg : List Nat} {F : Mem 64 → Prop} {kAfter : Expr Val Cont [i64]}
    (hUnw : VkSsiUnwiredTwinsOk hes0 off.length)
    (hDisj0 : ∀ u w, u < w → w < off.length → off.getD u 0 + deg.getD u 0 ≤ off.getD w 0)
    (hv : v < off.length) (hPosTo : posBv.toNat = off.getD v 0)
    (hDegTo : degBv.toNat = deg.getD v 0)
    (hhesVL : hesV.length = hes0.length) (hHeMax : hes0.length ≤ 2 * vkSsiMaxArcs)
    (hPresV : VkSsiSortHePres hes0 hesV)
    (hPreI : VkSsiPreStarsOk hesV starsI off deg off.length)
    (hPrev0 : ∀ u, u < v → VkSsiSortWiredSlice hesV starsI off deg u (deg.getD u 0))
    (hFail : ∀ hes ml, (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
      VkSsiDcelStarArrayAt starsPtr starsI heCap ⋆ F) ml → Q (3#64, ()) ml)
    (hm : (VkSsiDcelHeArrayAt hesPtr hesV heCap ⋆
      VkSsiDcelStarArrayAt starsPtr starsI heCap ⋆ F) m)
    (hk : ∀ (hesK : List Dcel2DHeModel) (ml : Mem 64),
      hesK.length = hes0.length → VkSsiSortHePres hes0 hesK →
      VkSsiPreStarsOk hesK starsI off deg off.length →
      (∀ u, u < v → VkSsiSortWiredSlice hesK starsI off deg u (deg.getD u 0)) →
      VkSsiSortWiredSlice hesK starsI off deg v (deg.getD v 0) →
      (VkSsiDcelHeArrayAt hesPtr hesK heCap ⋆
        VkSsiDcelStarArrayAt starsPtr starsI heCap ⋆ F) ml →
      wp Γ Q X kAfter ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jk => Blocks.cons (fun lp =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var lp.fst, Arg.var degBv, ()) } fun bk =>
          Expr.jnz (Arg.var bk.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var posBv, Arg.var lp.fst, ()) } fun idx =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var idx.fst, Arg.imm 64, ()) } fun p1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var starsPtr, Arg.var p1.fst, ()) } fun b1 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var b1.fst, Arg.imm 8, ()) } fun f1 =>
               Expr.load i64 (Arg.var f1.fst) fun he =>
               Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun nh =>
                 vkSsiSortWirePairExpr hesPtr nheBv he nh.fst
                   (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var lp.fst, Arg.imm 1, ()) } fun k1 =>
                    Expr.jump Jk.1 (Arg.var k1.fst, ()))) Blocks.nil)
                 (fun Jn =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var lp.fst, Arg.imm 1, ()) } fun k1 =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                               args := (Arg.var k1.fst, Arg.var degBv, ()) } fun b1 =>
                   Expr.jnz (Arg.var b1.fst)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var idx.fst, Arg.imm 1, ()) } fun i1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var i1.fst, Arg.imm 64, ()) } fun q1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var starsPtr, Arg.var q1.fst, ()) } fun c1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var c1.fst, Arg.imm 8, ()) } fun g1 =>
                      Expr.load i64 (Arg.var g1.fst) fun nh => Expr.jump Jn.1 (Arg.var nh, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var posBv, Arg.imm 64, ()) } fun q1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var starsPtr, Arg.var q1.fst, ()) } fun c1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var c1.fst, Arg.imm 8, ()) } fun g1 =>
                      Expr.load i64 (Arg.var g1.fst) fun nh => Expr.jump Jn.1 (Arg.var nh, ()))))
             Blocks.nil) (fun Jchk => vkSsiSortCheckAngleExpr starsPtr lp.fst idx.fst Jchk.1))
            kAfter) Blocks.nil)
        (fun Jk => Expr.jump Jk.1 (Arg.imm 0, ()))) m := by
  let pos := off.getD v 0; let degV := deg.getD v 0
  have hvSl := hPreI.2.2.2.2.2.2.2.2.1 v hv
  have hPd : pos + degV ≤ hesV.length := hvSl.2.1
  have hStILen : starsI.length = hesV.length := hPreI.2.2.2.2.2.1
  floop_inv
    (inv := fun (kBv, ()) ml =>
      kBv.toNat ≤ degV ∧
      ∃ hes : List Dcel2DHeModel,
        hes.length = hes0.length ∧ VkSsiSortHePres hes0 hes ∧
        VkSsiPreStarsOk hes starsI off deg off.length ∧
        (∀ u, u < v → VkSsiSortWiredSlice hes starsI off deg u (deg.getD u 0)) ∧
        VkSsiSortWiredSlice hes starsI off deg v kBv.toNat ∧
        (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆
          VkSsiDcelStarArrayAt starsPtr starsI heCap ⋆ F) ml)
    (μ := fun (kBv, ()) => degV - kBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, hesV, hhesVL, hPresV, hPreI, hPrev0, fun _ h => by simp at h, hm⟩
  rename_i kBv mlK ihK hkLe hesK hhesKL hPresK hPreK hPrevK hCurK hInvK
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hkLt
    have hk' : kBv.toNat < degV := by
      have h := dcs_ult_t hkLt; dsimp only [Arg.val] at h; rwa [hDegTo] at h
    have hK1 := vkSsi_bv64_add1_toNat (x := kBv) (by unfold vkSsiMaxArcs at *; omega)
    have hIdx : (posBv + kBv).toNat = pos + kBv.toNat := by
      rw [BitVec.toNat_add, hPosTo, Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]
    have hIdxLt : (posBv + kBv).toNat < starsI.length := by omega
    have hPosLt : posBv.toNat < starsI.length := by omega
    have hStK := (hPreK.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 kBv.toNat hk'
    apply vkSsi_wp_add64
    apply wp_join_group (ts := []) (P := fun () ml =>
      ml = mlK ∧ (0 < kBv.toNat →
        let stP := starsI.getD (pos + kBv.toNat - 1) default
        let st := starsI.getD (pos + kBv.toNat) default
        vkSsiAngleLt stP.tx stP.ty stP.kappa st.tx st.ty st.kappa))
    · rintro _ ⟨⟩ mlK ⟨rfl, hAngK⟩; apply vkSsi_wp_blk
      have hIdxN : pos + kBv.toNat < starsI.length := by omega
      apply vkSsi_wp_load_star_1 starsPtr hIdx hIdxN (fperm% hInvK)
      let heId := (starsI[pos + kBv.toNat]'hIdxN).heId
      have hHeIdLt : heId < hesK.length := by
        have := hStK.2.2.2.1; rwa [vkSsi_dcel_list_getD_eq starsI hIdxN] at this
      let nxtIdx := if kBv.toNat + 1 < degV then pos + kBv.toNat + 1 else pos
      let nxtHe := (starsI.getD nxtIdx default).heId
      have hNxtHeLt : nxtHe < hesK.length := by
        dsimp only [nxtHe, nxtIdx]; split
        · rename_i h1
          have := ((hPreK.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 (kBv.toNat + 1) h1).2.2.2.1
          rwa [← Nat.add_assoc] at this
        · exact ((hPreK.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 0 hvSl.1).2.2.2.1
      apply wp_join_group (ts := [i64]) (P := fun (nhBv, ()) ml =>
        ml = mlK ∧ nhBv = BitVec.ofNat 64 nxtHe)
      · rintro _ ⟨nhBv, ⟨⟩⟩ mlK ⟨rfl, rfl⟩
        dsimp only [Blocks.get, Prod.fst]
        let twNxt := (hesK[nxtHe]'hNxtHeLt).twin
        have hTwNxtLt : twNxt < hesK.length := by
          obtain ⟨htw0, _⟩ := (hUnw.2.2.2.2.2 nxtHe (by omega)).2.2.2.2.2.2
          have hp := hPresK nxtHe (by omega) hNxtHeLt; dsimp only [twNxt]; rw [hp.2.2.1]; omega
        apply vkSsi_wp_sort_wire_pair hesPtr (hFail _ mlK hInvK) hHeIdLt hNxtHeLt rfl
          hTwNxtLt (by omega) (fperm% hInvK)
        intro hTwNeHe m2 hm2
        have hStepK := vkSsi_sort_k_wire_step_inv hUnw hDisj0 hv hk' hhesKL hPresK hPreK hAngK
          hPrevK hCurK (by rw [vkSsi_dcel_list_getD_eq starsI (by omega)]) rfl hHeIdLt hNxtHeLt
          rfl hTwNxtLt hTwNeHe
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ihK (kBv + 1#64, ()) m2 (by dsimp only; omega)
          ⟨by dsimp only; omega, _, hStepK.1, hStepK.2.1, hStepK.2.2.1, hStepK.2.2.2.1,
           by dsimp only; rw [hK1]; exact hStepK.2.2.2.2, fperm% hm2⟩
      · intro Jn hJn
        apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hK1Lt
          have hk1Lt : kBv.toNat + 1 < degV := by
            have h := dcs_ult_t hK1Lt; dsimp only [Arg.val] at h
            rw [show (1 : BitVec 64) = 1#64 from rfl, hK1, hDegTo] at h; exact h
          have hIdx1 : (posBv + kBv + (1 : BitVec 64)).toNat = pos + kBv.toNat + 1 := by
            rw [show (1 : BitVec 64) = 1#64 from rfl,
              vkSsi_bv64_add1_toNat (by rw [hIdx]; unfold vkSsiMaxArcs at *; omega), hIdx]
          apply vkSsi_wp_add64
          apply vkSsi_wp_load_star_fld starsPtr (fld := 1) rfl (by decide)
            (by dsimp only [Arg.val]; rw [hIdx1]; omega) (fperm% hInvK)
          apply vkSsi_wp_jump; refine hJn _ mlK ⟨rfl, ?_⟩
          dsimp only [Arg.val, nxtHe, nxtIdx, vkSsiDcelStarWords]
          simp only [hk1Lt, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero, hIdx1]
          rw [vkSsi_dcel_list_getD_eq starsI (by omega)]
        · intro hK1Ge
          have hk1Ge : ¬ kBv.toNat + 1 < degV := by
            have h := dcs_ult_f hK1Ge; dsimp only [Arg.val] at h
            rw [show (1 : BitVec 64) = 1#64 from rfl, hK1, hDegTo] at h; omega
          apply vkSsi_wp_load_star_fld starsPtr (fld := 1) rfl (by decide) hPosLt (fperm% hInvK)
          apply vkSsi_wp_jump; refine hJn _ mlK ⟨rfl, ?_⟩
          dsimp only [Arg.val, nxtHe, nxtIdx, vkSsiDcelStarWords]
          simp only [hk1Ge, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero, hPosTo]
          rw [vkSsi_dcel_list_getD_eq starsI (by omega)]
    · intro Jchk hJchk
      exact vkSsi_wp_sort_check_angle hAng starsPtr (hFail _ mlK hInvK) hIdx hIdxLt
        (by omega) hk' hStK.2.2.2.2.2.1 (fun hkPos => by
          dsimp only at hkPos
          have hkD : kBv.toNat < deg.getD v 0 := hk'
          have h := (hPreK.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 (kBv.toNat - 1) (by omega)
          rw [show pos + (kBv.toNat - 1) = pos + kBv.toNat - 1 by omega] at h
          exact h.2.2.2.2.2.1) (fperm% hInvK)
        (fun hAngK => by apply vkSsi_wp_jump; exact hJchk () mlK ⟨rfl, hAngK⟩)
  · intro hkGe
    have hkEq : kBv.toNat = deg.getD v 0 := by
      have h := dcs_ult_f hkGe; dsimp only [Arg.val] at h; rw [hDegTo] at h
      dsimp only [degV] at hkLe; omega
    exact hk hesK mlK hhesKL hPresK hPreK hPrevK (by rwa [← hkEq]) hInvK

/-- 21. [Tier 1] `brep_vkssi_dcel_sort_wire_stars` exact strict CCW sort & next/prev wiring WP. -/
public theorem brep_vkssi_dcel_sort_wire_stars_wp (Γ : Env)
    (hAng : Γ.Has "brep_vkssi_angle_lt" brepVkSsiAngleLtSpec) :
    ∀ xs m Q X, brepVkSsiDcelSortWireStarsSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_sort_wire_stars.body xs m Q X := by
  dsimp [brep_vkssi_dcel_sort_wire_stars]
  rintro ⟨nvBv, nheBv, hesPtr, starsPtr, offPtr, degPtr, ⟨⟩⟩ m Q X
    ⟨hes0, stars0, off, deg, heCap, vCap, R, hnvEq, hnheEq, hUnw, hPre0, hm0, hQ⟩
  have hnvLo := hPre0.1; have hnvHi := hPre0.2.1; have hnheLo := hPre0.2.2.1
  have hnheHi := hPre0.2.2.2.1; have hSt0Len : stars0.length = hes0.length := hPre0.2.2.2.2.2.1
  have hDegL : deg.length = off.length := hPre0.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, ⟨hHeLe, hHeCap, _, _⟩, _⟩ :=
    sep_iff.mp (fperm% hm0 : (VkSsiDcelHeArrayAt hesPtr hes0 heCap ⋆ _) m)
  obtain ⟨_, _, _, _, ⟨hVLe, hVCap, _⟩, _⟩ :=
    sep_iff.mp (fperm% hm0 : (VkSsiU64CapArrayAt offPtr off vCap ⋆ _) m)
  have hNvTo : nvBv.toNat = off.length := by
    rw [hnvEq]; exact vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  have hNheTo : nheBv.toNat = hes0.length := by
    rw [hnheEq]; exact vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hDisj0 := vkSsi_preStars_disjoint hPre0
  have hFail3 : ∀ hes stars ml,
      VkSsiSortPack hesPtr starsPtr offPtr degPtr heCap vCap hes stars off deg R ml →
      Q (3#64, ()) ml := fun _ _ ml hI =>
    hQ 3#64 ml (Or.inr (Or.inl rfl)) (fun hc => by cases hc)
      (fun _ => fperm% (vkSsiDcelStarArray_to_slots
        (fperm% (vkSsiDcelHeArray_to_slots (fperm% [VkSsiSortPack] hI)))))
  have hPresInit : VkSsiSortHePres hes0 hes0 :=
    fun e h1 _ => ⟨rfl, rfl, rfl, (hUnw.2.2.2.2.2 e h1).2.2.2.1, rfl, rfl⟩
  unfold Func.wp brep_vkssi_dcel_sort_wire_stars_body
  floop_inv
    (inv := fun (vBv, ()) ml =>
      vBv.toNat ≤ off.length ∧
      ∃ (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel),
        hes.length = hes0.length ∧ VkSsiSortHePres hes0 hes ∧
        VkSsiPreStarsOk hes stars off deg off.length ∧
        (∀ (idx : Nat) (hidx : idx < stars.length),
          ∃ (j : Nat) (hj : j < stars0.length), stars[idx]'hidx = stars0[j]'hj) ∧
        (∀ u, u < vBv.toNat → VkSsiSortWiredSlice hes stars off deg u (deg.getD u 0)) ∧
        VkSsiSortPack hesPtr starsPtr offPtr degPtr heCap vCap hes stars off deg R ml)
    (μ := fun (vBv, ()) => off.length - vBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, hes0, stars0, rfl, hPresInit, hPre0,
      fun idx hidx => ⟨idx, hidx, rfl⟩, fun _ hu => by simp at hu,
      fperm% [VkSsiSortPack] hm0⟩
  rename_i vBv mlV ihV hvLe hesV starsV hhesVL hPresV hPreV hStPresV hDoneV hInvV
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hvLt
    have hv : vBv.toNat < off.length := by
      have h := dcs_ult_t hvLt; dsimp only [Arg.val] at h; rwa [hNvTo] at h
    have hV1 := vkSsi_bv64_add1_toNat (x := vBv) (by unfold vkSsiMaxVerts at *; omega)
    have hvSl := hPreV.2.2.2.2.2.2.2.2.1 vBv.toNat hv
    let pos := off.getD vBv.toNat 0; let degV := deg.getD vBv.toNat 0
    have hPd : pos + degV ≤ hesV.length := hvSl.2.1
    have hPosTo : (BitVec.ofNat 64 pos).toNat = pos :=
      vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
    have hDegTo : (BitVec.ofNat 64 degV).toNat = degV :=
      vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
    have hFV := hFail3 _ _ mlV hInvV
    apply vkSsi_wp_load_u64cap_idx offPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiSortPack] hInvV)
    apply vkSsi_wp_load_u64cap_idx degPtr (by dsimp only [Arg.val]; omega)
      (fperm% [VkSsiSortPack] hInvV)
    apply dcs_wp_cmp_guard hFV; intro _; apply dcs_wp_cmp_guard hFV; intro _
    apply vkSsi_wp_sub64; apply dcs_wp_cmp_guard hFV; intro _
    floop_inv
      (inv := fun (iBv, ()) ml =>
        iBv.toNat ≤ degV ∧
        ∃ stars : List Dcel2DStarEntryModel,
          VkSsiPreStarsOk hesV stars off deg off.length ∧
          (∀ (idx : Nat) (hidx : idx < stars.length),
            ∃ (j : Nat) (hj : j < stars0.length), stars[idx]'hidx = stars0[j]'hj) ∧
          (∀ idx, idx < hesV.length → (idx < pos ∨ pos + degV ≤ idx) →
            stars.getD idx default = starsV.getD idx default) ∧
          VkSsiSortPack hesPtr starsPtr offPtr degPtr heCap vCap hesV stars off deg R ml)
      (μ := fun (iBv, ()) => degV - iBv.toNat)
    · fjump
      exact ⟨by rw [show (1 : BitVec 64).toNat = 1 from rfl]; exact hvSl.1,
        starsV, hPreV, hStPresV, fun _ _ _ => rfl, hInvV⟩
    rename_i iBv mlI ihI hiLe starsI hPreI hStPresI hOutI hInvI
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hiLt
      have hi : iBv.toNat < degV := by
        have h := dcs_ult_t hiLt; dsimp only [Arg.val] at h; rwa [hDegTo] at h
      have hI1 := vkSsi_bv64_add1_toNat (x := iBv) (by unfold vkSsiMaxArcs at *; omega)
      have hPI : (BitVec.ofNat 64 pos + iBv).toNat = pos + iBv.toNat := by
        rw [BitVec.toNat_add, hPosTo, Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]
      have hStILen : starsI.length = hesV.length := hPreI.2.2.2.2.2.1
      have hPILt : pos + iBv.toNat < starsI.length := by omega
      let cur := starsI[pos + iBv.toNat]'hPILt
      have hCurMeta := (hPreI.2.2.2.2.2.2.2.2.1 vBv.toNat hv).2.2.2.2.2 iBv.toNat hi
      rw [vkSsi_dcel_list_getD_eq starsI hPILt] at hCurMeta
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_star_1 starsPtr hPI hPILt (fperm% [VkSsiSortPack] hInvI)
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_star_4 starsPtr hPI hPILt (fperm% [VkSsiSortPack] hInvI)
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_star_5 starsPtr hPI hPILt (fperm% [VkSsiSortPack] hInvI)
      apply vkSsi_wp_add64
      apply vkSsi_wp_load_star_6 starsPtr hPI hPILt (fperm% [VkSsiSortPack] hInvI)
      apply vkSsi_wp_sort_j_loop hAng starsPtr (cur := cur) hv hi hPosTo (by omega)
        (by rw [vkSsi_dcel_list_getD_eq starsI hPILt]) hPreI hStPresI hOutI
        (fperm% [VkSsiSortPack] hInvI)
      intro jBv mvBv starsJ' mlJ' hjLe hstJ'L hJ'v hJ'f hJ'd hJ'p hPreV' hStPresJ' hOutJ' hInvJ'
      have hPJ : (BitVec.ofNat 64 pos + jBv).toNat = pos + jBv.toNat := by
        rw [BitVec.toNat_add, hPosTo, Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]
      have hPJLt : (BitVec.ofNat 64 pos + jBv).toNat < starsJ'.length := by omega
      have hCurIn := (vkSsiDcelStarArray_load_fld (fld := 0) (i := pos + iBv.toNat) (by omega)
        (by decide) (fperm% [VkSsiSortPack] hInvI)).1
      rw [vkSsi_dcel_list_getD_eq starsJ' (by omega)] at hJ'v hJ'f hJ'd hJ'p
      apply vkSsi_wp_star_store4 starsPtr (cur := cur) hPJLt hCurIn
        (by simp only [hPJ]; exact ⟨hJ'v.trans hCurMeta.1.symm, hJ'f.trans hCurMeta.2.1.symm,
          hJ'd.trans hCurMeta.2.2.1.symm, hJ'p.trans hCurMeta.2.2.2.2.2.2.symm⟩) hInvJ'
      intro m4 hm4; rw [hPJ] at hm4
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      refine ihI (iBv + 1#64, ()) m4 (by dsimp only; omega)
        ⟨by dsimp only; omega, starsJ'.set (pos + jBv.toNat) cur, hPreV', ?_,
         fun idx hidx hout => ?_, fperm% [VkSsiSortPack] hm4⟩
      · intro idx hidx
        by_cases hEq : idx = pos + jBv.toNat
        · subst hEq; rw [List.getElem_set_self]; exact hStPresI _ hPILt
        · rw [List.getElem_set_ne (Ne.symm hEq)]; exact hStPresJ' idx (by simp at hidx; exact hidx)
      · rw [vkSsi_dcel_list_getD_set_ne _ _ (by omega) (by omega)]; exact hOutJ' idx hidx hout
    · intro _
      apply vkSsi_wp_sort_k_loop (heCap := heCap)
        (F := VkSsiU64CapArrayAt offPtr off vCap ⋆ VkSsiU64CapArrayAt degPtr deg vCap ⋆ R)
        hAng hesPtr starsPtr hUnw hDisj0 hv hPosTo hDegTo hhesVL
        hnheHi hPresV hPreI (vkSsi_sort_k_init_prev hv hPreV hDisj0 hOutI hDoneV)
        (fun hes ml hm => hFail3 hes starsI ml (fperm% [VkSsiSortPack] hm))
        (fperm% [VkSsiSortPack] hInvI)
      intro hesK mlK hhesKL hPresK hPreK hPrevK hCurK hInvK
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      refine ihV (vBv + 1#64, ()) mlK (by dsimp only; omega)
        ⟨by dsimp only; omega, hesK, starsI, hhesKL, hPresK, hPreK, hStPresI, fun u hu j hj => ?_,
         fperm% [VkSsiSortPack] hInvK⟩
      dsimp only at hu; rw [hV1] at hu
      by_cases huv : u = vBv.toNat
      · subst huv; exact hCurK j (by omega)
      · exact hPrevK u (by omega) j hj
  -- Exit v loop -> build VkSsiStarWiredTwinsOk & VkSsiStarPartitionFrom!
  intro hvGe
  have hvEq : vBv.toNat = off.length := by
    have h := dcs_ult_f hvGe; dsimp only [Arg.val] at h; rw [hNvTo] at h; omega
  have hDoneAll : ∀ v, v < off.length → VkSsiSortWiredSlice hesV starsV off deg v (deg.getD v 0) :=
    fun v hv => hDoneV v (by omega)
  obtain ⟨hWired, hFl12⟩ := vkSsi_stage2_wired_twins hUnw hPreV hhesVL hPresV
    (fun v hv k hk => (hDoneAll v hv k hk).2)
  have hPart := vkSsi_stage2_starPartition hPreV
    (fun v hv k hk => ⟨(hDoneAll v hv k hk).1, (hDoneAll v hv k hk).2.2.2.1⟩)
  apply vkSsi_wp_ret1
  exact hQ 1#64 mlV (Or.inl rfl) (fun _ => ⟨hesV, starsV, hhesVL,
    by rw [hPreV.2.2.2.2.2.1, hhesVL],
    fun e he he' => let h := hPresV e he he'; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    hStPresV, hWired, hFl12, hPart, fperm% [VkSsiSortPack] hInvV⟩)
    (fun hc => absurd rfl hc)

/-! ## 3. `brep_vkssi_dcel_cycle_is_ccw` Tier-1 WP Proof (fn 22a) -/

private theorem vkSsi_wp_load_arc_parity {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m mR : Mem 64} (aPtr : BitVec 64) {eBv aoBv offE offO : BitVec 64} {vE vO : Int}
    {arcs : List VkSsiArcModel} {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha : aoBv.toNat < arcs.length) (hRoA : VkSsiArcRoArrayAt aPtr arcs mR) (hEq : (Eq mR ⋆ F) m)
    (hLdE : loadVal mR i64 (aPtr + BitVec.ofNat 64 (128 * aoBv.toNat) + offE) =
      some (BitVec.ofInt 64 vE))
    (hLdO : loadVal mR i64 (aPtr + BitVec.ofNat 64 (128 * aoBv.toNat) + offO) =
      some (BitVec.ofInt 64 vO))
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (if eBv.toNat % 2 = 0 then vE else vO), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil)
        (fun J =>
          Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                      args := (Arg.var eBv, Arg.imm 1, ()) } fun m1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var m1.fst, Arg.imm 0, ()) } fun b1 =>
          Expr.jnz (Arg.var b1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var aoBv, Arg.imm 128, ()) } fun p1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun p2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p2.fst, Arg.imm offE, ()) } fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun v => Expr.jump J.1 (Arg.var v, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var aoBv, Arg.imm 128, ()) } fun p1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var aPtr, Arg.var p1.fst, ()) } fun p2 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p2.fst, Arg.imm offO, ()) } fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun v => Expr.jump J.1 (Arg.var v, ())))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
    ml = m ∧ v = BitVec.ofInt 64 (if eBv.toNat % 2 = 0 then vE else vO))
  · rintro _ ⟨_, ⟨⟩⟩ m ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
  · intro J hJ; apply vkSsi_wp_and64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h0
      have hev : eBv.toNat % 2 = 0 := (vkSsi_dcel_and1_eq0_iff eBv).mp
        (by have h := dcs_eq_t h0; dsimp only [Arg.val] at h; exact h)
      apply vkSsi_wp_load_arc_fld (off := offE) ha hRoA hEq hLdE
      apply vkSsi_wp_jump; exact hJ _ m ⟨rfl, by simp [hev]⟩
    · intro h1
      have hodd : eBv.toNat % 2 ≠ 0 := fun h0 => by
        have h := dcs_eq_f h1; dsimp only [Arg.val] at h
        exact h ((vkSsi_dcel_and1_eq0_iff eBv).mpr h0)
      apply vkSsi_wp_load_arc_fld (off := offO) ha hRoA hEq hLdO
      apply vkSsi_wp_jump; exact hJ _ m ⟨rfl, by simp [hodd]⟩

/-- 22a. [Tier 1] `brep_vkssi_dcel_cycle_is_ccw` exact extreme-vertex CCW/CW orientation WP. -/
public theorem brep_vkssi_dcel_cycle_is_ccw_wp (Γ : Env)
    (hRAng : Γ.Has "brep_vkssi_right_angle_lt" brepVkSsiRightAngleLtSpec) :
    ∀ xs m Q X, brepVkSsiDcelCycleIsCcwSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_cycle_is_ccw.body xs m Q X := by
  dsimp [brep_vkssi_dcel_cycle_is_ccw]
  rintro ⟨hesPtr, aPtr, startBv, clenBv, vminBv, nheBv, ⟨⟩⟩ m Q X
    ⟨hes, arcs, heCap, R, hnaLo, hnaHi, hhesL, rfl, hTanB, hm0, hRoR, hQ⟩
  obtain ⟨mH, mR, hu, hdj, hH, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiDcelHeArrayAt hesPtr hes heCap ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mH, mR, hu, hdj, hH, rfl⟩
  have hRoA := hRoR mR hRm
  have hNheTo : (BitVec.ofNat 64 hes.length).toNat = hes.length :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxArcs at *; omega)
  have hJetB : ∀ e, e < hes.length →
      let j := vkSsiArcHeJet arcs e; dcel2dTangentBounded j.1 j.2.1 j.2.2 := by
    intro e he
    have ha : e / 2 < arcs.length := by omega
    dsimp only [vkSsiArcHeJet]; rw [vkSsi_dcel_list_getD_eq arcs ha]
    split
    · exact (hTanB (e / 2) ha).1
    · exact (hTanB (e / 2) ha).2
  unfold Func.wp brep_vkssi_dcel_cycle_is_ccw_body
  floop_inv
    (inv := fun (ccwBv, curBv, s2Bv, ()) ml =>
      ml = m ∧ (ccwBv = 0#64 ∨ ccwBv = 1#64) ∧ s2Bv.toNat ≤ clenBv.toNat ∧
      vkSsiCycleIsCcwAux hes arcs vminBv.toNat hes.length (clenBv.toNat - s2Bv.toNat)
        curBv.toNat ccwBv.toNat =
      vkSsiCycleIsCcwRef hes arcs startBv.toNat clenBv.toNat vminBv.toNat hes.length)
    (μ := fun (_, _, s2Bv, ()) => clenBv.toNat - s2Bv.toNat)
  · fjump; exact ⟨rfl, Or.inr rfl, Nat.zero_le _, by simp [vkSsiCycleIsCcwRef]⟩
  rename_i ihS hCcw hs2Le hAuxEq
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hs2Lt
    have hs2 : s2Bv.toNat < clenBv.toNat := by
      have h := dcs_ult_t hs2Lt; dsimp only [Arg.val] at h; exact h
    have hS1 := vkSsi_bv64_add1_toNat (x := s2Bv) (by have := clenBv.isLt; omega)
    have hStepEq : clenBv.toNat - s2Bv.toNat = (clenBv.toNat - (s2Bv.toNat + 1)) + 1 := by omega
    rw [hStepEq, vkSsiCycleIsCcwAux] at hAuxEq
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hGe
      have hcurGe : curBv.toNat ≥ hes.length := by
        have h := (by have h := dcs_uge_t hGe; dsimp only [Arg.val] at h; exact h)
        rwa [hNheTo] at h
      simp only [hcurGe, ↓reduceIte] at hAuxEq
      apply vkSsi_wp_ret1; dsimp only [Arg.val]; rw [← hAuxEq] at hQ; exact hQ
    intro hCurLt
    have hcurLt : curBv.toNat < hes.length := by
      have h := dcs_uge_f hCurLt; dsimp only [Arg.val] at h; rwa [hNheTo] at h
    have hCurNotGe : ¬ curBv.toNat ≥ hes.length := by omega
    simp only [hCurNotGe, ↓reduceIte, vkSsi_dcel_list_getD_eq hes hcurLt] at hAuxEq
    have hInCur := (vkSsiDcelHeArray_load_fld (fld := 0) hcurLt (by decide) hmEq).1
    apply wp_join_group (ts := [i64]) (P := fun (cBv, ()) ml =>
      ml = m ∧ (cBv = 0#64 ∨ cBv = 1#64) ∧
      vkSsiCycleIsCcwAux hes arcs vminBv.toNat hes.length (clenBv.toNat - (s2Bv.toNat + 1))
        (hes[curBv.toNat]'hcurLt).next cBv.toNat =
      vkSsiCycleIsCcwRef hes arcs startBv.toNat clenBv.toNat vminBv.toNat hes.length)
    · rintro _ ⟨cBv, ⟨⟩⟩ m ⟨rfl, hCcw', hNextEq⟩; apply vkSsi_wp_blk
      apply vkSsi_wp_load_he_fld hesPtr (fld := 3) rfl (by decide) hcurLt hmEq
      apply vkSsi_wp_zext32; apply vkSsi_wp_add64; apply vkSsi_wp_jump
      have hNx32 : (hes[curBv.toNat]'hcurLt).next < 2 ^ 32 := hInCur.2.2.2.1
      have h32_64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
      have hNxVal : (BitVec.setWidth 64 ((vkSsiDcelHeU32s (hes[curBv.toNat]'hcurLt))[3]'
          (by simp only [vkSsiDcelHeU32s, List.length_cons, List.length_nil]; decide))).toNat =
          (hes[curBv.toNat]'hcurLt).next := by
        simp only [vkSsiDcelHeU32s, List.getElem_cons_succ, List.getElem_cons_zero,
          vkSsi_dcel_zext_ofNat32 hNx32]
        exact vkSsi_bv64_ofNat_toNat (by omega)
      exact ihS (cBv, _, s2Bv + 1#64, ()) m (by dsimp only; omega)
        ⟨rfl, hCcw', by dsimp only; omega, by
          dsimp only [Arg.val]; rw [hS1, hNxVal]; exact hNextEq⟩
    · intro Jccw hJccw
      apply vkSsi_wp_load_he_0 hesPtr hcurLt hmEq
      apply vkSsi_wp_zext32
      dsimp only [Arg.val]; rw [vkSsi_dcel_zext_ofNat32 hInCur.1]
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hVfEq
        have hvf : (hes[curBv.toNat]'hcurLt).vFrom = vminBv.toNat := by
          have h := congrArg BitVec.toNat (by
            have h := dcs_eq_t hVfEq; dsimp only [Arg.val] at h; exact h)
          rwa [vkSsi_bv64_ofNat_toNat (by have := hInCur.1; omega)] at h
        simp only [hvf, ↓reduceIte] at hAuxEq
        apply vkSsi_wp_load_he_fld hesPtr (fld := 4) rfl (by decide) hcurLt hmEq
        apply vkSsi_wp_zext32
        simp only [Arg.val, vkSsiDcelHeU32s, List.getElem_cons_succ, List.getElem_cons_zero,
          vkSsi_dcel_zext_ofNat32 hInCur.2.2.2.2.1]
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hPrGe
          have hprGe : (hes[curBv.toNat]'hcurLt).prev ≥ hes.length := by
            have h := (by have h := dcs_uge_t hPrGe; dsimp only [Arg.val] at h; exact h)
            rwa [hNheTo, vkSsi_bv64_ofNat_toNat (by have := hInCur.2.2.2.2.1; omega)] at h
          simp only [hprGe, ↓reduceIte] at hAuxEq
          apply vkSsi_wp_ret1; dsimp only [Arg.val]; rw [← hAuxEq] at hQ; exact hQ
        intro hPrLt
        have hprLt : (hes[curBv.toNat]'hcurLt).prev < hes.length := by
          have h := dcs_uge_f hPrLt; dsimp only [Arg.val] at h
          rwa [hNheTo, vkSsi_bv64_ofNat_toNat (by have := hInCur.2.2.2.2.1; omega)] at h
        have hPrNotGe : ¬ (hes[curBv.toNat]'hcurLt).prev ≥ hes.length := by omega
        simp only [hPrNotGe, ↓reduceIte, vkSsi_dcel_list_getD_eq hes hprLt] at hAuxEq
        have hPrTo : (BitVec.ofNat 64 (hes[curBv.toNat]'hcurLt).prev).toNat =
            (hes[curBv.toNat]'hcurLt).prev :=
          vkSsi_bv64_ofNat_toNat (by have := hInCur.2.2.2.2.1; omega)
        have hInPr := (vkSsiDcelHeArray_load_fld (fld := 0) hprLt (by decide) hmEq).1
        apply vkSsi_wp_load_he_fld hesPtr (fld := 2) rfl (by decide) (by rwa [hPrTo]) hmEq
        apply vkSsi_wp_zext32
        have hTwPrEq : (hes[(BitVec.ofNat 64 (hes[curBv.toNat]'hcurLt).prev).toNat]'
            (by rwa [hPrTo])).twin = (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin := by
          simp only [hPrTo]
        simp only [Arg.val, vkSsiDcelHeU32s, List.getElem_cons_succ, List.getElem_cons_zero,
          hTwPrEq, vkSsi_dcel_zext_ofNat32 hInPr.2.2.1]
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hTwGe
          have htwGe : (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin ≥ hes.length := by
            have h := (by have h := dcs_uge_t hTwGe; dsimp only [Arg.val] at h; exact h)
            rwa [hNheTo, vkSsi_bv64_ofNat_toNat (by have := hInPr.2.2.1; omega)] at h
          simp only [htwGe, ↓reduceIte] at hAuxEq
          apply vkSsi_wp_ret1; dsimp only [Arg.val]; rw [← hAuxEq] at hQ; exact hQ
        intro hTwLt
        have htwLt : (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin < hes.length := by
          have h := dcs_uge_f hTwLt; dsimp only [Arg.val] at h
          rwa [hNheTo, vkSsi_bv64_ofNat_toNat (by have := hInPr.2.2.1; omega)] at h
        have hTwNotGe : ¬ (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin ≥ hes.length := by omega
        simp only [hTwNotGe, ↓reduceIte] at hAuxEq
        have hTwTo : (BitVec.ofNat 64 (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin).toNat =
            (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin :=
          vkSsi_bv64_ofNat_toNat (by have := hInPr.2.2.1; omega)
        let twE := (hes[(hes[curBv.toNat]'hcurLt).prev]'hprLt).twin
        have hShrO := vkSsi_dcel_shr1_toNat curBv
        have hShrI := vkSsi_dcel_shr1_toNat (BitVec.ofNat 64 twE)
        let ao := (curBv >>> ((1 : BitVec 64).toNat % 64)).toNat
        let ai := (BitVec.ofNat 64 twE >>> ((1 : BitVec 64).toNat % 64)).toNat
        have hAoLt : ao < arcs.length := by dsimp only [ao]; omega
        have hAiLt : ai < arcs.length := by dsimp only [ai]; rw [hShrI, hTwTo]; omega
        have hRoO := hRoA.2 ao hAoLt; have hRoI := hRoA.2 ai hAiLt
        have hGdO : arcs.getD (curBv.toNat / 2) default = arcs[ao]'hAoLt := by
          rw [vkSsi_dcel_list_getD_eq arcs (by omega)]; congr 1
        have hGdI : arcs.getD (twE / 2) default = arcs[ai]'hAiLt := by
          rw [vkSsi_dcel_list_getD_eq arcs (by omega)]; congr 1
          dsimp only [ai]; rw [hShrI, hTwTo]
        apply vkSsi_wp_lshr64
        apply vkSsi_wp_load_arc_parity aPtr (offE := 56#64) (offO := 80#64) hAoLt hRoA (fperm% hmEq)
          hRoO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRoO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        apply vkSsi_wp_load_arc_parity aPtr (offE := 64#64) (offO := 88#64) hAoLt hRoA (fperm% hmEq)
          hRoO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRoO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        apply vkSsi_wp_load_arc_parity aPtr (offE := 72#64) (offO := 96#64) hAoLt hRoA (fperm% hmEq)
          hRoO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRoO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        apply vkSsi_wp_lshr64
        apply vkSsi_wp_load_arc_parity aPtr (offE := 56#64) (offO := 80#64) hAiLt hRoA (fperm% hmEq)
          hRoI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRoI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        apply vkSsi_wp_load_arc_parity aPtr (offE := 64#64) (offO := 88#64) hAiLt hRoA (fperm% hmEq)
          hRoI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRoI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        apply vkSsi_wp_load_arc_parity aPtr (offE := 72#64) (offO := 96#64) hAiLt hRoA (fperm% hmEq)
          hRoI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hRoI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hEqO : (if curBv.toNat % 2 = 0 then (arcs[ao]'hAoLt).tanX
            else (arcs[ao]'hAoLt).tanHiX) = (vkSsiArcHeJet arcs curBv.toNat).1 ∧
            (if curBv.toNat % 2 = 0 then (arcs[ao]'hAoLt).tanY
            else (arcs[ao]'hAoLt).tanHiY) = (vkSsiArcHeJet arcs curBv.toNat).2.1 ∧
            (if curBv.toNat % 2 = 0 then (arcs[ao]'hAoLt).curvK
            else (arcs[ao]'hAoLt).curvHiK) = (vkSsiArcHeJet arcs curBv.toNat).2.2 := by
          dsimp only [vkSsiArcHeJet]; rw [hGdO]; split <;> exact ⟨rfl, rfl, rfl⟩
        have hEqI : (if (BitVec.ofNat 64 twE).toNat % 2 = 0 then (arcs[ai]'hAiLt).tanX
            else (arcs[ai]'hAiLt).tanHiX) = (vkSsiArcHeJet arcs twE).1 ∧
            (if (BitVec.ofNat 64 twE).toNat % 2 = 0 then (arcs[ai]'hAiLt).tanY
            else (arcs[ai]'hAiLt).tanHiY) = (vkSsiArcHeJet arcs twE).2.1 ∧
            (if (BitVec.ofNat 64 twE).toNat % 2 = 0 then (arcs[ai]'hAiLt).curvK
            else (arcs[ai]'hAiLt).curvHiK) = (vkSsiArcHeJet arcs twE).2.2 := by
          dsimp only [vkSsiArcHeJet]; rw [hGdI, hTwTo]; split <;> exact ⟨rfl, rfl, rfl⟩
        dsimp only [ao, ai] at hEqO hEqI
        rw [hEqO.1, hEqO.2.1, hEqO.2.2, hEqI.1, hEqI.2.1, hEqI.2.2]
        apply wp_join_group (ts := [i64]) (P := fun (c', ()) ml =>
          ml = m ∧ (c' = 0#64 ∨ c' = 1#64) ∧
          vkSsiCycleIsCcwAux hes arcs vminBv.toNat hes.length (clenBv.toNat - (s2Bv.toNat + 1))
            (hes[curBv.toNat]'hcurLt).next c'.toNat =
          vkSsiCycleIsCcwRef hes arcs startBv.toNat clenBv.toNat vminBv.toNat hes.length)
        · rintro _ ⟨c', ⟨⟩⟩ m h; apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJccw (c', ()) m h
        · intro Js hJs
          apply vkSsi_wp_call_right_angle_lt_exact hRAng (hJetB curBv.toNat hcurLt) (hJetB _ htwLt)
          intro ret _ hRAngIff; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hNe1
            have hFalse : vkSsiRightAngleLtB (vkSsiArcHeJet arcs curBv.toNat).1
                (vkSsiArcHeJet arcs curBv.toNat).2.1 (vkSsiArcHeJet arcs curBv.toNat).2.2
                (vkSsiArcHeJet arcs twE).1 (vkSsiArcHeJet arcs twE).2.1
                (vkSsiArcHeJet arcs twE).2.2 = false := by
              cases hB : vkSsiRightAngleLtB _ _ _ _ _ _
              · rfl
              · exact absurd (hRAngIff.mpr hB)
                  (by have h := dcs_ne_t hNe1; dsimp only [Arg.val] at h; exact h)
            dsimp only [twE] at hFalse
            rw [hFalse] at hAuxEq; simp only [Bool.false_eq_true, ↓reduceIte] at hAuxEq
            apply vkSsi_wp_jump; exact hJs (0#64, ()) m ⟨rfl, Or.inl rfl, hAuxEq⟩
          · intro hEq1
            have hTrue := hRAngIff.mp
              (by have h := dcs_ne_f hEq1; dsimp only [Arg.val] at h; exact h)
            rw [hTrue] at hAuxEq; simp only [↓reduceIte] at hAuxEq
            apply vkSsi_wp_jump; exact hJs (ccwBv, ()) m ⟨rfl, hCcw, hAuxEq⟩
      · intro hVfNe
        have hvf : (hes[curBv.toNat]'hcurLt).vFrom ≠ vminBv.toNat := fun heq => by
          have h := dcs_eq_f hVfNe; dsimp only [Arg.val] at h
          exact h (BitVec.eq_of_toNat_eq
            (by rw [vkSsi_bv64_ofNat_toNat (by have := hInCur.1; omega), heq]))
        simp only [hvf, ↓reduceIte] at hAuxEq
        apply vkSsi_wp_jump; exact hJccw (ccwBv, ()) m ⟨rfl, hCcw, hAuxEq⟩
  intro hs2Ge
  have hs2Eq : s2Bv.toNat = clenBv.toNat := by
    have h := (by have h := dcs_ult_f hs2Ge; dsimp only [Arg.val] at h; exact h); omega
  rw [hs2Eq, Nat.sub_self, vkSsiCycleIsCcwAux] at hAuxEq
  apply vkSsi_wp_ret1; dsimp only [Arg.val]; dsimp only at hQ
  rw [← hAuxEq, BitVec.ofNat_toNat] at hQ; exact hQ

#assert_std3 brep_vkssi_dcel_sort_wire_stars_wp
#assert_std3 brep_vkssi_dcel_cycle_is_ccw_wp

end LeanQbe.T.Examples.BRep.Proofs
