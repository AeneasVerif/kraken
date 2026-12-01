/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Pure Binary-Watch Compaction Helpers (`Proofs.Compact.BinsInv`)

Pure `List (BitVec 32)` binary-watch compaction invariants and layout/slice lemmas shared by
`kissat_compact_binaries` (`0` `FullMem`, `0` `Kissat.Proof.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-- 64-bit left shift by `2` equals multiplication by `4` below `2 ^ 64`. -/
public theorem bv64_shl2_toNat {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt h]

/-- 64-bit left shift by `2` with explicit `2#64` exponent. -/
public theorem bv64_shl2_bv_toNat {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< 2#64).toNat = 4 * x.toNat :=
  bv64_shl2_toNat h

/-- Unmapping a packed new literal `2 * nv + p` recovers `2 * inv[nv] + p`. -/
public theorem compactUnmapLit_pair {inv : List (BitVec 32)} {nv ov p : Nat}
    (h : (inv[nv]?.getD 0#32).toNat = ov) (hp : p < 2) :
    compactUnmapLit inv (2 * nv + p) = 2 * ov + p := by
  unfold compactUnmapLit
  rw [show (2 * nv + p) / 2 = nv by omega, show (2 * nv + p) % 2 = p by omega, h]

/-- Injectivity of `inv` from `CompactBijOk`. -/
public theorem compactBijOk_inv_inj {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} (h : CompactBijOk old_cv ncv vals map inv)
    {nv1 nv2 : Nat} (h1 : nv1 < ncv) (h2 : nv2 < ncv)
    (heq : (inv[nv1]?.getD 0#32).toNat = (inv[nv2]?.getD 0#32).toNat) : nv1 = nv2 := by
  obtain ⟨ov1, hov1, _, _, hi1, hm1⟩ := h.inv_ok nv1 h1
  obtain ⟨ov2, hov2, _, _, hi2, hm2⟩ := h.inv_ok nv2 h2
  have hlt1 : ov1 < 2 ^ 32 := by have := h.old_cv_lt; omega
  have hlt2 : ov2 < 2 ^ 32 := by have := h.old_cv_lt; omega
  rw [hi1, hi2, Option.getD_some, Option.getD_some, bv32_ofNat_toNat hlt1,
    bv32_ofNat_toNat hlt2] at heq
  subst heq
  rw [hm1] at hm2
  have htn := congrArg BitVec.toNat (Option.some.inj hm2)
  have hnl1 : nv1 < 2 ^ 32 := by have := h.ncv_le; have := h.old_cv_lt; omega
  have hnl2 : nv2 < 2 ^ 32 := by have := h.ncv_le; have := h.old_cv_lt; omega
  rwa [bv32_ofNat_toNat hnl1, bv32_ofNat_toNat hnl2] at htn

/-- Relocates a `CompactPreBinSliceOk` proof across equal slice contents in `wstk`. -/
public theorem compactPreBinSliceOk_relocate {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk wstk' : List (BitVec 32)} {olit p p' rem : Nat}
    (hwstk : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : CompactPreBinSliceOk ncv inv F_cur wstk olit p rem) :
    CompactPreBinSliceOk ncv inv F_cur wstk' olit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hfl hne hlt hent _ ih =>
    exact .bin (by simpa using (hwstk 0 (by omega)).trans hp) hfl hne hlt hent
      (ih (p' := p' + 1) fun idx hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwstk (idx + 1) (by omega))

/-- Converts `CompactPreBinSliceOk` under `olit` to `CompactUnmapBinSliceOk` under `nlit`. -/
public theorem compactPreBinSliceOk_toUnmap {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {nlit olit p rem : Nat}
    (hum : compactUnmapLit inv nlit = olit)
    (h : CompactPreBinSliceOk ncv inv F_cur wstk olit p rem) :
    CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hfl hne hlt hent _ ih => exact .bin hp hfl hne hlt (hum ▸ hent) ih

/-- Relocates a `CompactUnmapBinSliceOk` proof across equal slice contents in `wstk`. -/
public theorem compactUnmapBinSliceOk_relocate {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk wstk' : List (BitVec 32)} {nlit p p' rem : Nat}
    (hwstk : ∀ idx < rem, wstk'[p' + idx]? = wstk[p + idx]?)
    (h : CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem) :
    CompactUnmapBinSliceOk ncv inv F_cur wstk' nlit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hfl hne hlt hent _ ih =>
    exact .bin (by simpa using (hwstk 0 (by omega)).trans hp) hfl hne hlt hent
      (ih (p' := p' + 1) fun idx hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwstk (idx + 1) (by omega))

/-- Appends one compacted binary watch word onto a `CompactPreBinSliceOk` slice. -/
public theorem compactPreBinSliceOk_append_bin {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk wstk' : List (BitVec 32)} {olit off off' rem : Nat}
    {w0 : BitVec 32} (h : CompactPreBinSliceOk ncv inv F_cur wstk olit off rem)
    (hpre : ∀ idx < rem, wstk'[off' + idx]? = wstk[off + idx]?)
    (hw0 : wstk'[off' + rem]? = some w0)
    (hfl : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * ncv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [olit, compactUnmapLit inv (w0 &&& 0x7FFFFFFF#32).toNat])) :
    CompactPreBinSliceOk ncv inv F_cur wstk' olit off' (rem + 1) := by
  induction h generalizing off' with
  | empty =>
    rw [Nat.add_zero] at hw0
    exact .bin hw0 hfl hne hlt hent .empty
  | @bin p rem0 w1 hp hfl1 hne1 hlt1 hent1 _ ih =>
    have hp0 : wstk'[off']? = some w1 := by simpa using (hpre 0 (by omega)).trans hp
    have hw0' : wstk'[(off' + 1) + rem0]? = some w0 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0
    have hpre' : ∀ idx < rem0, wstk'[(off' + 1) + idx]? = wstk[(p + 1) + idx]? := by
      intro idx hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpre (idx + 1) (by omega)
    exact .bin hp0 hfl1 hne1 hlt1 hent1 (ih hpre' hw0')

/-- Zeroing `watchOff` for an already-empty watch slice preserves `WatchStackLayout`. -/
public theorem compactBins_zero_slice_layout {cmax cv wlen : Nat}
    {wvec wstk : List (BitVec 32)} {l : Nat}
    (hwv : wvec.length = 4 * cmax) (hcv : cv ≤ cmax) (hl : l < 2 * cv)
    (hsz0 : watchSize wvec l = 0) (hlay : WatchStackLayout cv wlen wvec wstk) :
    let wvec' := wvec.set (2 * l) 0#32
    watchOff wvec' l = 0 ∧ watchSize wvec' l = 0 ∧
    (∀ j, j ≠ l → watchOff wvec' j = watchOff wvec j ∧ watchSize wvec' j = watchSize wvec j) ∧
    WatchStackLayout cv wlen wvec' wstk := by
  intro wvec'
  have h2l_lt : 2 * l < wvec.length := by omega
  have hoff'_l : watchOff wvec' l = 0 := by
    unfold watchOff wvec'
    rw [List.getElem?_set_self h2l_lt, Option.getD_some]; rfl
  have hsz'_l : watchSize wvec' l = 0 := by
    unfold watchSize wvec'
    rw [List.getElem?_set_ne (by omega)]; exact hsz0
  have hne_eq : ∀ j, j ≠ l →
      watchOff wvec' j = watchOff wvec j ∧ watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchOff watchSize wvec'
    constructor <;> rw [List.getElem?_set_ne (by omega)]
  refine ⟨hoff'_l, hsz'_l, hne_eq,
    ⟨fun j hj => by
       by_cases hjl : j = l
       · subst hjl; rw [hoff'_l, hsz'_l]; exact Nat.zero_le _
       · obtain ⟨ho, hs⟩ := hne_eq j hjl; rw [ho, hs]; exact hlay.bounds j hj,
     fun j hj hp => by
       by_cases hjl : j = l
       · subst hjl; rw [hsz'_l] at hp; omega
       · obtain ⟨ho, hs⟩ := hne_eq j hjl; rw [ho]; rw [hs] at hp; exact hlay.pos_off j hj hp,
     fun j1 j2 h1 h2 hne hp1 hp2 => by
       by_cases hj1 : j1 = l
       · subst hj1; rw [hsz'_l] at hp1; omega
       · by_cases hj2 : j2 = l
         · subst hj2; rw [hsz'_l] at hp2; omega
         · obtain ⟨ho1, hs1⟩ := hne_eq j1 hj1; obtain ⟨ho2, hs2⟩ := hne_eq j2 hj2
           rw [ho1, hs1, ho2, hs2]; rw [hs1] at hp1; rw [hs2] at hp2
           exact hlay.disjoint j1 j2 h1 h2 hne hp1 hp2,
     fun j hj idx hi => by
       by_cases hjl : j = l
       · subst hjl; rw [hsz'_l] at hi; omega
       · obtain ⟨ho, hs⟩ := hne_eq j hjl; rw [ho]; rw [hs] at hi
         exact hlay.no_sentinel j hj idx hi⟩⟩

private theorem compactPreBinSliceOk_ne_sentinel {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {l p rem : Nat}
    (hp : CompactPreBinSliceOk ncv inv F_cur wstk l p rem) :
    ∀ i < rem, wstk[p + i]? ≠ some 0xFFFFFFFF#32 := by
  induction hp with
  | empty => intro _ h; omega
  | @bin p rem0 w0 hw _ hne _ _ _ ih =>
    intro i hi; cases i with
    | zero => rw [Nat.add_zero, hw]; exact fun hs => hne (Option.some.inj hs)
    | succ j => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih j (by omega)

/-- Finalizes one literal slice `[off0 ..< off0 + sz0)` after filling `[off0 ..< q)` and clearing
`[q ..< off0 + sz0)` with `0xFFFFFFFF#32`. -/
public theorem compactBins_finish_lit {cmax wcap cv wlen ncv l q : Nat}
    {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {wvec wstk wstkK : List (BitVec 32)}
    (hwc_lt : wcap < 2 * dimacsBound) (hcv_le : cv ≤ cmax)
    (hwv : wvec.length = 4 * cmax) (hwl_le : wlen ≤ wcap)
    (hlay : WatchStackLayout cv wlen wvec wstk) (hl : l < 2 * cv)
    (hq_ge : watchOff wvec l ≤ q) (hq_le : q ≤ watchOff wvec l + watchSize wvec l)
    (hwsK : wstkK.length = wcap)
    (hout : ∀ i, i < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ i →
      wstkK[i]? = wstk[i]?)
    (hpreK : CompactPreBinSliceOk ncv inv F_cur wstkK l (watchOff wvec l) (q - watchOff wvec l)) :
    let off0 := watchOff wvec l
    let wvecG := if q = off0 then (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32
                 else wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off0))
    wvecG.length = 4 * cmax ∧ WatchStackLayout cv wlen wvecG wstkK ∧
    (∀ ol < 2 * cv, ol ≠ l →
      (watchOff wvecG ol = watchOff wvec ol ∧ watchSize wvecG ol = watchSize wvec ol) ∧
      ∀ idx < watchSize wvec ol, wstkK[watchOff wvec ol + idx]? = wstk[watchOff wvec ol + idx]?) ∧
    CompactPreBinSliceOk ncv inv F_cur wstkK l (watchOff wvecG l) (watchSize wvecG l) := by
  intro off0 wvecG
  unfold dimacsBound at hwc_lt
  have hbd_l := hlay.bounds l hl
  have hlenG : wvecG.length = 4 * cmax := by
    dsimp only [wvecG]; split <;> simp [hwv]
  have hdiff_lt32 : q - off0 < 2 ^ 32 := by omega
  have hoff_l : watchOff wvecG l = if q = off0 then 0 else off0 := by
    unfold watchOff; dsimp only [wvecG]
    by_cases hq0 : q = off0
    · simp only [hq0, ↓reduceIte]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some]
      rfl
    · simp only [hq0, ↓reduceIte]
      rw [List.getElem?_set_ne (by omega)]; rfl
  have hsz_l : watchSize wvecG l = q - off0 := by
    unfold watchSize; dsimp only [wvecG]
    by_cases hq0 : q = off0
    · simp only [hq0, ↓reduceIte, Nat.sub_self]
      rw [List.getElem?_set_self (by simp [hwv]; omega), Option.getD_some]; rfl
    · simp only [hq0, ↓reduceIte]
      rw [List.getElem?_set_self (by omega), Option.getD_some, bv32_ofNat_toNat hdiff_lt32]
  have hoth_off : ∀ ol, ol ≠ l →
      watchOff wvecG ol = watchOff wvec ol ∧ watchSize wvecG ol = watchSize wvec ol :=
    fun ol hne => by
      unfold watchOff watchSize; dsimp only [wvecG]
      by_cases hq0 : q = off0
      · simp only [hq0, ↓reduceIte]
        constructor <;> rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · simp only [hq0, ↓reduceIte]
        constructor <;> rw [List.getElem?_set_ne (by omega)]
  have hws_oth : ∀ ol < 2 * cv, ol ≠ l → ∀ idx < watchSize wvec ol,
      wstkK[watchOff wvec ol + idx]? = wstk[watchOff wvec ol + idx]? := by
    intro ol hol hne idx hidx
    by_cases hsz0_l : watchSize wvec l = 0
    · exact hout _ (by omega)
    · have hdj := hlay.disjoint ol l hol hl hne (by omega) (by omega)
      rcases hdj with h1 | h2
      · exact hout _ (Or.inl (by omega))
      · exact hout _ (Or.inr (by omega))
  have hpreG : CompactPreBinSliceOk ncv inv F_cur wstkK l (watchOff wvecG l) (watchSize wvecG l) :=
    by
      rw [hoff_l, hsz_l]
      by_cases hq0 : q = off0
      · simp only [hq0, ↓reduceIte, Nat.sub_self]; exact .empty
      · rw [ite_eq_right hq0]; exact hpreK
  have hno_l : ∀ idx < watchSize wvecG l, wstkK[watchOff wvecG l + idx]? ≠ some 0xFFFFFFFF#32 := by
    rw [hoff_l, hsz_l]
    by_cases hq0 : q = off0
    · simp [hq0]
    · rw [ite_eq_right hq0]
      exact compactPreBinSliceOk_ne_sentinel hpreK
  have hlayG : WatchStackLayout cv wlen wvecG wstkK := by
    refine ⟨fun j hj => ?_, fun j hj hp => ?_, fun j1 j2 h1 h2 hne hp1 hp2 => ?_,
      fun j hj idx hidx => ?_⟩
    · by_cases hjl : j = l
      · subst hjl; rw [hoff_l, hsz_l]
        by_cases hq0 : q = off0
        · simp [hq0]
        · rw [ite_eq_right hq0]; exact Nat.le_trans (by omega) hbd_l
      · obtain ⟨ho, hs⟩ := hoth_off j hjl; rw [ho, hs]; exact hlay.bounds j hj
    · by_cases hjl : j = l
      · subst hjl; rw [hoff_l]; rw [hsz_l] at hp
        have hq0 : q ≠ off0 := by omega
        rw [ite_eq_right hq0]; exact hlay.pos_off j hj (by omega)
      · obtain ⟨ho, hs⟩ := hoth_off j hjl; rw [ho]; rw [hs] at hp; exact hlay.pos_off j hj hp
    · by_cases hj1 : j1 = l
      · rw [hj1, hoff_l, hsz_l]; rw [hj1, hsz_l] at hp1
        have hq0 : q ≠ off0 := by omega
        rw [ite_eq_right hq0]
        obtain ⟨ho2, hs2⟩ := hoth_off j2 (by rw [← hj1]; exact Ne.symm hne)
        rw [ho2, hs2]; rw [hs2] at hp2
        rcases hlay.disjoint j1 j2 h1 h2 hne (by rw [hj1]; omega) hp2 with ha | hb
        · rw [hj1] at ha; exact Or.inl (by dsimp only [off0] at *; omega)
        · exact Or.inr (by dsimp only [off0]; rw [← hj1]; exact hb)
      · by_cases hj2 : j2 = l
        · rw [hj2, hoff_l, hsz_l]; rw [hj2, hsz_l] at hp2
          have hq0 : q ≠ off0 := by omega
          rw [ite_eq_right hq0]
          obtain ⟨ho1, hs1⟩ := hoth_off j1 hj1; rw [ho1, hs1]; rw [hs1] at hp1
          rcases hlay.disjoint j1 j2 h1 h2 hne hp1 (by rw [hj2]; omega) with ha | hb
          · exact Or.inl (by dsimp only [off0]; rw [← hj2]; exact ha)
          · rw [hj2] at hb; exact Or.inr (by dsimp only [off0] at *; omega)
        · obtain ⟨ho1, hs1⟩ := hoth_off j1 hj1; obtain ⟨ho2, hs2⟩ := hoth_off j2 hj2
          rw [ho1, hs1, ho2, hs2]; rw [hs1] at hp1; rw [hs2] at hp2
          exact hlay.disjoint j1 j2 h1 h2 hne hp1 hp2
    · by_cases hjl : j = l
      · subst hjl; exact hno_l idx hidx
      · obtain ⟨ho, hs⟩ := hoth_off j hjl; rw [ho]; rw [hs] at hidx
        rw [hws_oth j hj hjl idx hidx]; exact hlay.no_sentinel j hj idx hidx
  exact ⟨hlenG, hlayG, fun ol hol hne => ⟨hoth_off ol hne, hws_oth ol hol hne⟩, hpreG⟩

/-- Loop-2 step for compacting `wvec` entries `[4 * v .. +4)` into `[4 * nv .. +4)`. -/
public theorem compactBins_loop2_step {old_cv ncv v nv cmax : Nat}
    {vals : List (BitVec 8)} {map inv : List (BitVec 32)}
    {wvecL wvec2 : List (BitVec 32)} (hbij : CompactBijOk old_cv ncv vals map inv)
    (hwv2 : wvec2.length = 4 * cmax) (hv_lt : v < old_cv) (hcv_le : old_cv ≤ cmax)
    (hncv_le : ncv ≤ old_cv) (hnv_lt : nv < ncv) (hnv_lt_v : nv < v)
    (hi_v : inv[nv]? = some (BitVec.ofNat 32 v))
    (hhi2 : ∀ w, v ≤ w → w < old_cv → ∀ d < 4, wvec2[4 * w + d]? = wvecL[4 * w + d]?)
    (hmap2 : ∀ nv' < ncv, ∀ ov, (inv[nv']?.getD 0#32).toNat = ov → ov < v →
      ∀ d < 4, wvec2[4 * nv' + d]? = wvecL[4 * ov + d]?)
    (hb0 : 4 * v < wvec2.length) (hb1 : 4 * v + 1 < wvec2.length)
    (hb2 : 4 * v + 2 < wvec2.length) (hb3 : 4 * v + 3 < wvec2.length) :
    let wvec2' := (((wvec2.set (4 * nv) (wvec2[4 * v]'hb0)).set (4 * nv + 1)
      (wvec2[4 * v + 1]'hb1)).set (4 * nv + 2) (wvec2[4 * v + 2]'hb2)).set
      (4 * nv + 3) (wvec2[4 * v + 3]'hb3)
    wvec2'.length = 4 * cmax ∧
    (∀ w, v + 1 ≤ w → w < old_cv → ∀ d < 4, wvec2'[4 * w + d]? = wvecL[4 * w + d]?) ∧
    (∀ nv' < ncv, ∀ ov, (inv[nv']?.getD 0#32).toNat = ov → ov < v + 1 →
      ∀ d < 4, wvec2'[4 * nv' + d]? = wvecL[4 * ov + d]?) := by
  intro wvec2'
  have hov_lt32 : old_cv < 2 ^ 32 := by have := hbij.old_cv_lt; omega
  refine ⟨by simp [wvec2', hwv2], fun w hw1 hw2 d hd => ?_, fun nv' hnv' ov hov1 hov2 d hd => ?_⟩
  · dsimp only [wvec2']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hhi2 w (by omega) hw2 d hd
  · by_cases heq : ov = v
    · have hnv_eq : nv' = nv := compactBijOk_inv_inj hbij hnv' hnv_lt
        (by rw [hov1, heq, hi_v, Option.getD_some, bv32_ofNat_toNat (by omega)])
      subst hnv_eq; rw [heq]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [wvec2']
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), Nat.add_zero,
          List.getElem?_set_self (by rw [hwv2]; omega)]
        simpa [List.getElem?_eq_getElem hb0] using hhi2 v (Nat.le_refl _) hv_lt 0 (by omega)
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by simp [hwv2]; omega)]
        simpa [List.getElem?_eq_getElem hb1] using hhi2 v (Nat.le_refl _) hv_lt 1 (by omega)
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hwv2]; omega)]
        simpa [List.getElem?_eq_getElem hb2] using hhi2 v (Nat.le_refl _) hv_lt 2 (by omega)
      · rw [List.getElem?_set_self (by simp [hwv2]; omega)]
        simpa [List.getElem?_eq_getElem hb3] using hhi2 v (Nat.le_refl _) hv_lt 3 (by omega)
    · have hnv'_ne : nv' ≠ nv := fun hsame => by
        subst hsame
        have : ov = v := by rw [hi_v, Option.getD_some, bv32_ofNat_toNat (by omega)] at hov1; omega
        exact heq this
      dsimp only [wvec2']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hmap2 nv' hnv' ov hov1 (by omega) d hd

/-- Loop-3 step zeroing `wvec` tail entries `[4 * v3 .. +4)`. -/
public theorem compactBins_loop3_step {ncv old_cv v3 cmax : Nat}
    {wvec2 wvec3 : List (BitVec 32)} (hwv3 : wvec3.length = 4 * cmax) (hncv_v3 : ncv ≤ v3)
    (hv3_lt : v3 < old_cv) (hcv_le : old_cv ≤ cmax)
    (hzero3 : ∀ w, ncv ≤ w → w < v3 → ∀ d < 4, wvec3[4 * w + d]? = some 0#32)
    (hpres3 : ∀ nv < ncv, ∀ d < 4, wvec3[4 * nv + d]? = wvec2[4 * nv + d]?) :
    let wvec3' := (((wvec3.set (4 * v3) 0#32).set (4 * v3 + 1) 0#32).set
      (4 * v3 + 2) 0#32).set (4 * v3 + 3) 0#32
    wvec3'.length = 4 * cmax ∧
    (∀ w, ncv ≤ w → w < v3 + 1 → ∀ d < 4, wvec3'[4 * w + d]? = some 0#32) ∧
    (∀ nv < ncv, ∀ d < 4, wvec3'[4 * nv + d]? = wvec2[4 * nv + d]?) := by
  intro wvec3'
  refine ⟨by simp [wvec3', hwv3], fun w hw1 hw2 d hd => ?_, fun nv hnv d hd => ?_⟩
  · by_cases hwv : w = v3
    · subst hwv
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [wvec3']
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), Nat.add_zero,
          List.getElem?_set_self (by rw [hwv3]; omega)]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by simp [hwv3]; omega)]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hwv3]; omega)]
      · rw [List.getElem?_set_self (by simp [hwv3]; omega)]
    · dsimp only [wvec3']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hzero3 w hw1 (by omega) d hd
  · dsimp only [wvec3']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hpres3 nv hnv d hd

/-- Post-loop-3 extraction of zeroed tail and permuted live `wvec` entries. -/
public theorem compactBins_loop3_done {ncv old_cv : Nat} {inv : List (BitVec 32)}
    {wvecL wvec2 wvec3 : List (BitVec 32)}
    (hzero3 : ∀ w, ncv ≤ w → w < old_cv → ∀ d < 4, wvec3[4 * w + d]? = some 0#32)
    (hpres3 : ∀ nv < ncv, ∀ d < 4, wvec3[4 * nv + d]? = wvec2[4 * nv + d]?)
    (hmap2 : ∀ nv < ncv, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < old_cv →
      ∀ d < 4, wvec2[4 * nv + d]? = wvecL[4 * ov + d]?) :
    (∀ l, 2 * ncv ≤ l → l < 2 * old_cv → watchOff wvec3 l = 0 ∧ watchSize wvec3 l = 0) ∧
    (∀ nv < ncv, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < old_cv →
      wvec3[4 * nv]? = wvecL[4 * ov]? ∧ wvec3[4 * nv + 1]? = wvecL[4 * ov + 1]? ∧
      wvec3[4 * nv + 2]? = wvecL[4 * ov + 2]? ∧ wvec3[4 * nv + 3]? = wvecL[4 * ov + 3]?) := by
  refine ⟨fun l h1 h2 => ?_, fun nv hnv ov hov1 hov2 => ?_⟩
  · have hz0 := hzero3 (l / 2) (by omega) (by omega)
    unfold watchOff watchSize
    rcases Nat.mod_two_eq_zero_or_one l with hm2 | hm2
    · rw [show 2 * l + 1 = 4 * (l / 2) + 1 by omega, show 2 * l = 4 * (l / 2) + 0 by omega,
        hz0 0 (by omega), hz0 1 (by omega)]; exact ⟨rfl, rfl⟩
    · rw [show 2 * l + 1 = 4 * (l / 2) + 3 by omega, show 2 * l = 4 * (l / 2) + 2 by omega,
        hz0 2 (by omega), hz0 3 (by omega)]; exact ⟨rfl, rfl⟩
  · have hp := hpres3 nv hnv; have hm := hmap2 nv hnv ov hov1 hov2
    exact ⟨(hp 0 (by omega)).trans (hm 0 (by omega)), (hp 1 (by omega)).trans (hm 1 (by omega)),
      (hp 2 (by omega)).trans (hm 2 (by omega)), (hp 3 (by omega)).trans (hm 3 (by omega))⟩

/-- Establishes `CompactUnmapBinsOk` after remapping binary watches and permuting `wvec`. -/
public theorem compactBins_finalize {old_cv ncv wlen : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {wvec1 wvec2 wstk : List (BitVec 32)}
    (hbij : CompactBijOk old_cv ncv vals map inv)
    (hlay1 : WatchStackLayout old_cv wlen wvec1 wstk)
    (hhi : ∀ l, 2 * ncv ≤ l → l < 2 * old_cv → watchOff wvec2 l = 0 ∧ watchSize wvec2 l = 0)
    (hmap : ∀ nv < ncv, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < old_cv →
      wvec2[4 * nv]? = wvec1[4 * ov]? ∧ wvec2[4 * nv + 1]? = wvec1[4 * ov + 1]? ∧
      wvec2[4 * nv + 2]? = wvec1[4 * ov + 2]? ∧ wvec2[4 * nv + 3]? = wvec1[4 * ov + 3]?)
    (hpre : ∀ ol < 2 * old_cv,
      CompactPreBinSliceOk ncv inv F_cur wstk ol (watchOff wvec1 ol) (watchSize wvec1 ol)) :
    CompactUnmapBinsOk ncv inv F_cur old_cv wlen wvec2 wstk := by
  have hov_of : ∀ l < 2 * ncv, ∃ ov < old_cv,
      inv[l / 2]? = some (BitVec.ofNat 32 ov) ∧
      watchOff wvec2 l = watchOff wvec1 (2 * ov + l % 2) ∧
      watchSize wvec2 l = watchSize wvec1 (2 * ov + l % 2) := by
    intro l hl_lt
    obtain ⟨ov, hov_lt, _, _, hinv, _⟩ := hbij.inv_ok (l / 2) (by omega)
    have hm := hmap (l / 2) (by omega) ov (by
      have := hbij.old_cv_lt; rw [hinv, Option.getD_some, bv32_ofNat_toNat (by omega)]) hov_lt
    refine ⟨ov, hov_lt, hinv, ?_, ?_⟩
    · unfold watchOff
      rcases Nat.mod_two_eq_zero_or_one l with hp | hp
      · rw [hp, show 2 * l = 4 * (l / 2) by omega, show 2 * (2 * ov + 0) = 4 * ov by omega, hm.1]
      · rw [hp, show 2 * l = 4 * (l / 2) + 2 by omega,
          show 2 * (2 * ov + 1) = 4 * ov + 2 by omega, hm.2.2.1]
    · unfold watchSize
      rcases Nat.mod_two_eq_zero_or_one l with hp | hp
      · rw [hp, show 2 * l + 1 = 4 * (l / 2) + 1 by omega,
          show 2 * (2 * ov + 0) + 1 = 4 * ov + 1 by omega, hm.2.1]
      · rw [hp, show 2 * l + 1 = 4 * (l / 2) + 3 by omega,
          show 2 * (2 * ov + 1) + 1 = 4 * ov + 3 by omega, hm.2.2.2]
  have hlay2 : WatchStackLayout old_cv wlen wvec2 wstk := by
    refine ⟨fun l hl' => ?_, fun l hl' hp => ?_, fun l1 l2 h1 h2 hne hp1 hp2 => ?_,
      fun l hl' idx hi => ?_⟩
    · by_cases hlt : l < 2 * ncv
      · obtain ⟨ov, hov, _, ho, hsz⟩ := hov_of l hlt; rw [ho, hsz]
        exact hlay1.bounds _ (by omega)
      · obtain ⟨ho, hsz⟩ := hhi l (by omega) hl'; rw [ho, hsz]; exact Nat.zero_le _
    · by_cases hlt : l < 2 * ncv
      · obtain ⟨ov, hov, _, ho, hsz⟩ := hov_of l hlt; rw [ho]; rw [hsz] at hp
        exact hlay1.pos_off _ (by omega) hp
      · obtain ⟨_, hsz⟩ := hhi l (by omega) hl'; omega
    · by_cases hlt1 : l1 < 2 * ncv
      · by_cases hlt2 : l2 < 2 * ncv
        · obtain ⟨ov1, hov1, hinv1, ho1, hs1⟩ := hov_of l1 hlt1
          obtain ⟨ov2, hov2, hinv2, ho2, hs2⟩ := hov_of l2 hlt2
          have hne_ov : 2 * ov1 + l1 % 2 ≠ 2 * ov2 + l2 % 2 := fun heq => by
            apply hne
            have hv1 : l1 / 2 = l2 / 2 := compactBijOk_inv_inj hbij (by omega) (by omega) (by
              have := hbij.old_cv_lt
              rw [hinv1, hinv2, Option.getD_some, Option.getD_some,
                bv32_ofNat_toNat (by omega), bv32_ofNat_toNat (by omega)]
              omega)
            omega
          rw [ho1, hs1, ho2, hs2]; rw [hs1] at hp1; rw [hs2] at hp2
          exact hlay1.disjoint _ _ (by omega) (by omega) hne_ov hp1 hp2
        · obtain ⟨_, hsz2⟩ := hhi l2 (by omega) h2; omega
      · obtain ⟨_, hsz1⟩ := hhi l1 (by omega) h1; omega
    · by_cases hlt : l < 2 * ncv
      · obtain ⟨ov, hov, _, ho, hsz⟩ := hov_of l hlt; rw [ho]; rw [hsz] at hi
        exact hlay1.no_sentinel _ (by omega) idx hi
      · obtain ⟨_, hsz⟩ := hhi l (by omega) hl'; omega
  refine ⟨hlay2, fun l h1 h2 => (hhi l h1 h2).2, fun l hl' => ?_⟩
  obtain ⟨ov, hov, hinv, ho, hsz⟩ := hov_of l hl'
  rw [ho, hsz]
  have hov32 : ov < 2 ^ 32 := by have := hbij.old_cv_lt; omega
  have hum : compactUnmapLit inv l = 2 * ov + l % 2 := by
    unfold compactUnmapLit
    rw [hinv, Option.getD_some, bv32_ofNat_toNat hov32]
  exact compactPreBinSliceOk_toUnmap hum (hpre (2 * ov + l % 2) (by omega))

/-- Relocates `WatchSliceOk` over `wstk`. -/
public theorem compact_watchSliceOk_relocate {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F cv al ar wstk' lit p' rem :=
  Dense.watchSliceOk_relocate hw h

end LeanQbe.T.Examples.Kissat.Proofs.Compact
