/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# Sturm Chain Builder FrameCalc WP Proof Helper Phases (`Proofs/QqbarRootsSturmBuildBody.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 5: `qqbar_sturm_build` (builds a certified Sturm sequence `IsSturmChain sturmPolys P`
  with exact `ar.Conserves ar' dSturm dSturm'` arena accounting on both success and OOM).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 0. Zero-Solver Arithmetic, Logic & Bundled-Frame Helpers -/

private theorem sb_zArr_wd_mono {st st' : PoolState} {p : BitVec 64} {S : List FmpzPoly}
    {d : BitVec 64 → Prop} (hExt : st.Extends st') {m : Mem 64}
    (h : WithDom (FmpzPolyArrayAt st p S) d m) :
    WithDom (FmpzPolyArrayAt st' p S) d m := ⟨FmpzPolyArrayAt.mono hExt h.1, h.2⟩

private theorem sb_lt58_of_lt54 {n : Nat} (h : n < 2 ^ 54) : n < 2 ^ 58 :=
  Nat.lt_trans h (by decide)

private theorem sb_lt64_of_lt54 {n : Nat} (h : n < 2 ^ 54) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem sb_add1_lt64_54 {i n : Nat} (hi : i < n) (hn : n < 2 ^ 54) : i + 1 < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) hn) (by decide)

private theorem sb_mul8_bv (i : BitVec 64) : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]

private theorem sb_mul24_bv (i : BitVec 64) : i * 24 = BitVec.ofNat 64 (24 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mul_comm]

private theorem sb_sub_bv_mul24 {cnt : BitVec 64} {k : Nat} (hk : k ≤ cnt.toNat)
    (hk64 : k < 2 ^ 64) :
    (cnt - BitVec.ofNat 64 k) * 24 = BitVec.ofNat 64 (24 * (cnt.toNat - k)) := by
  have hkNat : (BitVec.ofNat 64 k).toNat = k := fk_ofNat64 hk64
  have hle : BitVec.ofNat 64 k ≤ cnt := BitVec.le_def.mpr (hkNat.symm ▸ hk)
  rw [sb_mul24_bv, BitVec.toNat_sub_of_le hle, hkNat]

private theorem sb_sub2_lt {n : Nat} (h : 2 ≤ n) : n - 2 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h) (by decide)

private theorem sb_sub1_lt {n : Nat} (h : 2 ≤ n) : n - 1 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h) Nat.zero_lt_one

private theorem sb_sub_add_cancel {a b : Nat} (h : b ≤ a) : b + (a - b) = a :=
  Nat.add_sub_of_le h

private theorem sb_inline_one : isInlineInt 1 := by
  unfold isInlineInt; exact ⟨by decide, by decide⟩

private theorem sb_inline_toInt {c : Nat} (h : isInlineInt (c : Int)) :
    (BitVec.ofInt 64 (2 * (c : Int) + 1)).toInt = 2 * (c : Int) + 1 := by
  unfold isInlineInt at h
  rw [BitVec.toInt_ofInt]
  have hlo : -((2 ^ 63 : Nat) : Int) ≤ 2 * (c : Int) + 1 :=
    Int.le_trans (by decide : -((2 ^ 63 : Nat) : Int) ≤ 1)
      (Int.add_le_add_right (Int.mul_nonneg (by decide) (Int.natCast_nonneg c)) 1)
  have hhi : 2 * (c : Int) + 1 < ((2 ^ 63 : Nat) : Int) := by
    have h2 : 2 * (c : Int) ≤ 2 * (4611686018427387904 - 1) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt h.2) (by decide)
    exact Int.lt_of_le_of_lt (Int.add_le_add_right h2 1) (by decide)
  exact Int.bmod_eq_of_le hlo hhi

private theorem sb_rat_neg_eq_zero {x : Rat} (h : -x = 0) : x = 0 := by
  have h1 := congrArg Neg.neg h; rwa [Rat.neg_neg, Rat.neg_zero] at h1

private theorem sb_conserves_merge_prop {d0 d1 d2 r0 r1 r2 dl01 dl12 dl02 : Prop}
    (h1 : (d1 ∨ r1) ↔ (d0 ∨ r0 ∨ dl01))
    (h2 : (d2 ∨ r2) ↔ (False ∨ r1 ∨ dl12))
    (hd : dl02 ↔ dl01 ∨ dl12) :
    ((d1 ∨ d2) ∨ r2) ↔ (d0 ∨ r0 ∨ dl02) := by
  constructor
  · rintro ((hd1 | hd2) | hr2)
    · rcases h1.mp (Or.inl hd1) with h0 | hr0 | h01
      · exact Or.inl h0
      · exact Or.inr (Or.inl hr0)
      · exact Or.inr (Or.inr (hd.mpr (Or.inl h01)))
    · rcases h2.mp (Or.inl hd2) with hf | hr1 | h12
      · exact False.elim hf
      · rcases h1.mp (Or.inr hr1) with h0 | hr0 | h01
        · exact Or.inl h0
        · exact Or.inr (Or.inl hr0)
        · exact Or.inr (Or.inr (hd.mpr (Or.inl h01)))
      · exact Or.inr (Or.inr (hd.mpr (Or.inr h12)))
    · rcases h2.mp (Or.inr hr2) with hf | hr1 | h12
      · exact False.elim hf
      · rcases h1.mp (Or.inr hr1) with h0 | hr0 | h01
        · exact Or.inl h0
        · exact Or.inr (Or.inl hr0)
        · exact Or.inr (Or.inr (hd.mpr (Or.inl h01)))
      · exact Or.inr (Or.inr (hd.mpr (Or.inr h12)))
  · rintro (h0 | hr0 | h02)
    · rcases h1.mpr (Or.inl h0) with hd1 | hr1
      · exact Or.inl (Or.inl hd1)
      · rcases h2.mpr (Or.inr (Or.inl hr1)) with hd2 | hr2
        · exact Or.inl (Or.inr hd2)
        · exact Or.inr hr2
    · rcases h1.mpr (Or.inr (Or.inl hr0)) with hd1 | hr1
      · exact Or.inl (Or.inl hd1)
      · rcases h2.mpr (Or.inr (Or.inl hr1)) with hd2 | hr2
        · exact Or.inl (Or.inr hd2)
        · exact Or.inr hr2
    · rcases hd.mp h02 with h01 | h12
      · rcases h1.mpr (Or.inr (Or.inr h01)) with hd1 | hr1
        · exact Or.inl (Or.inl hd1)
        · rcases h2.mpr (Or.inr (Or.inl hr1)) with hd2 | hr2
          · exact Or.inl (Or.inr hd2)
          · exact Or.inr hr2
      · rcases h2.mpr (Or.inr (Or.inr h12)) with hd2 | hr2
        · exact Or.inl (Or.inr hd2)
        · exact Or.inr hr2

private theorem sb_fail_array_prop {dArr dHdr dBuf dTail dQ dEx rL rhs : Prop}
    (hc : (((dArr ∨ dTail) ∨ dQ ∨ dEx) ∨ rL) ↔ rhs)
    (ha : dArr ↔ dHdr ∨ dBuf) :
    (((dHdr ∨ dTail) ∨ dBuf ∨ dQ ∨ dEx) ∨ rL) ↔ rhs := by
  refine Iff.trans ?_ hc
  constructor
  · rintro (((hh | ht) | hb | hq | hex) | hr)
    · exact Or.inl (Or.inl (Or.inl (ha.mpr (Or.inl hh))))
    · exact Or.inl (Or.inl (Or.inr ht))
    · exact Or.inl (Or.inl (Or.inl (ha.mpr (Or.inr hb))))
    · exact Or.inl (Or.inr (Or.inl hq))
    · exact Or.inl (Or.inr (Or.inr hex))
    · exact Or.inr hr
  · rintro (((ha' | ht) | hq | hex) | hr)
    · rcases ha.mp ha' with hh | hb
      · exact Or.inl (Or.inl (Or.inl hh))
      · exact Or.inl (Or.inr (Or.inl hb))
    · exact Or.inl (Or.inl (Or.inr ht))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hq)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hex)))
    · exact Or.inr hr

private theorem sb_fail_init_prop
    {dSt dH0 dH1 dHt d0 d1 dQa dQb dQr dHr0 dBf0 dHr1 dBf1 r5 r0 dl : Prop}
    (hc : (((((d0 ∨ d1) ∨ dQa) ∨ dQb) ∨ dQr) ∨ r5) ↔ (False ∨ r0 ∨ dl))
    (hs : dSt ↔ dH0 ∨ dH1 ∨ dHt)
    (e0 : (dH0 ∨ d0) ↔ dHr0 ∨ dBf0)
    (e1 : (dH1 ∨ d1) ↔ dHr1 ∨ dBf1) :
    (((dHr0 ∨ dHr1 ∨ dHt) ∨ (dBf0 ∨ dBf1) ∨ (dQa ∨ dQb) ∨ dQr) ∨ r5) ↔ (dSt ∨ r0 ∨ dl) := by
  constructor
  · rintro (((hr0 | hr1 | ht) | (hb0 | hb1) | (hqa | hqb) | hqr) | hr5)
    · rcases e0.mpr (Or.inl hr0) with hh0 | hd0
      · exact Or.inl (hs.mpr (Or.inl hh0))
      · exact Or.inr
          ((hc.mp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hd0)))))).resolve_left False.elim)
    · rcases e1.mpr (Or.inl hr1) with hh1 | hd1
      · exact Or.inl (hs.mpr (Or.inr (Or.inl hh1)))
      · exact Or.inr
          ((hc.mp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hd1)))))).resolve_left False.elim)
    · exact Or.inl (hs.mpr (Or.inr (Or.inr ht)))
    · rcases e0.mpr (Or.inr hb0) with hh0 | hd0
      · exact Or.inl (hs.mpr (Or.inl hh0))
      · exact Or.inr
          ((hc.mp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hd0)))))).resolve_left False.elim)
    · rcases e1.mpr (Or.inr hb1) with hh1 | hd1
      · exact Or.inl (hs.mpr (Or.inr (Or.inl hh1)))
      · exact Or.inr
          ((hc.mp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hd1)))))).resolve_left False.elim)
    · exact Or.inr ((hc.mp (Or.inl (Or.inl (Or.inl (Or.inr hqa))))).resolve_left False.elim)
    · exact Or.inr ((hc.mp (Or.inl (Or.inl (Or.inr hqb)))).resolve_left False.elim)
    · exact Or.inr ((hc.mp (Or.inl (Or.inr hqr))).resolve_left False.elim)
    · exact Or.inr ((hc.mp (Or.inr hr5)).resolve_left False.elim)
  · rintro (hst | hrest)
    · rcases hs.mp hst with hh0 | hh1 | ht
      · rcases e0.mp (Or.inl hh0) with hr0 | hb0
        · exact Or.inl (Or.inl (Or.inl hr0))
        · exact Or.inl (Or.inr (Or.inl (Or.inl hb0)))
      · rcases e1.mp (Or.inl hh1) with hr1 | hb1
        · exact Or.inl (Or.inl (Or.inr (Or.inl hr1)))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hb1)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr ht)))
    · rcases hc.mpr (Or.inr hrest) with ((((hd0 | hd1) | hqa) | hqb) | hqr) | hr5
      · rcases e0.mp (Or.inr hd0) with hr0 | hb0
        · exact Or.inl (Or.inl (Or.inl hr0))
        · exact Or.inl (Or.inr (Or.inl (Or.inl hb0)))
      · rcases e1.mp (Or.inr hd1) with hr1 | hb1
        · exact Or.inl (Or.inl (Or.inr (Or.inl hr1)))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hb1)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl hqa))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr hqb))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr hqr)))
      · exact Or.inr hr5

private def SbAppendCopyBg (ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr hdQr : BitVec 64)
    (stN : PoolState) (arK : ArenaState) (P : FmpzPoly) (S : List FmpzPoly)
    (allocP cntN : Nat) (dArr dTail dQa dQb dP : BitVec 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  cell64 (qr + 8#64) hdQr ⋆ cell64 (qr + 24#64) (BitVec.ofNat 64 P.length) ⋆
  cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
  BiPool.At poolPtr stN ⋆ FlintArenaAt arenaPtr arK ⋆
  WithDom (FmpzPolyArrayAt stN sturmPtr S) dArr ⋆
  WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cntN))
    (P.length + 1 - cntN)) dTail ⋆
  WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
  WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
  WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R

private def SbCopyPolyBg (q hdQ : BitVec 64) (nQ pLen : Nat)
    (ctxPtr poolPtr arenaPtr sturmPtr pSfPtr : BitVec 64)
    (stL : PoolState) (arL : ArenaState) (P : FmpzPoly) (allocP cntN : Nat)
    (dTail dP : BitVec 64 → Prop) (QOther Qr R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (q + 8#64) hdQ ⋆ cell64 (q + 16#64) (BitVec.ofNat 64 nQ) ⋆
  cell64 (q + 24#64) (BitVec.ofNat 64 pLen) ⋆
  FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
  WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cntN))
    (pLen + 1 - cntN)) dTail ⋆
  QOther ⋆ Qr ⋆ WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R

public section

/-! ## Pure Mathematical & Arena Conservation Helpers -/

theorem sb_zPolyDeriv_props {P : FmpzPoly} (hnorm : zPolyIsNormal P) (h2 : 2 ≤ P.length) :
    zPolyIsNormal (zPolyDeriv P) ∧ zPolyDeriv P ≠ [] ∧ (zPolyDeriv P).length = P.length - 1 := by
  have hPpos : 0 < P.length := Nat.lt_of_lt_of_le (by decide) h2
  have hPne : P ≠ [] := List.ne_nil_of_length_pos hPpos
  have hdn : zPolyIsNormal (zPolyDeriv P) := by
    cases P with | nil => rfl | cons _ cs => exact zPolyIsNormal_normalise _
  have hlast : P.getD (P.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hnorm hPne
  have hsub2 : P.length - 2 + 1 = P.length - 1 := by
    have h1 : 1 ≤ P.length - 1 := Nat.le_sub_of_add_le h2
    rw [show P.length - 2 = (P.length - 1) - 1 from rfl, Nat.sub_add_cancel h1]
  have hget : (zPolyDeriv P).getD (P.length - 2) 0 ≠ 0 := by
    rw [zPolyDeriv_getD, hsub2]
    exact Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt h2))) hlast
  have hdne : zPolyDeriv P ≠ [] := by
    intro h0; rw [h0] at hget; simp at hget
  have hge : P.length - 1 ≤ (zPolyDeriv P).length := by
    by_cases hlt : P.length - 2 < (zPolyDeriv P).length
    · rw [← hsub2]; exact Nat.succ_le_of_lt hlt
    · exfalso; exact hget (list_getD_eq_zero_of_le (Nat.le_of_not_lt hlt))
  have hle : (zPolyDeriv P).length ≤ P.length - 1 := by
    cases hPc : P with
    | nil => rw [hPc] at h2; simp at h2
    | cons _ cs =>
      unfold zPolyDeriv
      have h1 := zPolyNormalise_length_le (zPolyDerivAux 1 cs)
      have h2' : ∀ (idx : Nat) (l : FmpzPoly), (zPolyDerivAux idx l).length = l.length := by
        intro idx l; induction l generalizing idx with
        | nil => rfl | cons _ _ ih => simp [zPolyDerivAux, ih]
      rw [h2'] at h1; simpa using h1
  exact ⟨hdn, hdne, Nat.le_antisymm hle hge⟩

theorem sb_qPolyNeg_getD (p : FmpqPoly) (i : Nat) :
    (qPolyNeg p).getD i 0 = -(p.getD i 0) := by
  unfold qPolyNeg
  rw [qPolyNormalise_getD]
  by_cases hi : i < p.length
  · have hm : i < (p.map fun x => -x).length := by simp [hi]
    rw [list_getD_lt hm, List.getElem_map, list_getD_lt hi]
  · have hle := Nat.le_of_not_lt hi
    rw [list_getD_eq_zero_of_le (by rw [List.length_map]; exact hle),
      list_getD_eq_zero_of_le hle]; rfl

theorem sb_qPolyNeg_length {Rp : FmpqPoly} (hnorm : qPolyIsNormal Rp) (hne : Rp ≠ []) :
    (qPolyNeg Rp).length = Rp.length := by
  unfold qPolyNeg
  have hmapN : qPolyIsNormal (Rp.map fun x => -x) := by
    cases hRc : Rp with
    | nil => exact absurd hRc hne
    | cons hd tl =>
      have hlast := qPolyIsNormal_last_ne_zero hnorm hne
      apply qPolyIsNormal_of_last_ne_zero; intro _
      have hltM : (List.map (fun x : Rat => -x) (hd :: tl)).length - 1 <
          (List.map (fun x : Rat => -x) (hd :: tl)).length := by simp
      have hltR : (hd :: tl).length - 1 < (hd :: tl).length := by simp
      rw [list_getD_lt hltM]
      simp only [List.length_map, List.getElem_map]
      rw [← list_getD_lt (d := (0 : Rat)) hltR, ← hRc]
      exact fun h0 => hlast (sb_rat_neg_eq_zero h0)
  rw [← hmapN, List.length_map]

theorem sb_sturm_step_math {prev curr : FmpzPoly}
    (_hprevN : zPolyIsNormal prev) (hcurrN : zPolyIsNormal curr) (hcurrNe : curr ≠ [])
    {Qp Rp : FmpqPoly} (hdiv : qPolyDivremSpec Qp Rp (qPolyOfZPoly prev 1) (qPolyOfZPoly curr 1))
    (hRpNe : Rp ≠ []) {cs : FmpzPoly} {den : Nat} (hdenPos : 0 < den)
    (hcsN : zPolyIsNormal cs) (hRnEq : qPolyNeg Rp = qPolyOfZPoly cs den)
    {Snew : FmpzPoly} {cNat : Nat} (hcPos : 0 < cNat) (hSnewN : zPolyIsNormal Snew)
    (hscale : zPolyScale (cNat : Int) Snew = cs) :
    Snew ≠ [] ∧ Snew.length < curr.length ∧
    ∃ c : Rat, 0 < c ∧
      qPolyOfZPoly prev 1 =
        qPolySub (qPolyMul Qp (qPolyOfZPoly curr 1)) (qPolyScale c (qPolyOfZPoly Snew 1)) := by
  let _ := hcurrNe
  obtain ⟨_, _, hRpNorm, hdegLt, hadd⟩ := hdiv
  have hcurrQNorm : qPolyNormalise (qPolyOfZPoly curr 1) = qPolyOfZPoly curr 1 :=
    (qPolyOfZPoly_isNormal curr 1).symm
  have hprevQNorm : qPolyNormalise (qPolyOfZPoly prev 1) = qPolyOfZPoly prev 1 :=
    (qPolyOfZPoly_isNormal prev 1).symm
  rw [hcurrQNorm] at hdegLt hadd
  rw [hprevQNorm] at hadd
  have hRpLt : Rp.length < curr.length := by
    rw [qPolyOfZPoly_length hcurrN (by decide)] at hdegLt
    rcases hdegLt with h0 | hlt
    · exact absurd h0 hRpNe
    · exact hlt
  have hnegLen : (qPolyNeg Rp).length = Rp.length := sb_qPolyNeg_length hRpNorm hRpNe
  have hcsLen : cs.length = Rp.length := by
    have h1 := congrArg List.length hRnEq
    rw [hnegLen, qPolyOfZPoly_length hcsN hdenPos] at h1; exact h1.symm
  have hcsNe : cs ≠ [] :=
    List.ne_nil_of_length_pos (by rw [hcsLen]; exact List.length_pos_iff.mpr hRpNe)
  have hSnewNe : Snew ≠ [] := by
    intro h0; rw [h0] at hscale
    have : zPolyScale (cNat : Int) [] = [] := rfl
    rw [this] at hscale; exact hcsNe hscale.symm
  have hSnewLen : Snew.length = cs.length := by
    have hcnz : ((cNat : Int)) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hcPos)
    have h1 : zPolyScale (cNat : Int) Snew = zPolyMul [(cNat : Int)] Snew :=
      zPolyScale_eq_mul_const _ _
    have hcN : zPolyIsNormal [(cNat : Int)] :=
      zPolyIsNormal_of_last_ne_zero (Or.inr (by simpa using hcnz))
    have hml := (zPolyMul_lead_length hcN hSnewN (by simp) hSnewNe).1
    rw [← h1, hscale] at hml; simpa [Nat.add_comm] using hml.symm
  have hratioPos : (0 : Rat) < (cNat : Rat) / (den : Rat) := by
    have h1 : (0 : Rat) < (cNat : Rat) := Rat.natCast_pos.mpr hcPos
    have h2 : (0 : Rat) < (den : Rat) := Rat.natCast_pos.mpr hdenPos
    have h3 : (0 : Rat) < ((den : Rat))⁻¹ := Rat.inv_pos.mpr h2
    rw [Rat.div_def]; exact Rat.mul_pos h1 h3
  refine ⟨hSnewNe, hSnewLen.symm ▸ hcsLen.symm ▸ hRpLt, (cNat : Rat) / (den : Rat), hratioPos, ?_⟩
  apply qPoly_eq_of_normal_getD (qPolyOfZPoly_isNormal prev 1) (qPolyIsNormal_sub _ _)
  intro i
  rw [hadd, qPolyAdd_getD]; unfold qPolySub
  rw [qPolyAdd_getD, sb_qPolyNeg_getD, qPolyScale_getD, qPolyOfZPoly_getD]
  have h1 : (qPolyNeg Rp).getD i 0 = (qPolyOfZPoly cs den).getD i 0 :=
    congrArg (fun p => p.getD i 0) hRnEq
  rw [sb_qPolyNeg_getD, qPolyOfZPoly_getD] at h1
  have h2 : cs.getD i 0 = (cNat : Int) * Snew.getD i 0 := by
    have := congrArg (fun p => p.getD i 0) hscale
    rw [zPolyScale_getD] at this; exact this.symm
  rw [h2, Rat.intCast_mul, rat_intCast_natCast] at h1
  have hinv1 : (1 : Rat)⁻¹ = 1 := by
    rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel _ (by decide)]
  have h3 : Rp.getD i 0 = -(((cNat : Rat) / (den : Rat)) * ((Snew.getD i 0 : Rat) / 1)) := by
    have h1' := congrArg Neg.neg h1
    rw [Rat.neg_neg] at h1'
    rw [h1', Rat.div_def, Rat.div_def, Rat.div_def, hinv1, Rat.mul_one,
      Rat.mul_assoc (cNat : Rat), Rat.mul_comm (Snew.getD i 0 : Rat), ← Rat.mul_assoc]
  rw [h3, (by decide : ((1 : Nat) : Rat) = 1)]

theorem sb_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump, Nat.add_sub_cancel_left]
  change (d k ∨ ar0.retired k) ↔ (False ∨ ar0.retired k ∨ ar0.Delta (ar0.bump al) k)
  rw [false_or, hd k, ← hdel, or_comm]

theorem sb_conserves_merge {ar0 ar1 ar2 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (h12 : ar0.Extends ar1) (h23 : ar1.Extends ar2)
    (hc1 : ar0.Conserves ar1 d0 d1)
    (hc2 : ar1.Conserves ar2 (fun _ => False) d2) :
    ar0.Conserves ar2 d0 (fun k => d1 k ∨ d2 k) := by
  intro k
  have hcap2 : ar2.top < 2 ^ 58 := Nat.lt_of_le_of_lt hwf2.1 hwf2.2.1
  have hd : ar0.Delta ar2 k ↔ ar0.Delta ar1 k ∨ ar1.Delta ar2 k := by
    unfold ArenaState.Delta
    have hbuf1 : ar1.bufPtr = ar0.bufPtr := h12.1
    have htop1 : ar0.top ≤ ar1.top := h12.2.2.1
    have htop2 : ar1.top ≤ ar2.top := h23.2.2.1
    rw [hbuf1]
    have hsum : ar2.top - ar0.top = (ar1.top - ar0.top) + (ar2.top - ar1.top) := by
      have h : ar0.top + (ar2.top - ar0.top) =
          ar0.top + ((ar1.top - ar0.top) + (ar2.top - ar1.top)) := by
        rw [Nat.add_sub_of_le (Nat.le_trans htop1 htop2), ← Nat.add_assoc,
          Nat.add_sub_of_le htop1, Nat.add_sub_of_le htop2]
      exact Nat.add_left_cancel h
    have hfit : (ar1.top - ar0.top) + (ar2.top - ar1.top) ≤ 2 ^ 64 :=
      hsum ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt (fk_lt64_58 hcap2))
    rw [hsum, inRange_add_iff hfit]
    have hadd : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (ar1.top - ar0.top) =
        ar0.bufPtr + BitVec.ofNat 64 ar1.top := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le htop1]
    rw [hadd]
  exact sb_conserves_merge_prop (hc1 k) (hc2 k) hd

theorem sb_conserves_absorb {ar ar1 : ArenaState} {d0 d1 dDrop : BitVec 64 → Prop}
    (hC : ar.Conserves ar1 d0 (fun k => d1 k ∨ dDrop k)) :
    ar.Conserves { ar1 with retired := fun k => ar1.retired k ∨ dDrop k } d0 d1 := by
  intro k; have hc := hC k; unfold ArenaState.Delta at hc ⊢; dsimp only at hc ⊢
  refine Iff.trans ?_ hc
  exact ⟨fun h => match h with
    | Or.inl h1 => Or.inl (Or.inl h1)
    | Or.inr (Or.inl hr) => Or.inr hr
    | Or.inr (Or.inr hd) => Or.inl (Or.inr hd),
   fun h => match h with
    | Or.inl (Or.inl h1) => Or.inl h1
    | Or.inl (Or.inr hd) => Or.inr (Or.inr hd)
    | Or.inr hr => Or.inr (Or.inl hr)⟩

theorem sb_conserves_rhs_iff {ar0 ar1 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hc : ar0.Conserves ar1 d0 d1) (hiff : ∀ k, d1 k ↔ d2 k) :
    ar0.Conserves ar1 d0 d2 := fun k => by rw [← hiff k]; exact hc k

theorem sb_absorb_memDom {ctxPtr poolPtr arenaPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {dDrop : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ MemDom dDrop ⋆ R) m) :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st
      { ar with retired := fun k => ar.retired k ∨ dDrop k } ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have h1 :=
    arena_absorb_memDom (fperm% hm : (FlintArenaAt arenaPtr ar ⋆ MemDom dDrop ⋆ _) m)
  fperm h1

theorem sb_withDom_sep_extract {P Q : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (P ⋆ Q) d ⋆ R) m) :
    ∃ d1 d2 : BitVec 64 → Prop, (∀ k, d k ↔ d1 k ∨ d2 k) ∧
      (WithDom P d1 ⋆ WithDom Q d2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hPQ, hdom⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨ma, mb, huab, hdab, hP, hQ⟩ := sep_iff.mp hPQ
  refine ⟨fun k => k ∈ ma, fun k => k ∈ mb, fun k => by
    rw [← hdom k, ← huab, union_eq, mem_union_iff], ?_⟩
  have h1 : ((WithDom P (fun k => k ∈ ma) ⋆ WithDom Q (fun k => k ∈ mb)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, huab, hdab, ⟨hP, fun _ => Iff.rfl⟩, ⟨hQ, fun _ => Iff.rfl⟩⟩, hR⟩
  fperm h1

theorem sb_withDom_sep_pack {P Q : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom P d1 ⋆ WithDom Q d2 ⋆ R) m) :
    (WithDom (P ⋆ Q) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h0 : ((WithDom P d1 ⋆ WithDom Q d2) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h12, hR⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, huab, hdab, ⟨hP, hda⟩, ⟨hQ, hdb⟩⟩ := sep_iff.mp h12
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨sep_iff.mpr ⟨ma, mb, huab, hdab, hP, hQ⟩, fun k => ?_⟩, hR⟩
  rw [← huab, union_eq, mem_union_iff, hda k, hdb k]

theorem sb_hdrSlotsAt_merge {p : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (hm : (FmpzPolyHdrSlotsAt p n1 ⋆ FmpzPolyHdrSlotsAt (p + BitVec.ofNat 64 (24 * n1)) n2) m) :
    FmpzPolyHdrSlotsAt p (n1 + n2) m := by
  induction n1 generalizing p m with
  | zero =>
    rw [show 24 * 0 = 0 by decide, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm
    change (emp ⋆ FmpzPolyHdrSlotsAt p n2) m at hm
    rw [Nat.zero_add]; fperm hm
  | succ n1 ih =>
    rw [Nat.succ_add]
    have hstep : p + 24#64 + BitVec.ofNat 64 (24 * n1) = p + BitVec.ofNat 64 (24 * (n1 + 1)) := by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [← hstep] at hm
    change ((FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) n1) ⋆
        FmpzPolyHdrSlotsAt (p + 24#64 + BitVec.ofNat 64 (24 * n1)) n2) m at hm
    have h0 : (FmpzPolyHdrSlot p ⋆
        (FmpzPolyHdrSlotsAt (p + 24#64) n1 ⋆
         FmpzPolyHdrSlotsAt (p + 24#64 + BitVec.ofNat 64 (24 * n1)) n2)) m := fperm% hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, ih h2⟩

theorem sb_hdrSlotsAt_withDom_merge {p : BitVec 64} {n1 n2 : Nat}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyHdrSlotsAt p n1) d1 ⋆
      WithDom (FmpzPolyHdrSlotsAt (p + BitVec.ofNat 64 (24 * n1)) n2) d2 ⋆ R) m) :
    (WithDom (FmpzPolyHdrSlotsAt p (n1 + n2)) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have hp := sb_withDom_sep_pack hm
  obtain ⟨m1, m2, hu, hd, ⟨hS, hdom⟩, hR⟩ := sep_iff.mp hp
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨sb_hdrSlotsAt_merge hS, hdom⟩, hR⟩

theorem sb_hdrSlot_to_hdrSlotsAt1 {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyHdrSlot p) d ⋆ R) m) :
    (WithDom (FmpzPolyHdrSlotsAt p 1) d ⋆ R) m := by
  refine sep_mono (P := WithDom (FmpzPolyHdrSlot p) d)
    (P' := WithDom (FmpzPolyHdrSlotsAt p 1) d) (fun m1 ⟨h1, hd⟩ => ⟨?_, hd⟩) hm
  change (FmpzPolyHdrSlot p ⋆ emp) m1; fperm h1

theorem sb_hdrSlot_unpack {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyHdrSlot p) d ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64, (∀ k, d k ↔ inRange p 24 k) ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨w0, w1, w2, hsep⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have hArr : array64 p [w0, w1, w2] m1 := by dsimp only [array64, array]; fperm! hsep
  have hReg : region p 24 m1 := by simpa using array64_to_region (by simp) hArr
  have hEq : ∀ k, d k ↔ inRange p 24 k := fun k => by
    rw [← hdom k, region_to_memDom (by decide) hReg k]
  have h12 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩
  exact ⟨w0, w1, w2, hEq, fperm% h12⟩

theorem sb_region_to_array64_sep (n : Nat) (p : BitVec 64) (hlt : n < 2 ^ 58)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := n) (fk_mul8_le64 hlt) h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩⟩

theorem sb_hdrSlot_pack_slotCap {p cPtr : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {dH : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ws.length = n) (hlt : n < 2 ^ 58) (hdH : ∀ k, dH k ↔ inRange p 24 k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p n) (fun k => dH k ∨ inRange cPtr (8 * n) k) ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n)) ⋆ array64 cPtr ws) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 24 mH := by
    have ha : array64 p [cPtr, 0#64, BitVec.ofNat 64 n] mH := by
      dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * n) mA := by
    simpa [hlen] using array64_to_region (hlen.symm ▸ fk_mul8_le64 hlt) hA
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n)) ⋆ array64 cPtr ws) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hSlot : FmpzPolySlotCap p n m1 :=
    ⟨0, ws, hlen, cPtr, Nat.zero_le _, hlen.symm ▸ hlt, by rw [hlen]; fperm hSep1⟩
  have hDom : MemDom (fun k => dH k ∨ inRange cPtr (8 * n) k) m1 := fun k => by
    dsimp only
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (fk_mul8_le64 hlt) hAreg k, hdH k]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hSlot, hDom⟩, hR⟩

theorem sb_fmpzPoly_ne_of_sep {st : PoolState} {p q : BitVec 64} {P : FmpzPoly}
    {allocP allocQ : Nat} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p allocP) d1 ⋆ WithDom (FmpzPolyAtCap st q P allocQ) d2 ⋆
      R) m) :
    p ≠ q := by
  intro heq; subst heq
  have h1 := withDom_elim (fperm% hm : (WithDom (FmpzPolySlotCap p allocP) d1 ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, c1, _, _, hsep1⟩, hR1⟩ := sep_iff.mp h1
  have h2 :=
    withDom_elim (fperm% hR1 : (WithDom (FmpzPolyAtCap st p P allocQ) d2 ⋆ _) m2)
  obtain ⟨m2a, m2b, hu2, hd2, ⟨_, c2, _, _, _, _, _, _, hsep2⟩, hR2⟩ := sep_iff.mp h2
  have hmFlat : ((cell64 p c1 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ array64 c1 _) ⋆
      ((cell64 p c2 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ array64 c2 _) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep1, sep_iff.mpr ⟨m2a, m2b, hu2, hd2, hsep2, hR2⟩⟩
  exact cell64_sep_ne (fperm% hmFlat : (cell64 p c1 ⋆ cell64 p c2 ⋆ _) m) rfl

theorem sb_fmpqPolySlotCap_withDom_unpack {p : BitVec 64} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) d ⋆ R) m) :
    ∃ (cPtr hd : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ ws.length ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
      (∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdM, ⟨⟨cPtr, hd, n, ws, hle, hlen, hlt, hsep⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) m1 := fperm% hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mH := by
      dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    simpa [hlen] using array64_to_region (hlen.symm ▸ fk_mul8_le64 hlt) hA
  have hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHreg k, region_to_memDom (fk_mul8_le64 hlt) hAreg k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdM, hsep, hR⟩
  exact ⟨cPtr, hd, n, ws, hle, hlen, hlt, hdEq, fperm% hflat⟩

theorem sb_fmpqPolySlotCap_withDom_pack {p cPtr hd : BitVec 64} {n alloc : Nat}
    {ws : List (BitVec 64)} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) d ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hdM, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mH := by
      dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    simpa [hlen] using array64_to_region (hlen.symm ▸ fk_mul8_le64 hlt) hA
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hSlot : FmpqPolySlotCap p alloc m1 :=
    ⟨cPtr, hd, n, ws, hle, hlen, hlt, fperm% hSep1⟩
  have hDom : MemDom d m1 := fun k => by
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (fk_mul8_le64 hlt) hAreg k, ← hdEq k]
  exact sep_iff.mpr ⟨m1, m2, hu, hdM, ⟨hSlot, hDom⟩, hR⟩

theorem sb_pack_polyCtx {ctxPtr poolPtr arenaPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; fperm hm

theorem sb_fmpqPolyAtCap_withDom_pack_den1 {st : PoolState} {p cPtr : BitVec 64}
    {cs : FmpzPoly} {hs tail : List (BitVec 64)} {alloc : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnorm : zPolyIsNormal cs) (hhs : hs.length = cs.length) (hal : hs.length + tail.length = alloc)
    (hlt : alloc < 2 ^ 58) (hden : BigIntListDenotes st hs cs)
    (hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st p (qPolyOfZPoly cs 1) alloc) d ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    fperm hm
  obtain ⟨m1, m2, hu, hdM, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, 3#64, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 alloc] mH := by
      dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    have hlen : (hs ++ tail).length = alloc := by simp [hal]
    simpa [hlen] using array64_to_region (hlen.symm ▸ fk_mul8_le64 hlt) hA
  have h1Den : BigInt.Denotes st 3#64 (1 : Int) :=
    Or.inl ⟨sb_inline_one, by unfold encodeInline; decide⟩
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hAt : FmpqPolyAtCap st p (qPolyOfZPoly cs 1) alloc m1 :=
    ⟨cs, 1, by decide, hnorm, fun _ => rfl, fun _ => Nat.gcd_one_right _, rfl,
      ⟨cPtr, 3#64, hs, tail, by decide, hhs, hal, hlt, hden, h1Den, fperm% hSep1⟩⟩
  have hDom : MemDom d m1 := fun k => by
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (fk_mul8_le64 hlt) hAreg k, ← hdEq k]
  exact sep_iff.mpr ⟨m1, m2, hu, hdM, ⟨hAt, hDom⟩, hR⟩

theorem sb_fmpqPolyAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) d ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr hd : BitVec 64) (hs tail : List (BitVec 64)),
      0 < den ∧ zPolyIsNormal cs ∧ P = qPolyOfZPoly cs den ∧
      hs.length = cs.length ∧ hs.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs cs ∧
      (∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdM, ⟨⟨cs, den, hdenPos, hnorm, _, _, hPeq,
      ⟨cPtr, hd, hs, tail, _, hhs, hal, hlt, hden, _, hsep⟩⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
    cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) m1 := by
    fperm hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 alloc] mH := by
      dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    have hlen : (hs ++ tail).length = alloc := by simp [hal]
    simpa [hlen] using array64_to_region (hlen.symm ▸ fk_mul8_le64 hlt) hA
  have hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHreg k, region_to_memDom (fk_mul8_le64 hlt) hAreg k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdM, hsep, hR⟩
  exact ⟨cs, den, cPtr, hd, hs, tail, hdenPos, hnorm, hPeq, hhs, hal, hlt, hden, hdEq,
    fperm% hflat⟩

theorem sb_fmpqPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolySlotCap p alloc m := by
  obtain ⟨cs, _, _, _, _, _, _, ⟨cPtr, hd, hs, tail, _, hhs, hal, hlt, _, _, hsep⟩⟩ := hm
  exact ⟨cPtr, hd, cs.length, hs ++ tail,
    by rw [List.length_append, ← hhs]; exact Nat.le_add_right _ _, by simp [hal], hlt, hsep⟩

private theorem sb_qPoly_wd_to_slot {st : PoolState} {p : BitVec 64} {Q : FmpqPoly} {cap : Nat}
    {d : BitVec 64 → Prop} {m : Mem 64}
    (h : WithDom (FmpqPolyAtCap st p Q cap) d m) :
    WithDom (FmpqPolySlotCap p cap) d m := ⟨sb_fmpqPolyAtCap_to_slotCap h.1, h.2⟩

theorem sb_fmpzPolyAt_weaken_hdr {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyAt st p P m) :
    ∃ dBuf : BitVec 64 → Prop, (WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆ MemDom dBuf) m := by
  obtain ⟨_, cPtr, hs, tail, _, hlt, _, hmem⟩ := hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length))) ⋆
      array64 cPtr (hs ++ tail)) m := fperm% hmem
  obtain ⟨mH, mA, hu, hd, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 P.length,
        BitVec.ofNat 64 (hs.length + tail.length)] mH := by dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * (hs.length + tail.length)) mA := by
    have hlen : (hs ++ tail).length = hs.length + tail.length := List.length_append
    simpa [hlen] using array64_to_region (hlen.symm ▸ fk_mul8_le64 hlt) hA
  exact ⟨inRange cPtr (8 * (hs.length + tail.length)),
    sep_iff.mpr ⟨mH, mA, hu, hd,
      ⟨q_region24_to_fmpzPolyHdrSlot hHreg, region_to_memDom (by decide) hHreg⟩,
      region_to_memDom (fk_mul8_le64 hlt) hAreg⟩⟩

theorem sb_fmpzPolyArrayAt_weaken_hdr {st : PoolState} :
    ∀ (S : List FmpzPoly) (p : BitVec 64) {m : Mem 64},
      FmpzPolyArrayAt st p S m →
      ∃ dHdr dBuf : BitVec 64 → Prop,
        (WithDom (FmpzPolyHdrSlotsAt p S.length) dHdr ⋆ MemDom dBuf) m
  | [], p, m, hm => by
    refine ⟨fun _ => False, fun _ => False, ?_⟩
    rw [show ([] : List FmpzPoly).length = 0 from rfl]
    unfold FmpzPolyArrayAt at hm
    have hmEmp : m = ∅ := emp_iff.mp hm
    have h0 : (WithDom (FmpzPolyHdrSlotsAt p 0) (fun _ => False) ⋆ MemDom (fun _ => False)) m := by
      rw [memDom_empty]
      have hw : WithDom (FmpzPolyHdrSlotsAt p 0) (fun _ => False) m :=
        ⟨hm, fun k => by
          rw [hmEmp]; exact ⟨fun h => absurd h (Std.ExtHashMap.not_mem_empty), False.elim⟩⟩
      fperm hw
    exact h0
  | P :: rest, p, m, hm => by
    unfold FmpzPolyArrayAt at hm
    obtain ⟨m1, m2, hu, hd, hP, hR⟩ := sep_iff.mp hm
    obtain ⟨dBuf1, h1⟩ := sb_fmpzPolyAt_weaken_hdr hP
    obtain ⟨dHdr2, dBuf2, h2⟩ := sb_fmpzPolyArrayAt_weaken_hdr rest (p + 24#64) hR
    have h12 : ((WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆ MemDom dBuf1) ⋆
        (WithDom (FmpzPolyHdrSlotsAt (p + 24#64) rest.length) dHdr2 ⋆ MemDom dBuf2)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
    have hP2 := sb_withDom_sep_pack (fperm% h12 :
      (WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆
       WithDom (FmpzPolyHdrSlotsAt (p + 24#64) rest.length) dHdr2 ⋆ _) m)
    have hM2 := memDom_merge (fperm% hP2 : (MemDom dBuf1 ⋆ MemDom dBuf2 ⋆ _) m)
    refine ⟨fun k => inRange p 24 k ∨ dHdr2 k, fun k => dBuf1 k ∨ dBuf2 k, ?_⟩
    have hEq : FmpzPolyHdrSlotsAt p (P :: rest).length =
        (FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) rest.length) := rfl
    rw [hEq]; fperm hM2

theorem sb_fmpzPolyArrayAt_withDom_weaken_hdr {st : PoolState} {p : BitVec 64}
    {S : List FmpzPoly} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyArrayAt st p S) d ⋆ R) m) :
    ∃ dHdr dBuf : BitVec 64 → Prop,
      (∀ k, d k ↔ dHdr k ∨ dBuf k) ∧
      (WithDom (FmpzPolyHdrSlotsAt p S.length) dHdr ⋆ MemDom dBuf ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hArr, hdom⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨dHdr, dBuf, hW⟩ := sb_fmpzPolyArrayAt_weaken_hdr S p hArr
  obtain ⟨ma, mb, huab, hdab, ⟨_, hda⟩, hdb⟩ := sep_iff.mp hW
  refine ⟨dHdr, dBuf, fun k => by
    rw [← hdom k, ← huab, union_eq, mem_union_iff, hda k, hdb k], ?_⟩
  have h1 : ((WithDom (FmpzPolyHdrSlotsAt p S.length) dHdr ⋆ MemDom dBuf) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩
  fperm h1

theorem sb_fmpzPolySlotCap_weaken_hdr {p : BitVec 64} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p alloc) d ⋆ R) m) :
    ∃ dHdr dBuf : BitVec 64 → Prop,
      (∀ k, d k ↔ dHdr k ∨ dBuf k) ∧
      (WithDom (FmpzPolyHdrSlot p) dHdr ⋆ MemDom dBuf ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨n, ws, hlen, cPtr, _, hlt, hmem⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := by
    fperm hmem
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mH := by
      dsimp only [array64, array]; fperm! hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * ws.length) mA := array64_to_region (fk_mul8_le64 hlt) hA
  refine ⟨inRange p 24, inRange cPtr (8 * ws.length), fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (fk_mul8_le64 hlt) hAreg k], ?_⟩
  have hW : (WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆
      MemDom (inRange cPtr (8 * ws.length))) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA,
      ⟨q_region24_to_fmpzPolyHdrSlot hHreg, region_to_memDom (by decide) hHreg⟩,
      region_to_memDom (fk_mul8_le64 hlt) hAreg⟩
  have h2 : ((WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆
      MemDom (inRange cPtr (8 * ws.length))) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩
  fperm h2

theorem sb_fail_with_array {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr : BitVec 64}
    {st stL : PoolState} {ar arL : ArenaState} {P : FmpzPoly} {S : List FmpzPoly}
    {allocP : Nat} {dSturm dP dArr dTail dQa dQb dQr dExtra : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]}
    (hSlen : S.length ≤ P.length + 1) (hwfL : stL.Wf) (hExtL : st.Extends stL)
    (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hConsL : ar.Conserves arL dSturm
      (fun k => (dArr k ∨ dTail k) ∨ (dQa k ∨ dQb k ∨ dQr k) ∨ dExtra k))
    (hmL : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
      WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * S.length))
        (P.length + 1 - S.length)) dTail ⋆
      MemDom dQa ⋆ MemDom dQb ⋆ MemDom dQr ⋆ MemDom dExtra ⋆
      WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL)
    (hQ : ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dSturm' : BitVec 64 → Prop)
      (m' : Mem 64), st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
        WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 → ∀ sturmPolys : List FmpzPoly,
        sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length → IsSturmChain sturmPolys P →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
           FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
             (P.length + 1 - cnt.toNat)) dSturm' ⋆
         WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')) :
    Q (0#64, ()) mL := by
  obtain ⟨dHdrS, dBufS, hdArrEq, hm1⟩ := sb_fmpzPolyArrayAt_withDom_weaken_hdr
    (fperm% hmL : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mL)
  have hM := sb_hdrSlotsAt_withDom_merge (fperm% hm1 :
    (WithDom (FmpzPolyHdrSlotsAt sturmPtr S.length) dHdrS ⋆
     WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * S.length))
       (P.length + 1 - S.length)) dTail ⋆ _) mL)
  rw [sb_sub_add_cancel hSlen] at hM
  have hD1 := memDom_merge (fperm% hM : (MemDom dQb ⋆ MemDom dQr ⋆ _) mL)
  have hD2 := memDom_merge (fperm% hD1 :
    (MemDom dQa ⋆ MemDom (fun k => dQb k ∨ dQr k) ⋆ _) mL)
  have hD3 := memDom_merge (fperm% hD2 :
    (MemDom (fun k => dQa k ∨ dQb k ∨ dQr k) ⋆ MemDom dExtra ⋆ _) mL)
  have hD4 := memDom_merge (fperm% hD3 :
    (MemDom dBufS ⋆ MemDom (fun k => (dQa k ∨ dQb k ∨ dQr k) ∨ dExtra k) ⋆ _) mL)
  let dDrop : BitVec 64 → Prop := fun k => dBufS k ∨ (dQa k ∨ dQb k ∨ dQr k) ∨ dExtra k
  have hAbs := sb_absorb_memDom (fperm% hD4 :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ MemDom dDrop ⋆ _) mL)
  have hConsF : ar.Conserves { arL with retired := fun k => arL.retired k ∨ dDrop k }
      dSturm (fun k => dHdrS k ∨ dTail k) :=
    sb_conserves_absorb (fun k => sb_fail_array_prop (hConsL k) (hdArrEq k))
  have hExtF : ar.Extends { arL with retired := fun k => arL.retired k ∨ dDrop k } :=
    ⟨hExtArL.1, hExtArL.2.1, hExtArL.2.2.1, fun k hk => Or.inl (hExtArL.2.2.2 k hk)⟩
  exact (hQ 0#64 stL { arL with retired := fun k => arL.retired k ∨ dDrop k }
      (fun k => dHdrS k ∨ dTail k) mL hwfL hExtL harL hExtF hConsF).1 rfl
    (fperm% hAbs)

theorem sb_finish_sturm {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr : BitVec 64}
    {st stL : PoolState} {ar arL : ArenaState} {P : FmpzPoly} {S : List FmpzPoly}
    {allocP : Nat} {dSturm dP dArr dTail dQa dQb dQr : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]} {cnt : BitVec 64}
    (hcntNz : cnt ≠ 0#64) (hSlen : S.length = cnt.toNat) (hcntLe : cnt.toNat ≤ P.length)
    (hChain : IsSturmChain S P)
    (hwfL : stL.Wf) (hExtL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hConsL : ar.Conserves arL dSturm (fun k => (dArr k ∨ dTail k) ∨ dQa k ∨ dQb k ∨ dQr k))
    (hmL : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
      WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
        (P.length + 1 - cnt.toNat)) dTail ⋆
      MemDom dQa ⋆ MemDom dQb ⋆ MemDom dQr ⋆
      WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL)
    (hQ : ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dSturm' : BitVec 64 → Prop)
      (m' : Mem 64), st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
        WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 → ∀ sturmPolys : List FmpzPoly,
        sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length → IsSturmChain sturmPolys P →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
           FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
             (P.length + 1 - cnt.toNat)) dSturm' ⋆
         WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')) :
    Q (cnt, ()) mL := by
  have hPack := sb_withDom_sep_pack (fperm% hmL :
    (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
     WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
       (P.length + 1 - cnt.toNat)) dTail ⋆ _) mL)
  have hD1 := memDom_merge (fperm% hPack : (MemDom dQb ⋆ MemDom dQr ⋆ _) mL)
  have hD2 := memDom_merge (fperm% hD1 :
    (MemDom dQa ⋆ MemDom (fun k => dQb k ∨ dQr k) ⋆ _) mL)
  let dDrop : BitVec 64 → Prop := fun k => dQa k ∨ dQb k ∨ dQr k
  have hAbs := sb_absorb_memDom (fperm% hD2 :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ MemDom dDrop ⋆ _) mL)
  have hConsF : ar.Conserves { arL with retired := fun k => arL.retired k ∨ dDrop k }
      dSturm (fun k => dArr k ∨ dTail k) := sb_conserves_absorb hConsL
  have hExtF : ar.Extends { arL with retired := fun k => arL.retired k ∨ dDrop k } :=
    ⟨hExtArL.1, hExtArL.2.1, hExtArL.2.2.1, fun k hk => Or.inl (hExtArL.2.2.2 k hk)⟩
  exact (hQ cnt stL { arL with retired := fun k => arL.retired k ∨ dDrop k }
      (fun k => dArr k ∨ dTail k) mL hwfL hExtL harL hExtF hConsF).2
    hcntNz S hSlen hcntLe hChain (fperm% hAbs)

theorem sb_fmpqPoly_rem_call {rs : List Ty} {Γ : Env}
    (hQRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    {ctxPtr poolPtr arenaPtr qr qa qb : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpqPoly} {alloc : Nat} {dQr dQa dQb : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hqrNe : qr ≠ 0#64) (hAle : A.length ≤ alloc)
    (hBle : B.length ≤ alloc)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpqPolySlotCap qr alloc) dQr ⋆
      WithDom (FmpqPolyAtCap st qa A alloc) dQa ⋆
      WithDom (FmpqPolyAtCap st qb B alloc) dQb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rp : FmpqPoly, (∃ Qp : FmpqPoly, qPolyDivremSpec Qp Rp A B) →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpqPolyAtCap st' qr Rp alloc) dQr ⋆
         WithDom (FmpqPolyAtCap st' qa A alloc) dQa ⋆
         WithDom (FmpqPolyAtCap st' qb B alloc) dQb ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpqPolySlotCap qr alloc) dQr ⋆
         WithDom (FmpqPolyAtCap st' qa A alloc) dQa ⋆
         WithDom (FmpqPolyAtCap st' qb B alloc) dQb ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_rem"
      (Arg.var ctxPtr, Arg.var qr, Arg.var qa, Arg.var qb, ()) k) m := by
  have hneed : (if A.length < B.length then A.length else B.length - 1) ≤ alloc := by
    split
    · exact hAle
    · exact Nat.le_trans (Nat.sub_le B.length 1) hBle
  refine wp_call_spec hQRem ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, B, alloc, alloc, alloc, dQr, dQa, dQb, R,
    hwf, har, hqrNe, hm, fun rc st' ar' alloc' dQr' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl Rp hdiv hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hneed
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl Rp hdiv hm'
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hneed
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl hm'

theorem sb_fmpqPoly_neg_inplace_call {rs : List Ty} {Γ : Env}
    (hQNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    {ctxPtr poolPtr arenaPtr qr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpqPoly} {alloc : Nat} {dQr : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hAle : A.length ≤ alloc)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpqPolyAtCap st qr A alloc) dQr ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpqPolyAtCap st' qr (qPolyNeg A) alloc) dQr ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpqPolySlotCap qr alloc) dQr ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_neg"
      (Arg.var ctxPtr, Arg.var qr, Arg.var qr, ()) k) m := by
  refine wp_call_spec hQNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, alloc, alloc, dQr, dQr, R, hwf, har,
    by unfold FmpqPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm,
    fun rc st' ar' alloc' dQr' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hAle
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (fperm% hm')
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hAle
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (fperm% hm')

theorem sb_scalar_div_inplace_call {rs : List Ty} {Γ : Env}
    (hDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec)
    {ctxPtr poolPtr arenaPtr pPtr cH : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {c : Int} {alloc : Nat} {dA : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf) (hden : BigInt.Denotes st cH c) (hle : A.length ≤ alloc)
    (hm : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolyAtCap st pPtr A alloc) dA ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → c ≠ 0 →
        let Qp := zPolyNormalise (A.map fun x => x.ediv c)
        zPolyScale c Qp = A →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpzPolyAtCap st' pPtr Qp alloc) dA ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆
         WithDom (FmpzPolySlotCap pPtr alloc) dA ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "fmpz_poly_scalar_divexact_fmpz"
      (Arg.var ctxPtr, Arg.var pPtr, Arg.var pPtr, Arg.var cH, ()) k) m := by
  refine wp_call_spec hDiv (Or.inr ?_); dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, A, c, alloc, alloc, dA, dA, R, hwf, har, hden,
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm,
    fun rc st' ar' alloc' dA' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · intro hrc hcnz; dsimp only; intro hsc hm'
    subst hrc
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl hcnz hsc (fperm% hm')
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (fperm% hm')

theorem sb_fmpzPolyAt_denotes_zero_ne_one {st : PoolState} {h : BitVec 64} {c : Nat}
    (hcPos : 0 < c) (hden : BigInt.Denotes st h (c : Int)) :
    h ≠ 1#64 ∧ (h = 3#64 → c = 1) := by
  constructor
  · intro h1; subst h1
    rcases hden with ⟨hinl, henc⟩ | ⟨_, _, hbit, _⟩
    · unfold encodeInline at henc
      have hto := sb_inline_toInt hinl
      rw [← henc, show (1#64 : BitVec 64).toInt = 1 from rfl] at hto
      have h2c : (2 : Int) * (c : Int) = 0 := by
        have h := congrArg (· - 1) hto; rw [Int.add_sub_cancel, Int.sub_self] at h; exact h.symm
      have hc0 : (c : Int) = 0 := (Int.mul_eq_zero.mp h2c).resolve_left (by decide)
      exact Nat.ne_of_gt hcPos (Int.ofNat.inj hc0)
    · exact absurd hbit (by decide)
  · intro h3; subst h3
    rcases hden with ⟨hinl, henc⟩ | ⟨_, _, hbit, _⟩
    · unfold encodeInline at henc
      have hto := sb_inline_toInt hinl
      rw [← henc, show (3#64 : BitVec 64).toInt = 3 from rfl] at hto
      have h2c : (2 : Int) * (c : Int) = 2 * 1 := by
        have h := congrArg (· - 1) hto; rw [Int.add_sub_cancel] at h; exact h.symm
      exact Int.ofNat.inj (Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h2c)
    · exact absurd hbit (by decide)

theorem sb_bigIntListDenotes_take_set {st : PoolState} {ws : List (BitVec 64)}
    {cs : FmpzPoly} {i : Nat} {h : BitVec 64}
    (hi : i < cs.length) (hw : i < ws.length)
    (hprev : BigIntListDenotes st (ws.take i) (cs.take i))
    (hcur : BigInt.Denotes st h (cs[i]'hi)) :
    BigIntListDenotes st ((ws.set i h).take (i + 1)) (cs.take (i + 1)) := by
  have h1 : (ws.set i h).take (i + 1) = ws.take i ++ [h] := by
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hw),
      List.getElem_set_self, List.take_set_of_le (Nat.le_refl i)]
  have h2 : cs.take (i + 1) = cs.take i ++ [cs[i]'hi] := List.take_succ_eq_append_getElem hi
  rw [h1, h2]
  exact BigIntListDenotes.append hprev ⟨hcur, trivial⟩

theorem sb_sturm_elem_loads {st : PoolState} {sturmPtr : BitVec 64} {S : List FmpzPoly}
    {dArr : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {idx : Nat} (hi : idx < S.length)
    (hm : (WithDom (FmpzPolyArrayAt st sturmPtr S) dArr ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs : List (BitVec 64)) (hlen : hs.length = (S[idx]'hi).length),
      BigIntListDenotes st hs (S[idx]'hi) ∧
      loadVal m i64 (sturmPtr + BitVec.ofNat 64 (24 * idx)) = some cPtr ∧
      loadVal m i64 (sturmPtr + BitVec.ofNat 64 (24 * idx) + 8#64) =
        some (BitVec.ofNat 64 (S[idx]'hi).length) ∧
      (∀ (j : Nat) (hj : j < (S[idx]'hi).length),
        loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * j)) = some (hs[j]'(hlen.symm ▸ hj))) := by
  have hArr := withDom_elim hm
  rw [fmpzPolyArrayAt_split_at S sturmPtr idx hi] at hArr
  obtain ⟨m1, m2, hu, hd, ⟨_, cPtr, hs, tail, hlen, _, hden, hm1⟩, hR⟩ := sep_iff.mp
    (by
      fperm hArr : (FmpzPolyAt st (sturmPtr + BitVec.ofNat 64 (24 * idx)) (S[idx]'hi) ⋆
      _) m)
  have hflat : ((cell64 (sturmPtr + BitVec.ofNat 64 (24 * idx)) cPtr ⋆
      cell64 (sturmPtr + BitVec.ofNat 64 (24 * idx) + 8#64) (BitVec.ofNat 64 (S[idx]'hi).length) ⋆
      cell64 (sturmPtr + BitVec.ofNat 64 (24 * idx) +
        16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hR⟩
  refine ⟨cPtr, hs, hlen, hden,
    loadVal_cell64 (fperm% hflat),
    loadVal_cell64 (fperm% hflat),
    fun j hj => ?_⟩
  have hjH : j < hs.length := hlen.symm ▸ hj
  have hjA : j < (hs ++ tail).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hjH (Nat.le_add_right _ _)
  have heq : (hs ++ tail)[j]'hjA = hs[j]'hjH := List.getElem_append_left hjH
  rw [← heq]; exact loadVal_array64 hjA (fperm% hflat)

theorem sb_hdrSlots_split2 {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 2 ≤ n)
    (hm : (WithDom (FmpzPolyHdrSlotsAt p n) d ⋆ R) m) :
    ∃ dH0 dH1 dTail : BitVec 64 → Prop,
      (∀ k, d k ↔ dH0 k ∨ dH1 k ∨ dTail k) ∧
      (WithDom (FmpzPolyHdrSlot p) dH0 ⋆ WithDom (FmpzPolyHdrSlot (p + 24#64)) dH1 ⋆
       WithDom (FmpzPolyHdrSlotsAt (p + 48#64) (n - 2)) dTail ⋆ R) m := by
  have hSt : (WithDom (FmpzPolyHdrSlot p ⋆
      (FmpzPolyHdrSlot (p + 24#64) ⋆ FmpzPolyHdrSlotsAt (p + 48#64) (n - 2))) d ⋆ R) m := by
    obtain ⟨mS, mRest, huS, hdS, ⟨hSlots, hdomS⟩, hRest⟩ := sep_iff.mp hm
    have hlen2 : n = (n - 2) + 1 + 1 := (Nat.sub_add_cancel hn).symm
    rw [hlen2] at hSlots
    obtain ⟨mS0, mS12, hu0, hd0, hS0, hS12⟩ := sep_iff.mp hSlots
    obtain ⟨mS1, mS2, hu1, hd1, hS1, hS2⟩ := sep_iff.mp hS12
    rw [show p + 24#64 + 24#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl] at hS2
    exact sep_iff.mpr ⟨mS, mRest, huS, hdS,
      ⟨sep_iff.mpr ⟨mS0, mS12, hu0, hd0, hS0, sep_iff.mpr ⟨mS1, mS2, hu1, hd1, hS1, hS2⟩⟩, hdomS⟩,
        hRest⟩
  obtain ⟨dH0, dH12, hdS0, hmS0⟩ := sb_withDom_sep_extract hSt
  obtain ⟨dH1, dTail, hdS12, hmS1⟩ := sb_withDom_sep_extract
    (fperm% hmS0 : (WithDom (FmpzPolyHdrSlot (p + 24#64) ⋆
      FmpzPolyHdrSlotsAt (p + 48#64) (n - 2)) dH12 ⋆ _) m)
  exact ⟨dH0, dH1, dTail, fun k => (hdS0 k).trans (or_congr_right (hdS12 k)), by fperm hmS1⟩

theorem sb_hdrSlots_split1 {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 1 ≤ n)
    (hm : (WithDom (FmpzPolyHdrSlotsAt p n) d ⋆ R) m) :
    ∃ dH dTail : BitVec 64 → Prop,
      (∀ k, d k ↔ dH k ∨ dTail k) ∧
      (WithDom (FmpzPolyHdrSlot p) dH ⋆ WithDom (FmpzPolyHdrSlotsAt (p + 24#64) (n - 1)) dTail ⋆
        R) m := by
  have hSt : (WithDom (FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) (n - 1)) d ⋆ R) m := by
    obtain ⟨mS, mRest, huS, hdS, ⟨hSlots, hdomS⟩, hRest⟩ := sep_iff.mp hm
    have hlen1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hlen1] at hSlots
    exact sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlots, hdomS⟩, hRest⟩
  obtain ⟨dH, dTail, hdEq, hmS⟩ := sb_withDom_sep_extract hSt
  exact ⟨dH, dTail, hdEq, fperm% hmS⟩

theorem sb_fail_init {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr : BitVec 64}
    {st stF : PoolState} {ar ar5 : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dSturm dP dH0 dH1 dHtail0 d0 d1 dQa dQb dQr : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hPge2 : 2 ≤ P.length) (hwfF : stF.Wf) (hExtF : st.Extends stF)
    (har5 : ar5.Wf) (hExt05 : ar.Extends ar5)
    (hdSturm : ∀ k, dSturm k ↔ dH0 k ∨ dH1 k ∨ dHtail0 k)
    (hC05 : ar.Conserves ar5 (fun _ => False) (fun k => (((d0 k ∨ d1 k) ∨ dQa k) ∨ dQb k) ∨ dQr k))
    (hmF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar5 ⋆
      WithDom (FmpzPolySlotCap sturmPtr P.length) (fun k => dH0 k ∨ d0 k) ⋆
      WithDom (FmpzPolySlotCap (sturmPtr + 24#64) P.length) (fun k => dH1 k ∨ d1 k) ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + 48#64) (P.length + 1 - 2)) dHtail0 ⋆
      WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
      WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
      WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
      WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF)
    (hQ : ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dSturm' : BitVec 64 → Prop)
      (m' : Mem 64), st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
        WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 → ∀ sturmPolys : List FmpzPoly,
        sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length → IsSturmChain sturmPolys P →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
         WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
           FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
             (P.length + 1 - cnt.toNat)) dSturm' ⋆
         WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')) :
    Q (0#64, ()) mF := by
  obtain ⟨dHr0, dBf0, hdEq0, hmF1⟩ := sb_fmpzPolySlotCap_weaken_hdr
    (by
      fperm hmF : (WithDom (FmpzPolySlotCap sturmPtr P.length) (fun k => dH0 k ∨ d0 k) ⋆
      _) mF)
  obtain ⟨dHr1, dBf1, hdEq1, hmF2⟩ := sb_fmpzPolySlotCap_weaken_hdr
    (by
      fperm hmF1 : (WithDom (FmpzPolySlotCap (sturmPtr + 24#64) P.length) (fun k =>
      dH1 k ∨ d1 k) ⋆ _) mF)
  have h1_1 := sb_hdrSlot_to_hdrSlotsAt1
    (fperm% hmF2 : (WithDom (FmpzPolyHdrSlot (sturmPtr + 24#64)) dHr1 ⋆ _) mF)
  have hS12 := sb_hdrSlotsAt_withDom_merge (n1 := 1) (n2 := P.length + 1 - 2) (m := mF)
    (by
      rw [show sturmPtr + 24#64 + BitVec.ofNat 64 (24 * 1) = sturmPtr + 48#64 by
        rw [BitVec.add_assoc]; rfl]
      fperm h1_1)
  have h1_0 := sb_hdrSlot_to_hdrSlotsAt1
    (fperm% hS12 : (WithDom (FmpzPolyHdrSlot sturmPtr) dHr0 ⋆ _) mF)
  have hSall := sb_hdrSlotsAt_withDom_merge (n1 := 1) (n2 := 1 + (P.length + 1 - 2)) (m := mF)
    (fperm% h1_0)
  rw [show 1 + (1 + (P.length + 1 - 2)) = P.length + 1 by
    rw [← Nat.add_assoc]; exact Nat.add_sub_of_le (Nat.le_trans hPge2 (Nat.le_succ _))] at hSall
  have hQaM :=
    withDom_toMemDom (fperm% hSall : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mF)
  have hQbM :=
    withDom_toMemDom (fperm% hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mF)
  have hQrM :=
    withDom_toMemDom (fperm% hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mF)
  have hM1 := memDom_merge (fperm% hQrM : (MemDom dBf0 ⋆ MemDom dBf1 ⋆ _) mF)
  have hM2 := memDom_merge (fperm% hM1 : (MemDom dQa ⋆ MemDom dQb ⋆ _) mF)
  have hM3 :=
    memDom_merge (fperm% hM2 : (MemDom (fun k => dQa k ∨ dQb k) ⋆ MemDom dQr ⋆ _) mF)
  have hM4 := memDom_merge (fperm% hM3 :
    (MemDom (fun k => dBf0 k ∨ dBf1 k) ⋆ MemDom (fun k => (dQa k ∨ dQb k) ∨ dQr k) ⋆ _) mF)
  let dDrop : BitVec 64 → Prop := fun k => (dBf0 k ∨ dBf1 k) ∨ (dQa k ∨ dQb k) ∨ dQr k
  have hAbs := sb_absorb_memDom (fperm% hM4 :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar5 ⋆ MemDom dDrop ⋆ _) mF)
  have hConsF : ar.Conserves { ar5 with retired := fun k => ar5.retired k ∨ dDrop k }
      dSturm (fun k => dHr0 k ∨ dHr1 k ∨ dHtail0 k) :=
    sb_conserves_absorb (fun k => sb_fail_init_prop (hC05 k) (hdSturm k) (hdEq0 k) (hdEq1 k))
  have hExtArF : ar.Extends { ar5 with retired := fun k => ar5.retired k ∨ dDrop k } :=
    ⟨hExt05.1, hExt05.2.1, hExt05.2.2.1, fun k hk => Or.inl (hExt05.2.2.2 k hk)⟩
  exact (hQ 0#64 stF { ar5 with retired := fun k => ar5.retired k ∨ dDrop k }
      (fun k => dHr0 k ∨ dHr1 k ∨ dHtail0 k) mF hwfF hExtF har5 hExtArF hConsF).1 rfl
    (fperm% hAbs)

/-! ## Fn 5: `qqbar_sturm_build` -/

@[expose] def SbMainInv (ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr : BitVec 64)
    (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (allocP : Nat)
    (dSturm dP dQa dQb dQr : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (cnt : Val i64) (mL : Mem 64) : Prop :=
  ∃ (stL : PoolState) (arL : ArenaState) (S : List FmpzPoly)
    (dArr dTail : BitVec 64 → Prop),
    2 ≤ cnt.toNat ∧ cnt.toNat ≤ P.length ∧ S.length = cnt.toNat ∧
    stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
    ar.Conserves arL dSturm
      (fun k => (dArr k ∨ dTail k) ∨ dQa k ∨ dQb k ∨ dQr k) ∧
    S[0]? = some P ∧ S[1]? = some (zPolyDeriv P) ∧
    (∀ s ∈ S, zPolyIsNormal s ∧ s ≠ []) ∧
    (∀ (k : Nat) (hk : k < S.length), (S[k]'hk).length + k ≤ P.length) ∧
    (∀ (k : Nat) (hk : k + 2 < S.length),
      ∃ (Qp : FmpqPoly) (c : Rat), 0 < c ∧
        qPolyOfZPoly (S[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k 2) hk)) 1 =
          qPolySub (qPolyMul Qp
              (qPolyOfZPoly (S[k + 1]'(Nat.lt_trans (Nat.lt_succ_self (k + 1)) hk)) 1))
            (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1))) ∧
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
     WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
     WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
       (P.length + 1 - cnt.toNat)) dTail ⋆
     WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
     WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
     WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
     WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL

theorem sb_sturm_step_inv
    {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr bk : BitVec 64}
    {st stF : PoolState} {ar arL : ArenaState} {P : FmpzPoly} {allocP cNat denR : Nat}
    {S : List FmpzPoly} {cnt : Val i64} {Qp Rp : FmpqPoly} {csR Snew : FmpzPoly}
    {dSturm dP dQa dQb dQr dArr dTail dHcnt dTail' : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mF : Mem 64}
    (hPlenLt : P.length < 2 ^ 54) (hcnt2 : 2 ≤ cnt.toNat) (hcntLtP : cnt.toNat < P.length)
    (hSlen : S.length = cnt.toNat) (hwfF : stF.Wf) (hExtF : st.Extends stF)
    (harK : (arL.bump (8 * csR.length)).Wf) (hExt0K : ar.Extends (arL.bump (8 * csR.length)))
    (hCons0K : ar.Conserves (arL.bump (8 * csR.length)) dSturm
      (fun k => ((dArr k ∨ dTail k) ∨ dQa k ∨ dQb k ∨ dQr k) ∨ inRange bk (8 * csR.length) k))
    (hdTailEq : ∀ k, dTail k ↔ dHcnt k ∨ dTail' k)
    (hS0 : S[0]? = some P) (hS1 : S[1]? = some (zPolyDeriv P))
    (hSmem : ∀ s ∈ S, zPolyIsNormal s ∧ s ≠ [])
    (hSdeg : ∀ (k : Nat) (hk : k < S.length), (S[k]'hk).length + k ≤ P.length)
    (hSrel : ∀ (k : Nat) (hk : k + 2 < S.length),
      ∃ (Qp : FmpqPoly) (c : Rat), 0 < c ∧
        qPolyOfZPoly (S[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k 2) hk)) 1 =
          qPolySub (qPolyMul Qp
              (qPolyOfZPoly (S[k + 1]'(Nat.lt_trans (Nat.lt_succ_self (k + 1)) hk)) 1))
            (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1)))
    (hdivR : qPolyDivremSpec Qp Rp
      (qPolyOfZPoly (S[cnt.toNat - 2]'(hSlen.symm ▸
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hcnt2) Nat.zero_lt_two)) 1)
      (qPolyOfZPoly (S[cnt.toNat - 1]'(hSlen.symm ▸
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hcnt2) Nat.zero_lt_one)) 1))
    (hRpNe : Rp ≠ []) (hdenRPos : 0 < denR) (hcsRNorm : zPolyIsNormal csR)
    (hRnEq : qPolyNeg Rp = qPolyOfZPoly csR denR)
    (hcPos : 0 < cNat) (hSnewN : zPolyIsNormal Snew) (hScale : zPolyScale (cNat : Int) Snew = csR)
    (hmF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF (arL.bump (8 * csR.length)) ⋆
      WithDom (FmpzPolyArrayAt stF sturmPtr S) dArr ⋆
      WithDom (FmpzPolyAtCap stF (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) Snew csR.length)
        (fun k => dHcnt k ∨ inRange bk (8 * csR.length) k) ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64)
        (P.length + 1 - cnt.toNat - 1)) dTail' ⋆
      WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
      WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
      WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
      WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF) :
    SbMainInv ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr st ar P allocP
      dSturm dP dQa dQb dQr R (cnt + 1#64) mF := by
  have hlastLt : cnt.toNat - 1 < S.length := hSlen.symm ▸ sb_sub1_lt hcnt2
  have hprevLt : cnt.toNat - 2 < S.length := hSlen.symm ▸ sb_sub2_lt hcnt2
  have hprevPr := hSmem _ (List.getElem_mem hprevLt)
  have hcurrPr := hSmem _ (List.getElem_mem hlastLt)
  obtain ⟨hSnewNe, hSnewLt, cRat, hcRatPos, hRelNew⟩ :=
    sb_sturm_step_math hprevPr.1 hcurrPr.1 hcurrPr.2 hdivR hRpNe
      hdenRPos hcsRNorm hRnEq hcPos hSnewN hScale
  have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 :=
    q_bv64_add1_toNat (sb_add1_lt64_54 hcntLtP hPlenLt)
  let dNew : BitVec 64 → Prop := fun k => dHcnt k ∨ inRange bk (8 * csR.length) k
  have hmF' := hmF; rw [← hSlen] at hmF'
  have hSnewAt := sep_mono (P' := WithDom (FmpzPolyAt stF
      (sturmPtr + BitVec.ofNat 64 (24 * S.length)) Snew) dNew)
    (fun _ h => ⟨fmpzPolyAtCap_to_at h.1, h.2⟩)
    (fperm% hmF' :
      (WithDom (FmpzPolyAtCap stF (sturmPtr + BitVec.ofNat 64 (24 * S.length))
        Snew csR.length) dNew ⋆ _) mF)
  have hPackA := sb_withDom_sep_pack (fperm% hSnewAt :
    (WithDom (FmpzPolyArrayAt stF sturmPtr S) dArr ⋆
     WithDom (FmpzPolyAt stF (sturmPtr + BitVec.ofNat 64 (24 * S.length)) Snew) dNew ⋆ _) mF)
  have hArrNew := sep_mono (P' := WithDom (FmpzPolyArrayAt stF sturmPtr (S ++ [Snew]))
      (fun k => dArr k ∨ dNew k))
    (fun m0 h => ⟨by
      have h1 := (fmpzPolyArrayAt_append_one (st := stF) (Ps := S) (Q := Snew)
        (p := sturmPtr) (R := emp) (m := m0)).mp (by have h0 := h.1; fperm h0)
      fperm h1, h.2⟩) hPackA
  have hstep24 : sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64 =
      sturmPtr + BitVec.ofNat 64 (24 * (cnt + 1#64).toNat) := by
    rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, hcnt1, Nat.mul_add, Nat.mul_one]
  have hsub1 : P.length + 1 - cnt.toNat - 1 = P.length + 1 - (cnt + 1#64).toNat := by
    rw [hcnt1, Nat.sub_sub]
  rw [hSlen] at hArrNew
  rw [hstep24, hsub1] at hArrNew
  have hSpos0 : 0 < S.length := hSlen.symm ▸ Nat.lt_of_lt_of_le (by decide) hcnt2
  have hSpos1 : 1 < S.length := hSlen.symm ▸ Nat.lt_of_lt_of_le (by decide) hcnt2
  refine ⟨stF, arL.bump (8 * csR.length), S ++ [Snew], fun k => dArr k ∨ dNew k, dTail',
    by rw [hcnt1]; exact Nat.le_trans hcnt2 (Nat.le_succ _),
    by rw [hcnt1]; exact Nat.succ_le_of_lt hcntLtP, by simp [hSlen, hcnt1],
    hwfF, hExtF, harK, hExt0K,
    sb_conserves_rhs_iff hCons0K (fun k => by
      have h2 := hdTailEq k; dsimp only [dNew]
      constructor
      · rintro (((hA | hT) | hQ) | hB)
        · exact Or.inl (Or.inl (Or.inl hA))
        · rcases h2.mp hT with hHc | hT'
          · exact Or.inl (Or.inl (Or.inr (Or.inl hHc)))
          · exact Or.inl (Or.inr hT')
        · exact Or.inr hQ
        · exact Or.inl (Or.inl (Or.inr (Or.inr hB)))
      · rintro (((hA | (hHc | hB)) | hT') | hQ)
        · exact Or.inl (Or.inl (Or.inl hA))
        · exact Or.inl (Or.inl (Or.inr (h2.mpr (Or.inl hHc))))
        · exact Or.inr hB
        · exact Or.inl (Or.inl (Or.inr (h2.mpr (Or.inr hT'))))
        · exact Or.inl (Or.inr hQ)),
    by rw [List.getElem?_append_left hSpos0]; exact hS0,
    by rw [List.getElem?_append_left hSpos1]; exact hS1,
    fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hSmem s hs
      · simp at hs; subst hs; exact ⟨hSnewN, hSnewNe⟩,
    fun k hk => by
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkS : k < S.length
      · rw [List.getElem_append_left hkS]; exact hSdeg k hkS
      · have hkEq : k = S.length := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkS)
        subst hkEq; rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        have hdeg1 := hSdeg (cnt.toNat - 1) hlastLt
        have h1 : Snew.length + 1 ≤ (S[cnt.toNat - 1]'hlastLt).length := Nat.succ_le_of_lt hSnewLt
        have h2 := Nat.add_le_add_right h1 (cnt.toNat - 1)
        rw [Nat.add_assoc, Nat.add_comm 1 (cnt.toNat - 1),
          Nat.sub_add_cancel (Nat.le_trans (by decide) hcnt2)] at h2
        rw [hSlen]; exact Nat.le_trans h2 hdeg1,
    fun k hk => by
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkS : k + 2 < S.length
      · rw [List.getElem_append_left (Nat.lt_of_le_of_lt (Nat.le_add_right k 2) hkS),
          List.getElem_append_left (Nat.lt_trans (Nat.lt_succ_self (k + 1)) hkS),
          List.getElem_append_left hkS]
        exact hSrel k hkS
      · have hkEq : k + 2 = S.length :=
          Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hkS)
        have hk0 : k < S.length := hkEq ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2)
        have hk1 : k + 1 < S.length := hkEq ▸ Nat.lt_succ_self (k + 1)
        rw [List.getElem_append_left hk0, List.getElem_append_left hk1,
          List.getElem_append_right (Nat.le_of_eq hkEq.symm)]
        simp only [hkEq, Nat.sub_self, List.getElem_cons_zero]
        have hkEq2 : k = cnt.toNat - 2 := by rw [← hSlen, ← hkEq, Nat.add_sub_cancel]
        have hkEq1 : k + 1 = cnt.toNat - 1 := by
          rw [← hSlen, ← hkEq, show k + 2 = (k + 1) + 1 from rfl, Nat.add_sub_cancel]
        have he1 : S[k]'hk0 = S[cnt.toNat - 2]'hprevLt := by congr 1
        have he2 : S[k + 1]'hk1 = S[cnt.toNat - 1]'hlastLt := by congr 1
        rw [he1, he2]; exact ⟨Qp, cRat, hcRatPos, hRelNew⟩,
    fperm% hArrNew⟩

/-! ## Factored Loop-Body Phases for `qqbar_sturm_build` -/

@[expose] def sbSturmAppendExpr
    (ctxPtr poolPtr sturmPtr qr bk cnt : BitVec 64)
    (JMain : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qr, Arg.imm 16,
      ()) } fun p_1 => Expr.load i64 (Arg.var p_1.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var ld, ()) } fun p_2 => Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var bk, Arg.var p_3.fst,
      ()) } fun p_4 => Expr.load i64 (Arg.var qr) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_5.fst,
      ()) } fun p_6 => Expr.load i64 (Arg.var p_6.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_4.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cnt, Arg.imm 24,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p.fst,
      ()) } fun p => Expr.store (t := i64) (Arg.var bk) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cnt, Arg.imm 24,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qr, Arg.imm 16,
      ()) } fun p_3 => Expr.load i64 (Arg.var p_3.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cnt, Arg.imm 24,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qr, Arg.imm 16,
      ()) } fun p_4 => Expr.load i64 (Arg.var p_4.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cnt, Arg.imm 24,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_content" (Arg.var poolPtr,
    Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 0, ())) (Expr.group (sig := [[]]) (fun _Js =>
    Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cnt, Arg.imm 1,
      ()) } fun p => Expr.jump JMain (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 1, ()) } fun p_6 => Expr.jnz (Arg.var p_6.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 3, ()) } fun p_7 => Expr.jnz (Arg.var p_7.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cnt, Arg.imm 24,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var cnt, Arg.imm 24,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p_10.fst,
      ()) } fun p_11 =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "fmpz_poly_scalar_divexact_fmpz" (Arg.var ctxPtr, Arg.var p_9.fst,
    Arg.var p_11.fst, Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())) (Expr.jump Js.fst ()))))))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private theorem sb_sturm_append_step_wp {Γ : Env}
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentFullSpec)
    (hScalarDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec)
    {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr bk cnt cQr hdQr : BitVec 64}
    {allocP : Nat} {st stN : PoolState} {ar arL : ArenaState}
    {P prevP currP : FmpzPoly} {S : List FmpzPoly} {Rp Qp : FmpqPoly}
    {csR : FmpzPoly} {denR : Nat} {hsR tailR wsK0 : List (BitVec 64)}
    {dSturm dP dQa dQb dQr dArr dTail : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mK : Mem 64} {Q : Post [i64]} {X : XPost}
    {JMain : Cont [i64]}
    (hPlenLt : P.length < 2 ^ 54)
    (hcnt2 : 2 ≤ cnt.toNat) (hcntLe : cnt.toNat ≤ P.length) (hcntLtP : cnt.toNat < P.length)
    (hSlen : S.length = cnt.toNat)
    (hlastLt : cnt.toNat - 1 < S.length) (hprevLt : cnt.toNat - 2 < S.length)
    (hcurrEq : currP = S[cnt.toNat - 1]'hlastLt) (hprevEq : prevP = S[cnt.toNat - 2]'hprevLt)
    (_hcurrPr : zPolyIsNormal currP ∧ currP ≠ []) (_hprevPr : zPolyIsNormal prevP ∧ prevP ≠ [])
    (hS0 : S[0]? = some P) (hS1 : S[1]? = some (zPolyDeriv P))
    (hSmem : ∀ s ∈ S, zPolyIsNormal s ∧ s ≠ [])
    (hSdeg : ∀ k (hk : k < S.length), (S[k]'hk).length + k ≤ P.length)
    (hSrel : ∀ k (hk : k + 2 < S.length),
      ∃ (Q : FmpqPoly) (c : Rat), 0 < c ∧
        qPolyOfZPoly (S[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k 2) hk)) 1 =
          qPolyAdd (qPolyMul Q
              (qPolyOfZPoly (S[k + 1]'(Nat.lt_trans (Nat.lt_succ_self (k + 1)) hk)) 1))
            (qPolyNeg (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1))))
    (hdivR : qPolyDivremSpec Qp Rp (qPolyOfZPoly prevP 1) (qPolyOfZPoly currP 1))
    (hRpNe : Rp ≠ []) (hRpLeP : Rp.length ≤ P.length)
    (hdenRPos : 0 < denR) (hcsRNorm : zPolyIsNormal csR)
    (hRnEq : qPolyNeg Rp = qPolyOfZPoly csR denR)
    (hhsRLen : hsR.length = csR.length) (halR : hsR.length + tailR.length = P.length)
    (hRcapLt : P.length < 2 ^ 58) (hdenR : BigIntListDenotes stN hsR csR)
    (hdQrEq : ∀ k, dQr k ↔ inRange qr 32 k ∨ inRange cQr (8 * P.length) k)
    (hcsRlen : csR.length = Rp.length) (_hcsRPos : 0 < csR.length) (hcsRNe : csR ≠ [])
    (hcsRLenBv : (BitVec.ofNat 64 csR.length).toNat = csR.length)
    (hcnt24 : cnt * 24 = BitVec.ofNat 64 (24 * cnt.toNat))
    (hwfN : stN.Wf) (hExt0N : st.Extends stN)
    (harK : (arL.bump (8 * csR.length)).Wf)
    (hExt0K : ar.Extends (arL.bump (8 * csR.length)))
    (hCons0K : ar.Conserves (arL.bump (8 * csR.length)) dSturm
      (fun k => ((dArr k ∨ dTail k) ∨ dQa k ∨ dQb k ∨ dQr k) ∨ inRange bk (8 * csR.length) k))
    (hwsK0Len : wsK0.length = csR.length)
    (hmKarr : (array64 bk wsK0 ⋆ cell64 qr cQr ⋆ cell64 (qr + 8#64) hdQr ⋆
      cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆
      cell64 (qr + 24#64) (BitVec.ofNat 64 P.length) ⋆
      array64 cQr (hsR ++ tailR) ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr stN ⋆ FlintArenaAt arenaPtr (arL.bump (8 * csR.length)) ⋆
      WithDom (FmpzPolyArrayAt stN sturmPtr S) dArr ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
        (P.length + 1 - cnt.toNat)) dTail ⋆
      WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
      WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
      WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mK)
    (hBackMain : ∀ cnt' mN, P.length + 1 - cnt'.toNat < P.length + 1 - cnt.toNat →
      SbMainInv ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr st ar P
        allocP dSturm dP dQa dQb dQr R cnt' mN → JMain (cnt', ()) mN)
    (hQ : ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dSturm' : BitVec 64 → Prop) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
          WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
          WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 → ∀ sturmPolys : List FmpzPoly,
        sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length → IsSturmChain sturmPolys P →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
          WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
            FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
              (P.length + 1 - cnt.toNat)) dSturm' ⋆
          WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')) :
    wp Γ Q X (sbSturmAppendExpr ctxPtr poolPtr sturmPtr qr bk cnt JMain) mK := by
  have hcsRLt54 : csR.length < 2 ^ 54 := Nat.lt_of_le_of_lt (hcsRlen ▸ hRpLeP) hPlenLt
  have hmKarrB : (array64 bk wsK0 ⋆ cell64 qr cQr ⋆
      cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆ array64 cQr (hsR ++ tailR) ⋆
      SbAppendCopyBg ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr hdQr
        stN (arL.bump (8 * csR.length)) P S allocP cnt.toNat dArr dTail dQa dQb dP R) mK := by
    unfold SbAppendCopyBg; fperm hmKarr
  unfold sbSturmAppendExpr
  fwhile_vars (μ := fun i => csR.length - i.toNat)
    (inv := fun i mC =>
      ∃ wsK : List (BitVec 64), i.toNat ≤ csR.length ∧ wsK.length = csR.length ∧
        wsK.take i.toNat = hsR.take i.toNat ∧
        (array64 bk wsK ⋆ cell64 qr cQr ⋆
         cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆ array64 cQr (hsR ++ tailR) ⋆
         SbAppendCopyBg ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr hdQr
           stN (arL.bump (8 * csR.length)) P S allocP cnt.toNat dArr dTail dQa dQb dP R) mC)
  · rintro ⟨wsK, hiLeK, hwsKLen, htakeK, hmC⟩
    have hldQrL : loadVal mC i64 (qr + 16#64) =
        some (BitVec.ofNat 64 csR.length) :=
      loadVal_cell64 (fperm% hmC)
    fsteps_straight; refine wp_ld hldQrL ?_; fsteps_straight
    fbranch hiltK higeK
    · have hiNat : i.toNat < csR.length := by rw [hcsRLenBv] at hiltK; exact hiltK
      have hiH : i.toNat < hsR.length := hhsRLen.symm ▸ hiNat
      have hiW : i.toNat < wsK.length := hwsKLen.symm ▸ hiNat
      have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := sb_mul8_bv i
      have hldCQr : loadVal mC i64 qr = some cQr := loadVal_cell64 (fperm% hmC)
      have hiLtR : i.toNat < (hsR ++ tailR).length := by
        rw [List.length_append]; exact Nat.lt_of_lt_of_le hiH (Nat.le_add_right _ _)
      have hriEq : (hsR ++ tailR)[i.toNat]'hiLtR = hsR[i.toNat]'hiH :=
        List.getElem_append_left hiH
      have hldRi : loadVal mC i64 (cQr + i * 8) = some (hsR[i.toNat]'hiH) := by
        rw [hi8, ← hriEq]; exact loadVal_array64 hiLtR (fperm% hmC)
      obtain ⟨hsSt, hmSt⟩ := store_array64 (hsR[i.toNat]'hiH)
        hiW (fperm% hmC : (array64 bk wsK ⋆ _) mC)
      fsteps_straight; refine wp_ld hldCQr ?_; fsteps_straight
      rw [hi8]; refine wp_ld (hi8 ▸ hldRi) ?_; fsteps_straight
      refine wp_st hsSt ?_; fsteps_straight
      have htake' : (wsK.set i.toNat (hsR[i.toNat]'hiH)).take (i.toNat + 1) =
          hsR.take (i.toNat + 1) :=
        q_list_take_set_eq htakeK hiH rfl hiW
      have hi1 := q_bv64_add1_toNat (sb_add1_lt64_54 hiNat hcsRLt54)
      exact hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hiNat)
        ⟨wsK.set i.toNat (hsR[i.toNat]'hiH),
          by rw [hi1]; exact Nat.succ_le_of_lt hiNat, by simp [hwsKLen],
          by rw [hi1]; exact htake', fperm% hmSt⟩
    · -- 7. Init `sturm[cnt]`, compute `content` + `scalar_divexact`, append to `S`
      have hiEq : i.toNat = csR.length := by
        rw [hcsRLenBv] at higeK; exact Nat.le_antisymm hiLeK higeK
      rw [hiEq, List.take_of_length_le (Nat.le_of_eq hwsKLen),
        List.take_of_length_le (Nat.le_of_eq hhsRLen)] at htakeK
      rw [htakeK] at hmC
      unfold SbAppendCopyBg at hmC
      have htailPos : 1 ≤ P.length + 1 - cnt.toNat :=
        Nat.le_sub_of_add_le' (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hcntLtP))
      obtain ⟨dHcnt, dTail', hdTailEq, hmSp1⟩ := sb_hdrSlots_split1 htailPos
        (fperm% hmC :
          (WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
            (P.length + 1 - cnt.toNat)) dTail ⋆ _) mC)
      obtain ⟨wk0, wk1, wk2, hdHcnt, hmUcnt⟩ := sb_hdrSlot_unpack
        (fperm% hmSp1 :
          (WithDom (FmpzPolyHdrSlot (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)))
            dHcnt ⋆ _) mC)
      obtain ⟨hs0, mC1⟩ := store_cell64 bk
        (fperm% hmUcnt :
          (cell64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) wk0 ⋆ _) mC)
      fsteps_straight; rw [hcnt24]; refine wp_st hs0 ?_; fsteps_straight
      generalize storeMem mC i64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) bk = memC1 at mC1 ⊢
      have hldQrL1 : loadVal memC1 i64 (qr + 16#64) =
          some (BitVec.ofNat 64 csR.length) := loadVal_cell64 (fperm% mC1)
      obtain ⟨hs1, mC2⟩ := store_cell64 (BitVec.ofNat 64 csR.length)
        (fperm% mC1 :
          (cell64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 8#64) wk1 ⋆ _) memC1)
      refine wp_ld hldQrL1 ?_; fsteps_straight; rw [hcnt24]; refine wp_st hs1 ?_; fsteps_straight
      generalize storeMem memC1 i64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 8#64)
        (BitVec.ofNat 64 csR.length) = memC2 at mC2 ⊢
      have hldQrL2 : loadVal memC2 i64 (qr + 16#64) =
          some (BitVec.ofNat 64 csR.length) := loadVal_cell64 (fperm% mC2)
      obtain ⟨hs2, mC3⟩ := store_cell64 (BitVec.ofNat 64 csR.length)
        (fperm% mC2 :
          (cell64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 16#64) wk2 ⋆ _) memC2)
      refine wp_ld hldQrL2 ?_; fsteps_straight; rw [hcnt24]; refine wp_st hs2 ?_; fsteps_straight
      generalize storeMem memC2 i64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 16#64)
        (BitVec.ofNat 64 csR.length) = memC3 at mC3 ⊢
      -- Repack `qr` as `WithDom (FmpqPolySlotCap qr P.length) dQr`
      have hQrSl := sb_fmpqPolySlotCap_withDom_pack (p := qr) (cPtr := cQr)
        (hd := hdQr) (n := csR.length) (alloc := P.length) (ws := hsR ++ tailR)
        (by rw [List.length_append, hhsRLen]; exact Nat.le_add_right _ _)
        (by simp [halR]) hRcapLt hdQrEq
        (fperm% mC3 : (cell64 qr cQr ⋆ cell64 (qr + 8#64) hdQr ⋆
          cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆
          cell64 (qr + 24#64) (BitVec.ofNat 64 P.length) ⋆
          array64 cQr (hsR ++ tailR) ⋆ _) memC3)
      -- Pack `sturm[cnt]` as `WithDom (FmpzPolyAtCap stN (sturmPtr + 24*cnt) csR csR.length) dNew`
      let dNew : BitVec 64 → Prop := fun k => dHcnt k ∨ inRange bk (8 * csR.length) k
      have hNewAt := q_fmpzPolyAtCap_withDom_pack (st := stN)
        (p := sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) (cPtr := bk)
        (P := csR) (hs := hsR) (tail := []) (alloc := csR.length) (d := dNew)
        (m := memC3) hcsRNorm hhsRLen (by simp [hhsRLen]) (sb_lt58_of_lt54 hcsRLt54) hdenR
        (fun k => by dsimp only [dNew]; rw [hdHcnt k])
        (by rw [List.append_nil]; fperm hQrSl)
      -- 8. `cont = fmpz_poly_content(pool, &sturm[cnt])`
      rw [hcnt24]
      refine wp_call_spec hCont (Or.inr ?_); dsimp only [vals, Arg.val]
      refine ⟨stN, csR, csR.length, dNew, _, hwfN, fperm% hNewAt,
        fun cont stC mCont hwfC hExtNC hcontRes hmCont => ?_⟩
      dsimp only
      have hExt0C := PoolState.Extends.trans hExt0N hExtNC
      fsep_apply [sb_zArr_wd_mono hExtNC, q_fmpzPolyAtCap_withDom_mono hExtNC] at hmCont
      have hctxC := sb_pack_polyCtx (fperm% hmCont :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
         BiPool.At poolPtr stC ⋆ FlintArenaAt arenaPtr (arL.bump (8 * csR.length)) ⋆ _) mCont)
      -- Helper for failing with `sturm[cnt]` as `FmpzPolySlotCap`
      have hFailCnt : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF (arL.bump (8 * csR.length)) ⋆
           WithDom (FmpzPolyArrayAt stF sturmPtr S) dArr ⋆
           WithDom (FmpzPolySlotCap (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) csR.length) dNew ⋆
           WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64)
             (P.length + 1 - cnt.toNat - 1)) dTail' ⋆
           WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
           WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
           WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
           WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF → Q (0#64, ()) mF := by
        intro stF mF hwfF hExtF hmF
        obtain ⟨dH1', dBk', hdNewEq, hmF1⟩ := sb_fmpzPolySlotCap_weaken_hdr
          (fperm% hmF :
            (WithDom (FmpzPolySlotCap (sturmPtr +
              BitVec.ofNat 64 (24 * cnt.toNat)) csR.length) dNew ⋆ _) mF)
        have h1_c := sb_hdrSlot_to_hdrSlotsAt1
          (fperm% hmF1 :
            (WithDom (FmpzPolyHdrSlot (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))) dH1' ⋆ _) mF)
        have hTailM :=
          sb_hdrSlotsAt_withDom_merge (n1 := 1) (n2 := P.length + 1 - cnt.toNat - 1) (m := mF)
          (by rw [show sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + BitVec.ofNat 64 (24 * 1) =
                  sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64 from rfl]
              fperm h1_c)
        rw [Nat.add_sub_of_le htailPos] at hTailM
        have hQaM :=
          withDom_toMemDom (by
          fperm hTailM : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mF)
        have hQbM :=
          withDom_toMemDom (by
          fperm hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mF)
        have hQrM :=
          withDom_toMemDom (by
          fperm hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mF)
        exact sb_fail_with_array (S := S) (dArr := dArr)
          (dTail := fun k => dH1' k ∨ dTail' k)
          (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := dBk')
          (Nat.le_succ_of_le (hSlen ▸ hcntLe)) hwfF hExtF harK hExt0K
          (sb_conserves_rhs_iff hCons0K fun k => by
            have h2 := hdTailEq k
            have h3 : (dHcnt k ∨ inRange bk (8 * csR.length) k) ↔
                (dH1' k ∨ dBk' k) := hdNewEq k
            constructor
            · rintro (((hA | hT) | hQ) | hB)
              · exact Or.inl (Or.inl hA)
              · rcases h2.mp hT with hHc | hT'
                · rcases h3.mp (Or.inl hHc) with hH1 | hBk
                  · exact Or.inl (Or.inr (Or.inl hH1))
                  · exact Or.inr (Or.inr hBk)
                · exact Or.inl (Or.inr (Or.inr hT'))
              · exact Or.inr (Or.inl hQ)
              · rcases h3.mp (Or.inr hB) with hH1 | hBk
                · exact Or.inl (Or.inr (Or.inl hH1))
                · exact Or.inr (Or.inr hBk)
            · rintro ((hA | (hH1 | hT')) | (hQ | hBk))
              · exact Or.inl (Or.inl (Or.inl hA))
              · rcases h3.mpr (Or.inl hH1) with hHc | hB
                · exact Or.inl (Or.inl (Or.inr (h2.mpr (Or.inl hHc))))
                · exact Or.inr hB
              · exact Or.inl (Or.inl (Or.inr (h2.mpr (Or.inr hT'))))
              · exact Or.inl (Or.inr hQ)
              · rcases h3.mpr (Or.inr hBk) with hHc | hB
                · exact Or.inl (Or.inl (Or.inr (h2.mpr (Or.inl hHc))))
                · exact Or.inr hB)
          (by rw [hSlen]; fperm hQrM) hQ
      -- Join after `if (cont == BI_OOM || ...)` -> advance `cnt`!
      have hContPos : 0 < zPolyContent csR := zPolyContent_pos (by rw [← hcsRNorm]; exact hcsRNe)
      have hDoStep : ∀ (stF : PoolState) (Snew : FmpzPoly) (cNat : Nat) (mF : Mem 64),
          stF.Wf → st.Extends stF → 0 < cNat → zPolyIsNormal Snew →
          zPolyScale (cNat : Int) Snew = csR →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF (arL.bump (8 * csR.length)) ⋆
           WithDom (FmpzPolyArrayAt stF sturmPtr S) dArr ⋆
           WithDom (FmpzPolyAtCap stF (sturmPtr +
             BitVec.ofNat 64 (24 * cnt.toNat)) Snew csR.length) dNew ⋆
           WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64)
             (P.length + 1 - cnt.toNat - 1)) dTail' ⋆
           WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
           WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
           WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
           WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF →
          JMain (cnt + 1#64, ()) mF := by
        intro stF Snew cNat mF hwfF hExtF hcPos hSnewN hScale hmF
        have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 :=
          q_bv64_add1_toNat (sb_add1_lt64_54 hcntLtP hPlenLt)
        exact hBackMain (cnt + 1#64) mF
          (by rw [hcnt1]; exact fk_sub_dec (Nat.lt_succ_of_lt hcntLtP))
          (sb_sturm_step_inv hPlenLt hcnt2 hcntLtP hSlen hwfF hExtF harK hExt0K
            hCons0K hdTailEq hS0 hS1 hSmem hSdeg hSrel
            (by rw [← hprevEq, ← hcurrEq]; exact hdivR) hRpNe
            hdenRPos hcsRNorm hRnEq hcPos hSnewN hScale hmF)
      fbranch hcOom hcOk
      · exact hFailCnt stC mCont hwfC hExt0C (by
          have h1 := sep_mono (P' := WithDom (FmpzPolySlotCap
              (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) csR.length) dNew)
            (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
            (fperm% hctxC :
              (WithDom (FmpzPolyAtCap stC (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
                csR csR.length) dNew ⋆ _) mCont)
          fperm h1)
      · rcases hcontRes with h0 | hcontDen
        · exact absurd h0 hcOk
        · obtain ⟨hcNeZ, hcEq1⟩ := sb_fmpzPolyAt_denotes_zero_ne_one hContPos hcontDen
          refine wp_join0 (fun mF =>
            ∃ (stF : PoolState) (Snew : FmpzPoly) (cNat : Nat),
              stF.Wf ∧ st.Extends stF ∧ 0 < cNat ∧ zPolyIsNormal Snew ∧
              zPolyScale (cNat : Int) Snew = csR ∧
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF (arL.bump (8 * csR.length)) ⋆
               WithDom (FmpzPolyArrayAt stF sturmPtr S) dArr ⋆
               WithDom (FmpzPolyAtCap stF (sturmPtr +
                 BitVec.ofNat 64 (24 * cnt.toNat)) Snew csR.length) dNew ⋆
               WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64)
                 (P.length + 1 - cnt.toNat - 1)) dTail' ⋆
               WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
               WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
               WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
               WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF) ?_ ?_
          · rintro _ mF ⟨stF, Snew, cNat, hwfF, hExtF, hcPos, hSnewN, hScale, hmF⟩
            fsteps_straight; exact hDoStep stF Snew cNat mF hwfF hExtF hcPos hSnewN hScale hmF
          · intro _ hJstep
            fbranch hcNz hcZ
            · fbranch hcNe1 hcIs1
              · fsteps_straight; rw [hcnt24]
                refine sb_scalar_div_inplace_call hScalarDiv hwfC harK hcontDen
                  (Nat.le_refl _) (fperm% hctxC)
                  (fun rcD stD' mD' _ hwfD' hExtCD => ⟨?_, ?_⟩)
                · intro hrc hcnz; dsimp only; intro hsc hmD'; subst hrc
                  have hExt0D' := PoolState.Extends.trans hExt0C hExtCD
                  fsep_apply [sb_zArr_wd_mono hExtCD, q_fmpzPolyAtCap_withDom_mono hExtCD] at hmD'
                  fguard; fsteps_straight
                  exact hJstep mD' ⟨stD',
                    zPolyNormalise (csR.map fun x : Int => x.ediv (zPolyContent csR : Int)),
                    zPolyContent csR, hwfD', hExt0D', hContPos, zPolyIsNormal_normalise _,
                    hsc, fperm% hmD'⟩
                · rintro rfl hmD'
                  have hExt0D' := PoolState.Extends.trans hExt0C hExtCD
                  fsep_apply [sb_zArr_wd_mono hExtCD, q_fmpzPolyAtCap_withDom_mono hExtCD] at hmD'
                  fguard; fsteps_straight
                  exact hFailCnt stD' mD' hwfD' hExt0D' (fperm% hmD')
              · fsteps_straight
                exact hJstep mCont ⟨stC, csR, 1, hwfC, hExt0C, by decide, hcsRNorm,
                  by apply zPoly_eq_of_normal_getD (zPolyIsNormal_scale _ _) hcsRNorm
                     intro j; rw [zPolyScale_getD]
                     change (1 : Int) * _ = _; exact Int.one_mul _,
                  fperm% hctxC⟩
            · exact absurd hcZ hcNeZ
  · fsteps_straight
    exact hJ 0#64 mK ⟨wsK0, Nat.zero_le _, hwsK0Len, by simp, hmKarrB⟩

@[expose] def sbSturmRemExpr
    (ctxPtr poolPtr arenaPtr sturmPtr qa qb qr cnt : BitVec 64)
    (JBrk JMain : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_rem" (Arg.var ctxPtr,
    Arg.var qr, Arg.var qa, Arg.var qb, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qr, Arg.imm 16,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var ld,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump JBrk (Arg.var cnt, ()))
    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_neg" (Arg.var ctxPtr,
    Arg.var qr, Arg.var qr, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qr, Arg.imm 16,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 8, ()) } fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
    (Expr.ret (Arg.imm 0, ())) (sbSturmAppendExpr ctxPtr poolPtr sturmPtr qr p.fst cnt JMain))))

private theorem sb_sturm_rem_step_wp {Γ : Env}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hQRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hQNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentFullSpec)
    (hScalarDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec)
    {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr cnt : BitVec 64}
    {allocP : Nat} {st stL : PoolState} {ar arL : ArenaState}
    {P prevP currP : FmpzPoly} {S : List FmpzPoly}
    {dSturm dP dQa dQb dQr dArr dTail : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {memB2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {JBrk JMain : Cont [i64]}
    (hPlenLt : P.length < 2 ^ 54) (hqrnz : qr ≠ 0#64)
    (hcnt2 : 2 ≤ cnt.toNat) (hcntLe : cnt.toNat ≤ P.length) (hcntLtP : cnt.toNat < P.length)
    (hSlen : S.length = cnt.toNat)
    (hlastLt : cnt.toNat - 1 < S.length) (hprevLt : cnt.toNat - 2 < S.length)
    (hcurrEq : currP = S[cnt.toNat - 1]'hlastLt) (hprevEq : prevP = S[cnt.toNat - 2]'hprevLt)
    (hcurrPr : zPolyIsNormal currP ∧ currP ≠ []) (hprevPr : zPolyIsNormal prevP ∧ prevP ≠ [])
    (hcurrLeP : currP.length ≤ P.length) (hprevLeP : prevP.length ≤ P.length)
    (hS0 : S[0]? = some P) (hS1 : S[1]? = some (zPolyDeriv P))
    (hSmem : ∀ s ∈ S, zPolyIsNormal s ∧ s ≠ [])
    (hSdeg : ∀ k (hk : k < S.length), (S[k]'hk).length + k ≤ P.length)
    (hSrel : ∀ k (hk : k + 2 < S.length),
      ∃ (Q : FmpqPoly) (c : Rat), 0 < c ∧
        qPolyOfZPoly (S[k]'(Nat.lt_of_le_of_lt (Nat.le_add_right k 2) hk)) 1 =
          qPolyAdd (qPolyMul Q
              (qPolyOfZPoly (S[k + 1]'(Nat.lt_trans (Nat.lt_succ_self (k + 1)) hk)) 1))
            (qPolyNeg (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1))))
    (hcnt24 : cnt * 24 = BitVec.ofNat 64 (24 * cnt.toNat))
    (hwfL : stL.Wf) (hExtL : st.Extends stL) (harL : arL.Wf) (hExtArL : ar.Extends arL)
    (hConsL : ar.Conserves arL dSturm (fun k => (dArr k ∨ dTail k) ∨ dQa k ∨ dQb k ∨ dQr k))
    (hQbPack : (WithDom (FmpqPolyAtCap stL qb (qPolyOfZPoly currP 1) P.length) dQb ⋆
      WithDom (FmpqPolyAtCap stL qa (qPolyOfZPoly prevP 1) P.length) dQa ⋆
      FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
      WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
        (P.length + 1 - cnt.toNat)) dTail ⋆
      WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
      WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) memB2)
    (hBrk : ∀ cntE mE,
      (∃ (stE : PoolState) (arE : ArenaState) (SE : List FmpzPoly)
        (dArrE dTailE : BitVec 64 → Prop),
        cntE ≠ 0#64 ∧ SE.length = cntE.toNat ∧ cntE.toNat ≤ P.length ∧
        IsSturmChain SE P ∧ stE.Wf ∧ st.Extends stE ∧ arE.Wf ∧ ar.Extends arE ∧
        ar.Conserves arE dSturm (fun k => (dArrE k ∨ dTailE k) ∨ dQa k ∨ dQb k ∨ dQr k) ∧
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stE arE ⋆
         WithDom (FmpzPolyArrayAt stE sturmPtr SE) dArrE ⋆
         WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cntE.toNat))
           (P.length + 1 - cntE.toNat)) dTailE ⋆
         MemDom dQa ⋆ MemDom dQb ⋆ MemDom dQr ⋆
         WithDom (FmpzPolyAtCap stE pSfPtr P allocP) dP ⋆ R) mE) → JBrk (cntE, ()) mE)
    (hBackMain : ∀ cnt' mN, P.length + 1 - cnt'.toNat < P.length + 1 - cnt.toNat →
      SbMainInv ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr st ar P
        allocP dSturm dP dQa dQb dQr R cnt' mN → JMain (cnt', ()) mN)
    (hQ : ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dSturm' : BitVec 64 → Prop) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
          WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
          WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 → ∀ sturmPolys : List FmpzPoly,
        sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length → IsSturmChain sturmPolys P →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
          WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
            FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
              (P.length + 1 - cnt.toNat)) dSturm' ⋆
          WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')) :
    wp Γ Q X (sbSturmRemExpr ctxPtr poolPtr arenaPtr sturmPtr qa qb qr cnt JBrk JMain) memB2 := by
  unfold sbSturmRemExpr
  refine sb_fmpqPoly_rem_call hQRem
    (A := qPolyOfZPoly prevP 1) (B := qPolyOfZPoly currP 1)
    hwfL harL hqrnz
    (by rw [qPolyOfZPoly_length hprevPr.1 (by decide : 0 < 1)]; exact hprevLeP)
    (by rw [qPolyOfZPoly_length hcurrPr.1 (by decide : 0 < 1)]; exact hcurrLeP)
    (fperm% hQbPack) (fun rcR stR mR _ hwfR hExtLR => ⟨?_, ?_⟩)
  · rintro rfl Rp ⟨Qp, hdivR⟩ hmR
    have hExt0R := PoolState.Extends.trans hExtL hExtLR
    fsep_apply [sb_zArr_wd_mono hExtLR, q_fmpzPolyAtCap_withDom_mono hExtLR,
      sb_qPoly_wd_to_slot (p := qa), sb_qPoly_wd_to_slot (p := qb)] at hmR
    fguard; fsteps_straight
    obtain ⟨cs0, den0, _, _, _, _, hden0Pos, hcs0N, hRp0Eq, _, _, _, _, _, hQrFlat0⟩ :=
        sb_fmpqPolyAtCap_withDom_unpack (fperm% hmR :
          (WithDom (FmpqPolyAtCap stR qr Rp P.length) dQr ⋆ _) mR)
    have hldQrLen0 : loadVal mR i64 (qr + 16#64) =
          some (BitVec.ofNat 64 cs0.length) :=
        loadVal_cell64 (fperm% hQrFlat0)
    have hRpLen0 : Rp.length = cs0.length := by
        rw [hRp0Eq, qPolyOfZPoly_length hcs0N hden0Pos]
    have hRpLeP : Rp.length ≤ P.length := by
        rcases hdivR.2.2.2.1 with h0 | hlt
        · rw [h0]; exact Nat.zero_le _
        · rw [← qPolyOfZPoly_isNormal currP 1,
            qPolyOfZPoly_length hcurrPr.1 (by decide : 0 < 1)] at hlt
          exact Nat.le_trans (Nat.le_of_lt hlt) hcurrLeP
    refine wp_ld hldQrLen0 ?_; fsteps_straight
    fbranch hqr0 hqrNz
    · -- `qr->length == 0`: exact division `currP ∣ prevP` -> `break`!
        have hcs0Lt64 : cs0.length < 2 ^ 64 :=
          sb_lt64_of_lt54 (Nat.lt_of_le_of_lt (hRpLen0 ▸ hRpLeP) hPlenLt)
        have hcs0Nil : cs0 = [] := by
          cases hcs : cs0 with
          | nil => rfl
          | cons _ _ =>
            exfalso
            have h1 : (BitVec.ofNat 64 cs0.length).toNat = cs0.length := fk_ofNat64 hcs0Lt64
            rw [hqr0] at h1; rw [hcs] at h1; simp at h1
        have hRpNil : Rp = [] := by rw [hRp0Eq, hcs0Nil]; rfl
        have hdivQ : qPolyDivides (qPolyOfZPoly currP 1) (qPolyOfZPoly prevP 1) := by
          refine ⟨Qp, ?_⟩
          have h1 := hdivR.2.2.2.2
          rw [← qPolyOfZPoly_isNormal prevP 1, ← qPolyOfZPoly_isNormal currP 1, hRpNil] at h1
          rw [← qPolyOfZPoly_isNormal prevP 1]
          apply qPoly_eq_of_normal_getD (qPolyOfZPoly_isNormal prevP 1)
            (qPolyIsNormal_mul _ _)
          intro idx
          rw [h1, qPolyAdd_getD]
          simp only [List.getD_nil, Rat.add_zero]
        have hChain : IsSturmChain S P :=
          ⟨hSlen.symm ▸ hcnt2, hS0, hS1, hSmem, hSrel, fun hL hPr => Or.inr (by
            have he1 : S[S.length - 1]'hL = currP := by simp [hSlen, hcurrEq]
            have he2 : S[S.length - 2]'hPr = prevP := by simp [hSlen, hprevEq]
            rw [he1, he2]; exact hdivQ)⟩
        have hQaM := withDom_toMemDom (fperm% hmR :
          (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mR)
        have hQbM := withDom_toMemDom (fperm% hQaM :
          (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mR)
        have hQrM := withDom_toMemDom (fperm% hQbM :
          (WithDom (FmpqPolyAtCap stR qr Rp P.length) dQr ⋆ _) mR)
        fsteps_straight
        exact hBrk cnt mR ⟨stR, arL, S, dArr, dTail,
          fun h0 => by rw [h0] at hcnt2; simp at hcnt2, hSlen, hcntLe, hChain,
          hwfR, hExt0R, harL, hExtArL, hConsL, fperm% hQrM⟩
    · have hRpNe : Rp ≠ [] := fun h0 => by
        rw [h0] at hRpLen0; simp at hRpLen0
        rw [hRpLen0.symm] at hqrNz; exact hqrNz rfl
      -- 4. `fmpq_poly_neg(ctx, qr, qr)`
      refine sb_fmpqPoly_neg_inplace_call hQNeg hwfR harL hRpLeP
        (fperm% hmR) (fun rcN stN mN _ hwfN hExtRN => ⟨?_, ?_⟩)
      · rintro rfl hmN
        have hExt0N := PoolState.Extends.trans hExt0R hExtRN
        fsep_apply [sb_zArr_wd_mono hExtRN, q_fmpzPolyAtCap_withDom_mono hExtRN] at hmN
        fguard; fsteps_straight
        obtain ⟨csR, denR, cQr, hdQr, hsR, tailR, hdenRPos, hcsRNorm, hRnEq,
            hhsRLen, halR, hRcapLt, hdenR, hdQrEq, hmQrU⟩ :=
            sb_fmpqPolyAtCap_withDom_unpack (fperm% hmN :
              (WithDom (FmpqPolyAtCap stN qr (qPolyNeg Rp) P.length) dQr ⋆ _) mN)
        have hcsRlen : csR.length = Rp.length := by
            have h1 := congrArg List.length hRnEq
            rw [sb_qPolyNeg_length hdivR.2.2.1 hRpNe,
              qPolyOfZPoly_length hcsRNorm hdenRPos] at h1
            exact h1.symm
        have hcsRPos : 0 < csR.length := by
            rw [hcsRlen]; exact List.length_pos_iff.mpr hRpNe
        have hcsRNe : csR ≠ [] := List.ne_nil_of_length_pos hcsRPos
        have hcsRLt58 : csR.length < 2 ^ 58 :=
          sb_lt58_of_lt54 (Nat.lt_of_le_of_lt (hcsRlen ▸ hRpLeP) hPlenLt)
        have hcsRLenBv : (BitVec.ofNat 64 csR.length).toNat = csR.length := fk_ofNat58 hcsRLt58
        have hldQrLen1 : loadVal mN i64 (qr + 16#64) =
              some (BitVec.ofNat 64 csR.length) :=
            loadVal_cell64 (fperm% hmQrU)
        have hcsR8 : BitVec.ofNat 64 csR.length * 8 = BitVec.ofNat 64 (8 * csR.length) :=
          fk_mul8_ofNat csR.length
        have h8lt64 : 8 * csR.length < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hcsRLt58 (by decide)) (by decide)
        have halCsR8 :
              (((if (BitVec.ofNat 64 csR.length * 8).toNat = 0 then 8
                 else (BitVec.ofNat 64 csR.length * 8).toNat) + 7) / 8) * 8 =
                8 * csR.length := by
            rw [hcsR8, fk_ofNat64 h8lt64]
            simp only [Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 8) hcsRPos), ↓reduceIte]
            rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero,
              Nat.mul_comm]
        -- 5. `bk = fmpz_poly_arena_alloc(arena, qr->length * 8)`
        refine wp_ld hldQrLen1 ?_; fsteps_straight
        unfold FlintPolyCtxPtrs at hmQrU
        refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨arL, _, harL, fperm% hmQrU, fun bk mK hbkRes => ?_⟩
        dsimp only; rw [halCsR8] at hbkRes
        fbranch hbk0 hbkNz
        · rcases hbkRes with ⟨_, hmK⟩ | ⟨_, hne, _⟩
          · have hQrBack := sb_fmpqPolySlotCap_withDom_pack (p := qr) (cPtr := cQr)
                (hd := hdQr) (n := csR.length) (alloc := P.length) (ws := hsR ++ tailR)
                (by rw [List.length_append, hhsRLen]; exact Nat.le_add_right _ _)
                (by simp [halR]) hRcapLt hdQrEq
                (fperm% hmK : (cell64 qr cQr ⋆ cell64 (qr + 8#64) hdQr ⋆
                  cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆
                  cell64 (qr + 24#64) (BitVec.ofNat 64 P.length) ⋆
                  array64 cQr (hsR ++ tailR) ⋆ _) mK)
            have hQaM := withDom_toMemDom (fperm% hQrBack :
                (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mK)
            have hQbM := withDom_toMemDom (fperm% hQaM :
                (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mK)
            have hQrM := withDom_toMemDom (fperm% hQbM :
                (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mK)
            have hctxK := sb_pack_polyCtx (fperm% hQrM :
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                 BiPool.At poolPtr stN ⋆ FlintArenaAt arenaPtr arL ⋆ _) mK)
            exact sb_fail_with_array (S := S) (dArr := dArr) (dTail := dTail)
                (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := fun _ => False)
                (Nat.le_succ_of_le (hSlen ▸ hcntLe))
                hwfN hExt0N harL hExtArL
                (by intro k; simpa only [or_false] using hConsL k)
                (by rw [memDom_empty, hSlen]; fperm hctxK) hQ
          · exact absurd hbk0 hne
        · rcases hbkRes with ⟨h0, _⟩ | ⟨hbkEq, _, _, harK, hExtLK, hmK⟩
          · exact absurd h0 hbkNz
          have hExt0K := ArenaState.Extends.trans hExtArL hExtLK
          have hConsLK := sb_conserves_bump (ar0 := arL) (al := 8 * csR.length)
              (d := inRange bk (8 * csR.length)) (fun k => by rw [hbkEq])
          have hCons0K := sb_conserves_merge harK hExtArL hExtLK hConsL hConsLK
          obtain ⟨wsK0, hwsK0Len, hmKarr⟩ := sb_region_to_array64_sep csR.length bk
              hcsRLt58 (fperm% hmK : (region bk (8 * csR.length) ⋆ _) mK)
          -- 6. Copy loop `while (i < qr->length) { bk[i] = qr->coeffs[i]; i++; }`
          exact sb_sturm_append_step_wp hCont hScalarDiv hPlenLt hcnt2 hcntLe hcntLtP
              hSlen hlastLt hprevLt hcurrEq hprevEq hcurrPr hprevPr hS0 hS1 hSmem hSdeg hSrel
              hdivR hRpNe hRpLeP hdenRPos hcsRNorm hRnEq hhsRLen halR hRcapLt hdenR
              hdQrEq hcsRlen hcsRPos hcsRNe hcsRLenBv hcnt24 hwfN hExt0N harK hExt0K
              hCons0K hwsK0Len (fperm% hmKarr) hBackMain hQ
      · rintro rfl hmN
        have hExt0N := PoolState.Extends.trans hExt0R hExtRN
        fsep_apply [sb_zArr_wd_mono hExtRN, q_fmpzPolyAtCap_withDom_mono hExtRN] at hmN
        have hQaM := withDom_toMemDom (fperm% hmN :
          (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mN)
        have hQbM := withDom_toMemDom (fperm% hQaM :
          (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mN)
        have hQrM := withDom_toMemDom (fperm% hQbM :
          (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mN)
        fguard; fsteps_straight
        exact sb_fail_with_array (S := S) (dArr := dArr) (dTail := dTail)
          (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := fun _ => False)
          (Nat.le_succ_of_le (hSlen ▸ hcntLe))
          hwfN hExt0N harL hExtArL
          (by intro k; simpa only [or_false] using hConsL k)
          (by rw [memDom_empty, hSlen]; fperm hQrM) hQ
  · rintro rfl hmR
    have hExt0R := PoolState.Extends.trans hExtL hExtLR
    fsep_apply [sb_zArr_wd_mono hExtLR, q_fmpzPolyAtCap_withDom_mono hExtLR] at hmR
    have hQaM := withDom_toMemDom (fperm% hmR :
      (WithDom (FmpqPolyAtCap stR qa (qPolyOfZPoly prevP 1) P.length) dQa ⋆ _) mR)
    have hQbM := withDom_toMemDom (fperm% hQaM :
      (WithDom (FmpqPolyAtCap stR qb (qPolyOfZPoly currP 1) P.length) dQb ⋆ _) mR)
    have hQrM := withDom_toMemDom (fperm% hQbM :
      (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mR)
    fguard; fsteps_straight
    exact sb_fail_with_array (S := S) (dArr := dArr) (dTail := dTail)
      (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := fun _ => False)
      (Nat.le_succ_of_le (hSlen ▸ hcntLe))
      hwfR hExt0R harL hExtArL
      (by intro k; simpa only [or_false] using hConsL k)
      (by rw [memDom_empty, hSlen]; fperm hQrM) hQ

@[expose] def sbSturmMainLoopExpr
    (ctxPtr poolPtr arenaPtr sturmPtr qa qb qr pLenBv : BitVec 64)
    (J : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 24,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_3.fst, Arg.imm 8,
      ()) } fun p_4 => Expr.load i64 (Arg.var p_4.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var ld,
      Arg.imm 1, ()) } fun p_5 => Expr.jnz (Arg.var p_5.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var (pLenBv), ()) } fun p_6 => Expr.jnz (Arg.var p_6.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.fst, Arg.imm 2,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 24,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_10.fst, Arg.imm 24,
      ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var sturmPtr, Arg.var p_11.fst,
      ()) } fun p_12 => Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_13 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_9.fst, Arg.imm 8,
      ()) } fun p_14 => Expr.load i64 (Arg.var p_14.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_13.fst, Arg.var ld, ()) } fun p_15 =>
    Expr.jnz (Arg.var p_15.fst) (Expr.load i64 (Arg.var qa) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_13.fst, Arg.imm 8,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var p_9.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_13.fst, Arg.imm 8,
      ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_16.fst,
      ()) } fun p_17 => Expr.load i64 (Arg.var p_17.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js_1.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_9.fst, Arg.imm 8,
      ()) } fun p_16 => Expr.load i64 (Arg.var p_16.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qa, Arg.imm 16,
      ()) } fun p_17 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_17.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qa, Arg.imm 8,
      ()) } fun p_18 =>
    Expr.store (t := i64) (Arg.imm 3) (Arg.var p_18.fst) (Expr.group (sig := [[i64]]) (fun Js_2 =>
    Blocks.cons (fun p_19 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_12.fst, Arg.imm 8,
      ()) } fun p_20 => Expr.load i64 (Arg.var p_20.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_19.fst, Arg.var ld, ()) } fun p_21 =>
    Expr.jnz (Arg.var p_21.fst) (Expr.load i64 (Arg.var qb) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_19.fst, Arg.imm 8,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var p_12.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_19.fst, Arg.imm 8,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_22.fst,
      ()) } fun p_23 => Expr.load i64 (Arg.var p_23.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_19.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js_2.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_12.fst, Arg.imm 8,
      ()) } fun p_22 => Expr.load i64 (Arg.var p_22.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qb, Arg.imm 16,
      ()) } fun p_23 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_23.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var qb, Arg.imm 8,
      ()) } fun p_24 =>
    Expr.store (t :=
      i64) (Arg.imm 3) (Arg.var p_24.fst) (sbSturmRemExpr ctxPtr poolPtr arenaPtr sturmPtr
    qa qb qr p.fst J Js.fst)))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ()))))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())) (Expr.jump J (Arg.var p.fst, ())))
    (Expr.jump J (Arg.var p.fst, ()))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 2, ())

theorem sb_sturm_main_loop_wp {Γ : Env}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hQRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hQNeg : Γ.Has "fmpq_poly_neg" fmpqPolyNegSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentFullSpec)
    (hScalarDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec)
    {ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr : BitVec 64}
    {allocP : Nat} {st stD : PoolState} {ar arD : ArenaState}
    {P : FmpzPoly}
    {dSturm dP dQa dQb dQr dH0 d0 dH1 d1 dHtail0 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mD : Mem 64} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64]}
    (hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hPnorm : zPolyIsNormal P)
    (hPne : P ≠ []) (hqrnz : qr ≠ 0#64)
    (hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length)
    (hDn : zPolyIsNormal (zPolyDeriv P)) (hDne : zPolyDeriv P ≠ [])
    (hDlen : (zPolyDeriv P).length + 1 = P.length)
    (hwfD : stD.Wf) (hExtD : st.Extends stD) (har5 : arD.Wf) (hExt05 : ar.Extends arD)
    (hConsInit : ar.Conserves arD dSturm
      (fun k => (((dH0 k ∨ d0 k) ∨ dH1 k ∨ d1 k) ∨ dHtail0 k) ∨ dQa k ∨ dQb k ∨ dQr k))
    (hArr2' : (WithDom (FmpzPolyArrayAt stD sturmPtr [P, zPolyDeriv P])
        (fun k => (dH0 k ∨ d0 k) ∨ dH1 k ∨ d1 k) ⋆
      FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stD arD ⋆
      WithDom (FmpzPolyHdrSlotsAt (sturmPtr + 48#64) (P.length + 1 - 2)) dHtail0 ⋆
      WithDom (FmpqPolySlotCap qa P.length) dQa ⋆
      WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
      WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
      WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R) mD)
    (hBrk : ∀ cntE mE,
      (∃ (stE : PoolState) (arE : ArenaState) (SE : List FmpzPoly)
        (dArrE dTailE : BitVec 64 → Prop),
        cntE ≠ 0#64 ∧ SE.length = cntE.toNat ∧ cntE.toNat ≤ P.length ∧
        IsSturmChain SE P ∧ stE.Wf ∧ st.Extends stE ∧ arE.Wf ∧ ar.Extends arE ∧
        ar.Conserves arE dSturm (fun k => (dArrE k ∨ dTailE k) ∨ dQa k ∨ dQb k ∨ dQr k) ∧
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stE arE ⋆
         WithDom (FmpzPolyArrayAt stE sturmPtr SE) dArrE ⋆
         WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cntE.toNat))
           (P.length + 1 - cntE.toNat)) dTailE ⋆
         MemDom dQa ⋆ MemDom dQb ⋆ MemDom dQr ⋆
         WithDom (FmpzPolyAtCap stE pSfPtr P allocP) dP ⋆ R) mE) → J (cntE, ()) mE)
    (hQ : ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dSturm' : BitVec 64 → Prop) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dSturm dSturm' →
      (cnt = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
          WithDom (FmpzPolyHdrSlotsAt sturmPtr (P.length + 1)) dSturm' ⋆
          WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (0#64, ()) m') ∧
      (cnt ≠ 0#64 → ∀ sturmPolys : List FmpzPoly,
        sturmPolys.length = cnt.toNat → cnt.toNat ≤ P.length → IsSturmChain sturmPolys P →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
          WithDom (FmpzPolyArrayAt st' sturmPtr sturmPolys ⋆
            FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
              (P.length + 1 - cnt.toNat)) dSturm' ⋆
          WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' → Q (cnt, ()) m')) :
    wp Γ Q X (sbSturmMainLoopExpr ctxPtr poolPtr arenaPtr sturmPtr qa qb qr
      (BitVec.ofNat 64 P.length) J) mD := by
  unfold sbSturmMainLoopExpr
  fwhile_vars (μ := fun cnt => P.length + 1 - cnt.toNat)
    (inv := fun cnt mL =>
      SbMainInv ctxPtr poolPtr arenaPtr sturmPtr pSfPtr qa qb qr st ar P
        allocP dSturm dP dQa dQb dQr R cnt mL)
  · rintro ⟨stL, arL, S, dArr, dTail, hcnt2, hcntLe, hSlen, hwfL, hExtL,
      harL, hExtArL, hConsL, hS0, hS1, hSmem, hSdeg, hSrel, hmL⟩
    let JMain := J
    let hBackMain := hBack
    have hcm1 : (cnt - 1) * 24 = BitVec.ofNat 64 (24 * (cnt.toNat - 1)) :=
      sb_sub_bv_mul24 (Nat.le_trans (by decide) hcnt2) (by decide)
    have hcm2 : (cnt - 2) * 24 = BitVec.ofNat 64 (24 * (cnt.toNat - 2)) :=
      sb_sub_bv_mul24 hcnt2 (by decide)
    have hcnt24 : cnt * 24 = BitVec.ofNat 64 (24 * cnt.toNat) := sb_mul24_bv cnt
    have hlastLt : cnt.toNat - 1 < S.length := hSlen.symm ▸ sb_sub1_lt hcnt2
    have hprevLt : cnt.toNat - 2 < S.length := hSlen.symm ▸ sb_sub2_lt hcnt2
    let currP := S[cnt.toNat - 1]'hlastLt
    let prevP := S[cnt.toNat - 2]'hprevLt
    have hcurrPr := hSmem currP (List.getElem_mem hlastLt)
    have hprevPr := hSmem prevP (List.getElem_mem hprevLt)
    have hcurrLeP : currP.length ≤ P.length :=
      Nat.le_trans (Nat.le_add_right _ _) (hSdeg (cnt.toNat - 1) hlastLt)
    have hprevLeP : prevP.length ≤ P.length :=
      Nat.le_trans (Nat.le_add_right _ _) (hSdeg (cnt.toNat - 2) hprevLt)
    have hcurrLt54 : currP.length < 2 ^ 54 := Nat.lt_of_le_of_lt hcurrLeP hPlenLt
    have hprevLt54 : prevP.length < 2 ^ 54 := Nat.lt_of_le_of_lt hprevLeP hPlenLt
    have hcurrLenBv : (BitVec.ofNat 64 currP.length).toNat = currP.length :=
      fk_ofNat64 (sb_lt64_of_lt54 hcurrLt54)
    have hprevLenBv : (BitVec.ofNat 64 prevP.length).toNat = prevP.length :=
      fk_ofNat64 (sb_lt64_of_lt54 hprevLt54)
    obtain ⟨cCurr, hsCurr, hhsCurrLen, hdenCurr, hldCurrC, hldCurrLen, hldCurrEl⟩ :=
      sb_sturm_elem_loads hlastLt (fperm% hmL :
        (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mL)
    obtain ⟨cPrev, hsPrev, hhsPrevLen, hdenPrev, hldPrevC, hldPrevLen, hldPrevEl⟩ :=
      sb_sturm_elem_loads hprevLt (fperm% hmL :
        (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mL)
    fsteps_straight; rw [hcm1]
    refine wp_ld (v := BitVec.ofNat 64 currP.length) hldCurrLen ?_; fsteps_straight
    fbranch hgt1 hle1
    · fbranch hcntLeB hcntGtB
      · -- Body: copy `prev` -> `qa`, `curr` -> `qb`, rem, neg, `bk`, content, scalar_div
        have hcurrGt1 : 1 < currP.length := by
          rw [hcurrLenBv, show (1 : BitVec 64).toNat = 1 from rfl] at hgt1; exact hgt1
        have hcntLtP : cnt.toNat < P.length := by
          have hdeg := hSdeg (cnt.toNat - 1) hlastLt
          have h2 : 2 + (cnt.toNat - 1) ≤ P.length :=
            Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_of_lt hcurrGt1) _) hdeg
          have h3 : cnt.toNat + 1 ≤ P.length := by
            rw [Nat.add_comm 2, show 2 = 1 + 1 from rfl, ← Nat.add_assoc,
              Nat.sub_add_cancel (Nat.le_trans (by decide) hcnt2)] at h2
            exact h2
          exact Nat.lt_of_succ_le h3
        -- 1. Copy `prev` -> `qa`
        obtain ⟨cQa, hdQa, nQa, wsQa, _, hwsQaLen, _, hdQaEq, hmQaU⟩ :=
          sb_fmpqPolySlotCap_withDom_unpack
            (fperm% hmL : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mL)
        have hmQaB : (cell64 qa cQa ⋆ array64 cQa wsQa ⋆
            WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
            SbCopyPolyBg qa hdQa nQa P.length ctxPtr poolPtr arenaPtr sturmPtr pSfPtr
              stL arL P allocP cnt.toNat dTail dP
              (WithDom (FmpqPolySlotCap qb P.length) dQb)
              (WithDom (FmpqPolySlotCap qr P.length) dQr) R) mL := by
          unfold SbCopyPolyBg; fperm hmQaU
        fsteps_straight; rw [hcm2]
        fwhile_vars (μ := fun i => prevP.length - i.toNat)
          (inv := fun i mA =>
            ∃ wsA : List (BitVec 64), i.toNat ≤ prevP.length ∧ wsA.length = P.length ∧
              BigIntListDenotes stL (wsA.take i.toNat) (prevP.take i.toNat) ∧
              (cell64 qa cQa ⋆ array64 cQa wsA ⋆
               WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
               SbCopyPolyBg qa hdQa nQa P.length ctxPtr poolPtr arenaPtr sturmPtr pSfPtr
                 stL arL P allocP cnt.toNat dTail dP
                 (WithDom (FmpqPolySlotCap qb P.length) dQb)
                 (WithDom (FmpqPolySlotCap qr P.length) dQr) R) mA)
        · rintro ⟨wsA, hiLe, hwsALen, hdenA, hmA⟩
          obtain ⟨cP', hsP', hlenP', hdenP', hldCP', hldLP', hldElP'⟩ :=
            sb_sturm_elem_loads hprevLt (fperm% hmA :
              (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mA)
          fsteps_straight; refine wp_ld hldLP' ?_; fsteps_straight
          fbranch hiltA higeA
          · have hiNat : i.toNat < prevP.length := by rw [hprevLenBv] at hiltA; exact hiltA
            change hsP'.length = prevP.length at hlenP'
            have hiHP : i.toNat < hsP'.length := hlenP'.symm ▸ hiNat
            have hiWA : i.toNat < wsA.length := hwsALen.symm ▸ Nat.lt_of_lt_of_le hiNat hprevLeP
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := sb_mul8_bv i
            have hldCQ : loadVal mA i64 qa = some cQa := loadVal_cell64 (fperm% hmA)
            obtain ⟨hsSt, hmSt⟩ := store_array64 (hsP'[i.toNat]'hiHP)
              hiWA (fperm% hmA : (array64 cQa wsA ⋆ _) mA)
            fsteps_straight; refine wp_ld hldCQ ?_; fsteps_straight
            refine wp_ld hldCP' ?_; fsteps_straight
            rw [hi8]; refine wp_ld (hldElP' i.toNat hiNat) ?_; fsteps_straight
            refine wp_st hsSt ?_; fsteps_straight
            have hcurDen := BigIntListDenotes.getElem hdenP' i.toNat hiHP hiNat
            have hden' := sb_bigIntListDenotes_take_set hiNat hiWA hdenA hcurDen
            have hi1 := q_bv64_add1_toNat (sb_add1_lt64_54 hiNat hprevLt54)
            exact hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hiNat)
              ⟨wsA.set i.toNat (hsP'[i.toNat]'hiHP),
                by rw [hi1]; exact Nat.succ_le_of_lt hiNat, by simp [hwsALen],
                by rw [hi1]; exact hden', fperm% hmSt⟩
          · have hiEq : i.toNat = prevP.length := by
              rw [hprevLenBv] at higeA; exact Nat.le_antisymm hiLe higeA
            rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hdenA
            unfold SbCopyPolyBg at hmA
            obtain ⟨hsQaL, mA1⟩ := store_cell64 (BitVec.ofNat 64 prevP.length)
              (fperm% hmA : (cell64 (qa + 16#64) (BitVec.ofNat 64 nQa) ⋆ _) mA)
            fsteps_straight; refine wp_ld hldLP' ?_; fsteps_straight
            refine wp_st hsQaL ?_; fsteps_straight
            generalize storeMem mA i64 (qa + 16#64) (BitVec.ofNat 64 prevP.length) = memA1 at mA1 ⊢
            obtain ⟨hsQaD, mA2⟩ := store_cell64 3#64
              (fperm% mA1 : (cell64 (qa + 8#64) hdQa ⋆ _) memA1)
            refine wp_st_imm hsQaD ?_; fsteps_straight
            generalize storeMem memA1 i64 (qa + 8#64) 3#64 = memA2 at mA2 ⊢
            have hQaPack := sb_fmpqPolyAtCap_withDom_pack_den1 hprevPr.1
              (List.length_take_of_le (hwsALen.symm ▸ hprevLeP))
              (by rw [List.length_take_of_le (hwsALen.symm ▸ hprevLeP), List.length_drop,
                    hwsALen, Nat.add_sub_of_le hprevLeP])
              (sb_lt58_of_lt54 hPlenLt) hdenA hdQaEq
              (by rw [List.take_append_drop]; fperm mA2 :
                (cell64 qa cQa ⋆ cell64 (qa + 8#64) 3#64 ⋆
                 cell64 (qa + 16#64) (BitVec.ofNat 64 prevP.length) ⋆
                 cell64 (qa + 24#64) (BitVec.ofNat 64 P.length) ⋆
                 array64 cQa (wsA.take prevP.length ++ wsA.drop prevP.length) ⋆ _) memA2)
            -- 2. Copy `curr` -> `qb`
            obtain ⟨cQb, hdQb, nQb, wsQb, _, hwsQbLen, _, hdQbEq, hmQbU⟩ :=
              sb_fmpqPolySlotCap_withDom_unpack
                (fperm% hQaPack : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) memA2)
            have hmQbB : (cell64 qb cQb ⋆ array64 cQb wsQb ⋆
                WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
                SbCopyPolyBg qb hdQb nQb P.length ctxPtr poolPtr arenaPtr sturmPtr pSfPtr
                  stL arL P allocP cnt.toNat dTail dP
                  (WithDom (FmpqPolyAtCap stL qa (qPolyOfZPoly prevP 1) P.length) dQa)
                  (WithDom (FmpqPolySlotCap qr P.length) dQr) R) memA2 := by
              unfold SbCopyPolyBg; fperm hmQbU
            fwhile_vars (μ := fun i => currP.length - i.toNat)
              (inv := fun i mB =>
                ∃ wsB : List (BitVec 64), i.toNat ≤ currP.length ∧ wsB.length = P.length ∧
                  BigIntListDenotes stL (wsB.take i.toNat) (currP.take i.toNat) ∧
                  (cell64 qb cQb ⋆ array64 cQb wsB ⋆
                   WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
                   SbCopyPolyBg qb hdQb nQb P.length ctxPtr poolPtr arenaPtr sturmPtr pSfPtr
                     stL arL P allocP cnt.toNat dTail dP
                     (WithDom (FmpqPolyAtCap stL qa (qPolyOfZPoly prevP 1) P.length) dQa)
                     (WithDom (FmpqPolySlotCap qr P.length) dQr) R) mB)
            · rintro ⟨wsB, hiLeB, hwsBLen, hdenB, hmB⟩
              obtain ⟨cC', hsC', hlenC', hdenC', hldCC', hldLC', hldElC'⟩ :=
                sb_sturm_elem_loads hlastLt (fperm% hmB :
                  (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mB)
              fsteps_straight; rw [hcm1]; refine wp_ld hldLC' ?_; fsteps_straight
              fbranch hiltB higeB
              · have hiNat : i.toNat < currP.length := by rw [hcurrLenBv] at hiltB; exact hiltB
                change hsC'.length = currP.length at hlenC'
                have hiHC : i.toNat < hsC'.length := hlenC'.symm ▸ hiNat
                have hiWB : i.toNat < wsB.length := hwsBLen.symm ▸ Nat.lt_of_lt_of_le hiNat hcurrLeP
                have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := sb_mul8_bv i
                have hldCQ : loadVal mB i64 qb = some cQb := loadVal_cell64 (fperm% hmB)
                obtain ⟨hsSt, hmSt⟩ := store_array64 (hsC'[i.toNat]'hiHC)
                  hiWB (fperm% hmB : (array64 cQb wsB ⋆ _) mB)
                fsteps_straight; refine wp_ld hldCQ ?_; fsteps_straight
                refine wp_ld hldCC' ?_; fsteps_straight
                rw [hi8]; refine wp_ld (hldElC' i.toNat hiNat) ?_; fsteps_straight
                refine wp_st hsSt ?_; fsteps_straight
                have hcurDen := BigIntListDenotes.getElem hdenC' i.toNat hiHC hiNat
                have hden' := sb_bigIntListDenotes_take_set hiNat hiWB hdenB hcurDen
                have hi1 := q_bv64_add1_toNat (sb_add1_lt64_54 hiNat hcurrLt54)
                exact hBack (i + 1#64) _ (by rw [hi1]; exact fk_sub_dec hiNat)
                  ⟨wsB.set i.toNat (hsC'[i.toNat]'hiHC),
                    by rw [hi1]; exact Nat.succ_le_of_lt hiNat, by simp [hwsBLen],
                    by rw [hi1]; exact hden', fperm% hmSt⟩
              · have hiEq : i.toNat = currP.length := by
                  rw [hcurrLenBv] at higeB; exact Nat.le_antisymm hiLeB higeB
                rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hdenB
                unfold SbCopyPolyBg at hmB
                obtain ⟨hsQbL, mB1⟩ := store_cell64 (BitVec.ofNat 64 currP.length)
                  (fperm% hmB : (cell64 (qb + 16#64) (BitVec.ofNat 64 nQb) ⋆ _) mB)
                fsteps_straight; refine wp_ld hldLC' ?_; fsteps_straight
                refine wp_st hsQbL ?_; fsteps_straight
                generalize storeMem mB i64 (qb + 16#64) (BitVec.ofNat 64 currP.length) =
                  memB1 at mB1 ⊢
                obtain ⟨hsQbD, mB2⟩ := store_cell64 3#64
                  (fperm% mB1 : (cell64 (qb + 8#64) hdQb ⋆ _) memB1)
                refine wp_st_imm hsQbD ?_; fsteps_straight
                generalize storeMem memB1 i64 (qb + 8#64) 3#64 = memB2 at mB2 ⊢
                have hQbPack := sb_fmpqPolyAtCap_withDom_pack_den1 hcurrPr.1
                  (List.length_take_of_le (hwsBLen.symm ▸ hcurrLeP))
                  (by rw [List.length_take_of_le (hwsBLen.symm ▸ hcurrLeP), List.length_drop,
                        hwsBLen, Nat.add_sub_of_le hcurrLeP])
                  (sb_lt58_of_lt54 hPlenLt) hdenB hdQbEq
                  (by rw [List.take_append_drop]; fperm mB2 :
                    (cell64 qb cQb ⋆ cell64 (qb + 8#64) 3#64 ⋆
                     cell64 (qb + 16#64) (BitVec.ofNat 64 currP.length) ⋆
                     cell64 (qb + 24#64) (BitVec.ofNat 64 P.length) ⋆
                     array64 cQb (wsB.take currP.length ++ wsB.drop currP.length) ⋆ _) memB2)
                -- 3. `fmpq_poly_rem(ctx, qr, qa, qb)`
                exact sb_sturm_rem_step_wp hArenaAlloc hQRem hQNeg hCont hScalarDiv
                  hPlenLt hqrnz hcnt2 hcntLe hcntLtP hSlen hlastLt hprevLt rfl rfl
                  hcurrPr hprevPr hcurrLeP hprevLeP hS0 hS1 hSmem hSdeg hSrel hcnt24
                  hwfL hExtL harL hExtArL hConsL (fperm% hQbPack)
                  hBrk hBackMain hQ
            · fsteps_straight
              exact hJ 0#64 memA2 ⟨wsQb, Nat.zero_le _, hwsQbLen, trivial, hmQbB⟩
        · fsteps_straight
          exact hJ 0#64 mL ⟨wsQa, Nat.zero_le _, hwsQaLen, trivial, hmQaB⟩
      · exact absurd (hPlenBv.symm ▸ hcntLe) (Nat.not_le_of_gt hcntGtB)
    · -- Exit `while` (`currP.length ≤ 1`): since `currP ≠ []`, `currP.length = 1`!
      have hcurr1 : currP.length = 1 := by
        rw [hcurrLenBv, show (1 : BitVec 64).toNat = 1 from rfl] at hle1
        exact Nat.le_antisymm hle1 (List.length_pos_iff.mpr hcurrPr.2)
      have hChain : IsSturmChain S P :=
        ⟨hSlen.symm ▸ hcnt2, hS0, hS1, hSmem, hSrel, fun hL _ => Or.inl (by
          have heq : S[S.length - 1]'hL = currP := by simp [currP, hSlen]
          rw [heq]; exact hcurr1)⟩
      have hQaM := withDom_toMemDom (fperm% hmL :
        (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mL)
      have hQbM := withDom_toMemDom (fperm% hQaM :
        (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mL)
      have hQrM := withDom_toMemDom (fperm% hQbM :
        (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mL)
      fsteps_straight
      exact hBrk cnt mL ⟨stL, arL, S, dArr, dTail,
        fun h0 => by rw [h0] at hcnt2; simp at hcnt2, hSlen, hcntLe, hChain,
        hwfL, hExtL, harL, hExtArL, hConsL, fperm% hQrM⟩
  · fsteps_straight
    exact hJ 2#64 mD ⟨stD, arD, [P, zPolyDeriv P],
      fun k => (dH0 k ∨ d0 k) ∨ dH1 k ∨ d1 k, dHtail0,
      by decide, hPge2, by simp, hwfD, hExtD, har5, hExt05,
      hConsInit,
      rfl, rfl,
      fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl; exact ⟨hPnorm, hPne⟩; exact ⟨hDn, hDne⟩,
      fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk
        match k with
        | 0 => simp
        | 1 => simp [hDlen]
        | m + 2 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 2 m)),
      fun k hk => absurd hk (by simp),
      by rw [show BitVec.ofNat 64 (24 * (2#64 : BitVec 64).toNat) = 48#64 from rfl,
            show (2#64 : BitVec 64).toNat = 2 from rfl]
         fperm hArr2'⟩

end

end LeanQbe.T.Examples.Flint.Proofs
