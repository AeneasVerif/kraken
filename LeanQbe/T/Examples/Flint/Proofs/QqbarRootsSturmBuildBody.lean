/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Pure Mathematical & Arena Conservation Helpers -/

theorem sb_zPolyDeriv_props {P : FmpzPoly} (hnorm : zPolyIsNormal P) (h2 : 2 ≤ P.length) :
    zPolyIsNormal (zPolyDeriv P) ∧ zPolyDeriv P ≠ [] ∧ (zPolyDeriv P).length = P.length - 1 := by
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdn : zPolyIsNormal (zPolyDeriv P) := by
    cases P with | nil => rfl | cons _ cs => exact zPolyIsNormal_normalise _
  have hlast : P.getD (P.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hnorm hPne
  have hget : (zPolyDeriv P).getD (P.length - 2) 0 ≠ 0 := by
    rw [zPolyDeriv_getD, show P.length - 2 + 1 = P.length - 1 by omega]
    exact Int.mul_ne_zero (by omega : ((P.length - 1 : Nat) : Int) ≠ 0) hlast
  have hdne : zPolyDeriv P ≠ [] := by
    intro h0; rw [h0] at hget; simp at hget
  have hge : P.length - 1 ≤ (zPolyDeriv P).length := by
    by_cases hlt : P.length - 2 < (zPolyDeriv P).length
    · omega
    · exfalso; exact hget (list_getD_eq_zero_of_le (by omega))
  have hle : (zPolyDeriv P).length ≤ P.length - 1 := by
    cases hPc : P with
    | nil => rw [hPc] at h2; simp at h2
    | cons _ cs =>
      unfold zPolyDeriv
      have h1 := zPolyNormalise_length_le (zPolyDerivAux 1 cs)
      have h2' : ∀ (idx : Nat) (l : FmpzPoly), (zPolyDerivAux idx l).length = l.length := by
        intro idx l; induction l generalizing idx with
        | nil => rfl | cons _ _ ih => simp [zPolyDerivAux, ih]
      rw [h2'] at h1; simp at h1 ⊢; omega
  exact ⟨hdn, hdne, by omega⟩

theorem sb_qPolyNeg_getD (p : FmpqPoly) (i : Nat) :
    (qPolyNeg p).getD i 0 = -(p.getD i 0) := by
  unfold qPolyNeg
  rw [qPolyNormalise_getD]
  by_cases hi : i < p.length
  · have hm : i < (p.map fun x => -x).length := by simp [hi]
    rw [list_getD_lt hm, List.getElem_map, list_getD_lt hi]
  · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl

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
      intro h0; apply hlast; grind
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
  have hqbNe : qPolyOfZPoly curr 1 ≠ [] := fun h0 =>
    hcurrNe ((qPolyOfZPoly_eq_nil_iff hcurrN (by decide)).mp h0)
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
  have hnegLen : (qPolyNeg Rp).length = Rp.length := by
    unfold qPolyNeg
    have hmapN : qPolyIsNormal (Rp.map fun x => -x) := by
      cases hRc : Rp with
      | nil => exact absurd hRc hRpNe
      | cons hd tl =>
        have hlast := qPolyIsNormal_last_ne_zero hRpNorm hRpNe
        apply qPolyIsNormal_of_last_ne_zero; intro _
        have hltM : (List.map (fun x : Rat => -x) (hd :: tl)).length - 1 <
            (List.map (fun x : Rat => -x) (hd :: tl)).length := by simp
        have hltR : (hd :: tl).length - 1 < (hd :: tl).length := by simp
        rw [list_getD_lt hltM]
        simp only [List.length_map, List.getElem_map]
        rw [← list_getD_lt (d := (0 : Rat)) hltR, ← hRc]
        intro h0; apply hlast; grind
    rw [← hmapN, List.length_map]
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
    have hcnz : ((cNat : Int)) ≠ 0 := by omega
    have h1 : zPolyScale (cNat : Int) Snew = zPolyMul [(cNat : Int)] Snew :=
      zPolyScale_eq_mul_const _ _
    have hcN : zPolyIsNormal [(cNat : Int)] :=
      zPolyIsNormal_of_last_ne_zero (Or.inr (by simpa using hcnz))
    have hml := zPolyMul_lead_length hcN hSnewN (by simp) hSnewNe
    rw [← h1, hscale] at hml; simp at hml; omega
  have hratioPos : (0 : Rat) < (cNat : Rat) / (den : Rat) := by
    have h1 : (0 : Rat) < (cNat : Rat) := Rat.natCast_pos.mpr hcPos
    have h2 : (0 : Rat) < (den : Rat) := Rat.natCast_pos.mpr hdenPos
    have h3 : (0 : Rat) < ((den : Rat))⁻¹ := Rat.inv_pos.mpr h2
    rw [Rat.div_def]; exact Rat.mul_pos h1 h3
  refine ⟨hSnewNe, by omega, (cNat : Rat) / (den : Rat), hratioPos, ?_⟩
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
  have hdenNe : (den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hdenPos)
  have h3 : Rp.getD i 0 = -(((cNat : Rat) / (den : Rat)) * ((Snew.getD i 0 : Rat) / 1)) := by
    rw [Rat.div_def] at h1
    have h1d : ((Snew.getD i 0 : Rat) / 1) = (Snew.getD i 0 : Rat) := by grind
    rw [Rat.div_def, h1d]; grind
  rw [h3]; grind

theorem sb_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

theorem sb_conserves_merge {ar0 ar1 ar2 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (h12 : ar0.Extends ar1) (h23 : ar1.Extends ar2)
    (hc1 : ar0.Conserves ar1 d0 d1)
    (hc2 : ar1.Conserves ar2 (fun _ => False) d2) :
    ar0.Conserves ar2 d0 (fun k => d1 k ∨ d2 k) := by
  intro k
  have h1 := hc1 k; have h2 := hc2 k
  have hcap2 : ar2.top < 2 ^ 58 := by have := hwf2.1; have := hwf2.2.1; omega
  have hd : ar0.Delta ar2 k ↔ ar0.Delta ar1 k ∨ ar1.Delta ar2 k := by
    unfold ArenaState.Delta
    have hbuf1 : ar1.bufPtr = ar0.bufPtr := h12.1
    have htop1 : ar0.top ≤ ar1.top := h12.2.2.1
    have htop2 : ar1.top ≤ ar2.top := h23.2.2.1
    rw [hbuf1]
    have hsum : ar2.top - ar0.top = (ar1.top - ar0.top) + (ar2.top - ar1.top) := by omega
    rw [hsum, inRange_add_iff (by omega)]
    have hadd : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (ar1.top - ar0.top) =
        ar0.bufPtr + BitVec.ofNat 64 ar1.top := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hadd]
  grind

theorem sb_conserves_absorb {ar ar1 : ArenaState} {d0 d1 dDrop : BitVec 64 → Prop}
    (hC : ar.Conserves ar1 d0 (fun k => d1 k ∨ dDrop k)) :
    ar.Conserves { ar1 with retired := fun k => ar1.retired k ∨ dDrop k } d0 d1 := by
  intro k; have hc := hC k; unfold ArenaState.Delta at hc ⊢; dsimp only at hc ⊢; grind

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
    arena_absorb_memDom (by framecalc using hm : (FlintArenaAt arenaPtr ar ⋆ MemDom dDrop ⋆ _) m)
  framecalc using h1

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
  framecalc using h1

theorem sb_withDom_sep_pack {P Q : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom P d1 ⋆ WithDom Q d2 ⋆ R) m) :
    (WithDom (P ⋆ Q) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h0 : ((WithDom P d1 ⋆ WithDom Q d2) ⋆ R) m := by framecalc using hm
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
    rw [Nat.zero_add]; framecalc using hm
  | succ n1 ih =>
    rw [Nat.succ_add]
    have hstep : p + 24#64 + BitVec.ofNat 64 (24 * n1) = p + BitVec.ofNat 64 (24 * (n1 + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [← hstep] at hm
    change ((FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) n1) ⋆
        FmpzPolyHdrSlotsAt (p + 24#64 + BitVec.ofNat 64 (24 * n1)) n2) m at hm
    have h0 : (FmpzPolyHdrSlot p ⋆
        (FmpzPolyHdrSlotsAt (p + 24#64) n1 ⋆
         FmpzPolyHdrSlotsAt (p + 24#64 + BitVec.ofNat 64 (24 * n1)) n2)) m := by framecalc using hm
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
  change (FmpzPolyHdrSlot p ⋆ emp) m1; framecalc using h1

theorem sb_hdrSlot_unpack {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyHdrSlot p) d ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64, (∀ k, d k ↔ inRange p 24 k) ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨w0, w1, w2, hsep⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have hArr : array64 p [w0, w1, w2] m1 := by unfold array64; framecalc using hsep
  have hReg : region p 24 m1 := by simpa using array64_to_region (by simp) hArr
  have hEq : ∀ k, d k ↔ inRange p 24 k := fun k => by
    rw [← hdom k, region_to_memDom (by decide) hReg k]
  have h12 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩
  exact ⟨w0, w1, w2, hEq, by framecalc using h12⟩

theorem sb_region_to_array64_sep (n : Nat) (p : BitVec 64) (hlt : n < 2 ^ 58)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := n) (by omega) h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩⟩

theorem sb_hdrSlot_pack_slotCap {p cPtr : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {dH : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ws.length = n) (hlt : n < 2 ^ 58) (hdH : ∀ k, dH k ↔ inRange p 24 k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p n) (fun k => dH k ∨ inRange cPtr (8 * n) k) ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n)) ⋆ array64 cPtr ws) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 24 mH := by
    have ha : array64 p [cPtr, 0#64, BitVec.ofNat 64 n] mH := by unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * n) mA := by
    simpa [hlen] using array64_to_region (by omega) hA
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 n)) ⋆ array64 cPtr ws) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hSlot : FmpzPolySlotCap p n m1 :=
    ⟨0, ws, hlen, cPtr, Nat.zero_le _, by omega, by rw [hlen]; framecalc using hSep1⟩
  have hDom : MemDom (fun k => dH k ∨ inRange cPtr (8 * n) k) m1 := fun k => by
    dsimp only
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (by omega) hAreg k, hdH k]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hSlot, hDom⟩, hR⟩

theorem sb_fmpzPoly_ne_of_sep {st : PoolState} {p q : BitVec 64} {P : FmpzPoly}
    {allocP allocQ : Nat} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p allocP) d1 ⋆ WithDom (FmpzPolyAtCap st q P allocQ) d2 ⋆
      R) m) :
    p ≠ q := by
  intro heq; subst heq
  have h1 := withDom_elim (by framecalc using hm : (WithDom (FmpzPolySlotCap p allocP) d1 ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, c1, _, _, hsep1⟩, hR1⟩ := sep_iff.mp h1
  have h2 :=
    withDom_elim (by framecalc using hR1 : (WithDom (FmpzPolyAtCap st p P allocQ) d2 ⋆ _) m2)
  obtain ⟨m2a, m2b, hu2, hd2, ⟨_, c2, _, _, _, _, _, _, hsep2⟩, hR2⟩ := sep_iff.mp h2
  have hmFlat : ((cell64 p c1 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ array64 c1 _) ⋆
      ((cell64 p c2 ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆ array64 c2 _) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep1, sep_iff.mpr ⟨m2a, m2b, hu2, hd2, hsep2, hR2⟩⟩
  exact cell64_sep_ne (by framecalc using hmFlat : (cell64 p c1 ⋆ cell64 p c2 ⋆ _) m) rfl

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
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) m1 := by framecalc using hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    simpa [hlen] using array64_to_region (by omega) hA
  have hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHreg k, region_to_memDom (by omega) hAreg k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdM, hsep, hR⟩
  exact ⟨cPtr, hd, n, ws, hle, hlen, hlt, hdEq, by framecalc using hflat⟩

theorem sb_fmpqPolySlotCap_withDom_pack {p cPtr hd : BitVec 64} {n alloc : Nat}
    {ws : List (BitVec 64)} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlen : ws.length = alloc) (hlt : alloc < 2 ^ 58)
    (hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) d ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hdM, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    simpa [hlen] using array64_to_region (by omega) hA
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hSlot : FmpqPolySlotCap p alloc m1 :=
    ⟨cPtr, hd, n, ws, hle, hlen, hlt, by framecalc using hSep1⟩
  have hDom : MemDom d m1 := fun k => by
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (by omega) hAreg k, ← hdEq k]
  exact sep_iff.mpr ⟨m1, m2, hu, hdM, ⟨hSlot, hDom⟩, hR⟩

theorem sb_pack_polyCtx {ctxPtr poolPtr arenaPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R) m := by
  unfold FlintPolyCtxPtrs; framecalc using hm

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
    framecalc using hm
  obtain ⟨m1, m2, hu, hdM, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, 3#64, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    have hlen : (hs ++ tail).length = alloc := by simp [hal]
    simpa [hlen] using array64_to_region (by omega) hA
  have h1Den : BigInt.Denotes st 3#64 (1 : Int) :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hAt : FmpqPolyAtCap st p (qPolyOfZPoly cs 1) alloc m1 :=
    ⟨cs, 1, by decide, hnorm, fun _ => rfl, fun _ => Nat.gcd_one_right _, rfl,
      ⟨cPtr, 3#64, hs, tail, by decide, hhs, hal, hlt, hden, h1Den, by framecalc using hSep1⟩⟩
  have hDom : MemDom d m1 := fun k => by
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (by omega) hAreg k, ← hdEq k]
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
    framecalc using hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    have hlen : (hs ++ tail).length = alloc := by simp [hal]
    simpa [hlen] using array64_to_region (by omega) hA
  have hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHreg k, region_to_memDom (by omega) hAreg k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdM, hsep, hR⟩
  exact ⟨cs, den, cPtr, hd, hs, tail, hdenPos, hnorm, hPeq, hhs, hal, hlt, hden, hdEq,
    by framecalc using hflat⟩

theorem sb_fmpqPolyAtCap_to_slotCap {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {m : Mem 64} (hm : FmpqPolyAtCap st p P alloc m) :
    FmpqPolySlotCap p alloc m := by
  obtain ⟨cs, _, _, _, _, _, _, ⟨cPtr, hd, hs, tail, _, hhs, hal, hlt, _, _, hsep⟩⟩ := hm
  exact ⟨cPtr, hd, cs.length, hs ++ tail, by simp; omega, by simp [hal], hlt, hsep⟩

theorem sb_fmpzPolyAt_weaken_hdr {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyAt st p P m) :
    ∃ dBuf : BitVec 64 → Prop, (WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆ MemDom dBuf) m := by
  obtain ⟨_, cPtr, hs, tail, _, hlt, _, hmem⟩ := hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length))) ⋆
      array64 cPtr (hs ++ tail)) m := by framecalc using hmem
  obtain ⟨mH, mA, hu, hd, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 P.length,
        BitVec.ofNat 64 (hs.length + tail.length)] mH := by unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * (hs.length + tail.length)) mA := by
    have hlen : (hs ++ tail).length = hs.length + tail.length := List.length_append
    simpa [hlen] using array64_to_region (by simp; omega) hA
  exact ⟨inRange cPtr (8 * (hs.length + tail.length)),
    sep_iff.mpr ⟨mH, mA, hu, hd,
      ⟨q_region24_to_fmpzPolyHdrSlot hHreg, region_to_memDom (by decide) hHreg⟩,
      region_to_memDom (by omega) hAreg⟩⟩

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
      framecalc using hw
    exact h0
  | P :: rest, p, m, hm => by
    unfold FmpzPolyArrayAt at hm
    obtain ⟨m1, m2, hu, hd, hP, hR⟩ := sep_iff.mp hm
    obtain ⟨dBuf1, h1⟩ := sb_fmpzPolyAt_weaken_hdr hP
    obtain ⟨dHdr2, dBuf2, h2⟩ := sb_fmpzPolyArrayAt_weaken_hdr rest (p + 24#64) hR
    have h12 : ((WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆ MemDom dBuf1) ⋆
        (WithDom (FmpzPolyHdrSlotsAt (p + 24#64) rest.length) dHdr2 ⋆ MemDom dBuf2)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
    have hP2 := sb_withDom_sep_pack (by framecalc using h12 :
      (WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆
       WithDom (FmpzPolyHdrSlotsAt (p + 24#64) rest.length) dHdr2 ⋆ _) m)
    have hM2 := memDom_merge (by framecalc using hP2 : (MemDom dBuf1 ⋆ MemDom dBuf2 ⋆ _) m)
    refine ⟨fun k => inRange p 24 k ∨ dHdr2 k, fun k => dBuf1 k ∨ dBuf2 k, ?_⟩
    have hEq : FmpzPolyHdrSlotsAt p (P :: rest).length =
        (FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) rest.length) := rfl
    rw [hEq]; framecalc using hM2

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
  framecalc using h1

theorem sb_fmpzPolySlotCap_weaken_hdr {p : BitVec 64} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p alloc) d ⋆ R) m) :
    ∃ dHdr dBuf : BitVec 64 → Prop,
      (∀ k, d k ↔ dHdr k ∨ dBuf k) ∧
      (WithDom (FmpzPolyHdrSlot p) dHdr ⋆ MemDom dBuf ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨n, ws, hlen, cPtr, _, hlt, hmem⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := by
    framecalc using hmem
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * ws.length) mA := array64_to_region (by omega) hA
  refine ⟨inRange p 24, inRange cPtr (8 * ws.length), fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (by omega) hAreg k], ?_⟩
  have hW : (WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆
      MemDom (inRange cPtr (8 * ws.length))) m1 :=
    sep_iff.mpr ⟨mH, mA, huHA, hdHA,
      ⟨q_region24_to_fmpzPolyHdrSlot hHreg, region_to_memDom (by decide) hHreg⟩,
      region_to_memDom (by omega) hAreg⟩
  have h2 : ((WithDom (FmpzPolyHdrSlot p) (inRange p 24) ⋆
      MemDom (inRange cPtr (8 * ws.length))) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩
  framecalc using h2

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
    (by framecalc using hmL : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mL)
  have hM := sb_hdrSlotsAt_withDom_merge (by framecalc using hm1 :
    (WithDom (FmpzPolyHdrSlotsAt sturmPtr S.length) dHdrS ⋆
     WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * S.length))
       (P.length + 1 - S.length)) dTail ⋆ _) mL)
  rw [show S.length + (P.length + 1 - S.length) = P.length + 1 by omega] at hM
  have hD1 := memDom_merge (by framecalc using hM : (MemDom dQb ⋆ MemDom dQr ⋆ _) mL)
  have hD2 := memDom_merge (by framecalc using hD1 :
    (MemDom dQa ⋆ MemDom (fun k => dQb k ∨ dQr k) ⋆ _) mL)
  have hD3 := memDom_merge (by framecalc using hD2 :
    (MemDom (fun k => dQa k ∨ dQb k ∨ dQr k) ⋆ MemDom dExtra ⋆ _) mL)
  have hD4 := memDom_merge (by framecalc using hD3 :
    (MemDom dBufS ⋆ MemDom (fun k => (dQa k ∨ dQb k ∨ dQr k) ∨ dExtra k) ⋆ _) mL)
  let dDrop : BitVec 64 → Prop := fun k => dBufS k ∨ (dQa k ∨ dQb k ∨ dQr k) ∨ dExtra k
  have hAbs := sb_absorb_memDom (by framecalc using hD4 :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ MemDom dDrop ⋆ _) mL)
  have hConsF : ar.Conserves { arL with retired := fun k => arL.retired k ∨ dDrop k }
      dSturm (fun k => dHdrS k ∨ dTail k) := by
    apply sb_conserves_absorb
    intro k; have hc := hConsL k; have ha := hdArrEq k; dsimp only [dDrop]; grind
  have hExtF : ar.Extends { arL with retired := fun k => arL.retired k ∨ dDrop k } :=
    ⟨hExtArL.1, hExtArL.2.1, hExtArL.2.2.1, fun k hk => Or.inl (hExtArL.2.2.2 k hk)⟩
  exact (hQ 0#64 stL { arL with retired := fun k => arL.retired k ∨ dDrop k }
      (fun k => dHdrS k ∨ dTail k) mL hwfL hExtL harL hExtF hConsF).1 rfl
    (by framecalc using hAbs)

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
  have hPack := sb_withDom_sep_pack (by framecalc using hmL :
    (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
     WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
       (P.length + 1 - cnt.toNat)) dTail ⋆ _) mL)
  have hD1 := memDom_merge (by framecalc using hPack : (MemDom dQb ⋆ MemDom dQr ⋆ _) mL)
  have hD2 := memDom_merge (by framecalc using hD1 :
    (MemDom dQa ⋆ MemDom (fun k => dQb k ∨ dQr k) ⋆ _) mL)
  let dDrop : BitVec 64 → Prop := fun k => dQa k ∨ dQb k ∨ dQr k
  have hAbs := sb_absorb_memDom (by framecalc using hD2 :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆ MemDom dDrop ⋆ _) mL)
  have hConsF : ar.Conserves { arL with retired := fun k => arL.retired k ∨ dDrop k }
      dSturm (fun k => dArr k ∨ dTail k) := sb_conserves_absorb hConsL
  have hExtF : ar.Extends { arL with retired := fun k => arL.retired k ∨ dDrop k } :=
    ⟨hExtArL.1, hExtArL.2.1, hExtArL.2.2.1, fun k hk => Or.inl (hExtArL.2.2.2 k hk)⟩
  exact (hQ cnt stL { arL with retired := fun k => arL.retired k ∨ dDrop k }
      (fun k => dArr k ∨ dTail k) mL hwfL hExtL harL hExtF hConsF).2
    hcntNz S hSlen hcntLe hChain (by framecalc using hAbs)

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
    split <;> omega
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
    by unfold FmpqPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dQr' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hAle
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hm')
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hAle
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hm')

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
    by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm,
    fun rc st' ar' alloc' dA' m' h01 hwf' hExt' _ _ _ hNo => ⟨?_, ?_⟩⟩
  · intro hrc hcnz; dsimp only; intro hsc hm'
    subst hrc
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl hcnz hsc (by framecalc using hm')
  · rintro rfl hm'
    obtain ⟨rfl, rfl, rfl⟩ := hNo hle
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hm')

theorem sb_fmpzPolyAt_denotes_zero_ne_one {st : PoolState} {h : BitVec 64} {c : Nat}
    (hcPos : 0 < c) (hden : BigInt.Denotes st h (c : Int)) :
    h ≠ 1#64 ∧ (h = 3#64 → c = 1) := by
  constructor
  · intro h1; subst h1
    rcases hden with ⟨hinl, henc⟩ | ⟨_, _, hbit, _⟩
    · unfold encodeInline at henc; unfold isInlineInt at hinl
      have hto : (BitVec.ofInt 64 (2 * (c : Int) + 1)).toInt = 2 * (c : Int) + 1 := by
        rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [← henc] at hto; have h1I : (1#64 : BitVec 64).toInt = 1 := by decide
      omega
    · exact absurd hbit (by decide)
  · intro h3; subst h3
    rcases hden with ⟨hinl, henc⟩ | ⟨_, _, hbit, _⟩
    · unfold encodeInline at henc; unfold isInlineInt at hinl
      have hto : (BitVec.ofInt 64 (2 * (c : Int) + 1)).toInt = 2 * (c : Int) + 1 := by
        rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [← henc] at hto; have h3I : (3#64 : BitVec 64).toInt = 3 := by decide
      omega
    · exact absurd hbit (by decide)

theorem sb_bigIntListDenotes_take_set {st : PoolState} {ws : List (BitVec 64)}
    {cs : FmpzPoly} {i : Nat} {h : BitVec 64}
    (hi : i < cs.length) (hw : i < ws.length)
    (hprev : BigIntListDenotes st (ws.take i) (cs.take i))
    (hcur : BigInt.Denotes st h (cs[i]'hi)) :
    BigIntListDenotes st ((ws.set i h).take (i + 1)) (cs.take (i + 1)) := by
  have h1 : (ws.set i h).take (i + 1) = ws.take i ++ [h] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self]
    have htakeEq : (ws.set i h).take i = ws.take i := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_take, List.getElem_set]
      have hne : i ≠ k := by simp at hk1; omega
      simp [hne]
    rw [htakeEq]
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
        loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * j)) = some (hs[j]'(by omega))) := by
  have hArr := withDom_elim hm
  rw [fmpzPolyArrayAt_split_at S sturmPtr idx hi] at hArr
  obtain ⟨m1, m2, hu, hd, ⟨_, cPtr, hs, tail, hlen, _, hden, hm1⟩, hR⟩ := sep_iff.mp
    (by
      framecalc using hArr : (FmpzPolyAt st (sturmPtr + BitVec.ofNat 64 (24 * idx)) (S[idx]'hi) ⋆
      _) m)
  have hflat : ((cell64 (sturmPtr + BitVec.ofNat 64 (24 * idx)) cPtr ⋆
      cell64 (sturmPtr + BitVec.ofNat 64 (24 * idx) + 8#64) (BitVec.ofNat 64 (S[idx]'hi).length) ⋆
      cell64 (sturmPtr + BitVec.ofNat 64 (24 * idx) +
        16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
      array64 cPtr (hs ++ tail)) ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hR⟩
  refine ⟨cPtr, hs, hlen, hden,
    loadVal_cell64 (by framecalc using hflat),
    loadVal_cell64 (by framecalc using hflat),
    fun j hj => ?_⟩
  have hjA : j < (hs ++ tail).length := by simp [hlen]; omega
  have heq : (hs ++ tail)[j]'hjA = hs[j]'(by omega) := List.getElem_append_left (by omega)
  rw [← heq]; exact loadVal_array64 hjA (by framecalc using hflat)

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
    have hlen2 : n = (n - 2) + 1 + 1 := by omega
    rw [hlen2] at hSlots
    obtain ⟨mS0, mS12, hu0, hd0, hS0, hS12⟩ := sep_iff.mp hSlots
    obtain ⟨mS1, mS2, hu1, hd1, hS1, hS2⟩ := sep_iff.mp hS12
    rw [show p + 24#64 + 24#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl] at hS2
    exact sep_iff.mpr ⟨mS, mRest, huS, hdS,
      ⟨sep_iff.mpr ⟨mS0, mS12, hu0, hd0, hS0, sep_iff.mpr ⟨mS1, mS2, hu1, hd1, hS1, hS2⟩⟩, hdomS⟩,
        hRest⟩
  obtain ⟨dH0, dH12, hdS0, hmS0⟩ := sb_withDom_sep_extract hSt
  obtain ⟨dH1, dTail, hdS12, hmS1⟩ := sb_withDom_sep_extract
    (by framecalc using hmS0 : (WithDom (FmpzPolyHdrSlot (p + 24#64) ⋆
      FmpzPolyHdrSlotsAt (p + 48#64) (n - 2)) dH12 ⋆ _) m)
  exact ⟨dH0, dH1, dTail, fun k => by have := hdS0 k; have := hdS12 k; grind, by
    framecalc using hmS1⟩

theorem sb_hdrSlots_split1 {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 1 ≤ n)
    (hm : (WithDom (FmpzPolyHdrSlotsAt p n) d ⋆ R) m) :
    ∃ dH dTail : BitVec 64 → Prop,
      (∀ k, d k ↔ dH k ∨ dTail k) ∧
      (WithDom (FmpzPolyHdrSlot p) dH ⋆ WithDom (FmpzPolyHdrSlotsAt (p + 24#64) (n - 1)) dTail ⋆
        R) m := by
  have hSt : (WithDom (FmpzPolyHdrSlot p ⋆ FmpzPolyHdrSlotsAt (p + 24#64) (n - 1)) d ⋆ R) m := by
    obtain ⟨mS, mRest, huS, hdS, ⟨hSlots, hdomS⟩, hRest⟩ := sep_iff.mp hm
    have hlen1 : n = (n - 1) + 1 := by omega
    rw [hlen1] at hSlots
    exact sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlots, hdomS⟩, hRest⟩
  obtain ⟨dH, dTail, hdEq, hmS⟩ := sb_withDom_sep_extract hSt
  exact ⟨dH, dTail, hdEq, by framecalc using hmS⟩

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
      framecalc using hmF : (WithDom (FmpzPolySlotCap sturmPtr P.length) (fun k => dH0 k ∨ d0 k) ⋆
      _) mF)
  obtain ⟨dHr1, dBf1, hdEq1, hmF2⟩ := sb_fmpzPolySlotCap_weaken_hdr
    (by
      framecalc using hmF1 : (WithDom (FmpzPolySlotCap (sturmPtr + 24#64) P.length) (fun k =>
      dH1 k ∨ d1 k) ⋆ _) mF)
  have h1_1 := sb_hdrSlot_to_hdrSlotsAt1
    (by framecalc using hmF2 : (WithDom (FmpzPolyHdrSlot (sturmPtr + 24#64)) dHr1 ⋆ _) mF)
  have hS12 := sb_hdrSlotsAt_withDom_merge (n1 := 1) (n2 := P.length + 1 - 2) (m := mF)
    (by
      rw [show sturmPtr + 24#64 + BitVec.ofNat 64 (24 * 1) = sturmPtr + 48#64 by
        rw [BitVec.add_assoc]; rfl]
      framecalc using h1_1)
  have h1_0 := sb_hdrSlot_to_hdrSlotsAt1
    (by framecalc using hS12 : (WithDom (FmpzPolyHdrSlot sturmPtr) dHr0 ⋆ _) mF)
  have hSall := sb_hdrSlotsAt_withDom_merge (n1 := 1) (n2 := 1 + (P.length + 1 - 2)) (m := mF)
    (by framecalc using h1_0)
  rw [show 1 + (1 + (P.length + 1 - 2)) = P.length + 1 by omega] at hSall
  have hQaM :=
    withDom_toMemDom (by framecalc using hSall : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mF)
  have hQbM :=
    withDom_toMemDom (by framecalc using hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mF)
  have hQrM :=
    withDom_toMemDom (by framecalc using hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mF)
  have hM1 := memDom_merge (by framecalc using hQrM : (MemDom dBf0 ⋆ MemDom dBf1 ⋆ _) mF)
  have hM2 := memDom_merge (by framecalc using hM1 : (MemDom dQa ⋆ MemDom dQb ⋆ _) mF)
  have hM3 :=
    memDom_merge (by framecalc using hM2 : (MemDom (fun k => dQa k ∨ dQb k) ⋆ MemDom dQr ⋆ _) mF)
  have hM4 := memDom_merge (by framecalc using hM3 :
    (MemDom (fun k => dBf0 k ∨ dBf1 k) ⋆ MemDom (fun k => (dQa k ∨ dQb k) ∨ dQr k) ⋆ _) mF)
  let dDrop : BitVec 64 → Prop := fun k => (dBf0 k ∨ dBf1 k) ∨ (dQa k ∨ dQb k) ∨ dQr k
  have hAbs := sb_absorb_memDom (by framecalc using hM4 :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar5 ⋆ MemDom dDrop ⋆ _) mF)
  have hConsF : ar.Conserves { ar5 with retired := fun k => ar5.retired k ∨ dDrop k }
      dSturm (fun k => dHr0 k ∨ dHr1 k ∨ dHtail0 k) := by
    apply sb_conserves_absorb
    intro k; have hc := hC05 k; have hs := hdSturm k
    have e0 := hdEq0 k; have e1 := hdEq1 k; dsimp only [dDrop]; grind
  have hExtArF : ar.Extends { ar5 with retired := fun k => ar5.retired k ∨ dDrop k } :=
    ⟨hExt05.1, hExt05.2.1, hExt05.2.2.1, fun k hk => Or.inl (hExt05.2.2.2 k hk)⟩
  exact (hQ 0#64 stF { ar5 with retired := fun k => ar5.retired k ∨ dDrop k }
      (fun k => dHr0 k ∨ dHr1 k ∨ dHtail0 k) mF hwfF hExtF har5 hExtArF hConsF).1 rfl
    (by framecalc using hAbs)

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
        qPolyOfZPoly (S[k]'(by omega)) 1 =
          qPolySub (qPolyMul Qp (qPolyOfZPoly (S[k + 1]'(by omega)) 1))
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
        qPolyOfZPoly (S[k]'(by omega)) 1 =
          qPolySub (qPolyMul Qp (qPolyOfZPoly (S[k + 1]'(by omega)) 1))
            (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1)))
    (hdivR : qPolyDivremSpec Qp Rp
      (qPolyOfZPoly (S[cnt.toNat - 2]'(by omega)) 1)
      (qPolyOfZPoly (S[cnt.toNat - 1]'(by omega)) 1))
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
  have hlastLt : cnt.toNat - 1 < S.length := by omega
  have hprevLt : cnt.toNat - 2 < S.length := by omega
  have hprevPr := hSmem _ (List.getElem_mem hprevLt)
  have hcurrPr := hSmem _ (List.getElem_mem hlastLt)
  obtain ⟨hSnewNe, hSnewLt, cRat, hcRatPos, hRelNew⟩ :=
    sb_sturm_step_math hprevPr.1 hcurrPr.1 hcurrPr.2 hdivR hRpNe
      hdenRPos hcsRNorm hRnEq hcPos hSnewN hScale
  have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 :=
    q_bv64_add1_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcntLtP) hPlenLt) (by
      decide))
  let dNew : BitVec 64 → Prop := fun k => dHcnt k ∨ inRange bk (8 * csR.length) k
  have hmF' := hmF; rw [← hSlen] at hmF'
  have hSnewAt := sep_mono (P' := WithDom (FmpzPolyAt stF
      (sturmPtr + BitVec.ofNat 64 (24 * S.length)) Snew) dNew)
    (fun _ h => ⟨fmpzPolyAtCap_to_at h.1, h.2⟩)
    (by framecalc using hmF' :
      (WithDom (FmpzPolyAtCap stF (sturmPtr + BitVec.ofNat 64 (24 * S.length))
        Snew csR.length) dNew ⋆ _) mF)
  have hPackA := sb_withDom_sep_pack (by framecalc using hSnewAt :
    (WithDom (FmpzPolyArrayAt stF sturmPtr S) dArr ⋆
     WithDom (FmpzPolyAt stF (sturmPtr + BitVec.ofNat 64 (24 * S.length)) Snew) dNew ⋆ _) mF)
  have hArrNew := sep_mono (P' := WithDom (FmpzPolyArrayAt stF sturmPtr (S ++ [Snew]))
      (fun k => dArr k ∨ dNew k))
    (fun m0 h => ⟨by
      have h1 := (fmpzPolyArrayAt_append_one (st := stF) (Ps := S) (Q := Snew)
        (p := sturmPtr) (R := emp) (m := m0)).mp (by have h0 := h.1; framecalc using h0)
      framecalc using h1, h.2⟩) hPackA
  have hstep24 : sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64 =
      sturmPtr + BitVec.ofNat 64 (24 * (cnt + 1#64).toNat) := by
    rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, hcnt1, show 24 * cnt.toNat + 24 = 24 * (cnt.toNat + 1) by omega]
  have hsub1 : P.length + 1 - cnt.toNat - 1 = P.length + 1 - (cnt + 1#64).toNat := by omega
  rw [hSlen] at hArrNew
  rw [hstep24, hsub1] at hArrNew
  refine ⟨stF, arL.bump (8 * csR.length), S ++ [Snew], fun k => dArr k ∨ dNew k, dTail',
    by rw [hcnt1]; omega, by rw [hcnt1]; omega, by simp [hSlen, hcnt1],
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
    by rw [List.getElem?_append_left (by omega)]; exact hS0,
    by rw [List.getElem?_append_left (by omega)]; exact hS1,
    fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hSmem s hs
      · simp at hs; subst hs; exact ⟨hSnewN, hSnewNe⟩,
    fun k hk => by
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkS : k < S.length
      · rw [List.getElem_append_left hkS]; exact hSdeg k hkS
      · have hkEq : k = S.length := by omega
        subst hkEq; rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        have := hSdeg (cnt.toNat - 1) hlastLt; omega,
    fun k hk => by
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkS : k + 2 < S.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left hkS]
        exact hSrel k hkS
      · have hkEq : k + 2 = S.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        simp only [show k + 2 - S.length = 0 by omega, List.getElem_cons_zero]
        have he1 : S[k]'(by omega) = S[cnt.toNat - 2]'hprevLt := by congr 1; omega
        have he2 : S[k + 1]'(by omega) = S[cnt.toNat - 1]'hlastLt := by congr 1; omega
        rw [he1, he2]; exact ⟨Qp, cRat, hcRatPos, hRelNew⟩,
    by framecalc using hArrNew⟩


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
        qPolyOfZPoly (S[k]'(by omega)) 1 =
          qPolyAdd (qPolyMul Q (qPolyOfZPoly (S[k + 1]'(by omega)) 1))
            (qPolyNeg (qPolyScale c (qPolyOfZPoly (S[k + 2]'hk) 1))))
    (hdivR : qPolyDivremSpec Qp Rp (qPolyOfZPoly prevP 1) (qPolyOfZPoly currP 1))
    (hRpNe : Rp ≠ []) (hRpLeP : Rp.length ≤ P.length)
    (hdenRPos : 0 < denR) (hcsRNorm : zPolyIsNormal csR)
    (hRnEq : qPolyNeg Rp = qPolyOfZPoly csR denR)
    (hhsRLen : hsR.length = csR.length) (halR : hsR.length + tailR.length = P.length)
    (hRcapLt : P.length < 2 ^ 58) (hdenR : BigIntListDenotes stN hsR csR)
    (hdQrEq : ∀ k, dQr k ↔ inRange qr 32 k ∨ inRange cQr (8 * P.length) k)
    (hcsRlen : csR.length = Rp.length) (hcsRPos : 0 < csR.length) (hcsRNe : csR ≠ [])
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
  unfold sbSturmAppendExpr
  fwhile_vars (μ := fun i => csR.length - i.toNat)
    (inv := fun i mC =>
      ∃ wsK : List (BitVec 64), i.toNat ≤ csR.length ∧ wsK.length = csR.length ∧
        wsK.take i.toNat = hsR.take i.toNat ∧
        (array64 bk wsK ⋆ cell64 qr cQr ⋆ cell64 (qr + 8#64) hdQr ⋆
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
         WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mC)
  · rintro ⟨wsK, hiLeK, hwsKLen, htakeK, hmC⟩
    have hldQrL : loadVal mC i64 (qr + 16#64) =
        some (BitVec.ofNat 64 csR.length) :=
      loadVal_cell64 (by framecalc using hmC)
    wp_unfold; refine ⟨BitVec.ofNat 64 csR.length, hldQrL, ?_⟩
    fbranch hiltK higeK
    · have hiNat : i.toNat < csR.length := by rw [hcsRLenBv] at hiltK; exact hiltK
      have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hldCQr : loadVal mC i64 qr = some cQr := loadVal_cell64 (by framecalc using hmC)
      have hiLtR : i.toNat < (hsR ++ tailR).length := by simp [hhsRLen]; omega
      have hriEq : (hsR ++ tailR)[i.toNat]'hiLtR = hsR[i.toNat]'(by omega) :=
        List.getElem_append_left (by omega)
      have hldRi : loadVal mC i64 (cQr + i * 8) = some (hsR[i.toNat]'(by omega)) := by
        rw [hi8, ← hriEq]; exact loadVal_array64 hiLtR (by framecalc using hmC)
      obtain ⟨hsSt, hmSt⟩ := store_array64 (hsR[i.toNat]'(by omega))
        (by omega : i.toNat < wsK.length) (by framecalc using hmC : (array64 bk wsK ⋆ _) mC)
      rw [hi8]
      refine ⟨cQr, hldCQr, hsR[i.toNat]'(by omega), hi8 ▸ hldRi, hsSt, ?_⟩
      have htake' : (wsK.set i.toNat (hsR[i.toNat]'(by omega))).take (i.toNat + 1) =
          hsR.take (i.toNat + 1) :=
        q_list_take_set_eq htakeK (by omega) rfl (by omega)
      exact hBack (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
        ⟨wsK.set i.toNat (hsR[i.toNat]'(by omega)),
          by rw [q_bv64_add1_toNat (by omega)]; omega, by simp [hwsKLen],
          by rw [q_bv64_add1_toNat (by omega)]; exact htake',
          by framecalc using hmSt⟩
    · -- 7. Init `sturm[cnt]`, compute `content` + `scalar_divexact`, append to `S`
      have hiEq : i.toNat = csR.length := by rw [hcsRLenBv] at higeK; omega
      rw [hiEq, List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)] at htakeK
      rw [htakeK] at hmC
      obtain ⟨dHcnt, dTail', hdTailEq, hmSp1⟩ := sb_hdrSlots_split1 (by omega)
        (by framecalc using hmC :
          (WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
            (P.length + 1 - cnt.toNat)) dTail ⋆ _) mC)
      obtain ⟨wk0, wk1, wk2, hdHcnt, hmUcnt⟩ := sb_hdrSlot_unpack
        (by framecalc using hmSp1 :
          (WithDom (FmpzPolyHdrSlot (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)))
            dHcnt ⋆ _) mC)
      obtain ⟨hs0, mC1⟩ := store_cell64 bk
        (by framecalc using hmUcnt :
          (cell64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) wk0 ⋆ _) mC)
      rw [hcnt24]; refine ⟨hs0, ?_⟩
      generalize storeMem mC i64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) bk = memC1 at mC1 ⊢
      have hldQrL1 : loadVal memC1 i64 (qr + 16#64) =
          some (BitVec.ofNat 64 csR.length) := loadVal_cell64 (by framecalc using mC1)
      obtain ⟨hs1, mC2⟩ := store_cell64 (BitVec.ofNat 64 csR.length)
        (by framecalc using mC1 :
          (cell64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 8#64) wk1 ⋆ _) memC1)
      refine ⟨BitVec.ofNat 64 csR.length, hldQrL1, hs1, ?_⟩
      generalize storeMem memC1 i64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 8#64)
        (BitVec.ofNat 64 csR.length) = memC2 at mC2 ⊢
      have hldQrL2 : loadVal memC2 i64 (qr + 16#64) =
          some (BitVec.ofNat 64 csR.length) := loadVal_cell64 (by framecalc using mC2)
      obtain ⟨hs2, mC3⟩ := store_cell64 (BitVec.ofNat 64 csR.length)
        (by framecalc using mC2 :
          (cell64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 16#64) wk2 ⋆ _) memC2)
      refine ⟨BitVec.ofNat 64 csR.length, hldQrL2, hs2, ?_⟩
      generalize storeMem memC2 i64 (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 16#64)
        (BitVec.ofNat 64 csR.length) = memC3 at mC3 ⊢
      -- Repack `qr` as `WithDom (FmpqPolySlotCap qr P.length) dQr`
      have hQrSl := sb_fmpqPolySlotCap_withDom_pack (p := qr) (cPtr := cQr)
        (hd := hdQr) (n := csR.length) (alloc := P.length) (ws := hsR ++ tailR)
        (by simp; omega) (by simp [halR]) hRcapLt hdQrEq
        (by framecalc using mC3 : (cell64 qr cQr ⋆ cell64 (qr + 8#64) hdQr ⋆
          cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆
          cell64 (qr + 24#64) (BitVec.ofNat 64 P.length) ⋆
          array64 cQr (hsR ++ tailR) ⋆ _) memC3)
      -- Pack `sturm[cnt]` as `WithDom (FmpzPolyAtCap stN (sturmPtr + 24*cnt) csR csR.length) dNew`
      let dNew : BitVec 64 → Prop := fun k => dHcnt k ∨ inRange bk (8 * csR.length) k
      have hNewAt := q_fmpzPolyAtCap_withDom_pack (st := stN)
        (p := sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) (cPtr := bk)
        (P := csR) (hs := hsR) (tail := []) (alloc := csR.length) (d := dNew)
        (m := memC3) hcsRNorm hhsRLen (by simp [hhsRLen]) (by omega) hdenR
        (fun k => by dsimp only [dNew]; rw [hdHcnt k])
        (by rw [List.append_nil]; framecalc using hQrSl)
      -- 8. `cont = fmpz_poly_content(pool, &sturm[cnt])`
      refine wp_call_spec hCont (Or.inr ?_); dsimp only [vals, Arg.val]
      refine ⟨stN, csR, csR.length, dNew, _, hwfN, by framecalc using hNewAt,
        fun cont stC mCont hwfC hExtNC hcontRes hmCont => ?_⟩
      dsimp only
      have hExt0C := PoolState.Extends.trans hExt0N hExtNC
      have hmCa := sep_mono (P' := WithDom (FmpzPolyArrayAt stC sturmPtr S) dArr)
        (fun _ h => ⟨FmpzPolyArrayAt.mono hExtNC h.1, h.2⟩)
        (by framecalc using hmCont : (WithDom (FmpzPolyArrayAt stN sturmPtr S) dArr ⋆ _) mCont)
      have hmCb := sep_mono (P' := WithDom (FmpzPolyAtCap stC pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtNC h)
        (by framecalc using hmCa : (WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ _) mCont)
      have hctxC := sb_pack_polyCtx (by framecalc using hmCb :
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
          (by framecalc using hmF :
            (WithDom (FmpzPolySlotCap (sturmPtr +
              BitVec.ofNat 64 (24 * cnt.toNat)) csR.length) dNew ⋆ _) mF)
        have h1_c := sb_hdrSlot_to_hdrSlotsAt1
          (by framecalc using hmF1 :
            (WithDom (FmpzPolyHdrSlot (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))) dH1' ⋆ _) mF)
        have hTailM :=
          sb_hdrSlotsAt_withDom_merge (n1 := 1) (n2 := P.length + 1 - cnt.toNat - 1) (m := mF)
          (by rw [show sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + BitVec.ofNat 64 (24 * 1) =
                  sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat) + 24#64 from rfl]
              framecalc using h1_c)
        rw [show 1 + (P.length + 1 - cnt.toNat - 1) = P.length + 1 - cnt.toNat by omega] at hTailM
        have hQaM :=
          withDom_toMemDom (by
          framecalc using hTailM : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mF)
        have hQbM :=
          withDom_toMemDom (by
          framecalc using hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mF)
        have hQrM :=
          withDom_toMemDom (by
          framecalc using hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mF)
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
          (by rw [hSlen]; framecalc using hQrM) hQ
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
          q_bv64_add1_toNat
            (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcntLtP) hPlenLt) (by decide))
        exact hBackMain (cnt + 1#64) mF (by rw [hcnt1]; omega)
          (sb_sturm_step_inv hPlenLt hcnt2 hcntLtP hSlen hwfF hExtF harK hExt0K
            hCons0K hdTailEq hS0 hS1 hSmem hSdeg hSrel
            (by rw [← hprevEq, ← hcurrEq]; exact hdivR) hRpNe
            hdenRPos hcsRNorm hRnEq hcPos hSnewN hScale hmF)
      fbranch hcOom hcOk
      · exact hFailCnt stC mCont hwfC hExt0C (by
          have h1 := sep_mono (P' := WithDom (FmpzPolySlotCap
              (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat)) csR.length) dNew)
            (fun _ h => ⟨fmpzPolyAtCap_to_slotCap h.1, h.2⟩)
            (by framecalc using hctxC :
              (WithDom (FmpzPolyAtCap stC (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
                csR csR.length) dNew ⋆ _) mCont)
          framecalc using h1)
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
            wp_unfold; exact hDoStep stF Snew cNat mF hwfF hExtF hcPos hSnewN hScale hmF
          · intro _ hJstep
            fbranch hcNz hcZ
            · fbranch hcNe1 hcIs1
              · wp_unfold; rw [hcnt24]
                refine sb_scalar_div_inplace_call hScalarDiv hwfC harK hcontDen
                  (Nat.le_refl _) (by framecalc using hctxC)
                  (fun rcD stD' mD' _ hwfD' hExtCD => ⟨?_, ?_⟩)
                · intro hrc hcnz; dsimp only; intro hsc hmD'; subst hrc
                  have hExt0D' := PoolState.Extends.trans hExt0C hExtCD
                  have hmD'a := sep_mono (P' := WithDom (FmpzPolyArrayAt stD' sturmPtr S) dArr)
                    (fun _ h => ⟨FmpzPolyArrayAt.mono hExtCD h.1, h.2⟩)
                    (by
                      framecalc using hmD' : (WithDom (FmpzPolyArrayAt stC sturmPtr S) dArr ⋆
                      _) mD')
                  have hmD'b := sep_mono (P' := WithDom (FmpzPolyAtCap stD' pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtCD h)
                    (by
                      framecalc using hmD'a : (WithDom (FmpzPolyAtCap stC pSfPtr P allocP) dP ⋆
                      _) mD')
                  fbranch hsdFail hsdOk
                  · exact absurd hsdFail (by decide)
                  · exact hJstep mD' ⟨stD',
                      zPolyNormalise (csR.map fun x => x.ediv (zPolyContent csR : Int)),
                      zPolyContent csR, hwfD', hExt0D', hContPos, zPolyIsNormal_normalise _,
                      hsc, by framecalc using hmD'b⟩
                · rintro rfl hmD'
                  have hExt0D' := PoolState.Extends.trans hExt0C hExtCD
                  have hmD'a := sep_mono (P' := WithDom (FmpzPolyArrayAt stD' sturmPtr S) dArr)
                    (fun _ h => ⟨FmpzPolyArrayAt.mono hExtCD h.1, h.2⟩)
                    (by
                      framecalc using hmD' : (WithDom (FmpzPolyArrayAt stC sturmPtr S) dArr ⋆
                      _) mD')
                  have hmD'b := sep_mono (P' := WithDom (FmpzPolyAtCap stD' pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtCD h)
                    (by
                      framecalc using hmD'a : (WithDom (FmpzPolyAtCap stC pSfPtr P allocP) dP ⋆
                      _) mD')
                  fbranch hsdFail hsdOk
                  · exact hFailCnt stD' mD' hwfD' hExt0D' (by framecalc using hmD'b)
                  · exact absurd rfl hsdOk
              · exact hJstep mCont ⟨stC, csR, 1, hwfC, hExt0C, by decide, hcsRNorm,
                  by apply zPoly_eq_of_normal_getD (zPolyIsNormal_scale _ _) hcsRNorm
                     intro j; rw [zPolyScale_getD]
                     change (1 : Int) * _ = _; exact Int.one_mul _,
                  by framecalc using hctxC⟩
            · exact absurd hcZ hcNeZ
  · wp_unfold
    exact hJ 0#64 mK ⟨wsK0, Nat.zero_le _, hwsK0Len, by simp, by framecalc using hmKarr⟩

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
        qPolyOfZPoly (S[k]'(by omega)) 1 =
          qPolyAdd (qPolyMul Q (qPolyOfZPoly (S[k + 1]'(by omega)) 1))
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
    (by framecalc using hQbPack) (fun rcR stR mR _ hwfR hExtLR => ⟨?_, ?_⟩)
  · rintro rfl Rp ⟨Qp, hdivR⟩ hmR
    have hExt0R := PoolState.Extends.trans hExtL hExtLR
    have hmRa := sep_mono (P' := WithDom (FmpzPolyArrayAt stR sturmPtr S) dArr)
      (fun _ h => ⟨FmpzPolyArrayAt.mono hExtLR h.1, h.2⟩)
      (by framecalc using hmR : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mR)
    have hmRb := sep_mono (P' := WithDom (FmpzPolyAtCap stR pSfPtr P allocP) dP)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLR h)
      (by framecalc using hmRa : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) mR)
    have hmRc := sep_mono (P' := WithDom (FmpqPolySlotCap qa P.length) dQa)
      (fun _ h => ⟨sb_fmpqPolyAtCap_to_slotCap h.1, h.2⟩)
      (by framecalc using hmRb :
        (WithDom (FmpqPolyAtCap stR qa (qPolyOfZPoly prevP 1) P.length) dQa ⋆ _) mR)
    have hmRd := sep_mono (P' := WithDom (FmpqPolySlotCap qb P.length) dQb)
      (fun _ h => ⟨sb_fmpqPolyAtCap_to_slotCap h.1, h.2⟩)
      (by framecalc using hmRc :
        (WithDom (FmpqPolyAtCap stR qb (qPolyOfZPoly currP 1) P.length) dQb ⋆ _) mR)
    fbranch hremFail hremOk
    · exact absurd hremFail (by decide)
    · obtain ⟨cs0, den0, _, _, _, _, hden0Pos, hcs0N, hRp0Eq, _, _, _, _, _, hQrFlat0⟩ :=
        sb_fmpqPolyAtCap_withDom_unpack (by framecalc using hmRd :
          (WithDom (FmpqPolyAtCap stR qr Rp P.length) dQr ⋆ _) mR)
      have hldQrLen0 : loadVal mR i64 (qr + 16#64) =
          some (BitVec.ofNat 64 cs0.length) :=
        loadVal_cell64 (by framecalc using hQrFlat0)
      have hRpLen0 : Rp.length = cs0.length := by
        rw [hRp0Eq, qPolyOfZPoly_length hcs0N hden0Pos]
      have hRpLeP : Rp.length ≤ P.length := by
        rcases hdivR.2.2.2.1 with h0 | hlt
        · rw [h0]; simp
        · rw [← qPolyOfZPoly_isNormal currP 1,
            qPolyOfZPoly_length hcurrPr.1 (by decide : 0 < 1)] at hlt
          omega
      wp_unfold; refine ⟨BitVec.ofNat 64 cs0.length, hldQrLen0, ?_⟩
      fbranch hqr0 hqrNz
      · -- `qr->length == 0`: exact division `currP ∣ prevP` -> `break`!
        have hcs0Nil : cs0 = [] := by
          cases hcs : cs0 with
          | nil => rfl
          | cons _ _ =>
            exfalso; rw [hcs] at hqr0 hRpLen0
            have h1 : (BitVec.ofNat 64 cs0.length).toNat = cs0.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hcs] at h1; rw [hqr0] at h1; simp at h1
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
          ⟨by omega, hS0, hS1, hSmem, hSrel, fun hL hPr => Or.inr (by
            have he1 : S[S.length - 1]'hL = currP := by simp [hSlen, hcurrEq]
            have he2 : S[S.length - 2]'hPr = prevP := by simp [hSlen, hprevEq]
            rw [he1, he2]; exact hdivQ)⟩
        have hQaM :=
          withDom_toMemDom (by
          framecalc using hmRd : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mR)
        have hQbM :=
          withDom_toMemDom (by
          framecalc using hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mR)
        have hQrM :=
          withDom_toMemDom (by
          framecalc using hQbM : (WithDom (FmpqPolyAtCap stR qr Rp P.length) dQr ⋆ _) mR)
        exact hBrk cnt mR ⟨stR, arL, S, dArr, dTail,
          fun h0 => by rw [h0] at hcnt2; simp at hcnt2, hSlen, by omega, hChain,
          hwfR, hExt0R, harL, hExtArL, hConsL, by framecalc using hQrM⟩
      · have hRpNe : Rp ≠ [] := fun h0 => by
          rw [h0] at hRpLen0; simp at hRpLen0
          rw [hRpLen0.symm] at hqrNz; exact hqrNz rfl
        -- 4. `fmpq_poly_neg(ctx, qr, qr)`
        refine sb_fmpqPoly_neg_inplace_call hQNeg hwfR harL hRpLeP
          (by framecalc using hmRd) (fun rcN stN mN _ hwfN hExtRN => ⟨?_, ?_⟩)
        · rintro rfl hmN
          have hExt0N := PoolState.Extends.trans hExt0R hExtRN
          have hmNa := sep_mono (P' := WithDom (FmpzPolyArrayAt stN sturmPtr S) dArr)
            (fun _ h => ⟨FmpzPolyArrayAt.mono hExtRN h.1, h.2⟩)
            (by framecalc using hmN : (WithDom (FmpzPolyArrayAt stR sturmPtr S) dArr ⋆ _) mN)
          have hmNb := sep_mono (P' := WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtRN h)
            (by framecalc using hmNa : (WithDom (FmpzPolyAtCap stR pSfPtr P allocP) dP ⋆ _) mN)
          fbranch hnegFail hnegOk
          · exact absurd hnegFail (by decide)
          · obtain ⟨csR, denR, cQr, hdQr, hsR, tailR, hdenRPos, hcsRNorm, hRnEq,
              hhsRLen, halR, hRcapLt, hdenR, hdQrEq, hmQrU⟩ :=
              sb_fmpqPolyAtCap_withDom_unpack (by framecalc using hmNb :
                (WithDom (FmpqPolyAtCap stN qr (qPolyNeg Rp) P.length) dQr ⋆ _) mN)
            have hcsRlen : csR.length = Rp.length := by
              have h1 := congrArg List.length hRnEq
              rw [sb_qPolyNeg_length hdivR.2.2.1 hRpNe,
                qPolyOfZPoly_length hcsRNorm hdenRPos] at h1
              exact h1.symm
            have hcsRPos : 0 < csR.length := by
              rw [hcsRlen]; exact List.length_pos_iff.mpr hRpNe
            have hcsRNe : csR ≠ [] := List.ne_nil_of_length_pos hcsRPos
            have hcsRLenBv : (BitVec.ofNat 64 csR.length).toNat = csR.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hldQrLen1 : loadVal mN i64 (qr + 16#64) =
                some (BitVec.ofNat 64 csR.length) :=
              loadVal_cell64 (by framecalc using hmQrU)
            have hcsR8 : BitVec.ofNat 64 csR.length * 8 = BitVec.ofNat 64 (8 * csR.length) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]; omega
            have halCsR8 :
                (((if (BitVec.ofNat 64 csR.length * 8).toNat = 0 then 8
                   else (BitVec.ofNat 64 csR.length * 8).toNat) + 7) / 8) * 8 =
                  8 * csR.length := by
              rw [hcsR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hnz : 8 * csR.length ≠ 0 := by omega
              simp only [hnz, ↓reduceIte]; omega
            -- 5. `bk = fmpz_poly_arena_alloc(arena, qr->length * 8)`
            wp_unfold; refine ⟨BitVec.ofNat 64 csR.length, hldQrLen1, ?_⟩
            unfold FlintPolyCtxPtrs at hmQrU
            refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨arL, _, harL, by framecalc using hmQrU, fun bk mK hbkRes => ?_⟩
            dsimp only; rw [halCsR8] at hbkRes
            fbranch hbk0 hbkNz
            · rcases hbkRes with ⟨_, hmK⟩ | ⟨_, hne, _⟩
              · have hQrBack := sb_fmpqPolySlotCap_withDom_pack (p := qr) (cPtr := cQr)
                  (hd := hdQr) (n := csR.length) (alloc := P.length) (ws := hsR ++ tailR)
                  (by simp; omega) (by simp [halR]) hRcapLt hdQrEq
                  (by framecalc using hmK : (cell64 qr cQr ⋆ cell64 (qr + 8#64) hdQr ⋆
                    cell64 (qr + 16#64) (BitVec.ofNat 64 csR.length) ⋆
                    cell64 (qr + 24#64) (BitVec.ofNat 64 P.length) ⋆
                    array64 cQr (hsR ++ tailR) ⋆ _) mK)
                have hQaM :=
                  withDom_toMemDom (by
                  framecalc using hQrBack : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mK)
                have hQbM :=
                  withDom_toMemDom (by
                  framecalc using hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mK)
                have hQrM :=
                  withDom_toMemDom (by
                  framecalc using hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mK)
                have hctxK := sb_pack_polyCtx (by framecalc using hQrM :
                  (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                   BiPool.At poolPtr stN ⋆ FlintArenaAt arenaPtr arL ⋆ _) mK)
                exact sb_fail_with_array (S := S) (dArr := dArr) (dTail := dTail)
                  (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := fun _ => False)
                  (Nat.le_succ_of_le (hSlen ▸ hcntLe))
                  hwfN hExt0N harL hExtArL
                  (by intro k; simpa only [or_false] using hConsL k)
                  (by rw [memDom_empty, hSlen]; framecalc using hctxK) hQ
              · exact absurd hbk0 hne
            · rcases hbkRes with ⟨h0, _⟩ | ⟨hbkEq, _, _, harK, hExtLK, hmK⟩
              · exact absurd h0 hbkNz
              have hExt0K := ArenaState.Extends.trans hExtArL hExtLK
              have hConsLK := sb_conserves_bump (ar0 := arL) (al := 8 * csR.length)
                (d := inRange bk (8 * csR.length)) (fun k => by rw [hbkEq])
              have hCons0K := sb_conserves_merge harK hExtArL hExtLK hConsL hConsLK
              obtain ⟨wsK0, hwsK0Len, hmKarr⟩ := sb_region_to_array64_sep csR.length bk
                (by omega) (by framecalc using hmK : (region bk (8 * csR.length) ⋆ _) mK)
              -- 6. Copy loop `while (i < qr->length) { bk[i] = qr->coeffs[i]; i++; }`
              exact sb_sturm_append_step_wp hCont hScalarDiv hPlenLt hcnt2 hcntLe hcntLtP
                hSlen hlastLt hprevLt hcurrEq hprevEq hcurrPr hprevPr hS0 hS1 hSmem hSdeg hSrel
                hdivR hRpNe hRpLeP hdenRPos hcsRNorm hRnEq hhsRLen halR hRcapLt hdenR
                hdQrEq hcsRlen hcsRPos hcsRNe hcsRLenBv hcnt24 hwfN hExt0N harK hExt0K
                hCons0K hwsK0Len (by framecalc using hmKarr) hBackMain hQ
        · rintro rfl hmN
          have hExt0N := PoolState.Extends.trans hExt0R hExtRN
          have hmNa := sep_mono (P' := WithDom (FmpzPolyArrayAt stN sturmPtr S) dArr)
            (fun _ h => ⟨FmpzPolyArrayAt.mono hExtRN h.1, h.2⟩)
            (by framecalc using hmN : (WithDom (FmpzPolyArrayAt stR sturmPtr S) dArr ⋆ _) mN)
          have hmNb := sep_mono (P' := WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtRN h)
            (by framecalc using hmNa : (WithDom (FmpzPolyAtCap stR pSfPtr P allocP) dP ⋆ _) mN)
          have hQaM :=
            withDom_toMemDom (by
            framecalc using hmNb : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mN)
          have hQbM :=
            withDom_toMemDom (by
            framecalc using hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mN)
          have hQrM :=
            withDom_toMemDom (by
            framecalc using hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mN)
          fbranch hnegFail hnegOk
          · exact sb_fail_with_array (S := S) (dArr := dArr) (dTail := dTail)
              (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := fun _ => False)
              (Nat.le_succ_of_le (hSlen ▸ hcntLe))
              hwfN hExt0N harL hExtArL
              (by intro k; simpa only [or_false] using hConsL k)
              (by rw [memDom_empty, hSlen]; framecalc using hQrM) hQ
          · exact absurd rfl hnegOk
  · rintro rfl hmR
    have hExt0R := PoolState.Extends.trans hExtL hExtLR
    have hmRa := sep_mono (P' := WithDom (FmpzPolyArrayAt stR sturmPtr S) dArr)
      (fun _ h => ⟨FmpzPolyArrayAt.mono hExtLR h.1, h.2⟩)
      (by framecalc using hmR : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mR)
    have hmRb := sep_mono (P' := WithDom (FmpzPolyAtCap stR pSfPtr P allocP) dP)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLR h)
      (by framecalc using hmRa : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) mR)
    have hQaM := withDom_toMemDom (by framecalc using hmRb :
      (WithDom (FmpqPolyAtCap stR qa (qPolyOfZPoly prevP 1) P.length) dQa ⋆ _) mR)
    have hQbM := withDom_toMemDom (by framecalc using hQaM :
      (WithDom (FmpqPolyAtCap stR qb (qPolyOfZPoly currP 1) P.length) dQb ⋆ _) mR)
    have hQrM := withDom_toMemDom (by framecalc using hQbM :
      (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mR)
    fbranch hremFail hremOk
    · exact sb_fail_with_array (S := S) (dArr := dArr) (dTail := dTail)
        (dQa := dQa) (dQb := dQb) (dQr := dQr) (dExtra := fun _ => False)
        (Nat.le_succ_of_le (hSlen ▸ hcntLe))
        hwfR hExt0R harL hExtArL
        (by intro k; simpa only [or_false] using hConsL k)
        (by rw [memDom_empty, hSlen]; framecalc using hQrM) hQ
    · exact absurd rfl hremOk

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
    have hcm1 : (cnt - 1) * 24 = BitVec.ofNat 64 (24 * (cnt.toNat - 1)) := by
      apply BitVec.eq_of_toNat_eq
      have h1le : (1 : BitVec 64) ≤ cnt := by rw [BitVec.le_def]; show 1 ≤ cnt.toNat; omega
      rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat,
        show (1 : BitVec 64).toNat = 1 from rfl, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hcm2 : (cnt - 2) * 24 = BitVec.ofNat 64 (24 * (cnt.toNat - 2)) := by
      apply BitVec.eq_of_toNat_eq
      have h2le : (2 : BitVec 64) ≤ cnt := by rw [BitVec.le_def]; show 2 ≤ cnt.toNat; omega
      rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h2le, BitVec.toNat_ofNat,
        show (2 : BitVec 64).toNat = 2 from rfl, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hcnt24 : cnt * 24 = BitVec.ofNat 64 (24 * cnt.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hlastLt : cnt.toNat - 1 < S.length := by omega
    have hprevLt : cnt.toNat - 2 < S.length := by omega
    let currP := S[cnt.toNat - 1]'hlastLt
    let prevP := S[cnt.toNat - 2]'hprevLt
    have hcurrPr := hSmem currP (List.getElem_mem hlastLt)
    have hprevPr := hSmem prevP (List.getElem_mem hprevLt)
    have hcurrLeP : currP.length ≤ P.length := by
      dsimp only [currP]; have := hSdeg (cnt.toNat - 1) hlastLt; omega
    have hprevLeP : prevP.length ≤ P.length := by
      dsimp only [prevP]; have := hSdeg (cnt.toNat - 2) hprevLt; omega
    obtain ⟨cCurr, hsCurr, hhsCurrLen, hdenCurr, hldCurrC, hldCurrLen, hldCurrEl⟩ :=
      sb_sturm_elem_loads hlastLt (by framecalc using hmL :
        (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mL)
    obtain ⟨cPrev, hsPrev, hhsPrevLen, hdenPrev, hldPrevC, hldPrevLen, hldPrevEl⟩ :=
      sb_sturm_elem_loads hprevLt (by framecalc using hmL :
        (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mL)
    wp_unfold; rw [hcm1]
    refine ⟨BitVec.ofNat 64 currP.length, hldCurrLen, ?_⟩
    fbranch hgt1 hle1
    · fbranch hcntLeB hcntGtB
      · -- Body: copy `prev` -> `qa`, `curr` -> `qb`, rem, neg, `bk`, content, scalar_div
        have hcurrGt1 : 1 < currP.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (1 : BitVec 64).toNat = 1 from rfl] at hgt1; exact hgt1
        have hcntLtP : cnt.toNat < P.length := by
          dsimp only [currP] at hcurrGt1
          have := hSdeg (cnt.toNat - 1) hlastLt; omega
        -- 1. Copy `prev` -> `qa`
        obtain ⟨cQa, hdQa, nQa, wsQa, _, hwsQaLen, _, hdQaEq, hmQaU⟩ :=
          sb_fmpqPolySlotCap_withDom_unpack
            (by framecalc using hmL : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mL)
        have hprevLenBv : (BitVec.ofNat 64 prevP.length).toNat = prevP.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hcurrLenBv : (BitVec.ofNat 64 currP.length).toNat = currP.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hcm2]
        fwhile_vars (μ := fun i => prevP.length - i.toNat)
          (inv := fun i mA =>
            ∃ wsA : List (BitVec 64), i.toNat ≤ prevP.length ∧ wsA.length = P.length ∧
              BigIntListDenotes stL (wsA.take i.toNat) (prevP.take i.toNat) ∧
              (cell64 qa cQa ⋆ cell64 (qa + 8#64) hdQa ⋆
               cell64 (qa + 16#64) (BitVec.ofNat 64 nQa) ⋆
               cell64 (qa + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQa wsA ⋆
               FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
               WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
               WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
                 (P.length + 1 - cnt.toNat)) dTail ⋆
               WithDom (FmpqPolySlotCap qb P.length) dQb ⋆
               WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
               WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mA)
        · rintro ⟨wsA, hiLe, hwsALen, hdenA, hmA⟩
          obtain ⟨cP', hsP', hlenP', hdenP', hldCP', hldLP', hldElP'⟩ :=
            sb_sturm_elem_loads hprevLt (by framecalc using hmA :
              (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mA)
          wp_unfold; refine ⟨BitVec.ofNat 64 prevP.length, hldLP', ?_⟩
          fbranch hiltA higeA
          · have hiNat : i.toNat < prevP.length := by rw [hprevLenBv] at hiltA; exact hiltA
            change hsP'.length = prevP.length at hlenP'
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hldCQ : loadVal mA i64 qa = some cQa := loadVal_cell64 (by framecalc using hmA)
            obtain ⟨hsSt, hmSt⟩ := store_array64 (hsP'[i.toNat]'(by omega))
              (by omega : i.toNat < wsA.length) (by framecalc using hmA : (array64 cQa wsA ⋆ _) mA)
            rw [hi8]
            refine ⟨cQa, hldCQ, cP', hldCP', hsP'[i.toNat]'(by omega), hldElP' i.toNat hiNat,
              hsSt, ?_⟩
            have hcurDen := BigIntListDenotes.getElem hdenP' i.toNat (by omega) hiNat
            have hden' := sb_bigIntListDenotes_take_set hiNat (by omega) hdenA hcurDen
            exact hBack (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
              ⟨wsA.set i.toNat (hsP'[i.toNat]'(by omega)),
                by rw [q_bv64_add1_toNat (by omega)]; omega, by simp [hwsALen],
                by rw [q_bv64_add1_toNat (by omega)]; exact hden',
                by framecalc using hmSt⟩
          · have hiEq : i.toNat = prevP.length := by rw [hprevLenBv] at higeA; omega
            rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hdenA
            obtain ⟨hsQaL, mA1⟩ := store_cell64 (BitVec.ofNat 64 prevP.length)
              (by framecalc using hmA : (cell64 (qa + 16#64) (BitVec.ofNat 64 nQa) ⋆ _) mA)
            refine ⟨BitVec.ofNat 64 prevP.length, hldLP', hsQaL, ?_⟩
            generalize storeMem mA i64 (qa + 16#64) (BitVec.ofNat 64 prevP.length) = memA1 at mA1 ⊢
            obtain ⟨hsQaD, mA2⟩ := store_cell64 3#64
              (by framecalc using mA1 : (cell64 (qa + 8#64) hdQa ⋆ _) memA1)
            refine ⟨hsQaD, ?_⟩
            generalize storeMem memA1 i64 (qa + 8#64) 3#64 = memA2 at mA2 ⊢
            have hQaPack := sb_fmpqPolyAtCap_withDom_pack_den1 hprevPr.1
              (by simp; omega : (wsA.take prevP.length).length = prevP.length)
              (by
                simp; omega : (wsA.take prevP.length).length + (wsA.drop prevP.length).length =
                P.length)
              (by omega) hdenA hdQaEq
              (by rw [List.take_append_drop]; framecalc using mA2 :
                (cell64 qa cQa ⋆ cell64 (qa + 8#64) 3#64 ⋆
                 cell64 (qa + 16#64) (BitVec.ofNat 64 prevP.length) ⋆
                 cell64 (qa + 24#64) (BitVec.ofNat 64 P.length) ⋆
                 array64 cQa (wsA.take prevP.length ++ wsA.drop prevP.length) ⋆ _) memA2)
            -- 2. Copy `curr` -> `qb`
            obtain ⟨cQb, hdQb, nQb, wsQb, _, hwsQbLen, _, hdQbEq, hmQbU⟩ :=
              sb_fmpqPolySlotCap_withDom_unpack
                (by framecalc using hQaPack : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) memA2)
            fwhile_vars (μ := fun i => currP.length - i.toNat)
              (inv := fun i mB =>
                ∃ wsB : List (BitVec 64), i.toNat ≤ currP.length ∧ wsB.length = P.length ∧
                  BigIntListDenotes stL (wsB.take i.toNat) (currP.take i.toNat) ∧
                  (cell64 qb cQb ⋆ cell64 (qb + 8#64) hdQb ⋆
                   cell64 (qb + 16#64) (BitVec.ofNat 64 nQb) ⋆
                   cell64 (qb + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQb wsB ⋆
                   FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL arL ⋆
                   WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆
                   WithDom (FmpzPolyHdrSlotsAt (sturmPtr + BitVec.ofNat 64 (24 * cnt.toNat))
                     (P.length + 1 - cnt.toNat)) dTail ⋆
                   WithDom (FmpqPolyAtCap stL qa (qPolyOfZPoly prevP 1) P.length) dQa ⋆
                   WithDom (FmpqPolySlotCap qr P.length) dQr ⋆
                   WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mB)
            · rintro ⟨wsB, hiLeB, hwsBLen, hdenB, hmB⟩
              obtain ⟨cC', hsC', hlenC', hdenC', hldCC', hldLC', hldElC'⟩ :=
                sb_sturm_elem_loads hlastLt (by framecalc using hmB :
                  (WithDom (FmpzPolyArrayAt stL sturmPtr S) dArr ⋆ _) mB)
              wp_unfold; refine ⟨BitVec.ofNat 64 currP.length, hldLC', ?_⟩
              fbranch hiltB higeB
              · have hiNat : i.toNat < currP.length := by rw [hcurrLenBv] at hiltB; exact hiltB
                change hsC'.length = currP.length at hlenC'
                have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hldCQ : loadVal mB i64 qb = some cQb := loadVal_cell64 (by framecalc using hmB)
                obtain ⟨hsSt, hmSt⟩ := store_array64 (hsC'[i.toNat]'(by omega))
                  (by omega : i.toNat < wsB.length) (by
                    framecalc using hmB : (array64 cQb wsB ⋆ _) mB)
                rw [hi8]
                refine ⟨cQb, hldCQ, cC', hldCC', hsC'[i.toNat]'(by omega), hldElC' i.toNat hiNat,
                  hsSt, ?_⟩
                have hcurDen := BigIntListDenotes.getElem hdenC' i.toNat (by omega) hiNat
                have hden' := sb_bigIntListDenotes_take_set hiNat (by omega) hdenB hcurDen
                exact hBack (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
                  ⟨wsB.set i.toNat (hsC'[i.toNat]'(by omega)),
                    by rw [q_bv64_add1_toNat (by omega)]; omega, by simp [hwsBLen],
                    by rw [q_bv64_add1_toNat (by omega)]; exact hden',
                    by framecalc using hmSt⟩
              · have hiEq : i.toNat = currP.length := by rw [hcurrLenBv] at higeB; omega
                rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hdenB
                obtain ⟨hsQbL, mB1⟩ := store_cell64 (BitVec.ofNat 64 currP.length)
                  (by framecalc using hmB : (cell64 (qb + 16#64) (BitVec.ofNat 64 nQb) ⋆ _) mB)
                refine ⟨BitVec.ofNat 64 currP.length, hldLC', hsQbL, ?_⟩
                generalize storeMem mB i64 (qb + 16#64) (BitVec.ofNat 64 currP.length) =
                  memB1 at mB1 ⊢
                obtain ⟨hsQbD, mB2⟩ := store_cell64 3#64
                  (by framecalc using mB1 : (cell64 (qb + 8#64) hdQb ⋆ _) memB1)
                refine ⟨hsQbD, ?_⟩
                generalize storeMem memB1 i64 (qb + 8#64) 3#64 = memB2 at mB2 ⊢
                have hQbPack := sb_fmpqPolyAtCap_withDom_pack_den1 hcurrPr.1
                  (by simp; omega : (wsB.take currP.length).length = currP.length)
                  (by
                    simp; omega : (wsB.take currP.length).length + (wsB.drop currP.length).length =
                    P.length)
                  (by omega) hdenB hdQbEq
                  (by rw [List.take_append_drop]; framecalc using mB2 :
                    (cell64 qb cQb ⋆ cell64 (qb + 8#64) 3#64 ⋆
                     cell64 (qb + 16#64) (BitVec.ofNat 64 currP.length) ⋆
                     cell64 (qb + 24#64) (BitVec.ofNat 64 P.length) ⋆
                     array64 cQb (wsB.take currP.length ++ wsB.drop currP.length) ⋆ _) memB2)
                -- 3. `fmpq_poly_rem(ctx, qr, qa, qb)`
                exact sb_sturm_rem_step_wp hArenaAlloc hQRem hQNeg hCont hScalarDiv
                  hPlenLt hqrnz hcnt2 hcntLe hcntLtP hSlen hlastLt hprevLt rfl rfl
                  hcurrPr hprevPr hcurrLeP hprevLeP hS0 hS1 hSmem hSdeg hSrel hcnt24
                  hwfL hExtL harL hExtArL hConsL (by framecalc using hQbPack)
                  hBrk hBackMain hQ
            · wp_unfold
              exact hJ 0#64 memA2 ⟨wsQb, Nat.zero_le _, hwsQbLen, trivial,
                by framecalc using hmQbU⟩
        · wp_unfold
          exact hJ 0#64 mL ⟨wsQa, Nat.zero_le _, hwsQaLen, trivial,
            by framecalc using hmQaU⟩
      · omega
    · -- Exit `while` (`currP.length ≤ 1`): since `currP ≠ []`, `currP.length = 1`!
      have hcurr1 : currP.length = 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (1 : BitVec 64).toNat = 1 from rfl] at hle1
        have := List.length_pos_iff.mpr hcurrPr.2; omega
      have hChain : IsSturmChain S P :=
        ⟨by omega, hS0, hS1, hSmem, hSrel, fun hL _ => Or.inl (by
          have heq : S[S.length - 1]'hL = currP := by simp [currP, hSlen]
          rw [heq]; exact hcurr1)⟩
      have hQaM :=
        withDom_toMemDom (by
        framecalc using hmL : (WithDom (FmpqPolySlotCap qa P.length) dQa ⋆ _) mL)
      have hQbM :=
        withDom_toMemDom (by
        framecalc using hQaM : (WithDom (FmpqPolySlotCap qb P.length) dQb ⋆ _) mL)
      have hQrM :=
        withDom_toMemDom (by
        framecalc using hQbM : (WithDom (FmpqPolySlotCap qr P.length) dQr ⋆ _) mL)
      exact hBrk cnt mL ⟨stL, arL, S, dArr, dTail,
        fun h0 => by rw [h0] at hcnt2; simp at hcnt2, hSlen, by omega, hChain,
        hwfL, hExtL, harL, hExtArL, hConsL, by framecalc using hQrM⟩
  · wp_unfold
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
        match k with | 0 => simp | 1 => simp [hDlen] | _ + 2 => omega,
      fun k hk => absurd hk (by simp),
      by rw [show BitVec.ofNat 64 (24 * (2#64 : BitVec 64).toNat) = 48#64 from rfl,
            show (2#64 : BitVec 64).toNat = 2 from rfl]
         framecalc using hArr2'⟩

end

end LeanQbe.T.Examples.Flint.Proofs
